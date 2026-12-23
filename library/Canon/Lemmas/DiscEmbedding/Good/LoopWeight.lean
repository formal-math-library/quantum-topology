/-
Weights of free loops built on a set of loops.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourWeight
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Weights of loops

A free loop has weight `w` in a set `S` of free loops when the elements of the fundamental group
that it determines have weight `w` in those that the loops of `S` determine
(`DiscEmbedding.weightSubgroup`).  By normality this does not depend on the base point or on the
whisker, so it is invariant under free homotopy and natural in the space.

## Main definitions

* `DiscEmbedding.loopElements S x`: the elements at `x` representing a loop of `S`.
* `DiscEmbedding.LoopWeight S w γ`: the loop `γ` has weight `w` in `S`.

## Main results

* `DiscEmbedding.LoopWeight.of_mem`: one representative suffices.
* `DiscEmbedding.LoopWeight.map_of_forall`: maps and substitutions multiply weights.
* `DiscEmbedding.LoopWeight.exists_finite_kill`: finitely many commutations of two loops of one
  colour kill a loop of weight above the number of colours.
-/

open Subgroup
open FundamentalGroup (RepresentsLoop circleClass fundamentalGroupMulEquivOfPath)
open scoped commutatorElement

universe v

namespace DiscEmbedding

/-! ### Weights in groups -/

section Group

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism carries weights to weights in the image. -/
theorem map_weightSubgroup_le_image (φ : G →* H) (T : Set G) :
    ∀ w, (weightSubgroup T w).map φ ≤ weightSubgroup (φ '' T) w
  | 0 => by
    rw [weightSubgroup, weightSubgroup]
    exact le_top
  | 1 => by
    rw [weightSubgroup, weightSubgroup, Subgroup.map_le_iff_le_comap]
    exact normalClosure_le_normal fun x hx => subset_normalClosure (Set.mem_image_of_mem φ hx)
  | w + 2 => by
    rw [weightSubgroup, Subgroup.map_iSup, iSup_le_iff]
    intro u
    rw [map_commutator, weightSubgroup]
    exact le_iSup_of_le u (commutator_mono (map_weightSubgroup_le_image φ T _)
      (map_weightSubgroup_le_image φ T _))

/-- Weights are monotone in the generating set. -/
theorem weightSubgroup_mono {T T' : Set G} (h : T ⊆ T') :
    ∀ w, weightSubgroup T w ≤ weightSubgroup T' w
  | 0 => by rw [weightSubgroup, weightSubgroup]
  | 1 => by
    rw [weightSubgroup, weightSubgroup]
    exact normalClosure_mono h
  | w + 2 => by
    rw [weightSubgroup, weightSubgroup]
    exact iSup_mono fun u =>
      commutator_mono (weightSubgroup_mono h _) (weightSubgroup_mono h _)

/-- A commutator of elements of weight `u` and `v` has weight `u + v`, also for weight zero. -/
theorem commutator_weightSubgroup_le_add (T : Set G) (u v : ℕ) :
    ⁅weightSubgroup T u, weightSubgroup T v⁆ ≤ weightSubgroup T (u + v) := by
  have := normal_weightSubgroup T u
  have := normal_weightSubgroup T v
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [zero_add]
    exact commutator_le_right _ _
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [add_zero]
    exact commutator_le_left _ _
  exact commutator_weightSubgroup_le T hu hv

end Group

/-! ### Loops -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The elements of the fundamental group at `x` that represent a loop of `S`. -/
def loopElements (S : Set C(Circle, X)) (x : X) : Set (FundamentalGroup X x) :=
  {h | ∃ s ∈ S, RepresentsLoop h s}

/-- **The loop `γ` has weight `w` in the loops of `S`**: what represents it at its own base point
has that weight in what represents the loops of `S` there. -/
def LoopWeight (S : Set C(Circle, X)) (w : ℕ) (γ : C(Circle, X)) : Prop :=
  ∀ h : FundamentalGroup X (γ 1), RepresentsLoop h γ →
    h ∈ weightSubgroup (loopElements S (γ 1)) w

variable {S T : Set C(Circle, X)} {w w' : ℕ} {γ γ' : C(Circle, X)} {x y : X}

theorem loopElements_mono (hST : S ⊆ T) (x : X) : loopElements S x ⊆ loopElements T x :=
  fun _ ⟨s, hs, h⟩ => ⟨s, hST hs, h⟩

theorem loopElements_iUnion {ι : Type*} (M : ι → Set C(Circle, X)) (x : X) :
    loopElements (⋃ c, M c) x = ⋃ c, loopElements (M c) x := by
  ext h
  simp only [loopElements, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨s, ⟨c, hc⟩, hs⟩ => ⟨c, s, hc, hs⟩, fun ⟨c, s, hc, hs⟩ => ⟨s, ⟨c, hc⟩, hs⟩⟩

/-- A change of base point keeps weights in loops. -/
theorem mulEquivOfPath_mem_weightSubgroup (q : Path x y) {h : FundamentalGroup X x}
    (hh : h ∈ weightSubgroup (loopElements S x) w) :
    fundamentalGroupMulEquivOfPath q h ∈ weightSubgroup (loopElements S y) w := by
  refine weightSubgroup_mono ?_ w (map_weightSubgroup_le_image
    (fundamentalGroupMulEquivOfPath q).toMonoidHom _ w (mem_map_of_mem _ hh))
  rintro _ ⟨g, ⟨s, hs, hg⟩, rfl⟩
  exact ⟨s, hs, (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hg⟩

namespace LoopWeight

/-- At every base point what represents a loop of weight `w` has weight `w`. -/
theorem mem_weightSubgroup (hγ : LoopWeight S w γ) {h : FundamentalGroup X x}
    (hh : RepresentsLoop h γ) : h ∈ weightSubgroup (loopElements S x) w := by
  obtain ⟨q⟩ := hh.joined
  have h1 := mulEquivOfPath_mem_weightSubgroup q.symm
    (hγ _ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hh))
  rwa [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
      (show (q.trans q.symm).Homotopic (Path.refl x) from ⟨(Path.Homotopy.reflTransSymm q).symm⟩),
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h1

/-- **One representative suffices.** -/
theorem of_mem {h : FundamentalGroup X x} (hh : RepresentsLoop h γ)
    (hmem : h ∈ weightSubgroup (loopElements S x) w) : LoopWeight S w γ := by
  intro h' hh'
  obtain ⟨q⟩ := hh.joined
  obtain ⟨a, rfl⟩ :=
    isConj_iff.1 (((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hh).isConj hh')
  exact (normal_weightSubgroup _ w).conj_mem _ (mulEquivOfPath_mem_weightSubgroup q hmem) a

/-- The weight is an invariant of free homotopy. -/
theorem of_homotopic (hγ : LoopWeight S w γ) (h : γ.Homotopic γ') : LoopWeight S w γ' :=
  of_mem ((FundamentalGroup.representsLoop_circleClass γ).of_homotopic h)
    (hγ.mem_weightSubgroup (FundamentalGroup.representsLoop_circleClass γ))

/-- Every loop has weight zero. -/
theorem zero (S : Set C(Circle, X)) (γ : C(Circle, X)) : LoopWeight S 0 γ := fun h _ => by
  rw [weightSubgroup]
  exact mem_top h

/-- The loops of `S` have weight one. -/
theorem of_mem_set (hγ : γ ∈ S) : LoopWeight S 1 γ := fun h hh => by
  rw [weightSubgroup]
  exact subset_normalClosure ⟨γ, hγ, hh⟩

/-- The set of loops may be enlarged. -/
theorem mono (hγ : LoopWeight S w γ) (hST : S ⊆ T) : LoopWeight T w γ := fun h hh =>
  weightSubgroup_mono (loopElements_mono hST _) w (hγ h hh)

/-- Weights are natural in the space. -/
theorem map (hγ : LoopWeight S w γ) (f : C(X, Y)) :
    LoopWeight ((fun s => f.comp s) '' S) w (f.comp γ) := by
  have hγ1 := FundamentalGroup.representsLoop_circleClass γ
  refine of_mem (hγ1.map f) (weightSubgroup_mono ?_ w
    (map_weightSubgroup_le_image (FundamentalGroup.map f (γ 1)) _ w
      (mem_map_of_mem _ (hγ.mem_weightSubgroup hγ1))))
  rintro _ ⟨g, ⟨s, hs, hg⟩, rfl⟩
  exact ⟨_, ⟨s, hs, rfl⟩, hg.map f⟩

/-- **Substitution.**  If a map carries every loop of `S` to weight `c` in `R`, it carries weight
`w` in `S` to weight `c * w` in `R`. -/
theorem map_of_forall {R : Set C(Circle, Y)} {c : ℕ} (hγ : LoopWeight S w γ) (f : C(X, Y))
    (hS : ∀ s ∈ S, LoopWeight R c (f.comp s)) : LoopWeight R (c * w) (f.comp γ) := by
  rcases Nat.eq_zero_or_pos (c * w) with h0 | h0
  · rw [h0]
    exact zero R _
  obtain ⟨hc, hw⟩ := Nat.pos_iff_ne_zero.1 h0 |> mul_ne_zero_iff.1
  intro h hh
  refine weightSubgroup_le_of_substitution (Nat.pos_of_ne_zero hc) ?_ w (Nat.pos_of_ne_zero hw)
    ((hγ.map f) h hh)
  rintro g ⟨_, ⟨s, hs, rfl⟩, hg⟩
  exact (hS s hs).mem_weightSubgroup hg

/-- The loop run backwards has the same weight. -/
theorem reverse (hγ : LoopWeight S w γ) (hγ' : ∀ z, γ' z = γ z⁻¹) : LoopWeight S w γ' :=
  of_mem ((FundamentalGroup.representsLoop_circleClass γ).inv hγ')
    (inv_mem (hγ.mem_weightSubgroup (FundamentalGroup.representsLoop_circleClass γ)))

/-- **Finitely many commutations within colours kill large weight.**  If `γ` has weight above
the number of colours, there are finitely many pairs of loops of one colour, joined by paths,
such that every map killing the commutators of the pairs makes `γ` null-homotopic. -/
theorem exists_finite_kill {ι : Type*} [Fintype ι] (M : ι → Set C(Circle, X))
    (hγ : LoopWeight (⋃ c, M c) w γ) (hw : Fintype.card ι < w) :
    ∃ (n : ℕ) (c : Fin n → ι) (s s' : Fin n → C(Circle, X))
      (P : ∀ k, Path (s k 1) (s' k 1)), (∀ k, s k ∈ M (c k) ∧ s' k ∈ M (c k)) ∧
      ∀ {Z : Type v} [TopologicalSpace Z] (f : C(X, Z)), (∀ k, FundamentalGroup.map f (s k 1)
        ⁅circleClass (s k), fundamentalGroupMulEquivOfPath (P k).symm (circleClass (s' k))⁆ = 1) →
        (f.comp γ).Nullhomotopic := by
  classical
  have hγ1 := FundamentalGroup.representsLoop_circleClass γ
  have hmem := hγ.mem_weightSubgroup hγ1
  rw [loopElements_iUnion] at hmem
  obtain ⟨F, hF, hr⟩ := exists_finite_commutations_kill _ hw hmem
  have key : ∀ g : F, ∃ (a : ι) (s s' : C(Circle, X)) (q : Path (γ 1) (s 1))
      (P : Path (s 1) (s' 1)), (s ∈ M a ∧ s' ∈ M a) ∧
      fundamentalGroupMulEquivOfPath q g.1 =
        ⁅circleClass s, fundamentalGroupMulEquivOfPath P.symm (circleClass s')⁆ := by
    rintro ⟨g, hg⟩
    obtain ⟨a, x₁, hx₁, x₂, hx₂, rfl⟩ := hF hg
    obtain ⟨y₁, ⟨s, hs, hy₁⟩, hc₁⟩ := Group.mem_conjugatesOfSet_iff.1 hx₁
    obtain ⟨y₂, ⟨s', hs', hy₂⟩, hc₂⟩ := Group.mem_conjugatesOfSet_iff.1 hx₂
    obtain ⟨q, hq⟩ := hy₁.iff_isConj.2 hc₁
    obtain ⟨q', hq'⟩ := hy₂.iff_isConj.2 hc₂
    refine ⟨a, s, s', q, q.symm.trans q', ⟨hs, hs'⟩, ?_⟩
    rw [map_commutatorElement, Path.trans_symm, Path.symm_symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hq]
    congr 2
    rw [show circleClass s' = fundamentalGroupMulEquivOfPath q' x₂ from hq'.symm,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans q' q'.symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
        (show (q'.trans q'.symm).Homotopic (Path.refl _) from
          ⟨(Path.Homotopy.reflTransSymm q').symm⟩),
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  choose a s s' q P hs hP using key
  let e := (Fintype.equivFin F).symm
  refine ⟨_, fun k => a (e k), fun k => s (e k), fun k => s' (e k), fun k => P (e k),
    fun k => hs (e k), fun {Z} _ f hf => ?_⟩
  refine (hγ1.map f).eq_one_iff_nullhomotopic.1 ?_
  refine (FundamentalGroup.map f (γ 1)).mem_ker.1 (normalClosure_le_normal ?_ hr)
  intro g hg
  obtain ⟨k, hk⟩ := e.surjective ⟨g, hg⟩
  have h1 := hf k
  beta_reduce at h1
  rw [hk, ← hP, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    MulEquiv.map_eq_one_iff] at h1
  exact h1

end LoopWeight

end DiscEmbedding
