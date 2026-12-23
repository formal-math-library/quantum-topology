/-
The operators of bare annuli, dotted annuli and dots on the symmetrised cables.
-/
import Canon.Lasagna.CablingSystem
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornBraid
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DotsThrough
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Operators on symmetrised cables

When braid cobordisms act through permutations, braids with one permutation have one map.  So a
map that braids of each permutation pass through descends to the symmetrised cables: the bare
annuli, the annuli with a dot on the new positive strand, and the sum of the dots on the strands
directed like a component.

## Main definitions and results

* `Lasagna.SymmetrizedCable.descend`: maps that descend.
* `Lasagna.Theory.dotSum`: the sum of the dots.
* `Lasagna.Theory.dotSum_comp_bareMap`: the commutation relation.
* `Lasagna.Theory.isNilpotent_dotSum`: sums of dots are nilpotent in `KhR₂`.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

variable {R : Type} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} R N} {T : Knot.Tube L} {k l : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Braids with one permutation have one map** when the action factors. -/
theorem Theory.totalMap_eq_of_perm (hfac : A.FactorsThroughSymmetricGroups T k)
    {b b' : CableBraid k} {E E' : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : E.IsBraid T b) (hE' : E'.IsBraid T b') (h : b.perm = b'.perm) :
    A.totalMap E = A.totalMap E' := by
  obtain ⟨act, hact⟩ := hfac
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  rw [hact b E hE d v, hact b' E' hE' d v, h]

namespace SymmetrizedCable

/-- A braid does not move a symmetrised class. -/
theorem mk_comp_totalMap {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) :
    mk A T k ∘ₗ A.totalMap E = mk A T k := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  exact ((Submodule.Quotient.eq (Submodule.span R (cableBraidRelators A T k))).2
    (Submodule.subset_span ⟨b, E, d, v, hE, rfl⟩)).symm

/-- A map is **equivariant** when for each permutation a braid of it passes through the map, up
to symmetrisation. -/
def IsEquivariant (f : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T l) d) : Prop :=
  ∀ σ : CablePerm k, ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
    b.perm = σ ∧ E.IsBraid T b ∧ mk A T l ∘ₗ f ∘ₗ A.totalMap E = mk A T l ∘ₗ f

open scoped Classical in
/-- The map of symmetrised cables induced by an equivariant one, and `0` for others. -/
def descend (f : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T l) d) :
    SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T l :=
  if h : Submodule.span R (cableBraidRelators A T k) ≤ LinearMap.ker (mk A T l ∘ₗ f) then
    Submodule.liftQ _ (mk A T l ∘ₗ f) h
  else 0

/-- The induced map on classes. -/
theorem descend_mk (hfac : A.FactorsThroughSymmetricGroups T k)
    {f : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T l) d} (hf : IsEquivariant f)
    (v : ⨁ d, A.space (cable T k) d) :
    descend f (mk A T k v) = mk A T l (f v) := by
  have h : Submodule.span R (cableBraidRelators A T k) ≤ LinearMap.ker (mk A T l ∘ₗ f) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, E, d, u, hE, rfl⟩
    obtain ⟨b', E', hb', hE', hmap⟩ := hf b.perm
    rw [← A.totalMap_of, SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero,
      Theory.totalMap_eq_of_perm hfac hE hE' hb'.symm]
    exact (LinearMap.congr_fun hmap _).symm
  rw [show descend f = Submodule.liftQ (Submodule.span R (cableBraidRelators A T k))
    (mk A T l ∘ₗ f) h from dif_pos h]
  rfl

end SymmetrizedCable

open SymmetrizedCable

/-- **Bare annuli are equivariant.** -/
theorem Theory.isEquivariant_bareMap (A : Theory.{0} R N) (i : Fin m) :
    IsEquivariant (A.bareMap T k i) := fun σ => by
  obtain ⟨b, E, b', E', hb, hE, hE', -, h⟩ := A.exists_braid_bareMap T k i σ
  exact ⟨b, E, hb, hE, by rw [h, ← LinearMap.comp_assoc, mk_comp_totalMap hE']⟩

variable {p : ℤ × ℤ}

/-- **Annuli with a dot on the new positive strand are equivariant.** -/
theorem Theory.isEquivariant_strandDot_bareMap (A : Theory.{0} R N)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (i : Fin m) (hp : Even p.1)
    (x : A.space roundUnknot p) :
    IsEquivariant (A.strandDot T (Strand.newPos k i) x ∘ₗ A.bareMap T k i) := fun σ => by
  obtain ⟨b, E, b', E', hb, hE, hE', ⟨-, hnew, -⟩, h⟩ := A.exists_braid_bareMap T k i σ
  obtain ⟨b'', E'', hb'', hE'', hdot⟩ := A.exists_braid_strandDot (T := T) b'.perm
  have he := hdot (Strand.newPos k i) hp x
  rw [hnew, ← Theory.totalMap_eq_of_perm (hfac _) hE' hE'' hb''.symm] at he
  refine ⟨b, E, hb, hE, ?_⟩
  rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc (A.bareMap T k i), ← he,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (A.totalMap E'), mk_comp_totalMap hE']

/-- **The sum of the dots** on the strands of one direction along a component: those directed
like it for `true`, the others for `false`. -/
def Theory.dotSum (A : Theory.{0} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (i : Fin m) (side : Bool) (x : A.space roundUnknot p) :
    Module.End R (⨁ d, A.space (cable T k) d) :=
  ∑ a : Strand k,
    if a.1 = i ∧ a.direction = (bif side then (1 : ℝ) else -1) then A.strandDot T a x else 0

/-- **Sums of dots are equivariant.** -/
theorem Theory.isEquivariant_dotSum (A : Theory.{0} R N) (i : Fin m) (side : Bool)
    (hp : Even p.1) (x : A.space roundUnknot p) :
    IsEquivariant (A.dotSum T k i side x) := fun σ => by
  obtain ⟨b, E, hb, hE, hdot⟩ := A.exists_braid_strandDot (T := T) σ
  refine ⟨b, E, hb, hE, ?_⟩
  have he : A.totalMap E ∘ₗ A.dotSum T k i side x =
      A.dotSum T k i side x ∘ₗ A.totalMap E := by
    refine LinearMap.ext fun v => ?_
    simp only [Theory.dotSum, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv σ.onStrands _ _ fun a => ?_
    rw [(BraidShell.onStrands_fst σ a).1, CablePerm.direction_onStrands σ a]
    split_ifs
    · exact LinearMap.congr_fun (hdot a hp x) v
    · exact map_zero _
  rw [← he, ← LinearMap.comp_assoc, mk_comp_totalMap hE]

/-- **A sum of dots moves through a bare annulus** at the cost of a dot on its new strand. -/
theorem Theory.dotSum_comp_bareMap (A : Theory.{0} R N) (i j : Fin m) (side : Bool)
    (hp : Even p.1) (x : A.space roundUnknot p) :
    A.dotSum T (addPair k j) i side x ∘ₗ A.bareMap T k j =
      A.bareMap T k j ∘ₗ A.dotSum T k i side x +
      if i = j then A.strandDot T (Strand.born k j side) x ∘ₗ A.bareMap T k j else 0 := by
  let e : Strand k ⊕ Bool ≃ Strand (addPair k j) :=
    Equiv.ofBijective (Sum.elim (Strand.old j) (Strand.born k j)) ⟨by
      refine Function.Injective.sumElim (Strand.old_injective (i := j)) ?_ Strand.old_ne_born
      intro a b h
      have := congrArg Strand.direction h
      simp only [Strand.direction_born] at this
      cases a <;> cases b <;> first | rfl | norm_num at this, fun a => by
      rcases Strand.old_or_born a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨.inl b, rfl⟩, ⟨.inr b, rfl⟩]⟩
  have hold : ∀ a, e (Sum.inl a) = Strand.old j a := fun _ => rfl
  have hnew : ∀ c, e (Sum.inr c) = Strand.born k j c := fun _ => rfl
  refine LinearMap.ext fun v => ?_
  simp only [Theory.dotSum, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
    map_sum, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hold, Strand.fst_old, Strand.direction_old]
    split_ifs
    · exact (LinearMap.congr_fun (A.bareMap_comp_strandDot j a hp x) v).symm
    · exact (map_zero _).symm
  · rw [hnew, hnew, Strand.fst_born, Strand.fst_born, Strand.direction_born, Strand.direction_born]
    by_cases h : i = j <;> cases side <;>
      simp [h, Ne.symm, show (-1 : ℝ) ≠ 1 by norm_num, show (1 : ℝ) ≠ -1 by norm_num]

/-- **Sums of dots commute** with every dot of even degree of the same label. -/
theorem Theory.commute_dotSum (A : Theory.{0} R N) (i : Fin m) (side : Bool) (hp : Even p.1)
    (x : A.space roundUnknot p) (a : Strand k) :
    Commute (A.dotSum T k i side x) (A.strandDot T a x) := by
  refine Commute.sum_left _ _ _ fun b _ => ?_
  split_ifs
  · exact A.strandDot_comm b a hp x
  · exact Commute.zero_left _

/-- **Sums of dots are nilpotent** in `KhR₂`. -/
theorem Theory.isNilpotent_dotSum {F : Type} [Field F] [CharZero F] (A : Theory.{0} F 2)
    (hA : A.IsKhRTwo) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (side : Bool)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) :
    IsNilpotent (A.dotSum T k i side x) := by
  refine Commute.isNilpotent_sum (fun a _ => ?_) fun a b _ _ => ?_
  · split_ifs
    · exact ⟨2, (pow_two _).trans (A.strandDot_strandDot hA.hasUnlinkValues a x x)⟩
    · exact ⟨1, pow_one _⟩
  · split_ifs
    all_goals first
      | exact A.strandDot_comm a b Even.zero x
      | exact Commute.zero_left _
      | exact Commute.zero_right _

end Lasagna

end
