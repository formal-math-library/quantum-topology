/-
Rescaling open field theories by powers of a unit.
-/
import Canon.ChainFactorization.FieldTheory
import Canon.ChainFactorization.OpenCategory
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains

/-!
# Rescaling open theories

Let `c` be a unit of the ground ring. Multiplying every open surface `S` with `O₋` outgoing
intervals by `c ^ (χ(S) - O₋)` respects gluing, disjoint union and boundaries, so it is a
symmetric monoidal dg functor from `O^d_Λ` to itself. Restriction along it makes an open theory into
one whose trace is `c` times the old one; for `c = -1` the surfaces act with other signs.

* `ChainFactorization.CellList.detCount`: the number `χ(S) - O₋`.
* `ChainFactorization.rescaleChains`, `ChainFactorization.Open.rescale`: the functor.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open CellList (boundaryChain glueChain)

variable {L : Type u} {α β γ α' β' : OpenClosedBoundary L}

namespace CellList

/-- The Euler characteristic of a surface minus the number of its outgoing intervals. -/
def detCount (l : CellList α β) : ℤ := (l.map CellItem.detCount).sum

theorem detCount_eq_sub (l : CellList α β) : l.detCount = l.degree 1 - l.degree 0 := by
  unfold detCount degree
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, CellItem.degree]
    ring

/-- Relations between cells keep the Euler characteristic. -/
theorem _root_.ChainFactorization.CellRelation.detCount_eq {d : ℤ} {l l' : CellList α β} {c : ℤ}
    (h : CellRelation d l c l') (hc : c ≠ 0) : l'.detCount = l.detCount := by
  have key : ∀ d', ∃ c', c' ≠ 0 ∧ CellRelation d' l c' l' := fun d' => by
    cases h with
    | rename l f => exact ⟨1, one_ne_zero, .rename _ f⟩
    | exchange pre post x y => exact ⟨_, Units.ne_zero _, .exchange pre post x y⟩
    | rotate pre post h t => exact ⟨_, hc, .rotate pre post h t⟩
    | reverse pre post a b => exact ⟨_, Units.ne_zero _, .reverse pre post a b⟩
    | absorbBivalent pre post a b y la lb h =>
      exact ⟨1, one_ne_zero, .absorbBivalent pre post a b y la lb h⟩
    | absorbUnit pre post a b la lb q r ha hr =>
      exact ⟨1, one_ne_zero, .absorbUnit pre post a b la lb q r ha hr⟩
    | absorbUnitPair pre post a b l lb hb =>
      exact ⟨1, one_ne_zero, .absorbUnitPair pre post a b l lb hb⟩
    | unitAtDisc => exact absurd rfl hc
    | unitAtAnnulus => exact absurd rfl hc
  obtain ⟨_, h₀, r₀⟩ := key 0
  obtain ⟨_, h₁, r₁⟩ := key 1
  rw [detCount_eq_sub, detCount_eq_sub, r₀.degree_eq h₀, r₁.degree_eq h₁]

/-- A degeneration keeps the Euler characteristic. -/
theorem detCount_of_mem_boundaryTerms {d : ℤ} {l : CellList α β} {t : ℤ × CellList α β}
    (ht : t ∈ l.boundaryTerms d) : t.2.detCount = l.detCount := by
  have h₁ : ∀ (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)), ∀ t ∈ x.splitTerms d, (t.2.map CellItem.detCount).sum = x.detCount := by
    rintro (_ | w | ⟨c, w⟩ | _ | _ | _ | _) t ht
    all_goals simp only [CellItem.splitTerms, List.not_mem_nil, List.mem_append,
      List.mem_filterMap] at ht
    · obtain ⟨⟨P, B, R⟩, -, h⟩ := ht
      split_ifs at h
      cases h
      rfl
    · rcases ht with ⟨⟨P, B, R⟩, -, h⟩ | ⟨⟨P, B, R⟩, -, h⟩
      all_goals
        split_ifs at h
        cases h
        rfl
  have h₂ : ∀ g : CellList α β, ∀ t ∈ splitList d g,
      (t.2.map CellItem.detCount).sum = (g.map CellItem.detCount).sum := fun g => by
    induction g with
    | nil => simp [splitList]
    | cons x g ih =>
      intro t ht
      rw [splitList, List.mem_append, List.mem_map, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [List.map_append, List.sum_append, h₁ x s hs, List.map_cons, List.sum_cons]
      · rw [List.map_cons, List.sum_cons, ih s hs, List.map_cons, List.sum_cons]
  refine (h₂ _ t ht).trans ?_
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by cases x <;> rfl)

theorem detCount_openGlue (hβ : β.numClosed = 0) (l : CellList α β) {r : CellList β γ}
    (hr : r.IsNodal) : (openGlue l r).detCount = l.detCount + r.detCount := by
  rw [detCount_eq_sub, degree_openGlue 1 hβ l hr, degree_openGlue 0 hβ l hr, detCount_eq_sub,
    detCount_eq_sub]
  ring

theorem detCount_disjointUnion (l : CellList α β) (r : CellList α' β') :
    (l.disjointUnion r).detCount = l.detCount + r.detCount := by
  rw [detCount_eq_sub, degree_disjointUnion, degree_disjointUnion, detCount_eq_sub,
    detCount_eq_sub]
  ring

end CellList

section Chains

variable {K : Type w} [Field K] [CharZero K] (c : Kˣ) (d : ℤ)

theorem respectsRelations_rescale : RespectsRelations K d fun l : CellList α β =>
    ((c ^ l.detCount : Kˣ) : K) • chainClass K d l := by
  have hM : ∀ {x y : SurfaceChains K d α β} {a b e : K}, x = e • y → (e ≠ 0 → a = b) →
      a • x = e • b • y := fun {x y a b e} h hab => by
    rcases eq_or_ne e 0 with he | he
    · exact (congrArg (a • ·) (h.trans (he ▸ zero_smul K (A := SurfaceChains K d α β) y))).trans
        ((smul_zero a).trans (he ▸ zero_smul K (A := SurfaceChains K d α β) (b • y)).symm)
    · exact (congrArg (a • ·) h).trans (hab he ▸ smul_comm (α := SurfaceChains K d α β) a e y)
  intro l e l' hl h
  have key := hM (a := ((c ^ l.detCount : Kˣ) : K)) (b := ((c ^ l'.detCount : Kˣ) : K))
    (e := (e : K)) (chainClass_eq_of_relation K d hl h) fun he => by
      rw [h.detCount_eq fun h0 => he (by rw [h0, Int.cast_zero])]
  refine ⟨fun _ _ => key, fun hn => ?_⟩
  obtain rfl : e = 0 := by_contra fun he => hn ⟨h.isNodal hl he, h.degree_eq he⟩
  refine key.trans ?_
  rw [Int.cast_zero]
  exact zero_smul K (A := SurfaceChains K d α β) _

/-- Multiply every surface by the power of `c` given by its Euler characteristic. -/
def rescaleChains : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β :=
  liftChains _ (respectsRelations_rescale c d)

variable {d}

theorem rescaleChains_chainClass {l : CellList α β} (hl : l.IsNodal) :
    rescaleChains c d (chainClass K d l) = ((c ^ l.detCount : Kˣ) : K) • chainClass K d l :=
  liftChains_chainClass _ hl

theorem rescaleChains_mem {n : ℤ} {x : SurfaceChains K d α β} (hx : x ∈ chainsOfDegree K d α β n) :
    rescaleChains c d x ∈ chainsOfDegree K d α β n :=
  mem_of_mem_chainsOfDegree _ _ (fun l hl e => by
    rw [rescaleChains_chainClass c hl, ← e]
    exact Submodule.smul_mem _ _ (chainClass_mem _)) hx

/-- Surfaces with one power of `c` are multiplied by it. -/
theorem rescaleChains_signedSum {n : ℤ} {ts : List (ℤ × CellList α β)}
    (h : ∀ t ∈ ts, t.2.IsNodal ∧ t.2.detCount = n) :
    rescaleChains c d (signedSum K (chainClass K d) ts) =
      ((c ^ n : Kˣ) : K) • signedSum K (chainClass K d) ts := by
  rw [map_signedSum_chainClass (rescaleChains c d)
    (g := fun t => ((c ^ n : Kˣ) : K) • chainClass K d t)
    fun t ht => by rw [rescaleChains_chainClass c (h t ht).1, (h t ht).2]]
  exact (map_signedSum (LinearMap.lsmul K (SurfaceChains K d α β) ((c ^ n : Kˣ) : K))
    (chainClass K d) ts).symm

theorem rescaleChains_boundaryChain (x : SurfaceChains K d α β) :
    rescaleChains c d (boundaryChain K d α β x) =
      boundaryChain K d α β (rescaleChains c d x) := by
  refine DFunLike.congr_fun (f := rescaleChains c d ∘ₗ boundaryChain K d α β)
    (g := boundaryChain K d α β ∘ₗ rescaleChains c d) (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rescaleChains_chainClass c hl, map_smul,
    boundaryChain_chainClass hl, CellList.boundarySum]
  exact rescaleChains_signedSum c fun t ht =>
    ⟨(CellList.isNodal_boundaryTerms d hl ht).1, CellList.detCount_of_mem_boundaryTerms ht⟩

theorem rescaleChains_glueChain (hβ : β.numClosed = 0) (x : SurfaceChains K d α β)
    (y : SurfaceChains K d β γ) :
    rescaleChains c d (glueChain K d α β γ x y) =
      glueChain K d α β γ (rescaleChains c d x) (rescaleChains c d y) := by
  refine DFunLike.congr_fun (f := rescaleChains c d ∘ₗ glueChain K d α β γ x)
    (g := glueChain K d α β γ (rescaleChains c d x) ∘ₗ rescaleChains c d)
    (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun
    (f := rescaleChains c d ∘ₗ (glueChain K d α β γ).flip (chainClass K d r))
    (g := (glueChain K d α β γ).flip (rescaleChains c d (chainClass K d r)) ∘ₗ rescaleChains c d)
    (surfaceChains_ext fun l hl => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [glueChain_chainClass hl hr, glueSum_eq_chainClass K d hβ,
    rescaleChains_chainClass c (CellList.IsNodal.openGlue hβ hl hr),
    rescaleChains_chainClass c hl, rescaleChains_chainClass c hr, map_smul, map_smul,
    LinearMap.smul_apply, glueChain_chainClass hl hr, glueSum_eq_chainClass K d hβ,
    CellList.detCount_openGlue hβ l hr, zpow_add, Units.val_mul]
  exact (congrArg (· • _) (mul_comm _ _)).trans
    (mul_smul (α := K) (β := SurfaceChains K d α γ) _ _ _)

theorem rescaleChains_unionChains (x : SurfaceChains K d α β) (y : SurfaceChains K d α' β') :
    rescaleChains c d (CellList.unionChains K d α β α' β' x y) =
      CellList.unionChains K d α β α' β' (rescaleChains c d x) (rescaleChains c d y) := by
  refine DFunLike.congr_fun (f := rescaleChains c d ∘ₗ CellList.unionChains K d α β α' β' x)
    (g := CellList.unionChains K d α β α' β' (rescaleChains c d x) ∘ₗ rescaleChains c d)
    (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun
    (f := rescaleChains c d ∘ₗ (CellList.unionChains K d α β α' β').flip (chainClass K d r))
    (g := (CellList.unionChains K d α β α' β').flip (rescaleChains c d (chainClass K d r)) ∘ₗ
      rescaleChains c d)
    (surfaceChains_ext fun l hl => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [CellList.unionChains_chainClass, rescaleChains_chainClass c (hl.disjointUnion hr),
    rescaleChains_chainClass c hl, rescaleChains_chainClass c hr, map_smul, map_smul,
    LinearMap.smul_apply, CellList.unionChains_chainClass, CellList.detCount_disjointUnion,
    zpow_add, Units.val_mul]
  exact (congrArg (· • _) (mul_comm _ _)).trans
    (mul_smul (α := K) (β := SurfaceChains K d (α.union α') (β.union β')) _ _ _)

/-- Strips and thin annuli are kept. -/
theorem rescaleChains_surfaceRelabel (e : BoundaryIso α β) :
    rescaleChains c d (surfaceRelabel K d e) = surfaceRelabel K d e := by
  rw [surfaceRelabel, rescaleChains_chainClass c (isNodal_relabelling_iso e),
    CellList.detCount_eq_sub, CellList.degree_relabelling, CellList.degree_relabelling, sub_self,
    zpow_zero, Units.val_one]
  exact one_smul K (α := SurfaceChains K d α β) _

end Chains

namespace Open

variable {K : Type w} [Field K] [CharZero K] {d : ℤ} (c : Kˣ)

/-- The functor from `O^d_Λ` to itself that keeps the objects and multiplies every surface `S` with
`O₋` outgoing intervals by `c ^ (χ(S) - O₋)`. -/
def rescale : DGSymmetricMonoidalFunctor K (Open K d L) (Open K d L) where
  obj X := X
  map x := ObjectProperty.homMk (rescaleChains c d x.hom)
  map_id X := InducedCategory.hom_ext
    (rescaleChains_surfaceRelabel c (BoundaryIso.refl X.obj.boundary))
  map_comp {X Y Z} x y := InducedCategory.hom_ext
    (rescaleChains_glueChain c Y.property x.hom y.hom)
  map_add x y := InducedCategory.hom_ext (map_add (rescaleChains c d) x.hom y.hom)
  map_smul r x := InducedCategory.hom_ext (map_smul (rescaleChains c d) r x.hom)
  map_mem h := rescaleChains_mem c h
  map_d x := InducedCategory.hom_ext (rescaleChains_boundaryChain c x.hom)
  μ X Y := 𝟙 (tensorObj (R := K) X Y)
  μ_mem _ _ := (ChainDGCategory.closedDegZero (Open K d L)).id_mem _
  μ_natural x y := by
    rw [Category.comp_id, Category.id_comp]
    exact InducedCategory.hom_ext (rescaleChains_unionChains c x.hom y.hom).symm
  associativity X Y Z := by
    rw [tensorHom_id, tensorHom_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    exact InducedCategory.hom_ext (rescaleChains_surfaceRelabel c _)
  symmetry X Y := by
    rw [Category.comp_id, Category.id_comp]
    exact InducedCategory.hom_ext (rescaleChains_surfaceRelabel c _).symm

/-- The comparison maps are identities. -/
theorem isHSplit_rescale : (rescale (L := L) (d := d) c).IsHSplit := fun X Y =>
  show IsIso ((CategoryTheory.Quotient.functor (ChainDGCategory.zeroBoundaryRel (Open K d L))).map
      (𝟙 (⟨tensorObj (R := K) X Y⟩ : ChainDGCategory.ZeroCycleCategory (Open K d L)))) by
    rw [CategoryTheory.Functor.map_id]
    infer_instance

end Open

end ChainFactorization

end
