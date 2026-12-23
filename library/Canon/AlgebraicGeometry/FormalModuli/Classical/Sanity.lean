import Canon.AlgebraicGeometry.FormalModuli.Classical
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.Abelian
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.PowerSeries.Inverse

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry LieModule.Cohomology

namespace AlgebraicGeometry.FormalModuli.Sanity

/-- The empty moduli problem (the functor of points of the empty scheme), `X(R) = ∅` for every
`R`, is a classical moduli problem.
Catalogue: ht-def-moduli-functor-functor-of-points. -/
theorem exists_classicalModuliProblem_isEmpty (k : Type u) [CommRing k] :
    ∃ X : ClassicalModuliProblem k, ∀ R, IsEmpty (X.obj R) :=
  ⟨(Functor.const _).obj PEmpty, fun _ => inferInstanceAs (IsEmpty PEmpty)⟩

/-- Grothendieck's functor of points of `Spec A`, `R ↦ Hom_k(A, R)`, is a classical moduli
problem.
Catalogue: ht-def-moduli-functor-functor-of-points. -/
theorem exists_classicalModuliProblem_spec (k : Type u) [CommRing k] (A : CommAlgCat.{u} k) :
    ∃ X : ClassicalModuliProblem k, ∀ R, Nonempty (X.obj R ≃ (A →ₐ[k] R)) :=
  ⟨coyoneda.obj (op A), fun _ =>
    ⟨⟨fun f => f.hom, fun g => CommAlgCat.ofHom g, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- No classical moduli problem takes values in the empty ∞-category `N(∅)`: `Ring_k` has an
object.
Catalogue: ht-def-c-valued-classical-moduli-problem. -/
theorem isEmpty_classicalModuliProblemIn_empty (k : Type u) [CommRing k] :
    IsEmpty (ClassicalModuliProblemIn k (nerve (Discrete PEmpty.{u + 2}))) :=
  ⟨fun G => by
    let s : ComposableArrows (Discrete PEmpty.{u + 2}) 0 :=
      G.app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k k))
    exact (s.obj 0).as.elim⟩

/-- A Set-valued classical moduli problem `F` is an `N(Set)`-valued one, `N(F)`, with value `F(R)`
on the vertex `R` (Remark 0.0.4).
Catalogue: ht-def-c-valued-classical-moduli-problem. -/
theorem exists_classicalModuliProblemIn_nerve_type (k : Type u) [CommRing k]
    (F : ClassicalModuliProblem k) :
    ∃ G : ClassicalModuliProblemIn k (nerve (Type u)), ∀ R : CommAlgCat.{u} k,
      (G.app (op ⦋0⦌) (ComposableArrows.mk₀ R) : ComposableArrows (Type u) 0).obj 0 = F.obj R :=
  ⟨nerveMap F, fun _ => rfl⟩

/-- If every element of a local `k`-algebra is a scalar modulo `m_R`, the residue
condition holds. -/
theorem surjective_residue_of {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    (h : ∀ x : R, ∃ c : k, x - algebraMap k R c ∈ IsLocalRing.maximalIdeal R) :
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := h x
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R),
    IsLocalRing.ResidueField.algebraMap_eq, eq_comm, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff]
  exact hc

/-- The ground field `k` is a local Artinian `k`-algebra (`m = 0`, residue field `k`).
Catalogue: ht-def-artinian-local-ring-2. -/
instance isLocalArtinian_self (k : Type u) [Field k] : Algebra.IsLocalArtinian k k where
  surjective_residue := surjective_residue_of fun x => ⟨x, by simp⟩

/-- A dual number is in the maximal ideal of `k[ε]` iff its scalar part vanishes. -/
theorem mem_maximalIdeal_dualNumber {k : Type u} [Field k] [IsLocalRing (DualNumber k)]
    (x : DualNumber k) : x ∈ IsLocalRing.maximalIdeal (DualNumber k) ↔ x.fst = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    isUnit_iff_ne_zero, not_not]

/-- The dual numbers `k[ε]` form a local ring. -/
instance isLocalRing_dualNumber (k : Type u) [Field k] : IsLocalRing (DualNumber k) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
      isUnit_iff_ne_zero]
    by_cases h : a.fst = 0
    · right; simp [h]
    · left; exact h

/-- The dual numbers `k[ε] = k[t]/t²` form a local Artinian `k`-algebra.
Catalogue: ht-def-artinian-local-ring-2. -/
instance isLocalArtinian_dualNumber (k : Type u) [Field k] :
    Algebra.IsLocalArtinian k (DualNumber k) where
  toFinite := inferInstanceAs (Module.Finite k (k × k))
  surjective_residue := surjective_residue_of fun x => ⟨x.fst, by
    rw [mem_maximalIdeal_dualNumber, TrivSqZeroExt.fst_sub, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.fst_inl, sub_self]⟩

/-- Over the source's base field: the complex dual numbers `ℂ[ε] = ℂ[t]/t²` form a
local Artinian `ℂ`-algebra (maximal ideal `(ε) ≠ 0`, residue field `ℂ`).
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.5.
Catalogue: ht-def-artinian-local-ring-2. -/
theorem isLocalArtinian_complexDualNumber : Algebra.IsLocalArtinian ℂ (DualNumber ℂ) :=
  isLocalArtinian_dualNumber ℂ

/-- The power series ring `k⟦t⟧` is local with residue field `k` but infinite-dimensional: it is
not a local Artinian `k`-algebra.
Catalogue: ht-def-artinian-local-ring-2. -/
theorem not_isLocalArtinian_powerSeries (k : Type u) [Field k] :
    ¬ Algebra.IsLocalArtinian k (PowerSeries k) := by
  intro h
  have : IsArtinianRing (PowerSeries k) := IsArtinianRing.of_finite k (PowerSeries k)
  obtain ⟨y, hy⟩ := (IsArtinianRing.isField_of_isDomain (PowerSeries k)).mul_inv_cancel
    (PowerSeries.X_ne_zero (R := k))
  have := congrArg PowerSeries.constantCoeff hy
  simp at this

/-- `ℂ` is a finite local `ℝ`-algebra with residue field `ℂ ≠ ℝ`: not local Artinian over `ℝ`.
Catalogue: ht-def-artinian-local-ring-2. -/
theorem not_isLocalArtinian_real_complex : ¬ Algebra.IsLocalArtinian ℝ ℂ := by
  intro h
  obtain ⟨c, hc⟩ := h.surjective_residue (IsLocalRing.residue ℂ Complex.I)
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (IsLocalRing.ResidueField ℂ),
    IsLocalRing.ResidueField.algebraMap_eq, eq_comm, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_ne_zero, not_not, sub_eq_zero] at hc
  have := congrArg Complex.im hc
  simp at this

/-- The augmentation `R → k` kills exactly the maximal ideal: `ε(x) = 0 ↔ x ∈ m_R`.
Catalogue: ht-def-artinian-local-ring-2. -/
theorem augmentation_eq_zero_iff {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra.IsLocalArtinian k R] (x : R) :
    Algebra.IsLocalArtinian.augmentation k R x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R := by
  have hk := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective
    (Algebra.IsLocalArtinian.augmentation k R) fun c => ⟨algebraMap k R c, by simp⟩)
  rw [← hk, RingHom.mem_ker]

/-- `k` as an object of `Ring^art_k`. -/
abbrev kArt (k : Type u) [Field k] : LocalArtinianAlgCat.{u} k :=
  ⟨CommAlgCat.of k k, isLocalArtinian_self k⟩

/-- `k[ε]` as an object of `Ring^art_k`. -/
abbrev dualArt (k : Type u) [Field k] : LocalArtinianAlgCat.{u} k :=
  ⟨CommAlgCat.of k (DualNumber k), isLocalArtinian_dualNumber k⟩

/-- No classical formal moduli problem takes values in the empty ∞-category: `k ∈ Ring^art_k`.
Catalogue: ht-def-c-valued-classical-formal-moduli-problem. -/
theorem isEmpty_classicalFormalModuliProblemIn_empty (k : Type u) [Field k] :
    IsEmpty (ClassicalFormalModuliProblemIn k (nerve (Discrete PEmpty.{u + 2}))) :=
  ⟨fun G => by
    let s : ComposableArrows (Discrete PEmpty.{u + 2}) 0 :=
      G.app (op ⦋0⦌) (ComposableArrows.mk₀ (kArt k))
    exact (s.obj 0).as.elim⟩

/-- A Set-valued classical formal moduli problem `F` is an `N(Set)`-valued one, `N(F)`, with value
`F(R)` on the vertex `R`.
Catalogue: ht-def-c-valued-classical-formal-moduli-problem. -/
theorem exists_classicalFormalModuliProblemIn_nerve_type (k : Type u) [Field k]
    (F : LocalArtinianAlgCat.{u} k ⥤ Type u) :
    ∃ G : ClassicalFormalModuliProblemIn k (nerve (Type u)), ∀ R : LocalArtinianAlgCat.{u} k,
      (G.app (op ⦋0⦌) (ComposableArrows.mk₀ R) : ComposableArrows (Type u) 0).obj 0 = F.obj R :=
  ⟨nerveMap F, fun _ => rfl⟩

/-- Over `k` itself the completion is the single point `η`: `X^∧(k) = {η}`.
Catalogue: ht-con-formal-completion-at-a-point. -/
theorem completion_obj_self (k : Type u) [Field k] (X : CommAlgCat.{u} k ⥤ Type u)
    (η : X.obj (CommAlgCat.of k k)) :
    (∀ x : (ClassicalModuliProblem.completion X η).obj (kArt k), x.1 = η) ∧
      Nonempty ((ClassicalModuliProblem.completion X η).obj (kArt k)) := by
  have hid : Algebra.IsLocalArtinian.augmentation k k = AlgHom.id k k := Subsingleton.elim _ _
  refine ⟨fun x => ?_, ⟨⟨η, ?_⟩⟩⟩
  · have h : X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k k)) x.1 = η := x.2
    simpa [hid] using h
  · change X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k k)) η = η
    simp [hid]

/-- The tangent vectors of the affine line at `0`: `ε ∈ 𝔸¹^∧(k[ε])` but `1 ∉ 𝔸¹^∧(k[ε])`.
Catalogue: ht-con-formal-completion-at-a-point. -/
theorem eps_mem_completion_affineLine (k : Type u) [Field k] :
    (∃ x : (ClassicalModuliProblem.completion (forget (CommAlgCat.{u} k))
        (show (forget (CommAlgCat.{u} k)).obj (CommAlgCat.of k k) from (0 : k))).obj (dualArt k),
        @Eq (DualNumber k) x.1 DualNumber.eps) ∧
      ¬ ∃ x : (ClassicalModuliProblem.completion (forget (CommAlgCat.{u} k))
        (show (forget (CommAlgCat.{u} k)).obj (CommAlgCat.of k k) from (0 : k))).obj (dualArt k),
        @Eq (DualNumber k) x.1 1 := by
  constructor
  · refine ⟨⟨DualNumber.eps, ?_⟩, rfl⟩
    change Algebra.IsLocalArtinian.augmentation k (DualNumber k) DualNumber.eps = 0
    rw [augmentation_eq_zero_iff, mem_maximalIdeal_dualNumber, DualNumber.fst_eps]
  · rintro ⟨⟨y, hy⟩, h1⟩
    change @Eq (DualNumber k) y 1 at h1
    subst h1
    change Algebra.IsLocalArtinian.augmentation k (DualNumber k) 1 = 0 at hy
    simp at hy

/-- The homotopy fibre of a fully faithful functor of groupoids has exactly one morphism
between any two of its objects. -/
theorem nonempty_unique_hom_costructuredArrow {G H : Type*} [Groupoid G] [Groupoid H] (F : G ⥤ H)
    [F.Full] [F.Faithful] {η : H} (a b : CostructuredArrow F η) : Nonempty (Unique (a ⟶ b)) :=
  ⟨{ default := CostructuredArrow.homMk (F.preimage (a.hom ≫ Groupoid.inv b.hom))
        (by simp only [Functor.map_preimage, Category.assoc, Groupoid.inv_comp, Category.comp_id])
     uniq := fun g => CostructuredArrow.hom_ext _ _ (F.map_injective (by
        change F.map g.left = F.map (F.preimage (a.hom ≫ Groupoid.inv b.hom))
        rw [Functor.map_preimage, ← CostructuredArrow.w g, Category.assoc, Groupoid.comp_inv,
          Category.comp_id])) }⟩

/-- Over `k` itself the Gpd-valued completion is the automorphism-free point: `X^∧(k)` is nonempty
and between any two of its objects there is exactly one morphism.
Catalogue: ht-con-formal-completion-at-a-point. -/
theorem completionGrpd_obj_self (k : Type u) [Field k] (X : CommAlgCat.{u} k ⥤ Grpd.{u, u})
    (η : X.obj (CommAlgCat.of k k)) :
    Nonempty ((ClassicalModuliProblem.completionGrpd X η).obj (kArt k)) ∧
      ∀ a b : (ClassicalModuliProblem.completionGrpd X η).obj (kArt k),
        Nonempty (Unique (a ⟶ b)) := by
  have hX : X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k (kArt k).obj)) =
      𝟭 _ := by
    rw [show CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k (kArt k).obj) =
      𝟙 (CommAlgCat.of k k) from CommAlgCat.hom_ext (Subsingleton.elim _ _), X.map_id]
    rfl
  have hfull : (X.map (CommAlgCat.ofHom
      (Algebra.IsLocalArtinian.augmentation k (kArt k).obj))).Full := by
    rw [hX]
    infer_instance
  have hfaithful : (X.map (CommAlgCat.ofHom
      (Algebra.IsLocalArtinian.augmentation k (kArt k).obj))).Faithful := by
    rw [hX]
    infer_instance
  exact ⟨⟨CostructuredArrow.mk (Y := η) (eqToHom (Functor.congr_obj hX η))⟩,
    fun a b => nonempty_unique_hom_costructuredArrow _ a b⟩

/-- The completion is the homotopy fibre, not the strict one: for the constant problem at a
groupoid `G`, every `x ∈ G` joined to `η` by some `α : x ⟶ η` underlies an object `(x, α)` of
`X^∧(R)`, also when `x ≠ η`.
Catalogue: ht-con-formal-completion-at-a-point. -/
theorem exists_completionGrpd_const_left (k : Type u) [Field k] (G : Grpd.{u, u}) (η x : G)
    (α : x ⟶ η) (R : LocalArtinianAlgCat.{u} k) :
    ∃ p : (ClassicalModuliProblem.completionGrpd ((Functor.const (CommAlgCat.{u} k)).obj G)
      η).obj R, p.left = x :=
  ⟨CostructuredArrow.mk (Y := x) α, rfl⟩

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- With trivial coefficients the action summand of the Chevalley–Eilenberg differential vanishes,
so the differential is the bracket summand alone (the source's formula).
Catalogue: ht-con-chevalley-eilenberg-complex-3. -/
theorem differentialAction_trivialLieModule (n : ℕ) :
    differentialAction R L (TrivialLieModule R L M) n = 0 := by
  ext f v
  simp only [differentialAction, LinearMap.coe_mk, AddHom.coe_mk,
    AlternatingMap.coe_multilinearMap, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.compAlternatingMap_apply, LieModule.toEnd_apply_apply, trivial_lie_zero, smul_zero,
    Finset.sum_const_zero, LinearMap.zero_apply, zero_apply]

/-- The Chevalley–Eilenberg differential on 1-cochains is `(df)(x, y) = -f([x, y])` (Mathlib's
`LieModule.Cohomology.d₁₂` for trivial coefficients).
Catalogue: ht-con-chevalley-eilenberg-complex-3. -/
theorem chevalleyEilenbergDifferential_one_apply
    (f : cochain R L (TrivialLieModule R L M) 1) (x y : L) :
    differential R L (TrivialLieModule R L M) 1 f ![x, y] = -f ![⁅x, y⁆] := by
  simp [differential, differentialAction, differentialBracket,
    AlternatingMap.alternatizeUncurryFin_apply, trivial_lie_zero]

/-- For an abelian Lie algebra the differential vanishes on 1-cochains.
Catalogue: ht-con-chevalley-eilenberg-complex-3. -/
theorem chevalleyEilenbergDifferential_one_of_abelian [IsLieAbelian L]
    (f : cochain R L (TrivialLieModule R L M) 1) :
    differential R L (TrivialLieModule R L M) 1 f = 0 := by
  ext m
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm, chevalleyEilenbergDifferential_one_apply, trivial_lie_zero,
    f.map_coord_zero 0 (by simp)]
  simp

/-- Every 0-cochain is a cocycle: `Z^0(𝔤; M) = M` (trivial action).
Catalogue: ht-def-lie-algebra-cohomology. -/
theorem chevalleyEilenbergCocycles_zero :
    cocycles R L (TrivialLieModule R L M) (fun _ => ⊤) 0 = ⊤ := by
  rw [cocycles, differential, differentialAction_trivialLieModule, LinearMap.ker_zero, inf_top_eq]

/-- A 1-cochain is a cocycle iff it vanishes on brackets: `Z^1(𝔤; M) = Hom(𝔤/[𝔤, 𝔤], M)`.
Catalogue: ht-def-lie-algebra-cohomology. -/
theorem mem_chevalleyEilenbergCocycles_one_iff (f : cochain R L (TrivialLieModule R L M) 1) :
    f ∈ cocycles R L (TrivialLieModule R L M) (fun _ => ⊤) 1 ↔ ∀ x y : L, f ![⁅x, y⁆] = 0 := by
  rw [cocycles, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro h x y
    have := congrArg (fun g => g ![x, y]) h.2
    simpa [chevalleyEilenbergDifferential_one_apply] using this
  · intro h
    refine ⟨Submodule.mem_top, ?_⟩
    ext m
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm, chevalleyEilenbergDifferential_one_apply]
    simp [h]

/-- There are no 1-coboundaries (the differential vanishes on `C^0`), so `H^1 = Z^1`.
Catalogue: ht-def-lie-algebra-cohomology. -/
theorem chevalleyEilenbergCoboundaries_one :
    coboundaries R L (TrivialLieModule R L M) (fun _ => ⊤) 1 = ⊥ := by
  ext f
  simp only [coboundaries, differential, differentialAction_trivialLieModule, Submodule.map_zero,
    Submodule.mem_inf, Submodule.mem_top, true_and, Submodule.mem_comap, Submodule.mem_bot]
  constructor
  · intro h
    ext m
    simpa using congrArg (fun g => g m) h
  · rintro rfl
    rfl

/-- The differential of an `n`-cochain, when alternating, is an `(n+1)`-coboundary.
Catalogue: ht-def-lie-algebra-cohomology. -/
theorem mem_chevalleyEilenbergCoboundaries_of_eq (n : ℕ)
    (g : cochain R L (TrivialLieModule R L M) n) (F : cochain R L (TrivialLieModule R L M) (n + 1))
    (h : F.toMultilinearMap = differential R L (TrivialLieModule R L M) n g) :
    F ∈ coboundaries R L (TrivialLieModule R L M) (fun _ => ⊤) (n + 1) :=
  Submodule.mem_inf.2 ⟨Submodule.mem_top, Submodule.mem_comap.mpr
    (Submodule.mem_map.mpr ⟨g, Submodule.mem_top, h.symm⟩)⟩

end AlgebraicGeometry.FormalModuli.Sanity
