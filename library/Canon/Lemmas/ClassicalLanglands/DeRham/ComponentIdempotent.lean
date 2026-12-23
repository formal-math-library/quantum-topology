import Canon.ClassicalLanglands.DModule.Dimension
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The idempotents of the parts of each dimension

Differential operators commute with idempotent functions, so an idempotent function acts on `O_X`
as an endomorphism of left `D_X`-modules. On a smooth scheme the function which is one on the part
of dimension `n` and zero on the others is such an idempotent, and these endomorphisms are
orthogonal, with sum the identity when only finitely many dimensions occur.

## Main results

* `DerivedGeometry.IsDifferentialOperatorLE.map_idempotent_smul`: operators commute with
  idempotents.
* `ClassicalLanglands.sum_dimensionProjection`: the endomorphisms sum to the identity.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DerivedGeometry.IsDifferentialOperatorLE

variable {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- Differential operators commute with idempotents. -/
theorem map_idempotent_smul {e : A} (he : IsIdempotentElem e) :
    ∀ {n : ℕ} {P : M →ₗ[k] N}, IsDifferentialOperatorLE A n P → ∀ m, P (e • m) = e • P m
  | 0, _, hP, m => hP e m
  | n + 1, P, hP, m => by
    have hD := fun m => map_idempotent_smul he (hP e) m
    have h1 := hD m
    simp only [scalarCommutator_apply, smul_sub, smul_smul, he.eq] at h1
    have h2 : P (e • m) - e • P m = P (e • e • m) - e • P (e • m) + (e • P (e • m) - e • P m) := by
      rw [smul_smul, he.eq]; abel
    rw [smul_smul, he.eq] at h2
    have h3 : e • P (e • m) = e • P m := by
      have := congrArg (e • ·) h1
      simp only [smul_sub, smul_smul, he.eq, sub_self] at this
      exact sub_eq_zero.1 this.symm
    rw [h3, sub_self, sub_eq_zero] at h1
    exact h1

end DerivedGeometry.IsDifferentialOperatorLE

namespace ClassicalLanglands

open DerivedGeometry

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- An idempotent function acting on `O_X` by multiplication, as a map of left `D_X`-modules. -/
def idempotentProjection {e : Γ(X.left, ⊤)} (he : IsIdempotentElem e) :
    structureModule X ⟶ structureModule X :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (AddMonoidHom.mulLeft (show Γ(X.left, U.unop) from restrictSections X le_top e))
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (s : Γ(X.left, U.unop)) => by
        change restrictSections X le_top e * restrictSections X i.unop.le s =
          restrictSections X i.unop.le (restrictSections X le_top e * s)
        rw [map_mul, restrictSections_restrictSections]) }
    fun U P (s : Γ(X.left, U.unop)) => by
      change restrictSections X le_top e * P.1 ⟨U.unop, le_rfl⟩ s =
        P.1 ⟨U.unop, le_rfl⟩ (restrictSections X le_top e * s)
      choose W hxW n hn using P.2.2
      refine X.left.sheaf.eq_of_locally_eq' (fun x : U.unop => W x.1 x.2 ⊓ U.unop) U.unop
        (fun x => homOfLE inf_le_right) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx, hx⟩) _ _
        fun x => ?_
      change restrictSections X inf_le_right (restrictSections X le_top e * _) =
        restrictSections X inf_le_right (P.1 ⟨U.unop, le_rfl⟩ (restrictSections X le_top e * s))
      rw [map_mul, P.2.1 ⟨U.unop, le_rfl⟩ ⟨W x.1 x.2 ⊓ U.unop, inf_le_right⟩ inf_le_right,
        P.2.1 ⟨U.unop, le_rfl⟩ ⟨W x.1 x.2 ⊓ U.unop, inf_le_right⟩ inf_le_right, map_mul,
        restrictSections_restrictSections]
      exact (IsDifferentialOperatorLE.map_idempotent_smul (he.map _)
        (hn x.1 x.2 ⟨W x.1 x.2 ⊓ U.unop, inf_le_right⟩ inf_le_left) _).symm⟩

theorem idempotentProjection_app {e : Γ(X.left, ⊤)} (he : IsIdempotentElem e) (U : X.left.Opens)
    (s : Γ(X.left, U)) :
    ((idempotentProjection X he).val.app (op U)).hom s = restrictSections X le_top e * s :=
  rfl

end ClassicalLanglands

namespace ClassicalLanglands

open DerivedGeometry

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

attribute [local instance] sectionsAlgebra

theorem existsUnique_dimensionFunction (n : ℕ) :
    ∃! e : Γ(X.left, ⊤), ∀ (m : ℕ) (V : X.left.Opens), V ≤ dimensionLocus X m →
      restrictSections X le_top e = (if m = n then 1 else 0 : Γ(X.left, V)) := by
  classical
  have hcomp : TopCat.Presheaf.IsCompatible X.left.presheaf (dimensionLocus X)
      fun m => (if m = n then 1 else 0 : Γ(X.left, dimensionLocus X m)) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have : dimensionLocus X i ⊓ dimensionLocus X j = ⊥ :=
        Opens.ext (Set.eq_empty_of_forall_notMem fun x hx => hij
          (dimensionLocus_unique hx.1 hx.2))
      have hs : Subsingleton Γ(X.left, dimensionLocus X i ⊓ dimensionLocus X j) := by
        rw [this]; infer_instance
      exact hs.elim _ _
  have hcover : (⊤ : X.left.Opens) ≤ iSup (dimensionLocus X) := fun x hx => by
    obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) hx
    exact Opens.mem_iSup.2 ⟨m, (hV hxV).2⟩
  obtain ⟨e, he, huniq⟩ := X.left.sheaf.existsUnique_gluing' (dimensionLocus X) ⊤
    (fun m => homOfLE le_top) hcover _ hcomp
  refine ⟨e, fun m V hV => ?_, fun e' he' => huniq e' fun m => he' m _ le_rfl⟩
  have := congrArg (restrictSections X hV) (he m)
  simp only [apply_ite (restrictSections X hV), map_one, map_zero] at this
  exact (restrictSections_restrictSections X le_top hV e).symm.trans this

/-- The function which is one on the part of dimension `n` and zero on the others. -/
def dimensionFunction (n : ℕ) : Γ(X.left, ⊤) :=
  (existsUnique_dimensionFunction X n).exists.choose

theorem dimensionFunction_restrict (n : ℕ) {m : ℕ} {V : X.left.Opens}
    (hV : V ≤ dimensionLocus X m) :
    restrictSections X le_top (dimensionFunction X n) = (if m = n then 1 else 0 : Γ(X.left, V)) :=
  (existsUnique_dimensionFunction X n).exists.choose_spec m V hV

theorem functions_ext {f g : Γ(X.left, ⊤)}
    (h : ∀ m, restrictSections X le_top f =
      (restrictSections X le_top g : Γ(X.left, dimensionLocus X m))) : f = g := by
  refine X.left.sheaf.eq_of_locally_eq' (dimensionLocus X) ⊤ (fun m => homOfLE le_top)
    (fun x hx => ?_) f g h
  obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) hx
  exact Opens.mem_iSup.2 ⟨m, (hV hxV).2⟩

theorem dimensionFunction_mul (n m : ℕ) :
    dimensionFunction X n * dimensionFunction X m =
      if n = m then dimensionFunction X n else 0 := by
  classical
  refine functions_ext X fun l => ?_
  by_cases hnm : n = m
  · subst hnm
    simp only [if_true, map_mul, dimensionFunction_restrict X _ le_rfl]
    split_ifs <;> simp
  · simp only [if_neg hnm, map_mul, map_zero, dimensionFunction_restrict X _ le_rfl]
    split_ifs <;> simp
    omega

theorem isIdempotentElem_dimensionFunction (n : ℕ) :
    IsIdempotentElem (dimensionFunction X n) :=
  (dimensionFunction_mul X n n).trans (if_pos rfl)

/-- Multiplication on `O_X` by the indicator function of the part of dimension `n`. -/
def dimensionProjection (n : ℕ) : structureModule X ⟶ structureModule X :=
  idempotentProjection X (isIdempotentElem_dimensionFunction X n)

theorem structureEnd_ext {f g : structureModule X ⟶ structureModule X}
    (h : ∀ (U : X.left.Opens) (s : Γ(X.left, U)),
      ((f.val.app (op U)).hom s : Γ(X.left, U)) = (g.val.app (op U)).hom s) : f = g :=
  SheafOfModules.Hom.ext (PresheafOfModules.Hom.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun s => h U.unop s)))

/-- The projections are orthogonal. -/
theorem dimensionProjection_comp (n m : ℕ) :
    dimensionProjection X n ≫ dimensionProjection X m =
      if n = m then dimensionProjection X n else 0 := by
  refine structureEnd_ext X fun U s => ?_
  have key : restrictSections X le_top (dimensionFunction X m) *
      (restrictSections X le_top (dimensionFunction X n) * s) =
      restrictSections X le_top (dimensionFunction X m * dimensionFunction X n) * s := by
    rw [map_mul, mul_assoc]
  refine key.trans ?_
  rw [mul_comm (dimensionFunction X m), dimensionFunction_mul]
  by_cases h : n = m
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, map_zero, zero_mul]
    rfl

theorem exists_dimensionLocus_le [QuasiCompact X.hom] :
    ∃ s : Finset ℕ, ∀ m, m ∉ s → dimensionLocus X m = ⊥ := by
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 inferInstance
  have hcover : (Set.univ : Set X.left) ⊆ ⋃ m, (dimensionLocus X m : Set X.left) := fun x _ => by
    obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
    exact Set.mem_iUnion.2 ⟨m, (hV hxV).2⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun m => (dimensionLocus X m).2) hcover
  refine ⟨s, fun m hm => Opens.ext (Set.eq_empty_of_forall_notMem fun x hx => ?_)⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact hm (dimensionLocus_unique hx hxi ▸ hi)

/-- When only finitely many dimensions occur the projections sum to the identity. -/
theorem sum_dimensionProjection {s : Finset ℕ} (hs : ∀ m, m ∉ s → dimensionLocus X m = ⊥) :
    ∑ m ∈ s, dimensionProjection X m = 𝟙 (structureModule X) := by
  classical
  refine structureEnd_ext X fun U a => ?_
  have hsum : ∀ t : Finset ℕ, (((∑ m ∈ t, dimensionProjection X m).val.app (op U)).hom a :
      Γ(X.left, U)) = restrictSections X le_top (∑ m ∈ t, dimensionFunction X m) * a := by
    intro t
    induction t using Finset.induction with
    | empty => exact ((congrArg (· * a) (map_zero (restrictSections X le_top))).trans
        (zero_mul a)).symm
    | insert m t hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm]
      refine Eq.trans ?_ ((congrArg (· * a) (map_add _ _ _)).trans (add_mul _ _ a)).symm
      exact congrArg (fun z : Γ(X.left, U) =>
        restrictSections X le_top (dimensionFunction X m) * a + z) ih
  rw [hsum]
  have hone : ∑ m ∈ s, dimensionFunction X m = 1 := by
    refine functions_ext X fun l => ?_
    rw [map_sum, map_one]
    simp only [dimensionFunction_restrict X _ le_rfl]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have : Subsingleton Γ(X.left, dimensionLocus X l) := by rw [hs l h]; infer_instance
      exact this.elim _ _
  rw [hone, map_one]
  exact one_mul (show Γ(X.left, U) from a)

end ClassicalLanglands

end
