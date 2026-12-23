import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution

/-!
# Čech computation of the vanishing of cohomology on an open

For a finite cover of a separated scheme by affine opens `U i` and an open `W` meeting each of
them in an affine open, the cohomology of a quasi-coherent module over `W` vanishes in a positive
degree if and only if the Čech complex of sections over `W` is exact there.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [X.IsSeparated] {ι : Type} {U : ι → X.Opens} {W : X.Opens}

/-- Intersections of nonempty subfamilies meet `W` in affine opens if each member does. -/
lemma isAffineOpen_finsetInf_inf (hW : ∀ i, IsAffineOpen (U i ⊓ W)) {s : Finset ι}
    (hs : s.Nonempty) : IsAffineOpen (s.inf U ⊓ W) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hW a
  | cons a s ha hs ih =>
    rw [Finset.inf_cons, inf_inf_distrib_right]
    exact (hW a).inf ih

variable [LinearOrder ι] [Fintype ι] (M : X.Modules) [M.IsQuasicoherent]

/-- Vanishing of cohomology over `W` is exactness of the Čech complex of sections over `W`. -/
theorem forall_openCohomology_eq_zero_iff_cech (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) (hW : ∀ i, IsAffineOpen (U i ⊓ W)) (n : ℕ) :
    (∀ α : openCohomology W M (n + 1), α = 0) ↔
      ∀ s : ↑(FinsetComplex.obj (cechSectionsSystem U M W) (n + 1)),
        FinsetComplex.d (cechSectionsSystem U M W) (n + 1) s = 0 →
          ∃ t, FinsetComplex.d (cechSectionsSystem U M W) n t = s := by
  have := (exact_cechAugmentation M hU).2
  have hterm (k : ℕ) : ((cechComplex U M).X k).IsAcyclicOn W :=
    isAcyclicOn_pi fun s : FinsetComplex.Simplex ι k ↦ by
      have hs : s.1.Nonempty := Finset.card_pos.mp (by omega)
      exact isAcyclicOn_extendOpen (isAffineOpen_finsetInf haff hs) M
        (isAffineOpen_finsetInf_inf hW hs)
  refine (forall_openCohomology_eq_zero_iff (cechAugmentation U M) (cechAugmentation_comp_d U M)
    (exact_cechAugmentation M hU).1 (exact_cechComplex M hU) hterm n).trans
      ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h ((cechObjEquiv U M W (n + 1)).inv s) (by
      apply (ConcreteCategory.bijective_of_isIso (cechObjEquiv U M W (n + 1 + 1)).hom).injective
      refine (cechObjEquiv_d U M W (n + 1) _).trans ?_
      rw [Iso.inv_hom_id_apply, map_zero]
      exact hs)
    refine ⟨(cechObjEquiv U M W n).hom t, ?_⟩
    rw [← cechObjEquiv_d, ht, Iso.inv_hom_id_apply]
  · obtain ⟨t, ht⟩ := h ((cechObjEquiv U M W (n + 1)).hom s)
      ((cechObjEquiv_d U M W (n + 1) s).symm.trans ((congrArg _ hs).trans (map_zero _)))
    refine ⟨(cechObjEquiv U M W n).inv t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (cechObjEquiv U M W (n + 1)).hom).injective
    refine (cechObjEquiv_d U M W n _).trans ?_
    rw [Iso.inv_hom_id_apply]
    exact ht

end AlgebraicGeometry.Scheme.Modules
