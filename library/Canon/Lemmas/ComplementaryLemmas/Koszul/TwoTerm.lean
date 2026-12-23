import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The Koszul complex of one endomorphism

For an endomorphism `a` of an object `M` the complex `M ⟶ M` in degrees `-1` and `0`, with
differential `a`, has a contraction of its endomorphism `a`. If `a` is a monomorphism of an abelian
category, the projection of this complex to the cokernel of `a`, in degree `0`, is a
quasi-isomorphism.

## Main definitions and results

* `ComplementaryLemmas.KoszulTwoTerm.twoTerm a`: the complex.
* `ComplementaryLemmas.KoszulTwoTerm.contraction a`: the identity of `M` as a map from degree `0` to
  degree `-1`.
* `ComplementaryLemmas.KoszulTwoTerm.nullHomotopy a c`: the homotopy from `c` times `a` to zero.
* `ComplementaryLemmas.KoszulTwoTerm.projection a p`: the map to an object in degree `0` that a map
  `p : M ⟶ N` with `a ≫ p = 0` induces.
* `ComplementaryLemmas.KoszulTwoTerm.quasiIso_map_projection`: it is a quasi-isomorphism if `a` is a
  monomorphism and `p` a cokernel of it, also after an additive functor to an abelian category.
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.KoszulTwoTerm

variable {C : Type*} [Category* C]

theorem rel_neg_one_zero : (ComplexShape.up ℤ).Rel (-1) 0 := rfl

section Preadditive

variable [Preadditive C] [HasZeroObject C] {M : C} (a : M ⟶ M)

/-- The complex `M ⟶ M` in degrees `-1` and `0` with differential `a`. -/
def twoTerm : CochainComplex C ℤ :=
  HomologicalComplex.double a rel_neg_one_zero

/-- The object in degree `-1` is `M`. -/
def isoNegOne : (twoTerm a).X (-1) ≅ M :=
  HomologicalComplex.doubleXIso₀ a rel_neg_one_zero

/-- The object in degree `0` is `M`. -/
def isoZero : (twoTerm a).X 0 ≅ M :=
  HomologicalComplex.doubleXIso₁ a rel_neg_one_zero (by decide)

theorem d_neg_one_zero : (twoTerm a).d (-1) 0 = (isoNegOne a).hom ≫ a ≫ (isoZero a).inv :=
  HomologicalComplex.double_d _ _ (by decide)

theorem d_eq_zero {i : ℤ} (hi : i ≠ -1) (j : ℤ) : (twoTerm a).d i j = 0 :=
  HomologicalComplex.double_d_eq_zero₀ _ _ _ _ hi

theorem isZero_X {i : ℤ} (h₀ : i ≠ 0) (h₁ : i ≠ -1) : IsZero ((twoTerm a).X i) :=
  HomologicalComplex.isZero_double_X _ _ i h₁ h₀

/-- The identity of `M`, as a map from degree `0` to degree `-1`, and zero in all other degrees. -/
def contraction (i j : ℤ) : (twoTerm a).X i ⟶ (twoTerm a).X j :=
  if h : i = 0 ∧ j = -1 then
    eqToHom (by rw [h.1]) ≫ (isoZero a).hom ≫ (isoNegOne a).inv ≫ eqToHom (by rw [h.2])
  else 0

theorem contraction_zero_neg_one :
    contraction a 0 (-1) = (isoZero a).hom ≫ (isoNegOne a).inv := by
  simp [contraction]

theorem contraction_eq_zero {i j : ℤ} (h : ¬(i = 0 ∧ j = -1)) : contraction a i j = 0 :=
  dif_neg h

theorem contraction_comp (i j l : ℤ) : contraction a i j ≫ contraction a j l = 0 := by
  by_cases h : i = 0 ∧ j = -1
  · rw [contraction_eq_zero a (i := j) (by lia), comp_zero]
  · rw [contraction_eq_zero a h, zero_comp]

/-- If an endomorphism of the complex is `c` times `a` in both degrees, then `c` times the
contraction is a homotopy from it to zero. -/
def nullHomotopy {k : Type*} [CommRing k] [Linear k C] (c : k) (f : twoTerm a ⟶ twoTerm a)
    (h₀ : f.f 0 = c • (isoZero a).hom ≫ a ≫ (isoZero a).inv)
    (h₁ : f.f (-1) = c • (isoNegOne a).hom ≫ a ≫ (isoNegOne a).inv) : Homotopy f 0 where
  hom i j := c • contraction a i j
  zero i j hij := by
    rw [contraction_eq_zero, smul_zero]
    rintro ⟨rfl, rfl⟩
    exact hij rfl
  comm i := by
    rw [HomologicalComplex.zero_f_apply, add_zero]
    by_cases hi₀ : i = 0
    · subst hi₀
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl), prevD_eq _ rel_neg_one_zero,
        d_eq_zero a (by decide), zero_comp, zero_add, contraction_zero_neg_one, d_neg_one_zero, h₀]
      simp
    by_cases hi₁ : i = -1
    · subst hi₁
      rw [dNext_eq _ rel_neg_one_zero, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) from rfl),
        contraction_eq_zero a (i := -1) (j := -2) (by decide), smul_zero, zero_comp, add_zero,
        contraction_zero_neg_one, d_neg_one_zero, h₁]
      simp
    · exact (isZero_X a hi₀ hi₁).eq_of_src _ _

/-- The map from the complex to an object `N` in degree `0` given by a map `p : M ⟶ N` that kills
the image of `a`. -/
def projection {N : C} (p : M ⟶ N) (hp : a ≫ p = 0) :
    twoTerm a ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N :=
  HomologicalComplex.mkHomToSingle ((isoZero a).hom ≫ p) fun i hi => by
    obtain rfl : i = -1 := by simpa [eq_neg_iff_add_eq_zero] using hi
    rw [d_neg_one_zero]
    simp [hp]

theorem projection_f_zero {N : C} (p : M ⟶ N) (hp : a ≫ p = 0) :
    (projection a p hp).f 0 = (isoZero a).hom ≫ p ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv := by
  simp [projection]

theorem contraction_comp_projection {N : C} (p : M ⟶ N) (hp : a ≫ p = 0) (i j : ℤ) :
    contraction a i j ≫ (projection a p hp).f j = 0 := by
  by_cases h : i = 0 ∧ j = -1
  · obtain ⟨rfl, rfl⟩ := h
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N (-1)
      (by decide)).eq_of_tgt _ _
  · rw [contraction_eq_zero _ h, zero_comp]

/-- If all maps from `N` to `M` are zero, then the maps from `N` to the complex `M ⟶ M` have no
cohomology, so the projection to `N` is no resolution in the sense of the groups of maps. -/
theorem not_quasiIsoAt_coyoneda_projection {N : C} (p : M ⟶ N) (hp : a ≫ p = 0)
    (hM : ∀ f : N ⟶ M, f = 0) (hN : ¬ IsZero N) :
    ¬ QuasiIsoAt (((preadditiveCoyoneda.obj (Opposite.op N)).mapHomologicalComplex _).map
      (projection a p hp)) 0 := by
  intro h
  let G := preadditiveCoyoneda.obj (Opposite.op N)
  have h₀ : Subsingleton (N ⟶ (twoTerm a).X 0) := ⟨fun f g => by
    rw [← cancel_mono (isoZero a).hom, hM (f ≫ _), hM (g ≫ _)]⟩
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (G.obj
      (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N).X i)) :=
    G.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N i hi)
  have he := (exactAt_iff_of_quasiIsoAt ((G.mapHomologicalComplex _).map (projection a p hp)) 0).1
    (HomologicalComplex.ExactAt.of_isZero
      (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (N ⟶ (twoTerm a).X 0))))
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)] at he
  have h₁ : Subsingleton (N ⟶ ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N).X 0) :=
    AddCommGrpCat.subsingleton_of_isZero (he.isZero_of_both_zeros
      ((hz (-1) (by decide)).eq_of_src _ _) ((hz 1 (by decide)).eq_of_tgt _ _))
  refine hN ((IsZero.iff_id_eq_zero _).2 ?_)
  have e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N
  rw [← e.inv_hom_id, Subsingleton.elim e.inv 0, zero_comp]

end Preadditive

section Abelian

variable [Preadditive C] [HasZeroObject C] {M N : C} (a : M ⟶ M) (p : M ⟶ N) (hp : a ≫ p = 0)

/-- Let `F` be an additive functor to an abelian category. If `F a` is a monomorphism with cokernel
`F p`, then `F` of the complex `M ⟶ M` is a resolution of `F N`. -/
theorem quasiIso_map_projection {B : Type*} [Category* B] [Abelian B] (F : C ⥤ B) [F.Additive]
    [Mono (F.map a)] (hF : F.map a ≫ F.map p = 0)
    (hc : IsColimit (CokernelCofork.ofπ (F.map p) hF)) :
    QuasiIso ((F.mapHomologicalComplex _).map (projection a p hp)) := by
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (F.obj
      (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N).X i)) :=
    F.map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N i hi)
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros']
    rotate_left
    · exact (congrArg F.map (d_eq_zero a (by decide) 1)).trans (F.map_zero _ _)
    · exact (hz (-1) (by decide)).eq_of_src _ _
    · exact (hz 1 (by decide)).eq_of_tgt _ _
    have hepi : Epi (F.map p) := Cofork.IsColimit.epi hc
    have hS : (ShortComplex.mk (F.map a) (F.map p) hF).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ hc
    refine ⟨(ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (F.mapIso (isoNegOne a))
      (F.mapIso (isoZero a))
      (F.mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N)) ?_ ?_)).2 hS, ?_⟩
    · change F.map (isoNegOne a).hom ≫ F.map a =
        F.map ((twoTerm a).d (-1) 0) ≫ F.map (isoZero a).hom
      rw [← F.map_comp, ← F.map_comp, d_neg_one_zero]
      simp
    · change F.map (isoZero a).hom ≫ F.map p = F.map ((projection a p hp).f 0) ≫
        F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom
      rw [← F.map_comp, ← F.map_comp, projection_f_zero]
      simp
    · change Epi (F.map ((projection a p hp).f 0))
      rw [projection_f_zero, F.map_comp, F.map_comp]
      infer_instance
  · rw [quasiIsoAt_iff_exactAt _ _ ?_]
    · exact HomologicalComplex.ExactAt.of_isZero (hz i hi)
    · by_cases hi₁ : i = -1
      · subst hi₁
        rw [HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)]
        have : Mono (F.map ((twoTerm a).d (-1) 0)) := by
          rw [d_neg_one_zero, F.map_comp, F.map_comp]
          infer_instance
        exact (ShortComplex.exact_iff_mono _
          ((F.map_isZero (isZero_X a (by decide) (by decide))).eq_of_src _ _)).2 this
      · exact HomologicalComplex.ExactAt.of_isZero (F.map_isZero (isZero_X a hi hi₁))

end Abelian

end ComplementaryLemmas.KoszulTwoTerm
