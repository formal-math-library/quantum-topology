import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Mathlib.Algebra.Homology.Double
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Tests for the complex of sheaves of homomorphisms

Out of the sheaf of rings in degree zero the complex is the target with the second action, so it
is acyclic for a contractible target and non-zero for a non-zero one in degree zero, as on
`Spec ℤ`, and the two-term complex of an identity gives it a non-zero differential.  Its degree-zero cocycles are the maps of complexes, it vanishes on the zero complex and
it keeps quasi-isomorphisms when the target is K-injective.
-/

namespace ClassicalLanglands.SheafHomComplexTests

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement
  SheafHomComplex AlgebraicGeometry

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- Out of `R` in degree zero the complex is the target, seen through the second map. -/
theorem nonempty_functor_unit_iso : Nonempty ((functor hcomm I).obj (op (unitComplex R)) ≅
    ((SheafOfModules.restrictScalars ψ).mapHomologicalComplex _).obj I) :=
  ⟨unitIso hcomm I⟩

/-- The complex of homomorphisms out of zero is zero. -/
theorem isZero_functor_zero (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hK : IsZero K) :
    IsZero ((functor hcomm I).obj (op K)) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun
      (z : Sections I K n φ U.unop) => HomComplex.Cochain.ext _ _ fun p q hpq => ?_)))
  exact ((HomologicalComplex.eval _ _ p).map_isZero hK).eq_of_src _ _

/-- On an open the cocycles of degree zero are the maps of complexes into the target. -/
theorem differential_eq_zero_iff {K : CochainComplex (SheafOfModules.{u} R) ℤ} (U : Opens T)
    (z : Sections I K 0 φ U) :
    ((((functor hcomm I).obj (op K)).d 0 1).val.app (op U) z : Sections I K 1 φ U) = 0 ↔
      ∃ f : K ⟶ target φ I U, HomComplex.Cochain.ofHom f = z :=
  ⟨fun h => ⟨(HomComplex.Cocycle.mk z 1 (zero_add 1) h).homOf,
      HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe _⟩,
    fun ⟨f, hf⟩ => hf ▸ HomComplex.δ_ofHom f⟩

/-- Into a target whose restriction of scalars is K-injective, quasi-isomorphisms go to
quasi-isomorphisms. -/
theorem quasiIso_functor_map
    [CochainComplex.IsKInjective (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I)]
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((functor hcomm I).map f.op) :=
  quasiIso_complexMap I hcomm f

/-- A contractible target gives an acyclic complex out of `R`. -/
theorem isZero_homology_functor_unit (h : Homotopy (𝟙 I) 0) (j : ℤ) :
    IsZero (((functor hcomm I).obj (op (unitComplex R))).homology j) := by
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ j).mapIso (unitIso hcomm I))
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine (HomologicalComplex.homologyMap_id _ _).symm.trans ?_
  refine Eq.trans ?_ ((((SheafOfModules.restrictScalars.{u} ψ).mapHomotopy h).homologyMap_eq j).trans
    ((congrArg (HomologicalComplex.homologyMap · j) (Functor.map_zero _ _ _)).trans
      (HomologicalComplex.homologyMap_zero _ _ _)))
  exact congrArg (HomologicalComplex.homologyMap · j)
    ((((SheafOfModules.restrictScalars.{u} ψ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map_id I).symm)

section SpecInt

/-- The structure sheaf of `Spec ℤ`. -/
abbrev intSheaf := (Spec (CommRingCat.of ℤ)).ringCatSheaf

local instance : HasBinaryBiproducts (SheafOfModules.{0} intSheaf) :=
  Abelian.hasBinaryBiproducts

theorem intSheaf_comm (U) (r s : intSheaf.obj.obj U) :
    (𝟙 intSheaf : intSheaf ⟶ intSheaf).hom.app U r * (𝟙 intSheaf : intSheaf ⟶ intSheaf).hom.app U s =
      (𝟙 intSheaf : intSheaf ⟶ intSheaf).hom.app U s *
        (𝟙 intSheaf : intSheaf ⟶ intSheaf).hom.app U r :=
  mul_comm (G := (Spec (CommRingCat.of ℤ)).presheaf.obj U) r s

/-- On `Spec ℤ` homomorphisms from `O` to `[O → O]` form an acyclic complex. -/
theorem isZero_homology_int_cone (j : ℤ) :
    IsZero (((functor intSheaf_comm (mappingCone (𝟙 (unitComplex intSheaf)))).obj
      (op (unitComplex intSheaf))).homology j) :=
  isZero_homology_functor_unit _ _ (mappingCone.homotopyToZeroOfId _) j

/-- On `Spec ℤ` homomorphisms from `O` to `O` do not vanish in degree zero. -/
theorem not_isZero_int_endomorphisms :
    ¬ IsZero (((functor intSheaf_comm (unitComplex intSheaf)).obj
      (op (unitComplex intSheaf))).X 0) := by
  intro h
  have h' : IsZero ((SheafOfModules.restrictScalars (𝟙 intSheaf)).obj
      ((unitComplex intSheaf).X 0)) :=
    h.of_iso ((HomologicalComplex.eval _ _ 0).mapIso
      (unitIso intSheaf_comm (unitComplex intSheaf))).symm
  have h'' : IsZero (SheafOfModules.unit intSheaf) :=
    (IsZero.of_iso h' ((SheafOfModules.restrictScalars (𝟙 intSheaf)).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _)).symm :
        IsZero ((SheafOfModules.restrictScalars (𝟙 intSheaf)).obj (SheafOfModules.unit intSheaf)))
  have := congrArg (fun f : SheafOfModules.unit intSheaf ⟶ SheafOfModules.unit intSheaf =>
    f.val.app (op ⊤) (1 : intSheaf.obj.obj (op ⊤))) (h''.eq_of_src (𝟙 _) 0)
  have e := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom
    (show (1 : Γ(Spec (CommRingCat.of ℤ), ⊤)) = 0 from this)
  rw [map_one, map_zero] at e
  exact one_ne_zero (α := ℤ) e

/-- The functions in degrees `-1` and `0`, joined by the identity. -/
abbrev intTwoTerm : CochainComplex (SheafOfModules.{0} intSheaf) ℤ :=
  HomologicalComplex.double (𝟙 (SheafOfModules.unit intSheaf))
    (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)

/-- The functions in degree zero as the target. -/
abbrev targetZero : SheafOfModules.{0} intSheaf :=
  (SheafOfModules.restrictScalars (𝟙 intSheaf)).obj ((unitComplex intSheaf).X 0)

/-- The function one as a section of the target. -/
def oneSection : targetZero.val.obj (op ⊤) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit intSheaf)).inv.val.app (op ⊤)
      (1 : (Spec (CommRingCat.of ℤ)).presheaf.obj (op ⊤))

lemma oneSection_ne_zero : oneSection ≠ 0 := fun h => by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit intSheaf)
  have : Nontrivial ((Spec (CommRingCat.of ℤ)).presheaf.obj (op ⊤)) :=
    (Scheme.ΓSpecIso
      (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.surjective.nontrivial
  have h₁ : e.hom.val.app (op ⊤) oneSection = (1 : (Spec (CommRingCat.of ℤ)).presheaf.obj (op ⊤)) :=
    congrArg (fun f : SheafOfModules.unit intSheaf ⟶ _ =>
      f.val.app (op ⊤) (1 : (Spec (CommRingCat.of ℤ)).presheaf.obj (op ⊤))) e.inv_hom_id
  exact one_ne_zero (α := (Spec (CommRingCat.of ℤ)).presheaf.obj (op ⊤))
    (h₁.symm.trans ((congrArg (e.hom.val.app (op ⊤)) h).trans
      (map_zero (e.hom.val.app (op ⊤)).hom)))

/-- The differential is not zero: the map from the second term of the two-term complex is not a
cocycle. -/
theorem d_twoTerm_ne_zero :
    ((functor intSheaf_comm (unitComplex intSheaf)).obj (op intTwoTerm)).d 0 1 ≠ 0 := by
  intro h
  let J := target (𝟙 intSheaf) (unitComplex intSheaf) ⊤
  let g : SheafOfModules.unit intSheaf ⟶ J.X 0 :=
    (unitSectionEquiv targetZero ⊤).symm oneSection
  have hg : g ≠ 0 := fun hg => oneSection_ne_zero
    (((unitSectionEquiv targetZero ⊤).apply_symm_apply oneSection).symm.trans
      ((congrArg (unitSectionEquiv targetZero ⊤) hg).trans (map_zero _)))
  let f : intTwoTerm.X 0 ⟶ J.X 0 :=
    (HomologicalComplex.doubleXIso₁ _ _ (by decide)).hom ≫ g
  let z : Sections (unitComplex intSheaf) intTwoTerm 0 (𝟙 intSheaf) ⊤ :=
    HomComplex.Cochain.mk fun p q hpq => if hp : p = 0 then
      eqToHom (by rw [hp]) ≫ f ≫ eqToHom (by rw [show q = 0 by omega]) else 0
  have hδ : HomComplex.δ 0 1 z = 0 :=
    DFunLike.congr_fun (congrArg (fun a : (_ : SheafOfModules _) ⟶ _ =>
      ModuleCat.Hom.hom (a.val.app (op ⊤))) h) z
  have hv := HomComplex.Cochain.congr_v hδ (-1) 0 rfl
  rw [HomComplex.δ_zero_cochain_v, HomComplex.Cochain.zero_v] at hv
  rw [show z.v (-1) (-1) (by omega) = 0 by simp [z], zero_comp, zero_sub, neg_eq_zero] at hv
  simp only [z, HomComplex.Cochain.mk_v, dif_pos, eqToHom_refl, Category.id_comp, Category.comp_id, f,
    HomologicalComplex.double_d _ _ (show (-1 : ℤ) ≠ 0 by decide), Category.assoc,
    Iso.inv_hom_id_assoc] at hv
  exact hg ((cancel_epi (HomologicalComplex.doubleXIso₀ _ _).hom).1 (hv.trans comp_zero.symm))

end SpecInt

end

end ClassicalLanglands.SheafHomComplexTests
