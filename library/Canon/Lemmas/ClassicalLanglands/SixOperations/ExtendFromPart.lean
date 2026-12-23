import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Extensions from parts of a space, and shifted modules

The extension from the whole space is the identity, and a module placed in degree zero and shifted
by `n` has its only homology in degree `-n`. The two closed points of the spectrum of `ℚ × ℚ` give
a space with two parts.

## Main definitions

* `ClassicalLanglands.extendFromTopIso`: `j_* j^*` for the whole space is the identity.
* `ClassicalLanglands.twoPointPart`: the two parts of the spectrum of `ℚ × ℚ`.
-/

universe w u v

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

lemma resHom_le_refl (M : SheafOfModules.{u} R) {V : Opens X} (x : M.val.obj (op V)) :
    resHom M (le_refl V) x = x :=
  (congrArg (fun g => M.val.presheaf.map g x) (Subsingleton.elim _ (𝟙 (op V)))).trans
    (ConcreteCategory.congr_hom (M.val.presheaf.map_id (op V)) x)

lemma isIso_extendFromOpenUnit_top (M : SheafOfModules.{u} R) :
    IsIso ((extendFromOpenUnit (⊤ : Opens X) R).app M) := by
  refine ⟨homOfApp (M := (extendFromOpen ⊤ R).obj M) (N := M)
    (fun V => resHom M (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V))
    (fun {V V'} h (x : M.val.obj (op (⊤ ⊓ V))) =>
      (resHom_resHom M (le_inf le_top le_rfl : V' ≤ ⊤ ⊓ V') (inf_le_inf_left ⊤ h) x).trans
        (resHom_resHom M h (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V) x).symm)
    (fun V r (x : M.val.obj (op (⊤ ⊓ V))) => (resHom_smul M _ (R.obj.map (homOfLE (inf_le_right : ⊤ ⊓ V ≤ V)).op r) x).trans
      ?_), ?_, ?_⟩
  · congr 1
    rw [← ConcreteCategory.comp_apply, ← R.obj.map_comp]
    exact (congrArg (fun g => R.obj.map g r) (Subsingleton.elim _ (𝟙 (op V)))).trans
      (ConcreteCategory.congr_hom (R.obj.map_id (op V)) r)
  · exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun (x : M.val.obj V) =>
        (resHom_resHom M _ _ x).trans (resHom_le_refl R M x)
  · exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun (x : M.val.obj (op (⊤ ⊓ V.unop))) =>
        (resHom_resHom M _ _ x).trans (resHom_le_refl R M x)

/-- The extension from the whole space is the identity. -/
def extendFromTopIso : 𝟭 (SheafOfModules.{u} R) ≅ extendFromOpen (⊤ : Opens X) R :=
  haveI := isIso_extendFromOpenUnit_top R
  haveI : IsIso (extendFromOpenUnit (⊤ : Opens X) R) := NatIso.isIso_of_isIso_app _
  asIso (extendFromOpenUnit ⊤ R)

section Homology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A functor isomorphic to the identity induces the identity on derived categories. -/
def mapDerivedCategoryIdIso (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (e : 𝟭 C ≅ F) :
    F.mapDerivedCategory ≅ 𝟭 (DerivedCategory C) :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) DerivedCategory.Q
      (𝟭 (DerivedCategory C)) := ⟨Functor.rightUnitor _⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
    (Functor.isoWhiskerRight ((NatIso.mapHomologicalComplex e.symm _) ≪≫
      Functor.mapHomologicalComplexIdIso C _) _ ≪≫ Functor.leftUnitor _)

/-- A module in degree zero shifted by `n` has homology the module in degree `-n`. -/
theorem nonempty_homology_single_shift (M : C) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor C (-n)).obj
      (((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧) ≅ M) :=
  ⟨(DerivedCategory.homologyFunctor C (-n)).mapIso
      (((DerivedCategory.singleFunctors C).shiftIso n (-n) 0 (add_neg_cancel n)).app M) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C (-n)).app M⟩

/-- A module in degree zero shifted by `n` has no homology outside degree `-n`. -/
theorem isZero_homology_single_shift (M : C) (n i : ℤ) (hi : i ≠ -n) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj
      (((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧)) := by
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor C i).mapIso
    (((DerivedCategory.singleFunctors C).shiftIso n (-n) 0 (add_neg_cancel n)).app M))
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ (-n) i h
  · exact DerivedCategory.isZero_of_isLE _ (-n) i h

end Homology

section Biproduct

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]
  (H : C ⥤ D) [H.Additive] {J : Type} [Finite J] (G : J → C) [HasBiproduct G]

/-- An additive functor kills a finite sum when it kills each summand. -/
theorem isZero_map_biproduct (h : ∀ j, IsZero (H.obj (G j))) : IsZero (H.obj (⨁ G)) := by
  have : Fintype J := Fintype.ofFinite J
  refine (IsZero.iff_id_eq_zero _).2 (((H.map_id _).symm.trans
    (congrArg H.map (biproduct.total (f := G)).symm)).trans ?_)
  rw [Functor.map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Functor.map_comp, (h j).eq_of_tgt (H.map (biproduct.π G j)) 0, zero_comp]

/-- An additive functor that kills all summands but one sees only that summand. -/
theorem nonempty_map_biproduct_iso (j₀ : J) (h : ∀ j, j ≠ j₀ → IsZero (H.obj (G j))) :
    Nonempty (H.obj (⨁ G) ≅ H.obj (G j₀)) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have key : H.map (biproduct.π G j₀ ≫ biproduct.ι G j₀) = H.map (𝟙 (⨁ G)) := by
    refine Eq.trans ?_ (congrArg H.map (biproduct.total (f := G)))
    rw [Functor.map_sum, Finset.sum_eq_single j₀]
    · exact fun j _ hj => by
        rw [Functor.map_comp, (h j hj).eq_of_tgt (H.map (biproduct.π G j)) 0, zero_comp]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  exact ⟨{ hom := H.map (biproduct.π G j₀), inv := H.map (biproduct.ι G j₀)
           hom_inv_id := by rw [← H.map_comp, key, H.map_id]
           inv_hom_id := by rw [← H.map_comp, biproduct.ι_π_self, H.map_id] }⟩

end Biproduct

section TwoPoints

/-- The two parts of the spectrum of `ℚ × ℚ`, cut out by the two idempotents. -/
def twoPointPart (b : Bool) : Opens (Spec (CommRingCat.of (ℚ × ℚ))).toTopCat :=
  PrimeSpectrum.basicOpen (cond b (1, 0) (0, 1) : ℚ × ℚ)

theorem compactSpace_twoPoint : CompactSpace (Spec (CommRingCat.of (ℚ × ℚ))).toTopCat :=
  inferInstanceAs (CompactSpace (PrimeSpectrum (ℚ × ℚ)))

theorem twoPointPart_inf : Pairwise fun a b => twoPointPart a ⊓ twoPointPart b = ⊥ := by
  intro a b h
  refine (PrimeSpectrum.basicOpen_mul _ _).symm.trans ?_
  have e : (cond a (1, 0) (0, 1) : ℚ × ℚ) * cond b (1, 0) (0, 1) = 0 := by
    cases a <;> cases b <;> simp at h ⊢
  rw [e]
  exact PrimeSpectrum.basicOpen_zero

theorem iSup_twoPointPart : ⨆ b, twoPointPart b = ⊤ := by
  refine eq_top_iff.2 fun (p : PrimeSpectrum (ℚ × ℚ)) _ => Opens.mem_iSup.2 ?_
  by_contra h
  push Not at h
  refine p.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e : ((1, 0) : ℚ × ℚ) + (0, 1) = 1 := by simp
  rw [← e]
  exact p.asIdeal.add_mem (not_not.1 (h true)) (not_not.1 (h false))

theorem twoPointPart_ne_bot (b : Bool) : twoPointPart b ≠ ⊥ := fun h => by
  have h' : IsNilpotent (cond b (1, 0) (0, 1) : ℚ × ℚ) :=
    PrimeSpectrum.basicOpen_eq_bot_iff _ |>.1 h
  obtain ⟨n, hn⟩ := h'
  cases b <;> simp [Prod.ext_iff] at hn

/-- A non-empty open of a scheme carries a non-zero function. -/
theorem nontrivial_unit_sections {X : Scheme.{u}} {U : X.Opens} (hU : U ≠ ⊥) :
    Nontrivial ((SheafOfModules.unit.{u} X.ringCatSheaf).val.obj (op U)) :=
  haveI : Nonempty U := ((Opens.ne_bot_iff_nonempty U).1 hU).to_subtype
  inferInstanceAs (Nontrivial Γ(X, U))

/-- The sections of a module over the empty open are trivial. -/
theorem subsingleton_sections_of_eq_bot {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (M : SheafOfModules.{u} R) {V : Opens X}
    (hV : V = ⊥) : Subsingleton (M.val.obj (op V)) :=
  ⟨fun a b => TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩
    (fun i : PEmpty.{1} => i.elim) _ (fun i => i.elim)
    (fun y hy => (hV ▸ hy : y ∈ (⊥ : Opens X)).elim) a b fun i => i.elim⟩

end TwoPoints

end ClassicalLanglands
