import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# The cohomology of the dual of a module near an open

The cohomology sheaves of the dual of a module, cut off to an open `U`, form contravariant additive
functors of the module which only see its stalks on `U` and have long exact sequences.

## Main definitions

* `ClassicalLanglands.chartDual`: these functors.

## Main results

* `ClassicalLanglands.isIso_chartDual_map`
* `ClassicalLanglands.exists_chartDual_sequence`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules

namespace CategoryTheory

/-- Composition with a map that the left adjoint inverts is bijective on maps into values of the
right adjoint. -/
private theorem Adjunction.bijective_precomp {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {M N : C} (f : M ⟶ N) [IsIso (F.map f)] (J : D) :
    Function.Bijective fun g : N ⟶ G.obj J => f ≫ g :=
  ⟨fun g g' h => (adj.homEquiv N J).symm.injective <| (cancel_epi (F.map f)).1 <|
    (adj.homEquiv_naturality_left_symm f g).symm.trans
      ((congrArg (adj.homEquiv M J).symm h).trans (adj.homEquiv_naturality_left_symm f g')),
  fun g => ⟨adj.homEquiv N J (inv (F.map f) ≫ (adj.homEquiv M J).symm g),
    (adj.homEquiv_naturality_left f _).symm.trans
      ((congrArg (adj.homEquiv M J) (IsIso.hom_inv_id_assoc _ _)).trans
        ((adj.homEquiv M J).apply_symm_apply g))⟩⟩

open CochainComplex HomComplex in
/-- When composition with a map of objects is bijective on maps into the term of degree `n`, it is
bijective on cochains of degree `n` from the objects in degree zero. -/
private theorem bijective_cochain_precomp_single {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] {M N : C} (f : M ⟶ N) {K : CochainComplex C ℤ} {n : ℤ}
    (hf : Function.Bijective fun g : N ⟶ K.X n => f ≫ g) :
    Function.Bijective fun z : Cochain ((singleFunctor C 0).obj N) K n =>
      (Cochain.ofHom ((singleFunctor C 0).map f)).comp z (zero_add n) := by
  let eN := Cochain.fromSingleEquiv (X := N) (K := K) (zero_add n)
  let eM := Cochain.fromSingleEquiv (X := M) (K := K) (zero_add n)
  have h : (fun z : Cochain ((singleFunctor C 0).obj N) K n =>
      (Cochain.ofHom ((singleFunctor C 0).map f)).comp z (zero_add n)) =
      eM.symm ∘ (fun g => f ≫ g) ∘ eN := funext fun z => by
    obtain ⟨g, rfl⟩ := eN.symm.surjective z
    exact (Cochain.fromSingleMk_precomp f g (zero_add n)).symm.trans
      (congrArg (fun g => eM.symm (f ≫ g)) (eN.apply_symm_apply g).symm)
  rw [h]
  exact eM.symm.bijective.comp (hf.comp eN.bijective)

end CategoryTheory

namespace CategoryTheory.Functor

/-- An exact functor inverting the components of a map of complexes inverts the induced maps on
homology. -/
theorem isIso_map_homologyMap {C D ι : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    {c : ComplexShape ι} (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (h : ∀ n, IsIso (F.map (φ.f n))) (i : ι) :
    IsIso (F.map (HomologicalComplex.homologyMap φ i)) := by
  let ψ := (HomologicalComplex.shortComplexFunctor C c i).map φ
  have : IsIso (F.mapShortComplex.map ψ).τ₁ := h _
  have : IsIso (F.mapShortComplex.map ψ).τ₂ := h _
  have : IsIso (F.mapShortComplex.map ψ).τ₃ := h _
  have : IsIso (F.mapShortComplex.map ψ) := ShortComplex.isIso_of_isIso _
  have e := (ShortComplex.mapHomologyIso_hom_naturality ψ F).symm
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (Iso.isIso_hom _)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ 
      ((ShortComplex.homologyFunctor D).map_isIso (F.mapShortComplex.map ψ))
      (Iso.isIso_hom _)) e

/-- An exact functor takes a long exact sequence, whose terms are isomorphic to values of two
functors, to an exact one. -/
private theorem exists_exact_of_iso {B C D : Type*} [Category B] [Category C] [Category D]
    [Abelian C] [Abelian D] (Φ Ψ : B ⥤ C) (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {P Q R : B} {f : P ⟶ Q} {g : Q ⟶ R} {A₁ A₂ A₃ A₄ A₅ : C} {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₃}
    {d : A₃ ⟶ A₄} {a' : A₄ ⟶ A₅} {w : a ≫ b = 0} {w' : b ≫ d = 0} {w'' : d ≫ a' = 0}
    (h : (ShortComplex.mk a b w).Exact) (h' : (ShortComplex.mk b d w').Exact)
    (h'' : (ShortComplex.mk d a' w'').Exact) (e₁ : A₁ ≅ Φ.obj P) (e₂ : A₂ ≅ Φ.obj Q)
    (e₃ : A₃ ≅ Φ.obj R) (e₄ : A₄ ≅ Ψ.obj P) (e₅ : A₅ ≅ Ψ.obj Q)
    (hf : a ≫ e₂.hom = e₁.hom ≫ Φ.map f) (hg : b ≫ e₃.hom = e₂.hom ≫ Φ.map g)
    (hf' : a' ≫ e₅.hom = e₄.hom ≫ Ψ.map f) :
    (∃ w, (ShortComplex.mk ((Φ ⋙ F).map f) ((Φ ⋙ F).map g) w).Exact) ∧
      ∃ (δ : (Φ ⋙ F).obj R ⟶ (Ψ ⋙ F).obj P) (w₁ : (Φ ⋙ F).map g ≫ δ = 0)
        (w₂ : δ ≫ (Ψ ⋙ F).map f = 0),
        (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact := by
  have key : ∀ {P Q R P' Q' R' : C} {u : P ⟶ Q} {v : Q ⟶ R} {z : u ≫ v = 0} (eP : P ≅ P')
      (eQ : Q ≅ Q') (eR : R ≅ R') {u' : P' ⟶ Q'} {v' : Q' ⟶ R'},
      (ShortComplex.mk u v z).Exact → u ≫ eQ.hom = eP.hom ≫ u' → v ≫ eR.hom = eQ.hom ≫ v' →
      ∃ z', (ShortComplex.mk (F.map u') (F.map v') z').Exact := by
    intro P Q R P' Q' R' u v z eP eQ eR u' v' hz hu hv
    have z' : u' ≫ v' = 0 := (cancel_epi eP.hom).1 (by
      rw [← reassoc_of% hu, ← hv, reassoc_of% z, zero_comp, comp_zero])
    exact ⟨(F.map_comp _ _).symm.trans ((congrArg F.map z').trans (F.map_zero _ _)),
      (ShortComplex.exact_of_iso (ShortComplex.isoMk (S₂ := ShortComplex.mk u' v' z') eP eQ eR
        hu.symm hv.symm) hz).map F⟩
  obtain ⟨z, hz⟩ := key e₂ e₃ e₄ h' hg (v' := e₃.inv ≫ d ≫ e₄.hom) (by simp)
  obtain ⟨z', hz'⟩ := key e₃ e₄ e₅ h'' (u' := e₃.inv ≫ d ≫ e₄.hom) (by simp) hf'
  exact ⟨key e₁ e₂ e₃ h hf hg, _, z, z', hz, hz'⟩

end CategoryTheory.Functor

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The complexes computing the duals of modules. -/
abbrev singleDualComplex : (SheafOfModules.{u} (differentialOperatorSheaf X))ᵒᵖ ⥤
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  (CochainComplex.singleFunctor _ 0).op ⋙ dualComplexFunctor X (dualityResolution X)

/-- The cohomology of the dual of a module cut off to an open. -/
def chartDual (U : X.left.Opens) (i : ℤ) :
    (SheafOfModules.{u} (differentialOperatorSheaf X))ᵒᵖ ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (singleDualComplex X ⋙ HomologicalComplex.homologyFunctor _ _ i) ⋙ sectionsSupportedInFunctor U

variable {X} {U : X.left.Opens}

instance (i : ℤ) : (chartDual X U i).Additive := by
  unfold chartDual
  infer_instance

theorem isIso_sectionsSupportedInMap_of_stalk {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V : Opens T}
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) (hf : ∀ x ∈ V, IsIso ((stalkAb R x).map f)) :
    IsIso (sectionsSupportedInMap f V) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ V
  · have := isIso_stalkAb_sectionsSupportedInι M hx
    have := isIso_stalkAb_sectionsSupportedInι N hx
    have := hf x hx
    exact IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
      ((congrArg (stalkAb R x).map (sectionsSupportedInMap_ι f V)).trans
        ((stalkAb R x).map_comp _ _)))
  · exact (isZero_stalkAb_sectionsSupportedIn M hx).isIso
      (isZero_stalkAb_sectionsSupportedIn N hx) _

/-- Inside `U` the cochains computing the dual only see the stalks of the module on `U`. -/
theorem bijective_precomp_single {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hf : ∀ x ∈ U, IsIso ((stalkAb _ x).map f)) (n : ℤ) {V : X.left.Opens}
    (hV : V ≤ U) :
    Function.Bijective fun z : SheafHomComplex.Sections (dualityResolution X)
        ((CochainComplex.singleFunctor _ 0).obj N) n (firstFactor X) V =>
      (CochainComplex.HomComplex.Cochain.ofHom ((CochainComplex.singleFunctor _ 0).map f)).comp z
        (zero_add n) := by
  have : IsIso ((sectionsSupportedInFunctor V).map f) :=
    isIso_sectionsSupportedInMap_of_stalk f fun x hx => hf x (hV hx)
  exact bijective_cochain_precomp_single f (K := SheafHomComplex.target _ (dualityResolution X) V)
    ((openDirectImageAdj (R := differentialOperatorSheaf X) V).bijective_precomp f
      ((SheafOfModules.restrictScalars (firstFactor X)).obj ((dualityResolution X).X n)))

/-- **The dual near `U` only sees the stalks on `U`.** -/
theorem isIso_chartDual_map {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (hf : ∀ x ∈ U, IsIso ((stalkAb _ x).map f)) (i : ℤ) :
    IsIso ((chartDual X U i).map f.op) :=
  (sectionsSupportedInFunctor U).isIso_map_homologyMap _ (fun n =>
    isIso_sectionsSupportedInMap U _ fun _ hV => bijective_precomp_single f hf n hV) i

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

variable (X) in
/-- The cohomology of the duals of modules is that of the complexes computing them. -/
def singleDualHomologyIso (i : ℤ) :
    (DerivedCategory.singleFunctor _ 0).op ⋙ duality X ⋙ DerivedCategory.homologyFunctor _ i ≅
      singleDualComplex X ⋙ HomologicalComplex.homologyFunctor _ _ i :=
  Functor.isoWhiskerRight (NatIso.op (DerivedCategory.singleFunctorIsoCompQ _ 0)).symm
      (duality X ⋙ DerivedCategory.homologyFunctor _ i) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.singleFunctor _ 0).op
      (Functor.isoWhiskerRight (dualityQIso X) (DerivedCategory.homologyFunctor _ i) ≪≫
        Functor.isoWhiskerLeft (dualComplexFunctor X (dualityResolution X))
          (DerivedCategory.homologyFunctorFactors _ i))

/-- **The long exact sequence** of the duals near an open. -/
theorem exists_chartDual_sequence
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hS : S.ShortExact) (i j : ℤ) (hij : i + 1 = j) :
    (∃ w, (ShortComplex.mk ((chartDual X U i).map S.g.op) ((chartDual X U i).map S.f.op) w).Exact) ∧
    ∃ (δ : (chartDual X U i).obj (op S.X₁) ⟶ (chartDual X U j).obj (op S.X₃))
      (w₁ : (chartDual X U i).map S.f.op ≫ δ = 0) (w₂ : δ ≫ (chartDual X U j).map S.g.op = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact := by
  obtain ⟨h, hT⟩ := exists_distinguished_duality_map X hS.singleTriangle_distinguished
  let e := singleDualHomologyIso X
  unfold chartDual
  exact Functor.exists_exact_of_iso _ _ _ (DerivedCategory.HomologySequence.exact₂ _ hT i)
    (DerivedCategory.HomologySequence.exact₃ _ hT i j hij)
    (DerivedCategory.HomologySequence.exact₁ _ hT i j hij)
    ((e i).app (op S.X₃)) ((e i).app (op S.X₂)) ((e i).app (op S.X₁)) ((e j).app (op S.X₃))
    ((e j).app (op S.X₂)) ((e i).hom.naturality S.g.op) ((e i).hom.naturality S.f.op)
    ((e j).hom.naturality S.g.op)

end ClassicalLanglands

end
