import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.EquivalenceOfLeftAdjoint
import Canon.Lemmas.InfinityCat.DerivedCategory.IsoToEdge
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The transform on derived infinity-categories from a functor of complexes

Let `T` be a functor from complexes of quasi-coherent D-modules to complexes of quasi-coherent
modules that is a left adjoint, preserves monomorphisms and quasi-isomorphisms and is naturally
quasi-isomorphic to `M ↦ q_* R DR(p^* M ⊗ P)`. If the functor it induces on derived categories is
an equivalence, the transform with kernel `P` exists as an equivalence of derived
infinity-categories, with the values of `T` on vertices.

## Main results

* `ClassicalLanglands.ConnectionAlong.exists_derivedTransform_equivalence`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Simplicial Opposite SSet
  CobordismGeneral.Localisation

namespace ClassicalLanglands.ConnectionAlong

/-- The nerve of a functor on a vertex. -/
private theorem nerveMap_app_vertex {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) (a : A) :
    (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (F.obj a) :=
  ComposableArrows.ext₀ rfl

open InfinityCat in
/-- A map out of a localisation followed by one inverting the classes is computed on the nerve by
the composite functor. -/
private theorem natEquiv_composite {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] {D₁ D₂ D₃ : SSet.{u + 1}} {i : nerve A ⟶ D₁} {j : nerve B ⟶ D₂}
    {l : nerve C ⟶ D₃} {F : A ⥤ B} {G : B ⥤ C} {φ : D₁ ⟶ D₂} {ψ : D₂ ⟶ D₃}
    (hφ : NatEquiv (i ≫ φ) (nerveMap F ≫ j)) (hψ : NatEquiv (j ≫ ψ) (nerveMap G ≫ l)) :
    NatEquiv (i ≫ φ ≫ ψ) (nerveMap (F ⋙ G) ≫ l) := by
  have e : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
    (nerveFunctor.map_comp (X := Cat.of A) (Y := Cat.of B) (Z := Cat.of C) F.toCatHom G.toCatHom)
  have h₁ : NatEquiv (i ≫ φ ≫ ψ) ((nerveMap F ≫ j) ≫ ψ) :=
    Category.assoc i φ ψ ▸ natEquiv_comp_right hφ ψ
  have h₂ : NatEquiv (nerveMap F ≫ (j ≫ ψ)) (nerveMap F ≫ (nerveMap G ≫ l)) :=
    natEquiv_comp_left (nerveMap F) hψ
  rw [Category.assoc] at h₁
  rw [e, Category.assoc]
  exact natEquiv_trans h₁ h₂

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))}
  {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} (C : ConnectionAlong p q P) (n : ℕ)
  [HasDerivedCategory.{w₁} (DModule X)]
  [HasDerivedCategory.{w₂} (Scheme.Modules.qcProp S.left).FullSubcategory]
  [HasDerivedCategory.{w₃} S.left.Modules]
  [IsGrothendieckAbelian.{u} (Scheme.Modules.qcProp S.left).FullSubcategory]
  [CompactSpace S.left] [S.left.IsSeparated]

/-- A functorial K-injective resolution of all complexes gives one of the de Rham complexes, if
these respect quasi-isomorphisms. -/
private def deRhamResolution
    (hq : ∀ ⦃M N : CochainComplex (DModule X) ℤ⦄ (f : M ⟶ N),
      QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f) →
        QuasiIso ((C.totalDeRham n).map f))
    {R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ} (η : 𝟭 _ ⟶ R)
    (hR : ∀ K, QuasiIso (η.app K) ∧ (R.obj K).IsKInjective) : C.DeRhamResolution n :=
  ⟨C.totalDeRham n ⋙ R, ⟨Functor.whiskerLeft (C.totalDeRham n) η, fun M => hR _⟩,
    fun M N f hf => by
      have := hq f hf
      have := (hR ((C.totalDeRham n).obj M)).1
      have := (hR ((C.totalDeRham n).obj N)).1
      have h : QuasiIso (η.app ((C.totalDeRham n).obj M) ≫ R.map ((C.totalDeRham n).map f)) := by
        rw [← η.naturality]
        exact quasiIso_comp ((C.totalDeRham n).map f) _
      exact quasiIso_of_comp_left (η.app ((C.totalDeRham n).obj M))
        (R.map ((C.totalDeRham n).map f))⟩

/-- A functor of complexes computing the transform whose derived functor is an equivalence gives
the derived transform as an equivalence, and its value at a complex is joined by an invertible
edge to everything isomorphic to the value of the functor in the derived category. -/
theorem exists_derivedTransform_equivalence [SmoothOfRelativeDimension n X.hom] [Flat p.left]
    (hP : P.IsInvertible)
    (T : CochainComplex (DModule X) ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp S.left).FullSubcategory ℤ) [T.IsLeftAdjoint]
    [T.PreservesMonomorphisms] [CochainComplex.MapsQuasiIsos T]
    [(CochainComplex.descend T).IsEquivalence]
    (hq : ∀ ⦃M N : CochainComplex (DModule X) ℤ⦄ (f : M ⟶ N),
      QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f) →
        QuasiIso ((C.totalDeRham n).map f))
    (hcomp : ∀ (R : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ) (η : 𝟭 _ ⟶ R),
      (∀ K, QuasiIso (η.app K) ∧ (R.obj K).IsKInjective) →
      ∃ (W : CochainComplex (DModule X) ℤ ⥤ CochainComplex S.left.Modules ℤ)
        (a : C.totalDeRham n ⋙ R ⋙
          (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ W)
        (b : T ⋙ (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ W),
        ∀ K, QuasiIso (a.app K) ∧ QuasiIso (b.app K)) :
    ∃ (D Dq D' : SSet.{u + 1}) (L : nerve (CochainComplex (DModule X) ℤ) ⟶ D)
      (Lq : nerve (CochainComplex (ObjectProperty.FullSubcategory
        fun F : S.left.Modules => F.IsQuasicoherent) ℤ) ⟶ Dq)
      (L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D') (incl : Dq ⟶ D') (Φ : D ⟶ Dq),
      IsDerivedCategoryOfDModules X L ∧ IsDerivedCategoryOfQuasicoherent S.left Lq L' incl ∧
        C.IsDerivedTransform n L L' (Φ ≫ incl) ∧ InfinityCat.IsEquivalence Φ ∧
        ∀ (K : CochainComplex (DModule X) ℤ) (J : CochainComplex S.left.Modules ℤ),
          (DerivedCategory.Q.obj (((Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (T.obj K)) ≅ DerivedCategory.Q.obj J) →
            ∃ e : SSet.Edge ((Φ ≫ incl).app _ (L.app _ (nerveEquiv.symm K)))
              (L'.app _ (nerveEquiv.symm J)), InfinityCat.IsInvertibleEdge e := by
  have : (isQuasicoherentDModule X).ι.PreservesHomology := by
    have := (isQuasicoherentDModule X).preservesKernels_ι
    have := (isQuasicoherentDModule X).preservesCokernels_ι
    have := Functor.preservesFiniteLimits_of_preservesKernels (isQuasicoherentDModule X).ι
    have := Functor.preservesFiniteColimits_of_preservesCokernels (isQuasicoherentDModule X).ι
    exact inferInstance
  have : (Scheme.Modules.qcProp S.left).ι.PreservesHomology := by
    have := (Scheme.Modules.qcProp S.left).preservesKernels_ι
    have := (Scheme.Modules.qcProp S.left).preservesCokernels_ι
    have := Functor.preservesFiniteLimits_of_preservesKernels (Scheme.Modules.qcProp S.left).ι
    have := Functor.preservesFiniteColimits_of_preservesCokernels (Scheme.Modules.qcProp S.left).ι
    exact inferInstance
  let ι' := (Scheme.Modules.qcProp S.left).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let WA := HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ)
  let WB := HomologicalComplex.quasiIso (Scheme.Modules.qcProp S.left).FullSubcategory
    (ComplexShape.up ℤ)
  let WC := HomologicalComplex.quasiIso S.left.Modules (ComplexShape.up ℤ)
  obtain ⟨D, L, hD, hL⟩ := InfinityCat.exists_isLocalizationAt (InfinityCat.nerveEdges WA)
  obtain ⟨Dq, Lq, hDq, hLq⟩ := InfinityCat.exists_isLocalizationAt (InfinityCat.nerveEdges WB)
  obtain ⟨D', L', hD', hL'⟩ := InfinityCat.exists_isLocalizationAt (InfinityCat.nerveEdges WC)
  obtain ⟨Φ, hΦ⟩ := exists_extension hL hDq (nerveMap T ≫ Lq) fun e he => hLq.1 _ (by
    have : QuasiIso (e : ComposableArrows _ 1).hom := he
    exact CochainComplex.MapsQuasiIsos.quasiIso_map (F := T) _)
  obtain ⟨incl, hincl⟩ := exists_extension hLq hD' (nerveMap ι' ≫ L') fun e he => hL'.1 _ (by
    have : QuasiIso (e : ComposableArrows _ 1).hom := he
    exact inferInstanceAs (QuasiIso (ι'.map (e : ComposableArrows _ 1).hom)))
  have hcomposite : NatEquiv (L ≫ Φ ≫ incl) (nerveMap (T ⋙ ι') ≫ L') :=
    natEquiv_composite hΦ hincl
  have hA : (InfinityCat.nerveEdges WA) = fun e => QuasiIso
      (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (e : ComposableArrows (CochainComplex (DModule X) ℤ) 1).hom) :=
    funext fun e => propext (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).symm
  have hB : (InfinityCat.nerveEdges WB) = fun e => QuasiIso (ι'.map
      (e : ComposableArrows
        (CochainComplex (Scheme.Modules.qcProp S.left).FullSubcategory ℤ) 1).hom) :=
    funext fun e => propext (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).symm
  have hLA : IsDerivedCategoryOfDModules X L :=
    InfinityCat.isLocalization_of_isLocalizationAt_mem (W := {e | _}) (hA ▸ hL)
  have hLC : IsDerivedCategoryOfModules S.left L' :=
    InfinityCat.isLocalization_of_isLocalizationAt_mem (W := {e | _}) hL'
  refine ⟨D, Dq, D', L, Lq, L', incl, Φ, hLA, ⟨inferInstance, inferInstance,
      InfinityCat.isLocalization_of_isLocalizationAt_mem (W := {e | _}) (hB ▸ hLq), hLC,
      areNaturallyEquivalent_of_natEquiv hincl⟩, ⟨inferInstance, inferInstance, hP, hLA, hLC, ?_⟩,
      ?_, fun K J ψ => ?_⟩
  · have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
    obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
      (SheafOfModules.{u} (pulledBackSheaf q.left))
    have hR' : ∀ K, QuasiIso (η.app K) ∧ (R.obj K).IsKInjective :=
      fun K => ⟨(hR K).2.1, (hR K).2.2.1⟩
    obtain ⟨W, a, b, hab⟩ := hcomp R η hR'
    exact ⟨C.deRhamResolution n hq η hR', areNaturallyEquivalent_of_natEquiv
      (natEquiv_trans hcomposite (natEquiv_trans
        (InfinityCat.natEquiv_nerveMap_comp_of_app hL'.1 b fun K => (hab K).2)
        (natEquiv_symm (InfinityCat.natEquiv_nerveMap_comp_of_app hL'.1 a fun K => (hab K).1))))⟩
  · exact InfinityCat.isEquivalence_of_derived_leftAdjoint (Adjunction.ofIsLeftAdjoint T)
      (fun _ _ f hf => CochainComplex.MapsQuasiIsos.quasiIso_map (F := T) f)
      (CochainComplex.descend T) (CochainComplex.descendFactors T) hL hLq
      (areNaturallyEquivalent_of_natEquiv hΦ)
  · obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_natEquiv hcomposite
    obtain ⟨e₂, he₂⟩ := InfinityCat.exists_isInvertibleEdge_of_iso_derived hL'.1 ψ
    let k₀ : (nerve (CochainComplex (DModule X) ℤ)) _⦋0⦌ := nerveEquiv.symm K
    let e₁ : SSet.Edge ((Φ ≫ incl).app _ (L.app _ k₀))
        (L'.app _ (nerveEquiv.symm (ι'.obj (T.obj K)))) :=
      SSet.Edge.mk (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k₀) (𝟙 Δ[1]) ≫ H))
        ((InfinityCat.δ_one_component H k₀).trans (congrArg (fun f => f.app _ k₀) h₀))
        ((InfinityCat.δ_zero_component H k₀).trans ((congrArg (fun f => f.app _ k₀) h₁).trans
          (congrArg (L'.app _) (nerveMap_app_vertex (T ⋙ ι') K))))
    have he₁ : InfinityCat.IsInvertibleEdge e₁ :=
      InfinityCat.isInvertibleEdge_of_edge_eq
        (f := SSet.Edge.mk' (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k₀)
          (𝟙 Δ[1]) ≫ H))) rfl (hH k₀)
    exact InfinityCat.exists_isInvertibleEdge_composite he₁ he₂

end ClassicalLanglands.ConnectionAlong
