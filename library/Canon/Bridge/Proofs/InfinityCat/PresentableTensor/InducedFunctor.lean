import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyUniqueness
import Canon.InfinityCat.PresentableTensor
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction

/-!
# The functor induced on tensor products by two cocontinuous functors

Let `P : C ⊗ D ⟶ RFun(Cᵒᵖ, D)` and `P'` have universal families of arrows from the second
projection to evaluation, and let `F`, `G` have right adjoints.  A left adjoint `T` with
`P ≫ T` equivalent to `(F ⊗ G) ≫ P'` is left adjoint to `R = (h ↦ Gᴿ ∘ h ∘ Fᵒᵖ)`: its right
adjoint and `R` both give universal families along `(F ⊗ G) ≫ P'`, so they are equivalent.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.exists_rightAdjointFunctors_map`: the functor `R`.
* `InfinityCat.preservesColimitsInEachVariable_tensorHom_comp`: composites with `F ⊗ G`.
* `InfinityCat.RestrictsToEquivalence.exists_induced`: a universal map extends maps in its class.
* `InfinityCat.isLeftAdjoint_induced`: `T` is left adjoint to `R`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {A B E : SSet.{u}} [Quasicategory A] [Quasicategory B] [Quasicategory E]

/-- Left adjoints compose. -/
theorem IsLeftAdjoint.comp {f : A ⟶ B} {f' : B ⟶ A} {g : B ⟶ E} {g' : E ⟶ B}
    (hf : IsLeftAdjoint f f') (hg : IsLeftAdjoint g g') :
    IsLeftAdjoint (f ≫ g) (g' ≫ f') := by
  let A' : QCat.{u} := ⟨A, inferInstance⟩
  let B' : QCat.{u} := ⟨B, inferInstance⟩
  let E' : QCat.{u} := ⟨E, inferInstance⟩
  obtain ⟨a₁⟩ := IsLeftAdjoint.nonempty_adjunction (C := A') (D := B')
    (F := ObjectProperty.homMk f) (G := ObjectProperty.homMk f') hf
  obtain ⟨a₂⟩ := IsLeftAdjoint.nonempty_adjunction (C := B') (D := E')
    (F := ObjectProperty.homMk g) (G := ObjectProperty.homMk g') hg
  obtain ⟨a⟩ := Adjunction.nonempty_comp a₁ a₂
  exact a.isLeftAdjoint

/-- The opposite of a right adjoint is a left adjoint. -/
theorem IsLeftAdjoint.op {f : A ⟶ B} {f' : B ⟶ A} (hf : IsLeftAdjoint f f') :
    IsLeftAdjoint (opFunctor.map f') (opFunctor.map f) := by
  let A' : QCat.{u} := ⟨A, inferInstance⟩
  let B' : QCat.{u} := ⟨B, inferInstance⟩
  obtain ⟨a⟩ := nonempty_adjunction_qcatOpMap_iff.2 (IsLeftAdjoint.nonempty_adjunction (C := A')
    (D := B') (F := ObjectProperty.homMk f) (G := ObjectProperty.homMk f') hf)
  exact a.isLeftAdjoint

attribute [local instance] TwoCells.homCategoryQCat in
/-- A functor naturally equivalent to a right adjoint is one of the same functor. -/
theorem IsLeftAdjoint.of_natEquiv_right {f : A ⟶ B} {g g' : B ⟶ A} (h : IsLeftAdjoint f g)
    (e : NatEquiv g g') : IsLeftAdjoint f g' := by
  let A' : QCat.{u} := ⟨A, inferInstance⟩
  let B' : QCat.{u} := ⟨B, inferInstance⟩
  let F : A' ⟶ B' := ObjectProperty.homMk f
  let G : B' ⟶ A' := ObjectProperty.homMk g
  let G' : B' ⟶ A' := ObjectProperty.homMk g'
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (f := G) (g := G')
    (areNaturallyEquivalent_iff_natEquiv.2 e)
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory F G).1
    (IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) h)
  obtain ⟨a'⟩ := (Adjunction.nonempty_iff_bicategory F G').2
    (CategoryTheory.Bicategory.Adjunction.nonempty_of_isoRight a i)
  exact a'.isLeftAdjoint

variable {C C' D D' : SSet.{u}} [Quasicategory C] [Quasicategory C'] [Quasicategory D]
  [Quasicategory D']

/-- **The functor `h ↦ Gᴿ ∘ h ∘ Fᵒᵖ` on functors with left adjoints.** -/
theorem exists_rightAdjointFunctors_map {F : C ⟶ C'} {FR : C' ⟶ C} (hF : IsLeftAdjoint F FR)
    {G : D ⟶ D'} {GR : D' ⟶ D} (hG : IsLeftAdjoint G GR) :
    ∃ R : (rightAdjointFunctors C'.op D' : SSet.{u}) ⟶
        (rightAdjointFunctors C.op D : SSet.{u}),
      R ≫ (rightAdjointFunctors C.op D).ι = (rightAdjointFunctors C'.op D').ι ≫
        (ihom C'.op).map GR ≫ (pre (opFunctor.map F)).app D := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C'.op := JoyalHorn.quasicategory_op
  let k := (rightAdjointFunctors C'.op D').ι ≫ (ihom C'.op).map GR ≫
    (pre (opFunctor.map F)).app D
  refine ⟨Subcomplex.lift k (range_le_fullSubcomplex k fun v => ?_), Subcomplex.lift_ι _ _⟩
  obtain ⟨L, hL⟩ : ∃ L, IsLeftAdjoint L ((homVertexEquiv C'.op D').symm v.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 v.2
  refine ⟨(G ≫ L) ≫ opFunctor.map FR, ?_⟩
  have e : (homVertexEquiv C.op D).symm (k.app _ v) =
      opFunctor.map F ≫ (homVertexEquiv C'.op D').symm v.1 ≫ GR := by
    rw [homVertexEquiv_symm_eq_homOfVertex, homVertexEquiv_symm_eq_homOfVertex]
    refine (homOfVertex_pre (opFunctor.map F) _).trans ?_
    exact congrArg (opFunctor.map F ≫ ·) (homOfVertex_map GR v.1)
  rw [e]
  exact (hG.comp hL).comp hF.op

omit [Quasicategory A] [Quasicategory B] [Quasicategory E] [Quasicategory C] [Quasicategory C']
  [Quasicategory D] [Quasicategory D'] in
/-- A universal map extends every map in its class. -/
theorem RestrictsToEquivalence.exists_induced [Quasicategory E] {φ : A ⟶ B}
    {P : Set (((ihom B).obj E) _⦋0⦌)} {Q : Set (((ihom A).obj E) _⦋0⦌)}
    (h : RestrictsToEquivalence φ P Q) (V : A ⟶ E) (hV : diagramVertex V ∈ Q) :
    ∃ T : B ⟶ E, diagramVertex T ∈ P ∧ NatEquiv V (φ ≫ T) := by
  obtain ⟨R, hR, -, -, G, -, hGR⟩ := h
  let v : (fullSubcomplex _ Q : SSet.{u}) _⦋0⦌ :=
    ⟨diagramVertex V, (vertex_mem_fullSubcomplex_iff _).2 hV⟩
  let x := G.app _ v
  refine ⟨homOfVertex x.1, ?_, ?_⟩
  · rw [diagramVertex_homOfVertex_eq]
    exact (vertex_mem_fullSubcomplex_iff _).1 x.2
  · have hι := vertexIso_app_of_areNaturallyEquivalent
      (areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_comp_right
        (areNaturallyEquivalent_iff_natEquiv.1 hGR) (fullSubcomplex _ Q).ι)) v
    refine natEquiv_symm ((natEquiv_iff_vertexIso _ _).2 ?_)
    rw [← homOfVertex_pre, diagramVertex_homOfVertex_eq]
    have hx : ((G ≫ R) ≫ (fullSubcomplex _ Q).ι).app _ v = ((pre φ).app E).app _ x.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) x
    exact hx ▸ hι

omit [Quasicategory C] [Quasicategory C'] [Quasicategory D] [Quasicategory D'] in
/-- Restriction along maps that preserve small colimits keeps their preservation in each
variable. -/
theorem preservesColimitsInEachVariable_tensorHom_comp {T : SSet.{u}} {F : C ⟶ C'} {G : D ⟶ D'}
    (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G) {P : C' ⊗ D' ⟶ T}
    (hP : PreservesColimitsInEachVariable.{w} P) :
    PreservesColimitsInEachVariable.{w} ((F ⊗ₘ G) ≫ P) := by
  refine ⟨fun d => ?_, fun c => ?_⟩
  · have e : lift (𝟙 C) (SSet.const d) ≫ (F ⊗ₘ G) ≫ P =
        F ≫ lift (𝟙 C') (SSet.const (G.app _ d)) ≫ P := by
      rw [lift_map_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id, const_comp,
        comp_const]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp hF (hP.1 _)
  · have e : lift (SSet.const c) (𝟙 D) ≫ (F ⊗ₘ G) ≫ P =
        G ≫ lift (SSet.const (F.app _ c)) (𝟙 D') ≫ P := by
      rw [lift_map_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id, const_comp,
        comp_const]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp hG (hP.2 _)

/-- Restriction and composition of the first variable of the map of evaluation. -/
theorem whiskerRight_evalPair {A A' X : SSet.{u}} {K : SSet.{u}} (U : A' ⟶ A)
    (H : K.op ⊗ A ⟶ X) :
    U ▷ (K ⊗ X).op ≫ evalPair H = evalPair (K.op ◁ U ≫ H) := by
  simp only [evalPair, ← Category.assoc, comp_lift, lift_whiskerLeft, whiskerRight_fst,
    whiskerRight_snd]

/-- Evaluation after restriction in both variables and a map. -/
theorem whiskerLeft_evalPair {A X X' : SSet.{u}} {K K' : SSet.{u}} (F : K ⟶ K') (G : X ⟶ X')
    (H : K'.op ⊗ A ⟶ X') (GR : X' ⟶ X) :
    (A ◁ opFunctor.map (F ⊗ₘ G) ≫ evalPair H) ≫ GR =
      evalPair (opFunctor.map F ▷ A ≫ H ≫ GR) := by
  rw [evalPair, evalPair]
  simp only [← Category.assoc, comp_lift, lift_whiskerRight]
  simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, ← Functor.map_comp,
    tensorHom_fst]

omit [Quasicategory C'] in
/-- **The induced functor is left adjoint to `h ↦ Gᴿ ∘ h ∘ Fᵒᵖ`.** -/
theorem isLeftAdjoint_induced
    [Quasicategory (rightAdjointFunctors C.op D : SSet.{u})]
    [Quasicategory (rightAdjointFunctors C'.op D' : SSet.{u})]
    {F : C ⟶ C'} {G : D ⟶ D'} {GR : D' ⟶ D} (hG : IsLeftAdjoint G GR)
    {P : C ⊗ D ⟶ (rightAdjointFunctors C.op D : SSet.{u})}
    {φ : edgewiseSubdivision.obj (C ⊗ D) ⟶ edgewiseSubdivision.obj D}
    (hu : IsUniversalFamily (snd C D) (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) P φ)
    (hφ : IsArrowFamily (snd C D) (evalPair (uncurry (rightAdjointFunctors C.op D).ι)) P φ)
    {P' : C' ⊗ D' ⟶ (rightAdjointFunctors C'.op D' : SSet.{u})}
    {φ' : edgewiseSubdivision.obj (C' ⊗ D') ⟶ edgewiseSubdivision.obj D'}
    (hu' : IsUniversalFamily (snd C' D') (evalPair (uncurry (rightAdjointFunctors C'.op D').ι))
      P' φ')
    (hφ' : IsArrowFamily (snd C' D') (evalPair (uncurry (rightAdjointFunctors C'.op D').ι)) P' φ')
    {T : (rightAdjointFunctors C.op D : SSet.{u}) ⟶ (rightAdjointFunctors C'.op D' : SSet.{u})}
    {U : (rightAdjointFunctors C'.op D' : SSet.{u}) ⟶ (rightAdjointFunctors C.op D : SSet.{u})}
    (hT : IsLeftAdjoint T U) (e : NatEquiv ((F ⊗ₘ G) ≫ P') (P ≫ T))
    {R : (rightAdjointFunctors C'.op D' : SSet.{u}) ⟶ (rightAdjointFunctors C.op D : SSet.{u})}
    (hR : R ≫ (rightAdjointFunctors C.op D).ι = (rightAdjointFunctors C'.op D').ι ≫
      (ihom C'.op).map GR ≫ (pre (opFunctor.map F)).app D) :
    IsLeftAdjoint T R := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  -- the family of the right adjoint of `T`
  obtain ⟨ψ, hψ, hψu⟩ := hu.exists_comp_leftAdjoint hφ hT
  obtain ⟨φ₁, hφ₁, hu₁⟩ := hψu.exists_of_natEquiv hψ (natEquiv_symm e)
  -- the family of `R`
  have hk : (F ⊗ₘ G) ≫ snd C' D' = snd C D ≫ G := tensorHom_snd _ _
  have hφk := hφ'.precomp (F ⊗ₘ G)
  have huk := hu'.precomp hφ' (F ⊗ₘ G)
  rw [hk] at hφk huk
  obtain ⟨φ₂, hφ₂, hu₂⟩ := huk.exists_comp_rightAdjoint hφk hG
  rw [whiskerRight_evalPair, ← uncurry_natural_left] at hφ₁ hu₁
  have hH : uncurry (R ≫ (rightAdjointFunctors C.op D).ι) = opFunctor.map F ▷ _ ≫
      uncurry (rightAdjointFunctors C'.op D').ι ≫ GR := by
    rw [hR, uncurry_natural_left, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
      whisker_exchange_assoc, uncurry_eq]
    simp
  rw [whiskerLeft_evalPair, ← hH] at hφ₂ hu₂
  have h := natEquiv_curry (natEquiv_of_isUniversalFamily hu₁ hφ₁ hu₂ hφ₂)
  simp only [curry_uncurry] at h
  exact hT.of_natEquiv_right (areNaturallyEquivalent_iff_natEquiv.1
    (areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_iff_natEquiv.2 h)))

end InfinityCat
