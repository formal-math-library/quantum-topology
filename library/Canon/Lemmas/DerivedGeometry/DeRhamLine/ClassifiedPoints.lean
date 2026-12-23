import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.FinitePointClasses
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointClasses
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ReductionClass
import Canon.Lemmas.SSet.CompApply

/-!
# The points of finite type among those of the de Rham prestack

For an animated algebra `A` equivalent to the discrete `k[X]` and an isomorphism of its
components with the reduced quotient of `k[X]`, the points of finite type are, up to equivalence,
the points of the de Rham prestack of `Spec A` over algebras of finite type, with classes given by
the coordinates.  A transport of such a point with the class of the quotient by the nilradical is
joined to the image of the identity point.

## Main results

* `DerivedGeometry.DeRhamLine.exists_classifiedPoints`: the equivalence with given classes.
* `DerivedGeometry.DeRhamLine.exists_transported_points`: transport along natural equivalences.
* `DerivedGeometry.DeRhamLine.exists_edge_to_image`: the edge to the image of the identity point.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  InfinityCat

namespace DerivedGeometry.DeRhamLine

open Prestack animatedAlgebras

variable {k : Type u} [Field k]

/-- The vertex of the point `k[X]`. -/
abbrev finiteTautVertex (k : Type u) [Field k] :
    (nerve (finitePoints k).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ (finiteTaut k)

/-- The points of finite type, over their algebras. -/
abbrev finitePointsToAlgebras (k : Type u) [Field k] :
    (finitePoints k).FullSubcategory ⥤ (finiteTypeAlgebras k).FullSubcategory :=
  finiteTypeAlg fun _ h => h

/-- The embedding of the algebras of finite type in the animated algebras. -/
abbrev finiteTypeEmbedding (k : Type u) [Field k] :
    (nerve (finiteTypeAlgebras k).FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap (finiteTypeAlgebras k).ι ≫ ofAlgebraFunctor k

/-- The points of a de Rham prestack over an algebra, as points over the reduced components. -/
abbrev toReducedPoint (Y : Prestack k) : (deRham Y).points ⟶ Y.points :=
  (fibreProduct Y.proj (reducedPoints k)).ι ≫ fst _ _

/-- Two successive invertible edges can be reversed by an invertible edge. -/
theorem exists_invertible_reverse {X : SSet.{u + 1}} [Quasicategory X] {x y z : X _⦋0⦌}
    {E₁ : Edge x y} {E₂ : Edge y z} (h₁ : InfinityCat.IsInvertibleEdge E₁)
    (h₂ : InfinityCat.IsInvertibleEdge E₂) : ∃ g : Edge z x, InfinityCat.IsInvertibleEdge g := by
  have := (SSet.isInvertibleEdge_iff_isIso_homMk E₁).1 ((isInvertibleEdge_iff_edge _).1 h₁)
  have := (SSet.isInvertibleEdge_iff_isIso_homMk E₂).1 ((isInvertibleEdge_iff_edge _).1 h₂)
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (inv
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) E₁.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj X) E₂.toTruncated))
  exact ⟨g, (isInvertibleEdge_iff_edge _).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk g).2 (hg ▸ inferInstance))⟩

/-- A map to a prestack moves along a natural equivalence of its algebras. -/
theorem exists_transported_points {Y : Prestack k} {N : SSet.{u + 1}} {θ : N ⟶ Y.points}
    {f₁ : N ⟶ animatedAlgebras k} {H : N ⊗ Δ[1] ⟶ animatedAlgebras k} (h₀ : ι₀ ≫ H = θ ≫ Y.proj)
    (h₁ : ι₁ ≫ H = f₁) (hH : IsInvertibleTransformation H) :
    ∃ j : N ⟶ Y.points, j ≫ Y.proj = f₁ ∧ AreNaturallyEquivalent θ j ∧
      ∀ n : N _⦋0⦌, ∃ e : Edge (θ.app _ n) (j.app _ n),
        Y.proj.app _ e.edge = (MapEdge.component H h₀ h₁ n).edge := by
  have := animatedAlgebras.quasicategory k
  have hY : leftFibrations Y.proj := Y.property
  have := hY.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨G, hG, hG₀, -⟩ := hY.isCoCartesianFibration.exists_coCartesian_homotopy θ H h₀
  have hc : ∀ n, Y.proj.app _ (MapEdge.component G hG₀ rfl n).edge =
      (MapEdge.component H h₀ h₁ n).edge := fun n => by
    change Y.proj.app _ (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ G)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hG]
    rfl
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hG, h₁], ⟨G, hG₀, rfl, fun n => ?_⟩,
    fun n => ⟨_, hc n⟩⟩
  refine (isInvertibleEdge_iff_edge _).2 (hY.isInvertibleEdge_of_map ?_)
  exact (congrArg (animatedAlgebras k).IsInvertibleEdge (hc n)).mpr
    ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := MapEdge.component H h₀ h₁ n) rfl
        (hH n)))

/-- The reduced algebras of the algebras of finite type, up to `Φ`. -/
abbrev reducedTypeFunctor (Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) :
    (finiteTypeAlgebras k).FullSubcategory ⥤ CommAlgCat.{u} k :=
  (finiteTypeAlgebras k).ι ⋙ Φ ⋙ CommAlgCat.nilradicalReduction k

/-- The reduced algebras, up to natural isomorphism. -/
def reducedTypeIso {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (ε : Φ ≅ 𝟭 _) :
    reducedTypeFunctor Φ ⋙ Φ ≅
      (finiteTypeAlgebras k).ι ⋙ CommAlgCat.nilradicalReduction k :=
  NatIso.ofComponents (fun B => ε.app _ ≪≫
    (CommAlgCat.nilradicalReduction k).mapIso (ε.app B.obj)) fun {B B'} f => by
      change Φ.map ((CommAlgCat.nilradicalReduction k).map (Φ.map f.hom)) ≫
          ε.hom.app _ ≫ (CommAlgCat.nilradicalReduction k).map (ε.hom.app _) =
        (ε.hom.app _ ≫ (CommAlgCat.nilradicalReduction k).map (ε.hom.app _)) ≫
          (CommAlgCat.nilradicalReduction k).map f.hom
      rw [← Category.assoc, ε.hom.naturality, Category.assoc]
      exact (congrArg (ε.hom.app _ ≫ ·)
        (((CommAlgCat.nilradicalReduction k).map_comp _ _).symm.trans
          ((congrArg (CommAlgCat.nilradicalReduction k).map (ε.hom.naturality f.hom)).trans
            ((CommAlgCat.nilradicalReduction k).map_comp _ _)))).trans (Category.assoc _ _ _).symm

/-- The nerve of three functors followed by a map is the composite of their nerves. -/
theorem nerveMap_comp_three {C₀ : Type (u + 1)} [Category.{u} C₀] {C₁ : Type (u + 1)}
    [Category.{u} C₁] {C₂ : Type (u + 1)} [Category.{u} C₂] {C₃ : Type (u + 1)} [Category.{u} C₃]
    {Z : SSet.{u + 1}} (F : C₀ ⥤ C₁) (G : C₁ ⥤ C₂) (H : C₂ ⥤ C₃) (e : nerve C₃ ⟶ Z) :
    nerveMap (F ⋙ G ⋙ H) ≫ e = nerveMap F ≫ nerveMap G ≫ nerveMap H ≫ e :=
  rfl

/-- The reduced algebras are the reduced components of the discrete algebras. -/
theorem nerveMap_reducedTypeFunctor {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    (hΦ : ofAlgebraFunctor k ≫ piZero k = nerveMap Φ) :
    nerveMap (reducedTypeFunctor Φ) ≫ ofAlgebraFunctor k =
      finiteTypeEmbedding k ≫ reducedPoints k := by
  simp only [finiteTypeEmbedding, reducedPoints, reducedPiZero, Category.assoc]
  rw [reassoc_of% hΦ]
  exact nerveMap_comp_three (finiteTypeAlgebras k).ι Φ (CommAlgCat.nilradicalReduction k)
    (ofAlgebraFunctor k)

variable {A : (animatedAlgebras k) _⦋0⦌}
  {g : Edge A ((ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))}
  {κ : (Spec A).points ⟶ nerve (homsFrom (Spec.componentsAlg A)).Elements}
  {Φ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}

/-- The points of finite type are the points of the de Rham prestack over the algebras of finite
type, with their classes. -/
theorem exists_classifiedPoints (hg : InfinityCat.IsInvertibleEdge g)
    (hκ : κ ≫ nerveMap (CategoryOfElements.π (homsFrom (Spec.componentsAlg A))) =
      (Spec A).proj ≫ piZero k)
    (hid : nerveEquiv (κ.app _ (Spec.identityPoint A)) = homsFromId _)
    (hΦ : ofAlgebraFunctor k ≫ piZero k = nerveMap Φ) (ε : Φ ≅ 𝟭 _)
    (c : Spec.componentsAlg A ≅
      (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k (Polynomial k))) :
    ∃ θ : (nerve (finitePoints k).FullSubcategory : SSet.{u + 1}) ⟶
        restrictedPoints (deRham (Spec A)) (finiteTypeEmbedding k),
      InfinityCat.IsEquivalence θ ∧
      θ ≫ restrictedPoints.base _ _ = nerveMap (finitePointsToAlgebras k) ∧
      nerveEquiv ((toReducedPoint (Spec A) ≫ κ).app _
          ((θ ≫ restrictedPoints.point _ _).app _ (finiteTautVertex k))) =
        (⟨(reducedTypeFunctor Φ ⋙ Φ).obj ((finitePointsToAlgebras k).obj (finiteTaut k)),
          ⟨pointClass (reducedTypeIso ε) c (fun _ h => h) (finiteTaut k)⟩⟩ :
          (homsFrom (Spec.componentsAlg A)).Elements) := by
  have : Φ.Faithful := Functor.Faithful.of_iso ε.symm
  have : Φ.Full := Functor.Full.of_iso ε.symm
  obtain ⟨κ', h₁, h₂⟩ := Spec.exists_classes_discrete hg hκ hid hΦ
  have sqR : IsPullback
      (restrictedPoints.point (deRham (Spec A)) (finiteTypeEmbedding k) ≫ toReducedPoint (Spec A))
      (restrictedPoints.base (deRham (Spec A)) (finiteTypeEmbedding k)) (Spec A).proj
      (nerveMap (reducedTypeFunctor Φ) ≫ ofAlgebraFunctor k) := by
    rw [nerveMap_reducedTypeFunctor hΦ]
    exact (isPullback_fibreProduct (deRham (Spec A)).proj (finiteTypeEmbedding k)).paste_horiz
      (isPullback_fibreProduct _ _)
  let Ψ := elementsFunctor (H := reducedTypeFunctor Φ ⋙ Φ) (reducedTypeIso ε) c
    (P := finitePoints k) fun _ h => h
  have : Ψ.IsEquivalence := isEquivalence_elementsFunctor _ c _ fun _ h => h
  obtain ⟨θ, hθ, hθb, hθκ⟩ := exists_lift_of_functor_to_elements (Spec A).property
    (isPullback_fibreProduct _ _) h₁ h₂ sqR Ψ
  exact ⟨θ, hθ, hθb, hθκ (finiteTaut k)⟩

omit [Field k] in
/-- An isomorphism can be divided by two isomorphisms on the right. -/
theorem exists_iso_comp_eq {C : Type (u + 1)} [Category.{u} C] {X Y Z W : C} (a : X ⟶ W)
    (f : Y ⟶ Z) (g : Z ⟶ W) (ha : IsIso a) (hf : IsIso f) (hg : IsIso g) :
    ∃ γ : X ≅ Y, γ.hom ≫ f ≫ g = a :=
  ⟨asIso a ≪≫ (asIso g).symm ≪≫ (asIso f).symm, by simp⟩

omit [Field k] in
/-- Transports along equalities between two composable maps cancel. -/
theorem comp_transports {C : Type (u + 1)} [Category.{u} C] {X₀ X X' Y Y' Z Z' : C}
    (γ : X₀ ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) (h : X = X') (h' : X' = X) (hY : Y = Y') (hY' : Y' = Y)
    (hZ : Z = Z') :
    γ ≫ eqToHom h ≫ (eqToHom h' ≫ f ≫ eqToHom hY) ≫ eqToHom hY' ≫ g ≫ eqToHom hZ =
      (γ ≫ f ≫ g) ≫ eqToHom hZ := by
  subst h hY hZ
  simp

omit [Field k] in
/-- A map out of an object along an equality. -/
theorem homsFrom_congr {C : Type (u + 1)} [Category.{u} C] {A₀ x x' : C} (h : x = x')
    (f : A₀ ⟶ x) :
    (⟨x, ⟨f⟩⟩ : (homsFrom A₀).Elements) = ⟨x', ⟨f ≫ eqToHom h⟩⟩ := by
  subst h
  simp

/-- Points of the de Rham prestack of `Spec A` over one algebra with the same class are joined by
an edge over its degenerate edge. -/
theorem exists_edge_of_class_eq (hg : InfinityCat.IsInvertibleEdge g)
    (hκ : κ ≫ nerveMap (CategoryOfElements.π (homsFrom (Spec.componentsAlg A))) =
      (Spec A).proj ≫ piZero k)
    (hid : nerveEquiv (κ.app _ (Spec.identityPoint A)) = homsFromId _)
    {y y' : (deRham (Spec A)).points _⦋0⦌} {B : (animatedAlgebras k) _⦋0⦌}
    (hy : (deRham (Spec A)).proj.app _ y = B) (hy' : (deRham (Spec A)).proj.app _ y' = B)
    (hc : κ.app _ y.1.1 = κ.app _ y'.1.1) :
    ∃ e : Edge y y', (deRham (Spec A)).proj.app _ e.edge = (animatedAlgebras k).σ 0 B := by
  obtain ⟨Φ, ⟨ε⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have : Φ.Faithful := Functor.Faithful.of_iso ε.symm
  have : Φ.Full := Functor.Full.of_iso ε.symm
  obtain ⟨κ', h₁, h₂⟩ := Spec.exists_classes_discrete hg hκ hid hΦ
  have hproj : ∀ {z : (deRham (Spec A)).points _⦋0⦌}, (deRham (Spec A)).proj.app _ z = B →
      (Spec A).proj.app _ z.1.1 = (ofAlgebraFunctor k).app _ ((reducedPiZero k).app _ B) :=
    fun {z} hz => z.2.trans (congrArg ((reducedPoints k).app _) hz)
  obtain ⟨v, hv⟩ := exists_edge_over_degenerate_of_eq (Spec A).property
    (isPullback_fibreProduct _ _) h₁ h₂ ((reducedPiZero k).app _ B) (hproj hy) (hproj hy') hc
  refine ⟨Edge.mk ⟨(v.edge, (animatedAlgebras k).σ 0 B), ?_⟩ ?_ ?_, rfl⟩
  · exact hv.trans (σ_naturality_apply (reducedPoints k) 0 B).symm
  · exact Subtype.ext (Prod.ext v.src_eq ((δ_comp_σ_succ_apply (i := 0) B).trans hy.symm))
  · exact Subtype.ext (Prod.ext v.tgt_eq ((δ_comp_σ_self_apply (i := 0) B).trans hy'.symm))

/-- A point of the de Rham prestack whose class becomes that of the quotient by the nilradical
along `E₁` and `E₂` has, once moved along `E₁`, an edge over `E₂` to the image of the identity
point. -/
theorem exists_edge_to_image [CharZero k] (hg : InfinityCat.IsInvertibleEdge g)
    (hκ : κ ≫ nerveMap (CategoryOfElements.π (homsFrom (Spec.componentsAlg A))) =
      (Spec A).proj ≫ piZero k)
    (hid : nerveEquiv (κ.app _ (Spec.identityPoint A)) = homsFromId _)
    {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k} (hθ : IsReductionTransformation k θ)
    {w j : (deRham (Spec A)).points _⦋0⦌} (e₁ : Edge w j) {b b' : (animatedAlgebras k) _⦋0⦌}
    (E₁ : Edge b b') (E₂ : Edge b' A) (hw : (deRham (Spec A)).proj.app _ w = b)
    (hj : (deRham (Spec A)).proj.app _ j = b')
    (he₁ : (deRham (Spec A)).proj.app _ e₁.edge = E₁.edge)
    (γ : Spec.componentsAlg A ⟶ nerveEquiv ((reducedPoints k ≫ piZero k).app _ b))
    (hclass : nerveEquiv ((toReducedPoint (Spec A) ≫ κ).app _ w) =
      (⟨_, ⟨γ⟩⟩ : (homsFrom (Spec.componentsAlg A)).Elements))
    (hγ : γ ≫ nerve.homEquiv (E₁.map (reducedPoints k ≫ piZero k)) ≫
      nerve.homEquiv (E₂.map (reducedPoints k ≫ piZero k)) = reductionClass hθ A)
    {q : Spec A ⟶ deRham (Spec A)} (hq : IsToDeRham q) :
    ∃ e : Edge j ((Hom.points q).app _ (Spec.identityPoint A)),
      (deRham (Spec A)).proj.app _ e.edge = E₂.edge := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations (deRham (Spec A)).proj := (deRham (Spec A)).property
  have := hW.innerFibration
  obtain ⟨θ₁, hθ₁, H, hH, hH₀, hH₁⟩ := hq
  have ha : (toReducedPoint (Spec A) ≫ κ) ≫ nerveMap (CategoryOfElements.π _) =
      (deRham (Spec A)).proj ≫ reducedPoints k ≫ piZero k := by
    rw [Category.assoc, hκ]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ piZero k) (isPullback_fibreProduct _ _).w).trans (Category.assoc _ _ _))
  let y₁ : (deRham (Spec A)).points _⦋0⦌ := (Hom.points q).app _ (Spec.identityPoint A)
  have hy₁ : (deRham (Spec A)).proj.app _ y₁ = A :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj q) _) _).trans
      (Spec.proj_identityPoint A)
  have hy₁' : (Spec A).proj.app _ ((toReducedPoint (Spec A)).app _ y₁) =
      (reducedPoints k).app _ A :=
    y₁.2.trans (congrArg ((reducedPoints k).app _) hy₁)
  -- the class of the image of the identity point
  let he : Edge (Spec.identityPoint A) ((toReducedPoint (Spec A)).app _ y₁) :=
    MapEdge.component H hH₀ hH₁ (Spec.identityPoint A)
  have hhe : (Spec A).proj.app _ he.edge = (MapEdge.component θ₁ hθ₁.1 hθ₁.2.1 A).edge := by
    change (Spec A).proj.app _ (SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ H)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, SSet.const_comp,
      Spec.proj_identityPoint]
    rfl
  let m₁ : homsFromId _ ⟶ nerveEquiv (κ.app _ ((toReducedPoint (Spec A)).app _ y₁)) :=
    eqToHom hid.symm ≫ nerve.homEquiv (he.map κ)
  have hm₁ : m₁.val = reductionClass hθ A ≫ eqToHom (classObj_fst hκ hy₁').symm := by
    change (eqToHom hid.symm).val ≫ (nerve.homEquiv (he.map κ)).val = _
    rw [homEquiv_map_val hκ he _ (Spec.proj_identityPoint A) hy₁' hhe, elements_eqToHom_val,
      reductionClass_eq hθ hθ₁ hg]
    simp [reductionClass]
  -- the class of the end of a lift of `E₂`
  obtain ⟨e₂', he₂s, he₂⟩ := hW.exists_lift_edge j E₂.edge (E₂.src_eq.trans hj.symm)
  let y₂ : (deRham (Spec A)).points _⦋0⦌ := (deRham (Spec A)).points.δ 0 e₂'
  let e₂ : Edge j y₂ := Edge.mk e₂' he₂s rfl
  have hy₂ : (deRham (Spec A)).proj.app _ y₂ = A :=
    (δ_naturality_apply _ 0 e₂').trans
      ((congrArg ((animatedAlgebras k).δ 0) he₂).trans E₂.tgt_eq)
  let p₀ : (homsFrom (Spec.componentsAlg A)).Elements := ⟨_, ⟨γ⟩⟩
  let m₂ : homsFromId _ ⟶ nerveEquiv ((toReducedPoint (Spec A) ≫ κ).app _ y₂) :=
    (CategoryOfElements.homMk _ p₀ γ (ULift.ext _ _ (Category.id_comp γ))) ≫
      eqToHom hclass.symm ≫ nerve.homEquiv (e₁.map (toReducedPoint (Spec A) ≫ κ)) ≫
        nerve.homEquiv (e₂.map (toReducedPoint (Spec A) ≫ κ))
  have hm₂ : m₂.val = reductionClass hθ A ≫ eqToHom (classObj_fst ha hy₂).symm := by
    change γ ≫ (eqToHom hclass.symm).val ≫
      (nerve.homEquiv (e₁.map (toReducedPoint (Spec A) ≫ κ))).val ≫
        (nerve.homEquiv (e₂.map (toReducedPoint (Spec A) ≫ κ))).val = _
    rw [homEquiv_map_val ha e₁ E₁ hw hj he₁, homEquiv_map_val ha e₂ E₂ hj hy₂ he₂, ← hγ]
    refine (congrArg (fun φ => γ ≫ φ ≫ _) (elements_eqToHom_val _ hclass.symm)).trans ?_
    exact comp_transports _ _ _ _ _ _ _ _
  have hcls : κ.app _ y₂.1.1 = κ.app _ y₁.1.1 := nerveEquiv.injective
    (elements_eq_of_hom_of_val m₂ m₁
      ((classObj_fst ha hy₂).trans (classObj_fst ha hy₁).symm) (by
        rw [hm₁, hm₂]
        exact (Category.assoc _ _ _).trans
          (congrArg (reductionClass hθ A ≫ ·) (eqToHom_trans _ _))))
  obtain ⟨v, hv⟩ := exists_edge_of_class_eq hg hκ hid hy₂ hy₁ hcls
  let h : Edge ((deRham (Spec A)).proj.app _ j) ((deRham (Spec A)).proj.app _ y₁) :=
    E₂.ofEq hj.symm hy₁.symm
  have s : Edge.CompStruct (e₂.map (deRham (Spec A)).proj) (v.map (deRham (Spec A)).proj) h :=
    (Edge.CompStruct.compId E₂).ofEq he₂.symm hv.symm rfl
  obtain ⟨e, he', -⟩ := exists_compStruct_over e₂ v s
  exact ⟨e, he'⟩

/-- The class of the point `k[X]`. -/
theorem pointClass_finiteTaut (ε : Φ ≅ 𝟭 (CommAlgCat.{u} k))
    (c : Spec.componentsAlg A ≅
      (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k (Polynomial k))) :
    pointClass (P := finitePoints k) (reducedTypeIso ε) c (fun _ h => h) (finiteTaut k) =
      c.hom ≫ (reducedTypeIso ε).inv.app ((finitePointsToAlgebras k).obj (finiteTaut k)) := by
  have hr : reducedClass (finiteTaut k).obj =
      (CommAlgCat.nilradicalReduction k).map (𝟙 (CommAlgCat.of k (Polynomial k))) :=
    congrArg (CommAlgCat.nilradicalReduction k).map
      (CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _)))
  refine (congrArg (fun φ => c.hom ≫ φ ≫
    (reducedIso (reducedTypeIso ε) (P := finitePoints k) (fun _ h => h) (finiteTaut k)).hom)
    (hr.trans ((CommAlgCat.nilradicalReduction k).map_id _))).trans ?_
  exact congrArg (c.hom ≫ ·) (Category.id_comp _)

/-- Every isomorphism onto the reduced algebra of `k[X]` is the class of the point `k[X]`. -/
theorem exists_pointClass_finiteTaut_eq (ε : Φ ≅ 𝟭 (CommAlgCat.{u} k)) {x : CommAlgCat.{u} k}
    (hu : x = (reducedTypeFunctor Φ ⋙ Φ).obj ((finitePointsToAlgebras k).obj (finiteTaut k)))
    (γ : Spec.componentsAlg A ≅ x) :
    ∃ c : Spec.componentsAlg A ≅
        (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k (Polynomial k)),
      (⟨_, ⟨pointClass (P := finitePoints k) (reducedTypeIso ε) c (fun _ h => h)
          (finiteTaut k)⟩⟩ : (homsFrom (Spec.componentsAlg A)).Elements) = ⟨x, ⟨γ.hom⟩⟩ := by
  refine ⟨γ ≪≫ eqToIso hu ≪≫
    (reducedTypeIso ε).app ((finitePointsToAlgebras k).obj (finiteTaut k)), ?_⟩
  rw [pointClass_finiteTaut ε, homsFrom_congr hu γ.hom]
  refine congrArg (fun φ => (⟨_, ⟨φ⟩⟩ : (homsFrom (Spec.componentsAlg A)).Elements)) ?_
  exact (Category.assoc _ _ _).trans (congrArg (γ.hom ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (eqToHom hu ≫ ·)
      ((reducedTypeIso ε).hom_inv_id_app _)).trans (Category.comp_id _))))

/-- The reduced components of the discrete algebra of the point `k[X]`. -/
theorem piZero_reducedPoints_finiteTaut (hΦ : ofAlgebraFunctor k ≫ piZero k = nerveMap Φ) :
    nerveEquiv ((reducedPoints k ≫ piZero k).app _ ((finiteTypeEmbedding k).app _
      ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k)))) =
      (reducedTypeFunctor Φ ⋙ Φ).obj ((finitePointsToAlgebras k).obj (finiteTaut k)) := by
  have h : finiteTypeEmbedding k ≫ reducedPoints k ≫ piZero k =
      nerveMap (reducedTypeFunctor Φ) ≫ nerveMap Φ := by
    rw [← Category.assoc, ← nerveMap_reducedTypeFunctor hΦ, Category.assoc, hΦ]
  exact (congrArg nerveEquiv (comp_app_apply _ _ _).symm).trans
    (congrArg (fun φ : nerve (finiteTypeAlgebras k).FullSubcategory ⟶ nerve (CommAlgCat.{u} k) =>
      nerveEquiv (φ.app _ ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k)))) h)

/-- The points of finite type, with the class of `k[X]` that two invertible edges carry to that of
the quotient by the nilradical. -/
theorem exists_classifiedModel [CharZero k] (hg : InfinityCat.IsInvertibleEdge g)
    (hκ : κ ≫ nerveMap (CategoryOfElements.π (homsFrom (Spec.componentsAlg A))) =
      (Spec A).proj ≫ piZero k)
    (hid : nerveEquiv (κ.app _ (Spec.identityPoint A)) = homsFromId _)
    {θr : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k} (hθr : IsReductionTransformation k θr)
    {b' : (animatedAlgebras k) _⦋0⦌}
    (E₁ : Edge ((finiteTypeEmbedding k).app _
      ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k))) b')
    (E₂ : Edge b' A) (hE₁ : InfinityCat.IsInvertibleEdge E₁)
    (hE₂ : InfinityCat.IsInvertibleEdge E₂) :
    ∃ θ : (nerve (finitePoints k).FullSubcategory : SSet.{u + 1}) ⟶
        restrictedPoints (deRham (Spec A)) (finiteTypeEmbedding k),
      InfinityCat.IsEquivalence θ ∧
      θ ≫ restrictedPoints.base _ _ = nerveMap (finitePointsToAlgebras k) ∧
      ∃ γ : Spec.componentsAlg A ⟶ nerveEquiv ((reducedPoints k ≫ piZero k).app _
          ((finiteTypeEmbedding k).app _
            ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k)))),
        nerveEquiv ((toReducedPoint (Spec A) ≫ κ).app _
            ((θ ≫ restrictedPoints.point _ _).app _ (finiteTautVertex k))) =
          (⟨_, ⟨γ⟩⟩ : (homsFrom (Spec.componentsAlg A)).Elements) ∧
        γ ≫ nerve.homEquiv (E₁.map (reducedPoints k ≫ piZero k)) ≫
          nerve.homEquiv (E₂.map (reducedPoints k ≫ piZero k)) = reductionClass hθr A := by
  obtain ⟨Φ, ⟨ε⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have := isReduced_piZero_of_edge hg
  obtain ⟨γ, hγ⟩ := exists_iso_comp_eq (reductionClass hθr A)
    (nerve.homEquiv (E₁.map (reducedPoints k ≫ piZero k)))
    (nerve.homEquiv (E₂.map (reducedPoints k ≫ piZero k))) (isIso_reductionClass hθr _)
    (isIso_homEquiv_map _ hE₁) (isIso_homEquiv_map _ hE₂)
  obtain ⟨c, hc⟩ := exists_pointClass_finiteTaut_eq ε (piZero_reducedPoints_finiteTaut hΦ) γ
  obtain ⟨θ, hθ, hθb, hθκ⟩ := exists_classifiedPoints hg hκ hid hΦ ε c
  exact ⟨θ, hθ, hθb, γ.hom, hθκ.trans hc, hγ⟩

/-- The points of finite type, moved along a natural equivalence of their algebras and modelling
the points of the de Rham prestack, with `k[X]` joined to the image of the identity point. -/
theorem exists_modelPoints [CharZero k]
    {m : (nerve (finitePoints k).FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (hm : AreNaturallyEquivalent (nerveMap (finitePointsToAlgebras k) ≫ finiteTypeEmbedding k) m)
    (E₂ : Edge (m.app _ (finiteTautVertex k)) A) (hE₂ : InfinityCat.IsInvertibleEdge E₂) :
    ∃ θ : (nerve (finitePoints k).FullSubcategory : SSet.{u + 1}) ⟶
        restrictedPoints (deRham (Spec A)) (finiteTypeEmbedding k),
      InfinityCat.IsEquivalence θ ∧
      ∃ j : (nerve (finitePoints k).FullSubcategory : SSet.{u + 1}) ⟶ (deRham (Spec A)).points,
        j ≫ (deRham (Spec A)).proj = m ∧
        AreNaturallyEquivalent (θ ≫ restrictedPoints.point _ _) j ∧
        ∀ q : Spec A ⟶ deRham (Spec A), IsToDeRham q →
          ∃ e : Edge (j.app _ (finiteTautVertex k))
              ((Hom.points q).app _ (Spec.identityPoint A)),
            (deRham (Spec A)).proj.app _ e.edge = E₂.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨HN, hN₀, hN₁, hN⟩ := hm
  let E₁ : Edge ((finiteTypeEmbedding k).app _
      ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k)))
      (m.app _ (finiteTautVertex k)) := MapEdge.component HN hN₀ hN₁ (finiteTautVertex k)
  have hE₁ : InfinityCat.IsInvertibleEdge E₁ :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := E₁) rfl (hN (finiteTautVertex k))
  obtain ⟨g', hg'⟩ := exists_invertible_reverse hE₁ hE₂
  have hb : (finiteTypeEmbedding k).app (op ⦋0⦌)
      ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k)) =
        (ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))) :=
    congrArg ((ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hg : InfinityCat.IsInvertibleEdge (g'.ofEq rfl hb) :=
    isInvertibleEdge_of_edge_eq (f := g') rfl hg'
  obtain ⟨κ, hκ, hid⟩ := Spec.exists_classes A
  -- the class of the point `k[X]`
  obtain ⟨θr, hθr⟩ := exists_isReductionTransformation k
  obtain ⟨θ, hθ, hθb, γ, hθκ, hγ⟩ := exists_classifiedModel hg hκ hid hθr E₁ E₂ hE₁ hE₂
  obtain ⟨j, hj, hjθ, hje⟩ := exists_transported_points
    (θ := θ ≫ restrictedPoints.point _ _)
    (hN₀.trans ((Category.assoc _ _ _).trans
      ((congrArg (θ ≫ ·) (restrictedPoints.point_proj _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ finiteTypeEmbedding k) hθb)))).symm)
    hN₁ hN
  refine ⟨θ, hθ, j, hj, hjθ, fun q hq => ?_⟩
  obtain ⟨e₁, he₁⟩ := hje (finiteTautVertex k)
  have hj₀ : (deRham (Spec A)).proj.app _ (j.app _ (finiteTautVertex k)) =
      m.app _ (finiteTautVertex k) := ConcreteCategory.congr_hom (NatTrans.congr_app hj _) _
  have hw : (deRham (Spec A)).proj.app _
      ((θ ≫ restrictedPoints.point _ _).app _ (finiteTautVertex k)) =
        (finiteTypeEmbedding k).app _
          ((nerveMap (finitePointsToAlgebras k)).app _ (finiteTautVertex k)) :=
    (congrArg ((deRham (Spec A)).proj.app _) e₁.src_eq.symm).trans
      ((δ_naturality_apply _ 1 e₁.edge).trans
        ((congrArg ((animatedAlgebras k).δ 1) he₁).trans E₁.src_eq))
  exact exists_edge_to_image hg hκ hid hθr e₁ E₁ E₂ hw hj₀ he₁ γ hθκ hγ hq

end DerivedGeometry.DeRhamLine

end
