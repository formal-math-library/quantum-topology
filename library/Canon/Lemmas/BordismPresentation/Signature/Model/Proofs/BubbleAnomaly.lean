/-
The signature of the bubble with the twist on one leg.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.Anomaly
import Canon.Lemmas.BordismPresentation.Signature.Forget.Paragraph
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleSides
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusDefect
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusType
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.SignatureDiffeomorph

/-!
# The anomaly of good data of the circle

In good data of the circle the middle `Δ ≫ m` of a bubble has a torus as its closed-up surface.
So a bubble whose legs are turned `i` and `j` times, made of cells of weight zero, has signature
minus the sign of `i + j`.  The bubble with the twist on one leg has the class of an identity and
signature `-1`.

## Main results

* `BordismPresentation.Signature.IsGoodData.nonempty_homeomorph_torus`.
* `BordismPresentation.Signature.IsGoodData.isSignature_bubble`.
* `BordismPresentation.Signature.IsGoodData.isSignature_bubble_twist`.
* `BordismPresentation.Signature.bordismClass_bubble_twist`.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open Set AlgebraicTopology
open Manifold (IsFundamentalCycle)
open scoped Manifold ContDiff Topology CategoryTheory.Prod
open BordismPresentation.Model BordismPresentation.SignatureLayer
open Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Signature

/-- A bordism compared with a connected surface of genus zero is one. -/
theorem connectedSpace_and_genus_of_comparison {M : SymMonBicat.{1, 1, 1}}
    {obj : M.carrier → ClosedOrientedManifold 1}
    {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
    {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
    {K : MonoidalCells 1 M obj hom hom₂} {a b : M.carrier} {X Y : ClosedOrientedManifold 1}
    {hx : obj a = X} {hy : obj b = Y} {f : a ⟶ b} {f' : BordismB X Y}
    (φ : CollarDiffeo (K.bord hx hy f) f')
    (h : ConnectedSpace f'.carrier ∧ ∀ c, genus f' c = 0) :
    ConnectedSpace (hom f).carrier ∧ ∀ c, genus (hom f) c = 0 := by
  subst hx hy
  let p : CollarDiffeo (hom f) f' := φ
  obtain ⟨e, -, -, hg⟩ :=
    BordismB.Equiv.exists_connectedComponentsEquiv (W := hom f) (W' := f')
      ⟨p.toDiffeomorph, p.preserves, p.inCollar, p.outCollar⟩
  have := h.1
  exact ⟨p.toDiffeomorph.toHomeomorph.symm.surjective.connectedSpace
    p.toDiffeomorph.toHomeomorph.symm.continuous, fun c => (hg genusData c).symm.trans (h.2 _)⟩

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

/-- The closed-up surface of the middle of a bubble is a torus. -/
theorem IsGoodData.nonempty_homeomorph_torus (hD : IsGoodData D) (hI : I.IsCircleInput)
    (φm : CollarDiffeo (B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul) I.data.mul)
    (φc : CollarDiffeo (B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul) I.data.comul) :
    Nonempty ((B.hom (D.comul ≫ D.mul)).closed.carrier ≃ₜ TorusCup.Torus) := by
  obtain ⟨ι, κ, hm, -⟩ := hI.circleCells
  let W' : BordismB (circle.sum circle) circle := I.mul
  have hW : ConnectedSpace W'.carrier ∧ ∀ c, genus W' c = 0 :=
    connectedSpace_and_genus_eq_zero_of_isPantsModel hm
  obtain ⟨hP, hPg⟩ := connectedSpace_and_genus_of_comparison
    (f' := W') φm hW
  obtain ⟨hR, hRg⟩ := connectedSpace_and_genus_of_comparison
    (f' := W'.reverse) φc ⟨hW.1, fun c => (genus_reverse W' c).trans (hW.2 c)⟩
  obtain ⟨e⟩ := hD.disc
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : ContractibleSpace (B.obj D.obj).bounding.carrier := e.contractibleSpace
  have : Subsingleton (Bruschlinsky.H1 (B.obj D.obj).bounding.carrier) := ⟨fun a b => by
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective b
    exact Bruschlinsky.cls_eq_cls_iff.2 (Bruschlinsky.isNull_of_contractibleSpace _)⟩
  obtain ⟨hS, -⟩ := B.bicategoryCells.isGluing D.comul D.mul
  refine nonempty_homeomorph_torus_of_isClosedUpSurface ?_ ?_ hRg hPg hS
    (genus_eq_zero_of_subsingleton _) (genus_eq_zero_of_subsingleton _)
    (B.hom (D.comul ≫ D.mul)).isClosedUp
  · rw [show (B.obj D.obj).manifold = circle from hx]
    exact card_circles_circle
  · rw [show (B.obj (B.toSymMonBicat.monoidal.tensorObj D.obj D.obj)).manifold =
      circle.sum circle from B.cells.obj_tensor_eq hx hx]
    exact (card_circles_tensorObj circle circle).trans (by rw [card_circles_circle])

/-- The signature of a manifold is that of the open subset of all its points. -/
theorem isSignature_top_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J 1 M] (o : Manifold.Orientation J M) {k : ℕ} {s : ℤ} :
    Manifold.IsSignature k (o.restrictOpens ⊤) s ↔ Manifold.IsSignature k o s :=
  ⟨fun h => h.map_diffeomorph _ o.preserves_diffeomorphOpensTop.diffeomorph_symm rfl,
    fun h => h.map_diffeomorph _ o.preserves_diffeomorphOpensTop rfl⟩

/-- **The signature of a bubble**: minus the sign of the number of turns of the legs. -/
theorem IsGoodData.isSignature_bubble (hD : IsGoodData D)
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) (F : ForwardsData B.cells D I hx em ec eu ee)
    (hI : I.IsCircleInput) (hcmp : AreDiffeoComparisons D I hx em ec eu ee)
    {G : ℝ → ℝ} (hG : Continuous G) {ρ : ℝ} (hρ : 1 / 12 ≤ ρ) (hG₀ : ∀ r ≤ ρ, G r = 0)
    (hG₁ : ∀ r, legRadius 1 ≤ r → G r = 1) {i j : ℤ}
    {px py : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)}
    (hpx : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), px ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * i * G (legRadius u)) * w))
    (hpy : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), py ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * j * G (legRadius u)) * w))
    {x y : 𝟙 D.obj ⟶ 𝟙 D.obj}
    (hxf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) x
      (TwoBordism.Class.ofDiffeo px))
    (hyf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) y
      (TwoBordism.Class.ofDiffeo py))
    (hx0 : IsGoodZero (B := B) x) (hy0 : IsGoodZero (B := B) y)
    {X : TwoHom (B.hom (𝟙 D.obj)) (B.hom (𝟙 D.obj))}
    (hX : TwoClass.mk X = B.hom₂ (D.bubble x y)) :
    Manifold.IsSignature 1 (X.bounding.orientation.restrictOpens ⊤)
      (SignType.sign (-(i + j))) := by
  obtain ⟨⟨φm, hm⟩, ⟨φc, hc⟩, -, -⟩ := hcmp
  obtain ⟨T⟩ := hD.nonempty_homeomorph_torus hI φm φc
  obtain ⟨q, q', a, hqq, ha, hval, hq, hq'⟩ :=
    exists_bubble_sides F hI hm hc hG hρ hG₀ hG₁ hpx hpy hxf hyf
  obtain ⟨x₁, y₁, z, e₁, e₂, e₃, hv⟩ :=
    B.bicategoryCells.isVComp D.epsilonDagger (bubbleTail D x y)
  obtain ⟨H, hH⟩ := hq x₁ e₁
  obtain ⟨H', hH'⟩ := hq' y₁ e₂
  have hq₁ : circleClass q = circleClass ((1 : ℤ) • q' + (-(i + j)) • a) := by
    rw [circleClass_add] at hqq ⊢
    rw [hqq]
    push_cast
    module
  have hzero : ∀ {f g : D.obj ⟶ D.obj} {η : f ⟶ g} (w : TwoHom (B.hom f) (B.hom g)),
      TwoClass.mk w = B.hom₂ η → (B.hom₂ η).HasZeroSignature →
      Manifold.IsSignature 1 w.bounding.orientation 0 := fun w hw h0 =>
    (isSignature_top_iff _).1 ((TwoClass.hasZeroSignature_mk_iff w).1 (hw ▸ h0) ⊤ isClosed_univ)
  obtain ⟨u, hu⟩ :=
    z.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
  have key := signature_eq_add_sign hv T hq₁ hH hH' ha (fun {σ} hσ hσ0 {C} hC => by
      have hnb : ∀ w : singularChain _ 3, singularChainBoundary _ 3 w ≠ σ := fun w hw => by
        have hv := hval hσ hσ0 hC
        obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (circleClass a)
        obtain ⟨ψ, hψ⟩ := singularCohomologyB.exists_mk_eq (circleClass q)
        rw [← hφ, ← hψ, hC, cochainCup_eq_cochainCupAux, ← hw,
          linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ) (p := 1) (q := 1)
            (N := 3) rfl φ.1 ψ.1 w, mem_singularCocycles_iff.1 φ.2,
          mem_singularCocycles_iff.1 ψ.2] at hv
        simp only [map_zero, LinearMap.zero_apply, linearCombination_zero_cochain, smul_zero,
          add_zero] at hv
        exact absurd hv (by norm_num)
      rw [hqq, circleClass_add, map_add, map_smul, map_smul, hval hσ hσ0 hC,
        (exists_torus_form T hσ0 hnb hC).1 _]
      simp)
    (hzero x₁ e₁ hD.epsilonDagger.1)
    (hzero y₁ e₂ (hD.isGoodZero_bubbleTail hdet hgood hx0 hy0).1) ((isSignature_top_iff _).1 hu)
  rw [zero_add, zero_add] at key
  exact key ▸ (TwoClass.isSignature_iff_of_mk_eq_mk
    (hX.trans ((congrArg B.hom₂ (bubble_eq_comp D x y)).trans e₃.symm))).2 hu

/-- The twist of the input, as a mapping cylinder with a profile. -/
theorem exists_twist_profile (hI : I.IsCircleInput) :
    ∃ (G : ℝ → ℝ) (ρ : ℝ)
      (P Q : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)),
      Continuous G ∧ 1 / 12 ≤ ρ ∧ (∀ r ≤ ρ, G r = 0) ∧ (∀ r, legRadius 1 ≤ r → G r = 1) ∧
      I.data.twist.hom = TwoBordism.Class.ofDiffeo P ∧
      I.data.twist.inv = TwoBordism.Class.ofDiffeo Q ∧
      (∀ (u : Icc (0 : ℝ) 1) (w : Circle), P ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm
          (u, Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * G (legRadius u)) * w)) ∧
      ∀ (u : Icc (0 : ℝ) 1) (w : Circle), Q ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm
          (u, Circle.exp (2 * Real.pi * ((-1 : ℤ) : ℝ) * G (legRadius u)) * w) := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain ⟨G, ρ, P, hG, hρ, -, hG₀, hG₁, hPt, hP⟩ := exists_legProfile
  have hθ' : I.data.twist.hom = TwoBordism.Class.ofDiffeo P :=
    TwoBordism.Class.IsDehnTwist.unique hθ hPt
  refine ⟨G, ρ, P, P.symm, hG.continuous, hρ.le, hG₀, hG₁, hθ', inv_eq_ofDiffeo _ P hθ',
    fun u w => by simpa using hP u w, fun u w => ?_⟩
  refine P.toDiffeomorph.symm_apply_eq.2 ((hP u _).trans ?_).symm
  rw [← mul_assoc, ← Circle.exp_add]
  simp

/-- The identity turns no leg. -/
theorem id_turns_zero (G : ℝ → ℝ) (u : Icc (0 : ℝ) 1) (w : Circle) :
    CollarDiffeo.refl (BordismB.cylinder circle) ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * ((0 : ℤ) : ℝ) * G (legRadius u)) * w) := by
  simp

/-- The identity is forwarded to the mapping cylinder of the identity. -/
theorem forwards_id_ofDiffeo_refl :
    B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) (𝟙 (𝟙 D.obj))
      (TwoBordism.Class.ofDiffeo (CollarDiffeo.refl (BordismB.cylinder circle))) :=
  (congrArg (B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) (𝟙 (𝟙 D.obj)))
    (TwoBordism.Class.ofDiffeo_refl _)).mpr
      (MonoidalCells.Forwards.id (K := B.cells) (B.cells.idIso hx))

/-- **The bubble with the twist on one leg has signature `-1`.** -/
theorem IsGoodData.isSignature_bubble_twist (hD : IsGoodData D)
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) (F : ForwardsData B.cells D I hx em ec eu ee)
    (hI : I.IsCircleInput) (hcmp : AreDiffeoComparisons D I hx em ec eu ee)
    {X : TwoHom (B.hom (𝟙 D.obj)) (B.hom (𝟙 D.obj))}
    (hX : TwoClass.mk X = B.hom₂ (D.bubble D.twist.hom (𝟙 _))) :
    Manifold.IsSignature 1 (X.bounding.orientation.restrictOpens ⊤) (-1) := by
  obtain ⟨G, ρ, P, Q, hG, hρ, hG₀, hG₁, hP, -, hP', -⟩ := exists_twist_profile hI
  simpa using hD.isSignature_bubble hdet hgood F hI hcmp hG hρ hG₀ hG₁ hP'
    (id_turns_zero G) (hP ▸ F.twist) forwards_id_ofDiffeo_refl hD.twist.1
    ((isCellClosed_isGoodZero hdet hgood).id _) hX

/-- **The bubble with the twist on one leg has the class of the identity.** -/
theorem bordismClass_bubble_twist (F : ForwardsData B.cells D I hx em ec eu ee)
    (hI : I.IsCircleInput) :
    (B.hom₂ (D.bubble D.twist.hom (𝟙 _))).bordismClass =
      (B.hom₂ (𝟙 (𝟙 D.obj))).bordismClass := by
  refine (B.cells.forget_eq_iff (hx := hx) (hy := hx)).1 (MonoidalCells.Forwards.forget_eq
    (i := B.cells.idIso hx) (j := B.cells.idIso hx) ?_
    (MonoidalCells.Forwards.id (K := B.cells) (B.cells.idIso hx)))
  have h : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx)
      (D.epsilonDagger ≫ bubbleTail D D.twist.hom (𝟙 _))
      (I.data.epsilonDagger ≫ bubbleTail I.data I.data.twist.hom (𝟙 _)) :=
    F.epsilonDagger.comp
      (forwards_bubbleTail F F.twist (MonoidalCells.Forwards.id (K := B.cells) (B.cells.idIso hx)))
  rw [bubble_eq_comp]
  exact (congrArg (B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx)
    (D.epsilonDagger ≫ bubbleTail D D.twist.hom (𝟙 _)))
    ((bubble_eq_comp I.data I.data.twist.hom (𝟙 _)).symm.trans hI.bubble_twist_id)).mp h

end BordismPresentation.Signature
