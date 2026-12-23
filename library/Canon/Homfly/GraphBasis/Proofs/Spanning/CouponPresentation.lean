/-
The invariant of a graph is linear in the colour of each coupon.
-/
import Canon.Bridge.Proofs.CGP.PresentationDrawing
import Canon.Homfly.GraphBasis.Proofs.Spanning.CouponColour
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphSubstitution
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabValue

/-!
# The invariant as a function of the colour of a coupon

Graphs that differ only in the colour of one square have one presentation, with another colour at
one coupon.  The value of that presentation is linear in this colour.

## Main definitions

* `SkeinStructure.GraphBasis.setSquareColour`: a set of coloured squares with a new colour at one.

## Main results

* `SkeinStructure.GraphBasis.image_snd_updateCoupon`: the image of a diagram with a new colour.
* `SkeinStructure.GraphBasis.exists_linear_isGraphInvariant`: invariants linear in the colour.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

section Squares

variable {C : Type u} [Category.{v} C] {X : Type*}

/-- The set `S` of coloured squares with the colour `a` at the coupon of the square `w`. -/
def setSquareColour (S : Set ((unitSquare → X) × Arrow C)) (w : unitSquare → X) (a : Arrow C) :
    Set ((unitSquare → X) × Arrow C) :=
  {p ∈ S | ¬ IsSameCoupon w p.1} ∪ {p | IsSameCoupon w p.1 ∧ p.2 = a}

/-- Only the last colour counts. -/
theorem setSquareColour_setSquareColour (S : Set ((unitSquare → X) × Arrow C))
    (w : unitSquare → X) (a b : Arrow C) :
    setSquareColour (setSquareColour S w a) w b = setSquareColour S w b := by
  refine Set.ext fun p => or_congr ⟨?_, fun h => ⟨Or.inl h, h.2⟩⟩ Iff.rfl
  rintro ⟨h | h, hn⟩
  · exact h
  · exact absurd h.1 hn

/-- The square counts up to its parametrisation. -/
theorem setSquareColour_congr (S : Set ((unitSquare → X) × Arrow C)) {w w' : unitSquare → X}
    (h : IsSameCoupon w w') (a : Arrow C) : setSquareColour S w a = setSquareColour S w' a := by
  have e : ∀ v, IsSameCoupon w v ↔ IsSameCoupon w' v := fun v =>
    ⟨h.symm.trans, h.trans⟩
  simp only [setSquareColour, e]

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} (D : Diagram A B)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The image of a diagram with a new colour at one coupon is the image with that colour at the
image of its square. -/
theorem image_snd_updateCoupon (ψ : ℝ × ℝ × ℝ → M) {N : Set (ℝ × ℝ × ℝ)} (hψ : InjOn ψ N)
    (hN : ∀ d, ∀ q ∈ unitSquare, D.plaque d q ∈ N) (c : Fin D.graph.coupons) (x : CouponSpace D c) :
    (Figure.image I ψ (updateCoupon D c x).figure).2 =
      setSquareColour (Figure.image I ψ D.figure).2
        (ψ ∘ unitSquare.domRestrict (D.plaque c)) (Arrow.mk x) := by
  have hsep : ∀ d, unitSquare.domRestrict (D.plaque d) ≠ unitSquare.domRestrict (D.plaque c) →
      ∀ v, IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque d)) v →
        ¬ IsSameCoupon (ψ ∘ unitSquare.domRestrict (D.plaque c)) v := by
    intro d hd v h h'
    obtain ⟨ρ, hρ, -⟩ := h.trans h'.symm
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    obtain ⟨rfl, -⟩ := D.plaque_injective d c _ _ (ρ ⟨_, h0⟩).2 h0
      (hψ (hN d _ (ρ ⟨_, h0⟩).2) (hN c _ h0) (hρ ⟨_, h0⟩).symm)
    exact hd rfl
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨w, hw, hp, hs⟩
    rw [figure_snd_updateCoupon] at hw
    rcases hw with ⟨⟨d, rfl⟩, hd⟩ | rfl
    · exact Or.inl ⟨⟨_, ⟨d, rfl⟩, hp, hs⟩, hsep d hd _ hs⟩
    · exact Or.inr ⟨hs, hp⟩
  · rintro (⟨⟨w, ⟨d, rfl⟩, hp, hs⟩, hn⟩ | ⟨hs, hp⟩)
    · refine ⟨_, ?_, hp, hs⟩
      rw [figure_snd_updateCoupon]
      exact Or.inl ⟨mem_range_self d, fun e => hn (e ▸ hs)⟩
    · refine ⟨(unitSquare.domRestrict (D.plaque c), Arrow.mk x), ?_, hp, hs⟩
      rw [figure_snd_updateCoupon]
      exact Or.inr rfl

end Squares

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Linearity of the invariant.**  Graphs with one figure but for the colour at one square have
invariants that are linear in that colour. -/
theorem exists_linear_isGraphInvariant (hmod : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {P Q : C}
    (T : (P ⟶ Q) → InManifold C M.orientation)
    (S₁ : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C))
    (R : Set ((unitSquare → M.carrier) × Arrow C)) (w : unitSquare → M.carrier)
    (hT : ∀ x, (T x).figure = (S₁, setSquareColour R w (Arrow.mk x))) :
    ∃ z : (P ⟶ Q) → k, IsLinearMap k z ∧
      ∀ x, ReshetikhinTuraev.IsGraphInvariant k θ D (T x) 0 (z x) := by
  obtain ⟨hfin, -⟩ := hmod.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have := hmod.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu := hmod.1.1.unit_end
  have hθ : TensorCat.IsRibbon θ := hmod.1.2
  obtain ⟨m, L, Tb, φ, Λ, κ, hP⟩ := CGP.exists_isSurgeryPresentation (T 0)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((hT 0).symm.trans hP.2.2.2)
  have hw : (w, Arrow.mk (0 : P ⟶ Q)) ∈ setSquareColour R w (Arrow.mk (0 : P ⟶ Q)) :=
    Or.inr ⟨IsSameCoupon.refl w, rfl⟩
  rw [e₂] at hw
  obtain ⟨_, ⟨c, rfl⟩, hcol, hsame⟩ := hw
  have hl : Λ.graph.baseColour Λ.colouring.ribbon c false = P :=
    (congrArg (fun a : Arrow C => a.left) hcol).symm
  have hr : Q = Λ.graph.baseColour Λ.colouring.ribbon c true :=
    congrArg (fun a : Arrow C => a.right) hcol
  have hA : ∀ {P Q P' Q' : C} (h : P' = P) (h' : Q = Q') (f : P ⟶ Q),
      Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
    intro P Q P' Q' h h' f
    subst h h'
    simp
  have hrest : ∀ d, ∀ q ∈ unitSquare, Λ.plaque d q ∈ hP.rest.support := fun d q hq => by
    rw [CGP.IsSurgeryPresentation.rest, Diagram.support_withoutAnnuli]
    exact Or.inr (mem_iUnion.2 ⟨d, q, hq, rfl⟩)
  have hPx : ∀ x, CGP.IsSurgeryPresentation Tb φ (updateCoupon Λ c (eqToHom hl ≫ x ≫ eqToHom hr))
      κ (T x) := fun x => by
    refine ⟨hP.1, hP.2.1, hP.2.2.1, (hT x).trans (Prod.ext e₁ ?_)⟩
    refine Eq.trans ?_ (image_snd_updateCoupon (I := 𝓡 3) Λ (φ ∘ CGP.sphereChart)
      hP.drawing.2.2.2.2.1 (fun d q hq => hP.mem_complement_sphereChart (hrest d q hq)) c _).symm
    rw [setSquareColour_congr _ hsame, hA, ← setSquareColour_setSquareColour R w (Arrow.mk 0) _]
    exact congrArg (setSquareColour · w (Arrow.mk x)) e₂
  have hann : ∀ j, Λ.graph.annular (κ j) = true := fun j => (hP.2.2.1 j).1
  have hbase : ∀ (col : Fin m → TensorCat.SimpleClass C) top,
      (Λ.recolourAnnuli hann fun j => (col j).out).graph.baseColour
        (Λ.recolourAnnuli hann fun j => (col j).out).colouring.ribbon c top =
      Λ.graph.baseColour Λ.colouring.ribbon c top := fun col top =>
    Λ.graph.baseColour_congr
      (Λ.annuliColours_of_not_annular (κ := κ) hann fun j => (col j).out) c top
  choose G hG using fun (x : P ⟶ Q) (col : Fin m → TensorCat.SimpleClass C) =>
    ((updateCoupon Λ c (eqToHom hl ≫ x ≫ eqToHom hr)).recolourAnnuli
      (fun j => ((hPx x).2.2.1 j).1) fun j => (col j).out).exists_isPresentedBy_expression
  let p : (Boundary.empty : Boundary C).evalObj ≅ 𝟙_ C :=
    RibbonDiagramB.rowEval (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
  let y : ∀ (col : Fin m → TensorCat.SimpleClass C), (P ⟶ Q) →
      CouponSpace (Λ.recolourAnnuli hann fun j => (col j).out) c := fun col x =>
    eqToHom ((hbase col false).trans hl) ≫ x ≫ eqToHom (hr.trans (hbase col true).symm)
  have hval : ∀ x col, RibbonDiagramB.eval θ (G x col) = p.inv ≫
      (updateCoupon (Λ.recolourAnnuli hann fun j => (col j).out) c (y col x)).presentedVal hθ
        Boundary.isCentred_empty Boundary.isCentred_empty ≫ p.hom := fun x col => by
    obtain ⟨T₀, hT₀, hdef⟩ := hG x col
    have h₀ : p.hom ≫ RibbonDiagramB.eval θ (G x col) ≫ p.inv = _ :=
      (RibbonDiagramB.hasValue_presentedVal hθ (G x col) T₀ hT₀).symm.trans
        (hdef.presentedVal_eq hθ Boundary.isCentred_empty Boundary.isCentred_empty)
    have hfig : ((updateCoupon Λ c (eqToHom hl ≫ x ≫ eqToHom hr)).recolourAnnuli
        (fun j => ((hPx x).2.2.1 j).1) fun j => (col j).out).figure =
        (updateCoupon (Λ.recolourAnnuli hann fun j => (col j).out) c (y col x)).figure := by
      refine Prod.ext rfl ?_
      rw [((updateCoupon Λ c _).figure_recolourAnnuli hP.2.1 _ _).1, figure_snd_updateCoupon]
      erw [figure_snd_updateCoupon, (Λ.figure_recolourAnnuli hP.2.1 hann _).1, hA, hA]
      rfl
    have conj : ∀ {X Y : C} (p : X ≅ Y) {f : Y ⟶ Y} {g : X ⟶ X},
        p.hom ≫ f ≫ p.inv = g → f = p.inv ≫ g ≫ p.hom := by
      rintro X Y p f g rfl
      simp
    exact conj p (h₀.trans (Diagram.presentedVal_eq_of_figure_eq hθ _ _ hfig))
  refine ⟨_, ?_, fun x => isGraphInvariant_of_presentation hmod hS hD (hPx x) (G x) (hG x)⟩
  have hlin : ∀ col, IsLinearMap k fun x =>
      endScalar k (RibbonDiagramB.eval θ (G x col) : 𝟙_ C ⟶ 𝟙_ C) := fun col => by
    obtain ⟨hadd, hsmul⟩ := isLinearMap_presentedVal_updateCoupon (k := k)
      (Λ.recolourAnnuli hann fun j => (col j).out) hθ Boundary.isCentred_empty
      Boundary.isCentred_empty c
    constructor <;> intros
    · refine Eq.trans (congrArg (endScalar k) ?_) (endScalar_add hu _ _)
      refine (hval _ col).trans (Eq.trans ?_ (congrArg₂ (· + ·) (hval _ col) (hval _ col)).symm)
      simp [y, hadd, Preadditive.add_comp, Preadditive.comp_add]
      rfl
    · refine Eq.trans (congrArg (endScalar k) ?_) (endScalar_smul hu _ _)
      refine (hval _ col).trans (Eq.trans ?_ (congrArg (_ • ·) (hval _ col)).symm)
      simp [y, hsmul]
      rfl
  constructor <;> intros <;>
    simp only [(hlin _).map_add, (hlin _).map_smul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, mul_add, mul_left_comm]

end SkeinStructure.GraphBasis

end
