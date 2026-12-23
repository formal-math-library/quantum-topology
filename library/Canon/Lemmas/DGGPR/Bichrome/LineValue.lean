import Canon.Lemmas.DGGPR.Bichrome.ClosedValue
import Canon.Lemmas.DGGPR.Bichrome.GraphValue
import Canon.Lemmas.DGGPR.Bichrome.Lift
import Canon.Lemmas.DGGPR.ColourPart
import Canon.Lemmas.Lyubashenko.SphereLine
import Canon.Lemmas.FurtherProofs.LaszloTransport.SurgeryNullity
import Canon.Lemmas.RibbonDiagram.PresentedProduct

/-!
# Bichrome graphs of rational lines

The value of a bichrome graph of rational lines is the product of the scalars of its coupons and of
the integral, once for each red cycle. So closed bichrome cobordisms of rational lines have at most
one value.

## Main results

* `DGGPR.IsBichrome.figure_snd_of_isLabelled`: the coupons with one label on all red cycles.
* `Lyubashenko.LabelledLine.eq_of_isGraphValueAt`: graphs in space.
* `Lyubashenko.LabelledLine.eq_of_isRenormalizedGraphValueAt`: graphs in closed manifolds.
* `Lyubashenko.LabelledLine.isClosedValue_unique`: closed bichrome cobordisms have at most one
  value.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB hiding tensorListAppend
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A B : Boundary (BichromeColour C)} {D : Diagram A B}

/-- The coupons of a bichrome graph with one label on all red cycles have the members of the
families for this label. -/
theorem IsBichrome.figure_snd_of_isLabelled (hD : IsBichrome i D) {n : ℕ}
    {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles D.figure Z) {Y : C} {A' B' : Boundary C}
    {D' : Diagram A' B'} (h : IsLabelled D.figure Z (fun _ => Y) D'.figure) :
    D'.figure.2 = (fun w => (w.1, Arrow.mk (w.2.hom.app ⟨Y⟩))) '' D.figure.2 := by
  rw [h.2]
  ext w
  constructor
  · obtain ⟨κ, f'⟩ := w
    rintro ⟨f, Y', ⟨c, hc⟩, hY, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    refine ⟨_, ⟨c, rfl⟩, Prod.ext rfl ?_⟩
    rcases hD.coupon c with ⟨-, f, hf⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact (hf _).trans (hf _).symm
    all_goals
      obtain ⟨b, hb, h2⟩ := List.mem_map.1 (h.symm ▸ List.mem_cons_self)
      have hp := plaque_mem_redPart hb (congrArg Prod.fst h2) zero_mem_unitSquare
      obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ hp)
      rw [hY j ⟨0, zero_mem_unitSquare⟩ (hj ▸ mem_connectedComponentIn hp)]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, Y, hw, fun _ _ _ => rfl, rfl⟩

end DGGPR

namespace Lyubashenko.LabelledLine

open DGGPR RibbonDiagramB

theorem v_tensorListAppend_hom : ∀ l m : List Line, v (tensorListAppend l m).hom = 1
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _ :: _ => rfl
  | _ :: b :: l, m => (congrArg₂ (· * ·) (v_tensorListAppend_hom (b :: l) m) rfl).trans (one_mul 1)

theorem v_rowIso_hom : ∀ X : FreeMonoidalCategory (Line × Bool), v (rowIso X).hom = 1
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => (congrArg₂ (· * ·) (v_tensorListAppend_hom _ _)
      (congrArg₂ (· * ·) (v_rowIso_hom X) (v_rowIso_hom Y))).trans (by norm_num)

theorem v_rowIso_inv (X : FreeMonoidalCategory (Line × Bool)) : v (rowIso X).inv = 1 := by
  have h := congrArg v (rowIso X).hom_inv_id
  rwa [v_comp, v_rowIso_hom, one_mul, v_id] at h

/-- At the identity twist the scalar of an expression is the product of those of its coupons. -/
theorem v_eval_eq_couponProduct {X Y : FreeMonoidalCategory (Line × Bool)}
    (T : RibbonDiagramB Line X Y) :
    v (RibbonDiagramB.eval (Iso.refl (𝟭 Line)) T) = couponProduct (fun f => v f.hom) T := by
  induction T with
  | comp f g hf hg => exact congrArg₂ (· * ·) hf hg
  | tensor f g hf hg => exact congrArg₂ (· * ·) hf hg
  | struct s => exact v_projectMap s
  | coupon X Y f =>
    refine Eq.symm ((congrArg₂ (· * ·) (v_rowIso_hom X)
      (congrArg₂ (· * ·) rfl (v_rowIso_inv Y))).trans ?_)
    rw [one_mul, mul_one]
    rfl
  | _ => rfl

/-- **Graphs in space**: a value is the product of the scalars of the coupons and of the integral,
once for each red cycle. -/
theorem eq_of_isGraphValueAt {Λ : 𝟙_ Line ⟶ 𝟙_ Line}
    {G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty} {V : Line}
    {x : ℚ} (h : IsGraphValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend Λ scalarForm G V x) :
    x = v Λ ^ (connectedComponentIn (redPart G.figure) '' redPart G.figure).ncard *
      ∏ᶠ s ∈ patches G.figure.2, v (s.2.hom.app ⟨𝟙_ Line⟩) := by
  obtain ⟨n, Z, hV, T, f, hZ, hG', hf, rfl⟩ :=
    Supplements.Bichrome.exists_isPresentedBy_of_isGraphValueAt h
  obtain ⟨G', hl, hp⟩ := hG' fun _ => 𝟙_ Line
  have hn : (connectedComponentIn (redPart G.figure) '' redPart G.figure).ncard = n := by
    rw [← hZ.2, ← image_univ, ncard_image_of_injective _ hZ.1, ncard_univ, Nat.card_fin]
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  have e : patches G'.figure.2 =
      (fun s => (s.1, Arrow.mk (s.2.hom.app ⟨𝟙_ Line⟩))) '' patches G.figure.2 := by
    rw [h.2.2.1.figure_snd_of_isLabelled hZ hl, patches, patches, image_image, image_image]
  have hinj : InjOn (fun s : Set (ℝ × ℝ × ℝ) × Arrow (BichromeColour Line) =>
      (s.1, Arrow.mk (s.2.hom.app ⟨𝟙_ Line⟩))) (patches G.figure.2) := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨_, ⟨c', rfl⟩, rfl⟩ h
    obtain ⟨q, hq⟩ : G.plaque c (0, 0) ∈ range (unitSquare.domRestrict (G.plaque c')) :=
      (congrArg Prod.fst h :).subset ⟨⟨_, h0⟩, rfl⟩
    rw [(G.plaque_injective _ _ _ _ q.2 h0 hq).1]
  have hv := hp.finprod_patches fun f => v f.hom
  rw [e, finprod_mem_image hinj, Supplements.platTrace, couponProduct_closure, couponProduct,
    couponProduct_bottomArcs, one_mul, ← v_eval_eq_couponProduct, ← hf] at hv
  have hf' : v (bottomLegs legs n (fun _ => 𝟙_ Line) V ≫ f) = v f := by
    rw [v_comp, v_bottomLegs, one_mul]
  rw [hn]
  refine Eq.trans ?_ (congrArg (v Λ ^ n * ·) (hf'.symm.trans hv.symm))
  show 1 * (v (powPoint Λ n) * v f) = _
  rw [v_powPoint, one_mul]

/-- The constants of an integral: `D = δ λ` for its scalar `λ`, and `δ` is a sign. -/
theorem eq_mul_of_isRenormalizationPair {Λ : 𝟙_ Line ⟶ 𝟙_ Line} {D δ : ℚ}
    (h : IsRenormalizationPair ℚ (Iso.refl (𝟭 Line)) legs Λ D δ) :
    v Λ ≠ 0 ∧ D = δ * v Λ ∧ δ * δ = 1 := by
  obtain ⟨dp, dm, ⟨ε, θ, hε, hθ, hp, hm, hp0, -⟩, hD, rfl⟩ := h
  have hε : v ε = 1 := by simpa using congrArg v (hε.2 (𝟙_ Line))
  have hθ : v θ.hom = 1 := by simpa using congrArg v (hθ (𝟙_ Line))
  have hθ' : v θ.inv = 1 := by
    have h := congrArg v θ.hom_inv_id
    rwa [v_comp, hθ, one_mul, v_id] at h
  obtain rfl : v Λ = dp := by simpa [hε, hθ] using congrArg v hp
  obtain rfl : v Λ = dm := by simpa [hε, hθ'] using congrArg v hm
  exact ⟨hp0, by field_simp, by field_simp; rw [hD, sq]⟩

/-- **Graphs in closed manifolds**: a value is the product of the scalars of the coupons and of the
integral, once for each red cycle, divided by the scalar of the integral. When `δ = -1` there is a
sign that depends on the first Betti number. -/
theorem eq_of_isRenormalizedGraphValueAt {Λ : 𝟙_ Line ⟶ 𝟙_ Line} {D δ : ℚ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {T : InManifold (BichromeColour Line) o} {V : Line} {z : ℚ}
    (h : DGGPR.IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend Λ scalarForm D δ T V z)
    (x : M) :
    z = δ ^ (Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ) + 1) *
      v Λ ^ ((connectedComponentIn (T.colourPart (BichromeColour.red Line)) ''
        T.colourPart (BichromeColour.red Line)).ncard - 1 : ℤ) *
          ∏ᶠ s ∈ patches T.figure.2, v (s.2.hom.app ⟨𝟙_ Line⟩) := by
  obtain ⟨hR, n, L, Tb, φ, G, κ, y, hp, hκ, hy, rfl⟩ := h
  obtain ⟨h0, rfl, hδ⟩ := eq_mul_of_isRenormalizationPair hR
  obtain ⟨m, Z, -, -, -, hZ, -⟩ :=
    Supplements.Bichrome.exists_isPresentedBy_of_isGraphValueAt hy
  have hc := ncard_cycles hp hκ (hZ.2 ▸ finite_range Z)
  have hP : ∏ᶠ s ∈ patches T.figure.2, v (s.2.hom.app ⟨𝟙_ Line⟩) =
      ∏ᶠ s ∈ patches G.figure.2, v (s.2.hom.app ⟨𝟙_ Line⟩) := by
    rw [hp.2.2.2, patches_image, finprod_mem_image
      (injOn_patches (injOn_outside hp) fun w hw => range_subset_outside hp hw)]
  obtain ⟨l, hl⟩ := hp.1.even_signature_add x
  set σ := ((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).signature
  set b := Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)
  have hδ0 : δ ≠ 0 := left_ne_zero_of_mul_eq_one hδ
  have h2 : δ ^ (-1 - (n : ℤ)) * δ ^ (-σ) = δ ^ (b + 1) := by
    rw [← zpow_add₀ hδ0, show -1 - (n : ℤ) + -σ = (b + 1 : ℕ) + 2 * (-l - 1) by
      push_cast; omega, zpow_add₀ hδ0, zpow_mul, zpow_natCast, zpow_two, hδ, one_zpow, mul_one]
  rw [eq_of_isGraphValueAt hy, hP, show redPart G.figure = colourPart G _ from rfl, hc, mul_zpow,
    ← h2, ← mul_assoc, mul_right_comm (δ ^ _), mul_assoc _ (v Λ ^ _) (v Λ ^ _), ← zpow_natCast,
    ← zpow_add₀ h0]
  congr 3
  push_cast
  ring

/-- **Closed bichrome cobordisms of rational lines have at most one value.** -/
theorem isClosedValue_unique {Λ : 𝟙_ Line ⟶ 𝟙_ Line} {D δ : ℚ} (hδ : δ ≠ 0)
    {X : BichromeCobordism legs (DecoratedSurface.empty : DecoratedSurface Line)
      DecoratedSurface.empty} {x y : ℚ}
    (hx : IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend Λ scalarForm D δ X x)
    (hy : IsClosedValue ℚ (Iso.refl (𝟭 Line)) isDualCoend Λ scalarForm D δ X y) : x = y :=
  hx.unique hδ (fun _ _ _ _ _ _ _ _ hz hz' =>
    (eq_of_isRenormalizedGraphValueAt hz (Classical.arbitrary _)).trans
      (eq_of_isRenormalizedGraphValueAt hz' _).symm) hy

end Lyubashenko.LabelledLine

end
