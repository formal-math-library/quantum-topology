/-
Induction along the hierarchy of a taut piece with sheets of two opposite classes.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GoodStep
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction

/-!
# Induction with sheets of opposite classes

In a taut piece of the three-sphere with connected edge every good sheet with a class that is not
zero has a partner: a good sheet of the opposite class whose rim reaches the sutures.  The
recursion of the hierarchy, run for both, either lowers the frame of the piece, finds a product
sheet, or lowers the children of both sheets.  So a property of pieces holds of a taut piece if it
holds of balls with one suture, passes back along product sheets, and holds of a piece as soon as
it holds of the children of two such partners.

## Main results

* `FarFloer.FibredDetection.exists_isGoodSheet_oppositeClass`
* `FarFloer.FibredDetection.property_of_hierarchy_oppositeClasses`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {P : Piece SphereThree} {φ χ χ' : SphereThree → ℂ}

/-- The class opposite to that of `φ` is kept by a change within one class. -/
theorem isNullSheet_mul_of_class (h : IsNullSheet P (φ * χ))
    (hclass : ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * χ x = χ' x) :
    IsNullSheet P (φ * χ') := by
  obtain ⟨α, hα, he⟩ := h
  obtain ⟨θ, hθ, hθe⟩ := hclass
  refine ⟨fun x => α x + θ x, hα.add hθ, fun x hx => ?_⟩
  rw [Pi.mul_apply, ← hθe x hx, Complex.ofReal_add, add_mul, Complex.exp_add, he x hx,
    Pi.mul_apply]
  ring

/-- **A good sheet of the opposite class.** For a good sheet with a class that is not zero some
good sheet with reaching rim has the opposite class: the product of the two maps has an angle on
the piece. -/
theorem exists_isGoodSheet_oppositeClass (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (hφ : IsGoodSheet P φ)
    (hne : ¬ IsNullSheet P φ) :
    ∃ ψ, IsGoodSheet P ψ ∧ P.HasReachingRim ψ ∧ ¬ IsNullSheet P ψ ∧ IsNullSheet P (φ * ψ) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hg := hφ.1.continuousOn_sheetClass
  -- a map with an angle on the edge has one on the piece
  have hside : ∀ g : SphereThree → Circle, ContinuousOn g P.side → HasLiftOn g P.edge →
      HasLiftOn g P.side := fun g hg hl => HasLiftOn.side_of_edge P.continuous_height hg hl
  have hnolift : ¬ HasLiftOn (fun x => (sheetClass φ x)⁻¹) P.edge := fun h => by
    obtain ⟨θ, hθ, he⟩ := hside _ hg.inv h
    exact hne (hφ.1.isNullSheet_iff.2 ⟨fun x => -θ x, hθ.neg, fun x hx => by
      rw [Circle.exp_neg, he x hx, Pi.inv_apply, inv_inv]⟩)
  have hc : HasClassOffFilled P :=
    ⟨sheetClass φ, hg, ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩,
      fun h => hne (hφ.1.isNullSheet_iff.2 h)⟩
  have hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx =>
    ⟨fun e => hP.not_hasClassOffFilled_of_sphere
      ⟨(Homeomorph.setCongr (hE.isPreconnected.connectedComponentIn hx).symm).trans e⟩ hc⟩
  obtain ⟨ψ, hψ, -, -, hr, ⟨L, hL, hLe⟩, -⟩ := Piece.exists_isGoodSheet_of_not_hasLiftOn_edge
    (ManifoldOrientation.sphere 3) hP
    (fun x hx => by
      rw [hE.isPreconnected.connectedComponentIn hx]
      exact hs.mono fun z hz => ⟨hz.1, hz⟩)
    hs (hP.not_hasFilledSphere hN hE hf hc)
    (Piece.noTrivialCircle_sutures_of_isEmpty_sphere hN hP hns)
    hg.inv ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩ hnolift
  have hcoe : ∀ x ∈ P.side,
      ((sheetClass φ x * sheetClass ψ x : Circle) : ℂ) = φ x * ψ x := fun x hx => by
    rw [Circle.coe_mul, coe_sheetClass (hφ.1.norm_eq_one x hx),
      coe_sheetClass (hψ.1.norm_eq_one x hx)]
  obtain ⟨θ, hθ, he⟩ := hside _ (hg.mul hψ.1.continuousOn_sheetClass)
    ⟨L, hL, fun x hx => Circle.ext <| by
      rw [Pi.mul_apply, hcoe x (Piece.edge_subset_side hx), hLe x hx, Pi.inv_apply,
        ← coe_sheetClass (hφ.1.norm_eq_one x (Piece.edge_subset_side hx)), ← mul_assoc,
        ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]⟩
  have hnull : IsNullSheet P (φ * ψ) := ⟨θ, hθ, fun x hx => by
    rw [← Circle.coe_exp, he x hx, Pi.mul_apply, hcoe x hx, Pi.mul_apply]⟩
  refine ⟨ψ, hψ, hr, fun h => hne ?_, hnull⟩
  obtain ⟨α, hα, hαe⟩ := h
  obtain ⟨β, hβ, hβe⟩ := hnull
  refine ⟨fun x => β x - α x, hβ.sub hα, fun x hx => ?_⟩
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hβe x hx, hαe x hx, Pi.mul_apply,
    mul_div_cancel_right₀]
  exact fun h0 => by simpa [h0] using hψ.1.norm_eq_one x hx

/-- The recursion goes down along a product sheet with reaching rim. -/
theorem property_of_productSheet_reaching {P₀ : Piece SphereThree} {O : Set SphereThree}
    {C : Piece SphereThree → Prop} (hP : IsStage P₀ P) (ht : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (F : Frame O P) (hφ : IsProductSheet P φ)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hproduct : ∀ φ ε, IsGoodSheet P φ → IsProductSheet P φ → P.HasReachingRim φ →
      P.IsAdmissibleWidth φ ε → (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P) : C P := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨ψ, hψ, hreach⟩ := hφ.exists_hasReachingRim hN hf hE.isPreconnected hs
  have hgood : IsGoodSheet P ψ :=
    ⟨hψ.isSheet, hψ.meetsEdge, hψ.1, Piece.hasBandRim_of_filled_eq_empty hf ψ, .inr hψ⟩
  have hne : ¬ IsNullSheet P ψ := hψ.2.elim (fun h => h.2.2.1) fun h => h.2.2.1
  let G := fun χ => IsGoodSheet P χ ∧ IsProductSheet P χ ∧ P.HasReachingRim χ
  rcases F.exists_lower_or_null (G := G)
      (fun χ χ' h h1 h2 h3 h4 h5 h6 => ⟨h.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6,
        h.2.1.swap hN h1 h2 h3 h4 h6, h.2.2.congr h3⟩)
      (fun χ hχ => hχ.1.isCutting ht hE hs) ht hE hs (show G ψ from ⟨hgood, hψ, hreach⟩) hne with
    hdown | ⟨χ, ε, ⟨hg, hp, hr⟩, hε, h⟩
  · exact hlow P hP ht hdown
  have hc := hg.isCutting ht hE hs
  refine hproduct χ ε hg hp hr hε fun P' hP' => hlow P'
    (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ⟨ε, hP'⟩)
    (hc.2.2.2.1 P' ⟨ε, hP'⟩) ?_
  rcases h with h | ⟨-, hle, -⟩
  · exact h P' hP'
  · obtain ⟨F', hF'⟩ := hle P' hP'
    exact ⟨F', Frame.measureLT_of_classRank hF' (hp.classRank_child hP')⟩

/-- **The recursion for one class.** From a good sheet with reaching rim either the property
holds already, or a sheet of the same class has children with the property. -/
theorem property_or_exists_sheet {P₀ : Piece SphereThree} {O : Set SphereThree}
    {C : Piece SphereThree → Prop} (hP : IsStage P₀ P) (ht : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (hf : P.filled = ∅) (F : Frame O P)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hproduct : ∀ φ ε, IsGoodSheet P φ → IsProductSheet P φ → P.HasReachingRim φ →
      P.IsAdmissibleWidth φ ε → (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P)
    (hφ : IsGoodSheet P φ) (hr : P.HasReachingRim φ) (hne : ¬ IsNullSheet P φ) :
    C P ∨ ∃ χ ε, IsGoodSheet P χ ∧ P.HasReachingRim χ ∧ ¬ IsNullSheet P χ ∧
      (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x) ∧
      P.IsAdmissibleWidth χ ε ∧ ∀ P', P.IsChildOfWidth χ ε P' → C P' := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  let G := fun χ => IsGoodSheet P χ ∧ P.HasReachingRim χ ∧
    ∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = χ x
  rcases F.exists_lower_or_null (G := G)
      (fun χ χ' h h1 h2 h3 h4 h5 h6 => ⟨h.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6,
        h.2.1.congr h3, by
          obtain ⟨α, hα, hαe⟩ := h.2.2
          obtain ⟨β, hβ, hβe⟩ := h4
          refine ⟨fun x => β x + α x, hβ.add hα, fun x hx => ?_⟩
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc, hαe x hx, hβe x hx]⟩)
      (fun χ hχ => hχ.1.isCutting ht hE hs) ht hE hs
      (show G φ from ⟨hφ, hr, fun _ => 0, continuousOn_const, fun x _ => by simp⟩) hne with
    hdown | ⟨χ, ε, ⟨hg, hrχ, hclass⟩, hε, h⟩
  · exact .inl (hlow P hP ht hdown)
  have hneχ : ¬ IsNullSheet P χ := fun h => hne (h.of_class hclass)
  have hc := hg.isCutting ht hE hs
  rcases h with h | ⟨-, -, F', hF', hnull⟩
  · exact .inr ⟨χ, ε, hg, hrχ, hneχ, hclass, hε, fun P' hP' => hlow P'
      (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ⟨ε, hP'⟩)
      (hc.2.2.2.1 P' ⟨ε, hP'⟩) (h P' hP')⟩
  rcases hnull.exists_cancellation_or_productSheet hg.1 hg.2.2.2.1 hneχ ht hs
      (fun ψ hψ hpar => hψ.not_forall_isParallelToFilled hf hpar) with ⟨P', hcan, -⟩ | ⟨ψ, hψ, -⟩
  · exact absurd hcan (not_isCancellation_of_filled_eq_empty hf)
  · exact .inl (property_of_productSheet_reaching hP ht hE hs hf F' hψ
      (fun P' hP' ht' hlt => hlow P' hP' ht' (hF' ▸ hlt)) hproduct)

/-- **Hierarchy with opposite classes.** Let `P₀` be a taut piece in the three-sphere with
connected edge, a suture and nothing to fill.  A property of pieces holds of `P₀` if it holds of
the balls with one suture among its stages, passes to a stage from all children of a product sheet
with reaching rim, and passes to a stage from all children of two good sheets with reaching rims
and opposite classes that are not zero. -/
theorem property_of_hierarchy_oppositeClasses {P₀ : Piece SphereThree}
    {C : Piece SphereThree → Prop} (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge)
    (hs₀ : P₀.sutures.Nonempty) (hf₀ : P₀.filled = ∅)
    (hproduct : ∀ P φ ε, IsStage P₀ P → P.IsTaut → IsGoodSheet P φ → IsProductSheet P φ →
      P.HasReachingRim φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P)
    (hpair : ∀ P φ ψ ε η, IsStage P₀ P → P.IsTaut → IsGoodSheet P φ → IsGoodSheet P ψ →
      P.HasReachingRim φ → P.HasReachingRim ψ → ¬ IsNullSheet P φ → ¬ IsNullSheet P ψ →
      IsNullSheet P (φ * ψ) → P.IsAdmissibleWidth φ ε → P.IsAdmissibleWidth ψ η →
      (∀ P', P.IsChildOfWidth φ ε P' → C P') → (∀ P', P.IsChildOfWidth ψ η P' → C P') → C P)
    (hball : ∀ P, IsStage P₀ P → P.IsTaut →
      Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsConnected P.sutures →
        C P) :
    C P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨O, hchain, ⟨F₀⟩⟩ := exists_frame h₀ hE₀ hs₀
  have hwf := Frame.wellFounded_measureLT hchain
  suffices h : ∀ m, ∀ P, IsStage P₀ P → P.IsTaut → ∀ F : Frame O P, F.measure = m → C P from
    h _ P₀ .refl h₀ F₀ rfl
  intro m
  induction m using hwf.induction with
  | _ m ih =>
    rintro P hP ht F rfl
    have hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
        (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P' :=
      fun P' hP' ht' ⟨F', hF'⟩ => ih _ hF' P' hP' ht' F' rfl
    have hf := hP.filled_eq_empty hf₀
    have hE := hP.isConnected_edge hE₀
    have hs := hP.sutures_nonempty hs₀
    by_cases hc : HasClassOffFilled P
    swap
    · obtain ⟨he, hconn⟩ :=
        Piece.IsTaut.sphere_of_not_hasClassOffFilled (ManifoldOrientation.sphere 3) ht hs hf hc
      exact hball P hP ht he hconn
    obtain ⟨φ₀, hφ₀, hr₀, hne₀⟩ := Piece.exists_isGoodSheet_of_filled_eq_empty hN ht hE hs hf hc
    rcases property_or_exists_sheet hP ht hE hs hf F hlow (hproduct P · · hP ht) hφ₀ hr₀ hne₀ with
      h | ⟨φ, ε, hφ, hr, hne, -, hε, hC⟩
    · exact h
    obtain ⟨ψ₀, hψ₀, hrψ₀, hneψ₀, hopp⟩ :=
      exists_isGoodSheet_oppositeClass ht hE hs hf hφ hne
    rcases property_or_exists_sheet hP ht hE hs hf F hlow (hproduct P · · hP ht)
        hψ₀ hrψ₀ hneψ₀ with
      h | ⟨ψ, η, hψ, hrψ, hneψ, hclass, hη, hC'⟩
    · exact h
    exact hpair P φ ψ ε η hP ht hφ hψ hr hrψ hne hneψ (isNullSheet_mul_of_class hopp hclass)
      hε hη hC hC'

end FarFloer.FibredDetection
