import Canon.Bridge.Proofs.CGP.State.Johnson.Marked
import Canon.Bridge.Proofs.CGP.State.Johnson.SlideTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.StrandLabels
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Graphs with marked strands

A graph coloured in a category gets marks on its strands, the morphisms of its coupons kept.
Without the marks it is the graph again, and a map carries either onto the same graphs.

## Main definitions

* `Canon.ClosedEmbeddedRibbonGraph.marked`, `Canon.MarkedColour.forgetBox`

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.isCarriedBy_unmarked`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.substitute`
* `Canon.ClosedEmbeddedRibbonGraph.exists_isEigenAt_marked`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace MarkedColour

/-- The morphism of a marked coupon, without the marks. -/
def forgetBox {s t : List (TangleEnd (MarkedColour C))} (h : CouponColour (MarkedColour C) s t) :
    CouponColour C (s.map (Prod.map val _root_.id)) (t.map (Prod.map val _root_.id)) :=
  eqToHom (endsObject_map_comp _root_.id val s) ≫ forgetHom _root_.id h ≫
    eqToHom (endsObject_map_comp _root_.id val t).symm

/-- The morphism read in the colours without marks. -/
lemma pullCoupon_forgetBox {s t : List (TangleEnd (MarkedColour C))}
    (h : CouponColour (MarkedColour C) s t) :
    SlicedTangle.pullCoupon (_root_.id : C → C) val (fun _ _ f => f) forgetBox h =
      forgetHom _root_.id h := by
  simp [SlicedTangle.pullCoupon, forgetBox]

end MarkedColour

namespace SlicedTangle

/-- An endomorphism at an end, for changed colours. -/
lemma lineInsert_map {κ κ' : Type*} {F : κ' → C} (g : κ → κ') (φ : ∀ c, F c ⟶ F c) :
    ∀ (s : List (TangleEnd κ)) (i : ℕ),
      lineInsert (F := F ∘ g) (fun c => φ (g c)) s i =
        eqToHom (endsObject_map_comp F g s).symm ≫
          lineInsert φ (s.map (Prod.map g _root_.id)) i ≫ eqToHom (endsObject_map_comp F g s)
  | [], _ => by
    show 𝟙 (𝟙_ C) = eqToHom (X := 𝟙_ C) (Y := 𝟙_ C) rfl ≫ 𝟙 _ ≫ eqToHom rfl
    simp
  | a :: s, 0 => by
    have h : endHom (F := F ∘ g) (F' := F ∘ g) (fun c => φ (g c)) (fun c => φ (g c)) a =
        endHom φ φ (Prod.map g _root_.id a) := by
      rcases a with ⟨c, b⟩
      cases b <;> rfl
    show endHom _ _ a ⊗ₘ 𝟙 _ = _
    rw [h]
    exact tensor_left_cast (endHom φ φ (Prod.map g _root_.id a)) (endsObject_map_comp F g s) _ _
  | a :: s, i + 1 => by
    show 𝟙 _ ⊗ₘ lineInsert _ s i = _
    rw [lineInsert_map g φ s i]
    exact tensor_right_cast (endObject (F ∘ g) a) _ (endsObject_map_comp F g s) _ _
where
  tensor_left_cast {X Y Y' : C} (u : X ⟶ X) (hY : Y' = Y) (p : X ⊗ Y = X ⊗ Y')
      (q : X ⊗ Y' = X ⊗ Y) : u ⊗ₘ 𝟙 Y = eqToHom p ≫ (u ⊗ₘ 𝟙 Y') ≫ eqToHom q := by
    subst hY
    simp
  tensor_right_cast (X : C) {Y Y' : C} (v : Y' ⟶ Y') (hY : Y' = Y) (p : X ⊗ Y = X ⊗ Y')
      (q : X ⊗ Y' = X ⊗ Y) :
      𝟙 X ⊗ₘ (eqToHom hY.symm ≫ v ≫ eqToHom hY) = eqToHom p ≫ (𝟙 X ⊗ₘ v) ≫ eqToHom q := by
    subst hY
    simp

section Linear

variable {k : Type*} [CommRing k] [Preadditive C] [Linear k C] (φ : ∀ X : C, X ⟶ X) (μ : k)

/-- An eigenvector coupon stays one when its colours get marks. -/
lemma isEigenAt_of_mapColours {a : CouponLabel (MarkedColour C) (CouponColour (MarkedColour C))}
    {p : a.Port}
    (h : IsEigenAt (F := _root_.id) φ (fun _ _ f => f)
      (CouponLabel.mapColours MarkedColour.val MarkedColour.forgetBox a) μ
      (a.portEquiv MarkedColour.val (MarkedColour.forgetBox a.box) p)) :
    IsEigenAt (F := MarkedColour.val) (fun c => φ c.val)
      (fun _ _ f => MarkedColour.forgetHom _root_.id f) a μ p := by
  obtain ⟨s, t, g⟩ := a
  rcases p with j | j
  · show lineInsert (F := _root_.id ∘ MarkedColour.val) _ s j ≫
      MarkedColour.forgetHom _root_.id g = _
    rw [lineInsert_map MarkedColour.val φ s j, ← MarkedColour.pullCoupon_forgetBox g]
    simp only [pullCoupon, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h' : lineInsert (F := _root_.id) φ (s.map (Prod.map MarkedColour.val _root_.id)) j ≫
        MarkedColour.forgetBox g = μ • MarkedColour.forgetBox g := h
    rw [reassoc_of% h', Linear.smul_comp, Linear.comp_smul]
    exact congrArg (μ • ·) (by simp [← MarkedColour.pullCoupon_forgetBox g, pullCoupon])
  · show MarkedColour.forgetHom _root_.id g ≫
      lineInsert (F := _root_.id ∘ MarkedColour.val) _ t j = _
    rw [lineInsert_map MarkedColour.val φ t j, ← MarkedColour.pullCoupon_forgetBox g]
    simp only [pullCoupon, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h' : MarkedColour.forgetBox g ≫
        lineInsert (F := _root_.id) φ (t.map (Prod.map MarkedColour.val _root_.id)) j =
          μ • MarkedColour.forgetBox g := h
    rw [reassoc_of% h', Linear.smul_comp, Linear.comp_smul]
    exact congrArg (μ • ·) (by simp [← MarkedColour.pullCoupon_forgetBox g, pullCoupon])

end Linear

end SlicedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Labels with the same lists and the same morphism are equal. -/
lemma CouponLabel.ext_of_eqToHom {a b : CouponLabel C (CouponColour C)} (hs : a.bottom = b.bottom)
    (ht : a.top = b.top)
    (hf : a.box = eqToHom (congrArg (endsObject _root_.id) hs) ≫ b.box ≫
      eqToHom (congrArg (endsObject _root_.id) ht).symm) : a = b := by
  obtain ⟨s, t, f⟩ := a
  obtain ⟨s', t', f'⟩ := b
  dsimp only [CouponLabel.bottom, CouponLabel.top] at hs ht
  subst hs ht
  simp at hf
  rw [hf]

namespace EmbeddedRibbonGraph

/-- Substitution of colours keeps what a map carries. -/
theorem IsCarriedBy.substitute {κ κ' : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type*} {g : κ → κ'}
    {h : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      Coupon' (s.map (Prod.map g _root_.id)) (t.map (Prod.map g _root_.id))}
    {f : M → M} {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (hc : IsCarriedBy f T.1 T'.1) :
    IsCarriedBy f (T.substitute g h).1 (T'.substitute g h).1 := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hρ, hl, he⟩ := hc
  refine ⟨eL, eE, eC, fun i => congrArg g (hL i), fun i => congrArg g (hE i),
    fun c => congrArg (CouponLabel.mapColours g h) (hC c), fun c => ?_, hl, he⟩
  obtain ⟨ρ, h₁, h₂, h₃, h₄⟩ := hρ c
  refine ⟨ρ, h₁, h₂, fun x hx => h₃ ?_, h₄⟩
  rcases hx with hx | ⟨p, rfl⟩
  · exact .inl hx
  · obtain ⟨p, rfl⟩ := ((T.1.label c).portEquiv g (h (T.1.label c).box)).surjective p
    exact .inr ⟨p, ((T.1.label c).portPoint_portEquiv g _ p).symm⟩

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

variable (T : ClosedEmbeddedRibbonGraph C (CouponColour C) I M)
  {σ : T.1.Strand → MarkedColour C} (hσ : ∀ e, (σ e).val = T.1.strandColour e)

/-- The morphism of a coupon with marks at its ends. -/
def markBox {s t : List (TangleEnd (MarkedColour C))} (x : T.1.RelabelledBox σ s t) :
    CouponColour (MarkedColour C) (s.map (Prod.map _root_.id _root_.id))
      (t.map (Prod.map _root_.id _root_.id)) :=
  eqToHom (congrArg (endsObject _root_.id) (by simp)) ≫
    MarkedColour.liftHom _root_.id
      (eqToHom (endsObject_map_comp _root_.id MarkedColour.val s).symm ≫
      T.1.originalBox hσ x ≫ eqToHom (endsObject_map_comp _root_.id MarkedColour.val t)) ≫
      eqToHom (congrArg (endsObject _root_.id) (by simp))

/-- The graph with marks on its strands. -/
def marked : ClosedEmbeddedRibbonGraph (MarkedColour C) (CouponColour (MarkedColour C)) I M :=
  (T.relabel σ).substitute _root_.id (T.markBox hσ)

/-- The strands have their marks. -/
lemma strandColour_marked (e : T.1.Strand) : (T.marked hσ).1.strandColour e = σ e := by
  rcases e with i | i <;> rfl

/-- A morphism read at other names of its lines, without marks. -/
private lemma forgetBox_cast {s s' t t' : List (TangleEnd (MarkedColour C))} (hs : s' = s)
    (ht : t = t') (g : CouponColour (MarkedColour C) s t)
    (p : endsObject _root_.id (s'.map (Prod.map MarkedColour.val _root_.id)) =
      endsObject _root_.id (s.map (Prod.map MarkedColour.val (_root_.id : Bool → Bool))))
    (q : endsObject _root_.id (t.map (Prod.map MarkedColour.val (_root_.id : Bool → Bool))) =
      endsObject _root_.id (t'.map (Prod.map MarkedColour.val _root_.id))) :
    MarkedColour.forgetBox (eqToHom (congrArg (endsObject _root_.id) hs) ≫ g ≫
      eqToHom (congrArg (endsObject _root_.id) ht)) =
      eqToHom p ≫ MarkedColour.forgetBox g ≫ eqToHom q := by
  subst hs ht
  simp

/-- Without the marks the labels are the labels. -/
lemma label_unmarked (c : Fin T.1.numCoupons) :
    CouponLabel.mapColours MarkedColour.val MarkedColour.forgetBox ((T.marked hσ).1.label c) =
      T.1.label c := by
  have hmap : ∀ s : List (TangleEnd (MarkedColour C)),
      (s.map (Prod.map _root_.id _root_.id)).map (Prod.map MarkedColour.val _root_.id) =
        s.map (Prod.map MarkedColour.val (_root_.id : Bool → Bool)) := fun s => by simp
  refine (CouponLabel.ext_of_eqToHom (hmap _) (hmap _) ?_).trans
    (T.1.mapColours_relabelLabel (σ := σ) (f := MarkedColour.val) hσ c)
  show MarkedColour.forgetBox (eqToHom _ ≫ MarkedColour.liftHom _ _ ≫ eqToHom _) = _
  refine (forgetBox_cast (by simp) (by simp) _ (congrArg (endsObject _root_.id) (hmap _))
    (congrArg (endsObject _root_.id) (hmap _).symm)).trans ?_
  simp [MarkedColour.forgetBox]
  rfl

/-- A map carries the graph without marks where it carries the graph. -/
theorem isCarriedBy_unmarked {f : M → M} {T' : ClosedEmbeddedRibbonGraph C (CouponColour C) I M}
    (hc : EmbeddedRibbonGraph.IsCarriedBy f T.1 T'.1) :
    EmbeddedRibbonGraph.IsCarriedBy f
      ((T.marked hσ).substitute MarkedColour.val MarkedColour.forgetBox).1 T'.1 := by
  obtain ⟨eL, eE, eC, hL, hE, hC, hρ, hl, he⟩ := hc
  have hlab : ∀ c, ((T.marked hσ).substitute MarkedColour.val MarkedColour.forgetBox).1.label c =
      T.1.label c := T.label_unmarked hσ
  refine ⟨eL, eE, eC, fun i => (hL i).trans (hσ (.inl i)).symm,
    fun i => (hE i).trans (hσ (.inr i)).symm, fun c => (hC c).trans (hlab c).symm, fun c => ?_,
    hl, he⟩
  obtain ⟨ρ, h₁, h₂, h₃, h₄⟩ := hρ c
  exact ⟨ρ, h₁, h₂, (hlab c).symm ▸ h₃, h₄⟩

/-- The graph without marks is the graph up to isotopy. -/
theorem isIsotopic_unmarked :
    ((T.marked hσ).substitute MarkedColour.val MarkedColour.forgetBox).IsIsotopic T :=
  Relation.EqvGen.symm _ _ (.rel _ _ (IsotopyStep.of_hasPieces
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => hσ (.inl i), fun i => hσ (.inr i),
      fun c => T.label_unmarked hσ c, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩))

/-- An eigenvector coupon at an arc gives one at the marked arc. -/
theorem exists_isEigenAt_marked {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
    (φ : ∀ X : C, X ⟶ X) {μ : k} {i : Fin T.1.numEdges} {b : Fin 2} {c : Fin T.1.numCoupons}
    {p : (T.1.label c).Port} (hp : T.1.endpoint (i, b) = Sum.inl ⟨c, p⟩)
    (h : SlicedTangle.IsEigenAt (F := _root_.id) φ (fun _ _ f => f) (T.1.label c) μ p) :
    ∃ p' : ((T.marked hσ).1.label c).Port,
      (((T.marked hσ).1.label c).portEnd p').1 = σ (.inr i) ∧
        SlicedTangle.IsEigenAt (F := MarkedColour.val) (fun a => φ a.val)
          (fun _ _ f => MarkedColour.forgetHom _root_.id f) ((T.marked hσ).1.label c) μ p' := by
  let L := (T.marked hσ).1.label c
  let q := (T.1.relabelLabel σ c).portEquiv _root_.id
    (T.markBox hσ (T.1.relabelLabel σ c).box) (T.1.relabelPort σ c p)
  have hend : (T.marked hσ).1.endpoint (i, b) = Sum.inl ⟨c, q⟩ := by
    exact (congrArg (fun x =>
      (Equiv.sumCongr (Equiv.sigmaCongrRight fun c => (T.1.relabelLabel σ c).portEquiv _root_.id
          (T.markBox hσ (T.1.relabelLabel σ c).box)) (Equiv.refl (Fin T.1.numEnds)))
        ((Equiv.sumCongr (Equiv.sigmaCongrRight (T.1.relabelPort σ))
          (Equiv.refl (Fin T.1.numEnds))) x)) hp).trans rfl
  refine ⟨q, ((T.marked hσ).1.attached i b c q hend).1.symm.trans rfl,
    SlicedTangle.isEigenAt_of_mapColours φ μ ?_⟩
  have hpt : (CouponLabel.mapColours MarkedColour.val MarkedColour.forgetBox L).portPoint
      (L.portEquiv MarkedColour.val (MarkedColour.forgetBox L.box) q) =
        (T.1.label c).portPoint p := by
    refine (CouponLabel.portPoint_portEquiv _ _ _ _).trans ?_
    exact (CouponLabel.portPoint_portEquiv _ _ _ _).trans (T.1.portPoint_relabelPort σ c p)
  have key : ∀ (a : CouponLabel C (CouponColour C)) (p₁ : a.Port), a = T.1.label c →
      a.portPoint p₁ = (T.1.label c).portPoint p →
        SlicedTangle.IsEigenAt (F := _root_.id) φ (fun _ _ f => f) a μ p₁ := by
    rintro a p₁ rfl hp₁
    obtain rfl := CouponLabel.portPoint_injective (T.1.label c) hp₁
    exact h
  exact key _ _ (T.label_unmarked hσ c) hpt

end ClosedEmbeddedRibbonGraph

end Canon

end
