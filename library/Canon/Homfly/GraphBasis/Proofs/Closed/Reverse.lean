/-
Loops run backwards in dual colours beside a graph with coupons.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.InverseTwist
import Canon.Lyubashenko.Proofs.Bichrome.RedLoops
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours

/-!
# Loops run backwards in dual colours

A loop beside any closed graph may be run backwards when its colour is replaced by the dual, or by
an object isomorphic to it.  The loops get placeholder colours that the graph lacks; drawings then
evaluate alike for the two choices of colours, the coupons seeing neither.

## Main results

* `SkeinStructure.GraphBasis.evalPath_redirect_eq`: diagrams with coupons evaluate alike.
* `SkeinStructure.GraphBasis.value_withLoops_reverse`: loops may be run backwards.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Function
open Canon Canon.SlicedTangle Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel


namespace SkeinStructure.GraphBasis

universe w v u

section Evaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Isomorphisms of the ends that are equalities on a line give the equality of the line. -/
theorem lineTurn_hom_eq_eqToHom {κ κ' : Type*} {F : κ → C} {F' : κ' → C}
    {T : TangleEnd κ → TangleEnd κ'} (ι : ∀ a, endObject F a ≅ endObject F' (T a)) :
    ∀ {l : List (TangleEnd κ)}, (∀ a ∈ l, ∃ h, (ι a).hom = eqToHom h) →
      ∃ h, (lineTurn ι l).hom = eqToHom h
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨ha, ea⟩ := h a List.mem_cons_self
    obtain ⟨hl, el⟩ := lineTurn_hom_eq_eqToHom ι fun b hb => h b (List.mem_cons_of_mem a hb)
    have key : ∀ {A A' B B' : C} (p : A = A') (q : B = B'),
        ∃ r : A ⊗ B = A' ⊗ B', eqToHom p ⊗ₘ eqToHom q = eqToHom r := by
      rintro A _ B _ rfl rfl
      exact ⟨rfl, id_tensorHom_id A B⟩
    obtain ⟨r, hr⟩ := key ha hl
    exact ⟨r, (congrArg₂ (· ⊗ₘ ·) ea el).trans hr⟩

/-- Isomorphisms of colours that are equalities on a line give the equality of the line. -/
theorem endsObjectMapIso_hom_eq_eqToHom {κ : Type*} {F F' : κ → C} (e : ∀ c, F c ≅ F' c) :
    ∀ {l : List (TangleEnd κ)}, (∀ a ∈ l, ∃ h, (e a.1).hom = eqToHom h) →
      ∃ h, (endsObjectMapIso e l).hom = eqToHom h
  | [], _ => ⟨rfl, rfl⟩
  | (c, b) :: l, h => by
    obtain ⟨hc, ec⟩ := h (c, b) List.mem_cons_self
    obtain ⟨hl, el⟩ := endsObjectMapIso_hom_eq_eqToHom e
      fun a ha => h a (List.mem_cons_of_mem (c, b) ha)
    have hdual : ∀ {X Y : C} (i : X ≅ Y) (p : X = Y), i.hom = eqToHom p →
        ∃ r : (Xᘁ : C) = (Yᘁ : C), (rightDualMapIso i.symm).hom = eqToHom r := by
      intro X Y i p hi
      subst p
      obtain rfl : i = Iso.refl X := Iso.ext (by simpa using hi)
      exact ⟨rfl, rightAdjointMate_id⟩
    have hend : ∃ r, (endObjectMapIso e (c, b)).hom = eqToHom r := by
      cases b
      · exact hdual _ hc ec
      · exact ⟨hc, ec⟩
    obtain ⟨hd, ed⟩ := hend
    have key : ∀ {A A' B B' : C} (p : A = A') (q : B = B'),
        ∃ r : A ⊗ B = A' ⊗ B', eqToHom p ⊗ₘ eqToHom q = eqToHom r := by
      rintro A _ B _ rfl rfl
      exact ⟨rfl, id_tensorHom_id A B⟩
    obtain ⟨r, hr⟩ := key hd hl
    exact ⟨r, (congrArg₂ (· ⊗ₘ ·) ed el).trans hr⟩

/-- The object of an end is that of the end with its colour read. -/
theorem endObject_eq_id {κ : Type*} (F : κ → C) : ∀ a : TangleEnd κ,
    endObject F a = endObject id (F a.1, a.2)
  | (_, true) => rfl
  | (_, false) => rfl

section Turn

variable [BraidedCategory C] [RibbonCategory C]

/-- The turning of an end whose colour is carried back, read at the colours themselves. -/
def turnBackIso {κ : Type*} (H : κ → C) (σ : κ → Bool) (a : TangleEnd κ) :
    endObject (colourBack H σ) a ≅ endObject H (redirectEnd id σ a) :=
  eqToIso (endObject_eq_id _ a) ≪≫ endBackIso (H a.1) (σ a.1) a.2 ≪≫
    eqToIso (endObject_eq_id H (redirectEnd id σ a)).symm

/-- The turning matches the duality morphisms. -/
theorem matchesDualities_turnBackIso {κ : Type*} (H : κ → C) (σ : κ → Bool) :
    MatchesDualities (redirectEnd_flip id σ) (turnBackIso H σ) := by
  have h := matchesDualities_endBackIso H σ
  have cup' : ∀ (a a' : TangleEnd κ) (hb : a' = a.flip) {A B : C} (c : 𝟙_ C ⟶ A ⊗ B)
      (i : A ⟶ endObject _root_.id (H a.1, a.2)) (j : B ⟶ endObject _root_.id (H a'.1, a'.2)),
      c ≫ (i ⊗ₘ j) = cupMap _root_.id (H a.1, a.2) ≫ _ ◁ eqToHom
        (show endObject _root_.id (TangleEnd.flip (H a.1, a.2)) =
          endObject _root_.id (H a'.1, a'.2) by subst hb; rfl) →
      c ≫ ((i ≫ eqToHom (endObject_eq_id H a).symm) ⊗ₘ
          (j ≫ eqToHom (endObject_eq_id H a').symm)) =
        cupMap H a ≫ _ ◁ eqToHom (congrArg (endObject H) hb.symm) := by
    rintro ⟨x, _ | _⟩ _ rfl A B c i j e <;>
      (erw [Category.comp_id i, Category.comp_id j]; exact e)
  have cap' : ∀ (a a' : TangleEnd κ) (hb : a' = a.flip) {A B : C} (c : A ⊗ B ⟶ 𝟙_ C)
      (i : A ⟶ endObject _root_.id (H a.1, a.2)) (j : B ⟶ endObject _root_.id (H a'.1, a'.2)),
      c = (i ⊗ₘ j) ≫ _ ◁ eqToHom (show endObject _root_.id (H a'.1, a'.2) =
          endObject _root_.id (TangleEnd.flip (H a.1, a.2)) by subst hb; rfl) ≫
        capMap _root_.id (H a.1, a.2) →
      c = ((i ≫ eqToHom (endObject_eq_id H a).symm) ⊗ₘ
          (j ≫ eqToHom (endObject_eq_id H a').symm)) ≫
        _ ◁ eqToHom (congrArg (endObject H) hb) ≫ capMap H a := by
    rintro ⟨x, _ | _⟩ _ rfl A B c i j e <;>
      (erw [Category.comp_id i, Category.comp_id j]; exact e)
  have turn : ∀ a : TangleEnd κ, (turnBackIso H σ a).hom = eqToHom (endObject_eq_id _ a) ≫
      (endBackIso (H a.1) (σ a.1) a.2).hom ≫ eqToHom (endObject_eq_id H _).symm :=
    fun a => rfl
  constructor
  · intro a
    rw [turn, turn]
    obtain ⟨x, b⟩ := a
    cases b <;> erw [Category.id_comp, Category.id_comp] <;>
      exact cup' _ _ (redirectEnd_flip id σ _) _ _ _ (h.cup (x, _))
  · intro a
    rw [turn, turn]
    obtain ⟨x, b⟩ := a
    cases b <;> erw [Category.id_comp, Category.id_comp] <;>
      exact cap' _ _ (redirectEnd_flip id σ _) _ _ _ (h.cap (x, _))

/-- The turning of an end that stays is an equality. -/
theorem turnBackIso_hom_eq_eqToHom {κ : Type*} (H : κ → C) (σ : κ → Bool) {a : TangleEnd κ}
    (h : σ a.1 = false) : ∃ r, (turnBackIso H σ a).hom = eqToHom r := by
  have key : ∀ (X : C) (c b : Bool), c = false → ∃ r, (endBackIso X c b).hom = eqToHom r := by
    rintro X c (_ | _) rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨r, hr⟩ := key (H a.1) (σ a.1) a.2 h
  refine ⟨(endObject_eq_id _ a).trans (r.trans (endObject_eq_id H (redirectEnd id σ a)).symm), ?_⟩
  simp only [turnBackIso, Iso.trans_hom, eqToIso.hom, hr]
  exact ((congrArg (eqToHom (endObject_eq_id (colourBack H σ) a) ≫ ·)
    (eqToHom_trans r (endObject_eq_id H (redirectEnd id σ a)).symm)).trans (eqToHom_trans _ _))

end Turn

variable [HasZeroMorphisms C]

/-- A coupon with changed ends is conjugate to the coupon when all its ends are fixed. -/
theorem castBox_of_fixed {T : TangleEnd C → TangleEnd C} {s t : List (TangleEnd C)}
    (box : CouponColour C s t) (hs : s.map T = s) (ht : t.map T = t) :
    castBox T box =
      eqToHom (congrArg (endsObject id) hs) ≫ box ≫ eqToHom (congrArg (endsObject id) ht.symm) :=
  dif_pos ⟨hs, ht⟩

/-- A coupon with an end whose colour changes becomes zero. -/
theorem substituteBox_of_ne {g : C → C} {s t : List (TangleEnd C)} (box : CouponColour C s t)
    {a : TangleEnd C} (ha : a ∈ s ++ t) (h : g a.1 ≠ a.1) : substituteBox g box = 0 := by
  refine dif_neg fun hst => h ?_
  have fixed : ∀ l : List (TangleEnd C), l.map (Prod.map g id) = l → a ∈ l → g a.1 = a.1 :=
    fun l hl hal => congrArg Prod.fst
      (List.map_eq_map_iff.1 (hl.trans (List.map_id l).symm) a hal)
  rcases List.mem_append.1 ha with h' | h'
  exacts [fixed s hst.1 h', fixed t hst.2 h']

variable [BraidedCategory C] [RibbonCategory C] {g₁ g₂ : C → C} {σ : C → Bool}

/-- **Diagrams evaluate alike** with placeholder colours replaced by `g₁`, or with their strands
turned as `σ` says and the colours then replaced by `g₂`, when the colours agree up to duals and
every colour that is moved by one is moved by both. -/
theorem evalPath_redirect_eq (e : ∀ x, g₁ x ≅ bif σ x then ((g₂ x)ᘁ : C) else g₂ x)
    (hfix : ∀ x, g₁ x = x → g₂ x = x ∧ σ x = false ∧ ∃ h, (e x).hom = eqToHom h)
    (hmove : ∀ x, g₁ x ≠ x → g₂ x ≠ x) (d : SlicedTangle C (CouponColour C) [] []) :
    ((d.mapEnds (redirectEnd id σ) (castBox _) (redirectEnd_flip id σ)).mapColours g₂
        (substituteBox g₂)).eval id (fun _ _ f => f) =
      (d.mapColours g₁ (substituteBox g₁)).eval id (fun _ _ f => f) := by
  let ι := turnBackIso g₂ σ
  let G₁ : ∀ ⦃s t : List (TangleEnd C)⦄, CouponColour C s t →
      (endsObject g₁ s ⟶ endsObject g₁ t) :=
    pullCoupon id g₁ (fun _ _ f => f) (substituteBox g₁)
  let G₂ : ∀ ⦃s t : List (TangleEnd C)⦄, CouponColour C s t →
      (endsObject g₂ s ⟶ endsObject g₂ t) :=
    pullCoupon id g₂ (fun _ _ f => f) (substituteBox g₂)
  let Gb : ∀ ⦃s t : List (TangleEnd C)⦄, CouponColour C s t →
      (endsObject (colourBack g₂ σ) s ⟶ endsObject (colourBack g₂ σ) t) := fun s t box =>
    (lineTurn ι s).hom ≫ G₂ (castBox (redirectEnd id σ) box) ≫ (lineTurn ι t).inv
  have hι : MatchesDualities (redirectEnd_flip id σ) ι := matchesDualities_turnBackIso g₂ σ
  have h₂ : ((d.mapEnds (redirectEnd id σ) (castBox _) (redirectEnd_flip id σ)).mapColours g₂
      (substituteBox g₂)).eval id (fun _ _ f => f) =
      evalPath g₂ G₂ _ (d.mapEnds (redirectEnd id σ) (castBox _)
        (redirectEnd_flip id σ)).isPath := by
    have e := evalPath_mapColours id g₂ (fun _ _ f => f) (substituteBox g₂)
      (d.mapEnds (redirectEnd id σ) (castBox _) (redirectEnd_flip id σ)).isPath
    exact (e.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
  have h₁ : (d.mapColours g₁ (substituteBox g₁)).eval id (fun _ _ f => f) =
      evalPath g₁ G₁ _ d.isPath := by
    have e := evalPath_mapColours id g₁ (fun _ _ f => f) (substituteBox g₁) d.isPath
    exact (e.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
  have hb : evalPath g₂ G₂ _ (d.mapEnds (redirectEnd id σ) (castBox _)
      (redirectEnd_flip id σ)).isPath = evalPath (colourBack g₂ σ) Gb _ d.isPath := by
    refine ((Category.id_comp _).symm.trans ((evalPath_mapEnds (G := Gb) (G' := G₂)
      (g := castBox (redirectEnd id σ)) (fun s t box => ?_) hι d.isPath _).trans
        (Category.comp_id _)))
    simp only [Gb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hn := evalPath_natural (F := g₁) (F' := colourBack g₂ σ) (G := G₁) (G' := Gb) e
    (fun s t box => ?_) d.slices d.isPath
  · rw [h₂, h₁, hb]
    exact ((Category.comp_id _).symm.trans (hn.trans (Category.id_comp _))).symm
  · by_cases hall : ∀ a ∈ s ++ t, g₁ a.1 = a.1
    · have hs : s.map (redirectEnd id σ) = s := (List.map_congr_left fun a ha => by
        simp [redirectEnd, (hfix _ (hall a (List.mem_append_left t ha))).2.1]).trans (List.map_id s)
      have ht : t.map (redirectEnd id σ) = t := (List.map_congr_left fun a ha => by
        simp [redirectEnd, (hfix _ (hall a (List.mem_append_right s ha))).2.1]).trans
          (List.map_id t)
      have he : ∀ a ∈ s ++ t, ∃ h, (e a.1).hom = eqToHom h := fun a ha =>
        (hfix _ (hall a ha)).2.2
      have hι' : ∀ a ∈ s ++ t, ∃ h, (ι a).hom = eqToHom h := fun a ha =>
        turnBackIso_hom_eq_eqToHom g₂ σ (hfix _ (hall a ha)).2.1
      obtain ⟨p₁, e₁⟩ := endsObjectMapIso_hom_eq_eqToHom e fun a ha =>
        he a (List.mem_append_left t ha)
      obtain ⟨p₂, e₂⟩ := endsObjectMapIso_hom_eq_eqToHom e fun a ha =>
        he a (List.mem_append_right s ha)
      obtain ⟨q₁, f₁⟩ := lineTurn_hom_eq_eqToHom ι fun a ha =>
        hι' a (List.mem_append_left t ha)
      obtain ⟨q₂, f₂⟩ := lineTurn_hom_eq_eqToHom ι fun a ha =>
        hι' a (List.mem_append_right s ha)
      have f₂' : (lineTurn ι t).inv = eqToHom q₂.symm := by
        rw [← cancel_epi (lineTurn ι t).hom, Iso.hom_inv_id, f₂, eqToHom_trans, eqToHom_refl]
      have hg : ∀ l : List (TangleEnd C), (∀ a ∈ l, g₁ a.1 = a.1) →
          l.map (Prod.map g₁ _root_.id) = l ∧ l.map (Prod.map g₂ _root_.id) = l := fun l hl =>
        ⟨(List.map_congr_left (f := Prod.map g₁ _root_.id) (g := _root_.id) fun a ha =>
            Prod.ext (hl a ha) rfl).trans l.map_id,
          (List.map_congr_left (f := Prod.map g₂ _root_.id) (g := _root_.id) fun a ha =>
            Prod.ext (hfix _ (hl a ha)).1 rfl).trans l.map_id⟩
      have hgs := hg s fun a ha => hall a (List.mem_append_left t ha)
      have hgt := hg t fun a ha => hall a (List.mem_append_right s ha)
      have hz₁ : ∃ r r', G₁ box = eqToHom r ≫ box ≫ eqToHom r' :=
        ⟨(endsObject_map_comp _root_.id g₁ s).symm.trans (congrArg _ hgs.1),
          (congrArg _ hgt.1.symm).trans (endsObject_map_comp _root_.id g₁ t), by
          simp [G₁, pullCoupon, substituteBox, castBox_of_fixed box hgs.1 hgt.1]⟩
      have hz₂ : ∃ r r', G₂ (castBox (redirectEnd id σ) box) = eqToHom r ≫ box ≫ eqToHom r' := by
        have hgs' : (s.map (redirectEnd id σ)).map (Prod.map g₂ _root_.id) =
            s.map (redirectEnd id σ) := hs.symm ▸ hgs.2
        have hgt' : (t.map (redirectEnd id σ)).map (Prod.map g₂ _root_.id) =
            t.map (redirectEnd id σ) := ht.symm ▸ hgt.2
        refine ⟨((endsObject_map_comp _root_.id g₂ _).symm.trans
            ((congrArg _ hgs').trans (congrArg _ hs))),
          ((congrArg _ ht.symm).trans (congrArg _ hgt'.symm)).trans
            (endsObject_map_comp _root_.id g₂ _), ?_⟩
        simp [G₂, pullCoupon, substituteBox, castBox_of_fixed box hs ht,
          castBox_of_fixed _ hgs' hgt']
      obtain ⟨r₁, r₁', hz₁⟩ := hz₁
      obtain ⟨r₂, r₂', hz₂⟩ := hz₂
      simp only [Gb, hz₁, hz₂, e₁, e₂, f₁, f₂', Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc]
    · push Not at hall
      obtain ⟨a, ha, hne⟩ := hall
      have hz₁ : G₁ box = 0 := by
        simp [G₁, pullCoupon, substituteBox_of_ne box ha hne]
      have hz₂ : Gb box = 0 := by
        have hmem : redirectEnd id σ a ∈ s.map (redirectEnd id σ) ++ t.map (redirectEnd id σ) := by
          rw [← List.map_append]; exact List.mem_map_of_mem ha
        simp [Gb, G₂, pullCoupon,
          substituteBox_of_ne (g := g₂) (castBox (redirectEnd id σ) box) hmem (hmove _ hne)]
      rw [hz₁, hz₂, zero_comp, comp_zero]

end Evaluation

section Loops

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

/-- **Loops run backwards in dual colours keep the value** beside any closed graph. -/
theorem value_withLoops_reverse [Infinite C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]
    (G : ClosedGraph C) (L : SpatialFramedLink) (s : Fin L.numComponents → Bool)
    (c c' : Fin L.numComponents → C)
    (e : ∀ i, Nonempty (c i ≅ bif s i then ((c' i)ᘁ : C) else c' i))
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image) :
    value k (withLoops G (L.reverseComponents s).toFramedLink c' hd') =
      value k (withLoops G L.toFramedLink c hd) := by
  classical
  let S : Set C := range G.1.strandColour ∪ (range c ∪ range c')
  have hS : S.Finite := (finite_range _).union ((finite_range _).union (finite_range _))
  let p : Fin L.numComponents → C := fun i =>
    (hS.infinite_compl.natEmbedding _ i.1).1
  have hp : ∀ i, p i ∉ S := fun i => (hS.infinite_compl.natEmbedding _ i.1).2
  have hpi : Function.Injective p := fun i j h =>
    Fin.ext ((hS.infinite_compl.natEmbedding _).injective (Subtype.ext h))
  let g₁ : C → C := extend p c _root_.id
  let g₂ : C → C := extend p c' _root_.id
  let σ : C → Bool := extend p s fun _ => false
  have hσp : (fun i => σ (p i)) = s := funext fun i => hpi.extend_apply s _ i
  have hG : ∀ m, ¬ ∃ i, p i = G.1.strandColour m := fun m ⟨i, h⟩ =>
    hp i (.inl ⟨m, h.symm⟩)
  have hgG : ∀ (f : Fin L.numComponents → C) m,
      extend p f _root_.id (G.1.strandColour m) = G.1.strandColour m :=
    fun f m => extend_apply' _ _ _ (hG m)
  have hσG : ∀ m, σ (G.1.strandColour m) = false := fun m => extend_apply' _ _ _ (hG m)
  let ee : ∀ x, g₁ x ≅ bif σ x then ((g₂ x)ᘁ : C) else g₂ x := fun x =>
    if h : ∃ i, p i = x then
      eqToIso (show g₁ x = c h.choose by simp only [g₁, extend_def, dif_pos h]) ≪≫
        (e h.choose).some ≪≫
        eqToIso (by
          rw [show σ x = s h.choose by simp only [σ, extend_def, dif_pos h],
            show g₂ x = c' h.choose by simp only [g₂, extend_def, dif_pos h]])
    else eqToIso (by
      simp only [σ, g₁, g₂, extend_def, dif_neg h]
      rfl)
  have hmoved : ∀ x (f : Fin L.numComponents → C), range f ⊆ S →
      (∃ i, p i = x) → extend p f _root_.id x ≠ x := by
    rintro _ f hf ⟨i, rfl⟩ h
    rw [hpi.extend_apply] at h
    exact hp i (hf ⟨i, h⟩)
  have hc : range c ⊆ S := fun x h => .inr (.inl h)
  have hc' : range c' ⊆ S := fun x h => .inr (.inr h)
  have hfix : ∀ x, g₁ x = x → g₂ x = x ∧ σ x = false ∧ ∃ h, (ee x).hom = eqToHom h := by
    intro x hx
    have h : ¬ ∃ i, p i = x := fun h => hmoved x c hc h hx
    refine ⟨extend_apply' _ _ _ h, extend_apply' _ _ _ h, ?_⟩
    simp only [ee, dif_neg h, eqToIso.hom]
    exact ⟨by simp only [g₁, g₂, σ, extend_def, dif_neg h]; rfl, trivial⟩
  have hmove : ∀ x, g₁ x ≠ x → g₂ x ≠ x := fun x hx => by
    by_cases h : ∃ i, p i = x
    · exact hmoved x c' hc' h
    · exact absurd (extend_apply' _ _ _ h) hx
  -- a drawing with the placeholder colours
  obtain ⟨G', d, hiso, hdraw⟩ := exists_isIsotopic_isDrawing (withLoops G L.toFramedLink p hd)
  have hedge : ∀ i, σ (G'.1.edgeColour i) = false := fun i => by
    obtain ⟨eL, eE, hcol⟩ := hiso.exists_strandEquiv
    obtain ⟨m, rfl⟩ := eE.surjective i
    rw [show G'.1.edgeColour (eE m) =
        (withLoops G L.toFramedLink p hd).1.edgeColour m from hcol (.inr m)]
    show σ (Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm m)) = false
    rcases finSumFinEquiv.symm m with l | l
    · exact l.elim0
    · exact hσG (.inr l)
  have hlabel : ∀ m, (⟨_, _, castBox (redirectEnd _root_.id σ) (G'.1.label m).box⟩ :
      CouponLabel C (CouponColour C)) = G'.1.label m := fun m => by
    refine CouponLabel.mk_castBox _ _ ?_ ?_ <;>
      refine (List.map_congr_left fun a ha => ?_).trans (List.map_id' _) <;>
      obtain ⟨i, hi⟩ := G'.1.exists_edgeColour_eq m (a := a) (by simp [ha]) <;>
      simp [redirectEnd, ← hi, hedge i] <;> rw [hi]
  have hd'' : Disjoint (L.reverseComponents fun i => σ (p i)).toFramedLink.image G.1.image := by
    rw [hσp]; exact hd'
  have h₁ : value k (withLoops G L.toFramedLink c hd) =
      diagramValue k (d.mapColours g₁ (substituteBox g₁)) := by
    refine value_eq_of_isDrawing (G' := G'.substitute g₁ (substituteBox g₁)) ?_ ?_
    · have := (Relation.EqvGen.symm _ _ (Lyubashenko.Bichrome.substitute_withLoops_isIsotopic
        G L.toFramedLink p g₁ (hgG c) hd)).trans _ _ _
          (hiso.substitute (f := g₁) (g := substituteBox g₁))
      exact (congrArg (fun f => withLoops G L.toFramedLink f hd)
        (funext fun i => hpi.extend_apply c _ i : (fun i => g₁ (p i)) = c)) ▸ this
    · rw [RibbonPicture.ofGraph_substitute]
      exact hdraw.mapColours
  have h₂ : value k (withLoops G (L.reverseComponents fun i => σ (p i)).toFramedLink c' hd'') =
      diagramValue k ((d.mapEnds (redirectEnd _root_.id σ) (castBox _)
        (redirectEnd_flip _root_.id σ)).mapColours g₂ (substituteBox g₂)) := by
    refine value_eq_of_isDrawing (G' := (G'.reverseLoops σ).substitute g₂ (substituteBox g₂)) ?_ ?_
    · have := (Relation.EqvGen.symm _ _ (Lyubashenko.Bichrome.substitute_withLoops_isIsotopic
        G (L.reverseComponents fun i => σ (p i)).toFramedLink p g₂ (hgG c') hd'')).trans _ _ _
          (ClosedEmbeddedRibbonGraph.IsIsotopic.substitute
            ((Relation.EqvGen.symm _ _
              (Lyubashenko.Bichrome.withLoops_reverseComponents_isIsotopic G L σ p hσG hd
                hd'')).trans _ _ _ (hiso.reverseLoops σ)) (f := g₂) (g := substituteBox g₂))
      exact (congrArg
        (fun f => withLoops G (L.reverseComponents fun i => σ (p i)).toFramedLink f hd'')
        (funext fun i => hpi.extend_apply c' _ i : (fun i => g₂ (p i)) = c')) ▸ this
    · rw [RibbonPicture.ofGraph_substitute]
      exact (hdraw.reverseLoops σ hedge (castBox _) hlabel).mapColours
  have key : value k (withLoops G (L.reverseComponents fun i => σ (p i)).toFramedLink c' hd'') =
      value k (withLoops G L.toFramedLink c hd) :=
    h₂.trans ((congrArg (endScalar k (X := 𝟙_ C))
      (evalPath_redirect_eq ee hfix hmove d)).trans h₁.symm)
  clear h₂
  revert key hd''
  rw [hσp]
  exact fun _ h => h

/-- **With the dimensions as weights the directions of added loops do not matter** beside any
closed graph. -/
theorem valueWithLoops_reverse [Infinite C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
    [RibbonCategory C] [IsFusionCategory k C] [HasScalarEnd_o k (𝟙_ C)]
    [Fintype (SimpleClass C)] (G : ClosedGraph C) (L : SpatialFramedLink)
    (s : Fin L.numComponents → Bool) (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image) :
    valueWithLoops k G (L.reverseComponents s).toFramedLink (fun a : SimpleClass C => a.rep)
        (fun _ a => qdim k a.rep) =
      valueWithLoops k G L.toFramedLink (fun a : SimpleClass C => a.rep)
        (fun _ a => qdim k a.rep) := by
  classical
  obtain ⟨t, ht⟩ := exists_dualPermutation k C
  rw [valueWithLoops_of_disjoint hd', valueWithLoops_of_disjoint hd]
  refine Fintype.sum_equiv
    (Equiv.piCongrRight fun i => bif s i then t else Equiv.refl (SimpleClass C)) _ _ fun f => ?_
  change Fin L.numComponents → SimpleClass C at f
  have e : ∀ i, Nonempty (((bif s i then t else Equiv.refl (SimpleClass C)) (f i)).rep ≅
      bif s i then ((f i).repᘁ : C) else (f i).rep) := fun i => by
    cases s i
    · exact ⟨Iso.refl _⟩
    · exact ht (f i)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (value_withLoops_reverse G L s _ _ e hd hd')
  show qdim k (f i).rep = qdim k ((bif s i then t else Equiv.refl (SimpleClass C)) (f i)).rep
  rw [qdim_congr (e i).some]
  cases s i
  · rfl
  · exact (qdim_rightDual _).symm

end Loops

end SkeinStructure.GraphBasis

end
