/-
The values of the turned diagrams of the laws of pants.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitEvaluation

/-!
# Turned nests, units and snakes

Reflection turns the drawings that give the laws of pants by a half turn, so their lines of
one-dimensional modules merge where they split. Two mergings beside two maxima have one value in
either order, the turned unit has the value of vertical strands, and the turned snake is a
non-zero multiple of them.

## Main results

* `Canon.UnrolledWeightModule.eval_eq_of_mergings`: mergings beside maxima, in either order.
* `Canon.UnrolledWeightModule.eval_eq_of_turnedUnit`: the turned unit.
* `Canon.UnrolledWeightModule.exists_eval_turnedPair`: the turned snake.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w w'

namespace SlicedTangle

section Coupons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- A coupon under a coupon that takes its whole line is one coupon, coloured by the composite. -/
theorem evalEq_coupon_comp_right {u v s s' t : List (TangleEnd κ)} (y : Coupon u v)
    (x : Coupon s t) (z : Coupon s' t) (l r : List (TangleEnd κ)) (hu : l ++ (u ++ r) = s')
    (hv : l ++ (v ++ r) = s) {f : endsObject F s' ⟶ endsObject F s}
    (hf : HEq (padEnds F l r (G y)) f) (hz : f ≫ G x = G z) :
    EvalEq F G [⟨l, .coupon y, r⟩, ⟨[], .coupon x, []⟩] [⟨[], .coupon z, []⟩] := by
  have a : ∀ {a b : List (TangleEnd κ)} (c : Coupon a b),
      (⟨[], .coupon c, []⟩ : Slice κ Coupon).src = a ∧
        (⟨[], .coupon c, []⟩ : Slice κ Coupon).tgt = b := fun c => by
    simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine ⟨s', t, ⟨hu, (a x).1.trans hv.symm, (a x).2⟩, ⟨(a z).1, (a z).2⟩, ?_⟩
  simp only [evalPath]
  refine eq_of_heq ((eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm))
  refine HEq.trans ?_ ((comp_eqToHom_heq ..).trans (padEnds_nil_nil_heq F _)).symm
  refine HEq.trans ?_ (heq_of_eq hz)
  exact endsComp_heq F hu hv rfl hf
    ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans (padEnds_nil_nil_heq F _)))

end Coupons

section Scalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- If the dual of a colour times it is the unit and that has scalar endomorphisms, a maximum of
the colour running down and then a minimum of it is a non-zero multiple of the identity. -/
theorem exists_capMap_cupMap_eq_smul_down {X L : C} (hX : 𝟙 X ≠ 0) (z : L ≅ 𝟙_ C)
    (θ : Xᘁ ⊗ X ≅ L) (hL : ∀ g : L ⟶ L, ∃ c : k, g = c • 𝟙 L) :
    ∃ c : k, c ≠ 0 ∧ capMap _root_.id (X, false) ≫ cupMap _root_.id (X, false) = c • 𝟙 _ := by
  have hzig : ∀ {f : 𝟙_ C ⟶ X ⊗ Xᘁ} {g : Xᘁ ⊗ X ⟶ 𝟙_ C},
      f ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ g = (λ_ X).hom ≫ (ρ_ X).inv → f ≠ 0 ∧ g ≠ 0 := by
    intro f g h
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> refine hX ?_
    all_goals
      simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero, Limits.zero_comp] at h
      rw [← cancel_mono (ρ_ X).inv, ← cancel_epi (λ_ X).hom, Category.id_comp, Limits.zero_comp,
        Limits.comp_zero]
      exact h.symm
  obtain ⟨hη, hε⟩ := hzig (evaluation_coevaluation X Xᘁ)
  obtain ⟨p, hp⟩ := hL (θ.inv ≫ ε_ X Xᘁ ≫ z.inv)
  obtain ⟨q, hq⟩ := hL (z.hom ≫ RibbonCategory.leftCoevaluation X ≫ θ.hom)
  have hp' : ε_ X Xᘁ = p • (θ.hom ≫ z.hom) := by
    rw [← cancel_epi θ.inv, ← cancel_mono z.inv, Category.assoc, hp, Linear.comp_smul,
      Iso.inv_hom_id_assoc, Linear.smul_comp, Iso.hom_inv_id]
  have hq' : RibbonCategory.leftCoevaluation X = q • (z.inv ≫ θ.inv) := by
    rw [← cancel_epi z.hom, ← cancel_mono θ.hom, Category.assoc, hq, Linear.comp_smul,
      Iso.hom_inv_id_assoc, Linear.smul_comp, Iso.inv_hom_id]
  refine ⟨p * q, mul_ne_zero (fun h ↦ hε ?_) (fun h ↦ hη ?_), ?_⟩
  · rw [hp', h, zero_smul]
  · rw [RibbonCategory.leftCoevaluation, h, zero_smul] at hq'
    rw [← cancel_mono (β_ X Xᘁ).hom, ← cancel_mono (Xᘁ ◁ (RibbonCategory.twist X).hom),
      Limits.zero_comp, Limits.zero_comp, Category.assoc]
    exact hq'
  · show ε_ X Xᘁ ≫ RibbonCategory.leftCoevaluation X = _
    rw [hp', hq', Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rfl

/-- A coupon making a pair from nothing and one taking it back, with a maximum and a minimum of
its first end with the strand to its left between them, are the multiple by their scalar of
vertical strands. -/
theorem eval_turnedPairSlices {u w b a : TangleEnd C} {s t : List (TangleEnd C)} (hs : s = [])
    (ht : t = [a.flip, b]) (f : endsObject _root_.id s ⟶ endsObject _root_.id t)
    (g : endsObject _root_.id t ⟶ endsObject _root_.id s) (hfg : f ≫ g = 𝟙 _) {c : k}
    (hc : capMap _root_.id a ≫ cupMap _root_.id a = c • 𝟙 _)
    (d : SlicedTangle C (fun s t ↦ endsObject _root_.id s ⟶ endsObject _root_.id t) [u, a, w]
      [u, a, w])
    (hd : d.slices = [⟨[u, a], .coupon f, [w]⟩, ⟨[u], .cap a, [b, w]⟩,
      ⟨[u], .cup a, [b, w]⟩, ⟨[u, a], .coupon g, [w]⟩]) :
    d.eval _root_.id (fun _ _ x ↦ x) = c • 𝟙 _ := by
  obtain ⟨ws, hws⟩ := d
  subst hd hs ht
  have hsmul : ∀ (L R : List (TangleEnd C)) {x y : List (TangleEnd C)} (c : k)
      (m : endsObject _root_.id x ⟶ endsObject _root_.id y),
      padEnds _root_.id L R (c • m) = c • padEnds _root_.id L R m := fun L R _ _ c m => by
    simp [padEnds, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  set G : ∀ ⦃s t : List (TangleEnd C)⦄, (endsObject _root_.id s ⟶ endsObject _root_.id t) →
    (endsObject _root_.id s ⟶ endsObject _root_.id t) := fun _ _ x ↦ x
  have hmid : (Generator.cap
      (Coupon := fun s t ↦ endsObject _root_.id s ⟶ endsObject _root_.id t) a).eval _root_.id G ≫
      (Generator.cup a).eval _root_.id G = c • 𝟙 (endsObject _root_.id [a, a.flip]) := by
    show (_ ◁ (ρ_ _).hom ≫ capMap _root_.id a) ≫ cupMap _root_.id a ≫ _ ◁ (ρ_ _).inv = _
    rw [Category.assoc, reassoc_of% hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
    rfl
  show 𝟙 _ ≫ padEnds _root_.id [u, a] [w] f ≫
    𝟙 _ ≫ padEnds _root_.id [u] [b, w] ((Generator.cap a).eval _root_.id G) ≫
    𝟙 _ ≫ padEnds _root_.id [u] [b, w] ((Generator.cup a).eval _root_.id G) ≫
    𝟙 _ ≫ padEnds _root_.id [u, a] [w] g ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  erw [Category.comp_id]
  have hm' := (padEnds_comp _root_.id [u] [b, w] _ _).symm.trans
    ((congrArg (padEnds _root_.id _ _) hmid).trans ((hsmul _ _ _ _).trans
      (congrArg (c • ·) (padEnds_eqToHom _root_.id _ _ rfl))))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hm').trans ((Linear.smul_comp ..).trans
      (congrArg (c • ·) (Category.id_comp _)))))).trans ?_
  refine (Linear.comp_smul ..).trans (congrArg (c • ·) ?_)
  refine (padEnds_comp _root_.id [u, a] [w] f g).symm.trans ?_
  rw [hfg]
  exact padEnds_eqToHom _root_.id _ _ rfl

end Scalars

end SlicedTangle

namespace UnrolledWeightModule

open SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

/-- A coupon merging lines above a coupon, a line on the left, is one coupon. -/
theorem evalEq_merge_left (p m q n : List ℤ) (h : m.sum = q.sum) (h' : (p ++ q).sum = n.sum) :
    EvalEq id (fun _ _ f => f)
      [(⟨lineEnds r p, fusionGenerator (r := r) m q h, []⟩ :
          Slice _ (CouponColour (UnrolledWeightModule r))),
        ⟨[], fusionGenerator (p ++ q) n h', []⟩]
      [⟨[], fusionGenerator (p ++ m) n (by simp_all), []⟩] :=
  evalEq_coupon_comp_right id _ _ _ _ _ _ (by simp [lineEnds]) (by simp [lineEnds])
    (padEnds_lineFusion_left m q h p) (lineFusionLabel_box_comp (p ++ m) (p ++ q) n _ h')

/-- A coupon merging lines above a coupon, a line on the right, is one coupon. -/
theorem evalEq_merge_right (m q k n : List ℤ) (h : m.sum = q.sum) (h' : (q ++ k).sum = n.sum) :
    EvalEq id (fun _ _ f => f)
      [(⟨[], fusionGenerator (r := r) m q h, lineEnds r k⟩ :
          Slice _ (CouponColour (UnrolledWeightModule r))),
        ⟨[], fusionGenerator (q ++ k) n h', []⟩]
      [⟨[], fusionGenerator (m ++ k) n (by simp_all), []⟩] :=
  evalEq_coupon_comp_right id _ _ _ _ _ _ (by simp [lineEnds]) (by simp [lineEnds])
    (padEnds_lineFusion_right m q k h) (lineFusionLabel_box_comp (m ++ k) (q ++ k) n _ h')

variable (A B : List (TangleEnd (UnrolledWeightModule r)))
  (a b : TangleEnd (UnrolledWeightModule r))

/-- **Two mergings beside two maxima have one value in either order.** -/
theorem eval_eq_of_mergings {p q k m m' n : List ℤ}
    (h₁ : (p ++ q).sum = m.sum) (h₂ : (m ++ k).sum = n.sum)
    (h₃ : (q ++ k).sum = m'.sum) (h₄ : (p ++ m').sum = n.sum)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d d' : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) s t)
    (hd : d.slices =
      [⟨A ++ lineEnds r p, .cap a, lineEnds r q ++ [b, b.flip] ++ lineEnds r k ++ B⟩,
        ⟨A, fusionGenerator (p ++ q) m h₁, [b, b.flip] ++ lineEnds r k ++ B⟩,
        ⟨A ++ lineEnds r m, .cap b, lineEnds r k ++ B⟩,
        ⟨A, fusionGenerator (m ++ k) n h₂, B⟩])
    (hd' : d'.slices =
      [⟨A ++ lineEnds r p ++ [a, a.flip] ++ lineEnds r q, .cap b, lineEnds r k ++ B⟩,
        ⟨A ++ lineEnds r p ++ [a, a.flip], fusionGenerator (q ++ k) m' h₃, B⟩,
        ⟨A ++ lineEnds r p, .cap a, lineEnds r m' ++ B⟩,
        ⟨A, fusionGenerator (p ++ m') n h₄, B⟩]) :
    d.eval id (fun _ _ f => f) = d'.eval id (fun _ _ f => f) := by
  set G : ∀ ⦃u v : List (TangleEnd (UnrolledWeightModule r))⦄,
    CouponColour (UnrolledWeightModule r) u v → (endsObject id u ⟶ endsObject id v) :=
    fun _ _ f => f
  -- in the left picture the second maximum sinks under the first coupon
  obtain ⟨d₁, hd₁, e₁⟩ := exists_eval_eq_of_evalEq id G d
    (before := [⟨A ++ lineEnds r p, .cap a, lineEnds r q ++ [b, b.flip] ++ lineEnds r k ++ B⟩])
    (after := [⟨A, fusionGenerator (m ++ k) n h₂, B⟩])
    A (lineEnds r k ++ B) (List.cons_ne_nil _ _)
    (hd.trans (by simp [Slice.whisker, Generator.src, Generator.tgt]))
    (evalEq_of_move id G (Move.interchange (fusionGenerator (p ++ q) m h₁) (.cap b) []))
  obtain ⟨d₂, hd₂, e₂⟩ := exists_eval_eq_of_evalEq id G d₁
    (before := [⟨A ++ lineEnds r p, .cap a, lineEnds r q ++ [b, b.flip] ++ lineEnds r k ++ B⟩,
      ⟨A ++ lineEnds r (p ++ q), .cap b, lineEnds r k ++ B⟩])
    (after := [])
    A B (List.cons_ne_nil _ _)
    (hd₁.trans (by simp [Slice.whisker, Generator.src, Generator.tgt, lineEnds]))
    (evalEq_merge_right (p ++ q) m k n h₁ h₂)
  -- in the right picture the first maximum sinks, and then changes its height with the second
  obtain ⟨d₃, hd₃, e₃⟩ := exists_eval_eq_of_evalEq id G d'
    (before := [⟨A ++ lineEnds r p ++ [a, a.flip] ++ lineEnds r q, .cap b, lineEnds r k ++ B⟩])
    (after := [⟨A, fusionGenerator (p ++ m') n h₄, B⟩])
    (A ++ lineEnds r p) B (List.cons_ne_nil _ _)
    (hd'.trans (by simp [Slice.whisker, Generator.src, Generator.tgt]))
    (evalEq_of_move id G (Move.interchange (.cap a) (fusionGenerator (q ++ k) m' h₃) [])).symm
  obtain ⟨d₄, hd₄, e₄⟩ := exists_eval_eq_of_evalEq id G d₃
    (before := [⟨A ++ lineEnds r p ++ [a, a.flip] ++ lineEnds r q, .cap b, lineEnds r k ++ B⟩,
      ⟨A ++ lineEnds r p, .cap a, lineEnds r (q ++ k) ++ B⟩])
    (after := [])
    A B (List.cons_ne_nil _ _)
    (hd₃.trans (by simp [Slice.whisker, Generator.src, Generator.tgt, lineEnds]))
    (evalEq_merge_left p (q ++ k) m' n h₃ h₄)
  obtain ⟨d₅, hd₅, e₅⟩ := exists_eval_eq_of_evalEq id G d₄ (before := [])
    (after := [⟨A, fusionGenerator (p ++ (q ++ k)) n
      (by simp only [List.sum_append] at h₃ h₄ ⊢; omega), B⟩])
    (A ++ lineEnds r p) (lineEnds r k ++ B) (List.cons_ne_nil _ _)
    (hd₄.trans (by simp [Slice.whisker, Generator.src, Generator.tgt, lineEnds]))
    (evalEq_of_move id G (Move.interchange (.cap a) (.cap b) (lineEnds r q))).symm
  have h : d₂ = d₅ := SlicedTangle.ext (by
    rw [hd₂, hd₅]
    simp only [fusionGenerator_congr (List.append_assoc p q k) rfl]
    simp [Slice.whisker, Generator.src, Generator.tgt, lineEnds])
  rw [← e₁, ← e₂, h, e₅, e₄, e₃]

/-- **The turned picture of the pants with the unit has the value of vertical strands.** -/
theorem eval_eq_of_turnedUnit (V : UnrolledWeightModule r) (L : List ℤ)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d d' : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) s t)
    (hd : d.slices =
      [⟨[(V, true)] ++ lineEnds r L ++ [(V, false)], .cup (V, true), []⟩,
        ⟨[(V, true)] ++ lineEnds r L, .cap (V, false), [(V, false)]⟩,
        ⟨[(V, true)], fusionGenerator L L rfl, [(V, false)]⟩])
    (hd' : d'.slices = []) :
    d.eval id (fun _ _ f => f) = d'.eval id (fun _ _ f => f) := by
  set G : ∀ ⦃u v : List (TangleEnd (UnrolledWeightModule r))⦄,
    CouponColour (UnrolledWeightModule r) u v → (endsObject id u ⟶ endsObject id v) :=
    fun _ _ f => f
  obtain ⟨d₁, hd₁, e₁⟩ := exists_eval_eq_of_evalEq id G d
    (before := [⟨[(V, true)] ++ lineEnds r L ++ [(V, false)], .cup (V, true), []⟩,
      ⟨[(V, true)] ++ lineEnds r L, .cap (V, false), [(V, false)]⟩])
    (after := [])
    [(V, true)] [(V, false)] (List.cons_ne_nil _ _)
    (hd.trans (by simp [Slice.whisker]))
    (evalEq_fusionGenerator_self L)
  obtain ⟨d₂, hd₂, e₂⟩ := exists_eval_eq_of_evalEq id G d₁ (before := []) (after := [])
    ([(V, true)] ++ lineEnds r L) [] (List.cons_ne_nil _ _)
    (hd₁.trans (by simp [Slice.whisker, TangleEnd.flip]))
    (evalEq_zigzagLeft id G (V, false))
  rw [← e₁, ← e₂, show d₂ = d' from SlicedTangle.ext (hd₂.trans (by simp [hd']))]

/-- **The turned snake is a non-zero multiple of vertical strands.** -/
theorem exists_eval_turnedPair (u w : TangleEnd (UnrolledWeightModule r)) (m n : ℤ)
    (h : ([] : List ℤ).sum = [n, m].sum)
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      [u, (lineModule r n, false), w] [u, (lineModule r n, false), w])
    (hd : d.slices =
      [⟨[u, (lineModule r n, false)], fusionGenerator [] [n, m] h, [w]⟩,
        ⟨[u], .cap (lineModule r n, false), [(lineModule r m, true), w]⟩,
        ⟨[u], .cup (lineModule r n, false), [(lineModule r m, true), w]⟩,
        ⟨[u, (lineModule r n, false)], fusionGenerator [n, m] [] h.symm, [w]⟩]) :
    ∃ a : ℂ, a ≠ 0 ∧ d.eval id (fun _ _ f => f) = a • 𝟙 _ := by
  have hid : 𝟙 (lineModule r n) ≠ 0 := fun e ↦ one_ne_zero (α := ℂ)
    (show (1 : ℂ) = 0 from LinearMap.congr_fun (congrArg linearMap e) (1 : ℂ))
  obtain ⟨ψ⟩ := nonempty_lineModule_rightDual (r := r) n
  obtain ⟨c, hc, hcc⟩ := SlicedTangle.exists_capMap_cupMap_eq_smul_down (k := ℂ) hid
    lineModuleZeroIso
    (whiskerRightIso ψ _ ≪≫ lineModuleTensorIso (-n) n ≪≫
      eqToIso (congrArg (lineModule r) (neg_add_cancel n)))
    (exists_smul_id_lineModule 0)
  exact ⟨c, hc, SlicedTangle.eval_turnedPairSlices (C := UnrolledWeightModule r) (k := ℂ) (u := u)
    (w := w) (b := (lineModule r m, true)) (a := (lineModule r n, false))
    (s := lineEnds r []) (t := lineEnds r [n, m]) rfl rfl
    (lineFusionLabel r [] [n, m] h).box (lineFusionLabel r [n, m] [] h.symm).box
    ((lineFusionLabel_box_comp (r := r) [] [n, m] [] h h.symm).trans
      (lineFusionLabel_box_self (r := r) [])) hcc d hd⟩

end UnrolledWeightModule

end Canon

end
