import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Lifting drawn graphs along bijections of colours

When a map of colours and the maps of coupons are bijective, a closed graph that a diagram with
new colours draws is, up to isotopy, a substitution of a graph that the diagram draws.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces`: renumbering is isotopy.
-/

universe u u' v v' w

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}

/-- A graph with the same pieces is isotopic. -/
theorem ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon) : T.IsIsotopic T' := by
  refine Relation.EqvGen.rel _ _ ⟨fun i q => T.1.loop i q.2, fun i q => T.1.edge i q.2,
    fun c q => T.1.coupon c q.2,
    fun i => (T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun i => (T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
    fun c => (T.1.smooth_coupon c).comp contDiff_snd.contMDiff,
    fun s => ⟨T, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, h⟩

variable {f : κ → κ'} {g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
  Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id))}

/-- Labels of coupons with equal ends and equal boxes are equal. -/
theorem CouponLabel.ext_heq {a b : CouponLabel κ Coupon} (h₁ : a.1 = b.1) (h₂ : a.2.1 = b.2.1)
    (h₃ : HEq a.2.2 b.2.2) : a = b := by
  obtain ⟨s, t, box⟩ := a
  obtain ⟨s', t', box'⟩ := b
  obtain rfl : s = s' := h₁
  obtain rfl : t = t' := h₂
  obtain rfl := eq_of_heq h₃
  rfl

/-- Bijective maps of colours and coupons have inverses. -/
theorem exists_inverse_mapColours (hf : Bijective f)
    (hg : ∀ s t, Bijective (g : Coupon s t → _)) :
    ∃ (f' : κ' → κ) (g' : ∀ {s t : List (TangleEnd κ')}, Coupon' s t →
      Coupon (s.map (Prod.map f' id)) (t.map (Prod.map f' id))),
      (∀ x, f' (f x) = x) ∧ (∀ y, f (f' y) = y) ∧
        (∀ a, CouponLabel.mapColours f g (CouponLabel.mapColours f' g' a) = a) ∧
        ∀ a, CouponLabel.mapColours f' g' (CouponLabel.mapColours f g a) = a := by
  let e := Equiv.ofBijective f hf
  have hs : ∀ s : List (TangleEnd κ'),
      (s.map (Prod.map e.symm id)).map (Prod.map f id) = s := fun s => by
    rw [List.map_map]
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id s)
    exact Prod.ext (e.apply_symm_apply a.1) rfl
  have hg' : ∀ (s t : List (TangleEnd κ')) (box : Coupon' s t),
      ∃ b : Coupon (s.map (Prod.map e.symm id)) (t.map (Prod.map e.symm id)),
        HEq (g b) box := by
    intro s t box
    obtain ⟨b, hb⟩ := (hg (s.map (Prod.map e.symm id)) (t.map (Prod.map e.symm id))).2
      (cast (congrArg₂ Coupon' (hs s).symm (hs t).symm) box)
    exact ⟨b, hb ▸ cast_heq _ _⟩
  have hr : ∀ a, CouponLabel.mapColours f g (CouponLabel.mapColours e.symm
      (fun {s t} box => (hg' s t box).choose) a) = a := fun a =>
    CouponLabel.ext_heq (hs _) (hs _) (hg' _ _ _).choose_spec
  have hinj : Injective (CouponLabel.mapColours f g) := by
    rintro ⟨s, t, b⟩ ⟨s', t', b'⟩ h
    have hP : Injective (List.map (Prod.map f (id : Bool → Bool))) :=
      List.map_injective_iff.2 (hf.1.prodMap injective_id)
    obtain rfl : s = s' := hP (congrArg Sigma.fst h :)
    obtain rfl : t = t' := hP (congrArg (fun a => a.2.1) h :)
    obtain rfl : b = b' :=
      (hg s t).1 (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
    rfl
  exact ⟨e.symm, fun {s t} box => (hg' s t box).choose, e.symm_apply_apply, e.apply_symm_apply,
    hr, fun a => hinj (hr _)⟩

namespace Skein

end Skein

end Canon

end
