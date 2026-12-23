/-
Traces of isotopies and saddles, turned upside down.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Canon.Lemmas.BarNatan.DiskCob3.Reverse
import Canon.Lemmas.BarNatan.DiskCob3.SaddleDisc
import Canon.Lemmas.BarNatan.DiskCob3.States

/-!
# Traces and saddles turned upside down

The trace of an isotopy, turned upside down, is the trace of the inverse isotopy, and a saddle is
the saddle back.

## Main results

* `BarNatan.DiskCob3.reverse_traceIso_hom`: traces.
* `BarNatan.ArcPicture.reverse_stateCob`: saddles in the holes of a picture.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan

open CylinderCobordism (solidCylinder)

namespace DiskCob3

variable {B : Set ℂ} {S S' T T' : DiskCob3 B} {g g' : ℂ ≃ₜ ℂ} {G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)}

theorem IsTrack.reverse (hG : IsTrack g g' G) : IsTrack g' g (flip.trans (G.trans flip)) := by
  obtain ⟨⟨ε, hε, h1⟩, ⟨ε', hε', h2⟩, r, hr, h3⟩ := hG
  refine ⟨⟨ε', hε', fun z t ht => ?_⟩, ⟨ε, hε, fun z t ht => ?_⟩, r, hr, fun z t hz => ?_⟩
  · change flip (G (z, 1 - t)) = _
    rw [h2 z _ (by linarith), flip_apply, sub_sub_cancel]
  · change flip (G (z, 1 - t)) = _
    rw [h1 z _ (by linarith), flip_apply, sub_sub_cancel]
  · change flip (G (z, 1 - t)) = _
    rw [h3 z _ hz, flip_apply, sub_sub_cancel]

theorem reverse_move (hS : Carries g S T) (hS' : Carries g' S' T') (f : S ⟶ S') :
    reverse (move hS hS' f) = move hS' hS (reverse f) := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  have hG := isTrack_track hS.isInner hS'.isInner
  rw [hG.move_homMk, reverse_homMk, reverse_homMk, hG.reverse.move_homMk]
  refine homMk_eq_homMk.2 ?_
  have h : flip ⁻¹' (track hS.isInner hS'.isInner '' C) =
      flip.trans ((track hS.isInner hS'.isInner).trans flip) '' (flip ⁻¹' C) := by
    ext p
    constructor
    · rintro ⟨q, hq, e⟩
      refine ⟨flip q, by rwa [mem_preimage, flip_flip], ?_⟩
      change flip (track _ _ (flip (flip q))) = p
      rw [flip_flip, e, flip_flip]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨flip q, hq, (flip_flip _).symm⟩
  rw [h]

/-- **The trace of an isotopy, turned upside down**, is the trace of the inverse isotopy. -/
theorem reverse_traceIso_hom (hS : Carries g S T) :
    reverse (traceIso hS).hom = (traceIso hS).inv := by
  rw [traceIso_hom, reverse_move, reverse_id, traceIso_inv]

/-- **A saddle, turned upside down**, is the saddle back. -/
theorem reverse_crossingCob (oddOver b b' : Bool) :
    reverse (crossingCob oddOver b b') = crossingCob oddOver b' b := by
  rw [crossingCob, reverse_homMk, crossingCob, homMk_eq_homMk]
  have h : ∀ a b t : ℝ, ramp a b (1 - t) = ramp b a t := fun a b t => by
    rw [ramp, ramp, show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring, Real.smoothTransition_one_sub]
    ring
  convert Isotopic.refl _ using 1
  ext ⟨z, t⟩
  change _ ↔ (z, 1 - t) ∈ solidCylinder ∧ crossingFun (ramp _ _ (1 - t)) z = 0
  rw [h]
  change (z, t) ∈ solidCylinder ∧ crossingFun (ramp _ _ t) z = 0 ↔ _
  refine and_congr_left' ?_
  rw [EmbeddedCob3.mem_solidCylinder, EmbeddedCob3.mem_solidCylinder]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

end DiskCob3

namespace ArcPicture

variable {ι : Type} [Finite ι] {ks : ι → ℕ} {k : ℕ}

theorem reverse_placeMap {P : ArcPicture ι ks k} (hP : P.IsCollared)
    {S S' : ∀ i, DiskCob3 (circlePoints (ks i))} (f : ∀ i, S i ⟶ S' i) :
    DiskCob3.reverse (placeMap hP f) = placeMap hP fun i => DiskCob3.reverse (f i) := by
  choose C hC h using fun i => DiskCob3.exists_eq_homMk (f i)
  obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext h
  simp only [DiskCob3.reverse_homMk, placeMap_homMk]
  refine homMk_congr ?_ _ _
  ext ⟨z, t⟩
  constructor
  · rintro (⟨hz, h0, h1⟩ | h)
    · have h0 : 0 ≤ 1 - t := h0
      have h1 : 1 - t ≤ 1 := h1
      exact .inl ⟨hz, by linarith, by linarith⟩
    · obtain ⟨i, ⟨w, s⟩, hw, e⟩ := mem_iUnion.1 h
      refine .inr (mem_iUnion.2 ⟨i, (w, t), ?_, Prod.ext (congrArg Prod.fst e :) rfl⟩)
      have e' : s = 1 - t := congrArg Prod.snd e
      rwa [mem_preimage, DiskCob3.flip_apply, ← e']
  · rintro (⟨hz, h0, h1⟩ | h)
    · exact .inl ⟨hz, sub_nonneg.2 h1, sub_le_self 1 h0⟩
    · obtain ⟨i, ⟨w, s⟩, hw, e⟩ := mem_iUnion.1 h
      refine .inr (mem_iUnion.2 ⟨i, (w, 1 - t), ?_, Prod.ext (congrArg Prod.fst e :) rfl⟩)
      have e' : s = t := congrArg Prod.snd e
      exact e' ▸ hw

theorem reverse_stateCob {P : ArcPicture ι (fun _ => 4) k} (hP : P.IsCollared) (t t' : ι → Bool) :
    DiskCob3.reverse (stateCob hP t t') = stateCob hP t' t := by
  refine (reverse_placeMap hP _).trans ?_
  simp only [DiskCob3.reverse_crossingCob]
  rfl

end ArcPicture

end BarNatan
