import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Graphs
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.TurningFacts

/-!
# Maps of heights of a slice with a turning point

Outside a band at the turning value all strands change their heights alike. Inside the band each
stays in the image of the band, and the two arms keep to their sides of the turning point. So two
strand points and their images differ in a coordinate in the same sense.

## Main results

* `RibbonSkein.OtherBridge.IsStrandMap.exists_apart`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open Canon.Skein (SpacePicture)
open SliceIndex

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {x : SlicedTangle.Slice κ Coupon} {a b f m m' η : ℝ}

/-- The heights of a strand of a slice that turns at `m` towards the face `f`. -/
abbrev turnRange (a b f m : ℝ) (i : SliceIndex x 2) : Set ℝ :=
  Icc (bound a (fun _ : Fin 2 => min m f) i) (bound b (fun _ : Fin 2 => max m f) i)

/-- The turning value is a height of every strand. -/
theorem mem_turnRange (hm : m ∈ Icc a b) (i : SliceIndex x 2) : m ∈ turnRange a b f m i := by
  rcases i with i | i | i
  exacts [hm, left_mem_uIcc, hm]

variable (a b f m m' η) in
/-- Maps of the heights of the strands: `g` outside the band at the turning value. -/
structure IsStrandMap (g : ℝ → ℝ) (G : SliceIndex x 2 → ℝ → ℝ) : Prop where
  strictMono : StrictMono g
  far : ∀ i, ∀ u ∈ turnRange a b f m i, η ≤ |u - m| → G i u = g u
  near : ∀ i, ∀ u ∈ turnRange a b f m i, |u - m| < η → G i u ∈ Ioo (g (m - η)) (g (m + η))
  strictMonoOn : ∀ i, StrictMonoOn (G i) (turnRange a b f m i)
  mapsTo : ∀ i, MapsTo (G i) (turnRange a b f m i) (turnRange a b f m' i)
  surjOn : ∀ i, SurjOn (G i) (turnRange a b f m i) (turnRange a b f m' i)
  top : ∀ j : Fin 2, G (midIndex j) m = m'

variable {P Q : SpacePicture κ Coupon} {e : Fin 2 → TangleEnd κ}
  {γ δ : SliceIndex x 2 → ℝ → (EuclideanSpace ℝ (Fin 3))} {g : ℝ → ℝ} {G : SliceIndex x 2 → ℝ → ℝ}

/-- Two points of the strands coincide only on one strand or at the turning value. -/
theorem IsSliceCurves.eq_of_point
    (hγ : IsSliceCurves P x a b (fun _ => min m f) (fun _ => max m f) e γ)
    (hlt : ∀ y ∈ uIcc m f, y ≠ m → γ (midIndex 0) y 0 < γ (midIndex 1) y 0)
    {i j : SliceIndex x 2} {u v : ℝ} (hu : u ∈ turnRange a b f m i)
    (hv : v ∈ turnRange a b f m j) (he : γ i u = γ j v) :
    u = v ∧ (i = j ∨ u = m ∧ ∃ p q : Fin 2, i = midIndex p ∧ j = midIndex q) := by
  have huv : u = v := by
    have := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 1) he
    simpa [hγ.height i u hu, hγ.height j v hv] using this
  subst huv
  refine ⟨rfl, or_iff_not_imp_left.2 fun hij => ?_⟩
  have h0 := congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) he
  rcases before_trichotomy hij with hB | hB | ⟨p, q, hpq, rfl, rfl⟩
  · exact absurd h0 (hγ.ordered i j hB u hu hv).ne
  · exact absurd h0 (hγ.ordered j i hB u hv hu).ne'
  · refine ⟨by_contra fun hne => ?_, p, q, rfl, rfl⟩
    have h := hlt u hu hne
    fin_cases p <;> fin_cases q <;> first
      | exact hpq rfl
      | exact h.ne h0
      | exact h.ne' h0

/-- **Apart.** Two different points of the strands and their images differ in a coordinate in the
same sense. -/
theorem IsStrandMap.exists_apart (hG : IsStrandMap a b f m m' η g G) (hm : m ∈ Icc a b)
    (hγ : IsSliceCurves P x a b (fun _ => min m f) (fun _ => max m f) e γ)
    (hδ : IsSliceCurves Q x a b (fun _ => min m' f) (fun _ => max m' f) e δ)
    (hmeet : γ (midIndex 0) m = γ (midIndex 1) m)
    (hlt : ∀ y ∈ uIcc m f, y ≠ m → γ (midIndex 0) y 0 < γ (midIndex 1) y 0)
    (hlt' : ∀ y ∈ uIcc m' f, y ≠ m' → δ (midIndex 0) y 0 < δ (midIndex 1) y 0)
    (hbandP : ∀ i j, Before i j → ∀ u ∈ turnRange a b f m i, ∀ v ∈ turnRange a b f m j,
      |u - m| < η → |v - m| < η → γ i u 0 < γ j v 0)
    (hbandQ : ∀ i j, Before i j → ∀ u ∈ turnRange a b f m' i, ∀ v ∈ turnRange a b f m' j,
      u ∈ Ioo (g (m - η)) (g (m + η)) → v ∈ Ioo (g (m - η)) (g (m + η)) → δ i u 0 < δ j v 0)
    {x₀ xs : ℝ}
    (harmP : ∀ (j : Fin 2), ∀ u ∈ uIcc m f, |u - m| < η →
      0 ≤ armSign j * (γ (midIndex j) u 0 - x₀) ∧
        (γ (midIndex j) u 0 = x₀ → u = m))
    (harmQ : ∀ (j : Fin 2), ∀ u ∈ uIcc m' f, u ∈ Ioo (g (m - η)) (g (m + η)) →
      0 ≤ armSign j * (δ (midIndex j) u 0 - xs) ∧
        (δ (midIndex j) u 0 = xs → u = m'))
    {i j : SliceIndex x 2} {u v : ℝ} (hu : u ∈ turnRange a b f m i)
    (hv : v ∈ turnRange a b f m j) (hne : γ i u ≠ γ j v) :
    ∃ l : Fin 3, 0 < (γ i u l - γ j v l) * (δ i (G i u) l - δ j (G j v) l) := by
  have height : ∀ (i j : SliceIndex x 2) (u v : ℝ), u ∈ turnRange a b f m i →
      v ∈ turnRange a b f m j → u < v →
      (i = j ∨ η ≤ |u - m| ∨ η ≤ |v - m|) → G i u < G j v := by
    intro i j u v hu hv huv hor
    rcases eq_or_ne i j with rfl | hij
    · exact hG.strictMonoOn i hu hv huv
    rcases le_or_gt η |u - m| with h1 | h1 <;> rcases le_or_gt η |v - m| with h2 | h2
    · rw [hG.far i u hu h1, hG.far j v hv h2]
      exact hG.strictMono huv
    · rw [hG.far i u hu h1]
      refine lt_of_le_of_lt (hG.strictMono.monotone ?_) (hG.near j v hv h2).1
      rw [abs_lt] at h2
      rcases le_abs.1 h1 with h | h <;> linarith
    · rw [hG.far j v hv h2]
      refine lt_of_lt_of_le (hG.near i u hu h1).2 (hG.strictMono.monotone ?_)
      rw [abs_lt] at h1
      rcases le_abs.1 h2 with h | h <;> linarith
    · rcases hor with h | h | h
      exacts [absurd h hij, absurd h h1.not_ge, absurd h h2.not_ge]
  have pos1 : ∀ (i j : SliceIndex x 2) (u v : ℝ), u ∈ turnRange a b f m i →
      v ∈ turnRange a b f m j → u < v → G i u < G j v →
      0 < (γ i u 1 - γ j v 1) * (δ i (G i u) 1 - δ j (G j v) 1) := by
    intro i j u v hu hv huv hG'
    rw [hγ.height i u hu, hγ.height j v hv, hδ.height i _ (hG.mapsTo i hu),
      hδ.height j _ (hG.mapsTo j hv)]
    exact mul_pos_of_neg_of_neg (sub_neg.2 huv) (sub_neg.2 hG')
  by_cases hnear : i ≠ j ∧ |u - m| < η ∧ |v - m| < η
  · obtain ⟨hij, h1, h2⟩ := hnear
    refine ⟨0, ?_⟩
    rcases before_trichotomy hij with hB | hB | ⟨p, q, hpq, rfl, rfl⟩
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hbandP i j hB u hu v hv h1 h2))
        (sub_neg.2 (hbandQ i j hB _ (hG.mapsTo i hu) _ (hG.mapsTo j hv) (hG.near i u hu h1)
          (hG.near j v hv h2)))
    · exact mul_pos (sub_pos.2 (hbandP j i hB v hv u hu h2 h1))
        (sub_pos.2 (hbandQ j i hB _ (hG.mapsTo j hv) _ (hG.mapsTo i hu) (hG.near j v hv h2)
          (hG.near i u hu h1)))
    · have key : ∀ u v, u ∈ uIcc m f → v ∈ uIcc m f → |u - m| < η → |v - m| < η →
          ¬(u = m ∧ v = m) → γ (midIndex 0) u 0 < γ (midIndex 1) v 0 ∧
            δ (midIndex 0) (G (midIndex 0) u) 0 < δ (midIndex 1) (G (midIndex 1) v) 0 := by
        intro u v hu hv h1 h2 hnot
        obtain ⟨a0, b0⟩ := harmP 0 u hu h1
        obtain ⟨a1, b1⟩ := harmP 1 v hv h2
        obtain ⟨c0, d0⟩ := harmQ 0 _ (hG.mapsTo (midIndex 0) hu) (hG.near (midIndex 0) u hu h1)
        obtain ⟨c1, d1⟩ := harmQ 1 _ (hG.mapsTo (midIndex 1) hv) (hG.near (midIndex 1) v hv h2)
        simp only [armSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          neg_one_mul, one_mul] at a0 a1 c0 c1
        refine ⟨lt_of_le_of_ne (by linarith) fun e => hnot ⟨b0 (by linarith), b1 (by linarith)⟩,
          lt_of_le_of_ne (by linarith) fun e => hnot ⟨?_, ?_⟩⟩
        · exact (hG.strictMonoOn (midIndex 0)).injOn hu left_mem_uIcc
            ((d0 (by linarith)).trans (hG.top 0).symm)
        · exact (hG.strictMonoOn (midIndex 1)).injOn hv left_mem_uIcc
            ((d1 (by linarith)).trans (hG.top 1).symm)
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · obtain ⟨k1, k2⟩ := key u v hu hv h1 h2 fun ⟨e1, e2⟩ => hne (by
          subst e1; subst e2; exact hmeet)
        exact mul_pos_of_neg_of_neg (sub_neg.2 k1) (sub_neg.2 k2)
      · obtain ⟨k1, k2⟩ := key v u hv hu h2 h1 fun ⟨e1, e2⟩ => hne (by
          subst e1; subst e2; exact hmeet.symm)
        exact mul_pos (sub_pos.2 k1) (sub_pos.2 k2)
      · exact absurd rfl hpq
  have hor : i = j ∨ η ≤ |u - m| ∨ η ≤ |v - m| := by
    by_contra hc
    push Not at hc
    exact hnear hc
  rcases lt_trichotomy u v with huv | rfl | huv
  · exact ⟨1, pos1 i j u v hu hv huv (height i j u v hu hv huv hor)⟩
  · have hij : i ≠ j := by
      rintro rfl
      exact hne rfl
    have hfar : η ≤ |u - m| := hor.resolve_left hij |>.elim id id
    refine ⟨0, ?_⟩
    rcases before_trichotomy hij with hB | hB | ⟨p, q, hpq, rfl, rfl⟩
    · exact hγ.apart hδ (Or.inl hB) hu hv (hG.mapsTo i hu)
        (by rw [hG.far i u hu hfar, ← hG.far j u hv hfar]; exact hG.mapsTo j hv) |>.trans_eq
        (by rw [hG.far i u hu hfar, hG.far j u hv hfar])
    · exact hγ.apart hδ (Or.inr hB) hu hv (hG.mapsTo i hu)
        (by rw [hG.far i u hu hfar, ← hG.far j u hv hfar]; exact hG.mapsTo j hv) |>.trans_eq
        (by rw [hG.far i u hu hfar, hG.far j u hv hfar])
    · have hum : u ≠ m := fun e => hne (by
        subst e
        fin_cases p <;> fin_cases q <;> first | rfl | exact hmeet | exact hmeet.symm)
      have hGm : G (midIndex p) u ≠ m' := fun e =>
        hum ((hG.strictMonoOn _).injOn hu left_mem_uIcc (e.trans (hG.top p).symm))
      rw [hG.far (midIndex q) u hv hfar, ← hG.far (midIndex p) u hu hfar]
      have k1 := hlt u hu hum
      have k2 := hlt' _ (hG.mapsTo (midIndex p) hu) hGm
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · exact mul_pos_of_neg_of_neg (sub_neg.2 k1) (sub_neg.2 k2)
      · exact mul_pos (sub_pos.2 k1) (sub_pos.2 k2)
      · exact absurd rfl hpq
  · refine ⟨1, ?_⟩
    have := pos1 j i v u hv hu huv
      (height j i v u hv hu huv (hor.imp Eq.symm Or.symm))
    linarith

end RibbonSkein.OtherBridge
