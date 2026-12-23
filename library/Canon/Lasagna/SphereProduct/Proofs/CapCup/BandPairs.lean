/-
Two parallels of opposite directions in the band of a solid torus.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.BandCharts

/-!
# Two parallels in a band

If one of the two parallels of a component is reversed, a cable is in the band of that component a
pair of lines of opposite directions, and elsewhere the cable without them.

## Main definitions and results

* `Lasagna.IsBandPair`: links with such a pair.
* `Lasagna.isBandPair_cable`: cables with one of two parallels reversed.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m}

/-- The link `K` is the link `R`, which does not meet the `j`-th solid torus, with two parallels of
opposite directions in the band of this torus, at the distance `r` from its line `c`. -/
structure IsBandPair (T : Knot.Tube L) (j : Fin m) (c r : ℝ) (R K : SphereLink) : Prop where
  /-- The torus contains no point of `R`. -/
  notMem : ∀ p, T j p ∉ R.carrier
  /-- In the torus the link consists of two lines. -/
  isPlanarLevel : ∀ θ κ, 0 < κ →
    K.IsPlanarLevel (bandChart T j θ κ c) univ fun w => w.im ^ 2 - r ^ 2
  /-- Off the torus it is `R`. -/
  mem_iff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range (T j) →
    (v ∈ K.tangents ↔ v ∈ R.tangents) ∧ (v ∈ K.framing ↔ v ∈ R.framing)

variable {T : Knot.Tube L} {j : Fin m} {c r : ℝ} {R K : SphereLink}

/-- Placed links with two parallels in a torus. -/
theorem Shape.IsPlaced.isBandPair {σ τ : Type} {cmp : σ → Fin m} {place : σ → ℂ} {dir : σ → ℝ}
    (hK : Shape.IsPlaced T K cmp place dir) {ι : τ → σ}
    (hR : Shape.IsPlaced T R (cmp ∘ ι) (place ∘ ι) (dir ∘ ι)) (hι : ∀ d, d ∈ range ι ↔ cmp d ≠ j)
    {a b : σ} (ha : cmp a = j) (hb : cmp b = j) (hpa : place a = (c - r : ℝ))
    (hpb : place b = (c + r : ℝ)) (hr : 0 < r) (hda : dir a = -1) (hdb : dir b = 1)
    (hrest : ∀ d, cmp d = j → d = a ∨ d = b) : IsBandPair T j c r R K where
  notMem p hp := by
    rw [hR.carrier_eq] at hp
    obtain ⟨d, t, e⟩ := hp
    exact (hι (ι d)).1 ⟨d, rfl⟩ (T.injective e).1.symm
  isPlanarLevel θ κ hκ := hK.isPlanarLevel_band hκ ha hb hpa hpb hr hda hdb hrest
  mem_iff v hv := by
    rw [hK.tangents_eq, hR.tangents_eq, hK.framing_eq, hR.framing_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨d, t, a, ha, rfl⟩
      obtain ⟨d, rfl⟩ := (hι d).2 fun h => hv ⟨_, by rw [← h]⟩
      exact ⟨d, t, a, ha, rfl⟩
    · rintro ⟨d, t, a, ha, rfl⟩
      exact ⟨ι d, t, a, ha, rfl⟩
    · rintro ⟨d, t, rfl⟩
      obtain ⟨d, rfl⟩ := (hι d).2 fun h => hv ⟨_, by rw [← h]; rfl⟩
      exact ⟨d, t, rfl⟩
    · rintro ⟨d, t, rfl⟩
      exact ⟨ι d, t, rfl⟩

/-- **Cables with one of two parallels reversed.** -/
theorem isBandPair_cable {q : Fin m → ℕ} (hq : q j = 2)
    {dir : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)) → ℝ}
    (hK : Shape.IsPlaced T K Sigma.fst Strand.point dir)
    (hdir : ∀ a, dir a = if a = ⟨j, .inl ⟨0, by simp [hq]⟩⟩ then -1 else 1) :
    IsBandPair T j (7 / 12) (1 / 12) (cable T (Function.update q j 0, 0)) K := by
  have hle : ∀ i, Function.update q j 0 i ≤ q i := fun i => by
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  let ι : Strand ((Function.update q j 0, 0) : (Fin m → ℕ) × (Fin m → ℕ)) →
      Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)) :=
    fun a => ⟨a.1, a.2.map (Fin.castLE (hle a.1)) id⟩
  have hne : ∀ a, (ι a).1 ≠ j := by
    rintro ⟨i, n | n⟩ (rfl : i = j)
    · exact (Fin.cast (Function.update_self i 0 q) n).elim0
    · exact n.elim0
  have hpoint : Strand.point ∘ ι = Strand.point := funext fun a => by
    obtain ⟨i, n | n⟩ := a <;> rfl
  have hd : dir ∘ ι = Strand.direction := funext fun a => by
    rw [Function.comp_apply, hdir, if_neg fun h => hne a (congrArg Sigma.fst h)]
    obtain ⟨i, n | n⟩ := a
    · rfl
    · exact n.elim0
  refine hK.isBandPair (ι := ι) (by rw [hpoint, hd]; exact Shape.isPlaced_cable T _)
    (fun d => ⟨?_, fun h => ?_⟩) (a := ⟨j, .inl ⟨0, by simp [hq]⟩⟩)
    (b := ⟨j, .inl ⟨1, by simp [hq]⟩⟩) rfl rfl ?_ ?_ (by norm_num) (by rw [hdir, if_pos rfl]) ?_ ?_
  · rintro ⟨a, rfl⟩
    exact hne a
  · obtain ⟨i, n | n⟩ := d
    · exact ⟨⟨i, .inl (Fin.cast (Function.update_of_ne h 0 q).symm n)⟩, rfl⟩
    · exact n.elim0
  · show ((copyRadius 0 : ℝ) : ℂ) = _
    norm_num [copyRadius]
  · show ((copyRadius 1 : ℝ) : ℂ) = _
    norm_num [copyRadius]
  · rw [hdir, if_neg (by simp)]
  · rintro ⟨i, n | n⟩ (rfl : i = j)
    · have hn := n.2
      have h : (n : ℕ) = 0 ∨ (n : ℕ) = 1 := by
        simp only [hq] at hn
        omega
      rcases h with h | h
      · exact Or.inl (by congr; exact Fin.ext h)
      · exact Or.inr (by congr; exact Fin.ext h)
    · exact n.elim0

end Lasagna

end
