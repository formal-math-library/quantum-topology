/-
The exteriors of two isotopic unsplit polygonal links.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.FromTubes
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.RefinedRoundings
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.TubesHomeomorph
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.Twist
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.RefinedOrientation
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.SlotNormalisation

/-!
# The exteriors of two links

Polygonal links with isotopic roundings are refined to one number of vertices, with sections that
turn so that corner lines of thin tubes link alike.  The tubes are then carried into each other by a
homeomorphism of space, brought to a common slot, and give exteriors of bounded size.

## Main results

* `LowDimensionalTopology.Tower.Exteriors.exists_exteriors`: the exteriors asked for by the tower bound.
-/

open Set Filter Diagram Reidemeister
open Knot (cross)
open scoped Topology Manifold RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Exteriors

open Tube

variable {k m m' : ℕ}

/-- Embedded polygons have at least two vertices. -/
theorem two_le_of_isEmbedded [NeZero m] (hk : 0 < k)
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) : 2 ≤ m := by
  by_contra h
  obtain rfl : m = 1 := by have := NeZero.pos m; omega
  exact hv.ne_next (⟨0, hk⟩, 0) (congrArg v (Prod.ext rfl (Subsingleton.elim _ _)))

/-- Refined polygons with turning sections, over a given number of vertices. -/
theorem exists_refined [NeZero m] (hm : 2 ≤ m) {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v)
    {ν : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hout : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (ν a) (b a) (c a))
    (hin : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (ν (cyclicNext (Fin k) m a))
      (b (cyclicNext (Fin k) m a)) (c (cyclicNext (Fin k) m a)))
    (t : Fin k → ℤ) {r : ℕ} [NeZero r] (hr : ∀ i, 7000 * ((t i).natAbs + 1) ≤ r) {n : ℕ}
    [NeZero n] (hn : n = m * r) :
    ∃ (v₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
      (ν₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
      (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      IsImage id v v₁ ∧ IsEmbedded (cyclicNext (Fin k) n) v₁ ∧
      IsTubeFrame (cyclicNext (Fin k) n) v₁ ν₁ o ∧
      (∀ a, 0 < ⟪v₁ (cyclicNext (Fin k) n a) - v₁ a, cross (o a 0) (o a 1)⟫) ∧
      (IsUnsplit v → IsUnsplit v₁) ∧
      (∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i x, roundedCurve e v₁ i x = roundedCurve (e / r) v i (x / r)) ∧
      ∀ ε i u, cornerLoop v₁ o ε i u = cornerLine v b c t r ε i u := by
  subst hn
  refine ⟨poly v fun _ => uniformPlaces r, refinedNormal v ν r, refinedOffset v b c t r,
    isImage_uniform v, isEmbedded_uniform hm hv, isTubeFrame_refined hout hin hr,
    inner_cross_refinedOffset_pos hout, fun hu C hC hoff i j => ?_, ?_, fun _ _ _ => rfl⟩
  · simp only [polyCurve_uniform, zero_div] at hoff ⊢
    refine hu C hC (fun i x hx s he => hoff i x hx (s * r) ?_) i j
    rwa [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (NeZero.ne r))]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with e he i x
    exact roundedCurve_uniform he.1 he.2.le v i x

/-- The number of times a loop of the refined polygons links their roundings. -/
theorem eventually_loopLinking_eq {n r : ℕ} [NeZero r] (hn : n = m * r)
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {v₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    (hround : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i x,
      roundedCurve e v₁ i x = roundedCurve (e / r) v i (x / r))
    {C : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} {z : Fin k → ℤ}
    (hC : ∀ i, LinksTimes v i (C i) (z i)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (i : Fin k) (K : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
      (hp : Function.Periodic K (2 * Real.pi)) (l : C(Circle, ↥(range K)ᶜ)),
      (∀ u, K u = roundedCurve e v₁ i (u * (n / (2 * Real.pi)))) →
      (∀ u, (l (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = C i u) →
      Knot.loopLinking hK hp l = z i := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hdiv : Tendsto (fun e : ℝ => e / r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun e he =>
      show (0 : ℝ) < e / r from div_pos he hr⟩
    simpa using ((continuous_id.div_const (r : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hround, hdiv.eventually (eventually_all.2 hC)] with e he hl i K hK hp l hKe hle
  obtain ⟨h, hz⟩ := hl i K hK hp (fun u => by
    rw [hKe, he]
    congr 1
    rw [hn, Nat.cast_mul]
    field_simp) ⟨fun x => (l x : EuclideanSpace ℝ (Fin 3)), by fun_prop⟩ hle
  exact hz

/-- The refinement stays within the size of the exteriors. -/
theorem refinedSize_le (hk : 0 < k) [NeZero m] [NeZero m'] :
    (2 * (1215 * (k * (m * (m' * (7000 * (7000 * (m * m + m' * m') + 1))))) + 10) + 2) ^ 12 ≤
      (100 * (k * m + k * m' + 2)) ^ 70 := by
  set V := k * m + k * m' with hV
  have hm := NeZero.pos m
  have hm' := NeZero.pos m'
  have hmV : m ≤ k * m := Nat.le_mul_of_pos_left m hk
  have hmV' : m' ≤ k * m' := Nat.le_mul_of_pos_left m' hk
  have h₁ : k * m * m' ≤ V * V := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 7000 * (m * m + m' * m') + 1 ≤ 7001 * (V * V) := by
    have : m * m + m' * m' ≤ V * V :=
      le_trans (Nat.add_le_add (Nat.mul_le_mul hmV hmV) (Nat.mul_le_mul hmV' hmV'))
        (by rw [hV, add_mul, mul_add, mul_add]; omega)
    have : 1 ≤ V * V := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
    omega
  have h₃ : k * (m * (m' * (7000 * (7000 * (m * m + m' * m') + 1)))) ≤ 49007000 * V ^ 4 :=
    calc k * (m * (m' * (7000 * (7000 * (m * m + m' * m') + 1))))
        = k * m * m' * (7000 * (7000 * (m * m + m' * m') + 1)) := by ring
      _ ≤ V * V * (7000 * (7001 * (V * V))) := Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ h₂)
      _ = 49007000 * V ^ 4 := by ring
  set b := 100 * (V + 2) with hb
  have h₄ : 10 ^ 11 * V ^ 4 ≤ b ^ 5 := by
    have : 10 * V ^ 4 ≤ (V + 2) ^ 5 := by ring_nf; omega
    calc 10 ^ 11 * V ^ 4 = 10 ^ 10 * (10 * V ^ 4) := by ring
      _ ≤ 10 ^ 10 * (V + 2) ^ 5 := Nat.mul_le_mul_left _ this
      _ = b ^ 5 := by rw [hb, mul_pow]; norm_num
  have h₅ : 1 ≤ V ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc _ ≤ (2 * b ^ 5) ^ 12 := Nat.pow_le_pow_left (by omega) 12
    _ = 2 ^ 12 * b ^ 60 := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ 10 * b ^ 60 := Nat.mul_le_mul_right _
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 100 ≤ b by omega) 10))
    _ = b ^ 70 := (pow_add b 10 60).symm

/-- **The exteriors of an unsplit link.** -/
theorem exists_exteriors
    (k m m' : ℕ) [NeZero m] [NeZero m'] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)) (hk : 0 < k)
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hw : IsEmbedded (cyclicNext (Fin k) m') w)
    (hiso : IsRoundedIsotopic v w) (hu : IsUnsplit v) :
    let N₀ := (100 * (k * m + k * m' + 2)) ^ 70
    ∃ (M : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith N₀ M ∧ IsPolyhedronWith N₀ (H₁ '' M) ∧ IsConnected M ∧
      Manifold3.IsIrreducible M ∧ TopManifold.IsTopologicalManifold 3 M ∧
      (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) ∧
      HasPiecesOn N₀ g (frontier M) ∧ EqOn g H₁ (frontier M) ∧
      ∀ (N : ℕ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        HasPiecesOn N f M → ContinuousOn f M → BijOn f M (H₁ '' M) →
        EqOn f g (frontier M) →
        ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
          IsPLWithin (iteratedExp 10 (k * m + k * m' + N + 10)) h ∧ IsImage h v w := by
  have hm := two_le_of_isEmbedded hk hv
  have hm' := two_le_of_isEmbedded hk hw
  obtain ⟨νv, bv, cv, hvo, hvi⟩ := exists_sections hv
  obtain ⟨νw, bw, cw, hwo, hwi⟩ := exists_sections hw
  obtain ⟨Nv, hNv, hlv⟩ := exists_linking_cornerLine hvo hvi hv
  obtain ⟨Nw, hNw, hlw⟩ := exists_linking_cornerLine hwo hwi hw
  set R := 7000 * (7000 * (m * m + m' * m') + 1) with hR
  have : NeZero R := ⟨by omega⟩
  have hn₂ : m * (m' * R) = m' * (m * R) := by ring
  set n := m * (m' * R) with hn
  have hn3 : 3 ≤ n := by
    have : R ≤ n := le_trans (Nat.le_mul_of_pos_left R (NeZero.pos m'))
      (Nat.le_mul_of_pos_left _ (NeZero.pos m))
    omega
  have hrw : ∀ i, 7000 * ((Nv i - Nw i).natAbs + 1) ≤ m * R := fun i => by
    refine le_trans ?_ (Nat.le_mul_of_pos_left R (NeZero.pos m))
    have := hNv i
    have := hNw i
    rw [mul_assoc] at *
    omega
  obtain ⟨v₁, ν₁, o, himg, hemb, hfr, hpos, hunsplit, hround, hloop⟩ :=
    exists_refined hm hv hvo hvi (fun _ => 0) (r := m' * R) (fun i => by
      refine le_trans ?_ (Nat.le_mul_of_pos_left R (NeZero.pos m'))
      simp only [Int.natAbs_zero]
      omega) hn
  obtain ⟨w₁, ν₁', o', himg', hemb', hfr', hpos', -, hround', hloop'⟩ :=
    exists_refined hm' hw hwo hwi (fun i => Nv i - Nw i) hrw hn₂
  have hfix : ∀ a : Fin k × ZMod n, cyclicNext (Fin k) n a ≠ a := fun a h => by
    have : Fact (1 < n) := ⟨by omega⟩
    simp [cyclicNext, Prod.ext_iff] at h
  have hlink : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ (i : Fin k) (K K' : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
        (hp : Function.Periodic K (2 * Real.pi)) (hK' : ContDiff ℝ 1 K')
        (hp' : Function.Periodic K' (2 * Real.pi)) (l : C(Circle, ↥(range K)ᶜ))
        (l' : C(Circle, ↥(range K')ᶜ)),
        (∀ u, K u = roundedCurve e.1 v₁ i (u * (n / (2 * Real.pi)))) →
        (∀ u, K' u = roundedCurve e.2 w₁ i (u * (n / (2 * Real.pi)))) →
        (∀ u, (l (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop v₁ o ε i u) →
        (∀ u, (l' (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop w₁ o' ε i u) →
        Knot.loopLinking hK hp l = Knot.loopLinking hK' hp' l' := by
    filter_upwards [hlv (fun _ => 0) (m' * R) (fun i => by
      refine le_trans ?_ (Nat.le_mul_of_pos_left R (NeZero.pos m'))
      simp only [Int.natAbs_zero]
      omega), hlw _ (m * R) hrw] with ε hεv hεw
    filter_upwards [(eventually_loopLinking_eq hn hround hεv).prod_mk
      (eventually_loopLinking_eq hn₂ hround' hεw)] with e he i K K' hK hp hK' hp' l l' h1 h2 h3 h4
    rw [he.1 i K hK hp l h1 fun u => (h3 u).trans (hloop ε i u),
      he.2 i K' hK' hp' l' h2 fun u => (h4 u).trans (hloop' ε i u)]
    ring
  obtain ⟨ε, ⟨Φ, τ, τ', hΦ, hτ, -, hcore, -⟩, B, Z, R₀, hB, htube, htube', hO, hO', hbox⟩ :=
    ((eventually_exists_homeomorph_tubes hn3 hemb hemb' hfr hfr' hpos hpos'
      (frequently_refined_isotopic hn hn₂ hround hround' hiso) hlink).and
      (eventually_exists_normalisation (a := ((⟨0, hk⟩ : Fin k), (0 : ZMod n)))
        (cyclicNext_injective (Fin k) n) hfix hemb hemb' hfr hfr' (hpos _) (hpos' _))).exists
  let Bh := (AffineEquiv.ofBijective (φ := B) (B.linear_bijective_iff.1
    (LinearMap.equivOfDetNeZero _ hB.ne').bijective)).toContinuousAffineEquiv.toHomeomorph
  have hBh : ∀ x, Bh x = B x := fun x => rfl
  have hsize := refinedSize_le (m := m) (m' := m') hk
  refine exists_exteriors_of_tubes (A := AffineMap.id ℝ _) (B := B) (by omega) ?_ hB
    (by simpa using himg) (himg'.trans (isImage_affine B w₁)) (by rw [hn, hR]; exact hsize)
    htube htube' Z hO hO' τ hτ hcore (hunsplit hu) (Φ.trans Bh) (fun x hx hx1 => ?_)
    fun a p hp => by rw [Homeomorph.trans_apply, hBh, hΦ a p hp, tubePoint_affine]
  · simp
  · obtain ⟨p, hp, he, hBp⟩ := hbox x hx hx1
    rw [Homeomorph.trans_apply, hBh, ← he, hΦ _ p hp, hBp, he]

end LowDimensionalTopology.Tower.Exteriors
