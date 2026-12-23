/-
Test tangles which differ inside one box next to a banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CappedTangles
import Canon.Bridge.Proofs.GilmerMasbaum.FieldPieces
import Canon.Bordism.Gluing
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Boxes next to a banded point

Test tangles that differ only inside a box next to two neighbouring strands of a banded point,
where they are flat: coordinates of a half space which are the collar over a window of the two
strands, the flat tangles in them, and one field across all the bands which is vertical there.

## Main definitions

* `Skein.coreLines`: the middle lines of the bands of a relative framed link.
* `WRT.BandedPoints.IsCapped`: the two strands.
* `WRT.TurnbackBox`: the data.

## Main results

* `WRT.BandedPoints.isCapped_of_interval_eq`, `WRT.TurnbackBox.not_window`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

/-- The middle lines of the bands of a relative framed link, the rectangles with their ends. -/
def coreLines {W : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) : Set W :=
  ⋃ y, (fun σ => Sum.elim b a y (σ, 0)) '' KRel.coreDom y

end Skein

namespace WRT

open BordismB
open Canon (PlanarMatching)
open Canon.Skein.BoxAlgebra (flatPt besideCap IsFieldAlong pieceVel pieceWidth)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space)
open Canon.Skein (IsPlanarTangle vertical)
open _root_.Skein (IsRelLinkParam productEnd endGerm cableStrand cableCentre)
open _root_.Skein.KRel (coreDom)

namespace BandedPoints

variable {S : ExtendedSurface} (P : BandedPoints S) {i₀ : Fin P.count}

/-- The strand is one of the strands `k`, `k'` of the point `i₀`. -/
def IsCapped (i₀ : Fin P.count) (k k' : Fin (P.colour i₀)) (l : Fin P.strandCount) : Prop :=
  l = finSigmaFinEquiv ⟨i₀, k⟩ ∨ l = finSigmaFinEquiv ⟨i₀, k'⟩

/-- The interval of a strand of a point. -/
theorem cable_finSigma (k : Fin (P.colour i₀)) (t : ℝ) :
    P.cable (finSigmaFinEquiv ⟨i₀, k⟩) t = P.interval i₀ (cableStrand _ k t) := by
  unfold cable
  rw [Equiv.symm_apply_apply]

/-- The centres of two strands lie in the piece of the interval which they cover. -/
theorem cableCentre_mem {k k' : Fin (P.colour i₀)} (hk : (k : ℕ) + 1 = k') :
    cableCentre _ k ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) ∧
      cableCentre _ k' ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) := by
  have hn : (0 : ℝ) < P.colour i₀ := by exact_mod_cast k.pos
  have hk' : (k : ℝ) + 1 = (k' : ℝ) := by exact_mod_cast hk
  simp only [cableStrand, cableCentre, ← hk', mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp <;> linarith

/-- A centre of a strand in the piece of the interval covered by two neighbours is one of
theirs. -/
theorem isCapped_of_interval_eq {k k' : Fin (P.colour i₀)} (hk : (k : ℕ) + 1 = k') {s : ℝ}
    (hs : s ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1)) {l : Fin P.strandCount}
    (h : P.interval i₀ s = P.cable l 0) : P.IsCapped i₀ k k' l := by
  obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective l
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → ∀ q : Fin (P.colour i₀),
      cableStrand _ q t ∈ Icc (-1 : ℝ) 1 := fun ht q => Skein.cableStrand_mem_Icc q ht
  rw [P.cable_finSigma] at h
  obtain ⟨rfl, hsr⟩ := P.interval_injective _ _ s
    ⟨(hm (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) k).1.trans hs.1,
      hs.2.trans (hm (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) k').2⟩ _
    (Skein.cableStrand_mem_Icc r h0) h
  have hn : (0 : ℝ) < P.colour i₀ := by exact_mod_cast k.pos
  have hk' : (k : ℝ) + 1 = (k' : ℝ) := by exact_mod_cast hk
  subst hsr
  simp only [cableStrand, cableCentre, ← hk', mem_Icc] at hs
  field_simp at hs
  have h1 : (k : ℝ) < r + 1 := by linarith [hs.1]
  have h2 : (r : ℝ) < k + 2 := by linarith [hs.2]
  have h1' : (k : ℕ) < r + 1 := by exact_mod_cast h1
  have h2' : (r : ℕ) < k + 2 := by exact_mod_cast h2
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h1') with e | e
  exacts [Or.inl (by rw [Fin.ext e]), Or.inr (by rw [Fin.ext (show (r : ℕ) = k' by omega)])]

end BandedPoints

variable {S : ExtendedSurface} (P : BandedPoints S) {R : ClosedOrientedManifold 2}

/-- Test tangles `K j` in `N` which differ only inside a box next to the strands `k`, `k'` of the
point `i₀`: there they are the flat tangles `T j` of the matchings `D j`, with straight tails,
whose ends `i`, `i + 1` above go straight on to the two strands. -/
structure TurnbackBox (N : BordismB S.surface R) (i₀ : Fin P.count) (k k' : Fin (P.colour i₀))
    {ι : Type*} (s : Finset ι) (K : ι → Set N.carrier) {m n : ℕ}
    (D : ι → PlanarMatching m (n + 2)) (c : ι → ℕ) (i : Fin (n + 1)) where
  /-- The coordinates of the window in the surface. -/
  χ : EuclideanSpace ℝ (Fin 2) → S.surface.carrier
  /-- They are a local diffeomorphism. -/
  chart : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ
  /-- They are injective. -/
  chart_injective : Injective χ
  /-- The left end of the window. -/
  u : ℝ
  /-- The right end of the window. -/
  v : ℝ
  /-- The depth of the window. -/
  depth : ℝ
  /-- The window lies in the strip. -/
  neg_one_le_u : -1 ≤ u
  /-- The window lies in the strip. -/
  v_le_one : v ≤ 1
  /-- The depth is positive. -/
  depth_pos : 0 < depth
  /-- The slope of the interval in the window. -/
  α : ℝ
  /-- The offset of the interval in the window. -/
  β : ℝ
  /-- The slope does not vanish. -/
  α_ne_zero : α ≠ 0
  /-- The two strands lie on the axis in the window. -/
  line : ∀ r ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
    χ !₂[α * r + β, 0] = P.interval i₀ r ∧ α * r + β ∈ Ioo u v
  /-- The ends below. -/
  x₀ : Fin m → ℝ
  /-- The ends above. -/
  x : Fin (n + 2) → ℝ
  /-- The ends below lie in the strip. -/
  abs_x₀ : ∀ l, |x₀ l| < 1
  /-- The ends above lie in the strip. -/
  abs_x : ∀ l, |x l| < 1
  /-- The ends below are distinct. -/
  x₀_injective : Injective x₀
  /-- The ends above are distinct. -/
  x_injective : Injective x
  /-- The two neighbouring ends are the centres of the two strands. -/
  window_ends : ({x i.castSucc, x i.succ} : Set ℝ) =
    {α * cableCentre _ k + β, α * cableCentre _ k' + β}
  /-- The other ends are outside the window. -/
  outside : ∀ j, besideCap x i j ∉ Ioo u v
  /-- The coordinates of the half space. -/
  ψ : Space → N.carrier
  /-- They are smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ ψ {q | q 1 ≤ 2}
  /-- They are injective. -/
  injOn : InjOn ψ {q | q 1 ≤ 2}
  /-- Below the seam they are inside. -/
  interior_point : ∀ q, q 1 < 2 → (𝓡∂ 3).IsInteriorPoint (ψ q)
  /-- They are positive. -/
  positive : ∀ q : Space, q 1 < 2 → ∀ e : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 1)) = 3,
    Canon.IsPositiveFrame (N.toOther.orientation.orient (ψ q)) fun l =>
      Canon.differential (N := N.toOther.carrier) (𝓡 3) (Canon.collarModel 2) ψ q
        (EuclideanSpace.single (Fin.cast e l) (1 : ℝ))
  /-- In the window they are the collar. -/
  window : ∀ q, u < q 0 → q 0 < v → 2 - depth < q 1 → q 1 ≤ 2 →
    ψ q = N.inCollar (Manifold.halfLineMk (2 - q 1), χ !₂[q 0, q 2])
  /-- The speed of the products. -/
  κ : ℝ
  /-- The depth of the products. -/
  δ₂ : ℝ
  /-- The speed is positive. -/
  κ_pos : 0 < κ
  /-- The depth of the products is positive. -/
  δ₂_pos : 0 < δ₂
  /-- The flat tangles. -/
  T : ι → Set (ℝ × ℝ)
  /-- They realise the matchings. -/
  tangle : ∀ j ∈ s, IsPlanarTangle x₀ x (-1) 1 (T j) (D j) (c j)
  /-- They lie in the strip. -/
  abs_fst_lt : ∀ j ∈ s, ∀ w ∈ T j, |w.1| < 1
  /-- The numbers of closed bands. -/
  nb : ι → ℕ
  /-- The numbers of rectangles. -/
  nm : ι → ℕ
  /-- The closed bands of the test tangles. -/
  b : ∀ j, Fin (nb j) → ℝ × ℝ → N.carrier
  /-- The rectangles of the test tangles. -/
  a : ∀ j, Fin (nm j) → ℝ × ℝ → N.carrier
  /-- They sweep out relative framed links. -/
  param : ∀ j ∈ s, IsRelLinkParam (𝓡∂ (2 + 1)) univ
    (fun l t => N.inCollar (Manifold.halfLineMk 0, P.cable l (-t))) (b j) (a j)
  /-- They sweep out the test tangles. -/
  set_eq : ∀ j ∈ s, K j = _root_.Skein.bandSet (b j) ∪ _root_.Skein.arcSet (a j)
  /-- They end in products. -/
  product : ∀ j ∈ s, ∀ r e l,
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j r) e (0, t) =
        N.inCollar (Manifold.halfLineMk 0, P.cable l (-t))) →
      ∀ σ ∈ Icc (0 : ℝ) δ₂, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a j r) e (σ, t) = productEnd N.inCollar (fun t => P.cable l (-t)) κ (σ, t)
  /-- In the box the middle lines are the flat tangles with straight tails. -/
  flat : ∀ j ∈ s, _root_.Skein.coreLines (b j) (a j) ∩ ψ '' {q | q 1 < 2} =
    (ψ ∘ flatPt) '' {w | w ∈ T j ∪ stripTails x₀ x ∧ w.2 < 2}
  /-- Outside the box the middle lines agree. -/
  agree : ∀ j ∈ s, ∀ j' ∈ s, _root_.Skein.coreLines (b j) (a j) \ ψ '' {q | q 1 < 2} =
    _root_.Skein.coreLines (b j') (a j') \ ψ '' {q | q 1 < 2}
  /-- The field. -/
  Z : N.carrier → Space
  /-- The field is one across all the bands. -/
  field : ∀ j ∈ s, ∀ y, ∀ σ ∈ interior (coreDom y),
    IsFieldAlong (𝓡∂ (2 + 1)) (Sum.elim (b j) (a j) y) σ Z
  /-- The field is vertical in the box. -/
  field_vertical : ∀ j ∈ s, ∀ w ∈ T j ∪ stripTails x₀ x, w.2 < 2 →
    Z (ψ (flatPt w)) = mfderiv (𝓡 3) (𝓡∂ 3) ψ (flatPt w) vertical
  /-- The side of the field. -/
  ε : ℝ
  /-- It is a sign. -/
  sign_sq : ε * ε = 1
  /-- Beside the two strands the field is on one side of the strips at the seam. -/
  field_side : ∀ l, ¬P.IsCapped i₀ k k' l → ∀ σ ∈ Ioo (0 : ℝ) δ₂,
    Canon.IsPositiveFrame
      (N.orientation.toOther.orient (productEnd N.inCollar (P.cable l) κ (σ, 0)))
      (Canon.frameTriple finrank_euclideanSpace_fin
        (pieceVel (𝓡∂ (2 + 1)) (productEnd N.inCollar (P.cable l) κ) σ)
        (pieceWidth (𝓡∂ (2 + 1)) (productEnd N.inCollar (P.cable l) κ) σ)
        (ε • Z (productEnd N.inCollar (P.cable l) κ (σ, 0))))
  /-- Beside the two strands the strips at the seam are outside the box. -/
  miss : ∀ l, ¬P.IsCapped i₀ k k' l → ∀ σ ∈ Ioo (0 : ℝ) δ₂,
    productEnd N.inCollar (P.cable l) κ (σ, 0) ∉ ψ '' {q | q 1 < 2}

namespace TurnbackBox

variable {P} {N : BordismB S.surface R} {i₀ : Fin P.count} {k k' : Fin (P.colour i₀)}
  {ι : Type*} {s : Finset ι} {K : ι → Set N.carrier} {m n : ℕ}
  {D : ι → PlanarMatching m (n + 2)} {c : ι → ℕ} {i : Fin (n + 1)}
  (B : TurnbackBox P N i₀ k k' s K D c i)

/-- The centres of the other strands are not in the window. -/
theorem not_window {l : Fin P.strandCount} (hl : ¬P.IsCapped i₀ k k' l)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : B.χ z = P.cable l 0) : z 0 ∉ Ioo B.u B.v := by
  intro hu
  obtain ⟨σ, hσ, hσδ⟩ := exists_between (show (0 : ℝ) < min B.δ₂ (B.depth / B.κ) from
    lt_min B.δ₂_pos (div_pos B.depth_pos B.κ_pos))
  obtain ⟨hσ₂, hσd⟩ := lt_min_iff.1 hσδ
  rw [lt_div_iff₀ B.κ_pos, mul_comm] at hσd
  have hpos := mul_pos B.κ_pos hσ
  refine B.miss l hl σ ⟨hσ, hσ₂⟩ ⟨!₂[z 0, 2 - B.κ * σ, z 1], ?_, ?_⟩
  · show (!₂[z 0, 2 - B.κ * σ, z 1] : Space) 1 < 2
    simp
    linarith
  · rw [B.window _ (by simpa using hu.1) (by simpa using hu.2) (by simpa using hσd)
      (by simp; linarith)]
    have e : (!₂[z 0, z 1] : EuclideanSpace ℝ (Fin 2)) = z := by
      ext r
      fin_cases r <;> simp
    simp [productEnd, e, hz]

end TurnbackBox

end WRT

end
