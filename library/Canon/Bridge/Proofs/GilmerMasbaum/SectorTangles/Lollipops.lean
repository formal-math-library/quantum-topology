/-
Lollipops and sticks at banded points as tangles of a cut cylinder.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.MeridianBands
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SectorLinks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.TrackPictures
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.WindowLevels
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.WindowSets

/-!
# Lollipops and sticks at the points

The cylinder over a surface with banded points is cut so that the holes of the windows at the
points lie in the incoming part.  The pictures of the lollipops above the holes, with bands of
meridians, are tangles of that part, those of the lollipops below tangles of the other, and the
sticks run through.  In every closed gluing of a filling, the cylinder and a test they are swept
out by bands whose links consist, in coordinates at the points, of the framed lollipops,
meridians and sticks.

## Main results

* `WRT.PointFilling.exists_sectorTangles`
-/

noncomputable section

open Set Function Module Bundle BordismB
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift loopedRow meridianAt inBox)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open WRT (cableRow)
open GilmerMasbaum
open scoped Manifold ContDiff

namespace WRT.PointFilling

open PointStateSpace BandedPoints

variable {m : ℕ} {A : ℂˣ} {S T : ExtendedSurface}

/-- **Lollipops and sticks at the points.** -/
theorem exists_sectorTangles (P : BandedPoints S) {D : ExtendedBordismB S T}
    {C : ExtendedBordismB T S}
    {i₁ : D.toBordismB.carrier → (BordismB.cylinder S.surface).carrier}
    {i₂ : C.toBordismB.carrier → (BordismB.cylinder S.surface).carrier}
    (hDC : D.IsGluing C (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) i₁ i₂)
    {Φ : Fin P.count → Space → (BordismB.cylinder S.surface).carrier}
    {τ : Fin P.count → ℝ → ℝ} {a b : Fin P.count → ℝ} {d : ℝ} (hd : d ≤ 1 / 20)
    (hΦ : ∀ i, IsPositiveEmbedding (BordismB.cylinder S.surface).toOther.orientation
      ((BordismB.cylinder S.surface).toOtherDiffeomorph ∘ Φ i))
    (hΦd : Pairwise fun i j => Disjoint (closure (range (Φ i))) (closure (range (Φ j))))
    (hΦI : ∀ i, closure (range (Φ i)) ⊆
      {z | ((cylinderDiffeomorph S.surface z).1 : ℝ) ∈ Ioo (0 : ℝ) 1})
    (hCside : ∀ i, ∀ p : Space, p 2 ∈ Icc d (1 - d) → |p 0 - 3| ≤ 3 / 2 → p 1 ≤ 3 / 2 →
      1 + d ≤ (p 0 - 3) ^ 2 + p 1 ^ 2 → Φ i p ∉ range i₁)
    (hDside : ∀ i, ∀ p : Space,
      ((p 0 - 3) ^ 2 + p 1 ^ 2 ≤ 1 ∨ p 2 ≤ 0 ∨ 1 ≤ p 2 ∨ 11 / 2 ≤ p 1) → Φ i p ∉ range i₂)
    (hτ : ∀ i, StrictAnti (τ i) ∧ ContDiff ℝ ∞ (τ i) ∧ 0 < a i ∧ b i < 1 ∧
      range (τ i) = Ioo (a i) (b i))
    (hline : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ v : ℝ,
      ((cylinderDiffeomorph S.surface (Φ i !₂[3 + 3 / 2 * s, v, 1 / 2])).1 : ℝ) = τ i v ∧
      (cylinderDiffeomorph S.surface (Φ i !₂[3 + 3 / 2 * s, v, 1 / 2])).2 = P.interval i s)
    (hpoint : ∀ i j, ∀ p : Space, ∀ s ∈ Icc (-1 : ℝ) 1,
      (cylinderDiffeomorph S.surface (Φ i p)).2 = P.interval j s →
        j = i ∧ p 0 = 3 + 3 / 2 * s ∧ p 2 = 1 / 2)
    (hstem : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : (BordismB.cylinder S.surface).carrier,
      (cylinderDiffeomorph S.surface z).2 = P.interval i s →
        (((cylinderDiffeomorph S.surface z).1 : ℝ) ≤ τ i (11 / 2) → z ∉ range i₂) ∧
        (τ i (-(3 / 2)) ≤ ((cylinderDiffeomorph S.surface z).1 : ℝ) → z ∉ range i₁))
    (B : ∀ (a b : Fin 1 → ℕ) j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j))
    {G : ℝ × ℝ → ℝ × ℝ} (hB : ∀ a b j, (B a b j).chart = G)
    {T₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → Set (ℝ × ℝ)}
    {T₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → Set (ℝ × ℝ)}
    {W : ∀ c, PlanarMatching c c → Set (ℝ × ℝ)}
    {k₁ : ∀ e c, PlanarMatching c (petalSize ![e]) → ℕ}
    {k₂ : ∀ e c, PlanarMatching (petalSize ![e]) c → ℕ}
    (hT₁ : ∀ e c Q, IsPlanarTangle (cableRow (3 / 2) c) (petalRow ![e]) (-2) (-(4 / 5))
      (T₁ e c Q) Q (k₁ e c Q))
    (hT₁t : ∀ e c Q, ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack c 0 (lowerSet e c (T₁ e c Q)) succ γ)
    (hT₁c : ∀ e c Q, ∀ z ∈ lowerSet e c (T₁ e c Q),
      z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2)
    (hT₂ : ∀ e c R, IsPlanarTangle (petalRow ![e]) (cableRow (3 / 2) c) (netHeight 1 + 4 / 5) 9
      (T₂ e c R) R (k₂ e c R))
    (hT₂t : ∀ e c R, ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack 0 c (upperSet e c (T₂ e c R)) succ γ)
    (hT₂c : ∀ e c R, ∀ z ∈ upperSet e c (T₂ e c R), 11 / 2 < z.2)
    {N M : ∀ c, PlanarMatching c c → ℕ}
    {bW : ∀ c v, Fin (N c v) → ℝ × ℝ → ℝ × ℝ} {aW : ∀ c v, Fin (M c v) → ℝ × ℝ → ℝ × ℝ}
    (hW' : ∀ c, Even c → ∀ v : PlanarMatching c c, ∀ w ∈ W c v, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1)
    (hW : ∀ c, Even c → ∀ v : PlanarMatching c c,
      IsFlatPicture c c (stickSet c (W c v)) (bW c v) (aW c v))
    {σ : ℕ → Finset ℝ}
    (hσ : ∀ i ≤ (sectorPolynomial A m).natDegree, (σ i).card = i ∧ ∀ t ∈ σ i, |t| < 3 / 4) :
    ∃ (θ : Fin P.count → ℝ → ℝ) (κ : ℝ), (∀ i, IsPictureLevels (θ i) κ) ∧
      (∀ i, ∀ v ∈ Icc (-22 : ℝ) 22, θ i v = τ i v) ∧
    ∃ (TD : ∀ x : LoopColouring m P.count,
        (∀ i, PlanarMatching (petalSize ![(x.1 i : ℕ)]) (x.2.1 i : ℕ) ×
          Fin ((sectorPolynomial A m).natDegree + 1)) → Set D.toBordismB.carrier)
      (TC : ∀ x : LoopColouring m P.count,
        (∀ i, PlanarMatching (x.2.1 i : ℕ) (petalSize ![(x.1 i : ℕ)])) → Set C.toBordismB.carrier),
    let V : ∀ x : LoopColouring m P.count,
        (∀ i, PlanarMatching (x.2.1 i : ℕ) (x.2.1 i : ℕ)) →
          Set (BordismB.cylinder S.surface).carrier := fun _ v => ⋃ i, pictureChart P (θ i) i ''
        (Skein.bandSet (bW _ (v i)) ∪ Skein.arcSet (aW _ (v i)))
    (∀ x l, (P.withColouring x).IsTangle D.toBordismB.inCollar (TD x l)) ∧
    (∀ x l, (P.withColouring x).IsTangle C.toBordismB.outCollar (TC x l)) ∧
    (∀ x v (F : PointFilling (P.withColouring x)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          WZ j₁ j₂ →
        (P.withColouring x).IsTangle WZ.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' V x v)) ∧
    (∀ x (F : PointFilling (P.withColouring x)) (t : Test (P.withColouring x))
      (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂) (X : ExtendedBordismB F.1.1 t.1.1) (g₁ g₂),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          WZ j₁ j₂ → WZ.IsGluing t.2.1 X g₁ g₂ →
      ∃ (Φ' : Fin P.count → Space → X.toBordismB.toOther.carrier)
        (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
        (L : (∀ i, SectorChoice (m := (x.2.1 i : ℕ)) (n := (x.2.1 i : ℕ)) ![(x.1 i : ℕ)]
            ![(x.1 i : ℕ)] (sectorPolynomial A m) ⊕
          PlanarMatching (x.2.1 i : ℕ) (x.2.1 i : ℕ)) →
            Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
        (∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
          (Φ' i)) ∧
        (Pairwise fun i j => Disjoint (range (Φ' i)) (range (Φ' j))) ∧
        (∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ' i))) ∧
        (∀ ς, (L ς).support = O ∪ ⋃ i, Sum.elim
          (sectorChoiceSet (Canon.collarModel 2)
            (fun i => B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)]) (Φ := Φ')
            (x := fun i => cableRow (3 / 2) (x.2.1 i : ℕ))
            (x' := fun i => cableRow (3 / 2) (x.2.1 i : ℕ))
            (fun i => T₁ (x.1 i : ℕ) (x.2.1 i : ℕ)) (fun i => T₂ (x.1 i : ℕ) (x.2.1 i : ℕ)) σ i)
          (fun v => flatLinkSet (Canon.collarModel 2) (Φ' i) (cableRow (3 / 2) (x.2.1 i : ℕ))
            (cableRow (3 / 2) (x.2.1 i : ℕ)) (W (x.2.1 i : ℕ) v)) (ς i)) ∧
        (∀ l l', IsSwept X (L fun i => .inl ((l' i, (l i).1), (l i).2))
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD x l ∪ i₂ '' TC x l')) ∪ g₂ '' t.2.2.1)) ∧
        ∀ v, IsSwept X (L fun i => .inr (v i))
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V x v) ∪ g₂ '' t.2.2.1)) ∧
    ∀ x y, x ≠ y → ∀ (F : PointFilling (P.withColouring x))
      (t : Test (P.withColouring y)) (WZ : ExtendedBordismB F.1.1 S) (j₁ j₂)
      (X : ExtendedBordismB F.1.1 t.1.1) (g₁ g₂),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
          WZ j₁ j₂ → WZ.IsGluing t.2.1 X g₁ g₂ →
      ∃ (Φ' : Fin P.count → Space → X.toBordismB.toOther.carrier)
        (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
        (L : (∀ i, SectorChoice (m := (y.2.1 i : ℕ)) (n := (x.2.1 i : ℕ)) ![(y.1 i : ℕ)]
            ![(x.1 i : ℕ)] (sectorPolynomial A m)) →
            Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
        (∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
          (Φ' i)) ∧
        (Pairwise fun i j => Disjoint (range (Φ' i)) (range (Φ' j))) ∧
        (∀ i, Disjoint (TotalSpace.proj '' O) (range (Φ' i))) ∧
        (∀ ς, (L ς).support = O ∪ ⋃ i,
          sectorChoiceSet (Canon.collarModel 2)
            (fun i => B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)]) (Φ := Φ')
            (x := fun i => cableRow (3 / 2) (y.2.1 i : ℕ))
            (x' := fun i => cableRow (3 / 2) (x.2.1 i : ℕ))
            (fun i => T₁ (y.1 i : ℕ) (y.2.1 i : ℕ)) (fun i => T₂ (x.1 i : ℕ) (x.2.1 i : ℕ)) σ i
            (ς i)) ∧
        ∀ l l', IsSwept X (L fun i => ((l' i, (l i).1), (l i).2))
          (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (i₁ '' TD x l ∪ i₂ '' TC y l')) ∪ g₂ '' t.2.2.1) := by
  classical
  obtain ⟨θ, hθ, hθτ, hflat, hpt⟩ := exists_pictureLevels P hΦ hτ hline hpoint
  have hΦd' : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)) := fun i j hij =>
    (hΦd hij).mono subset_closure subset_closure
  have hΦI' : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (Φ i p) := fun i p =>
    isInteriorPoint_of_level (hΦI i (subset_closure (mem_range_self p)))
  obtain ⟨h, Γ, hh, hm, hb, hΓ, hΓ1, hΓ0, hΓv⟩ := exists_windowSqueeze
  have hrange : range h ⊆ Ioo (-24 : ℝ) 24 := range_subset_iff.2 fun v => by
    obtain ⟨l, u⟩ := abs_lt.1 (hb v)
    exact ⟨by linarith, by linarith⟩
  -- the chart of the box
  let Be : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) 0 0 := B ![0] ![0] 0
  have hBe : Be.chart = G := hB _ _ _
  have hY : netHeight 1 = 7 := by norm_num [netHeight]
  have hc : petalCentre (0 : Fin 1) = 3 := by simp [petalCentre]
  have hG : ContDiff ℝ ∞ G := hBe ▸ Be.contDiff
  have hGm : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → (G q).1 ∈ Ioo (1 : ℝ) 3 ∧ (G q).2 ∈ Ioo (-1 : ℝ) 8 :=
    fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hBe ▸ Be.chart_mem q hq
    rw [hc] at h1 h2
    rw [hY] at h4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hGw : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → |(G q).1| ≤ 10 ∧ |(G q).2| ≤ 10 := fun q hq => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hGm q hq
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hG22 : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → (G q).2 ∈ Ioo (-22 : ℝ) 22 := fun q hq =>
    ⟨by linarith [(hGm q hq).2.1], by linarith [(hGm q hq).2.2]⟩
  have hGb : ∀ q : ℝ × ℝ, 1 / 2 ≤ |q.1| → |q.1| ≤ 1 →
      ((G q).1 - 3) ^ 2 + (G q).2 ^ 2 < 1 ∨ 11 / 2 ≤ (G q).2 := fun q h1 h2 => by
    have := hBe ▸ Be.clear_of_body q h1 h2
    rw [hc, hY] at this
    exact this.imp id fun h => by linarith
  set tube : Set (ℝ × ℝ) := G '' {q | |q.1| = 3 / 4 ∧ |q.2| ≤ 4 / 5} with htube
  have htc : IsClosed tube := by
    refine ((Metric.isCompact_of_isClosed_isBounded ?_ ?_).image hG.continuous).isClosed
    · exact (isClosed_eq continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun q hq => ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      exact ⟨hq.1.le.trans (by norm_num), hq.2.trans (by norm_num)⟩
  have htube2 : ∀ z ∈ tube, z.2 < 8 ∧ (z.2 < 3 / 2 → (z.1 - 3) ^ 2 + z.2 ^ 2 < 1) := by
    rintro _ ⟨q, ⟨h1, -⟩, rfl⟩
    have h2 : |q.1| ≤ 1 := by rw [h1]; norm_num
    exact ⟨(hGm q h2).2.2, fun hlow => (hGb q (by rw [h1]; norm_num) h2).resolve_right
      (by linarith)⟩
  -- the pictures below and above
  have hlowP : ∀ e c Q, ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture c 0 (lowerSet e c (T₁ e c Q)) b a ∧ Skein.bandSet b ∪ Skein.arcSet a ⊆
        {z | z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2} := fun e c Q => by
    obtain ⟨ι, _, succ, γ, hγ⟩ := hT₁t e c Q
    obtain ⟨N, M, b, a, hp, hsub⟩ := hγ.exists_isFlatPicture
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (((continuous_fst.sub continuous_const).pow 2).add
          (continuous_snd.pow 2)))) (hT₁c e c Q)
    refine ⟨N, M, b, a, hp, fun z hz => ?_⟩
    rcases hsub hz with (hz | ⟨hz, -⟩) | ⟨-, r, -⟩
    · exact hz
    · exact ⟨by linarith [hz.2], by nlinarith [hz.2, sq_nonneg (z.1 - 3)]⟩
    · exact r.elim0
  choose NL ML bL aL hpL hsL using hlowP
  have hupP : ∀ e c R, ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture 0 c (upperSet e c (T₂ e c R)) b a ∧ Skein.bandSet b ∪ Skein.arcSet a ⊆
        {z | 11 / 2 < z.2} \ tube := fun e c R => by
    obtain ⟨ι, _, succ, γ, hγ⟩ := hT₂t e c R
    have hdis : Disjoint (upperSet e c (T₂ e c R)) tube := by
      have := disjoint_lowerSet_upperSet_cylinder (B ![e] ![e]) (hT₁ e c R.reflect) (hT₂ e c R)
      rw [hB] at this
      exact this.mono_left subset_union_right
    obtain ⟨N, M, b, a, hp, hsub⟩ := hγ.exists_isFlatPicture
      ((isOpen_lt continuous_const continuous_snd).inter htc.isOpen_compl)
      (U := {z | 11 / 2 < z.2} ∩ tubeᶜ) fun z hz => ⟨hT₂c e c R z hz, hdis.notMem_of_mem_left hz⟩
    refine ⟨N, M, b, a, hp, fun z hz => ?_⟩
    rcases hsub hz with (hz | ⟨-, r, -⟩) | ⟨hz, -⟩
    · exact hz
    · exact r.elim0
    · exact ⟨show 11 / 2 < z.2 by linarith [hz.1],
        fun ht => by linarith [hz.1, (htube2 z ht).1]⟩
  choose NU MU bU aU hpU hsU using hupP
  have hpair : ∀ e c e' c' (Q : PlanarMatching c (petalSize ![e]))
      (R : PlanarMatching (petalSize ![e']) c'),
      ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
        IsFlatPicture c c' (lowerSet e c (T₁ e c Q) ∪ upperSet e' c' (T₂ e' c' R)) b a ∧
          Skein.bandSet b ∪ Skein.arcSet a = Skein.bandSet (bL e c Q) ∪ Skein.arcSet (aL e c Q) ∪
            (Skein.bandSet (bU e' c' R) ∪ Skein.arcSet (aU e' c' R)) := fun e c e' c' Q R =>
    (hpL e c Q).exists_union (hpU e' c' R) (disjoint_left.2 fun z hl hu => by
      have h1 := (hsL _ _ _ hl).1
      have h2 : 11 / 2 < z.2 := (hsU _ _ _ hu).1
      linarith)
  choose NP MP bP aP hpP hsP using hpair
  have hclearP : ∀ e c e' c' Q R,
      Disjoint (Skein.bandSet (bP e c e' c' Q R) ∪ Skein.arcSet (aP e c e' c' Q R)) tube := by
    intro e c e' c' Q R
    rw [hsP, disjoint_left]
    rintro z (hz | hz) ht
    · linarith [(hsL _ _ _ hz).2, (htube2 z ht).2 (hsL _ _ _ hz).1]
    · exact (hsU _ _ _ hz).2 ht
  -- the bands of meridians
  have hmerB := fun s : {s : Fin P.count → Finset ℝ // ∀ i, ∀ t ∈ s i, |t| < 3 / 4} =>
    exists_meridianBands hΦ hΦd' hΦI' hG (hBe ▸ Be.injective) (hBe ▸ Be.det_pos) s.1 s.2
  choose k₀ b₀ W₀ hb₀ hi₀ hsub₀ hW₀ hcore₀ using hmerB
  have hsub₀' : ∀ s, Skein.bandSet (b₀ s) ⊆ ⋃ i, Φ i ''
      (slabMap G '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}) := fun s =>
    (hsub₀ s).trans (iUnion_mono fun i => iUnion_subset fun _ => subset_rfl)
  have hσ' : ∀ l : Fin ((sectorPolynomial A m).natDegree + 1), ∀ t ∈ σ l, |t| < 3 / 4 :=
    fun l => (hσ _ (Nat.lt_succ_iff.1 l.2)).2
  have hpar : ∀ (x : LoopColouring m P.count) i, Even (x.2.1 i : ℕ) := fun x i => (x.2.2 i).1
  -- the tangles
  let levelsD : ∀ x : LoopColouring m P.count,
      (∀ i, PlanarMatching (petalSize ![(x.1 i : ℕ)]) (x.2.1 i : ℕ) ×
        Fin ((sectorPolynomial A m).natDegree + 1)) →
      {s : Fin P.count → Finset ℝ // ∀ i, ∀ t ∈ s i, |t| < 3 / 4} := fun _ l =>
    ⟨fun i => σ (l i).2, fun i => hσ' _⟩
  have hD := fun (x : LoopColouring m P.count) (l : ∀ i, PlanarMatching (petalSize ![(x.1 i : ℕ)])
      (x.2.1 i : ℕ) × Fin ((sectorPolynomial A m).natDegree + 1)) =>
    isTangle_upperPictures P hDC hθ hθτ hpt hDside
      (fun i s hs z hz => (hstem i s hs z hz).1) hG22 hGb (hb₀ (levelsD x l))
      (hi₀ (levelsD x l)) (hsub₀' _) (fun i => (x.2.1 i : ℕ))
      (fun i => hpU _ _ (l i).1) (fun i => hsU _ _ (l i).1)
  have hC := fun (x : LoopColouring m P.count)
      (l : ∀ i, PlanarMatching (x.2.1 i : ℕ) (petalSize ![(x.1 i : ℕ)])) =>
    isTangle_lowerPictures P hDC hθ hθτ hflat hd hCside
      (fun i s hs z hz => (hstem i s hs z hz).2) (fun i => (x.2.1 i : ℕ))
      (fun i => hpL _ _ (l i)) (fun i => hsL _ _ (l i))
  refine ⟨θ, 1, hθ, hθτ,
    fun x l => i₁ ⁻¹' (Skein.bandSet (b₀ (levelsD x l)) ∪ ⋃ i, pictureChart P (θ i) i ''
      (Skein.bandSet (bU _ _ (l i).1) ∪ Skein.arcSet (aU _ _ (l i).1))),
    fun x l => i₂ ⁻¹' ⋃ i, pictureChart P (θ i) i ''
      (Skein.bandSet (bL _ _ (l i)) ∪ Skein.arcSet (aL _ _ (l i))),
    fun x l => (hD x l).1, fun x l => (hC x l).1,
    fun x v F WZ j₁ j₂ hj => isTangle_union_pictures P hθ (fun i => (x.2.1 i : ℕ))
      (fun i => (x.2.1 i : ℕ)) (fun i => hW _ (hpar x i) (v i)) F WZ hj,
    fun x F t WZ j₁ j₂ X g₁ g₂ hj hg => ?_, fun x y _ F t WZ j₁ j₂ X g₁ g₂ hj hg => ?_⟩
  · -- one colouring: lollipops or sticks
    let γ : Fin P.count → Type := fun i =>
      SectorChoice (m := (x.2.1 i : ℕ)) (n := (x.2.1 i : ℕ)) ![(x.1 i : ℕ)] ![(x.1 i : ℕ)]
        (sectorPolynomial A m) ⊕ PlanarMatching (x.2.1 i : ℕ) (x.2.1 i : ℕ)
    let Z : ∀ i, γ i → Set (ℝ × ℝ) := fun i => Sum.elim
      (fun z => sectorSet (B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)]) (T₁ _ _ z.1.1) (T₂ _ _ z.1.2) ∪
        stripTails (stripRow (cableRow (3 / 2) (x.2.1 i : ℕ)))
          (stripRow (cableRow (3 / 2) (x.2.1 i : ℕ))))
      fun v => W _ v ∪ stripTails (stripRow (cableRow (3 / 2) (x.2.1 i : ℕ)))
          (stripRow (cableRow (3 / 2) (x.2.1 i : ℕ)))
    let R : ∀ i, γ i → Set (ℝ × ℝ) := fun i => Sum.elim
      (fun _ => {p | (∃ r, p.1 = (B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)] 0).row r) ∧ |p.2| < 1})
      fun _ => ∅
    let lev : ∀ i, γ i → Finset ℝ := fun i => Sum.elim (fun z => σ z.2) fun _ => ∅
    let S₀ : ∀ i, γ i → Set (ℝ × ℝ) := fun i => Sum.elim
      (fun z => lowerSet (x.1 i : ℕ) (x.2.1 i : ℕ) (T₁ _ _ z.1.1) ∪
        upperSet (x.1 i : ℕ) (x.2.1 i : ℕ) (T₂ _ _ z.1.2))
      fun v => stickSet (x.2.1 i : ℕ) (W _ v)
    let pic : ∀ i, γ i → Set (ℝ × ℝ) := fun i => Sum.elim
      (fun z => Skein.bandSet (bL _ _ z.1.1) ∪ Skein.arcSet (aL _ _ z.1.1) ∪
        (Skein.bandSet (bU _ _ z.1.2) ∪ Skein.arcSet (aU _ _ z.1.2)))
      fun v => Skein.bandSet (bW _ v) ∪ Skein.arcSet (aW _ v)
    have hγ : ∀ i (z : γ i), ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ)
        (a : Fin M → ℝ × ℝ → ℝ × ℝ),
        IsFlatPicture (x.2.1 i : ℕ) (x.2.1 i : ℕ) (S₀ i z) b a ∧
          Skein.bandSet b ∪ Skein.arcSet a = pic i z := by
      rintro i (z | v)
      · exact ⟨_, _, _, _, hpP _ _ _ _ z.1.1 z.1.2, hsP _ _ _ _ _ _⟩
      · exact ⟨_, _, _, _, hW _ (hpar x i) v, rfl⟩
    choose Nγ Mγ bγ aγ hpγ hsγ using hγ
    have hlev : ∀ i z, ∀ t ∈ lev i z, |t| < 3 / 4 := by
      rintro i (z | v) t ht
      · exact hσ' _ t ht
      · simp [lev] at ht
    obtain ⟨Φ', O, L, h1, h2, h3, h4, h5⟩ := exists_sectorLinks P hθ hΦ hΦd' hΦI' hθτ hflat hpt
      hh hb hΓ hΓ1 hΓ0 hΓv hG hGw (fun i => (x.2.1 i : ℕ)) (fun i => (x.2.1 i : ℕ)) F t WZ hj hg
      hpγ (Z := Z) (R := R)
      (fun i z => by
        rcases z with z | v
        · exact edge_sector (hT₁t _ _ z.1.1) (hT₁c _ _ z.1.1) (hT₂t _ _ z.1.2) (hT₂c _ _ z.1.2)
        · exact edge_stick (hW' _ (hpar x i) v))
      (fun i z => by
        rcases z with z | v
        · have := (inter_levels_lowerSet_upperSet (B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)]) (hT₁ _ _ z.1.1)
            (abs_sub_lt_two_lowerSet (hT₁t _ _ z.1.1)) (hT₂ _ _ z.1.2)
            (abs_sub_lt_two_upperSet (hT₂t _ _ z.1.2)) hh hm hrange).1
          rwa [hB] at this
        · simpa [Z, R, S₀] using (inter_levels_stickSet (hW' _ (hpar x i) v) hh hm hrange).1)
      (fun i z => by
        rcases z with z | v
        · exact fun q hq => abs_le_of_row (B := B _ _ 0) hq.1
        · exact fun q hq => hq.elim)
      (fun i z => by
        rcases z with z | v
        · exact (inter_levels_lowerSet_upperSet (B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)]) (hT₁ _ _ z.1.1)
            (abs_sub_lt_two_lowerSet (hT₁t _ _ z.1.1)) (hT₂ _ _ z.1.2)
            (abs_sub_lt_two_upperSet (hT₂t _ _ z.1.2)) hh hm hrange).2
        · exact (inter_levels_stickSet (hW' _ (hpar x i) v) hh hm hrange).2)
      (s := lev) hlev (k := fun ς => k₀ ⟨fun i => lev i (ς i), fun i => hlev i _⟩)
      (fun ς => hb₀ _) (fun ς => hi₀ _) (fun ς => hW₀ _) (fun ς => hcore₀ _)
      (fun ς i => by
        rcases hz : ς i with z | v
        · refine disjoint_meridianBands_pictures P hθ hθτ hpt hG22 (hsub₀' _)
            (hpγ i _).subset_window ?_
          rw [hsγ]
          show Disjoint (_ ∪ _ ∪ (_ ∪ _)) _
          rw [← hsP]
          exact hclearP _ _ _ _ _ _
        · refine disjoint_pictures_of_noLevels P hpt (hsub₀ _) ?_ (hpγ i _).subset_window
          simp [lev, hz])
    refine ⟨Φ', O, L, h1, h2, h3, fun ς => ?_, fun l l' => ?_, fun v => ?_⟩
    · rw [h4 ς]
      refine congrArg (O ∪ ·) (iUnion_congr fun i => ?_)
      rcases ς i with z | v
      · simp only [Z, R, lev, Sum.elim_inl, sectorChoiceSet, sectorLinkSet, hB,
          Canon.BHMVPlanar.inBox_loopedRow
            (fun r => ((B ![(x.1 i : ℕ)] ![(x.1 i : ℕ)] 0).abs_row_lt r).trans (by norm_num))
            fun t ht => (hσ' z.2 t ht).trans (by norm_num)]
      · simp [Z, R, lev, flatLinkSet, planarLift]
    · refine cast (congrArg (IsSwept X _) ?_) (h5 fun i => .inl ((l' i, (l i).1), (l i).2))
      refine congrArg (fun U => g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' U) ∪ g₂ '' t.2.2.1)
        (Eq.trans ?_ (congrArg₂ (· ∪ ·) (hD x l).2 (hC x l').2).symm)
      simp only [hsγ, pic, lev, levelsD, Sum.elim_inl, image_union, iUnion_union_distrib]
      ac_rfl
    · refine cast (congrArg (IsSwept X _) ?_) (h5 fun i => .inr (v i))
      have h0 : ∀ s, (∀ i, ¬(s.1 i).Nonempty) → Skein.bandSet (b₀ s) = ∅ := fun s hs =>
        subset_empty_iff.1 ((hsub₀ s).trans (iUnion_subset fun i => iUnion_subset fun hn =>
          absurd hn (hs i)))
      rw [h0 _ fun i => Finset.not_nonempty_empty]
      simp only [hsγ, pic, Sum.elim_inr, empty_union]
      rfl
  · -- two colourings: lollipops
    let γ : Fin P.count → Type := fun i =>
      SectorChoice (m := (y.2.1 i : ℕ)) (n := (x.2.1 i : ℕ)) ![(y.1 i : ℕ)] ![(x.1 i : ℕ)]
        (sectorPolynomial A m)
    obtain ⟨Φ', O, L, h1, h2, h3, h4, h5⟩ := exists_sectorLinks P hθ hΦ hΦd' hΦI' hθτ hflat hpt
      hh hb hΓ hΓ1 hΓ0 hΓv hG hGw (fun i => (y.2.1 i : ℕ)) (fun i => (x.2.1 i : ℕ)) F t WZ hj hg
      (γ := γ) (fun i z => hpP _ _ _ _ z.1.1 z.1.2)
      (Z := fun i z => sectorSet (B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)]) (T₁ _ _ z.1.1)
        (T₂ _ _ z.1.2) ∪ stripTails (stripRow (cableRow (3 / 2) (y.2.1 i : ℕ)))
          (stripRow (cableRow (3 / 2) (x.2.1 i : ℕ))))
      (R := fun i _ => {p | (∃ r, p.1 = (B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)] 0).row r) ∧ |p.2| < 1})
      (fun i z => edge_sector (hT₁t _ _ z.1.1) (hT₁c _ _ z.1.1) (hT₂t _ _ z.1.2) (hT₂c _ _ z.1.2))
      (fun i z => by
        have := (inter_levels_lowerSet_upperSet (B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)]) (hT₁ _ _ z.1.1)
          (abs_sub_lt_two_lowerSet (hT₁t _ _ z.1.1)) (hT₂ _ _ z.1.2)
          (abs_sub_lt_two_upperSet (hT₂t _ _ z.1.2)) hh hm hrange).1
        rwa [hB] at this)
      (fun i z q hq => abs_le_of_row (B := B _ _ 0) hq.1)
      (fun i z => (inter_levels_lowerSet_upperSet (B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)]) (hT₁ _ _ z.1.1)
        (abs_sub_lt_two_lowerSet (hT₁t _ _ z.1.1)) (hT₂ _ _ z.1.2)
        (abs_sub_lt_two_upperSet (hT₂t _ _ z.1.2)) hh hm hrange).2)
      (s := fun i z => σ z.2) (fun i z => hσ' _)
      (k := fun ς => k₀ ⟨fun i => σ (ς i).2, fun i => hσ' _⟩)
      (fun ς => hb₀ _) (fun ς => hi₀ _) (fun ς => hW₀ _) (fun ς => hcore₀ _)
      (fun ς i => disjoint_meridianBands_pictures P hθ hθτ hpt hG22 (hsub₀' _)
        (hpP _ _ _ _ _ _).subset_window (hclearP _ _ _ _ _ _))
    refine ⟨Φ', O, L, h1, h2, h3, fun ς => ?_, fun l l' => ?_⟩
    · rw [h4 ς]
      refine congrArg (O ∪ ·) (iUnion_congr fun i => ?_)
      simp only [sectorChoiceSet, sectorLinkSet, hB,
        Canon.BHMVPlanar.inBox_loopedRow
            (fun r => ((B ![(y.1 i : ℕ)] ![(x.1 i : ℕ)] 0).abs_row_lt r).trans (by norm_num))
            fun t ht => (hσ' (ς i).2 t ht).trans (by norm_num)]
    · refine cast (congrArg (IsSwept X _) ?_) (h5 fun i => ((l' i, (l i).1), (l i).2))
      refine congrArg (fun U => g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' U) ∪ g₂ '' t.2.2.1)
        (Eq.trans ?_ (congrArg₂ (· ∪ ·) (hD x l).2 (hC y l').2).symm)
      simp only [hsP, levelsD, image_union, iUnion_union_distrib]
      ac_rfl

end WRT.PointFilling

end
