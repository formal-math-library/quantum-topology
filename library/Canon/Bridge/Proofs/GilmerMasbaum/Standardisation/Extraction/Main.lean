/-
A lollipop tree drawn in the plane as an unnested planar spine.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Band
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.DiscSide
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Fills
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Plane
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Vertex
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Widen
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Normalise
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.StripGraph.Cells
import Canon.Lemmas.WRT.LollipopShape

/-!
# Drawing a lollipop tree

The surface of a lollipop tree is carried by an orientation preserving embedding onto the plane
less `g` points, so that the tree becomes an unnested planar spine: the square of a vertex lies
in its disc and a band follows its strip, the strip exact in a given part of its width.  At a
vertex away from the loops a given half edge is in the slot `0`.

## Main results

* `Standardisation.Extraction.exists_planarSpine`: the drawing.
-/

noncomputable section

open Set Filter Function Complex
open scoped Topology ContDiff Manifold

namespace Standardisation.Extraction

/-- The other direction of a band. -/
def flipEnd (b : Bool) (z : ℂ) : ℂ := if b then 1 - z else z

/-- An arm at the end of a band is the arm at its beginning read backwards. -/
theorem arm_eq_flipEnd (k : Fin 3) (b : Bool) (z : ℂ) : arm k b z = arm k false (flipEnd b z) := by
  cases b
  · rfl
  · apply Complex.ext <;> simp [arm, flipEnd]

/-- Reading a band backwards twice. -/
theorem flipEnd_flipEnd (b : Bool) (z : ℂ) : flipEnd b (flipEnd b z) = z := by
  cases b <;> simp [flipEnd]

/-- Reading a band backwards commutes with a change of width. -/
theorem flipEnd_scale (b : Bool) (ε : ℝ) (z : ℂ) :
    flipEnd b ⟨(flipEnd b z).re, ε * (flipEnd b z).im⟩ = ⟨z.re, ε * z.im⟩ := by
  cases b <;> apply Complex.ext <;> simp [flipEnd]

/-- Reading a band backwards is smooth. -/
theorem contDiff_flipEnd (b : Bool) : ContDiff ℝ ∞ (flipEnd b) := by
  cases b
  · simpa [show flipEnd false = id from rfl] using contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- Reading a band backwards keeps the orientation. -/
theorem det_fderiv_flipEnd (b : Bool) (z : ℂ) : (fderiv ℝ (flipEnd b) z).det = 1 := by
  cases b
  · rw [show flipEnd false = id from rfl, fderiv_id]
    simp [ContinuousLinearMap.det]
  · rw [show flipEnd true = fun z => 1 - z from rfl, fderiv_const_sub, fderiv_fun_id,
      Canon.det_clm_complex]
    simp

/-- A short box at an end is in the long box. -/
theorem flipEnd_mem_longBox {δ ρ : ℝ} (hδ : δ ≤ 1 / 2) (b : Bool) {z : ℂ} (hz : z ∈ box δ ρ) :
    flipEnd b z ∈ longBox δ ρ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  cases b
  · exact ⟨⟨h1, by show z.re < 1 + δ; linarith⟩, h3, h4⟩
  · exact ⟨⟨by simp [flipEnd]; linarith, by simp [flipEnd]; linarith⟩,
      by simp [flipEnd]; linarith, by simp [flipEnd]; linarith⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A vertex has one loop at most. -/
theorem eq_of_leaf_eq {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
    (hloop : WRT.IsClosedLollipopShape G loop) {i i' : Fin g}
    (h : G.ends (loop i) false = G.ends (loop i') false) : i = i' := by
  by_contra hne
  have h2 : ∀ i, G.ends (loop i) true = G.ends (loop i) false := fun i =>
    ((hloop.2.1 _).2 ⟨i, rfl⟩).symm
  have hv := G.valence_le (G.ends (loop i) false)
  have hsub : ({(loop i, false), (loop i, true), (loop i', false), (loop i', true)} :
      Finset (Fin nE × Bool)) ⊆
      Finset.univ.filter fun x => G.ends x.1 x.2 = G.ends (loop i) false := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h2, h]
  have hne' : loop i ≠ loop i' := fun e => hne (hloop.1 e)
  have hcard : ({(loop i, false), (loop i, true), (loop i', false), (loop i', true)} :
      Finset (Fin nE × Bool)).card = 4 := by
    simp [Finset.card_insert_of_notMem, hne']
  linarith [Finset.card_le_card hsub]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Indices of the half edges at each vertex and one index off the loops, the one of the given
half edge away from the loops. -/
theorem exists_indices (G : Skein.StripGraph F nV nE) {loop : Fin g → Fin nE}
    (hloop : WRT.IsClosedLollipopShape G loop) (root : Fin nV → Fin nE × Bool)
    (hroot : ∀ v, (∀ i, G.ends (loop i) false ≠ v) → root v ∈ G.halfEdges v) :
    ∃ (idx : ∀ v, {h : Fin nE × Bool // G.ends h.1 h.2 = v} ↪ Fin 3) (k : Fin nV → Fin 3),
      (∀ i b, ∀ hv, idx (G.ends (loop i) b) ⟨(loop i, b), hv⟩ ≠ k (G.ends (loop i) b)) ∧
      ∀ v, (∀ i, G.ends (loop i) false ≠ v) → ∀ hv, idx v ⟨root v, hv⟩ = k v := by
  classical
  have hidx : ∀ v, Nonempty ({h : Fin nE × Bool // G.ends h.1 h.2 = v} ↪ Fin 3) := fun v =>
    Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_subtype]
      exact G.valence_le v)
  set idx := fun v => (hidx v).some
  have hk : ∀ v, ∃ k : Fin 3,
      (∀ i b, ∀ hv : G.ends (loop i) b = v, idx v ⟨(loop i, b), hv⟩ ≠ k) ∧
      ((∀ i, G.ends (loop i) false ≠ v) → ∀ hv, idx v ⟨root v, hv⟩ = k) := fun v => by
    have h2 : ∀ i, G.ends (loop i) true = G.ends (loop i) false := fun i =>
      ((hloop.2.1 _).2 ⟨i, rfl⟩).symm
    by_cases hleaf : ∃ i, G.ends (loop i) false = v
    · obtain ⟨i, hi⟩ := hleaf
      have hi' : G.ends (loop i) true = v := (h2 i).trans hi
      obtain ⟨k, hk⟩ : ∃ k : Fin 3,
          k ∉ ({idx v ⟨(loop i, false), hi⟩, idx v ⟨(loop i, true), hi'⟩} : Finset (Fin 3)) := by
        by_contra hcon
        rw [not_exists] at hcon
        have h3 := Finset.card_le_card (fun k _ => not_not.1 (hcon k) :
          (Finset.univ : Finset (Fin 3)) ⊆ _)
        simp at h3
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine ⟨k, fun i' b hv => ?_, fun hno => absurd hi (hno i)⟩
      obtain rfl : i' = i := eq_of_leaf_eq hloop (by
        cases b
        · exact hv.trans hi.symm
        · exact ((h2 i').symm.trans hv).trans hi.symm)
      cases b
      · exact Ne.symm hk.1
      · exact Ne.symm hk.2
    · have hno : ∀ i, G.ends (loop i) false ≠ v := fun i hi => hleaf ⟨i, hi⟩
      have hm : G.ends (root v).1 (root v).2 = v := (Finset.mem_filter.1 (hroot v hno)).2
      refine ⟨idx v ⟨root v, hm⟩, fun i b hv => absurd ?_ hleaf, fun _ _ => rfl⟩
      cases b
      · exact ⟨i, hv⟩
      · exact ⟨i, (h2 i).symm.trans hv⟩
  choose k hk1 hk2 using hk
  exact ⟨idx, k, fun i b hv => hk1 _ i b hv, hk2⟩

/-- **Drawing a lollipop tree.**  The surface of a lollipop tree is carried by an orientation
preserving embedding onto the plane less `g` points so that the tree is an unnested planar
spine, squares in discs and bands along the strips, exact for `|s| ≤ r`. -/
theorem exists_planarSpine (G : Skein.StripGraph F nV nE) {loop : Fin g → Fin nE}
    (hG : WRT.IsClosedLollipopTree G loop) (o : Manifold.Orientation (𝓡 2) F)
    (root : Fin nV → Fin nE × Bool)
    (hroot : ∀ v, (∀ i, G.ends (loop i) false ≠ v) → root v ∈ G.halfEdges v) {r : ℝ}
    (hr : r < 1) :
    ∃ (S : PlanarSpine nV nE g) (e : F → ℂ) (sgn : Fin nE → ℝ) (σ : ℝ → ℝ),
      S.ends = G.ends ∧ S.loop = loop ∧ S.IsUnnested ∧ S.IsTree ∧ Injective S.puncture ∧
      Injective e ∧ IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧ range e = (range S.puncture)ᶜ ∧
      o.Preserves PlanarDomain.planeOrientation e ∧
      (∀ v, S.chart v '' stdSquare ⊆ e '' G.disc v) ∧
      (∀ v, (∀ i, G.ends (loop i) false ≠ v) → S.slot (root v).1 (root v).2 = 0) ∧
      (∀ j, sgn j = 1 ∨ sgn j = -1) ∧ ContDiff ℝ ∞ σ ∧ (∀ s, 0 < deriv σ s) ∧
      (∀ s, |s| ≤ r → σ s = s) ∧ MapsTo σ (Icc (-2) 2) (Ioo (-1) 1) ∧
      ∀ j, ∀ z ∈ bandRect, S.band j z = e (G.strip j (z.re, sgn j * σ z.im)) := by
  classical
  obtain ⟨hF, hret, hloop⟩ := hG
  obtain ⟨P, e, hP, heinj, herange, he, heo⟩ := exists_planar_embedding hF o
  choose sgn E O hsgn hO hcore hE hEi hEd hEmaps hEval using fun j => exists_band_coordinate
    (G.contMDiffOn_strip j) (G.mfderivWithin_strip_injective j)
    (fun q hq q' hq' h => (G.strip_injective j j q hq q' hq' h).2) he heinj
  -- the widths
  obtain ⟨r', hr'd⟩ : ∃ r', r' = max r (1 / 2) := ⟨_, rfl⟩
  have hr' : r ≤ r' ∧ 1 / 2 ≤ r' ∧ r' < 1 :=
    hr'd ▸ ⟨le_max_left _ _, le_max_right _ _, max_lt hr (by norm_num)⟩
  obtain ⟨ρ', hρ'd⟩ : ∃ ρ', ρ' = (1 + 2 * r') / 3 := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = (2 + r') / 3 := ⟨_, rfl⟩
  have hρρ : r' < ρ' ∧ ρ' < ρ ∧ ρ < 1 :=
    ⟨by linarith [hr'.2.2], by linarith [hr'.2.2], by linarith [hr'.2.2]⟩
  obtain ⟨δ, hδ, hδh, hbox, hdisj, hφ⟩ := exists_collars G he heinj sgn hsgn E O hO hcore
    (fun j => (hE j).continuousOn) hEi hEval (ρ := ρ) ⟨by linarith, hρρ.2.2⟩
  choose φ hφc hφi hφd hφK hφside using hφ
  have hlong : ∀ j, longBox δ ρ ⊆ O j := hbox
  -- the half edges
  set H : Fin nE × Bool → ℂ → ℂ := fun h z => E h.1 (flipEnd h.2 z)
  have hflip : ∀ (h : Fin nE × Bool), ∀ z ∈ box δ ρ, flipEnd h.2 z ∈ longBox δ ρ :=
    fun h z hz => flipEnd_mem_longBox hδh.le h.2 hz
  have hHdisj : ∀ h h' : Fin nE × Bool, h ≠ h' →
      Disjoint (H h '' box δ ρ) (H h' '' box δ ρ) := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he'⟩
    rcases eq_or_ne j j' with rfl | hj
    · have h1 := congrArg Complex.re
        (hEi j (hlong j (hflip (j, b') z' hz')) (hlong j (hflip (j, b) z hz)) he')
      obtain ⟨⟨h2, h3⟩, -⟩ := hz
      obtain ⟨⟨h4, h5⟩, -⟩ := hz'
      cases b <;> cases b' <;> first
        | exact hne rfl
        | (simp [flipEnd] at h1; linarith)
    · exact disjoint_left.1 (hdisj j j' hj) ⟨_, hflip (j, b) z hz, rfl⟩
        ⟨_, hflip (j', b') z' hz', he'⟩
  obtain ⟨idx, k, hkloop, hkroot⟩ := exists_indices G hloop root hroot
  have hvertex : ∀ v, ∃ ε₀ > 0, ∃ π₀ : Equiv.Perm (Fin 3), π₀ (k v) = 0 ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ D : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ D z).det) ∧
        D '' stdSquare ⊆ e '' G.disc v ∧
        ∀ h : {h : Fin nE × Bool // G.ends h.1 h.2 = v}, ∀ y ∈ Icc (-2 : ℝ) 2,
          (fun z => D (arm (π₀ (idx v h)) false z)) =ᶠ[𝓝 (⟨0, y⟩ : ℂ)]
            fun z => H h.1 ⟨z.re, ε * z.im⟩ := fun v => by
    refine exists_vertex_chart (hφc v) (hφi v) (hφd v) (hφK v) (idx v) (k v) hδ (by linarith)
      (fun h => (hE _).comp (contDiff_flipEnd _).contDiffOn fun z hz => hlong _ (hflip h.1 z hz))
      (fun h => (hEi _).comp (fun z _ z' _ hh => by
        rw [← flipEnd_flipEnd h.1.2 z, hh, flipEnd_flipEnd]) fun z hz =>
          hlong _ (hflip h.1 z hz))
      (fun h z hz => ?_) (fun h h' hne => hHdisj _ _ fun hh => hne (Subtype.ext hh))
      (fun h z hz => ?_) fun h z hz => ?_
    · have hm := hlong h.1.1 (hflip h.1 z hz)
      rw [show H h.1 = E h.1.1 ∘ flipEnd h.1.2 from rfl,
        ((((hE _).contDiffAt ((hO _).mem_nhds hm)).differentiableAt
          (by simp)).hasFDerivAt.comp z
            ((contDiff_flipEnd _).differentiable (by simp) z).hasFDerivAt).fderiv,
        Canon.det_clm_comp, det_fderiv_flipEnd, mul_one]
      exact hEd _ _ hm
    · obtain ⟨⟨j, b⟩, hv⟩ := h
      exact (hφside v j b hv z hz).1
    · obtain ⟨⟨j, b⟩, hv⟩ := h
      exact (hφside v j b hv z hz).2
  choose ε₀ hε₀ π₀ hπ₀ hD using hvertex
  obtain ⟨ε, hε, hεle, hεsmall⟩ : ∃ ε, 0 < ε ∧ (∀ v, ε ≤ ε₀ v) ∧ ε ≤ 1 / 8 := by
    refine ⟨(insert (1 / 8) (Finset.univ.image ε₀)).min' (Finset.insert_nonempty _ _), ?_,
      fun v => Finset.min'_le _ _ (by simp), Finset.min'_le _ _ (by simp)⟩
    simp only [Finset.lt_min'_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro x (rfl | ⟨v, rfl⟩)
    · norm_num
    · exact hε₀ v
  choose D hDd hDsq hDev using fun v => hD v ε ⟨hε, hεle v⟩
  obtain ⟨st, hst, hstd, hstid, hstr⟩ :=
    exists_stretch (r := r') (ρ := ρ') (ε := ε) (by linarith) hρρ.1 hε
      (by nlinarith [hr'.2.1, hr'.2.2])
  obtain ⟨W, hWd, hWN, hWid⟩ := exists_widen hδ hρρ.2.1 hst hstd hstid
    (fun j => (hE j).mono (hlong j)) (fun j => (hEi j).mono (hlong j))
    (fun j z hz => (hEd j z (hlong j hz)).ne') hdisj
  have hstmono : StrictMono st := strictMono_of_deriv_pos hstd
  have hstρ : ∀ y, |y| < ρ → |st y| < ρ := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    have e1 := hstmono h2
    have e2 := hstmono h1
    rw [hstid ρ fun h => by linarith [h.2, hρρ.2.1]] at e1
    rw [hstid (-ρ) fun h => by linarith [h.1, hρρ.2.1]] at e2
    exact abs_lt.2 ⟨e2, e1⟩
  -- the discs are kept
  have hWK : ∀ v, ∀ x ∈ e '' G.disc v, W x ∈ e '' G.disc v := by
    intro v x hx
    by_cases hb : ∀ j, x ∉ E j '' longBox δ ρ
    · rwa [hWid x hb]
    obtain ⟨j, hj⟩ := not_forall.1 hb
    obtain ⟨z, hz, rfl⟩ := not_not.1 hj
    obtain ⟨w, hw, hwre, hWz, -⟩ := hWN j z hz
    rw [hWz]
    -- the end near the point, and the points left of it
    have hside : ∀ b, (flipEnd b z).re ≤ 0 → (flipEnd b z).re ∈ Ioo (-δ) δ →
        G.ends j b = v → E j w ∈ e '' G.disc v := fun b h0 hm hv => by
      have hre : (flipEnd b w).re = (flipEnd b z).re := by cases b <;> simp [flipEnd, hwre]
      have hwb : flipEnd b w ∈ box δ ρ := by
        refine ⟨show (flipEnd b w).re ∈ Ioo (-δ) δ by rw [hre]; exact hm, ?_⟩
        obtain ⟨h1, h2⟩ := hw.2
        cases b <;> simp [flipEnd] <;> constructor <;> linarith
      have h := (hφside v j b hv _ hwb).2.2 (le_of_eq_of_le hre h0)
      rwa [show (if b then 1 - flipEnd b w else flipEnd b w) = w from flipEnd_flipEnd b w] at h
    have hlow : ∀ b, (flipEnd b z).re < 0 → E j w ∈ e '' G.disc v := fun b h0 => by
      have hm : (flipEnd b z).re ∈ Ioo (-δ) δ := by
        obtain ⟨h1, h2⟩ := hz.1
        cases b <;> simp [flipEnd] at h0 ⊢ <;> constructor <;> linarith
      have hzb : flipEnd b z ∈ box δ ρ := by
        refine ⟨hm, ?_⟩
        obtain ⟨h1, h2⟩ := hz.2
        cases b <;> simp [flipEnd] <;> constructor <;> linarith
      have hown := hφK _ ((hφside _ j b rfl _ hzb).1.2 h0)
      rw [show (if b then 1 - flipEnd b z else flipEnd b z) = z from flipEnd_flipEnd b z] at hown
      refine hside b h0.le hm ?_
      by_contra hne
      exact disjoint_left.1 ((disjoint_image_iff heinj).2 (G.disjoint_disc _ _ hne)) hown hx
    rcases lt_or_ge z.re 0 with h | h
    · exact hlow false h
    rcases lt_or_ge 1 z.re with h' | h'
    · exact hlow true (by simp [flipEnd]; linarith)
    have hzc : z ∈ bandCore := ⟨⟨h, h'⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    rw [hEval j z hzc] at hx
    obtain ⟨x', hx', hxe⟩ := hx
    obtain ⟨b, hb', hbre⟩ := G.exists_end_of_strip_mem_disc (e := j)
      (q := (z.re, sgn j * z.im)) ⟨⟨h, h'⟩, by
        obtain ⟨h1, h2⟩ := hzc.2
        rcases hsgn j with hs | hs <;> rw [hs] <;> constructor <;> linarith⟩ (heinj hxe ▸ hx')
    have h0 : (flipEnd b z).re = 0 := by
      cases b <;> simp [flipEnd] at hbre ⊢ <;> linarith
    exact hside b h0.le (by rw [h0]; exact ⟨by linarith, hδ⟩) hb'
  -- the bands
  set band : Fin nE → ℂ → ℂ := fun j z => E j ⟨z.re, st (ε * z.im)⟩
  set N : Set ℂ := Ioo (-(δ / 4)) (1 + δ / 4) ×ℂ Ioo (-(ρ / ε)) (ρ / ε)
  have hN : ∀ z ∈ N, (⟨z.re, ε * z.im⟩ : ℂ) ∈ longBox δ ρ ∧
      (⟨z.re, st (ε * z.im)⟩ : ℂ) ∈ longBox δ ρ := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have h5 : |ε * z.im| < ρ := by
      rw [abs_mul, abs_of_pos hε, mul_comm, ← lt_div_iff₀ hε, abs_lt]
      exact ⟨h3, h4⟩
    exact ⟨⟨⟨by show -δ < z.re; linarith, by show z.re < 1 + δ; linarith⟩, abs_lt.1 h5⟩,
      ⟨⟨by show -δ < z.re; linarith, by show z.re < 1 + δ; linarith⟩, abs_lt.1 (hstρ _ h5)⟩⟩
  have hRN : bandRect ⊆ N := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have h5 : 2 < ρ / ε := by rw [lt_div_iff₀ hε]; linarith [hr'.2.1]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hσ : ∀ y ∈ Icc (-2 : ℝ) 2, st (ε * y) ∈ Ioo (-ρ) ρ := fun y hy => abs_lt.1 (hstρ _ (by
    rw [abs_mul, abs_of_pos hε]
    have := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hy.1, hy.2⟩) hε.le
    linarith [hr'.2.1]))
  have hbandval : ∀ j, ∀ z ∈ bandRect, (⟨z.re, st (ε * z.im)⟩ : ℂ) ∈ bandCore ∧
      band j z = e (G.strip j (z.re, sgn j * st (ε * z.im))) := fun j z hz => by
    obtain ⟨h1, h2⟩ := hσ z.im hz.2
    have hm : (⟨z.re, st (ε * z.im)⟩ : ℂ) ∈ bandCore :=
      ⟨hz.1, ⟨by show -1 ≤ st (ε * z.im); linarith, by show st (ε * z.im) ≤ 1; linarith⟩⟩
    exact ⟨hm, hEval j _ hm⟩
  set T : ℂ → ℂ := fun z => ⟨z.re, st (ε * z.im)⟩
  have hT : ContDiff ℝ ∞ T := by
    have h : T = fun z => ((z.re : ℝ) : ℂ) + ((st (ε * z.im) : ℝ) : ℂ) * I := funext fun z => by
      apply Complex.ext <;> simp [T]
    rw [h]
    exact (ofRealCLM.contDiff.comp reCLM.contDiff).add
      ((ofRealCLM.contDiff.comp (hst.comp (contDiff_const.mul imCLM.contDiff))).mul contDiff_const)
  have hTd : ∀ z, 0 < (fderiv ℝ T z).det := fun z => by
    have h : HasFDerivAt T (reCLM.smulRight (1 : ℂ) +
        ((deriv st (ε * z.im) * ε) • imCLM : ℂ →L[ℝ] ℝ).smulRight I) z := by
      have h2 : HasFDerivAt (fun z : ℂ => st (ε * z.im))
          ((deriv st (ε * z.im) * ε) • imCLM : ℂ →L[ℝ] ℝ) z := by
        rw [mul_smul]
        exact (hst.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
          (imCLM.hasFDerivAt.const_mul ε)
      refine ((reCLM.hasFDerivAt.smul_const (1 : ℂ)).add (h2.smul_const I)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      apply Complex.ext <;> simp [T]
    rw [h.fderiv, Canon.det_clm_complex]
    simpa using mul_pos (hstd _) hε
  have hnbhd : ∀ v, ∀ z ∈ stdSquare, (D v).trans W z ∈ e '' G.disc v := fun v z hz =>
    hWK v _ (hDsq v ⟨z, hz, rfl⟩)
  have hsq : ∀ v, ((D v).trans W) '' stdSquare ⊆ e '' G.disc v := fun v => by
    rintro _ ⟨z, hz, rfl⟩
    exact hnbhd v z hz
  set slot : Fin nE → Bool → Fin 3 := fun j b =>
    π₀ (G.ends j b) (idx (G.ends j b) ⟨(j, b), rfl⟩)
  obtain ⟨S, hSe, hSl, hSs, hSc, hSb, hSp⟩ : ∃ S : PlanarSpine nV nE g, S.ends = G.ends ∧
      S.loop = loop ∧ S.slot = slot ∧ S.chart = (fun v => (D v).trans W) ∧ S.band = band ∧
      S.puncture = P := ⟨{
    ends := G.ends
    loop := loop
    slot := slot
    chart := fun v => (D v).trans W
    band := band
    puncture := P
    det_chart := fun v z => by
      show 0 < (fderiv ℝ (W ∘ D v) z).det
      rw [fderiv_comp z (W.contDiff.differentiable (by simp) _)
        ((D v).contDiff.differentiable (by simp) z), Canon.det_clm_comp]
      exact mul_pos (hWd _) (hDd v z)
    band_embedded := fun j => by
      refine ⟨N, isOpen_Ioo.reProdIm isOpen_Ioo, hRN,
        (hE j).comp hT.contDiffOn fun z hz => hlong j (hN z hz).2, fun z hz z' hz' hh => ?_,
        fun z hz => ?_⟩
      · have h1 := hEi j (hlong j (hN z hz).2) (hlong j (hN z' hz').2) hh
        have hre : z.re = z'.re := (congrArg Complex.re h1 :)
        have him : st (ε * z.im) = st (ε * z'.im) := (congrArg Complex.im h1 :)
        exact Complex.ext hre (mul_left_cancel₀ hε.ne' (hstmono.injective him))
      · rw [show band j = E j ∘ T from rfl, fderiv_comp z
          (((hE j).contDiffAt ((hO j).mem_nhds (hlong j (hN z hz).2))).differentiableAt (by simp))
          (hT.differentiable (by simp) z), Canon.det_clm_comp]
        exact mul_pos (hEd j _ (hlong j (hN z hz).2)) (hTd z)
    band_eq := fun j b z hz hre => by
      have hy : (flipEnd b z).im ∈ Icc (-2 : ℝ) 2 := by
        obtain ⟨-, h1, h2⟩ := hz
        cases b <;> simp [flipEnd] <;> constructor <;> linarith
      have hpt : flipEnd b z = ⟨0, (flipEnd b z).im⟩ := by
        refine Complex.ext ?_ rfl
        cases b <;> simp [flipEnd] at hre ⊢ <;> linarith
      have hev := hDev (G.ends j b) ⟨(j, b), rfl⟩ _ hy
      rw [← hpt] at hev
      have hc : ContinuousAt (flipEnd b) z := (contDiff_flipEnd b).continuous.continuousAt
      filter_upwards [hc.eventually hev, (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hRN hz)]
        with w hw hwN
      show band j w = W (D (G.ends j b) (arm (slot j b) b w))
      rw [arm_eq_flipEnd, hw]
      show band j w = W (E j (flipEnd b ⟨(flipEnd b w).re, ε * (flipEnd b w).im⟩))
      rw [flipEnd_scale]
      obtain ⟨u, -, hure, hWu, huim⟩ := hWN j _ (hN w hwN).1
      rw [hWu]
      refine congrArg (E j) (Complex.ext hure.symm ?_)
      exact (huim ⟨hwN.1.1.le, hwN.1.2.le⟩).symm
    disjoint_band := fun j j' hne => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he'⟩
      exact disjoint_left.1 (hdisj j j' hne) ⟨T z, (hN z (hRN hz)).2, rfl⟩
        ⟨T z', (hN z' (hRN hz')).2, he'⟩
    disjoint_square := fun v w hne =>
      ((disjoint_image_iff heinj).2 (G.disjoint_disc v w hne)).mono (hsq v) (hsq w)
    band_inter_square := fun j v z hz hmem => by
      obtain ⟨x, hx, hxe⟩ := hsq v hmem
      rw [(hbandval j z hz).2] at hxe
      obtain ⟨h1, h2⟩ := hσ z.im hz.2
      exact G.exists_end_of_strip_mem_disc (q := (z.re, sgn j * st (ε * z.im))) ⟨hz.1, by
        rcases hsgn j with hs | hs <;> rw [hs] <;> constructor <;> linarith⟩ (heinj hxe ▸ hx)
    loop_injective := hloop.1
    ends_loop := fun i => ((hloop.2.1 _).2 ⟨i, rfl⟩).symm
    slot_loop := fun i b h => hkloop i b rfl
      ((π₀ (G.ends (loop i) b)).injective (h.trans (hπ₀ _).symm)) },
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hband : ∀ j, ∀ z ∈ bandRect, S.band j z = e (G.strip j (z.re, sgn j * st (ε * z.im))) :=
    fun j z hz => hSb ▸ (hbandval j z hz).2
  have hnV : Nonempty (Fin nV) := by
    rcases hloop.2.2 with ⟨-, h, -⟩ | ⟨hg, -⟩
    · exact ⟨⟨0, by omega⟩⟩
    · exact ⟨G.ends (loop ⟨0, by omega⟩) false⟩
  have hemb : Topology.IsEmbedding e := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    he.contMDiff.continuous heinj he.isOpenMap).isEmbedding
  have hfill := fills_of_retract G hret hnV S (hSp ▸ hP) e hemb (hSp ▸ herange) hSe
    (fun v => hSc ▸ hsq v) (fun s => st (ε * s)) sgn hsgn
    (hst.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    (fun s hs => ⟨by linarith [(hσ s hs).1], by linarith [(hσ s hs).2]⟩) hband
  obtain ⟨htree, θ, S', he', hl', hs', hinj', hθ, hθd, hθbij, hθc, hθb, hun⟩ :=
    S.exists_isUnnested hfill.injective hfill.square_avoid hfill.band_avoid hfill.nonempty
      hfill.preconnected hfill.squash hfill.log
  set X := (range S.puncture)ᶜ
  have hX : IsOpen X := (finite_range _).isClosed.isOpen_compl
  have heX : ∀ x, e x ∈ X := fun x => by
    simp only [X, hSp, ← herange]
    exact mem_range_self x
  refine ⟨S', θ ∘ e, sgn, fun s => st (ε * s), he'.trans hSe, hl'.trans hSl, hun, ?_, hinj',
    fun x x' h => heinj (hθbij.injOn (heX x) (heX x') h), fun x => ?_, ?_, fun x => ?_,
    fun v => ?_, fun v hv => ?_, hsgn, hst.comp (contDiff_const.mul contDiff_id), fun s => ?_,
    fun s hs => hstr s (hs.trans hr'.1), fun s hs => ⟨by linarith [(hσ s hs).1],
      by linarith [(hσ s hs).2]⟩, fun j z hz => ?_⟩
  · simpa only [PlanarSpine.IsTree, he', hl'] using htree
  · obtain ⟨Ψ, hΨs, hΨf, hΨ⟩ := Schoenflies.exists_openPartialHomeomorph_of_contDiffOn hX hθ
      hθbij.injOn fun z hz => (hθd z hz).ne'
    let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
      { toPartialEquiv := Ψ.toPartialEquiv
        open_source := Ψ.open_source
        open_target := Ψ.open_target
        contMDiffOn_toFun := fun y hy => (hΨ.1 y hy).contMDiffAt.contMDiffWithinAt
        contMDiffOn_invFun := fun y hy => (hΨ.2 y hy).contMDiffAt.contMDiffWithinAt }
    exact IsLocalDiffeomorphAt.comp (hf := he x)
      (hg := ⟨Φ, (hΨs ▸ heX x : e x ∈ Ψ.source), fun y _ => (congrFun hΨf y).symm⟩)
  · have hre : range e = X := by simp only [X, hSp, herange]
    rw [range_comp, hre, hθbij.image_eq]
  · exact Manifold.Orientation.PreservesAt.ofModel_comp _ (heo x) (hθd _ (heX x))
      ((hθ.contDiffAt (hX.mem_nhds (heX x))).differentiableAt (by simp))
      ((he.contMDiff x).mdifferentiableAt (by simp))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxe⟩ : S.chart v z ∈ e '' G.disc v := hSc ▸ hnbhd v z hz
    exact ⟨x, hx, by rw [(hθc v z hz).eq_of_nhds, comp_apply, comp_apply, hxe]⟩
  · rw [hs', hSs]
    obtain ⟨p, hp⟩ : ∃ p, root v = p := ⟨_, rfl⟩
    have hm := (Finset.mem_filter.1 (hp ▸ hroot v hv)).2
    rw [hp]
    obtain ⟨j, b⟩ := p
    subst hm
    show π₀ _ (idx _ ⟨(j, b), rfl⟩) = 0
    have hroot' : idx (G.ends j b) ⟨(j, b), rfl⟩ = k (G.ends j b) := by
      have h := hkroot _ hv (by rw [hp])
      simpa only [hp] using h
    rw [hroot', hπ₀]
  · show 0 < deriv (st ∘ fun s => ε * s) s
    rw [show (fun s => ε * s) = fun s => ε * id s from rfl,
      ((hst.differentiable (by simp) _).hasDerivAt.comp s
      ((hasDerivAt_id s).const_mul ε)).deriv]
    simpa using mul_pos (hstd _) hε
  · rw [(hθb j z hz).eq_of_nhds, comp_apply, hband j z hz, comp_apply]

end Standardisation.Extraction
