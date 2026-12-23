/-
The other resolution of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FarTrans
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedArcs
import Canon.Lemmas.HeegaardFloer.MirrorDiagram

/-!
# Cells and resolutions seen from the other side

With the conjugate charts the cells of a code are cells of the mirror code, the arc of an end
being the arc of the end with its new name.  The first arc of the mirrored strip is the second
one, so the crosscut of the first square gives the other resolution.

## Main results

* `FloerAnalysis.BDC.CellModel.mirror`: the cells of the mirror code.
* `FloerAnalysis.BDC.IsResolution.mirror`: the resolution of the mirrored strip.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

/-- Conjugation turns the middle line of a corner to that of the corner with its new name. -/
theorem conj_cornerDir (j : ZMod 4) : (starRingEnd ℂ) (cornerDir j) = cornerDir (-j - 1) := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have e0 : (-0 - 1 : ZMod 4) = 3 := by decide
  have e1 : (-1 - 1 : ZMod 4) = 2 := by decide
  have e2 : (-2 - 1 : ZMod 4) = 1 := by decide
  have e3 : (-3 - 1 : ZMod 4) = 0 := by decide
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp [cornerDir, e1, e2, e3, h1, h2, h3, pow_succ, Complex.ext_iff, map_ofNat] <;> ring

/-- The region of a corner in the conjugate charts. -/
theorem cornerRegion_mirrorChart (C : Set Y) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (d : Fin m × ZMod 4) :
    cornerRegion C (fun p => mirrorChart (c p)) d = cornerRegion C c (mirrorCorner d) := by
  simp only [cornerRegion, mirrorChart_symm_apply, conj_cornerDir]
  rfl

namespace CellModel

variable (C : CellModel S a b w edge circ P pt c arc)
include C

/-- **The cells of the mirror code.** -/
theorem mirror : CellModel S a b w (mirrorEdge edge) circ (mirrorBase P) pt
    (fun p => mirrorChart (c p)) fun d => arc (mirrorEnd d) := by
  have hR := C.readOff
  have hinv : ∀ d, edge (edge d) = d := C.edge_edge
  have hcs : ∀ d : Fin m × ZMod 4, cornerSet (mirrorChart (c d.1)) d.2 =
      cornerSet (c (mirrorCorner d).1) (mirrorCorner d).2 := fun d =>
    cornerSet_mirrorChart (c d.1) d.2
  -- the two sides of an arc
  have hlo : ∀ d, faceNext edge (edge (mirrorEnd d)) = mirrorCorner d := fun d => by
    rw [faceNext, hinv]
    rfl
  have hhi : ∀ d, mirrorCorner (faceNext (mirrorEdge edge) d) = edge (mirrorEnd d) := fun d => by
    refine Prod.ext rfl ?_
    show -(-(edge (mirrorEnd d)).2 - 1) - 1 = (edge (mirrorEnd d)).2
    ring
  have harc : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      arc (edge (mirrorEnd d)) (1 - t) = arc (mirrorEnd d) t := fun d t ht => by
    rw [C.arc_edge _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
  have hray : ∀ d, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1, arc (mirrorEnd d) t =
      (((mirrorChart (c d.1)).symm (r * Complex.I ^ d.2.val) : S) : Y) := fun d => by
    obtain ⟨ε, hε, hs⟩ := C.start (mirrorEnd d)
    refine ⟨ε, hε, fun t ht => ?_⟩
    obtain ⟨r, hr, e⟩ := hs t ht
    refine ⟨r, hr, e.trans ?_⟩
    rw [mirrorChart_symm_apply, map_mul, Complex.conj_ofReal, conj_I_pow_val]
    rfl
  have hstrip : ∀ d, ∃ h : ℝ → ℝ → Y, ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, h t 0 = arc (mirrorEnd d) t) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (mirrorChart (c d.1)) d.2 ∧
        h 1 s ∈ cornerSet (mirrorChart (c (faceNext (mirrorEdge edge) d).1))
          (faceNext (mirrorEdge edge) d).2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (range a ∪ range b) := fun d => by
    obtain ⟨h, hh, hbot, hside⟩ := C.strip (edge (mirrorEnd d))
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨fun t s => h (1 - t) s, hh.comp (f := fun q : ℝ × ℝ => (1 - q.1, q.2)) (by fun_prop)
      fun q hq => ⟨hI _ hq.1, hq.2⟩, fun t ht => (hbot _ (hI t ht)).trans (harc d t ht),
      fun s hs => ⟨?_, ?_, fun t ht => (hside s hs).2.2 _ (hI t ht)⟩⟩
    · simp only [sub_zero]
      rw [hcs, ← hlo d]
      exact (hside s hs).2.1
    · simp only [sub_self]
      rw [hcs, hhi d]
      exact (hside s hs).1
  have hedge' : ∀ d, mirrorEnd (mirrorEdge edge d) = edge (mirrorEnd d) := fun d =>
    mirrorEnd_mirrorEnd _
  have hcol : ∀ d : Fin m × ZMod 4, endColour (mirrorEnd d) = endColour d :=
    Gadget.endColour_mirrorEnd
  have hbase : ∀ d, d ∈ mirrorBase P ↔
      cornerSet (mirrorChart (c d.1)) d.2 ⊆ region S (range a ∪ range b) w := fun d => by
    rw [mem_mirrorBase, hR.base.2, hcs]
  refine
    { readOff := ⟨hR.crossings, hR.circles, fun p => ⟨mirrorChart_target _ (hR.chart p).1, ?_,
          fun z hz => mirrorChart_axes (hR.chart p).2.2 hz⟩, hR.coherent.mirror,
        fun d => ⟨mirrorEdge_involutive hinv d, fun h => ?_, ?_⟩, ⟨hR.base.1, hbase⟩,
        fun d hd => ?_, fun y hy hw => ?_⟩
      subset := C.subset
      continuous_arc := fun d => C.continuous_arc _
      arc_zero := fun d => C.arc_zero _
      arc_edge := fun d t ht => ?_
      injOn_arc := fun d => C.injOn_arc _
      disjoint_arc := fun d d' h h' => C.disjoint_arc _ _
        (fun e => h (by rw [← mirrorEnd_mirrorEnd d', e, mirrorEnd_mirrorEnd]))
        (fun e => h' (by rw [← mirrorEnd_mirrorEnd d', e]; rfl))
      arc_mem := fun d => hcol d ▸ C.arc_mem (mirrorEnd d)
      arc_notMem := fun d => C.arc_notMem _
      cover := fun y hy => ?_
      start := hray
      strip := hstrip
      region_mem := C.region_mem
      near_arc := fun d t ht => ?_
      face := fun d d' hd e => ?_
      cell := fun d hd hinj => ?_ }
  · rw [mirrorChart_symm_apply, map_zero]
    exact (hR.chart p).2.1
  · have h1 := congrArg mirrorEnd h
    rw [hedge'] at h1
    exact (hR.strips (mirrorEnd d)).2.1 h1
  · obtain ⟨h, hh, hbot, hside⟩ := hstrip d
    obtain ⟨ε, hε, hst⟩ := hray d
    obtain ⟨ε', hε', hfi⟩ := hray (mirrorEdge edge d)
    refine ⟨h, hh, ?_, ?_, fun t ht => ?_, ⟨min ε 1, lt_min hε one_pos, fun t ht => ?_⟩,
      ⟨min ε' 1, lt_min hε' one_pos, fun t ht => ?_⟩, hside⟩
    · exact (hbot 0 (by simp)).trans (C.arc_zero _)
    · exact (hbot 1 (by simp)).trans (C.arc_one _)
    · rw [hbot t (Ioo_subset_Icc_self ht)]
      refine ⟨?_, C.arc_notMem _ t ht⟩
      have := C.arc_mem (mirrorEnd d) t (Ioo_subset_Icc_self ht)
      cases hd : endColour (mirrorEnd d) <;> rw [hd] at this
      exacts [Or.inl this, Or.inr this]
    · rw [hbot t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩]
      exact hst t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    · have h1 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, min_le_right ε' 1], ht.2.le⟩
      obtain ⟨r, hr, e⟩ := hfi (1 - t) ⟨by linarith [ht.2], by linarith [ht.1, min_le_left ε' 1]⟩
      rw [hedge'] at e
      exact ⟨r, hr, by rw [hbot t h1, ← e, harc d t h1]⟩
  · obtain ⟨y, hy, hy'⟩ := hR.disc (mirrorCorner d) fun h => hd (mem_mirrorBase.2 h)
    exact ⟨y, by rwa [hcs], hy'⟩
  · obtain ⟨d, hd⟩ := hR.exists_corner y hy hw
    refine ⟨mirrorCorner d, ?_⟩
    rwa [hcs, mirrorCorner_mirrorCorner]
  · show arc (mirrorEnd (mirrorEdge edge d)) t = arc (mirrorEnd d) (1 - t)
    rw [hedge']
    exact C.arc_edge _ t ht
  · rcases C.cover hy with h | h
    · exact Or.inl h
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨mirrorEnd d, by rwa [mirrorEnd_mirrorEnd]⟩)
  · have e0 := hlo d
    have e1 := hhi d
    have h' : mirrorCorner (mirrorEdge edge d) = faceNext edge (mirrorEnd d) := by
      refine Prod.ext rfl ?_
      show - -(edge (mirrorEnd d)).2 - 1 = (edge (mirrorEnd d)).2 - 1
      rw [neg_neg]
    filter_upwards [C.near_arc (mirrorEnd d) t ht] with y hy
    rw [cornerRegion_mirrorChart, cornerRegion_mirrorChart, ← hlo d, h',
      hR.cornerRegion_faceNext, hR.cornerRegion_faceNext]
    tauto
  · rw [cornerRegion_mirrorChart, cornerRegion_mirrorChart] at e
    have h := C.face _ _ (fun h => hd (mem_mirrorBase.2 h)) e
    have hm := Finset.mem_image_of_mem mirrorCorner h
    rw [← faceOf_mirrorEdge hinv, mirrorCorner_mirrorCorner, mirrorCorner_mirrorCorner] at hm
    exact hm
  · -- the disc run backwards
    have hfaces : faceOf (mirrorEdge edge) d =
        (faceOf edge (mirrorCorner d)).image mirrorCorner := by
      rw [← faceOf_mirrorEdge hinv, mirrorCorner_mirrorCorner]
    rw [hfaces] at hinj ⊢
    rw [Finset.card_image_of_injective _ mirrorCorner_injective]
    obtain ⟨G, hGc, hGi, hGb, hGr⟩ := C.cell (mirrorCorner d) (fun h => hd (mem_mirrorBase.2 h))
      fun x hx y hy q => mirrorCorner_injective (hinj (Finset.mem_image_of_mem _ hx)
        (Finset.mem_image_of_mem _ hy) q)
    set x := mirrorCorner d with hx
    set n := (faceOf edge x).card
    have hcl : MapsTo (starRingEnd ℂ) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz => by
      simpa using hz
    refine ⟨G ∘ starRingEnd ℂ, hGc.comp Complex.continuous_conj.continuousOn hcl,
      hGi.comp (RingHom.injective _).injOn hcl, ?_, fun j hj t ht => ?_⟩
    · rw [cornerRegion_mirrorChart, ← hGb, image_comp]
      congr 1
      ext z
      exact ⟨fun ⟨z', hz', e⟩ => e ▸ by simpa using hz',
        fun hz => ⟨(starRingEnd ℂ) z, by simpa using hz, Complex.conj_conj z⟩⟩
    · -- the side `j` is the side `n - 1 - j` run backwards
      have hn : (faceNext edge)^[n] x = x := by
        have := isPeriodicPt_minimalPeriod (faceNext edge) x
        rwa [← CodeDarts.card_faceOf hinv] at this
      set i := n - 1 - j with hi
      have hin : i < n := by omega
      have hback : (faceNext (mirrorEdge edge))^[j + 1] d =
          mirrorCorner ((faceNext edge)^[i] x) := by
        have h := iterate_faceNext_mirrorEdge hinv (j + 1) ((faceNext edge)^[i] x)
        rwa [← iterate_add_apply, show j + 1 + i = n by omega, hn, hx,
          mirrorCorner_mirrorCorner] at h
      have hend : mirrorEnd ((faceNext (mirrorEdge edge))^[j] d) =
          edge ((faceNext edge)^[i] x) := by
        rw [iterate_succ_apply'] at hback
        have e := congrArg mirrorCorner hback
        rw [hhi, mirrorCorner_mirrorCorner] at e
        rw [← e, hinv]
      have hrim : (starRingEnd ℂ) (Surface.rim n (j + t)) = Surface.rim n (i + (1 - t)) := by
        rw [Surface.rim, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg,
          show -(2 * Real.pi * ((j : ℝ) + t) / n) = 2 * Real.pi * (-(j + t)) / n by ring]
        refine (Surface.rim_eq_rim_iff (by omega)).2 ⟨-1, ?_⟩
        have e : (i : ℝ) = n - 1 - j := by
          rw [hi, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        push_cast
        linarith
      show G ((starRingEnd ℂ) (Surface.rim n (j + t))) = arc _ t
      rw [hend, hrim, hGr i hin (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        C.arc_edge _ t ht]

end CellModel

/-- **The resolution of the mirrored strip**: the crosscut run backwards. -/
theorem IsResolution.mirror (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁) :
    IsResolution S a b w (mirrorBase P) pt (fun p => mirrorChart (c p))
      (fun d => arc (mirrorEnd d)) (isDartCode_mirror hc) (mirrorDart hc o k) L (L - k) N
      (fun t => γ (1 - t)) t₁ t₀ := by
  have h := R.strip
  have hL := h.lt_right
  have hN := h.one_le
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e0 : mirrorEnd (pos (isDartCode_mirror hc) (mirrorDart hc o k) 0) = pos hc o k := by
    rw [pos_mirror, mirrorEnd_mirrorEnd, Nat.add_zero]
  have eL : mirrorEnd (pos (isDartCode_mirror hc) (mirrorDart hc o k) (L - k)) = pos hc o 0 := by
    have hp := h.pos_add_period 0
    rw [Nat.zero_add] at hp
    rw [pos_mirror, mirrorEnd_mirrorEnd, show k + (L - k) = L by omega, hp]
  refine
    { cells := R.cells.mirror
      strip := h.mirror R.sat
      sat := faceNext_mem_mirrorBase hc R.sat
      continuousOn := R.continuousOn.comp (f := fun t : ℝ => 1 - t) (by fun_prop) hI
      injOn := fun t ht t' ht' q => sub_right_injective (R.injOn (hI t ht) (hI t' ht') q)
      mem₀ := R.mem₁
      mem₁ := R.mem₀
      zero := ?_
      one := ?_
      inner := fun t ht => ?_ }
  · rw [sub_zero, e0]
    exact R.one
  · rw [sub_self, eL]
    exact R.zero
  · rw [cornerRegion_mirrorChart, mirrorCorner_corner_mirror,
      show k + (L - k) = 0 + L by omega, h.corner_add_period,
      show (-0 - 1 : ZMod 4) = 3 by decide]
    have hm : corner hc o k 0 ∈ faceOf edge (corner hc o 0 3) := by
      have e := (h.faceNext_rung (Nat.zero_le N)).1
      rw [Nat.add_zero] at e
      exact (mem_faceOf_iff hc.edge_edge).2 ⟨1, e⟩
    rw [← R.cells.readOff.cornerRegion_of_mem_faceOf hm]
    exact R.inner (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

end FloerAnalysis.BDC
