/-
Isotopic tangle diagrams have the same records.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.TanglePicture.Turn
import Canon.Lemmas.Logic.EquivOfRange

/-!
# Isotopic tangle diagrams have the same records

An isotopy of tangle diagrams carries crossings to crossings, pieces of strands to pieces of strands
and regions to regions. So records that draw isotopic diagrams differ by the numbering of the
crossings, of the darts at each crossing, of the closed curves and of the regions.

## Main results

* `BarNatan.TangleDiagram.Drawing.exists_renumbering`: an isotopy of tangle diagrams carries the
  parts of one diagram to those of the other.
* `BarNatan.TangleDiagram.Drawing.iso_of_isotopic`: isotopic tangle diagrams have the same records.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan.TangleDiagram.Drawing

variable {k : ℕ} {T T' : TangleDiagram k} {P : T.Drawing} {P' : T'.Drawing} {ψ : ℂ ≃ₜ ℂ}

theorem injective_centre (P : T.Drawing) : Function.Injective P.centre := fun c d h => by
  by_contra hne
  exact disjoint_left.1 (P.pairwise_disjoint hne) (mem_closedBall_self (P.radius_pos c).le)
    (h ▸ mem_closedBall_self (P.radius_pos d).le)

theorem centre_mem_closure_spread {A : Set ℂ} {c : T.Crossing} {q : Fin 4}
    (h : P.mark (.inr ⟨c, q⟩) ∈ A) : P.centre c ∈ closure (P.spread A) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (P.start (some c))
  have h1 : Tendsto (fun r : ℝ => P.centre c + r * Complex.exp ((markAngle 4 q + a : ℝ) *
      Complex.I)) (𝓝[>] 0) (𝓝 (P.centre c)) := by
    refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (P.radius_pos c)] with r hr
  rw [(retract_centre_add ha hr _).2, add_sub_cancel_right, ← mark_eq_point]
  exact h

/-- An isotopy of tangle diagrams fixes the ends, and keeps the order of the points of the outer
circle. -/
theorem exists_angle_map (hψ : (Homeomorph.refl ℂ).IsotopicB ψ)
    (hD : ψ '' closedBall 0 1 = closedBall 0 1) (h1 : ψ 1 = 1) (hG : ψ '' P.curve = P'.curve) :
    ∃ g : ℝ ≃o ℝ, g 0 = 0 ∧ (∀ q : Fin k, g (markAngle k q) = markAngle k q) ∧
      ∀ θ, ψ (P.point none θ) = P'.point none (g θ) := by
  have hP : ∀ θ, P.point none θ = Circle.exp θ := fun θ => by
    simp [HoledDisc.point, P.isCollared.start_none]
  have hP' : ∀ θ, P'.point none θ = Circle.exp θ := fun θ => by
    simp [HoledDisc.point, P'.isCollared.start_none]
  obtain ⟨g, hg0, hg1, hg⟩ := exists_orderIso_of_isotopicB hψ hD h1
  have hg1 : g (2 * π) = 2 * π := by simpa [hg0] using hg1 0
  refine ⟨g, hg0, ?_, fun θ => by rw [hP, hP', hg]⟩
  obtain ⟨δ, hδ⟩ := P.exists_hasCollar
  obtain ⟨δ', hδ'⟩ := P'.exists_hasCollar
  have hσ : ∀ q : Fin k, ∃ p : Fin k, g (markAngle k q) = markAngle k p := fun q => by
    have h2 : (Circle.exp (markAngle k q) : ℂ) ∈ P.curve :=
      ((curve_inter_sphere hδ).symm.subset ⟨q, rfl⟩).1
    have h3 : (Circle.exp (g (markAngle k q)) : ℂ) ∈ P'.curve ∩ sphere 0 1 := by
      refine ⟨?_, by simp⟩
      rw [← hg, ← hG]
      exact mem_image_of_mem ψ h2
    rw [curve_inter_sphere hδ'] at h3
    obtain ⟨p, hp⟩ := h3
    have h4 := markAngle_mem q
    have h5 := markAngle_mem p
    refine ⟨p, P.injOn_point none ⟨?_, ?_⟩ ⟨h5.1.le, h5.2⟩ (by rw [hP, hP]; exact hp.symm)⟩
    · rw [← hg0]
      exact g.monotone h4.1.le
    · rw [← hg1]
      exact g.strictMono h4.2
  choose σ hσ using hσ
  have hσm : StrictMono σ := fun p q hpq => by
    have h2 := g.strictMono (strictMono_markAngle k hpq)
    rw [hσ, hσ] at h2
    exact (strictMono_markAngle k).lt_iff_lt.1 h2
  exact fun q => by rw [hσ, le_antisymm hσm.apply_le hσm.le_apply]

variable {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ}
  (h : P.IsNumbering T.outside L R) {L' : Fin T'.arcs.loops → Set ℂ} {R' : Fin T'.regions → Set ℂ}
  (h' : P'.IsNumbering T'.outside L' R')
include h h'

/-- A homeomorphism carries the region of a point to the region of its image. -/
theorem image_spread (hO : ψ '' (closedBall 0 1 \ P.curve) = closedBall 0 1 \ P'.curve)
    {r : Fin T.regions} {r' : Fin T'.regions} {z : ℂ} (hz : z ∈ R r)
    (hz' : ψ z ∈ P'.spread (R' r')) : ψ '' P.spread (R r) = P'.spread (R' r') := by
  obtain ⟨h1, h2⟩ := connectedComponentIn_of_mem_regions (h.regions.mapsTo (mem_univ r))
    (HoledDisc.subset_spread (region_subset h r) hz)
  rw [← h2, ← (connectedComponentIn_of_mem_regions (h'.regions.mapsTo (mem_univ r')) hz').2, ← hO]
  exact ψ.image_connectedComponentIn h1

theorem exists_region_eq (hO : ψ '' (closedBall 0 1 \ P.curve) = closedBall 0 1 \ P'.curve)
    (r : Fin T.regions) : ∃ r', P'.spread (R' r') = ψ '' P.spread (R r) := by
  have hr := h.regions.mapsTo (mem_univ r)
  obtain ⟨z, hz⟩ := ArcPicture.nonempty_of_mem_regions hr
  have h1 := mem_image_of_mem ψ (connectedComponentIn_of_mem_regions hr
    (HoledDisc.subset_spread (region_subset h r) hz)).1
  rw [hO, closedBall_sdiff_curve] at h1
  obtain ⟨r', -, hr'⟩ := h'.regions.surjOn ⟨_, h1.2.2, rfl⟩
  refine ⟨r', (image_spread h h' hO hz ⟨h1.1, h1.2.1, ?_⟩).symm⟩
  rw [hr']
  exact mem_connectedComponentIn h1.2.2

/-- A homeomorphism carries the closed curves without crossings to such curves: they are closed and
run off the outer circle. -/
theorem exists_loop_eq (hD : ψ '' closedBall 0 1 = closedBall 0 1)
    (hS : ψ '' (P.curve \ range P.centre) = P'.curve \ range P'.centre) (l : Fin T.arcs.loops) :
    ∃ l', L' l' = ψ '' L l := by
  obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
  have hi := ArcPicture.subset_inner_of_isJordanCurve hA hJ
  obtain ⟨z, hz⟩ := hJ.nonempty
  obtain ⟨h1, h2⟩ := connectedComponentIn_of_mem_arcs hA ((HoledDisc.spread_eq hi).symm ▸ hz)
  have h3 := mem_image_of_mem ψ h1
  rw [hS, curve_sdiff] at h3
  obtain ⟨B, hB, hzB⟩ := h3.2.2
  have h4 : ψ '' L l = P'.spread B := by
    rw [← (connectedComponentIn_of_mem_arcs hB ⟨h3.1, h3.2.1, hzB⟩).2, ← hS,
      ← ψ.image_connectedComponentIn h1, h2, HoledDisc.spread_eq hi]
  rcases P'.closed_or_ends B hB with ⟨hBJ, hBi⟩ | ⟨x, y, hBxy, -⟩
  · obtain ⟨l', -, hl'⟩ := h'.closed_arcs.surjOn ⟨hB, hBJ⟩
    exact ⟨l', by rw [hl', h4, HoledDisc.spread_eq hBi]⟩
  exfalso
  have h5 : P'.mark x ∈ B := hBxy.left_mem
  rcases x with q | ⟨c, q⟩
  · have h6 : P'.mark (.inl q) ∈ sphere 0 1 := P'.range_circleMap_none ▸ P'.mark_mem (.inl q)
    have h7 := HoledDisc.subset_spread ((subset_sUnion_of_mem hB).trans P'.sUnion_arcs_subset) h5
    have h8 : ψ '' ball 0 1 = ball 0 1 := by
      rw [← interior_closedBall _ one_ne_zero, ψ.image_interior, hD]
    exact (mem_ball.1 (h8.subset (image_mono (hi.trans sdiff_subset) (h4.symm.subset h7)))).ne h6
  · have h6 := centre_mem_closure_spread h5
    rw [← h4, ← ψ.image_closure, hJ.isCompact.isClosed.closure_eq, h4] at h6
    exact h6.2.1 c rfl

omit h h'

/-- **An isotopy of tangle diagrams renumbers their records.** It carries the crossings, the pieces
of strands at the marked points, the closed curves and the regions of one diagram to those of the
other. -/
theorem exists_renumbering (h : P.IsNumbering T.outside L R) (h' : P'.IsNumbering T'.outside L' R')
    (hψ : P.picture.IsIsotopic P'.picture ψ) :
    ∃ (e : T.Crossing ≃ T'.Crossing) (r : T.Crossing → Fin 4)
      (eL : Fin T.arcs.loops ≃ Fin T'.arcs.loops) (eR : Fin T.regions ≃ Fin T'.regions),
      ((∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x)) ∧
        (∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
        (∀ x, T'.region (relabel e r x) = eR (T.region x)) ∧ T'.base none = eR (T.base none) ∧
        ∀ l, T'.sides (eL l) = (T.sides l).map eR) ∧
      (∀ c, P'.centre (e c) = ψ (P.centre c)) ∧
      (∀ x, Tendsto ψ (P.tip x) (P'.tip (relabel e r x)) ∧
        P'.piece (relabel e r x) = ψ '' P.piece x) ∧
      (∀ l, L' (eL l) = ψ '' L l) ∧ ∀ n, P'.spread (R' (eR n)) = ψ '' P.spread (R n) := by
  obtain ⟨hψ, hD, h1, (hG : ψ '' P.curve = P'.curve),
    (hC : ψ '' range P.centre = range P'.centre), ho⟩ := hψ
  have hO : ψ '' (closedBall 0 1 \ P.curve) = closedBall 0 1 \ P'.curve := by
    rw [image_sdiff ψ.injective, hD, hG]
  have hS : ψ '' (P.curve \ range P.centre) = P'.curve \ range P'.centre := by
    rw [image_sdiff ψ.injective, hG, hC]
  -- the crossings, the closed curves and the regions correspond
  have hsymm : ∀ {X Y : Set ℂ}, ψ '' X = Y → ψ.symm '' Y = X := fun h => by
    rw [← h, ψ.image_symm, ψ.preimage_image]
  have hsymm' : ∀ {X Y : Set ℂ}, X = ψ.symm '' Y → ψ '' X = Y := fun h => by
    rw [h, ψ.image_symm, ψ.image_preimage]
  obtain ⟨e, he⟩ := (ψ.injective.comp P.injective_centre).exists_equiv_of_range_eq
    P'.injective_centre (by rw [range_comp, hC])
  obtain ⟨eL, hL⟩ : ∃ eL : Fin T.arcs.loops ≃ Fin T'.arcs.loops, ∀ l, L' (eL l) = ψ '' L l :=
    (ψ.injective.image_injective.comp (injOn_univ.1 h.closed_arcs.injOn)).exists_equiv_of_range_eq
      (injOn_univ.1 h'.closed_arcs.injOn) (Subset.antisymm
        (range_subset_iff.2 fun l => exists_loop_eq h h' hD hS l)
        (range_subset_iff.2 fun l => (exists_loop_eq h' h (hsymm hD) (hsymm hS) l).imp
          fun _ => hsymm'))
  obtain ⟨eR, hR⟩ : ∃ eR : Fin T.regions ≃ Fin T'.regions,
      ∀ r, P'.spread (R' (eR r)) = ψ '' P.spread (R r) :=
    (ψ.injective.image_injective.comp (injective_spread h)).exists_equiv_of_range_eq
      (injective_spread h') (Subset.antisymm
        (range_subset_iff.2 fun r => exists_region_eq h h' hO r)
        (range_subset_iff.2 fun r => (exists_region_eq h' h (hsymm hO) r).imp fun _ => hsymm'))
  choose r hE hr using fun c =>
    exists_turn h h' hψ hG hS hO (he c).symm (ho _ (mem_range_self c))
  -- the pieces of strands and the regions at the marked points
  obtain ⟨g, hg0, hg, hgψ⟩ := exists_angle_map hψ hD h1 hG
  have hangle : ∀ q : Fin k, P.angle (.inl q) = markAngle k q := P.isCollared.angle_eq none
  have hangle' : ∀ q : Fin k, P'.angle (.inl q) = markAngle k q := P'.isCollared.angle_eq none
  have hreg : ∀ {r r' z}, z ∈ R r → ψ z ∈ R' r' → ψ '' P.spread (R r) = P'.spread (R' r') :=
    fun {r r' z} hz hz' =>
      image_spread h h' hO hz (HoledDisc.subset_spread (region_subset h' r') hz')
  have hE' : ∀ x, Tendsto ψ (P.tip x) (P'.tip (relabel e r x)) ∧
      P'.piece (relabel e r x) = ψ '' P.piece x := by
    rintro (q | ⟨c, q⟩)
    · have h2 : ψ (P.mark (.inl q)) = P'.mark (.inl q) := by
        change ψ (P.point none _) = P'.point none _
        rw [hangle, hangle', hgψ, hg]
      refine ⟨tendsto_pure_pure ψ _ |>.mono_right (congrArg pure h2).le, Eq.symm
        ((ψ.image_connectedComponentIn (P.mark_mem_strands _)).trans ?_)⟩
      rw [hS, h2]
      rfl
    · exact ⟨(hE c q).1, (hE c q).2.1.symm⟩
  have hF' : ∀ x, ψ '' P.spread (R (T.region x)) =
      P'.spread (R' (T'.region (relabel e r x))) := by
    rintro (q | ⟨c, q⟩)
    · have h2 : Tendsto g (𝓝[>] P.angle (.inl q)) (𝓝[>] P'.angle (.inl q)) := by
        rw [hangle, hangle']
        conv => arg 3; rw [← hg q]
        exact g.continuous.continuousWithinAt.tendsto_nhdsWithin fun θ hθ => g.strictMono hθ
      obtain ⟨θ, h3, h4⟩ := ((h.region_outer q).and (h2.eventually (h'.region_outer q))).exists
      exact hreg h3 (by rw [hgψ]; exact h4)
    · exact (hE c q).2.2
  refine ⟨e, r, eL, eR, ⟨fun x => ?_, hr, fun x => ?_, ?_, fun l => ?_⟩, he, hE', hL, hR⟩
  · refine ((eq_or_of_piece_eq h' (x := relabel e r x) (y := relabel e r (T.arcs.pair x)) ?_
      ).resolve_left fun h2 => ?_).symm
    · rw [(hE' _).2, (hE' _).2, piece_pair h]
    · exact T.arcs.pair_ne x ((relabelEquiv e r).injective h2)
  · exact injective_spread h' ((hF' x).symm.trans (hR _).symm)
  · refine injective_spread h' ((hreg (h.base none) ?_).symm.trans (hR _).symm)
    rw [hgψ, hg0]
    exact h'.base none
  · refine Sym2.ext fun s => ?_
    obtain ⟨s, rfl⟩ := eR.surjective s
    rw [mem_sides_iff h', hL, hR, ← ψ.image_closure, ← image_inter ψ.injective, image_nonempty,
      ← mem_sides_iff h, Sym2.mem_map]
    exact ⟨fun hs => ⟨s, hs, rfl⟩, fun ⟨t, ht, e⟩ => eR.injective e ▸ ht⟩

/-- **Isotopic tangle diagrams have the same records**, up to the numbering of the crossings, of the
darts at each crossing, of the closed curves and of the regions. -/
theorem iso_of_isotopic (P : T.Drawing) (P' : T'.Drawing) (h : P.picture.Isotopic P'.picture) :
    T.Iso T' := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨L, R, h⟩ := P.isRecord
  obtain ⟨L', R', h'⟩ := P'.isRecord
  obtain ⟨e, r, eL, eR, h2, -⟩ := exists_renumbering h h' hψ
  exact ⟨e, r, eL, eR, h2⟩

end BarNatan.TangleDiagram.Drawing
