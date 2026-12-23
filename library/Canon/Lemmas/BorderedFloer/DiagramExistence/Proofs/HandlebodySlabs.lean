/-
Slabs that cut the standard handlebody into a ball.
-/
import Canon.Lemmas.Topology.BallGluing
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Solid

/-!
# Slabs in the standard handlebody

The slots over the holes of the disc with holes, times the interval, are disjoint slabs of the
standard handlebody.  What is left outside them is the body times the interval, a ball, and the
boundary surface stays connected without their middle rims.

## Main results

* `Canon.HandlebodyModel.slot_mem_frontier_iff`: where the middle part of a slot meets the
  boundary of the disc with holes.
* `Canon.HandlebodyModel.exists_slabsInBody`: the slabs.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon.HandlebodyModel

variable {g : ℕ}

/-- The points strictly inside the outer circle and strictly outside the holes are interior. -/
theorem mem_interior_of_lt {z : ℂ} (h1 : z.re ^ 2 + z.im ^ 2 < radius g ^ 2)
    (h2 : ∀ j : Fin g, 1 < (z.re - centre j) ^ 2 + z.im ^ 2) : z ∈ interior (discWithHoles g) := by
  have hopen : IsOpen ({w : ℂ | w.re ^ 2 + w.im ^ 2 < radius g ^ 2} ∩
      ⋂ j : Fin g, {w : ℂ | 1 < (w.re - centre j) ^ 2 + w.im ^ 2}) :=
    (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop))
  refine interior_maximal ?_ hopen ⟨h1, mem_iInter.2 h2⟩
  rintro w ⟨hw, hw'⟩
  exact mem_discWithHoles_iff.2 ⟨le_of_lt hw, fun j => le_of_lt (mem_iInter.1 hw' j :)⟩

/-- A point of the outer circle is not interior. -/
theorem notMem_interior_of_eq_radius {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = radius g ^ 2) :
    z ∉ interior (discWithHoles g) := fun hz => by
  have hs : discWithHoles g ⊆ closedBall (0 : ℂ) (radius g) := sdiff_subset
  have h' := interior_mono hs hz
  rw [interior_closedBall _ radius_pos.ne', mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _)
    radius_pos.le, Complex.sq_norm, Complex.normSq_apply] at h'
  nlinarith

/-- A point of the circle of a hole is not interior. -/
theorem notMem_interior_of_eq_one {z : ℂ} {j : Fin g}
    (h : (z.re - centre j) ^ 2 + z.im ^ 2 = 1) : z ∉ interior (discWithHoles g) := fun hz => by
  have hs : discWithHoles g ⊆ (ball (centre j : ℂ) 1)ᶜ := fun w hw hb => by
    have := (mem_discWithHoles_iff.1 hw).2 j
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply] at hb
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at hb
    nlinarith
  have h' := interior_mono hs hz
  rw [interior_compl, closure_ball _ one_ne_zero, mem_compl_iff, mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at h'
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at h'
  exact h' (by nlinarith)

/-- A line over a hole leaves it on its circle. -/
theorem lowEnd_eq {s : ℝ} (hs : |s| ≤ 1) :
    (s * (1 + lean g * lowEnd g s)) ^ 2 + lowEnd g s ^ 2 = 1 := by
  set l := lowEnd g s
  have h0 : 0 ≤ l := lowEnd_nonneg hs
  refine le_antisymm (not_lt.1 fun hlt => ?_) ((lowEnd_iff hs h0).2 le_rfl)
  rcases h0.eq_or_lt with h | h
  · rw [← h] at hlt
    nlinarith [(sq_le_one_iff_abs_le_one s).2 hs]
  · have he : ∀ᶠ y in 𝓝[<] l, 1 < (s * (1 + lean g * y)) ^ 2 + y ^ 2 :=
      ((by fun_prop : Continuous fun y : ℝ => (s * (1 + lean g * y)) ^ 2 + y ^ 2).continuousAt
        |>.eventually (eventually_gt_nhds hlt)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy1, hy2, hy3⟩ := (he.and (((eventually_gt_nhds h).filter_mono
      nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
    exact absurd ((lowEnd_iff hs hy2.le).1 hy1.le) (not_le.2 hy3)

/-- A line over a hole leaves the disc on the outer circle. -/
theorem highEnd_eq (j : Fin g) {s : ℝ} (hs : |s| ≤ 1) :
    lineX j s (highEnd j s) ^ 2 + highEnd j s ^ 2 = radius g ^ 2 := by
  set h := highEnd j s
  have h0 : 0 ≤ h := le_trans (by norm_num) (three_halves_le_highEnd j hs)
  refine le_antisymm ((highEnd_iff j hs h0).2 le_rfl) (not_lt.1 fun hlt => ?_)
  have he : ∀ᶠ y in 𝓝[>] h, lineX j s y ^ 2 + y ^ 2 < radius g ^ 2 :=
    ((by unfold lineX; fun_prop : Continuous fun y : ℝ => lineX j s y ^ 2 + y ^ 2).continuousAt
      |>.eventually (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, hy1, hy2⟩ := (he.and eventually_mem_nhdsWithin).exists
  exact absurd ((highEnd_iff j hs (h0.trans (le_of_lt hy2))).1 hy1.le) (not_le.2 hy2)

/-- A slot meets the boundary of the disc with holes exactly at the two ends of its lines. -/
theorem slot_mem_frontier_iff (j : Fin g) {s τ : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) :
    slot j s τ ∈ frontier (discWithHoles g) ↔ |τ| = 1 := by
  rw [(isClosed_discWithHoles g).frontier_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨-, hni⟩
    by_contra hne
    obtain ⟨t1, t2⟩ := abs_lt.1 (lt_of_le_of_ne hτ hne)
    have hlh := lowEnd_lt_highEnd j hs
    have hlo : lowEnd g s < slotHeight j s τ := by
      simp only [slotHeight]; nlinarith
    have hhi : slotHeight j s τ < highEnd j s := by
      simp only [slotHeight]; nlinarith
    have hl0 := lowEnd_nonneg (g := g) hs
    have hhe := highEnd_eq j hs
    refine hni (mem_interior_of_lt ?_ fun i => ?_)
    · simp only [slot, lineX] at hhe ⊢
      set y := slotHeight j s τ
      set h := highEnd j s
      obtain ⟨h3, hR⟩ := centre_bounds j
      obtain ⟨s1, s2⟩ := abs_le.1 hs
      have hy : 0 ≤ y := by linarith
      have hc : (centre j + s) ^ 2 < radius g ^ 2 := by nlinarith
      have e1 : h * ((centre j + s * (1 + lean g * y)) ^ 2 + y ^ 2) ≤
          (h - y) * (centre j + s) ^ 2 + y * radius g ^ 2 := by
        have hq : 0 ≤ y * h * (h - y) * ((s * lean g) ^ 2 + 1) :=
          mul_nonneg (mul_nonneg (mul_nonneg hy (hy.trans hhi.le)) (sub_nonneg.2 hhi.le))
            (by positivity)
        linear_combination hq + y * hhe
      nlinarith [mul_pos (sub_pos.2 hhi) (sub_pos.2 hc)]
    · rcases eq_or_ne i j with rfl | hne'
      · have hle := lowEnd_eq (g := g) hs
        simp only [slot, lineX, add_sub_cancel_left]
        set y := slotHeight i s τ
        set l := lowEnd g s
        have e : (s * (1 + lean g * l)) ^ 2 ≤ (s * (1 + lean g * y)) ^ 2 := by
          rw [mul_pow, mul_pow]
          gcongr
          · have := mul_nonneg (lean_pos (g := g)).le hl0
            linarith
          · exact lean_pos.le
        nlinarith [mul_pos (sub_pos.2 hlo) (show 0 < y + l by linarith)]
      · have h3 := three_le_abs_centre_sub hne'.symm
        have h4 := abs_offset_le j hs hτ
        have h5 : 7 / 4 ≤ |(slot j s τ).re - centre i| := by
          linarith [abs_sub_le (centre j) (slot j s τ).re (centre i),
            abs_sub_comm (centre j) (slot j s τ).re]
        nlinarith [sq_abs ((slot j s τ).re - centre i), sq_nonneg (slot j s τ).im]
  · intro hτ1
    refine ⟨slot_mem j hs hτ, ?_⟩
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hτ1 with rfl | rfl
    · refine notMem_interior_of_eq_radius ?_
      have e : slotHeight j s 1 = highEnd j s := by simp [slotHeight]
      simpa [slot, e] using highEnd_eq j hs
    · refine notMem_interior_of_eq_one (j := j) ?_
      have e : slotHeight j s (-1) = lowEnd g s := by simp [slotHeight]
      simpa [slot, lineX, e] using lowEnd_eq (g := g) hs

/-- The closed square carried onto the round disc. -/
theorem exists_squareMap :
    ∃ τ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
      |(τ z : ℝ × ℝ).1| = 1 ∨ (τ z : ℝ × ℝ).2 = 0 ∨ (τ z : ℝ × ℝ).2 = 1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_rectangle_closedBall (by norm_num : (-1 : ℝ) < 1)
    (zero_lt_one (α := ℝ))
  let L := Complex.orthonormalBasisOneI.repr
  let c : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype fun z => by simp
  refine ⟨c.symm.trans e.symm, fun z => ?_⟩
  have hn : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = ‖(c.symm z : ℂ)‖ :=
    (L.symm.norm_map (z : EuclideanSpace ℝ (Fin 2))).symm
  have := he (e.symm (c.symm z))
  rw [e.apply_symm_apply] at this
  rw [hn, ← this, abs_eq (zero_le_one (α := ℝ))]
  tauto

/-- The slab over a hole, in the parameters of the square. -/
def slab (τ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (j : Fin g) (w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) : ℂ × ℝ :=
  (slot j w.2 (τ w.1 : ℝ × ℝ).1, (τ w.1 : ℝ × ℝ).2)

/-- **Slabs cut the standard handlebody into a ball** and their middle rims leave its surface
connected. -/
theorem exists_slabsInBody (g : ℕ) :
    ∃ e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → ℂ × ℝ,
      SlabsInBody e (standardHandlebody g) (frontier (standardHandlebody g)) ∧
      (∀ z ∈ slabComplement e (standardHandlebody g),
        Nonempty (connectedComponentIn (slabComplement e (standardHandlebody g)) z ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      IsConnected (frontier (standardHandlebody g) \
        ⋃ i, e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0}) := by
  obtain ⟨τ, hτ⟩ := exists_squareMap
  set e : Fin g → _ → ℂ × ℝ := slab τ with hedef
  have hF : ∀ p : ℂ × ℝ, p ∈ frontier (standardHandlebody g) ↔ p.1 ∈ discWithHoles g ∧
      p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1 ∈ frontier (discWithHoles g) ∨ p.2 = 0 ∨ p.2 = 1) := by
    intro p
    rw [standardHandlebody, frontier_prod_eq, (isClosed_discWithHoles g).closure_eq,
      closure_Icc, frontier_Icc zero_le_one]
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨h1, h | h⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by simp [h], .inr (.inl h)⟩
      · exact ⟨h1, by simp [h], .inr (.inr h)⟩
      · exact ⟨(isClosed_discWithHoles g).frontier_subset h1, h2, .inl h1⟩
    · rintro ⟨h1, h2, h | h⟩
      · exact .inr ⟨h, h2⟩
      · exact .inl ⟨h1, h⟩
  have hρ : ∀ z, |(τ z : ℝ × ℝ).1| ≤ 1 := fun z => abs_le.2 (τ z).2.1
  have hmem : ∀ i w, e i w ∈ standardHandlebody g := fun i w =>
    ⟨slot_mem i (abs_le.2 w.2.2) (hρ w.1), (τ w.1).2.2⟩
  have hinj : ∀ {i j w w'}, e i w = e j w' → i = j ∧ w = w' := fun {i j w w'} h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, h3, h4⟩ :=
      slot_injective (abs_le.2 w.2.2) (hρ w.1) (abs_le.2 w'.2.2) (hρ w'.1) h1
    exact ⟨rfl, Prod.ext (τ.injective (Subtype.ext (Prod.ext h4 h2))) (Subtype.ext h3)⟩
  have hcont : ∀ i, Continuous (e i) := fun i =>
    Continuous.prodMk ((continuous_slot i).comp (by fun_prop :
      Continuous fun w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 =>
        ((w.2 : ℝ), (τ w.1 : ℝ × ℝ).1))) (by fun_prop)
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hslabs : SlabsInBody e (standardHandlebody g) (frontier (standardHandlebody g)) :=
    { isManifold := isTopologicalManifoldWithBoundary_standardHandlebody g
      isCompact := (isCompact_closedBall (0 : ℂ) (3 * g + 2)).of_isClosed_subset
        (isClosed_discWithHoles g) sdiff_subset |>.prod isCompact_Icc
      boundary_eq := image_manifoldBoundary_eq_frontier (by simp) (isClosed_standardHandlebody g)
      isEmbedding := fun i => ((hcont i).isClosedEmbedding fun w w' h => (hinj h).2).isEmbedding
      range_subset := fun i => range_subset_iff.2 (hmem i)
      mem_iff := fun i w => by
        rw [hτ, hF, ← slot_mem_frontier_iff i (abs_le.2 w.2.2) (hρ w.1)]
        exact ⟨fun h => h.2.2, fun h => ⟨(hmem i w).1, (hmem i w).2, h⟩⟩
      disjoint := fun i j hij => disjoint_left.2 fun p ⟨w, hw⟩ ⟨w', hw'⟩ =>
        hij (hinj (hw.trans hw'.symm)).1 }
  -- the preimage of a point of a slot
  have hpre : ∀ (i : Fin g) {s a t : ℝ}, |s| ≤ 1 → |a| ≤ 1 → t ∈ Icc (0 : ℝ) 1 →
      ∃ w, (w.2 : ℝ) = s ∧ e i w = (slot i s a, t) := fun i s a t hs ha ht =>
    ⟨(τ.symm ⟨(a, t), abs_le.1 ha, ht⟩, ⟨s, abs_le.1 hs⟩), rfl,
      by simp [hedef, slab]⟩
  have hcompl : slabComplement e (standardHandlebody g) = body g ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨z, t⟩
    simp only [slabComplement, Set.mem_sdiff, mem_iUnion, slabInterior, not_exists]
    constructor
    · rintro ⟨⟨hz, ht⟩, hout⟩
      refine ⟨⟨(mem_discWithHoles_iff.1 hz).1, fun j => not_lt.1 fun hlt => ?_⟩, ht⟩
      obtain ⟨s, a, hs, ha, rfl⟩ := exists_slot_eq hz hlt
      obtain ⟨w, hw, he⟩ := hpre j hs.le ha ht
      exact hout j ⟨w, show |(w.2 : ℝ)| < 1 by rwa [hw], he⟩
    · rintro ⟨hz, ht⟩
      refine ⟨⟨body_subset hz, ht⟩, fun j ⟨w, hw, he⟩ => ?_⟩
      have he1 : slot j w.2 (τ w.1 : ℝ × ℝ).1 = z := congrArg Prod.fst he
      have := (slot_mem_body_iff j (abs_le.2 w.2.2) (hρ w.1)).1 (he1 ▸ hz)
      exact absurd this (ne_of_lt hw)
  obtain ⟨ρ, -⟩ := exists_homeomorph_body (g := g)
  have hK : IsConnected (body g ×ˢ Icc (0 : ℝ) 1) := by
    have : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.1
        ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    exact isConnected_iff_connectedSpace.2 (ρ.symm.surjective.connectedSpace ρ.symm.continuous)
  refine ⟨e, hslabs, fun z hz => ?_, ?_⟩
  · rw [hcompl] at hz ⊢
    rw [hK.isPreconnected.connectedComponentIn hz]
    exact ⟨ρ⟩
  -- the surface off the rims
  set S := frontier (standardHandlebody g) \
    ⋃ i, e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0}
  have hSmem : ∀ p : ℂ × ℝ, p.1 ∈ discWithHoles g → p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 ∈ frontier (discWithHoles g) ∨ p.2 = 0 ∨ p.2 = 1) →
      (∀ j a, |a| ≤ 1 → p.1 ≠ slot j 0 a) → p ∈ S := fun p h1 h2 h3 h4 =>
    ⟨(hF p).2 ⟨h1, h2, h3⟩, fun hp => by
      obtain ⟨j, w, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hp
      exact h4 j _ (hρ w.1) (congrArg (fun s => slot j s (τ w.1 : ℝ × ℝ).1) hw)⟩
  have hoff : ∀ {z : ℂ}, z ∈ body g → ∀ j a, |a| ≤ 1 → z ≠ slot j 0 a := fun {z} hz j a ha h =>
    absurd ((slot_mem_body_iff j (by simp) ha).1 (h ▸ hz)) (by simp)
  have hbody : IsConnected (body g) := by
    have h := hK.image _ continuous_fst.continuousOn
    rwa [fst_image_prod _ (nonempty_Icc.2 zero_le_one)] at h
  set q₀ : ℂ := ⟨0, -radius g⟩
  have hq₀ : q₀ ∈ body g := ⟨by simp [q₀], fun j => by
    have h2 : (2 : ℝ) ≤ radius g := le_add_of_nonneg_left (by positivity)
    simp only [q₀, wall]
    split_ifs
    · have : √(1 - (0 - centre j) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (0 - centre j)])
      linarith
    · have := div_nonneg (sub_nonneg.2 (le_of_not_ge ‹_›)) (lean_pos (g := g)).le
      linarith⟩
  have hq₀' : q₀ ∈ frontier (discWithHoles g) := by
    rw [(isClosed_discWithHoles g).frontier_eq]
    exact ⟨body_subset hq₀, notMem_interior_of_eq_radius (by simp [q₀])⟩
  -- every point off the rims is joined inside to a point of the body, and that to the centre
  have hbase : ∀ (b : ℝ), b = 0 ∨ b = 1 → body g ×ˢ {b} ⊆ S := by
    rintro b hb ⟨z, t⟩ ⟨hz, ht⟩
    obtain rfl : t = b := ht
    exact hSmem _ (body_subset hz) (by rcases hb with rfl | rfl <;> simp) (.inr hb) (hoff hz)
  set A := (body g ×ˢ {(0 : ℝ)} ∪ {q₀} ×ˢ Icc (0 : ℝ) 1) ∪ body g ×ˢ {(1 : ℝ)}
  have hA : A ⊆ S := union_subset (union_subset (hbase 0 (.inl rfl))
    (by
      rintro ⟨z, t⟩ ⟨hz, ht⟩
      obtain rfl : z = q₀ := hz
      exact hSmem _ (body_subset hq₀) ht (.inl hq₀') (hoff hq₀))) (hbase 1 (.inr rfl))
  have hAc : IsPreconnected A := by
    refine IsPreconnected.union (q₀, 1) (.inr ⟨rfl, by simp⟩) ⟨hq₀, rfl⟩
      (IsPreconnected.union (q₀, 0) ⟨hq₀, rfl⟩ ⟨rfl, by simp⟩
        (hbody.isPreconnected.prod isPreconnected_singleton)
        (isPreconnected_singleton.prod isPreconnected_Icc))
      (hbody.isPreconnected.prod isPreconnected_singleton)
  have hjoin : ∀ z t, z ∈ body g → (z, t) ∈ S → ∃ J ⊆ S, (z, t) ∈ J ∧ (q₀, 0) ∈ J ∧
      IsPreconnected J := by
    intro z t hz hp
    obtain ⟨-, ht, h | h⟩ := (hF _).1 hp.1
    · refine ⟨{z} ×ˢ Icc (0 : ℝ) 1 ∪ A, union_subset ?_ hA, .inl ⟨rfl, ht⟩,
        .inr (.inl (.inl ⟨hq₀, rfl⟩)), ?_⟩
      · rintro ⟨z', t'⟩ ⟨hz', ht'⟩
        obtain rfl : z' = z := hz'
        exact hSmem _ (body_subset hz) ht' (.inl h) (hoff hz)
      · exact (isPreconnected_singleton.prod isPreconnected_Icc).union (z, 0)
          ⟨rfl, by simp⟩ (.inl (.inl ⟨hz, rfl⟩)) hAc
    · refine ⟨A, hA, ?_, .inl (.inl ⟨hq₀, rfl⟩), hAc⟩
      rcases h with rfl | rfl
      exacts [.inl (.inl ⟨hz, rfl⟩), .inr ⟨hz, rfl⟩]
  refine ⟨⟨(q₀, 0), hA (.inl (.inl ⟨hq₀, rfl⟩))⟩,
    isPreconnected_of_forall (q₀, (0 : ℝ)) fun p hp => ?_⟩
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, ht, hbd⟩ := (hF _).1 hp.1
  rcases (discWithHoles_eq (g := g)).le hz with hzb | hzs
  · obtain ⟨J, h1, h2, h3, h4⟩ := hjoin z t hzb hp
    exact ⟨J, h1, h3, h2, h4⟩
  obtain ⟨j, ⟨s, a⟩, ⟨hs, ha⟩, rfl⟩ := mem_iUnion.1 hzs
  simp only at hp hbd ⊢
  have hs0 : s ≠ 0 := fun h0 => hp.2 (by
    obtain ⟨w, hw, he⟩ := hpre j (abs_le.2 hs) (abs_le.2 ha) ht
    refine mem_iUnion.2 ⟨j, w, ⟨?_, hw.trans h0⟩, he⟩
    have := hslabs.mem_iff j w
    rw [he] at this
    exact this.1 hp.1)
  -- move along the slot to its wall
  obtain ⟨c, hc1, I, hI, hsI, hcI, hI0⟩ : ∃ c : ℝ, |c| = 1 ∧ ∃ I ⊆ Icc (-1 : ℝ) 1,
      s ∈ I ∧ c ∈ I ∧ (0 : ℝ) ∉ I ∧ IsPreconnected I := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · exact ⟨-1, by simp, Icc (-1) s, Icc_subset_Icc_right (by linarith [hs.2]), ⟨hs.1, le_rfl⟩,
        ⟨le_rfl, hs.1⟩, fun h' => by linarith [h'.2], isPreconnected_Icc⟩
    · exact ⟨1, by simp, Icc s 1, Icc_subset_Icc_left (by linarith [hs.1]), ⟨le_rfl, hs.2⟩,
        ⟨hs.2, le_rfl⟩, fun h' => by linarith [h'.1], isPreconnected_Icc⟩
  have hsub : (fun s' => (slot j s' a, t)) '' I ⊆ S := by
    rintro _ ⟨s', hs', rfl⟩
    refine hSmem _ (slot_mem j (abs_le.2 (hI hs')) (abs_le.2 ha)) ht ?_ fun i b hb h => ?_
    · refine hbd.imp_left fun h => ?_
      rwa [slot_mem_frontier_iff j (abs_le.2 (hI hs')) (abs_le.2 ha),
        ← slot_mem_frontier_iff j (abs_le.2 hs) (abs_le.2 ha)]
    · obtain ⟨-, rfl, -⟩ := slot_injective (abs_le.2 (hI hs')) (abs_le.2 ha) (by simp) hb h
      exact hI0.1 hs'
  obtain ⟨J, h1, h2, h3, h4⟩ := hjoin (slot j c a) t
    ((slot_mem_body_iff j hc1.le (abs_le.2 ha)).2 hc1) (hsub ⟨c, hcI, rfl⟩)
  refine ⟨(fun s' => (slot j s' a, t)) '' I ∪ J, union_subset hsub h1, .inr h3,
    .inl ⟨s, hsI, rfl⟩, (hI0.2.image _ ?_).union _ ⟨c, hcI, rfl⟩ h2 h4⟩
  exact (Continuous.prodMk ((continuous_slot j).comp (continuous_id.prodMk continuous_const))
    continuous_const).continuousOn

end Canon.HandlebodyModel
