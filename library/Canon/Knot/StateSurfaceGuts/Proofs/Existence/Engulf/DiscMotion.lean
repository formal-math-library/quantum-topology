/-
Motions of the discs that carry chords into given sections.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.RimTrace
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Slab
import Canon.Lemmas.SkeinStructure.Guts.RimShift
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# Motions of the discs

Let each end of a chord be on an edge that a chosen section of a normal fibred submanifold meets,
the ends in the order of the sections.  The ends are carried affinely into the intervals of
their sections by a shift of the rim, the chords are then straightened relative to the rim, where
the sections are convex, and the motion dies out up the slabs.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_keepsSet_discs`: the motion.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P C C₀ : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The angles of the ends of the edges of the disc `i`, counted from `0`. -/
private def gridAngle (i : Fin m) (l : ℕ) : ℝ :=
  π * l / D.sides i

private theorem gridAngle_fst (i : Fin m) (j : ℕ) :
    π * (2 * (j : ℝ)) / D.sides i = D.gridAngle i (2 * j) := by
  simp [gridAngle]

private theorem gridAngle_snd (i : Fin m) (j : ℕ) :
    π * (2 * (j : ℝ) + 1) / D.sides i = D.gridAngle i (2 * j + 1) := by
  simp [gridAngle]

private theorem gridAngle_zero (i : Fin m) : D.gridAngle i 0 = 0 := by simp [gridAngle]

private theorem gridAngle_two_mul (i : Fin m) (hk : D.sides i ≠ 0) :
    D.gridAngle i (2 * D.sides i) = 2 * π := by
  have : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  simp only [gridAngle, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem gridAngle_lt (i : Fin m) (hk : D.sides i ≠ 0) {l l' : ℕ} :
    D.gridAngle i l < D.gridAngle i l' ↔ l < l' := by
  have hn : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  rw [gridAngle, gridAngle, div_lt_div_iff_of_pos_right hn,
    mul_lt_mul_iff_right₀ Real.pi_pos, Nat.cast_lt]

private theorem gridAngle_le (i : Fin m) (hk : D.sides i ≠ 0) {l l' : ℕ} :
    D.gridAngle i l ≤ D.gridAngle i l' ↔ l ≤ l' := by
  rw [← not_lt, ← not_lt (a := l'), gridAngle_lt i hk]

/-- The height of the power of a rim point. -/
private theorem im_rimPoint_pow (θ : ℝ) (n : ℕ) :
    (((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) ^ n).im = Real.sin (n * θ) := by
  simp only [rimPoint]
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

/-- The ends of the edges are at the grid. -/
private theorem exists_eq_rimPoint_of_mem_edgeEnds {i : Fin m} (hk : D.sides i ≠ 0)
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edgeEnds i) :
    ∃ l ≤ 2 * D.sides i, z = rimPoint (D.gridAngle i l) := by
  obtain ⟨j, θ, hθ, rfl⟩ := exists_mem_edgeArc ⟨hz.1, hz.2.symm.le⟩ hk
  have h0 : Real.sin ((D.sides i : ℕ) * θ) = 0 := (im_rimPoint_pow θ _).symm.trans hz.2
  obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.1 h0
  have hn : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hπ := Real.pi_pos
  rw [mem_Icc, div_le_iff₀ hn, le_div_iff₀ hn] at hθ
  have hq0 : ((2 * (j : ℕ) : ℤ) : ℝ) ≤ q := by
    push_cast
    refine le_of_mul_le_mul_left ?_ hπ
    linarith [hθ.1]
  have hq1 : (q : ℝ) ≤ ((2 * (j : ℕ) + 1 : ℤ) : ℝ) := by
    push_cast
    refine le_of_mul_le_mul_left ?_ hπ
    linarith [hθ.2]
  rw [Int.cast_le] at hq0 hq1
  have hj := j.isLt
  refine ⟨q.toNat, by omega, congrArg rimPoint ?_⟩
  have e : (q.toNat : ℝ) = (q : ℝ) := by
    have : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [gridAngle, e, eq_div_iff hn.ne']
  linarith

/-- The range of a gap is an arc of the rim. -/
private theorem range_gapArc (i : Fin m) (j : Fin (D.sides i)) :
    range (D.gapArc i j) =
      rimPoint '' Icc (D.gridAngle i (2 * j + 1)) (D.gridAngle i (2 * j + 2)) := by
  have hn : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hπ := Real.pi_pos
  simp only [gridAngle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨π * (2 * ((j : ℕ) : ℝ) + 1 + (t : ℝ)) / D.sides i, ⟨?_, ?_⟩, rfl⟩
    · refine div_le_div_of_nonneg_right ?_ hn.le
      nlinarith [t.2.1]
    · refine div_le_div_of_nonneg_right ?_ hn.le
      nlinarith [t.2.2]
  · rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
    rw [div_le_iff₀ hn] at h0
    rw [le_div_iff₀ hn] at h1
    refine ⟨⟨θ * D.sides i / π - (2 * ((j : ℕ) : ℝ) + 1), ?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, le_div_iff₀ hπ]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hπ]
      linarith
    · show rimPoint _ = rimPoint θ
      congr 1
      field_simp
      ring

/-- A map of the rim that is increasing in the angle keeps an arc between fixed angles. -/
private theorem image_rim_arc (Φ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1)
    (hΦ : Function.Surjective Φ) {φ : ℝ → ℝ} (hm : StrictMono φ) (h0 : φ 0 = 0)
    (h1 : φ (2 * π) = 2 * π) (hrim : ∀ θ ∈ Icc 0 (2 * π), Φ (rimPoint θ) = rimPoint (φ θ))
    (hn : ∀ z, ‖(Φ z : ℂ)‖ = 1 → ‖(z : ℂ)‖ = 1) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 2 * π)
    (ha : φ a = a) (hb : φ b = b) :
    Φ '' (rimPoint '' Icc a b) = rimPoint '' Icc a b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨φ θ, ⟨ha ▸ hm.monotone hθ.1, hb ▸ hm.monotone hθ.2⟩,
      (hrim θ ⟨ha0.trans hθ.1, hθ.2.trans hb1⟩).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases hy.2.eq_or_lt with rfl | hyb
    · exact ⟨_, ⟨y, hy, rfl⟩, by rw [hrim y ⟨ha0.trans hy.1, hb1⟩, hb]⟩
    obtain ⟨z, hz⟩ := hΦ (rimPoint y)
    have hz1 : ‖(z : ℂ)‖ = 1 := hn z (by rw [hz]; exact Circle.norm_coe _)
    obtain ⟨θ, hθ, hzθ⟩ := exists_eq_polar (z : ℂ)
    obtain rfl : z = rimPoint θ := Subtype.ext (by rw [hzθ, hz1]; simp [rimPoint])
    rw [hrim θ (Ico_subset_Icc_self hθ)] at hz
    have e : φ θ = y := eq_of_exp_eq ⟨h0 ▸ hm.monotone hθ.1, h1 ▸ hm hθ.2⟩
      ⟨ha0.trans hy.1, hyb.trans_le hb1⟩ (Circle.coe_injective (Subtype.ext_iff.1 hz :))
    refine ⟨_, ⟨θ, ⟨?_, ?_⟩, rfl⟩, by rw [hrim θ (Ico_subset_Icc_self hθ), e]⟩
    · exact hm.le_iff_le.1 (by rw [ha, e]; exact hy.1)
    · exact hm.le_iff_le.1 (by rw [hb, e]; exact hy.2)

/-- Isotopies of the discs fixing the ends of the edges die out up the slabs. -/
private theorem exists_keepsSet_damped [T2Space X] (hX : IsPared P)
    (Θ : Fin m → C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
    (h0 : ∀ i z, Θ i (0, z) = z) (hh : ∀ i r, IsHomeomorph fun z => Θ i (r, z))
    (hend : ∀ i r, ∀ z ∈ D.edgeEnds i, Θ i (r, z) = z) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ i z (t : ℝ), |t| ≤ 1 → h 1 (D.slab i (z, t)) = D.slab i (Θ i (1, z), t)) ∧
      ∀ y, (∀ i, y ∉ D.slab i '' {p | |p.2| < 2}) → h 1 y = y := by
  classical
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let E : ∀ i, (I × closedBall (0 : ℂ) 1) ≃ₜ (I × closedBall (0 : ℂ) 1) := fun i =>
    IsHomeomorph.homeomorph (fun x => (x.1, Θ i x))
      (isHomeomorph_iff_continuous_bijective.2
        ⟨continuous_fst.prodMk (Θ i).continuous, fun x y h => by
          obtain ⟨r, z⟩ := x
          obtain ⟨r', z'⟩ := y
          obtain ⟨rfl, h2⟩ := Prod.mk.inj h
          exact congrArg (Prod.mk r) ((hh i r).injective h2), fun y => by
          obtain ⟨z, hz⟩ := (hh i y.1).surjective y.2
          exact ⟨(y.1, z), Prod.ext rfl hz⟩⟩)
  have hE : ∀ i x, E i x = (x.1, Θ i x) := fun i x => rfl
  have hE1 : ∀ i y, ((E i).symm y).1 = y.1 := fun i y => by
    have := congrArg Prod.fst ((hE i ((E i).symm y)).symm.trans ((E i).apply_symm_apply y))
    exact this
  let lam : I → ℝ → I := fun s t => s * projIcc 0 1 zero_le_one (2 - |t|)
  have hlam : Continuous fun p : I × ℝ => lam p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let G : Fin m → I → SlabModel ≃ₜ SlabModel := fun i s =>
    { toFun := fun p => (Θ i (lam s p.2, p.1), p.2)
      invFun := fun p => (((E i).symm (lam s p.2, p.1)).2, p.2)
      left_inv := fun p => by
        refine Prod.ext ?_ rfl
        show ((E i).symm (lam s p.2, Θ i (lam s p.2, p.1))).2 = p.1
        rw [← hE i (lam s p.2, p.1), (E i).symm_apply_apply]
      right_inv := fun p => by
        refine Prod.ext ?_ rfl
        show Θ i (lam s p.2, ((E i).symm (lam s p.2, p.1)).2) = p.1
        have e := (hE i ((E i).symm (lam s p.2, p.1))).symm.trans ((E i).apply_symm_apply _)
        have e1 := hE1 i (lam s p.2, p.1)
        have e2 := congrArg Prod.snd e
        convert e2 using 2
        exact Prod.ext e1.symm rfl
      continuous_toFun := ((Θ i).continuous.comp ((hlam.comp
        (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)).prodMk continuous_snd
      continuous_invFun := (continuous_snd.comp ((E i).symm.continuous.comp ((hlam.comp
        (continuous_const.prodMk continuous_snd)).prodMk continuous_fst))).prodMk continuous_snd }
  have hG : ∀ i s p, G i s p = (Θ i (lam s p.2, p.1), p.2) := fun i s p => rfl
  have hfar : ∀ i s (p : SlabModel), 2 ≤ |p.2| → G i s p = p := fun i s p hp => by
    have : lam s p.2 = 0 := by
      show s * _ = 0
      rw [projIcc_of_le_left _ (by linarith), show (⟨0, _⟩ : I) = 0 from rfl, mul_zero]
    rw [hG, this, h0]
  let W : Set SlabModel := univ ×ˢ Icc (-2) 2
  have hW : IsCompact W := isCompact_univ.prod isCompact_Icc
  have hout : ∀ i s, ∀ p ∉ W, G i s p = p := fun i s p hp => hfar i s p <| by
    by_contra! h
    exact hp ⟨trivial, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  have hone : ∀ i, ∃ H : I → X ≃ₜ X, KeepsSet P H ∧
      (∀ s p, H s (D.slab i p) = D.slab i (G i s p)) ∧ ∀ s, ∀ x ∉ D.slab i '' W, H s x = x :=
    fun i => exists_keepsSet_slab hX.isClosed hX.subset_boundary i
      ((((Θ i).continuous.comp ((hlam.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))
      (Homeomorph.ext fun p => by
        rw [hG, show lam 0 p.2 = 0 from zero_mul _, h0]
        rfl) hW (hout i)
      fun s p hp => hend i _ p.1 hp
  choose H hH hHs hHout using hone
  have key : ∀ s : Finset (Fin m), ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      (∀ i ∈ s, ∀ u p, h u (D.slab i p) = D.slab i (G i u p)) ∧
      ∀ u x, (∀ i ∈ s, x ∉ D.slab i '' W) → h u x = x := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact ⟨fun _ => Homeomorph.refl X, ⟨continuous_snd, rfl, fun t => image_id _⟩, by simp,
        fun _ _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨h, hk, hs, hx⟩ := ih
      refine ⟨fun u => (h u).trans (H a u), hk.trans (hH a), fun i hi u p => ?_, fun u x hxs => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Homeomorph.trans_apply, hx u _ fun l hl hm => slab_notMem_range
            (ne_of_mem_of_not_mem hl ha).symm p (image_subset_range _ _ hm), hHs]
        · rw [Homeomorph.trans_apply, hs i hi, hHout a u _ fun hm => slab_notMem_range
            (ne_of_mem_of_not_mem hi ha) _ (image_subset_range _ _ hm)]
      · rw [Homeomorph.trans_apply, hx u x fun l hl => hxs l (Finset.mem_insert_of_mem hl),
          hHout a u x (hxs a (Finset.mem_insert_self a s))]
  obtain ⟨h, hk, hs, hx⟩ := key Finset.univ
  refine ⟨h, hk, fun i z t ht => ?_, fun y hy => ?_⟩
  · have : lam 1 t = 1 := by
      show 1 * _ = 1
      rw [projIcc_of_right_le _ (by linarith), one_mul]
      rfl
    rw [hs i (Finset.mem_univ i), hG, this]
  · by_cases hr : ∃ i, y ∈ range (D.slab i)
    · obtain ⟨i, p, rfl⟩ := hr
      rw [hs i (Finset.mem_univ i), hfar i 1 p (le_of_not_gt fun h' => hy i ⟨p, h', rfl⟩)]
    · exact hx 1 y fun i _ hm => hr ⟨i, image_subset_range _ _ hm⟩

namespace ThinPosition

/-- **The motion of one disc.** -/
private theorem exists_isotopy_disc (T₀ : D.ThinPosition C₀) (hD : D.IsPrime)
    {S : Set X} (K : Chords D S) (w : Fin K.count → closedBall (0 : ℂ) 1)
    (hw : ∀ k u, u = 0 ∨ u = 1 → ∀ j, K.chord k u ∈ D.edgeArc (K.disc k) j →
      j ∈ D.meetingEdges C₀ (K.disc k) (w k))
    (hord : ∀ (i : Fin m) (j : Fin (D.sides i)) (k k' : Fin K.count) (u u' : I) (θ θ' φ φ' : ℝ),
      K.disc k = i → K.disc k' = i →
      {θ, θ', φ, φ'} ⊆ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i) →
      K.chord k u = rimPoint θ → K.chord k' u' = rimPoint θ' → θ < θ' →
      rimPoint φ ∈ connectedComponentIn (D.middleTrace C₀ i) (w k) →
      rimPoint φ' ∈ connectedComponentIn (D.middleTrace C₀ i) (w k') →
      φ ≤ φ' ∨ w k' ∈ connectedComponentIn (D.middleTrace C₀ i) (w k)) (i : Fin m) :
    ∃ Θ : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      (∀ z, Θ (0, z) = z) ∧ (∀ r, IsHomeomorph fun z => Θ (r, z)) ∧
      (∀ r, ∀ z ∈ D.edgeEnds i, Θ (r, z) = z) ∧
      (∀ j, (fun z => Θ (1, z)) '' D.edgeArc i j = D.edgeArc i j ∧
        (fun z => Θ (1, z)) '' range (D.gapArc i j) = range (D.gapArc i j)) ∧
      ∀ k u, K.disc k = i →
        Θ (1, K.chord k u) ∈ connectedComponentIn (D.middleTrace C₀ i) (w k) ∧
          D.slab i (Θ (1, K.chord k u), 0) ∈ interior C₀ := by
  classical
  have hk : D.sides i ≠ 0 := by have := hD.two_le_sides i; omega
  let g := D.gridAngle i
  let ι := {p : Fin K.count × Bool // K.disc p.1 = i}
  let e : ι → closedBall (0 : ℂ) 1 := fun p => K.chord p.1.1 (if p.1.2 then 1 else 0)
  -- the angle and the edge of an end
  have hang : ∀ p : ι, ∃ (j : Fin (D.sides i)) (θ : ℝ),
      g (2 * j) < θ ∧ θ < g (2 * j + 1) ∧ e p = rimPoint θ := by
    rintro ⟨⟨k, b⟩, rfl⟩
    have hu : (if b then (1 : I) else 0) = 0 ∨ (if b then (1 : I) else 0) = 1 := by
      cases b <;> simp
    have him := K.im_pos k _ hu
    obtain ⟨j, θ, hθ, he⟩ := exists_mem_edgeArc (D := D) (i := K.disc k)
      ⟨(K.norm_chord k _).2 hu, him.le⟩ hk
    rw [← he, im_rimPoint_pow] at him
    have hne : ∀ l : ℕ, θ ≠ g l := fun l hl => by
      refine him.ne' ?_
      have hn : (D.sides (K.disc k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
      rw [hl, show ((D.sides (K.disc k) : ℕ) : ℝ) * g l = (l : ℝ) * π by
        simp only [g, gridAngle]; field_simp]
      exact Real.sin_nat_mul_pi l
    rw [gridAngle_fst, gridAngle_snd, mem_Icc] at hθ
    exact ⟨j, θ, hθ.1.lt_of_ne (hne _).symm, hθ.2.lt_of_ne (hne _), he.symm⟩
  choose J ang hlo hhi he using hang
  have hinj : Function.Injective ang := fun p q h => by
    have hpq : e p = e q := by rw [he, he, h]
    obtain ⟨⟨k, b⟩, hp⟩ := p
    obtain ⟨⟨l, c⟩, hq⟩ := q
    obtain rfl : k = l := by
      by_contra hne
      exact disjoint_left.1 (K.disjoint_chord hne (hp.trans hq.symm)) (mem_range_self _)
        ⟨_, hpq.symm⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    have := (K.isEmbedding_chord k).injective hpq
    revert this
    cases b <;> cases c <;> simp
  -- the intervals of the targets
  let comp : Fin K.count → Set (closedBall (0 : ℂ) 1) := fun k =>
    connectedComponentIn (D.middleTrace C₀ i) (w k)
  let good : Fin (D.sides i) → Set (closedBall (0 : ℂ) 1) → ℝ × ℝ → Prop := fun j Q x =>
    g (2 * j) ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ g (2 * j + 1) ∧ rimPoint x.1 ∈ Q ∧ rimPoint x.2 ∈ Q
  let iv : ι → ℝ × ℝ := fun p => Classical.epsilon (good (J p) (comp p.1.1))
  have hiv : ∀ p, good (J p) (comp p.1.1) (iv p) := by
    intro p
    have hmem : e p ∈ D.edgeArc i (J p) := ⟨ang p, by
      rw [gridAngle_fst, gridAngle_snd]
      exact ⟨(hlo p).le, (hhi p).le⟩, (he p).symm⟩
    obtain ⟨⟨k, b⟩, rfl⟩ := p
    obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := T₀.exists_lt_mem_component
      (hw k (if b then 1 else 0) (by cases b <;> simp) _ hmem)
    rw [gridAngle_fst] at h1
    rw [gridAngle_snd] at h3
    exact Classical.epsilon_spec (p := good _ (comp k)) ⟨(x, y), h1, h2, h3, h4, h5⟩
  have hlen : ∀ p : ι, 0 < g (2 * J p + 1) - g (2 * J p) := fun p =>
    sub_pos.2 ((hlo p).trans (hhi p))
  let tgt : ι → ℝ := fun p => (iv p).1 + ((iv p).2 - (iv p).1) *
    ((ang p - g (2 * J p)) / (g (2 * J p + 1) - g (2 * J p)))
  have htgt : ∀ p, (iv p).1 < tgt p ∧ tgt p < (iv p).2 := fun p => by
    obtain ⟨-, h2, -, -, -⟩ := hiv p
    have hq : (ang p - g (2 * J p)) / (g (2 * J p + 1) - g (2 * J p)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.2 (hlo p)) (hlen p), by
        rw [div_lt_one (hlen p)]; linarith [hhi p]⟩
    constructor
    · have := mul_pos (sub_pos.2 h2) hq.1
      linarith
    · have := mul_lt_mul_of_pos_left hq.2 (sub_pos.2 h2)
      rw [mul_one] at this
      linarith
  have htgt' : ∀ p, g (2 * J p) < tgt p ∧ tgt p < g (2 * J p + 1) := fun p =>
    ⟨(hiv p).1.trans_lt (htgt p).1, (htgt p).2.trans_le (hiv p).2.2.1⟩
  have hmono : ∀ p q : ι, ang p < ang q → tgt p < tgt q := by
    intro p q hpq
    rcases lt_trichotomy (J p : ℕ) (J q) with hj | hj | hj
    · exact (htgt' p).2.trans_le (((gridAngle_le i hk).2 (by omega)).trans (htgt' q).1.le)
    · replace hj : J p = J q := Fin.ext hj
      rcases eq_or_ne (comp p.1.1) (comp q.1.1) with hc | hc
      · have hi : iv p = iv q := by simp only [iv, hj, hc]
        have h2 := (hiv q).2.1
        simp only [tgt, hj, hi]
        gcongr
        exact hj ▸ hlen p
      · have hsub : ∀ x, g (2 * J q) ≤ x → x ≤ g (2 * J q + 1) →
            x ∈ Icc (π * (2 * ((J q : ℕ) : ℝ)) / D.sides i)
              (π * (2 * ((J q : ℕ) : ℝ) + 1) / D.sides i) := fun x h h' => by
          rw [gridAngle_fst, gridAngle_snd]
          exact ⟨h, h'⟩
        obtain ⟨p1, p2, p3, -, p5⟩ := hiv p
        obtain ⟨q1, q2, q3, q4, -⟩ := hiv q
        rw [hj] at p1 p3
        have hp0 := hlo p
        have hp1 := hhi p
        rw [hj] at hp0 hp1
        rcases hord i (J q) p.1.1 q.1.1 _ _ (ang p) (ang q) (iv p).2 (iv q).1 p.2 q.2
          (by
            simp only [insert_subset_iff, singleton_subset_iff]
            exact ⟨hsub _ hp0.le hp1.le, hsub _ (hlo q).le (hhi q).le, hsub _ (p1.trans p2.le) p3,
              hsub _ q1 (q2.le.trans q3)⟩)
          (he p) (he q) hpq p5 q4 with h | h
        · exact (htgt p).2.trans_le (h.trans (htgt q).1.le)
        · exact absurd (connectedComponentIn_eq h) hc
    · exact absurd ((hhi q).trans_le (((gridAngle_le i hk).2 (by omega)).trans (hlo p).le))
        hpq.not_gt
  -- the shift of the rim
  let t : ℝ → ℝ := fun x => if h : ∃ p, ang p = x then tgt h.choose else x
  have htp : ∀ p, t (ang p) = tgt p := fun p => by
    have h : ∃ q, ang q = ang p := ⟨p, rfl⟩
    simp only [t, dif_pos h]
    rw [hinj h.choose_spec]
  have htg : ∀ l : ℕ, t (g l) = g l := fun l => dif_neg <| by
    rintro ⟨p, hp⟩
    have h1 := hlo p
    have h2 := hhi p
    rw [hp, gridAngle_lt i hk] at h1 h2
    omega
  let s : Finset ℝ := Finset.univ.image ang ∪ (Finset.Ioo 0 (2 * D.sides i)).image g
  have hs : ∀ x ∈ s, (∃ p, ang p = x) ∨ ∃ l, 0 < l ∧ l < 2 * D.sides i ∧ g l = x := by
    intro x hx
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_Ioo] at hx
    exact hx.imp_right fun ⟨l, hl, h⟩ => ⟨l, hl.1, hl.2, h⟩
  have h2π : g (2 * D.sides i) = 2 * π := gridAngle_two_mul i hk
  have hg0 : g 0 = 0 := gridAngle_zero i
  have hbox : ∀ (p : ι) (x : ℝ), g (2 * J p) < x → x < g (2 * J p + 1) → x ∈ Ioo 0 (2 * π) :=
    fun p x h h' => ⟨hg0 ▸ ((gridAngle_le i hk).2 (Nat.zero_le _)).trans_lt h,
      h2π ▸ h'.trans_le ((gridAngle_le i hk).2 (by have := (J p).isLt; omega))⟩
  have hgbox : ∀ l : ℕ, 0 < l → l < 2 * D.sides i → g l ∈ Ioo 0 (2 * π) := fun l h h' =>
    ⟨hg0 ▸ (gridAngle_lt i hk).2 h, h2π ▸ (gridAngle_lt i hk).2 h'⟩
  obtain ⟨F, φ, hF0, hFh, hFn, hφm, hφ0, hφ1, hφs, hFφ⟩ := exists_isotopy_rimShift s t
    (fun x hx => by
      rcases hs x hx with ⟨p, rfl⟩ | ⟨l, h, h', rfl⟩
      exacts [hbox p _ (hlo p) (hhi p), hgbox l h h'])
    (fun x hx => by
      rcases hs x hx with ⟨p, rfl⟩ | ⟨l, h, h', rfl⟩
      · rw [htp]
        exact hbox p _ (htgt' p).1 (htgt' p).2
      · rw [htg]
        exact hgbox l h h')
    (by
      intro x hx y hy hxy
      rcases hs x hx with ⟨p, rfl⟩ | ⟨l, -, -, rfl⟩ <;>
        rcases hs y hy with ⟨q, rfl⟩ | ⟨l', -, -, rfl⟩
      · rw [htp, htp]
        exact hmono p q hxy
      · rw [htp, htg]
        have : 2 * (J p : ℕ) < l' := (gridAngle_lt i hk).1 ((hlo p).trans hxy)
        exact (htgt' p).2.trans_le ((gridAngle_le i hk).2 this)
      · rw [htp, htg]
        have : l < 2 * (J q : ℕ) + 1 := (gridAngle_lt i hk).1 (hxy.trans (hhi q))
        exact ((gridAngle_le i hk).2 (Nat.lt_succ_iff.1 this)).trans_lt (htgt' q).1
      · rwa [htg, htg])
  have hφg : ∀ l ≤ 2 * D.sides i, φ (g l) = g l := fun l hl => by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · rw [hg0, hφ0]
    rcases hl.lt_or_eq with h' | rfl
    · rw [hφs _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem g (Finset.mem_Ioo.2 ⟨h, h'⟩))), htg]
    · rw [h2π, hφ1]
  have hFrim : ∀ r, ∀ θ ∈ Icc 0 (2 * π),
      F (r, rimPoint θ) = rimPoint (θ + r * (φ θ - θ)) :=
    fun r θ hθ => Subtype.ext (hFφ r _ θ hθ rfl)
  let F₁ := (hFh 1).homeomorph _
  have hF₁ : ∀ z, F₁ z = F (1, z) := fun z => rfl
  have hF1 : ∀ θ ∈ Icc 0 (2 * π), F₁ (rimPoint θ) = rimPoint (φ θ) := fun θ hθ => by
    rw [hF₁, hFrim 1 θ hθ]
    simp
  -- straightening relative to the rim
  have hFend : ∀ p : ι, F₁ (e p) = rimPoint (tgt p) := fun p => by
    rw [he, hF1 _ (Ioo_subset_Icc_self (hbox p _ (hlo p) (hhi p))),
      hφs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem ang (Finset.mem_univ p))), htp]
  let κ := {k : Fin K.count // K.disc k = i}
  let en := Fintype.equivFin κ
  obtain ⟨Ψ, hΨ, hΨl⟩ := exists_homeomorph_chords
    (fun j => (F₁ : C(_, _)).comp (K.chord (en.symm j).1))
    (fun j => F₁.isEmbedding.comp (K.isEmbedding_chord _))
    (fun j u => by
      show ‖(F (1, _) : ℂ)‖ = 1 ↔ _
      rw [hFn]
      exact K.norm_chord _ u)
    (fun j j' h => by
      show Disjoint (range (F₁ ∘ K.chord _)) (range (F₁ ∘ K.chord _))
      rw [range_comp, range_comp, disjoint_image_iff F₁.injective]
      exact K.disjoint_chord (fun h' => h (en.symm.injective (Subtype.ext h')))
        ((en.symm j).2.trans (en.symm j').2.symm))
  let G := Ψ.trans (T₀.chords.straight i).symm
  have hG : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → G z = z := fun z hz => by
    show (T₀.chords.straight i).symm (Ψ z) = z
    rw [hΨ z hz]
    exact (Homeomorph.symm_apply_eq _).2 (T₀.chords.straight_rim i z hz).symm
  obtain ⟨A, hA0, hA1, hAh, hAr⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one G hG
  let Θ : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    A.comp ⟨fun x => (x.1, F x), continuous_fst.prodMk F.continuous⟩
  have hΘ : ∀ r z, Θ (r, z) = A (r, F (r, z)) := fun r z => rfl
  have hΘ1 : ∀ z, Θ (1, z) = G (F₁ z) := fun z => by rw [hΘ, hA1, hF₁]
  have hrim : ∀ θ ∈ Icc 0 (2 * π), G (F₁ (rimPoint θ)) = rimPoint (φ θ) := fun θ hθ => by
    rw [hF1 θ hθ]
    exact hG _ (Circle.norm_coe _)
  have hnorm : ∀ z, ‖(G (F₁ z) : ℂ)‖ = 1 → ‖(z : ℂ)‖ = 1 := fun z hz => by
    rwa [G.injective (hG _ hz), hF₁, hFn] at hz
  have harc : ∀ a b : ℕ, a ≤ 2 * D.sides i → b ≤ 2 * D.sides i →
      (fun z => Θ (1, z)) '' (rimPoint '' Icc (g a) (g b)) = rimPoint '' Icc (g a) (g b) :=
    fun a b ha hb => by
    simp only [hΘ1]
    exact image_rim_arc _ (G.surjective.comp F₁.surjective) hφm hφ0 hφ1 hrim hnorm
      (hg0 ▸ (gridAngle_le i hk).2 (Nat.zero_le a)) (h2π ▸ (gridAngle_le i hk).2 hb)
      (hφg a ha) (hφg b hb)
  refine ⟨Θ, fun z => by rw [hΘ, hA0, hF0], fun r => (hAh r).comp (hFh r), fun r z hz => ?_,
    fun j => ⟨?_, ?_⟩, fun k u hki => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := exists_eq_rimPoint_of_mem_edgeEnds hk hz
    rw [hΘ, hFrim r _ ⟨hg0 ▸ (gridAngle_le i hk).2 (Nat.zero_le l),
      h2π ▸ (gridAngle_le i hk).2 hl⟩, hAr r _ (Circle.norm_coe _), show D.gridAngle i l = g l
      from rfl, hφg l hl, sub_self, mul_zero, add_zero]
  · rw [edgeArc, gridAngle_fst, gridAngle_snd]
    exact harc _ _ (by omega) (by omega)
  · rw [range_gapArc]
    exact harc _ _ (by omega) (by omega)
  -- the straightened chord is in the convex section
  let p : Bool → ι := fun b => ⟨(k, b), hki⟩
  have hin : ∀ b, rimPoint (tgt (p b)) ∈ comp k ∧
      D.slab i (rimPoint (tgt (p b)), 0) ∈ interior C₀ := fun b => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hiv (p b)
    have hlo' : (iv (p b)).1 ∈ Icc (π * (2 * ((J (p b) : ℕ) : ℝ)) / D.sides i)
        (π * (2 * ((J (p b) : ℕ) : ℝ) + 1) / D.sides i) := by
      rw [gridAngle_fst, gridAngle_snd]
      exact ⟨h1, h2.le.trans h3⟩
    have hhi' : (iv (p b)).2 ∈ Icc (π * (2 * ((J (p b) : ℕ) : ℝ)) / D.sides i)
        (π * (2 * ((J (p b) : ℕ) : ℝ) + 1) / D.sides i) := by
      rw [gridAngle_fst, gridAngle_snd]
      exact ⟨h1.trans h2.le, h3⟩
    exact ⟨((T₀.ordConnected_component_edge i (J (p b)) (w k)).out ⟨hlo', h4⟩ ⟨hhi', h5⟩
      ⟨(htgt _).1.le, (htgt _).2.le⟩).2, T₀.slab_mem_interior_of_between
      (insert_subset hlo' (singleton_subset_iff.2 hhi')) (htgt _).1 (htgt _).2 h4 h5⟩
  have hα : ∀ b, F₁ (K.chord k (if b then 1 else 0)) = rimPoint (tgt (p b)) :=
    fun b => hFend (p b)
  have hline : Ψ (F₁ (K.chord k u)) ∈ {z : closedBall (0 : ℂ) 1 |
      chordMap (rimPoint (tgt (p false))) (rimPoint (tgt (p true))) z = 0} := by
    have h := (hΨl (en ⟨k, hki⟩)).subset (mem_image_of_mem Ψ (mem_range_self u))
    simp only [Equiv.symm_apply_apply] at h
    rw [← hα false, ← hα true]
    exact h
  have hne : (rimPoint (tgt (p false)) : ℂ) ≠ rimPoint (tgt (p true)) := fun h => by
    rw [← hα false, ← hα true] at h
    exact zero_ne_one (α := I)
      ((K.isEmbedding_chord k).injective (F₁.injective (Subtype.ext h :)))
  have hstr : ∀ b, T₀.chords.straight i (rimPoint (tgt (p b))) = rimPoint (tgt (p b)) :=
    fun b => T₀.chords.straight_rim i _ (Circle.norm_coe _)
  have hseg := T₀.mem_component_of_straight_mem_segment (v := Θ (1, K.chord k u))
    (hin false).1 (hin true).1 (by
      rw [hstr, hstr, hΘ1, show T₀.chords.straight i (G (F₁ (K.chord k u))) =
        Ψ (F₁ (K.chord k u)) from (T₀.chords.straight i).apply_symm_apply _]
      exact (setOf_chordMap_eq_zero (Circle.norm_coe _) (Circle.norm_coe _) hne).subset
        ⟨(Ψ _).2, hline⟩)
  exact ⟨hseg.1, hseg.2 (fun hf => (hf : _ ∈ frontier C₀).2 (hin false).2)
    fun hf => (hf : _ ∈ frontier C₀).2 (hin true).2⟩

/-- **The discs carry chords into given sections.**  If every end of a chord is on an edge met
by the chord's section and the ends on one edge come in the order of their sections, a motion
keeping `P` that is a product in the slabs of height one and moves only those of height two
carries every chord into the inside of its section, each edge and gap onto itself. -/
theorem exists_keepsSet_discs [T2Space X] (T₀ : D.ThinPosition C₀) (hX : IsPared P) (hD : D.IsPrime)
    {S : Set X} (K : Chords D S) (w : Fin K.count → closedBall (0 : ℂ) 1)
    (hw : ∀ k u, u = 0 ∨ u = 1 → ∀ j, K.chord k u ∈ D.edgeArc (K.disc k) j →
      j ∈ D.meetingEdges C₀ (K.disc k) (w k))
    (hord : ∀ (i : Fin m) (j : Fin (D.sides i)) (k k' : Fin K.count) (u u' : I) (θ θ' φ φ' : ℝ),
      K.disc k = i → K.disc k' = i →
      {θ, θ', φ, φ'} ⊆ Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i) →
      K.chord k u = rimPoint θ → K.chord k' u' = rimPoint θ' → θ < θ' →
      rimPoint φ ∈ connectedComponentIn (D.middleTrace C₀ i) (w k) →
      rimPoint φ' ∈ connectedComponentIn (D.middleTrace C₀ i) (w k') →
      φ ≤ φ' ∨ w k' ∈ connectedComponentIn (D.middleTrace C₀ i) (w k)) :
    ∃ (h : I → X ≃ₜ X) (Φ : Fin m → (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)),
      KeepsSet P h ∧
      (∀ i z (t : ℝ), |t| ≤ 1 → h 1 (D.slab i (z, t)) = D.slab i (Φ i z, t)) ∧
      (∀ y, (∀ i, y ∉ D.slab i '' {p | |p.2| < 2}) → h 1 y = y) ∧
      (∀ i j, Φ i '' D.edgeArc i j = D.edgeArc i j ∧
        Φ i '' range (D.gapArc i j) = range (D.gapArc i j)) ∧
      ∀ k u, Φ (K.disc k) (K.chord k u) ∈
          connectedComponentIn (D.middleTrace C₀ (K.disc k)) (w k) ∧
        D.slab (K.disc k) (Φ (K.disc k) (K.chord k u), 0) ∈ interior C₀ := by
  choose Θ h0 hh hend harc hchord using T₀.exists_isotopy_disc hD K w hw hord
  obtain ⟨h, hk, hslab, hout⟩ := exists_keepsSet_damped hX Θ h0 hh hend
  exact ⟨h, fun i => (hh i 1).homeomorph _, hk, hslab, hout, harc,
    fun k u => hchord (K.disc k) k u rfl⟩

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
