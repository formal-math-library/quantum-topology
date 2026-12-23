/-
Windows of the bands of a system, as pieces.
-/
import Canon.Bridge.Proofs.Skein.Marked.BandSides
import Canon.Bridge.Proofs.Skein.Marked.Pieces
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle
import Canon.Lemmas.Skein.RibbonSurgery.Window

/-!
# Windows of bands

Every annulus of a system of bands has four windows of half the period, each a quarter further,
and every rectangle is its own window.  Windows are embedded rectangles, their sections are
sections of the bands, and near every middle point of a band some window contains all middle
points of the system.

## Main definitions and results

* `Skein.MarkedBridge.bandWindow`, with `windowBand` and `windowParam`.
* `Skein.MarkedBridge.exists_bandWindow`: a window around a point of a middle line.
* `Skein.MarkedBridge.linearIndependent_bandWindow`: framings transversal to windows.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The band of a window. -/
def windowBand : (Fin n × Fin 4) ⊕ Fin m → Fin n ⊕ Fin m :=
  Sum.map Prod.fst id

/-- The parameter of the band at a parameter of the window. -/
def windowParam : (Fin n × Fin 4) ⊕ Fin m → ℝ → ℝ
  | .inl (_, w), x => (w : ℝ) / 4 + x / 2
  | .inr _, x => x

/-- The windows of the bands. -/
def bandWindow (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (k : (Fin n × Fin 4) ⊕ Fin m) (p : ℝ × ℝ) : F × ℝ :=
  Sum.elim c a (windowBand k) (windowParam k p.1, p.2)

theorem windowParam_mem {k : (Fin n × Fin 4) ⊕ Fin m} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    windowParam k x ∈ coreDom (n := n) (m := m) (windowBand k) := by
  rcases k with ⟨i, w⟩ | j
  · exact mem_univ _
  · exact hx

/-- The parameters of a window are different points of the band. -/
theorem windowParam_inj {k : (Fin n × Fin 4) ⊕ Fin m} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1)
    (h : SameParam (windowBand k) (windowBand k) (windowParam k x) (windowParam k y)) : x = y := by
  rcases k with ⟨i, w⟩ | j
  · rcases h.2 with e | ⟨-, z, e⟩
    · simpa [windowParam] using e
    · simp only [windowParam] at e
      have h1 : |(z : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have h0 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      subst h0
      simp at e
      linarith
  · rcases h.2 with e | ⟨hl, -⟩
    · exact e
    · exact absurd hl (by simp [windowBand])

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
theorem bandWindow_inl (i : Fin n) (w : Fin 4) :
    bandWindow c a (.inl (i, w)) = c i ∘ fun p : ℝ × ℝ => ((w : ℝ) / 4 + p.1 / 2, p.2) := rfl

/-- Windows are immersed. -/
theorem isPiece_bandWindow (h : IsBandSystem thickeningModel c a)
    (k : (Fin n × Fin 4) ⊕ Fin m) : IsPiece (bandWindow c a k) := by
  rcases k with ⟨i, w⟩ | j
  · rw [bandWindow_inl]
    set A : ℝ × ℝ → ℝ × ℝ := fun p => ((w : ℝ) / 4 + p.1 / 2, p.2)
    have hA : ∀ p, HasFDerivAt A
        (((2 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      fun p => by
        have e : A = fun p : ℝ × ℝ => ((w : ℝ) / 4 + (2 : ℝ)⁻¹ * p.1, p.2) := by
          funext p; simp [A, div_eq_inv_mul]
        rw [e]
        exact ((hasFDerivAt_fst.const_mul (2 : ℝ)⁻¹).const_add _).prodMk hasFDerivAt_snd
    have hAs : ContDiff ℝ ∞ A :=
      (contDiff_const.add (contDiff_fst.div_const 2)).prodMk contDiff_snd
    refine ⟨((h.1.1 i).comp hAs.contMDiff).contMDiffOn, fun p hp => ?_⟩
    rw [mfderiv_comp_mfderivWithin p ((h.1.1 i).mdifferentiableAt (by simp))
      (hA p).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      (TangleStack.uniqueMDiffOn_bandRect p hp), mfderivWithin_eq_fderivWithin,
      (hA p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_rect p hp)]
    refine (h.1.2.2.1 i _ _ (abs_le.2 hp.2)).comp fun v v' e => ?_
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (mul_left_cancel₀ (by norm_num) e1) e2
  · exact ⟨h.2.1 j, h.2.2.1 j⟩

/-- Windows are embedded. -/
theorem injOn_bandWindow (h : IsBandSystem thickeningModel c a) (k : (Fin n × Fin 4) ⊕ Fin m) :
    InjOn (bandWindow c a k) bandRect := fun p hp q hq e => by
  obtain ⟨hs, ht⟩ := (h.elim_eq_iff (windowParam_mem hp.1) (windowParam_mem hq.1) hp.2 hq.2).1 e
  exact Prod.ext (windowParam_inj hp.1 hq.1 hs) ht

/-- Two sections of windows which meet are one section. -/
theorem bandWindow_agree (h : IsBandSystem thickeningModel c a)
    {k l : (Fin n × Fin 4) ⊕ Fin m} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (e : bandWindow c a k (x, s) = bandWindow c a l (y, t)) (r : ℝ) :
    bandWindow c a k (x, r) = bandWindow c a l (y, r) :=
  RibbonSurgery.elim_eq_of_sameParam h.1.2.1
    ((h.elim_eq_iff (windowParam_mem hx) (windowParam_mem hy) hs ht).1 e).1 r

/-- A section of a window is on the boundary exactly when its middle is. -/
theorem bandWindow_boundary_iff (h : IsBandSystem thickeningModel c a)
    (k : (Fin n × Fin 4) ⊕ Fin m) {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (𝓡∂ 2).IsBoundaryPoint (bandWindow c a k (x, s)).1 ↔
      (𝓡∂ 2).IsBoundaryPoint (bandWindow c a k (x, 0)).1 := by
  have key : ∀ t ∈ Icc (-1 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (bandWindow c a k (x, t)).1 ↔
      ∃ j, windowBand k = .inr j ∧ (windowParam k x = 0 ∨ windowParam k x = 1) := fun t ht =>
    TangleStack.mem_boundary_prod_real_iff.symm.trans
      (h.elim_mem_boundary_iff (windowParam_mem hx) ht)
  exact (key s hs).trans (key 0 (by norm_num)).symm

/-- A window whose middle reaches the boundary is a rectangle there at one of its ends. -/
theorem exists_of_bandWindow_boundary (h : IsBandSystem thickeningModel c a)
    {k : (Fin n × Fin 4) ⊕ Fin m} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hb : (𝓡∂ 2).IsBoundaryPoint (bandWindow c a k (x, 0)).1) :
    ∃ j, k = .inr j ∧ (x = 0 ∨ x = 1) := by
  obtain ⟨j, hj, he⟩ := (h.elim_mem_boundary_iff (windowParam_mem hx) (by norm_num)).1
    (TangleStack.mem_boundary_prod_real_iff.2 hb)
  rcases k with ⟨i, w⟩ | j'
  · simp [windowBand] at hj
  · exact ⟨j', rfl, he⟩

/-- The middle points of a system of bands. -/
def middleSet (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Set (F × ℝ) :=
  {y | ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, Sum.elim c a x (s, 0) = y}

/-- **A window around a point of a middle line**: it has the section there, and near the point
all middle points of the system are middle points of the window. -/
theorem exists_bandWindow [T2Space F] (h : IsBandSystem thickeningModel c a)
    {x : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x) :
    ∃ k, ∃ z ∈ Icc (0 : ℝ) 1, (∀ r, bandWindow c a k (z, r) = Sum.elim c a x (s, r)) ∧
      ∀ᶠ y in 𝓝 (Sum.elim c a x (s, 0)), y ∈ middleSet c a →
        ∃ z' ∈ Icc (0 : ℝ) 1, bandWindow c a k (z', 0) = y := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hcl : ∀ i, ∀ t : Set ℝ, IsCompact t → IsCompact ((fun u => c i (u, (0 : ℝ))) '' t) :=
    fun i t ht => ht.image ((h.1.1 i).continuous.comp (by fun_prop))
  have hca : ∀ j, IsCompact ((fun u => a j (u, (0 : ℝ))) '' Icc 0 1) := fun j =>
    isCompact_Icc.image_of_continuousOn
      ((h.2.1 j).continuousOn.comp (by fun_prop) fun u hu => ⟨hu, h0⟩)
  rcases x with i | j
  · -- the window in which the point is in the second half
    obtain ⟨w, z, hz, hzs⟩ : ∃ (w : Fin 4) (z : ℝ), z ∈ Ico (1 / 2 : ℝ) 1 ∧
        ∃ N : ℤ, (w : ℝ) / 4 + z / 2 = s + N := by
      have hf0 := Int.fract_nonneg s
      have hf1 := Int.fract_lt_one s
      have e : Int.fract s = s - ⌊s⌋ := rfl
      rcases lt_or_ge (Int.fract s) (1 / 4) with h1 | h1
      · exact ⟨3, 2 * (Int.fract s + 1 - 3 / 4), ⟨by linarith, by linarith⟩, 1 - ⌊s⌋, by
          push_cast; norm_num; linear_combination e⟩
      rcases lt_or_ge (Int.fract s) (1 / 2) with h2 | h2
      · exact ⟨0, 2 * Int.fract s, ⟨by linarith, by linarith⟩, -⌊s⌋, by
          push_cast; norm_num; linear_combination e⟩
      rcases lt_or_ge (Int.fract s) (3 / 4) with h3 | h3
      · exact ⟨1, 2 * (Int.fract s - 1 / 4), ⟨by linarith, by linarith⟩, -⌊s⌋, by
          push_cast; norm_num; linear_combination e⟩
      · exact ⟨2, 2 * (Int.fract s - 1 / 2), ⟨by linarith, by linarith⟩, -⌊s⌋, by
          push_cast; norm_num; linear_combination e⟩
    obtain ⟨N, hN⟩ := hzs
    have hper : ∀ r, bandWindow c a (.inl (i, w)) (z, r) = c i (s, r) := fun r => by
      show c i ((w : ℝ) / 4 + z / 2, r) = _
      rw [hN]
      exact apply_add_int_of_periodic (h.1.2.1 i) N s r
    refine ⟨.inl (i, w), z, ⟨by linarith [hz.1], hz.2.le⟩, hper, ?_⟩
    set C := (fun u => c i (u, (0 : ℝ))) '' Icc ((w : ℝ) / 4 + 1 / 2) ((w : ℝ) / 4 + 1) ∪
      ((⋃ i' : {i' // i' ≠ i}, (fun u => c i'.1 (u, (0 : ℝ))) '' Icc 0 1) ∪
        ⋃ j, (fun u => a j (u, (0 : ℝ))) '' Icc 0 1)
    have hC : IsCompact C := by
      apply IsCompact.union
      · exact hcl i (Icc _ _) isCompact_Icc
      apply IsCompact.union
      · exact isCompact_iUnion fun i' => hcl i'.1 (Icc (0 : ℝ) 1) isCompact_Icc
      · exact isCompact_iUnion hca
    have hy : c i (s, 0) ∉ C := by
      rw [← hper 0]
      rintro (⟨u, hu, e⟩ | he | he)
      · obtain ⟨-, -, k, hk⟩ := h.1.2.2.2.1 i i _ 0 _ 0 (by simp) (by simp) e.symm
        simp only [windowParam] at hk
        have h1 : (0 : ℝ) < k := by linarith [hu.1, hz.2]
        have h2 : (k : ℝ) < 1 := by linarith [hu.2, hz.1]
        have h1' : (0 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        omega
      · obtain ⟨i', u, -, e⟩ := mem_iUnion.1 he
        exact i'.2 (h.1.2.2.2.1 i'.1 i u 0 _ 0 (by simp) (by simp) e).1
      · obtain ⟨j, u, hu, e⟩ := mem_iUnion.1 he
        exact disjoint_left.1 h.2.2.2.2.2 ⟨i, _, 0, by simp, e.symm⟩
          (mem_iUnion.2 ⟨j, (u, 0), ⟨hu, h0⟩, rfl⟩)
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with y hyC hym
    obtain ⟨k, u, hu, rfl⟩ := hym
    rcases k with i' | j'
    · rcases eq_or_ne i' i with rfl | hne
      · set v := (w : ℝ) / 4 + Int.fract (u - (w : ℝ) / 4) with hv
        have hf := Int.fract_nonneg (u - (w : ℝ) / 4)
        have hf' := Int.fract_lt_one (u - (w : ℝ) / 4)
        have e : c i' (v, 0) = c i' (u, 0) := by
          rw [hv, Int.fract, show (w : ℝ) / 4 + (u - (w : ℝ) / 4 - ⌊u - (w : ℝ) / 4⌋) =
            u + ((-⌊u - (w : ℝ) / 4⌋ : ℤ) : ℝ) by push_cast; ring]
          exact apply_add_int_of_periodic (h.1.2.1 i') _ u 0
        refine ⟨2 * (v - (w : ℝ) / 4), ⟨by linarith, ?_⟩, ?_⟩
        · by_contra hlt
          exact hyC (.inl ⟨v, ⟨by linarith, by linarith⟩, e⟩)
        · show c i' ((w : ℝ) / 4 + 2 * (v - (w : ℝ) / 4) / 2, 0) = c i' (u, 0)
          rw [← e]
          congr 2
          ring
      · refine absurd (.inr (.inl (mem_iUnion.2 ⟨⟨i', hne⟩, Int.fract u,
          ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩))) hyC
        show c i' (Int.fract u, 0) = c i' (u, 0)
        rw [Int.fract, show u - (⌊u⌋ : ℝ) = u + ((-⌊u⌋ : ℤ) : ℝ) by push_cast; ring]
        exact apply_add_int_of_periodic (h.1.2.1 i') _ u 0
    · exact absurd (.inr (.inr (mem_iUnion.2 ⟨j', u, hu, rfl⟩))) hyC
  · refine ⟨.inr j, s, hs, fun r => rfl, ?_⟩
    set C := (⋃ i, (fun u => c i (u, (0 : ℝ))) '' Icc 0 1) ∪
      ⋃ j' : {j' // j' ≠ j}, (fun u => a j'.1 (u, (0 : ℝ))) '' Icc 0 1
    have hC : IsCompact C := (isCompact_iUnion fun i => hcl i _ isCompact_Icc).union
      (isCompact_iUnion fun j' => hca j'.1)
    have hy : a j (s, 0) ∉ C := by
      rintro (he | he)
      · obtain ⟨i, u, -, e⟩ := mem_iUnion.1 he
        exact disjoint_left.1 h.2.2.2.2.2 ⟨i, u, 0, by simp, e⟩
          (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, h0⟩, rfl⟩)
      · obtain ⟨j', u, hu, e⟩ := mem_iUnion.1 he
        exact j'.2 (h.2.2.2.1 j'.1 j (u, 0) ⟨hu, h0⟩ (s, 0) ⟨hs, h0⟩ e).1
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with y hyC hym
    obtain ⟨k, u, hu, rfl⟩ := hym
    rcases k with i' | j'
    · refine absurd (.inl (mem_iUnion.2 ⟨i', Int.fract u,
        ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩)) hyC
      show c i' (Int.fract u, 0) = c i' (u, 0)
      rw [Int.fract, show u - (⌊u⌋ : ℝ) = u + ((-⌊u⌋ : ℤ) : ℝ) by push_cast; ring]
      exact apply_add_int_of_periodic (h.1.2.1 i') _ u 0
    · rcases eq_or_ne j' j with rfl | hne
      · exact ⟨u, hu, rfl⟩
      · exact absurd (.inr (mem_iUnion.2 ⟨⟨j', hne⟩, u, hu, rfl⟩)) hyC

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)

/-- A vector off the band at a middle point is off every window there. -/
theorem linearIndependent_bandWindow (h : IsBandSystem thickeningModel c a)
    (k : (Fin n × Fin 4) ⊕ Fin m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {v : Vec3}
    (hv : frameVol o c a (bandWindow c a k (x, 0)) v ≠ 0) :
    LinearIndependent ℝ ![bandVel (bandWindow c a k) (x, 0),
      bandAcross (bandWindow c a k) (x, 0), v] := by
  obtain ⟨d, hd, hde⟩ := exists_frameVol_piece o h (isPiece_bandWindow h k) (by
    rintro _ ⟨p, hp, rfl⟩
    exact RibbonSurgery.elim_mem_bandSystemSet (windowParam_mem hp.1) hp.2)
  have hp : ((x, 0) : ℝ × ℝ) ∈ bandRect := ⟨hx, by norm_num⟩
  refine linearIndependent_of_vol_ne_zero o (x := (bandWindow c a k (x, 0)).1) ?_
  rw [hde _ hp v]
  exact mul_ne_zero (left_ne_zero_of_mul (hd _ hp _ hp).ne') hv

end Skein.MarkedBridge
