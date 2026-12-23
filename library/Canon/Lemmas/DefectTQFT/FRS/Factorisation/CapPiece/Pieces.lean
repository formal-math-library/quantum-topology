/-
The pieces of a cap with the segments of its loop.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.ApexPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.FieldPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Segments

/-!
# The pieces of a cap and round a circle

In the window of a cap around a bulk insertion the small figure is drawn by four pieces, at the
bottom of its loop that of the insertion, at the top one coupon with the exit and at the highest
points two more, and by four segments of the loop between their slots.  Round a circle, in the
window without the centre of the loop, the bottom carries one coupon too, with the straight ray
into the centre as the middle one.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_capPieces`, `DefectTQFT.FRS.CapPiece.exists_ringPieces`: the
  pieces and the segments.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CapPiece

open Net (Plane)

variable (ring : Bool)

/-- The angles of the rays at a site lie in one turn around it. -/
theorem mem_turn {i : Fin 4} {j : ℕ} {d : ℝ} (hd : d ∈ Icc 0 (discWidth ring i)) :
    vertexAngle i + raySign j * d ∈
      Ico (vertexAngle i - Real.pi) (vertexAngle i - Real.pi + 2 * Real.pi) := by
  have hb := discWidth_lt_pi_div_two ring i
  obtain ⟨h0, h1⟩ := hd
  unfold raySign
  split_ifs <;> constructor <;> linarith [Real.pi_pos]

section Curves

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {Ψ : Plane → X}

/-- A segment in the surface and its velocity. -/
theorem segCurve_props
    (hΨ : ∀ z ∈ window ring, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z) (σ : Fin 4) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Ψ ∘ fun s => loop (segTime ring σ s)) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ψ ∘ fun s => loop (segTime ring σ s)) (Icc 0 1) s (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) =
          mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ (loop (segTime ring σ s))
            ((segDir σ * segLength ring σ) • loopVel (segTime ring σ s)) := by
  have hs : ContDiff ℝ ∞ fun s => loop (segTime ring σ s) :=
    contDiff_loop.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  refine ⟨fun s _ => (ContMDiffAt.comp (f := fun s => loop (segTime ring σ s)) s
    (hΨ _ (loop_mem_window ring (segTime ring σ s))).contMDiffAt
    hs.contMDiff.contMDiffAt).contMDiffWithinAt, fun s hsI => ?_⟩
  have hd : HasDerivAt (fun s => loop (segTime ring σ s))
      ((segDir σ * segLength ring σ) • loopVel (segTime ring σ s)) s :=
    (hasDerivAt_loop _).scomp s
      ((((hasDerivAt_id' s).const_mul (segDir σ * segLength ring σ)).const_add
        (segStart ring σ)).congr_deriv (mul_one _))
  exact mfderivWithin_comp_curve rfl (hΨ _ (loop_mem_window ring _))
    (uniqueDiffOn_Icc zero_lt_one s hsI) hd.hasDerivWithinAt EventuallyEq.rfl rfl

/-- **The segments** in the surface between the slots. -/
theorem segCurve_ends {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (hsrc : e.source = Ψ '' window ring)
    (hcoord : ∀ z ∈ window ring, e.extend (𝓡∂ 2) (Ψ z) = toDisc z)
    (hΨ : ∀ z ∈ window ring, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z)
    (hinj : InjOn Ψ (window ring))
    {a : ∀ i, Fin (size ring i) → ℝ} (ha : ∀ i j, a i j = slotRadius ring i j) :
    let W := disc ring he hsrc hcoord
    let θ : ∀ i, Fin (size ring i) → ℝ → ℝ := fun i j => rayAngle ring i j
    let γ : Fin 4 → ℝ → X := fun σ => Ψ ∘ fun s => loop (segTime ring σ s)
    let slot := segSlot ring;
      (∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ σ) (Icc 0 1)) ∧
      (∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) s 1 ≠ 0) ∧
      (∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        γ σ s = γ σ' s' → σ = σ' ∧ s = s') ∧
      (∀ σ e, γ σ (level e) = (W (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2
        (a (slot (σ, e)).1 (slot (σ, e)).2)) ∧
      (∀ σ e, ∃ c > (0 : ℝ), -outward e •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) (level e) 1 :
          EuclideanSpace ℝ (Fin 2)) =
        c • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
          ((W (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2)
          (Icc 0 (W (slot (σ, e)).1).radius) (a (slot (σ, e)).1 (slot (σ, e)).2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))) ∧
      (∀ σ, γ σ '' Icc 0 1 ⊆
        Ψ '' {z | z ∈ window ring ∧ z ∈ figure ring ∧ z 0 ≠ 0 ∧ z ∉ range place}) ∧
      (∀ z ∈ window ring ∩ figure ring,
        ¬ (z 0 = 0 ∧ (5 ≤ z 1 ∨ ring = true ∧ 1 ≤ z 1 ∧ z 1 < 3)) → z ∉ range place →
        (∃ i j, ∃ ρ ∈ Ioo 0 (a i j), Ψ z = (W i).rayCurve (θ i) j ρ) ∨
          ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, γ σ s = Ψ z) ∧
      (∀ i σ, ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ (W i).carrier → ∃ e j, slot (σ, e) = ⟨i, j⟩ ∧
        ∃ ρ ∈ Icc (a i j) (W i).radius, γ σ s = (W i).rayCurve (θ i) j ρ ∧
          ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc (a i j) ρ,
            γ σ s' = (W i).rayCurve (θ i) j ρ') := by
  intro W θ γ slot
  have hray : ∀ (i : Fin 4) (j : Fin (size ring i)), ∀ ρ ∈ Icc 0 (discRadius ring i),
      (W i).rayCurve (θ i) j ρ = Ψ (windowRay ring i j ρ) := fun i j ρ hρ =>
    rayCurve_disc ring he hsrc hcoord i j hρ
  have hinjD : ∀ z ∈ window ring, ∀ v : Plane,
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z v : EuclideanSpace ℝ (Fin 2)) = 0 → v = 0 :=
    fun z hz v hv => ((hΨ z hz).mfderivToContinuousLinearEquiv (by simp)).injective
      (((DFunLike.congr_fun ((hΨ z hz).mfderivToContinuousLinearEquiv_coe (by simp)) v).trans
        hv).trans (map_zero _).symm)
  refine ⟨fun σ => (segCurve_props ring hΨ σ).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ s hs h
    refine (smul_eq_zero.1 (hinjD _ (loop_mem_window ring _) _
      (((segCurve_props ring hΨ σ).2 s hs).symm.trans h))).elim (fun h => ?_) (loopVel_ne_zero _)
    rcases mul_eq_zero.1 h with h | h
    · fin_cases σ <;> simp [segDir] at h
    · exact (segLength_pos ring σ).ne' h
  · intro σ σ' s hs s' hs' h
    exact segTime_injective ring hs hs' (hinj (loop_mem_window ring _) (loop_mem_window ring _) h)
  · intro σ e
    have hm := Ioo_subset_Icc_self (slotRadius_mem ring (slot (σ, e)).1 (slot (σ, e)).2)
    obtain ⟨⟨k, hk⟩, -⟩ := slotTime_segSlot ring σ e
    rw [ha, hray _ _ _ hm, windowRay_eq_loop ring (not_isExit_segSlot ring σ e)
      (abs_le_four ring hm), rayTime_slotRadius ring (not_isExit_segSlot ring σ e), hk,
      (loop_add_int_mul _ k).1]
    rfl
  · intro σ e
    set i := (slot (σ, e)).1
    set j := (slot (σ, e)).2
    have hnE : ¬ IsExit ring i j := not_isExit_segSlot ring σ e
    have hm := slotRadius_mem ring i j
    obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_windowRay ring hnE (ρ := slotRadius ring i j)
      ⟨by linarith [hm.1], by linarith [hm.2, (discRadius_mem ring i).2]⟩
    have hpt : windowRay ring i j (slotRadius ring i j) = loop (slotTime ring i j) := by
      rw [windowRay_eq_loop ring hnE (abs_le_four ring (Ioo_subset_Icc_self hm)),
        rayTime_slotRadius ring hnE]
    have hv := mfderivWithin_comp_curve (Ψ := Ψ) (f := (W i).rayCurve (θ i) j) hpt
      (hΨ _ (loop_mem_window ring _))
      (uniqueDiffOn_Icc (discRadius_mem ring i).1 _ (Ioo_subset_Icc_self hm)) hd.hasDerivWithinAt
      (by
        filter_upwards [self_mem_nhdsWithin] with ρ hρ using hray i j ρ hρ)
      (hray i j _ (Ioo_subset_Icc_self hm))
    rw [rayTime_slotRadius ring hnE] at hv
    obtain ⟨⟨k, hk⟩, hdir⟩ := slotTime_segSlot ring σ e
    refine ⟨segLength ring σ / t, div_pos (segLength_pos ring σ) ht, ?_⟩
    rw [ha]
    refine (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => -outward e • u)
      ((segCurve_props ring hΨ σ).2 _ (by cases e <;> simp [level]))).trans
      (Eq.trans ?_ (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (segLength ring σ / t) • u)
        hv.symm))
    rw [hk, (loop_add_int_mul _ k).1, (loop_add_int_mul _ k).2, ← hdir]
    have hlin : ∀ (L : Plane →L[ℝ] Plane) (v : Plane) (x y x' y' : ℝ), x * y = x' * y' →
        x • L (y • v) = x' • L (y' • v) := fun L v x y x' y' h => by
      rw [map_smul, map_smul, smul_smul, smul_smul, h]
    refine hlin (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ (loop (segTime ring σ (level e)))) _ _ _ _ _ ?_
    field_simp
  · rintro σ _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨loop_mem_window ring _, loop_mem_figure ring _, (segTime_avoids ring σ hs).1,
      fun ⟨i, hi⟩ => (segTime_avoids ring σ hs).2 i hi.symm⟩, rfl⟩
  · rintro z ⟨-, hnet⟩ hexit hplace
    obtain ⟨t, rfl⟩ := (mem_figure_iff.1 hnet).resolve_right hexit
    rcases exists_segTime_or_windowRay ring (t := t) fun i h => hplace ⟨i, h.symm⟩ with
      ⟨i, j, ρ, hρ, e⟩ | ⟨σ, s, hs, e⟩
    · refine Or.inl ⟨i, j, ρ, (by rw [ha]; exact hρ), ?_⟩
      rw [hray i j ρ ⟨hρ.1.le, hρ.2.le.trans (slotRadius_mem ring i j).2.le⟩, e]
    · exact Or.inr ⟨σ, s, hs, congrArg Ψ e⟩
  · intro i σ s hs hmem
    obtain ⟨e, rfl, hle⟩ := exists_segSlot_of_dist_le ring hs
      ((mem_carrier_iff ring he hsrc hcoord hinj (loop_mem_window ring _)).1 hmem)
    set i := (slot (σ, e)).1
    set j := (slot (σ, e)).2
    have hnE : ¬ IsExit ring i j := not_isExit_segSlot ring σ e
    have hw0 := (slotWidth_mem ring i j).1
    have hkey : ∀ s' ∈ Icc (0 : ℝ) 1, |s' - level e| ≤ |s - level e| →
        ∃ ρ' ∈ Icc (slotRadius ring i j) (discRadius ring i), γ σ s' = (W i).rayCurve (θ i) j ρ' ∧
          2 * Real.arcsin (ρ' / 4) = slotWidth ring i j + segLength ring σ * |s' - level e| := by
      intro s' hs' hcmp
      have hnn := mul_nonneg (segLength_pos ring σ).le (abs_nonneg (s' - level e))
      have hd : slotWidth ring i j + segLength ring σ * |s' - level e| ∈ Icc 0 (discWidth ring i) :=
        ⟨by linarith, (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcmp (segLength_pos ring σ).le)).trans hle⟩
      obtain ⟨ρ, hρ, heq, -, -, -, hge⟩ := exists_windowRay_eq ring hnE hd
      have hρ' : ρ ∈ Icc (slotRadius ring i j) (discRadius ring i) :=
        ⟨hge (by linarith), hρ.2⟩
      refine ⟨ρ, hρ', ?_, ?_⟩
      · rw [hray i j ρ hρ, heq]
        exact congrArg Ψ (loop_segTime ring σ e s' hs')
      · have hmem1 := two_arcsin_mem_discWidth ring hρ
        have h1 : windowRay ring i j ρ = loop
            (vertexAngle i + raySign j * (2 * Real.arcsin (ρ / 4))) :=
          windowRay_eq_loop ring hnE (abs_le_four ring hρ)
        have := injOn_loop (vertexAngle i - Real.pi)
          (mem_turn ring hmem1) (mem_turn ring hd) (h1.symm.trans heq)
        have hr : raySign j ≠ 0 := fun h => by simpa [h] using raySign_mul_self j
        exact mul_left_cancel₀ hr (add_left_cancel this)
    obtain ⟨ρ, hρ, hγ, hρd⟩ := hkey s hs le_rfl
    refine ⟨e, j, rfl, ρ, (by rw [ha]; exact hρ), hγ, fun s' hs' => ?_⟩
    have hs'I : s' ∈ Icc (0 : ℝ) 1 :=
      uIcc_subset_Icc (by cases e <;> simp [level]) hs hs'
    have hcmp : |s' - level e| ≤ |s - level e| := abs_sub_left_of_mem_uIcc hs'
    obtain ⟨ρ', hρ', hγ', hρd'⟩ := hkey s' hs'I hcmp
    refine ⟨ρ', ?_, hγ'⟩
    rw [ha]
    refine ⟨hρ'.1, not_lt.1 fun hlt => ?_⟩
    obtain ⟨-, hr4⟩ := discRadius_mem ring i
    have := strictMonoOn_two_arcsin
      ⟨(slotRadius_mem ring i j).1.le.trans hρ.1, by linarith [hρ.2]⟩
      ⟨(slotRadius_mem ring i j).1.le.trans hρ'.1, by linarith [hρ'.2]⟩ hlt
    simp only [hρd, hρd'] at this
    nlinarith [mul_le_mul_of_nonneg_left hcmp (segLength_pos ring σ).le]

end Curves

/-- Only the disc at the top meets the exit there, and that up to its radius. -/
theorem exit_mem_disc {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {Ψ : Plane → X} {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (hsrc : e.source = Ψ '' window ring)
    (hcoord : ∀ z ∈ window ring, e.extend (𝓡∂ 2) (Ψ z) = toDisc z)
    (hinj : InjOn Ψ (window ring)) {i : Fin 4} {y : ℝ} (hy : 5 ≤ y)
    (hw : !₂[0, y] ∈ window ring) (hmem : Ψ !₂[0, y] ∈ (disc ring he hsrc hcoord i).carrier) :
    i = 1 ∧ y ≤ 5 + (disc ring he hsrc hcoord i).radius := by
  have h' := sq_add_sq_le ring ((mem_carrier_iff ring he hsrc hcoord hinj hw).1 hmem)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h31 : 17 / 10 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [centre_apply] at h'
  fin_cases i
  pick_goal 2
  · refine ⟨rfl, show y ≤ 5 + discRadius ring 1 from ?_⟩
    cases ring <;> simp [toDisc, discRadius] at h' ⊢ <;> nlinarith
  all_goals cases ring <;> simp [toDisc, discRadius] at h' <;> nlinarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

/-- **The pieces of a cap**, with the four segments of its loop. -/
theorem exists_capPieces (c : BoundaryCollar Y.carrier) (D : Double Y) (p : Y.Bulk)
    {Ψ : Plane → Y.carrier} {G : Set Y.carrier}
    (hΨ : ∀ z ∈ box, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z) (hinj : InjOn Ψ box)
    (hpos : ∀ z ∈ box, IsPositivePair Y.orientation (Ψ z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 1 1)))
    (h0 : Ψ 0 = Y.bulkPt p)
    (hgerm : ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ 0 (EuclideanSpace.single 1 1) :
      EuclideanSpace ℝ (Fin 2)) = a • (Y.bulkVec p : EuclideanSpace ℝ (Fin 2)))
    (hint : MapsTo Ψ box ((𝓡∂ 2).interior Y.carrier))
    (hpush : ∀ z ∈ box, c.push (Ψ z) = Ψ z) (hG : ∀ z ∈ box, Ψ z ∈ G ↔ z ∈ net) :
    ∃ (disc : Fin 4 → Net.Disc Y.carrier) (θ : ∀ i, Fin (size false i) → ℝ → ℝ)
      (U : Fin 4 → Set Y.carrier) (O : Set (ℝ × ℝ))
      (P : ∀ i, Piece c G (U i) (if i = 0 then {p} else ∅) (Ψ (place i)) (disc i) (θ i))
      (γ : Fin 4 → ℝ → Y.carrier) (slot : Fin 4 × Bool → Σ i, Fin (size false i)),
      (∀ i, (disc i).centrePt = Ψ (place i) ∧ Net.IsStar G (disc i) (θ i) ∧
        (disc i).carrier ⊆ Ψ '' box ∧ U i ⊆ Ψ '' box) ∧
      (∀ i i', i ≠ i' → Disjoint (U i) (U i') ∧ Disjoint (disc i).carrier (disc i').carrier) ∧
      (∀ i j, (P i).out j = decide (i = 0 ∨ i = 1)) ∧
      (∀ i j, (P i).a j = slotRadius false i j) ∧
      (∀ d, ∃ field : Bool, (P 0).part.kind d = (if field then .bulkField p else .pair p) ∧
        ∀ q ∈ unitSquare, (P 0).part.plaque d q =
          Ψ (affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) q)) ∧
      (∀ i ≠ 0, (∀ d, ∀ q ∈ unitSquare, (P i).part.plaque d q =
          Ψ (place i + boxSquare (apexWidth i) (apexHeight i) 1 1 q)) ∧
        IsEmpty (P i).part.Inner) ∧
      (∀ σ, γ σ = Ψ ∘ fun s => loop (segTime false σ s)) ∧
      IsFieldChart p (Ψ ∘ fieldMap) O ∧ (Ψ ∘ fieldMap) '' O ⊆ U 0 ∧
      (P 0).part.HasColumns D p (Ψ ∘ fieldMap) O ∧
      (∀ above r₀, (P 0).part.IsVertical p above r₀ → EqOn ((P 0).part.core r₀)
        (fun s => Ψ (fieldMap ((if above then 1 else 3) * (9 / 10 + s / 10), 9 / 10 + s / 10)))
        (Icc 0 1)) ∧
      (∀ r₀, (∀ p' above, ¬ (P 0).part.IsVertical p' above r₀) →
        EqOn ((P 0).part.core r₀) (fun s => Ψ (loop (linkTime s))) (Icc 0 1)) ∧
      (∀ i, (P i).part.HasTwists) ∧
      -- the exit leaves the top of the loop straight up
      (∀ ρ ∈ Icc 0 (disc 1).radius,
        (disc 1).rayCurve (θ 1) ⟨1, (by decide : 1 < 3)⟩ ρ = Ψ !₂[0, 5 + ρ]) ∧ (disc 1).radius ≤ 2 ∧
      (∀ i y, 5 ≤ y → !₂[0, y] ∈ box → Ψ !₂[0, y] ∈ (disc i).carrier →
        i = 1 ∧ y ≤ 5 + (disc i).radius) ∧
      -- the segments
      Function.Injective slot ∧ range slot = {s | s ≠ ⟨1, ⟨1, (by decide : 1 < 3)⟩⟩} ∧
      (∀ σ e, (P (slot (σ, e)).1).out (slot (σ, e)).2 = !e) ∧
      (∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ σ) (Icc 0 1)) ∧
      (∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) s 1 ≠ 0) ∧
      (∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        γ σ s = γ σ' s' → σ = σ' ∧ s = s') ∧
      (∀ σ e, γ σ (level e) = (disc (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2
        ((P (slot (σ, e)).1).a (slot (σ, e)).2)) ∧
      (∀ σ e, ∃ c > (0 : ℝ), -outward e •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) (level e) 1 :
          EuclideanSpace ℝ (Fin 2)) =
        c • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
          ((disc (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2)
          (Icc 0 (disc (slot (σ, e)).1).radius) ((P (slot (σ, e)).1).a (slot (σ, e)).2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))) ∧
      (∀ σ, γ σ '' Icc 0 1 ⊆
        Ψ '' {z | z ∈ box ∧ z ∈ net ∧ ¬ (z 0 = 0 ∧ 5 ≤ z 1) ∧ z ∉ range place}) ∧
      (∀ z ∈ box ∩ net, ¬ (z 0 = 0 ∧ 5 ≤ z 1) → z ∉ range place →
        (∃ i j, ∃ ρ ∈ Ioo 0 ((P i).a j), Ψ z = (disc i).rayCurve (θ i) j ρ) ∨
          ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, γ σ s = Ψ z) ∧
      (∀ i σ, ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ (disc i).carrier → ∃ e j, slot (σ, e) = ⟨i, j⟩ ∧
        ∃ ρ ∈ Icc ((P i).a j) (disc i).radius, γ σ s = (disc i).rayCurve (θ i) j ρ ∧
          ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((P i).a j) ρ,
            γ σ s' = (disc i).rayCurve (θ i) j ρ') := by
  obtain ⟨e, he, hsrc, hcoord⟩ := exists_windowChart false hΨ hinj
  have hD := isDrawingMap_window isOpen_box convex_box nonempty_box hΨ hinj
  have hpos' : ∀ z ∈ box, ∀ u v : Plane, 0 < area u v →
      IsPositivePair Y.orientation (Ψ z) (drawDeriv Ψ box z u) (drawDeriv Ψ box z v) :=
    fun z hz u v huv => by
      rw [show drawDeriv Ψ box z = mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z from
        mfderivWithin_of_isOpen isOpen_box hz]
      exact isPositivePair_mfderiv (hpos z hz) huv
  set W := disc false he hsrc hcoord with hW
  set θ : ∀ i, Fin (size false i) → ℝ → ℝ := fun i j => rayAngle false i j with hθ
  set U₀ : Set Y.carrier := Ψ '' {z | z ∈ box ∧ z 1 < 17 / 4}
  set U : Fin 4 → Set Y.carrier := fun i => if i = 0 then U₀ else (W i).openPart with hU
  have hP : ∀ i, ∃ P : Piece c G (U i) (if i = 0 then {p} else ∅) (Ψ (place i)) (W i) (θ i),
      P.a = (fun j : Fin (size false i) => slotRadius false i j) ∧
      (∀ j, P.out j = decide (i = 0 ∨ i = 1)) ∧
      (i ≠ 0 → (∀ d, ∀ q ∈ unitSquare, P.part.plaque d q =
          Ψ (place i + boxSquare (apexWidth i) (apexHeight i) 1 1 q)) ∧ IsEmpty P.part.Inner) ∧
      (i = 0 → (∀ d, ∃ field : Bool,
          P.part.kind d = (if field then .bulkField p else .pair p) ∧
          ∀ q ∈ unitSquare, P.part.plaque d q =
            Ψ (affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) q)) ∧
        IsFieldChart p (Ψ ∘ fieldMap) (BulkPiece.toPlane ⁻¹' BulkPiece.openBox) ∧
        (Ψ ∘ fieldMap) '' (BulkPiece.toPlane ⁻¹' BulkPiece.openBox) ⊆ U₀ ∧
        P.part.HasColumns D p (Ψ ∘ fieldMap) (BulkPiece.toPlane ⁻¹' BulkPiece.openBox) ∧
        (∀ above r₀, P.part.IsVertical p above r₀ → EqOn (P.part.core r₀)
          (fun s => Ψ (fieldMap ((if above then 1 else 3) * (9 / 10 + s / 10), 9 / 10 + s / 10)))
          (Icc 0 1)) ∧
        ∀ r₀, (∀ p' above, ¬ P.part.IsVertical p' above r₀) →
          EqOn (P.part.core r₀) (fun s => Ψ (loop (linkTime s))) (Icc 0 1)) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [show U 0 = U₀ from if_pos rfl, if_pos rfl]
      obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ :=
        exists_piece_field he hsrc hcoord c D p hΨ hinj hpos' h0 hgerm hint hpush hG
      exact ⟨P, h1, fun j => (h2 j).trans (by simp), fun h => absurd rfl h,
        fun _ => ⟨h3, h4, h5, h6, h7⟩⟩
    · rw [show U i = (W i).openPart from if_neg hi, if_neg hi]
      obtain ⟨P, h1, h2, h3, h4⟩ :=
        exists_piece_apex false he hsrc hcoord c hΨ hinj hpos hint hpush hG (Or.inr hi)
      exact ⟨P, h1, h2, fun _ => ⟨h3, h4⟩, fun h => absurd h hi⟩
  choose P ha hout hplaque hfield using hP
  have hbdry : ∀ b, ∀ i, Y.bdryPt b ≠ Ψ (place i) := fun b i hb => by
    have h1 := Y.bdryPt_boundary b
    rw [hb, ← ModelWithCorners.compl_interior] at h1
    exact h1 (hint (by rw [← loop_vertexAngle]; exact loop_mem_box _))
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ :=
    segCurve_ends false he hsrc hcoord hΨ hinj (a := fun i j => (P i).a j)
      fun i j => congrFun (ha i) j
  refine ⟨W, θ, U, BulkPiece.toPlane ⁻¹' BulkPiece.openBox, P,
    fun σ => Ψ ∘ fun s => loop (segTime false σ s), segSlot false,
    fun i => ⟨centrePt_disc false he hsrc hcoord i, isStar_disc false he hsrc hcoord hinj hG i,
      carrier_disc_subset false he hsrc hcoord i, ?_⟩,
    fun i i' hne => ⟨?_, disjoint_disc false he hsrc hcoord hinj hne⟩, hout,
    fun i j => congrFun (ha i) j, (hfield 0 rfl).1, hplaque, fun σ => rfl,
    (hfield 0 rfl).2.1, ?_, (hfield 0 rfl).2.2.2.1, (hfield 0 rfl).2.2.2.2.1,
    (hfield 0 rfl).2.2.2.2.2,
    fun i => (P i).hasTwists fun b => hbdry b i,
    fun ρ hρ => (rayCurve_disc false he hsrc hcoord 1 _ hρ).trans
      (congrArg Ψ (windowRay_exit false (by simp [IsExit]) ρ)),
    show discRadius false 1 ≤ 2 by norm_num [discRadius],
    fun i y hy hbox => exit_mem_disc false he hsrc hcoord hinj hy hbox,
    injective_segSlot false, ?_, ?_, hs1, hs2, hs3, hs4, hs5,
    fun σ => (hs6 σ).trans (image_mono fun z hz =>
      ⟨hz.1, hz.2.1, fun h => hz.2.2.1 h.1, hz.2.2.2⟩),
    fun z hz hexit => hs7 z hz fun h => hexit ⟨h.1, h.2.resolve_right (by simp)⟩, hs8⟩
  · simp only [hU]
    split_ifs
    · exact image_mono fun z hz => hz.1
    · exact (W i).openPart_subset_carrier.trans (carrier_disc_subset false he hsrc hcoord i)
  · have hlow : ∀ i', i' ≠ 0 → Disjoint U₀ (W i').openPart := fun i' hi' => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ hmem
      have h := (mem_carrier_iff false he hsrc hcoord hinj hz).1
        ((W i').openPart_subset_carrier hmem)
      have := (fromDisc_mem_box false h).2.1 hi'
      rw [fromDisc_toDisc] at this
      linarith
    simp only [hU]
    split_ifs with a b b
    · exact absurd (a.trans b.symm) hne
    · exact hlow i' b
    · exact (hlow i a).symm
    · exact (disjoint_disc false he hsrc hcoord hinj hne).mono (W i).openPart_subset_carrier
        (W i').openPart_subset_carrier
  · exact (hfield 0 rfl).2.2.1.trans (by simp [hU])
  · refine (range_segSlot false).trans (Set.ext fun s => not_congr ?_)
    rcases s with ⟨i, j⟩
    revert j i
    unfold IsExit
    decide
  · intro σ e
    rw [hout]
    fin_cases σ <;> cases e <;> simp [segSlot]

omit [RightRigidCategory C] in
/-- **The pieces round a circle**: in the window without the centre of the loop one coupon at
each of the four sites, those at the bottom and at the top with a straight middle ray, and the four
segments of the loop. -/
theorem exists_ringPieces (c : BoundaryCollar Y.carrier)
    {Ψ : Plane → Y.carrier} {G : Set Y.carrier}
    (hΨ : ∀ z ∈ box \ {!₂[0, 3]}, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z)
    (hinj : InjOn Ψ (box \ {!₂[0, 3]}))
    (hpos : ∀ z ∈ box \ {!₂[0, 3]}, IsPositivePair Y.orientation (Ψ z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 1 1)))
    (hint : MapsTo Ψ (box \ {!₂[0, 3]}) ((𝓡∂ 2).interior Y.carrier))
    (hpush : ∀ z ∈ box \ {!₂[0, 3]}, c.push (Ψ z) = Ψ z)
    (hG : ∀ z ∈ box \ {!₂[0, 3]},
      Ψ z ∈ G ↔ z ∈ net ∪ {z | z 0 = 0 ∧ 1 ≤ z 1 ∧ z 1 < 3}) :
    ∃ (disc : Fin 4 → Net.Disc Y.carrier) (θ : ∀ i, Fin (size true i) → ℝ → ℝ)
      (P : ∀ i, Piece c G (disc i).openPart ∅ (Ψ (place i)) (disc i) (θ i))
      (γ : Fin 4 → ℝ → Y.carrier) (slot : Fin 4 × Bool → Σ i, Fin (size true i)),
      (∀ i, (disc i).centrePt = Ψ (place i) ∧ Net.IsStar G (disc i) (θ i) ∧
        (disc i).carrier ⊆ Ψ '' (box \ {!₂[0, 3]})) ∧
      (∀ i i', i ≠ i' → Disjoint (disc i).carrier (disc i').carrier) ∧
      (∀ i j, (P i).out j = decide (i = 0 ∨ i = 1)) ∧
      (∀ i j, (P i).a j = slotRadius true i j) ∧
      (∀ i d, ∀ q ∈ unitSquare, (P i).part.plaque d q =
        Ψ (place i + boxSquare (apexWidth i) (apexHeight i) 1 1 q)) ∧
      (∀ i, IsEmpty (P i).part.Inner) ∧
      (∀ σ, γ σ = Ψ ∘ fun s => loop (segTime true σ s)) ∧
      (∀ i, (P i).part.HasTwists) ∧
      -- the middle rays at the bottom and at the top run straight up
      (∀ ρ ∈ Icc 0 (disc 0).radius,
        (disc 0).rayCurve (θ 0) ⟨1, (by decide : 1 < 3)⟩ ρ = Ψ !₂[0, 1 + ρ]) ∧
      (disc 0).radius < 2 ∧
      (∀ ρ ∈ Icc 0 (disc 1).radius,
        (disc 1).rayCurve (θ 1) ⟨1, (by decide : 1 < 3)⟩ ρ = Ψ !₂[0, 5 + ρ]) ∧
      (disc 1).radius ≤ 2 ∧
      (∀ i y, 1 ≤ y → y < 3 → Ψ !₂[0, y] ∈ (disc i).carrier →
        i = 0 ∧ y ≤ 1 + (disc i).radius) ∧
      (∀ i y, 5 ≤ y → !₂[0, y] ∈ box → Ψ !₂[0, y] ∈ (disc i).carrier →
        i = 1 ∧ y ≤ 5 + (disc i).radius) ∧
      -- the segments
      Function.Injective slot ∧
      range slot = {s | s ≠ ⟨0, ⟨1, (by decide : 1 < 3)⟩⟩ ∧
        s ≠ ⟨1, ⟨1, (by decide : 1 < 3)⟩⟩} ∧
      (∀ σ e, (P (slot (σ, e)).1).out (slot (σ, e)).2 = !e) ∧
      (∀ σ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ σ) (Icc 0 1)) ∧
      (∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) s 1 ≠ 0) ∧
      (∀ σ σ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        γ σ s = γ σ' s' → σ = σ' ∧ s = s') ∧
      (∀ σ e, γ σ (level e) = (disc (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2
        ((P (slot (σ, e)).1).a (slot (σ, e)).2)) ∧
      (∀ σ e, ∃ c > (0 : ℝ), -outward e •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ σ) (Icc 0 1) (level e) 1 :
          EuclideanSpace ℝ (Fin 2)) =
        c • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
          ((disc (slot (σ, e)).1).rayCurve (θ _) (slot (σ, e)).2)
          (Icc 0 (disc (slot (σ, e)).1).radius) ((P (slot (σ, e)).1).a (slot (σ, e)).2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))) ∧
      (∀ σ, γ σ '' Icc 0 1 ⊆
        Ψ '' {z | z ∈ box \ {!₂[0, 3]} ∧ z ∈ net ∧ z 0 ≠ 0 ∧ z ∉ range place}) ∧
      (∀ z ∈ box ∩ net, ¬ (z 0 = 0 ∧ 5 ≤ z 1) → z ∉ range place →
        (∃ i j, ∃ ρ ∈ Ioo 0 ((P i).a j), Ψ z = (disc i).rayCurve (θ i) j ρ) ∨
          ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, γ σ s = Ψ z) ∧
      (∀ i σ, ∀ s ∈ Icc (0 : ℝ) 1, γ σ s ∈ (disc i).carrier → ∃ e j, slot (σ, e) = ⟨i, j⟩ ∧
        ∃ ρ ∈ Icc ((P i).a j) (disc i).radius, γ σ s = (disc i).rayCurve (θ i) j ρ ∧
          ∀ s' ∈ uIcc (level e) s, ∃ ρ' ∈ Icc ((P i).a j) ρ,
            γ σ s' = (disc i).rayCurve (θ i) j ρ') := by
  obtain ⟨e, he, hsrc, hcoord⟩ := exists_windowChart true hΨ hinj
  set W := disc true he hsrc hcoord with hW
  set θ : ∀ i, Fin (size true i) → ℝ → ℝ := fun i j => rayAngle true i j with hθ
  choose P ha hout hplaque hempty using fun i =>
    exists_piece_apex true he hsrc hcoord c hΨ hinj hpos hint hpush hG (i := i) (Or.inl rfl)
  have hwin : ∀ y : ℝ, 1 ≤ y → y < 3 → !₂[0, y] ∈ window true := fun y h1 h2 =>
    ⟨⟨⟨by simp, by simp⟩, by simp; linarith, by simp; linarith⟩, fun h => by
      have := congrArg (fun z : Plane => z 1) (mem_singleton_iff.1 h)
      simp at this
      linarith⟩
  have hbdry : ∀ b, ∀ i, Y.bdryPt b ≠ Ψ (place i) := fun b i hb => by
    have h1 := Y.bdryPt_boundary b
    rw [hb, ← ModelWithCorners.compl_interior] at h1
    exact h1 (hint (by rw [← loop_vertexAngle]; exact loop_mem_window true _))
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ :=
    segCurve_ends true he hsrc hcoord hΨ hinj (a := fun i j => (P i).a j)
      fun i j => congrFun (ha i) j
  refine ⟨W, θ, P, fun σ => Ψ ∘ fun s => loop (segTime true σ s), segSlot true,
    fun i => ⟨centrePt_disc true he hsrc hcoord i, isStar_disc true he hsrc hcoord hinj hG i,
      carrier_disc_subset true he hsrc hcoord i⟩,
    fun i i' hne => disjoint_disc true he hsrc hcoord hinj hne, hout,
    fun i j => congrFun (ha i) j, hplaque, hempty, fun σ => rfl,
    fun i => (P i).hasTwists fun b => hbdry b i,
    fun ρ hρ => (rayCurve_disc true he hsrc hcoord 0 _ hρ).trans
      (congrArg Ψ (windowRay_exit true (by simp [IsExit]) ρ)),
    show discRadius true 0 < 2 by norm_num [discRadius],
    fun ρ hρ => (rayCurve_disc true he hsrc hcoord 1 _ hρ).trans
      (congrArg Ψ (windowRay_exit true (by simp [IsExit]) ρ)),
    show discRadius true 1 ≤ 2 by norm_num [discRadius],
    fun i y h1 h2 hmem => ?_,
    fun i y hy hbox => exit_mem_disc true he hsrc hcoord hinj hy ⟨hbox, fun h => ?_⟩,
    injective_segSlot true, ?_, ?_, hs1, hs2, hs3, hs4, hs5,
    fun σ => (hs6 σ).trans (image_mono fun z hz =>
      ⟨hz.1, (show z ∈ net ∪ _ from hz.2.1).resolve_right fun h => hz.2.2.1 h.1, hz.2.2.1,
        hz.2.2.2⟩),
    fun z hz hexit hplace => hs7 z ?_ ?_ hplace, hs8⟩
  · have h := sq_add_sq_le true ((mem_carrier_iff true he hsrc hcoord hinj (hwin y h1 h2)).1 hmem)
    have h31 : 17 / 10 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [centre_apply] at h
    fin_cases i
    · refine ⟨rfl, show y ≤ 1 + discRadius true 0 from ?_⟩
      simp [toDisc, discRadius] at h ⊢
      nlinarith
    all_goals simp [toDisc, discRadius] at h; nlinarith
  · have := congrArg (fun z : Plane => z 1) (mem_singleton_iff.1 h)
    simp at this
    linarith
  · refine (range_segSlot true).trans (Set.ext fun s => ?_)
    rcases s with ⟨i, j⟩
    revert j i
    unfold IsExit
    decide
  · intro σ e
    rw [hout]
    fin_cases σ <;> cases e <;> simp [segSlot]
  · refine ⟨⟨hz.1, fun h => ?_⟩, Or.inl hz.2⟩
    have hnet := hz.2
    rw [mem_singleton_iff.1 h] at hnet
    norm_num [net] at hnet
  · rintro ⟨h0, h5 | ⟨-, h1, h3⟩⟩
    · exact hexit ⟨h0, h5⟩
    · obtain ⟨t, rfl⟩ := (mem_net_iff.1 hz.2).resolve_right hexit
      have h1' : loop t 1 < 3 := h3
      rw [loop_zero_apply, mul_eq_zero, or_iff_right two_ne_zero] at h0
      refine hplace ⟨0, ?_⟩
      rw [← loop_vertexAngle]
      have hsq := Real.sin_sq_add_cos_sq t
      rw [h0] at hsq
      rw [loop_one_apply, height] at h1'
      have hs : Real.sin t = -1 := by nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t]
      rw [(loop_eq_loop_arcsin t).1 h0.ge, hs, Real.arcsin_neg_one]
      rfl

end DefectTQFT.FRS.CapPiece

end
