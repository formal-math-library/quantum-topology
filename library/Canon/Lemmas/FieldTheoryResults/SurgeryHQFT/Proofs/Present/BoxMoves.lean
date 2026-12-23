/-
Alexander's argument with a solid set at rest.
-/
import Canon.Lemmas.IsotopyExtension.ClosedCurves
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.PLAlexander.Avoiding
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.Tangle.RigidCollar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Slide

/-!
# Braiding with a solid set at rest

A link may pass through a solid set, such as a box about coupons, as long as it does not move
there: cutting the displacement off near the set gives isotopies that fix all its points, those of
the link included.  Alexander's moves avoid a given compact set, so the smoothings of a polygonal
link are carried to braided ones by isotopies that fix every compact set inside its interior.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.IsFixedEquiv K q q'`: the small smoothings differ by an isotopy that
  fixes the points of `K`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_isotopyFixed_mollify`: the isotopy.
* `FieldTheoryResults.SurgeryHQFT.exists_fixedEquiv_braided`: the braiding.
-/

open Set Function Metric
open PolyLink Knot IsotopyExtension
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Mollify

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- **An isotopy that fixes a solid set.**  If the straight-line homotopy from `q₀` to `q₁` is
injective and moves only outside the open set `U`, the small mollifications of `q₀` and `q₁` differ
by an ambient isotopy that fixes every point of the compact set `K` inside `U`. -/
theorem exists_isotopyFixed_mollify [FiniteDimensional ℝ F] {K U : Set F} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {q₀ q₁ : Fin n → ℝ → F}
    (hc₀ : ∀ i, Continuous (q₀ i)) (hc₁ : ∀ i, Continuous (q₁ i))
    (hp₀ : ∀ i, Periodic (q₀ i) (2 * Real.pi)) (hp₁ : ∀ i, Periodic (q₁ i) (2 * Real.pi))
    {δ' : ℝ} (hδ' : 0 < δ')
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • q₀ i s + a • q₁ i s = (1 - a) • q₀ j t + a • q₁ j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, LocDir (fun t => (1 - a) • q₀ i t + a • q₁ i t) δ')
    (hstill : ∀ i t, q₀ i t ≠ q₁ i t → ∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • q₀ i t + a • q₁ i t ∉ U) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η → ∃ ψ : ℝ → F → F,
      IsAmbientIsotopyRel ∅ ψ ∧ (∀ u, EqOn (ψ u) id K) ∧
        ∀ i t, ψ 1 (mollify φ (q₀ i) t) = mollify φ (q₁ i) t := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let p : ℝ → Fin n → ℝ → F := fun a i t => (1 - a) • q₀ i t + a • q₁ i t
  have hpp : ∀ a i, Periodic (p a i) (2 * Real.pi) := fun a i t => by
    simp only [p, hp₀ i t, hp₁ i t]
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Icc (0 : ℝ) 1) (fun a => p a.1)
    (fun i => ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hc₀ i).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul ((hc₁ i).comp continuous_snd)))
    (fun a => hpp a.1) (fun a => hinj a.1 a.2) (half_pos hδ')
  obtain ⟨d, hd, hdU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, -, hχK, hχF⟩ := _root_.exists_contDiff_one_nhds_of_subset_interior hK.isClosed
    (t := thickening (d / 3) K)
    (by
      rw [(isOpen_thickening (δ := d / 3) (E := K)).interior_eq]
      exact self_subset_thickening (by linarith) K)
  have hε : 0 < min (c / 3) (d / 3) := lt_min (by linarith) (by linarith)
  obtain ⟨η₀, hη₀, H₀⟩ := exists_forall_norm_mollify_sub_le hc₀ hp₀ hε
  obtain ⟨η₁, hη₁, H₁⟩ := exists_forall_norm_mollify_sub_le hc₁ hp₁ hε
  choose ρ₀ hρ₀ W₀ using fun i =>
    exists_forall_norm_sub_le_of_periodic (hc₀ i) (hp₀ i) (show 0 < d / 3 by linarith)
  choose ρ₁ hρ₁ W₁ using fun i =>
    exists_forall_norm_sub_le_of_periodic (hc₁ i) (hp₁ i) (show 0 < d / 3 by linarith)
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_forall_le_of_finite (fun i => min (ρ₀ i) (ρ₁ i))
    fun i => lt_min (hρ₀ i) (hρ₁ i)
  refine ⟨min (min η₀ η₁) (min (δ' / 4) ρ),
    lt_min (lt_min hη₀ hη₁) (lt_min (by linarith) hρ), fun φ hφ => ?_⟩
  simp only [lt_min_iff] at hφ
  obtain ⟨⟨hφ₀, hφ₁⟩, hφδ, hφρ⟩ := hφ
  -- the smoothed family
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let g : Fin n → ℝ → ℝ → F := fun i u t =>
    (1 - τ u) • mollify φ (q₀ i) t + τ u • mollify φ (q₁ i) t
  have hτs : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hg : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g i x.1 x.2 := fun i =>
    ((contDiff_const.sub hτs).smul ((contDiff_mollify φ (hc₀ i)).comp contDiff_snd)).add
      (hτs.smul ((contDiff_mollify φ (hc₁ i)).comp contDiff_snd))
  have hgd : ∀ i u, Differentiable ℝ (g i u) := fun i u =>
    ((hg i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hgp : ∀ i u, Periodic (g i u) (2 * Real.pi) := fun i u t => by
    simp only [g, periodic_mollify φ (hp₀ i) t, periodic_mollify φ (hp₁ i) t]
  have hnear : ∀ u, IsNear (p (τ u)) (δ' / 4) (min (c / 3) (d / 3)) (fun i => g i u) := fun u =>
    isNear_mollify_segment φ hc₀ hc₁ hφδ (H₀ φ hφ₀.le) (H₁ φ hφ₁.le) (hτ u)
  have hginj : ∀ u i j s t, g i u s = g j u t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun u => IsNear.injective (δ := δ' / 2) (by linarith) (hfar ⟨τ u, hτ u⟩) (hloc _ (hτ u))
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (fun i => hgd i u) (fun i => hgp i u)
      (hnear u)
  -- where the cut-off is not `1`, the smoothed family stands still
  have hfix : ∀ u i t, 1 - χ (g i u t) ≠ 1 → ∀ s, g i s t = g i u t := by
    intro u i t h s
    have hgt : g i u t ∈ thickening (d / 3) K := by
      by_contra hn
      exact h (by rw [hχF _ hn, sub_zero])
    obtain ⟨y, hy, hyd⟩ := mem_thickening_iff.1 hgt
    have e : mollify φ (q₀ i) t = mollify φ (q₁ i) t := by
      simp only [mollify_apply]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball (0 : ℝ) φ.rOut
      · by_contra hne
        refine hstill i (t - x) (fun hq => hne (by simp only [hq])) (τ u) (hτ u)
          (hdU (mem_cthickening_of_dist_le _ y d K hy ?_))
        have hxt : |t - x - t| < min (ρ₀ i) (ρ₁ i) := by
          rw [mem_ball, Real.dist_eq, sub_zero] at hx
          rw [sub_sub_cancel_left, abs_neg]
          exact hx.trans (hφρ.trans_le (hρle i))
        have h0 := W₀ i t (t - x) (hxt.trans_le (min_le_left _ _))
        have h1 := W₁ i t (t - x) (hxt.trans_le (min_le_right _ _))
        have hmove : dist (p (τ u) i (t - x)) (p (τ u) i t) ≤ d / 3 := by
          rw [dist_eq_norm]
          calc ‖p (τ u) i (t - x) - p (τ u) i t‖
              = ‖(1 - τ u) • (q₀ i (t - x) - q₀ i t) + τ u • (q₁ i (t - x) - q₁ i t)‖ := by
                congr 1; simp only [p]; module
            _ ≤ (1 - τ u) * (d / 3) + τ u * (d / 3) := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hτ u).2),
                  Real.norm_of_nonneg (hτ u).1]
                gcongr
                · exact sub_nonneg.2 (hτ u).2
                · exact (hτ u).1
            _ = d / 3 := by ring
        have hnearg : dist (p (τ u) i t) (g i u t) ≤ d / 3 := by
          rw [dist_comm, dist_eq_norm]
          exact ((hnear u).1 i t).trans (min_le_right _ _)
        calc dist (p (τ u) i (t - x)) y
            ≤ dist (p (τ u) i (t - x)) (p (τ u) i t) + dist (p (τ u) i t) (g i u t)
              + dist (g i u t) y := dist_triangle4 _ _ _ _
          _ ≤ d := by linarith
      · have h0 : φ.normed MeasureTheory.volume x = 0 :=
          notMem_support.1 (by rwa [φ.support_normed_eq])
        simp [h0]
    simp only [g, e, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨ψ, hψ, hψK, hψ1⟩ := exists_isAmbientIsotopyRel_of_family_of_cutoff
    (fun _ : Fin n => univ) g hg
    (fun u => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hgp i u).compact_of_continuous Real.two_pi_pos.ne' (hgd i u).continuous)
    (fun u i t₁ _ ε hε => by
      obtain ⟨V, hV, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => (hgd j u).continuous) (fun j => hgp j u) (hginj u) i t₁ hε
      refine ⟨V, hV, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hgp j u').sub_int_mul_eq k).symm⟩)
    (fun u i t _ => IsNear.deriv_ne_zero (by linarith) (hloc _ (hτ u)) (hnear u) i t)
    (contDiff_const.sub hχ) fun u i t _ => hfix u i t
  refine ⟨ψ, hψ, fun u x hx => hψK u x (by rw [hχK.self_of_nhdsSet _ hx, sub_self]),
    fun i t => ?_⟩
  simpa [g, τ, Real.smoothTransition.zero, Real.smoothTransition.one] using hψ1 i t (mem_univ t)

end Mollify

variable {n : ℕ} {K Q : Set R3}

/-- The mollifications by small bumps of `q` and `q'` differ by an ambient isotopy that fixes
every point of `K`. -/
def IsFixedEquiv (K : Set R3) (q q' : Fin n → ℝ → R3) : Prop :=
  ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η → ∃ ψ : ℝ → R3 → R3,
    IsAmbientIsotopyRel ∅ ψ ∧ (∀ u, EqOn (ψ u) id K) ∧
      ∀ i t, ψ 1 (mollify φ (q i) t) = mollify φ (q' i) t

/-- Every family is equivalent to itself. -/
theorem IsFixedEquiv.refl (K : Set R3) (q : Fin n → ℝ → R3) : IsFixedEquiv K q q :=
  ⟨1, one_pos, fun _ _ => ⟨_, IsAmbientIsotopyRel.refl ∅, fun _ => eqOn_refl _ _, fun _ _ => rfl⟩⟩

/-- The equivalence is transitive. -/
theorem IsFixedEquiv.trans {q q' q'' : Fin n → ℝ → R3} (h : IsFixedEquiv K q q')
    (h' : IsFixedEquiv K q' q'') : IsFixedEquiv K q q'' := by
  obtain ⟨η, hη, H⟩ := h
  obtain ⟨η', hη', H'⟩ := h'
  refine ⟨min η η', lt_min hη hη', fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hK, h1⟩ := H φ (hφ.trans_le (min_le_left _ _))
  obtain ⟨ψ', hψ', hK', h1'⟩ := H' φ (hφ.trans_le (min_le_right _ _))
  exact ⟨_, hψ.comp hψ', fun u x hx => (congrArg (ψ' u) (hK u hx)).trans (hK' u hx),
    fun i t => by simp [h1, h1']⟩

/-- A move on a clockwise edge that avoids `Q` moves the smoothings with a compact set in the
interior of `Q` at rest. -/
theorem exists_fixedEquiv_negMove (hK : IsCompact K) (hKQ : K ⊆ interior Q)
    {P P' : PolyLink n} (hP : P.Embedded) (hmove : NegMove Q P P')
    {Bk : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3} (h : Realises P Bk γ q) :
    ∃ Bk' γ' q', Realises P' Bk' γ' q' ∧
      (∀ i t, q i t ∈ Q ∨ q' i t ∈ Q → q' i t = q i t) ∧ IsFixedEquiv K q q' := by
  obtain ⟨i, A, Bv, C, l, hrot, rfl, -, hC | ⟨hC, hT, hTQ⟩⟩ := hmove
  · -- subdivision of an edge: the path is not changed
    have hAB : (A, Bv) ∈ edgeList (P i) :=
      (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
    obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
    have hba : 0 < b - a := sub_pos.2 hg.2.2.1
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
    have hat : a < a + s * (b - a) := by nlinarith
    have htb : a + s * (b - a) < b := by nlinarith
    obtain ⟨B₁, γ₁, hR, -, -⟩ := h.insert_time hP hrot hg hqa hqb hat htb
    have hqt : q i (a + s * (b - a)) = A + s • (Bv - A) := by
      rw [h.apply_of_gap hg hat.le htb.le, hqa, hqb]
      congr 2
      field_simp
      ring
    rw [hqt] at hR
    exact ⟨B₁, γ₁, q, hR, fun _ _ _ => rfl, IsFixedEquiv.refl K q⟩
  · -- a triangle that avoids `Q`
    obtain ⟨B₁, γ₁, q', hR, δ', hδ', hu, hloc⟩ :=
      FieldTheoryResults.Orbifold.exists_slide h hP hrot hC hT
    refine ⟨B₁, γ₁, q', hR, fun j x hx => (hloc j x).resolve_right fun ⟨_, htri⟩ => ?_,
      exists_isotopyFixed_mollify hK isOpen_interior hKQ (fun j => h.continuous j)
        (fun j => hR.continuous j) h.periodic hR.periodic hδ' (fun a ha => (hu a ha).1)
        (fun a ha => (hu a ha).2) fun j x hne a ha hmem => ?_⟩
    · rcases hx with hx | hx
      · exact hTQ _ (by simpa using htri 0 (left_mem_Icc.2 zero_le_one)) hx
      · exact hTQ _ (by simpa using htri 1 (right_mem_Icc.2 zero_le_one)) hx
    · obtain ⟨-, htri⟩ := (hloc j x).resolve_left fun e => hne e.symm
      exact hTQ _ (htri a ha) (interior_subset hmem)

/-- **Braiding with a solid set at rest.**  If no clockwise edge lies over or under the compact set
`Q`, moves make every edge counterclockwise while the smoothings move by isotopies that fix the
points of a compact set in the interior of `Q`, and every component meets `Q` at the same times in
the same points as before. -/
theorem exists_fixedEquiv_braided (hK : IsCompact K) (hKQ : K ⊆ interior Q)
    (hQ : IsCompact Q) {P : PolyLink n} (hE : P.Embedded) (hG : P.Generic)
    (hneg : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 →
      ∀ x ∈ segment ℝ e.1 e.2, ∀ y ∈ Q, ¬ SameProj x y)
    {Bk : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3} (h : Realises P Bk γ q) :
    ∃ (P' : PolyLink n) (Bk' : Fin n → Set ℝ) (γ' : ℝ) (q' : Fin n → ℝ → R3),
      Realises P' Bk' γ' q' ∧ P'.Embedded ∧ (∀ e ∈ P'.edges, 0 < cross2 e.1 e.2) ∧
        (∀ i t, q i t ∈ Q ∨ q' i t ∈ Q → q' i t = q i t) ∧ IsFixedEquiv K q q' := by
  obtain ⟨P', hmoves, hE', -, hpos, -, -, -⟩ := exists_braided_avoiding P hE hG hQ hneg
  have key : ∀ P₁ : PolyLink n, Relation.ReflTransGen (NegMove Q) P P₁ → P₁.Embedded ∧
      ∃ Bk' γ' q', Realises P₁ Bk' γ' q' ∧
        (∀ i t, q i t ∈ Q ∨ q' i t ∈ Q → q' i t = q i t) ∧ IsFixedEquiv K q q' := by
    intro P₁ hP₁
    induction hP₁ with
    | refl => exact ⟨hE, Bk, γ, q, h, fun _ _ _ => rfl, IsFixedEquiv.refl K q⟩
    | tail _ hm ih =>
      obtain ⟨hEb, Bb, γb, qb, hRb, hsb, heb⟩ := ih
      obtain ⟨B₁, γ₁, q₁, hR₁, hs₁, he₁⟩ := exists_fixedEquiv_negMove hK hKQ hEb hm hRb
      refine ⟨hm.move.embedded hEb, B₁, γ₁, q₁, hR₁, fun i t hit => ?_, heb.trans he₁⟩
      rcases hit with hit | hit
      · have e := hsb i t (Or.inl hit)
        rw [hs₁ i t (Or.inl (e ▸ hit)), e]
      · have e := hs₁ i t (Or.inr hit)
        rw [e, hsb i t (Or.inr (e ▸ hit))]
  obtain ⟨-, Bk', γ', q', hR', hs', he'⟩ := key P' hmoves
  exact ⟨P', Bk', γ', q', hR', hE', hpos, hs', he'⟩

end FieldTheoryResults.SurgeryHQFT

end
