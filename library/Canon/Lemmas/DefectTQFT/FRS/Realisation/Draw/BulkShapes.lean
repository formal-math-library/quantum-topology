/-
The shapes of parts which join an exit to the rays in a band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BandPart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shapes of exit parts

Between the radius `r` of a zone and a larger one `R`, with all rays at angles beyond `m`, a main
fan holds the rays at the radius `a` and one more leg, which runs up at the angle `m / 2` into an
edge at angles below `m`.  A ribbon leaving the zone outwards runs up into the other leg of the
edge.  One running inwards starts at a small fan beside the main one, turned towards the larger
angles, whose second leg runs up into the edge.  Near the zone the ribbon has the angle of the
exit, from which it changes smoothly before the radius `R₁`.

## Main definitions

* `DefectTQFT.FRS.ExitPart`: parts with one ribbon on an exit.

## Main results

* `DefectTQFT.FRS.exists_blend`: angles which change from one function to another.
* `DefectTQFT.FRS.nonempty_exitPart_out`, `DefectTQFT.FRS.nonempty_exitPart_in`.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

/-- An angle which is `ψ` up to the radius `e` and `ℓ` from the radius `c` on. -/
theorem exists_blend {ψ ℓ : ℝ → ℝ} {r e c R₁ R lo hi : ℝ} (hec : e < c) (hcR : c < R₁)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc r R₁)) (hψI : MapsTo ψ (Icc r R₁) (Ioo lo hi))
    (hℓ : ContDiff ℝ ∞ ℓ) (hℓI : MapsTo ℓ (Icc r R) (Ioo lo hi)) :
    ∃ χ : ℝ → ℝ, ContDiffOn ℝ ∞ χ (Icc r R) ∧ MapsTo χ (Icc r R) (Ioo lo hi) ∧
      (∀ ρ ≤ e, χ ρ = ψ ρ) ∧ ∀ ρ, c ≤ ρ → χ ρ = ℓ ρ := by
  set β : ℝ → ℝ := fun ρ => Real.smoothTransition ((c - ρ) / (c - e)) with hβ
  have hce : 0 < c - e := sub_pos.2 hec
  have hβ1 : ∀ ρ, ρ ≤ e → β ρ = 1 := fun ρ h =>
    Real.smoothTransition.one_of_one_le ((one_le_div hce).2 (by linarith))
  have hβ0 : ∀ ρ, c ≤ ρ → β ρ = 0 := fun ρ h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hce.le)
  refine ⟨fun ρ => ℓ ρ + β ρ * (ψ ρ - ℓ ρ), fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ h => ?_,
    fun ρ h => ?_⟩
  · rcases lt_or_ge ρ R₁ with hlt | hge
    · have hβs : ContDiff ℝ ∞ β :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      refine ((hℓ.contDiffWithinAt).add (hβs.contDiffWithinAt.mul
        ((hψ ρ ⟨hρ.1, hlt.le⟩).sub hℓ.contDiffWithinAt))).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun x hx => ⟨hx.1.1, le_of_lt (mem_Iio.1 hx.2)⟩
    · refine hℓ.contDiffWithinAt.congr_of_eventuallyEq ?_
        (by simp [hβ0 ρ (hcR.le.trans hge)])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hcR.trans_le hge))] with x hx
      simp [hβ0 x (le_of_lt (mem_Ioi.1 hx))]
  · rcases le_total c ρ with h | h
    · simp only [hβ0 ρ h, zero_mul, add_zero]
      exact hℓI hρ
    · have h1 := hψI ⟨hρ.1, h.trans hcR.le⟩
      have h2 := hℓI hρ
      have hb0 : 0 ≤ β ρ := Real.smoothTransition.nonneg _
      have hb1 : β ρ ≤ 1 := Real.smoothTransition.le_one _
      have := (convex_Ioo lo hi).add_smul_sub_mem h2 h1 ⟨hb0, hb1⟩
      simpa using this
  · simp [hβ1 ρ h]
  · simp [hβ0 ρ h]

/-- A part of vertices and edges in a band, beyond the radius `R₁` but for one ribbon, which
starts or ends at the radius `r` and has there up to `e` the angle `ψ`, run through in the
direction `dir` of the radius; above the radius `a` it stays below the angle `m`. -/
structure ExitPart (r R₁ R a m e σ : ℝ) {n : ℕ} (pt vec : Fin n → Plane) (ψ : ℝ → ℝ) (dir : ℝ)
    (ι κ : Type) extends FansAndEdges (band r R) σ pt vec ι κ where
  /-- The angles of the ribbons. -/
  angle : κ → ℝ → ℝ
  /-- The radii at which they start. -/
  source : κ → ℝ
  /-- The radii at which they end. -/
  target : κ → ℝ
  /-- The ribbon on the exit. -/
  exit : κ
  core_eq : ∀ i, core i = graphCurve (angle i) (source i) (target i)
  square_beyond : ∀ c, ∀ z ∈ unitSquare, R₁ < affineSquare (corner c) (base c) (height c) z 1
  image_bound : ∀ z ∈ toFansAndEdges.image, z 1 < R ∧ (z 1 ≤ a ∨ z 0 < m)
  connected : IsPreconnected toFansAndEdges.image
  exit_ends : source exit = r ∧ R₁ < target exit ∨ target exit = r ∧ R₁ < source exit
  exit_dir : 0 < dir * (target exit - source exit)
  exit_angle : ∀ ρ ≤ e, angle exit ρ = ψ ρ
  other_ends : ∀ i, i ≠ exit → source i ≠ target i ∧ R₁ < source i ∧ R₁ < target i
  free : ∀ i e, (∃ c, top c = !e ∧ Sum.inl i ∈ legs c) ∨
    radiusAt (source i) (target i) (level e) = r

section Legs

variable {o u v : Plane} {χ : ℝ → ℝ} {p q : ℝ}

/-- A graph running up from the top of a rectangle facing the larger radii. -/
theorem attached_start (hlv : ∀ w : Plane, 0 < w 1 → LeavesSide u v true w)
    (hχ : ContDiffOn ℝ ∞ χ (uIcc p q)) (hpq : p < q)
    (hp : ∃ x ∈ Ioo (0 : ℝ) 1, affineSquare o u v (x, level true) = !₂[χ p, p]) :
    ∃ x ∈ Ioo (0 : ℝ) 1, graphCurve χ p q (level (!true)) = affineSquare o u v (x, level true) ∧
      LeavesSide u v true
        (-outward (!true) • derivWithin (graphCurve χ p q) (Icc 0 1) (level (!true))) := by
  obtain ⟨x, hx, e⟩ := hp
  refine ⟨x, hx, by rw [e]; simp [graphCurve, level], hlv _ ?_⟩
  simp [outward, level, derivWithin_graphCurve_one hχ, hpq]

/-- A graph running up into the bottom of a rectangle facing the smaller radii. -/
theorem attached_end (hlv : ∀ w : Plane, w 1 < 0 → LeavesSide u v false w)
    (hχ : ContDiffOn ℝ ∞ χ (uIcc p q)) (hpq : p < q)
    (hp : ∃ x ∈ Ioo (0 : ℝ) 1, affineSquare o u v (x, level false) = !₂[χ q, q]) :
    ∃ x ∈ Ioo (0 : ℝ) 1, graphCurve χ p q (level (!false)) = affineSquare o u v (x, level false) ∧
      LeavesSide u v false
        (-outward (!false) • derivWithin (graphCurve χ p q) (Icc 0 1) (level (!false))) := by
  obtain ⟨x, hx, e⟩ := hp
  refine ⟨x, hx, by rw [e]; simp [graphCurve, level], hlv _ ?_⟩
  simp [outward, level, derivWithin_graphCurve_one hχ, hpq]

/-- A graph leaving the top of a rectangle facing the larger angles. -/
theorem attached_side (hlv : ∀ w : Plane, 0 < w 0 → LeavesSide u v true w) {d : ℝ}
    (hd : HasDerivAt χ d p) (hpq : 0 < d * (q - p))
    (hp : ∃ x ∈ Ioo (0 : ℝ) 1, affineSquare o u v (x, level true) = !₂[χ p, p]) :
    ∃ x ∈ Ioo (0 : ℝ) 1, graphCurve χ p q (level (!true)) = affineSquare o u v (x, level true) ∧
      LeavesSide u v true
        (-outward (!true) • derivWithin (graphCurve χ p q) (Icc 0 1) (level (!true))) := by
  obtain ⟨x, hx, e⟩ := hp
  refine ⟨x, hx, by rw [e]; simp [graphCurve, level], hlv _ ?_⟩
  rw [derivWithin_graphCurve (d := d) (by simp [level])
    (by simpa [level] using hd.hasDerivWithinAt)]
  simp [outward, hpq]

end Legs

variable {σ m r e R₁ δ : ℝ} {n : ℕ} {x : Fin n → ℝ} {vec : Fin n → Plane} {ψ : ℝ → ℝ}
  (hσ : σ = 1 ∨ σ = -1) (hm : 0 < m) (hmπ : m < Real.pi) (hre : r ≤ e) (heR : e < R₁) (hδ : 0 < δ)
  (hx : ∀ j, x j ∈ Ioo m (2 * Real.pi - m)) (hxi : Function.Injective x)
  (hvec : ∀ j, 0 < vec j 1)
  (hψ : ContDiffOn ℝ ∞ ψ (Icc r R₁)) (hψI : MapsTo ψ (Icc r R₁) (Ioo 0 (2 * Real.pi)))

include hσ hm hmπ hre heR hδ hx hxi hvec hψ hψI

/-- **The shape for a ribbon leaving the zone.** -/
theorem nonempty_exitPart_out :
    Nonempty (ExitPart r R₁ (R₁ + 10 * δ) (R₁ + 3 * δ) m e σ
      (fun j => !₂[x j, R₁ + 3 * δ]) vec ψ 1 (Fin 2) (Fin 2)) := by
  obtain ⟨o, u, v, hpos, hbox, hpl, hlv⟩ := exists_rectangle hσ true
    (show 3 * m / 8 < 2 * Real.pi - m / 2 by linarith) (show R₁ + δ < R₁ + 3 * δ by linarith)
  obtain ⟨o', u', v', hpos', hbox', hpl', hlv'⟩ := exists_rectangle_inner hσ false
    (show m / 8 < 5 * m / 8 by linarith) (show R₁ + 7 * δ < R₁ + 8 * δ by linarith)
  obtain ⟨χ, hχs, hχI, hχe, hχc⟩ := exists_blend (ℓ := fun _ => m / 4) (R := R₁ + 7 * δ)
    (show e < (e + R₁) / 2 by linarith) (show (e + R₁) / 2 < R₁ by linarith) hψ hψI contDiff_const
    fun ρ _ => ⟨by linarith, by linarith⟩
  have hc : ∀ ρ, R₁ ≤ ρ → χ ρ = m / 4 := fun ρ h => hχc ρ (by linarith)
  set χ' : Fin 2 → ℝ → ℝ := ![fun _ => m / 2, χ] with hχ'
  set p : Fin 2 → ℝ := ![R₁ + 3 * δ, r] with hp
  set q : Fin 2 → ℝ := ![R₁ + 7 * δ, R₁ + 7 * δ] with hq
  have hI0 : uIcc (p 0) (q 0) = Icc (R₁ + 3 * δ) (R₁ + 7 * δ) :=
    uIcc_of_le (by simp [hp, hq]; linarith)
  have hI1 : uIcc (p 1) (q 1) = Icc r (R₁ + 7 * δ) := uIcc_of_le (by simp [hp, hq]; linarith)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (χ' i) (uIcc (p i) (q i)) := by
    intro i
    fin_cases i
    · exact contDiffOn_const
    · exact hI1 ▸ hχs
  let F : FansAndEdges (band r (R₁ + 10 * δ)) σ (fun j => !₂[x j, R₁ + 3 * δ]) vec
      (Fin 2) (Fin 2) :=
    FansAndEdges.ofGraphs ![true, false] ![o, o'] ![u, u'] ![v, v']
      ![List.ofFn Sum.inr ++ [Sum.inl 0], [Sum.inl 0, Sum.inl 1]]
      ![3 * m / 8, m / 8] ![2 * Real.pi - m / 2, 5 * m / 8]
      ![R₁ + δ, R₁ + 7 * δ] ![R₁ + 3 * δ, R₁ + 8 * δ] χ' p q
      (Fin.forall_fin_two.2 ⟨hpos, hpos'⟩) (Fin.forall_fin_two.2 ⟨hbox, hbox'⟩)
      (Fin.forall_fin_two.2 ⟨by simp; constructor <;> [linarith; (constructor <;> linarith)],
        by simp; (repeat' constructor) <;> linarith⟩)
      (by
        intro c c' hne
        fin_cases c <;> fin_cases c' <;> simp at hne ⊢
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
      (Fin.forall_fin_two.2 ⟨by simp [hp, hq]; linarith, by simp [hp, hq]; linarith⟩)
      hsm
      (by
        refine Fin.forall_fin_two.2 ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
        · rw [hI0] at hρ
          exact ⟨⟨by simp [hχ']; linarith, by simp [hχ']; linarith⟩,
            by linarith [hρ.1], by linarith [hρ.2]⟩
        · rw [hI1] at hρ
          exact ⟨hχI hρ, hρ.1, by linarith [hρ.2]⟩)
      (by
        intro i i' hne ρ hρ hρ'
        fin_cases i <;> fin_cases i' <;> simp at hne
        · have := (hI0.subset hρ).1
          show m / 2 ≠ χ ρ
          rw [hc ρ (by linarith)]
          linarith
        · have := (hI0.subset hρ').1
          show χ ρ ≠ m / 2
          rw [hc ρ (by linarith)]
          linarith)
      (fun j j' e => hxi (by simpa using congrArg (fun z : Plane => z 0) e))
      (by
        intro i j ρ hρ e
        have e0 : χ' i ρ = x j := by simpa using congrArg (fun z : Plane => z 0) e
        have e1 : ρ = R₁ + 3 * δ := by simpa using congrArg (fun z : Plane => z 1) e
        have := (hx j).1
        fin_cases i <;> simp [hχ'] at e0
        · linarith
        · rw [hc ρ (by linarith)] at e0
          linarith)
      (by
        intro i c ρ hρ hang hrad
        fin_cases i <;> fin_cases c <;> simp [hχ'] at hang hrad
        · refine ⟨by simp, ?_⟩
          have := (hI0.subset hρ).1
          simp [hp, hq, level]
          linarith [hrad.2]
        · refine ⟨by simp, ?_⟩
          have := (hI0.subset hρ).2
          simp [hp, hq, level]
          linarith [hrad.1]
        · exfalso
          rw [hc ρ (by linarith [hrad.1])] at hang
          linarith [hang.1]
        · refine ⟨by simp, ?_⟩
          have := (hI1.subset hρ).2
          simp [hp, hq, level]
          linarith [hrad.1])
      (fun j => ⟨0, rfl, by simp⟩)
      (by
        intro c j hj
        fin_cases c <;> simp at hj ⊢)
      (Fin.forall_fin_two.2 ⟨by
        simp [List.nodup_append, List.nodup_ofFn.2 Sum.inr_injective], by simp⟩)
      (by
        intro c c' l ht _ _
        fin_cases c <;> fin_cases c' <;> simp at ht ⊢)
      (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
      (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
      (by
        refine Fin.forall_fin_two.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
        · simp only [Matrix.cons_val_zero, List.mem_append, List.mem_ofFn, List.mem_singleton] at hl
          rcases hl with ⟨j, rfl⟩ | rfl
          · obtain ⟨z, hz, hze⟩ := hpl (x j) ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
            exact ⟨z, hz, hze.symm, hlv _ (hvec j)⟩
          · exact attached_start hlv (hsm 0) (show R₁ + 3 * δ < R₁ + 7 * δ by linarith)
              (hpl (m / 2) ⟨by linarith, by linarith⟩)
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact attached_end hlv' (hsm 0) (show R₁ + 3 * δ < R₁ + 7 * δ by linarith)
              (hpl' (m / 2) ⟨by linarith, by linarith⟩)
          · exact attached_end (χ := χ) hlv' (hsm 1) (show r < R₁ + 7 * δ by linarith)
              ((hc (R₁ + 7 * δ) (by linarith)).symm ▸ hpl' (m / 4) ⟨by linarith, by linarith⟩))
  refine ⟨{ F with
    angle := χ'
    source := p
    target := q
    exit := 1
    core_eq := fun _ => rfl
    square_beyond := Fin.forall_fin_two.2
      ⟨fun z hz => lt_of_lt_of_le (by linarith) (hbox z hz).2.1,
        fun z hz => lt_of_lt_of_le (by linarith) (hbox' z hz).2.1⟩
    image_bound := ?_
    connected := ?_
    exit_ends := Or.inl ⟨rfl, by simp [hq]; linarith⟩
    exit_dir := by simp [hp, hq]; linarith
    exit_angle := hχe
    other_ends := ?_
    free := ?_ }⟩
  · rintro z (hz | hz)
    · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hz
      revert c
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> intros <;>
        simp only [F, FansAndEdges.ofGraphs, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact ⟨by linarith [(hbox w hw).2.2], Or.inl (hbox w hw).2.2⟩
      · exact ⟨by linarith [(hbox' w hw).2.2], Or.inr (by linarith [(hbox' w hw).1.2])⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hz
      have hu := radiusAt_mem_uIcc (p := p i) (q := q i) hs
      show graphCurve (χ' i) (p i) (q i) s 1 < _ ∧ _
      simp only [graphCurve_apply_one, F, FansAndEdges.ofGraphs, graphCurve_apply_zero]
      fin_cases i
      · exact ⟨by linarith [(hI0.subset hu).2], Or.inr (by simp [hχ']; linarith)⟩
      · refine ⟨by linarith [(hI1.subset hu).2], ?_⟩
        refine (le_or_gt _ _).imp id fun hlt => ?_
        simp only [hχ']
        show χ _ < m
        rw [hc _ (by linarith [hlt])]
        linarith
  · have himg : F.image = (affineSquare o u v '' unitSquare ∪ F.core 0 '' Icc 0 1) ∪
        (affineSquare o' u' v' '' unitSquare) ∪ F.core 1 '' Icc 0 1 := by
      ext z
      simp only [FansAndEdges.image, mem_union, mem_iUnion, Fin.exists_fin_two]
      show (z ∈ affineSquare o u v '' unitSquare ∨ z ∈ affineSquare o' u' v' '' unitSquare) ∨ _ ↔ _
      tauto
    show IsPreconnected F.image
    rw [himg]
    refine ((((F.isPreconnected_square 0)).union' ⟨_, F.core_mem_square (c := 0) (r := 0)
      (List.mem_append_right _ (List.mem_singleton.2 rfl)), mem_image_of_mem _ (by simp [F,
        FansAndEdges.ofGraphs, level])⟩ (F.isPreconnected_core 0)).union'
      ⟨F.core 0 (level true), Or.inr (mem_image_of_mem _ (by simp [level])),
        F.core_mem_square (c := 1) (r := 0) (List.mem_cons.2 (Or.inl rfl))⟩
      (F.isPreconnected_square 1)).union' ⟨F.core 1 (level true), Or.inr
        (F.core_mem_square (c := 1) (r := 1) (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)))),
        mem_image_of_mem _ (by simp [level])⟩ (F.isPreconnected_core 1)
  · intro i hi
    fin_cases i
    · exact ⟨by simp [hp, hq]; linarith, by simp [hp]; linarith, by simp [hq]; linarith⟩
    · exact absurd rfl hi
  · intro i e
    fin_cases i <;> cases e
    · exact Or.inl ⟨0, rfl, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    · exact Or.inl ⟨1, rfl, List.mem_cons.2 (Or.inl rfl)⟩
    · exact Or.inr (by simp [hp, level])
    · exact Or.inl ⟨1, rfl, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))⟩

omit hσ hmπ hre heR hx hxi hvec hψ hψI in
/-- The angle of the ribbon rising from the small fan. -/
theorem exists_rising : ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧
    (∀ ρ ∈ Icc (R₁ + 4 * δ) (R₁ + 7 * δ), ℓ ρ ∈ Icc (m / 8) (m / 4) ∧
      (ℓ ρ ≤ m / 8 → ρ ≤ R₁ + 4 * δ)) ∧
    ℓ (R₁ + 4 * δ) = m / 8 ∧ ℓ (R₁ + 7 * δ) = m / 4 ∧
    ∃ d > 0, HasDerivAt ℓ d (R₁ + 4 * δ) := by
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ > (0 : ℝ), κ * (3 * δ) = m / 8 :=
    ⟨m / 8 / (3 * δ), by positivity, by field_simp⟩
  refine ⟨fun ρ => m / 8 + κ * (ρ - (R₁ + 4 * δ)), by fun_prop, fun ρ hρ =>
    ⟨⟨by nlinarith [hρ.1], by nlinarith [hρ.2]⟩, fun h => by nlinarith⟩, by simp,
    by linear_combination hκ', κ, hκ, ?_⟩
  exact ((((hasDerivAt_id' _).sub_const _).const_mul κ).const_add (m / 8)).congr_deriv (mul_one κ)

omit hσ hx hxi hvec in
/-- The angle of the ribbon descending from the small fan to the exit. -/
theorem exists_descending : ∃ χ : ℝ → ℝ, ContDiffOn ℝ ∞ χ (Icc r (R₁ + 2 * δ)) ∧
    MapsTo χ (Icc r (R₁ + 2 * δ)) (Ioo 0 (2 * Real.pi)) ∧ (∀ ρ ≤ e, χ ρ = ψ ρ) ∧
    (∀ ρ ∈ Icc R₁ (R₁ + 2 * δ), χ ρ ∈ Icc (m / 8) (m / 4) ∧
      (χ ρ ≤ m / 8 → R₁ + 2 * δ ≤ ρ)) ∧
    χ (R₁ + 2 * δ) = m / 8 ∧ ∃ d < 0, HasDerivAt χ d (R₁ + 2 * δ) := by
  have hL : 0 < R₁ + 2 * δ - r := by linarith
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ > (0 : ℝ), κ * (R₁ + 2 * δ - r) = m / 8 :=
    ⟨m / 8 / (R₁ + 2 * δ - r), by positivity, by field_simp⟩
  set ℓ : ℝ → ℝ := fun ρ => m / 8 + κ * (R₁ + 2 * δ - ρ) with hℓ
  have hℓI : ∀ ρ ∈ Icc r (R₁ + 2 * δ), ℓ ρ ∈ Icc (m / 8) (m / 4) := fun ρ hρ =>
    ⟨by simp only [hℓ]; nlinarith [hρ.2], by simp only [hℓ]; nlinarith [hρ.1]⟩
  obtain ⟨χ, hχs, hχI, hχe, hχc⟩ := exists_blend (ℓ := ℓ) (R := R₁ + 2 * δ)
    (show e < (e + R₁) / 2 by linarith) (show (e + R₁) / 2 < R₁ by linarith) hψ hψI
    (by simp only [hℓ]; fun_prop)
    fun ρ hρ => ⟨by linarith [(hℓI ρ hρ).1], by linarith [(hℓI ρ hρ).2]⟩
  refine ⟨χ, hχs, hχI, hχe, fun ρ hρ => ?_, ?_, -κ, neg_lt_zero.2 hκ, ?_⟩
  · rw [hχc ρ (by linarith [hρ.1])]
    exact ⟨hℓI ρ ⟨by linarith [hρ.1], hρ.2⟩, fun h => by simp only [hℓ] at h; nlinarith⟩
  · rw [hχc _ (by linarith)]
    simp [hℓ]
  · refine (((((hasDerivAt_id' (R₁ + 2 * δ)).const_sub (R₁ + 2 * δ)).const_mul κ).const_add
      (m / 8)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (e + R₁) / 2 < R₁ + 2 * δ by linarith)] with y hy
    exact hχc y (le_of_lt hy)

omit hσ hxi hvec in
/-- The angles of the ribbons for a ribbon running into the zone. -/
theorem exists_angles_in :
    ∃ χ : Fin 3 → ℝ → ℝ, (∀ i, ContDiffOn ℝ ∞ (χ i) (uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i))) ∧
      (∀ i, ∀ ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i),
        χ i ρ ∈ Ioo 0 (2 * Real.pi) ∧ ρ ∈ Icc r (R₁ + 10 * δ)) ∧
      (∀ i i', i ≠ i' → ∀ ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i),
        ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i')
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i') → χ i ρ ≠ χ i' ρ) ∧
      (∀ i (j : Fin n), ∀ ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i),
        χ i ρ = x j → ρ = R₁ + 3 * δ → False) ∧
      (∀ i c, ∀ ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i),
        χ i ρ ∈ Icc (![3 * m / 8, m / 8, m / 16] c)
          (![2 * Real.pi - m / 2, 5 * m / 8, m / 8] c) →
        ρ ∈ Icc (![R₁ + δ, R₁ + 7 * δ, R₁ + δ] c) (![R₁ + 3 * δ, R₁ + 8 * δ, R₁ + 5 * δ] c) →
        Sum.inl i ∈ (![List.ofFn Sum.inr ++ [Sum.inl 0], [Sum.inl 0, Sum.inl 1],
          [Sum.inl 1, Sum.inl 2]] c : List (Fin 3 ⊕ Fin n)) ∧
          ρ = radiusAt (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i) (![R₁ + 7 * δ, R₁ + 7 * δ, r] i)
            (level (!(![true, false, true] c)))) ∧
      (∀ i, ∀ ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i),
        ρ < R₁ + 10 * δ ∧ (ρ ≤ R₁ + 3 * δ ∨ χ i ρ < m)) ∧
      (∀ ρ ≤ e, χ 2 ρ = ψ ρ) ∧ χ 0 = (fun _ => m / 2) ∧
      χ 1 (R₁ + 4 * δ) = m / 8 ∧ χ 1 (R₁ + 7 * δ) = m / 4 ∧ χ 2 (R₁ + 2 * δ) = m / 8 ∧
      (∃ d > 0, HasDerivAt (χ 1) d (R₁ + 4 * δ)) ∧
      ∃ d < 0, HasDerivAt (χ 2) d (R₁ + 2 * δ) := by
  obtain ⟨ℓ, hℓs, hup, hℓ4, hℓ7, du, hdu, hℓd⟩ :=
    exists_rising (R₁ := R₁) hm hδ
  obtain ⟨χ, hχs, hχI, hχe, hdown, hχ2, dd, hdd, hχd⟩ :=
    exists_descending hm hmπ hre heR hδ hψ hψI
  set χ' : Fin 3 → ℝ → ℝ := ![fun _ => m / 2, ℓ, χ] with hχ'
  set p : Fin 3 → ℝ := ![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] with hp
  set q : Fin 3 → ℝ := ![R₁ + 7 * δ, R₁ + 7 * δ, r] with hq
  have hI0 : uIcc (p 0) (q 0) = Icc (R₁ + 3 * δ) (R₁ + 7 * δ) :=
    uIcc_of_le (by simp [hp, hq]; linarith)
  have hI1 : uIcc (p 1) (q 1) = Icc (R₁ + 4 * δ) (R₁ + 7 * δ) :=
    uIcc_of_le (by simp [hp, hq]; linarith)
  have hI2 : uIcc (p 2) (q 2) = Icc r (R₁ + 2 * δ) := uIcc_of_ge (by simp [hp, hq]; linarith)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (χ' i) (uIcc (p i) (q i)) := by
    intro i
    fin_cases i
    exacts [contDiffOn_const, hℓs.contDiffOn, hI2 ▸ hχs]
  refine ⟨χ', hsm, ?_, ?_, ?_, ?_, ?_, hχe, rfl, hℓ4, hℓ7, hχ2, ⟨du, hdu, hℓd⟩, dd, hdd, hχd⟩
  · intro i ρ hρ
    fin_cases i
    · have h := hI0.subset hρ
      exact ⟨⟨by simp [hχ']; linarith, by simp [hχ']; linarith⟩,
        by linarith [h.1], by linarith [h.2]⟩
    · have h := hI1.subset hρ
      have h' := (hup ρ h).1
      exact ⟨⟨lt_of_lt_of_le (by linarith) h'.1, lt_of_le_of_lt h'.2 (by linarith)⟩,
        by linarith [h.1], by linarith [h.2]⟩
    · have h := hI2.subset hρ
      exact ⟨hχI h, h.1, by linarith [h.2]⟩
  · intro i i' hne ρ hρ hρ'
    fin_cases i <;> fin_cases i' <;> simp at hne
    · have := (hup ρ (hI1.subset hρ')).1.2
      show m / 2 ≠ ℓ ρ
      linarith
    · linarith [(hI0.subset hρ).1, (hI2.subset hρ').2]
    · have := (hup ρ (hI1.subset hρ)).1.2
      show ℓ ρ ≠ m / 2
      linarith
    · linarith [(hI1.subset hρ).1, (hI2.subset hρ').2]
    · linarith [(hI0.subset hρ').1, (hI2.subset hρ).2]
    · linarith [(hI1.subset hρ').1, (hI2.subset hρ).2]
  · intro i j ρ hρ e0 e1
    have := (hx j).1
    fin_cases i <;> simp [hχ'] at e0
    · linarith
    · linarith [(hI1.subset hρ).1]
    · linarith [(hI2.subset hρ).2]
  · intro i c ρ hρ hang hrad
    fin_cases i <;> fin_cases c <;> simp [hχ'] at hang hrad
    · refine ⟨by simp, ?_⟩
      have := (hI0.subset hρ).1
      simp [hp, hq, level]
      linarith [hrad.2]
    · refine ⟨by simp, ?_⟩
      have := (hI0.subset hρ).2
      simp [hp, hq, level]
      linarith [hrad.1]
    · exfalso
      linarith [hang.2]
    · exfalso
      linarith [hang.1, (hup ρ (hI1.subset hρ)).1.2]
    · refine ⟨by simp, ?_⟩
      have := (hI1.subset hρ).2
      simp [hp, hq, level]
      linarith [hrad.1]
    · refine ⟨by simp, ?_⟩
      have := (hup ρ (hI1.subset hρ)).2 hang.2
      simp [hp, hq, level]
      linarith [(hI1.subset hρ).1]
    · exfalso
      linarith [hang.1, (hdown ρ ⟨by linarith [hrad.1], (hI2.subset hρ).2⟩).1.2]
    · exfalso
      linarith [hrad.1, (hI2.subset hρ).2]
    · refine ⟨by simp, ?_⟩
      have := (hdown ρ ⟨by linarith [hrad.1], (hI2.subset hρ).2⟩).2 hang.2
      simp [hp, hq, level]
      linarith [(hI2.subset hρ).2]
  · intro i ρ hρ
    fin_cases i
    · exact ⟨by linarith [(hI0.subset hρ).2], Or.inr (by simp [hχ']; linarith)⟩
    · exact ⟨by linarith [(hI1.subset hρ).2],
        Or.inr (lt_of_le_of_lt (hup ρ (hI1.subset hρ)).1.2 (by linarith))⟩
    · exact ⟨by linarith [(hI2.subset hρ).2], Or.inl (by linarith [(hI2.subset hρ).2])⟩

/-- The coupons and ribbons for a ribbon running into the zone. -/
theorem exists_graphs_in :
    ∃ (F : FansAndEdges (band r (R₁ + 10 * δ)) σ (fun j => !₂[x j, R₁ + 3 * δ]) vec
      (Fin 3) (Fin 3)) (χ : Fin 3 → ℝ → ℝ),
      (∀ i, F.core i = graphCurve (χ i) (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i)
        (![R₁ + 7 * δ, R₁ + 7 * δ, r] i)) ∧
      F.top = ![true, false, true] ∧
      F.legs = ![List.ofFn Sum.inr ++ [Sum.inl 0], [Sum.inl 0, Sum.inl 1],
        [Sum.inl 1, Sum.inl 2]] ∧
      (∀ ρ ≤ e, χ 2 ρ = ψ ρ) ∧
      (∀ c, ∀ z ∈ unitSquare, R₁ < affineSquare (F.corner c) (F.base c) (F.height c) z 1 ∧
        affineSquare (F.corner c) (F.base c) (F.height c) z 1 < R₁ + 10 * δ ∧
        (affineSquare (F.corner c) (F.base c) (F.height c) z 1 ≤ R₁ + 3 * δ ∨
          affineSquare (F.corner c) (F.base c) (F.height c) z 0 < m)) ∧
      ∀ i, ∀ ρ ∈ uIcc (![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] i) (![R₁ + 7 * δ, R₁ + 7 * δ, r] i),
        ρ < R₁ + 10 * δ ∧ (ρ ≤ R₁ + 3 * δ ∨ χ i ρ < m) := by
  have hband : ∀ c : Fin 3, 0 < ![3 * m / 8, m / 8, m / 16] c ∧
      ![2 * Real.pi - m / 2, 5 * m / 8, m / 8] c < 2 * Real.pi ∧
      r ≤ ![R₁ + δ, R₁ + 7 * δ, R₁ + δ] c ∧
      ![R₁ + 3 * δ, R₁ + 8 * δ, R₁ + 5 * δ] c ≤ R₁ + 10 * δ := by
    intro c
    fin_cases c <;> simp <;> (repeat' constructor) <;> linarith
  have hsep : ∀ c c' : Fin 3, c ≠ c' →
      ![2 * Real.pi - m / 2, 5 * m / 8, m / 8] c < ![3 * m / 8, m / 8, m / 16] c' ∨
      ![2 * Real.pi - m / 2, 5 * m / 8, m / 8] c' < ![3 * m / 8, m / 8, m / 16] c ∨
      ![R₁ + 3 * δ, R₁ + 8 * δ, R₁ + 5 * δ] c < ![R₁ + δ, R₁ + 7 * δ, R₁ + δ] c' ∨
      ![R₁ + 3 * δ, R₁ + 8 * δ, R₁ + 5 * δ] c' < ![R₁ + δ, R₁ + 7 * δ, R₁ + δ] c := by
    intro c c' hne
    fin_cases c <;> fin_cases c' <;> simp at hne ⊢ <;> by_contra! h
    all_goals linarith [h]
  obtain ⟨o, u, v, hpos, hbox, hpl, hlv⟩ := exists_rectangle hσ true
    (show 3 * m / 8 < 2 * Real.pi - m / 2 by linarith) (show R₁ + δ < R₁ + 3 * δ by linarith)
  obtain ⟨o', u', v', hpos', hbox', hpl', hlv'⟩ := exists_rectangle_inner hσ false
    (show m / 8 < 5 * m / 8 by linarith) (show R₁ + 7 * δ < R₁ + 8 * δ by linarith)
  obtain ⟨oS, uS, vS, hposS, hboxS, hplS, hlvS⟩ := exists_rectangle_side hσ true
    (show R₁ + δ < R₁ + 5 * δ by linarith) (show m / 16 < m / 8 by linarith)
  obtain ⟨χ', hsm, hmem, hcross, hcpt, hmeet, hbound, hχe, h0, h14, h17, h22, ⟨du, hdu, hd1⟩,
    dd, hdd, hd2⟩ := exists_angles_in hm hmπ hre heR hδ hx hψ hψI
  let F : FansAndEdges (band r (R₁ + 10 * δ)) σ (fun j => !₂[x j, R₁ + 3 * δ]) vec
      (Fin 3) (Fin 3) :=
    FansAndEdges.ofGraphs ![true, false, true] ![o, o', oS] ![u, u', uS] ![v, v', vS]
      ![List.ofFn Sum.inr ++ [Sum.inl 0], [Sum.inl 0, Sum.inl 1], [Sum.inl 1, Sum.inl 2]]
      ![3 * m / 8, m / 8, m / 16] ![2 * Real.pi - m / 2, 5 * m / 8, m / 8]
      ![R₁ + δ, R₁ + 7 * δ, R₁ + δ] ![R₁ + 3 * δ, R₁ + 8 * δ, R₁ + 5 * δ] χ'
      ![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ] ![R₁ + 7 * δ, R₁ + 7 * δ, r]
      (by intro c; fin_cases c; exacts [hpos, hpos', hposS])
      (by intro c; fin_cases c; exacts [hbox, hbox', hboxS])
      hband hsep
      (by intro i; fin_cases i <;> simp <;> linarith)
      hsm hmem hcross
      (fun j j' e => hxi (by simpa using congrArg (fun z : Plane => z 0) e))
      (fun i j ρ hρ e => hcpt i j ρ hρ (by simpa using congrArg (fun z : Plane => z 0) e)
        (by simpa using congrArg (fun z : Plane => z 1) e))
      hmeet
      (fun j => ⟨0, rfl, by simp⟩)
      (by
        intro c j hj
        fin_cases c <;> simp at hj ⊢)
      (by
        intro c
        fin_cases c <;> simp [List.nodup_append, List.nodup_ofFn.2 Sum.inr_injective])
      (by
        intro c c' l ht hl hl'
        fin_cases c <;> fin_cases c' <;> simp at ht hl hl' ⊢
        · rcases hl with ⟨j, rfl⟩ | rfl <;> simp at hl'
        · rcases hl' with ⟨j, rfl⟩ | rfl <;> simp at hl)
      (by intro c; fin_cases c <;> simp)
      (by intro c; fin_cases c <;> simp)
      (by
        intro c l hl
        fin_cases c <;> simp at hl
        · rcases hl with ⟨j, rfl⟩ | rfl
          · obtain ⟨z, hz, hze⟩ := hpl (x j) ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
            exact ⟨z, hz, hze.symm, hlv _ (hvec j)⟩
          · exact attached_start hlv (hsm 0) (show R₁ + 3 * δ < R₁ + 7 * δ by linarith)
              ((congrFun h0 _).symm ▸ hpl (m / 2) ⟨by linarith, by linarith⟩)
        · rcases hl with rfl | rfl
          · exact attached_end hlv' (hsm 0) (show R₁ + 3 * δ < R₁ + 7 * δ by linarith)
              ((congrFun h0 _).symm ▸ hpl' (m / 2) ⟨by linarith, by linarith⟩)
          · exact attached_end hlv' (hsm 1) (show R₁ + 4 * δ < R₁ + 7 * δ by linarith)
              (h17.symm ▸ hpl' (m / 4) ⟨by linarith, by linarith⟩)
        · rcases hl with rfl | rfl
          · exact attached_side (q := R₁ + 7 * δ) hlvS hd1 (mul_pos hdu (by simp; linarith))
              (h14.symm ▸ hplS (R₁ + 4 * δ) ⟨by linarith, by linarith⟩)
          · exact attached_side (q := r) hlvS hd2 (mul_pos_of_neg_of_neg hdd (by simp; linarith))
              (h22.symm ▸ hplS (R₁ + 2 * δ) ⟨by linarith, by linarith⟩))
  refine ⟨F, χ', fun _ => rfl, rfl, rfl, hχe, ?_, hbound⟩
  · intro c z hz
    fin_cases c
    · exact ⟨lt_of_lt_of_le (by linarith) (hbox z hz).2.1,
        lt_of_le_of_lt (hbox z hz).2.2 (by linarith), Or.inl (hbox z hz).2.2⟩
    · exact ⟨lt_of_lt_of_le (by linarith) (hbox' z hz).2.1,
        lt_of_le_of_lt (hbox' z hz).2.2 (by linarith),
        Or.inr (lt_of_le_of_lt (hbox' z hz).1.2 (by linarith))⟩
    · exact ⟨lt_of_lt_of_le (by linarith) (hboxS z hz).2.1,
        lt_of_le_of_lt (hboxS z hz).2.2 (by linarith),
        Or.inr (lt_of_le_of_lt (hboxS z hz).1.2 (by linarith))⟩

/-- **The shape for a ribbon running into the zone.** -/
theorem nonempty_exitPart_in :
    Nonempty (ExitPart r R₁ (R₁ + 10 * δ) (R₁ + 3 * δ) m e σ
      (fun j => !₂[x j, R₁ + 3 * δ]) vec ψ (-1) (Fin 3) (Fin 3)) := by
  obtain ⟨F, χ, hcore, htop, hlegs, hχe, hsq, hgr⟩ :=
    exists_graphs_in hσ hm hmπ hre heR hδ hx hxi hvec hψ hψI
  have hleg : ∀ {c i}, Sum.inl i ∈ F.legs c → ∀ {b}, F.top c = b →
      F.core i (level (!b)) ∈
        affineSquare (F.corner c) (F.base c) (F.height c) '' unitSquare :=
    fun h _ hb => hb ▸ F.core_mem_square h
  have h2S : Sum.inl 2 ∈ F.legs 2 := by simp [hlegs]
  have h1S : Sum.inl 1 ∈ F.legs 2 := by simp [hlegs]
  have h1E : Sum.inl 1 ∈ F.legs 1 := by simp [hlegs]
  have h0E : Sum.inl 0 ∈ F.legs 1 := by simp [hlegs]
  have h0F : Sum.inl 0 ∈ F.legs 0 := by simp [hlegs]
  have ht0 : F.top 0 = true := by rw [htop]; rfl
  have ht1 : F.top 1 = false := by rw [htop]; rfl
  have ht2 : F.top 2 = true := by rw [htop]; rfl
  refine ⟨{ F with
    angle := χ
    source := ![R₁ + 3 * δ, R₁ + 4 * δ, R₁ + 2 * δ]
    target := ![R₁ + 7 * δ, R₁ + 7 * δ, r]
    exit := 2
    core_eq := hcore
    square_beyond := fun c z hz => (hsq c z hz).1
    image_bound := ?_
    connected := ?_
    exit_ends := Or.inr ⟨rfl, by simp; linarith⟩
    exit_dir := by simp; linarith
    exit_angle := hχe
    other_ends := ?_
    free := ?_ }⟩
  · rintro z (hz | hz)
    · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hz
      exact (hsq c w hw).2
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hz
      show F.core i s 1 < _ ∧ (F.core i s 1 ≤ _ ∨ F.core i s 0 < m)
      rw [hcore]
      simpa using hgr i _ (radiusAt_mem_uIcc hs)
  · have himg : F.image = ((((F.core 2 '' Icc 0 1 ∪
        affineSquare (F.corner 2) (F.base 2) (F.height 2) '' unitSquare) ∪ F.core 1 '' Icc 0 1) ∪
        affineSquare (F.corner 1) (F.base 1) (F.height 1) '' unitSquare) ∪
        F.core 0 '' Icc 0 1) ∪
        affineSquare (F.corner 0) (F.base 0) (F.height 0) '' unitSquare := by
      ext z
      simp only [FansAndEdges.image, mem_union, mem_iUnion, Fin.exists_fin_succ,
        IsEmpty.exists_iff, or_false]
      show (z ∈ affineSquare (F.corner 0) (F.base 0) (F.height 0) '' unitSquare ∨
        z ∈ affineSquare (F.corner 1) (F.base 1) (F.height 1) '' unitSquare ∨
        z ∈ affineSquare (F.corner 2) (F.base 2) (F.height 2) '' unitSquare) ∨
          (z ∈ F.core 0 '' Icc 0 1 ∨ z ∈ F.core 1 '' Icc 0 1 ∨ z ∈ F.core 2 '' Icc 0 1) ↔ _
      tauto
    have hm0 : level false ∈ Icc (0 : ℝ) 1 := by simp [level]
    have hm1 : level true ∈ Icc (0 : ℝ) 1 := by simp [level]
    show IsPreconnected F.image
    rw [himg]
    have h1 := (F.isPreconnected_core 2).union'
      ⟨F.core 2 (level false), mem_image_of_mem _ hm0, hleg h2S ht2⟩ (F.isPreconnected_square 2)
    have h2 := h1.union'
      ⟨F.core 1 (level false), Or.inr (hleg h1S ht2), mem_image_of_mem _ hm0⟩
      (F.isPreconnected_core 1)
    have h3 := h2.union'
      ⟨F.core 1 (level true), Or.inr (mem_image_of_mem _ hm1), hleg h1E ht1⟩
      (F.isPreconnected_square 1)
    have h4 := h3.union'
      ⟨F.core 0 (level true), Or.inr (hleg h0E ht1), mem_image_of_mem _ hm1⟩
      (F.isPreconnected_core 0)
    exact h4.union'
      ⟨F.core 0 (level false), Or.inr (mem_image_of_mem _ hm0), hleg h0F ht0⟩
      (F.isPreconnected_square 0)
  · intro i hi
    fin_cases i
    · exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    · exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    · exact absurd rfl hi
  · intro i e
    fin_cases i <;> cases e
    · exact Or.inl ⟨0, ht0, h0F⟩
    · exact Or.inl ⟨1, ht1, h0E⟩
    · exact Or.inl ⟨2, ht2, h1S⟩
    · exact Or.inl ⟨1, ht1, h1E⟩
    · exact Or.inl ⟨2, ht2, h2S⟩
    · exact Or.inr (by simp [level])

end DefectTQFT.FRS

end
