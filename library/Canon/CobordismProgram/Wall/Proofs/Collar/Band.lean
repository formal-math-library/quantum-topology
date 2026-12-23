import Canon.CobordismLow.Structured.Proofs.Generic.Bump
import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismProgram.Wall.Proofs.Collar.Blend

/-!
# A band around the wall and moved collars

By compactness a family with a collar is a product along the collar in a band of one width over a
closed box inside its box.  A small move which over that box is a blended perturbation moves the
product to a product over each smaller box: it keeps first positions in the band and commutes
with the move onto the wall.

## Main results

* `CobordismProgram.Collar.exists_band`: one width for a family.
* `CobordismProgram.Collar.eq_zero_of_moved`: a wall point comes from a wall point.
* `CobordismProgram.Collar.mem_image_iff_collarPoint`: the moved product.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow
open CobordismLow.Tower (Scale trim trimGrid)

variable {M n m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]

/-- **One band for a family.** Over a closed box inside that of a trimming with a collar, a
family is a product along the collar in a band of positive width. -/
theorem exists_band (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (r : Scale b.len) (hcol : HasCollar (trim r σ))
    (lo hi : C(TopologicalSimplex b.len, Fin (n + 1) → ℝ))
    (hlo : ∀ s i, (trimGrid r σ.family.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (trimGrid r σ.family.intervals i).hi (Fin.last _) s) :
    ∃ a > 0, ∀ (v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) (s : TopologicalSimplex b.len),
      |v.1 0| ≤ a → v.2 ∈ Icc (lo s) (hi s) →
        (inclPoint (M + 1) (v, s) ∈ σ.family.total ↔
          inclPoint (M + 1) (collarPoint v, s) ∈ σ.family.total) := by
  obtain ⟨R, hR₀, hR⟩ := Generic.exists_norm_le_of_mem_total (N := M + 1) σ.family
  let X := σ.family.total
  let Kt : Set ((Fin (n + 1) → ℝ) × TopologicalSimplex b.len) :=
    {q | ∀ i, lo q.2 i ≤ q.1 i ∧ q.1 i ≤ hi q.2 i}
  have hKt : IsCompact Kt := Generic.isCompact_setOf_between
    (fun i ↦ (continuous_apply i).comp lo.continuous)
    (fun i ↦ (continuous_apply i).comp hi.continuous)
  let Kc : Set (((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex b.len) :=
    {q | ‖q.1.1‖ ≤ R + 1 ∧ (q.1.2, q.2) ∈ Kt}
  have hKc : IsCompact Kc := Generic.isCompact_setOf_norm_le_and_mem (R + 1) hKt
  have hshear : ∀ q : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex b.len,
      ((collarShear n (inclPoint (M + 1) q).1, (inclPoint (M + 1) q).2) : Point (n + 1) b.len) =
        inclPoint (M + 1) (collarPoint q.1, q.2) := fun q ↦ by
    rw [inclPoint_eq, inclPoint_eq]
    exact Prod.ext (collarShear_inclLinear q.1) rfl
  let W := interior {q : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex b.len |
    inclPoint (M + 1) q ∈ X ↔ inclPoint (M + 1) (collarPoint q.1, q.2) ∈ X}
  have hwall : ∀ q ∈ Kc, q.1.1 0 = 0 → q ∈ W := by
    rintro ⟨v, s⟩ ⟨-, hq⟩ h0
    let p : Point (n + 1) b.len := inclPoint (M + 1) (v, s)
    have hincl : Continuous fun q : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) ×
        TopologicalSimplex b.len ↦ (inclPoint (M + 1) q : Point (n + 1) b.len) := by
      simp only [inclPoint_eq]
      fun_prop
    have hp0 : p.1.1 0 = 0 := by simpa [p, inclPoint] using h0
    have hbox : timeParam p ∈ (trimGrid r σ.family.intervals).box := fun i ↦
      ⟨(hlo s i).trans_le (hq i).1, (hq i).2.trans_lt (hhi s i)⟩
    have hbox' : timeParam p ∈ σ.family.intervals.box := fun i ↦
      ⟨((Tower.isPiece_trim r σ).span i s).1.trans_lt (hbox i).1,
        (hbox i).2.trans_le ((Tower.isPiece_trim r σ).span i s).2⟩
    rw [mem_interior_iff_mem_nhds]
    have hev : ∀ᶠ z in 𝓝 p, z ∈ X ↔ (collarShear n z.1, z.2) ∈ X := by
      by_cases hp : p ∈ X
      · have hpT : p ∈ (trim r σ).family.total := by
          obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
          exact mem_iUnion.2 ⟨β, Tower.mem_trim_part_iff.2 ⟨hbox, hβ⟩⟩
        have hbn := ((trimGrid r σ.family.intervals).isOpen_box.preimage
          continuous_timeParam).eventually_mem hbox
        filter_upwards [hcol.product ⟨p, hpT⟩ hp0, hbn,
          (tendsto_collarShear n hp0).eventually hbn] with z hz h₁ h₂
        have hiff : ∀ z : Point (n + 1) b.len,
            timeParam z ∈ (trimGrid r σ.family.intervals).box →
              (z ∈ (trim r σ).family.total ↔ z ∈ X) := fun z hzb ↦
          ⟨fun h ↦ (Tower.isPiece_trim r σ).mem_total z h, fun h ↦
            let ⟨β, hβ⟩ := mem_iUnion.1 h
            mem_iUnion.2 ⟨β, Tower.mem_trim_part_iff.2 ⟨hzb, hβ⟩⟩⟩
        rw [← hiff z h₁, ← hiff _ h₂]
        exact hz
      · have hn : ∀ᶠ z in 𝓝 p, z ∉ X :=
          (isClosed_closure.isOpen_compl.eventually_mem
            (show p ∈ (closure X)ᶜ from fun h ↦
              hp (σ.family.isBordismFamily_total.isClosed p h hbox'))).mono
            fun z hz h ↦ hz (subset_closure h)
        filter_upwards [hn, (tendsto_collarShear n hp0).eventually hn] with z h₁ h₂
        exact iff_of_false h₁ h₂
    filter_upwards [(hincl.tendsto (v, s)).eventually hev] with q hqv
    rwa [hshear q] at hqv
  let S : Set ℝ :=
    (fun q : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex b.len ↦ q.1.1 0) ''
      (Kc \ W)
  have hS : IsCompact S := (hKc.diff isOpen_interior).image (by fun_prop)
  have h0S : (0 : ℝ) ∈ Sᶜ := fun ⟨q, hq, h⟩ ↦ hq.2 (hwall q hq.1 h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl 0 h0S
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, fun v s hv hbox ↦ ?_⟩
  by_cases hn : ‖v.1‖ ≤ R + 1
  · have hW : (v, s) ∈ W := by
      by_contra hW
      refine hball ?_ ⟨(v, s), ⟨⟨hn, fun i ↦ ⟨hbox.1 i, hbox.2 i⟩⟩, hW⟩, rfl⟩
      rw [Metric.mem_ball, Real.dist_0_eq_abs]
      linarith [hv.trans (min_le_left _ _)]
    have h := interior_subset
      (s := {q | inclPoint (M + 1) q ∈ X ↔ inclPoint (M + 1) (collarPoint q.1, q.2) ∈ X}) hW
    exact h
  · obtain ⟨i, hi⟩ : ∃ i, R + 1 < ‖v.1 i‖ := by
      by_contra h
      simp only [not_exists, not_lt] at h
      exact hn ((pi_norm_le_iff_of_nonneg (by linarith)).2 h)
    have hi0 : i ≠ 0 := fun e ↦ by
      subst e
      rw [Real.norm_eq_abs] at hi
      linarith [hv.trans (min_le_right _ _)]
    refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
    · linarith [(norm_le_pi_norm v.1 i).trans (hR v s h)]
    · have h' := (norm_le_pi_norm (collarPoint v).1 i).trans (hR _ s h)
      simp only [collarPoint, Function.update_of_ne hi0] at h'
      linarith

variable {f g : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) → (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)}
  {X : Set ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ))} {a δ : ℝ}
  {lo hi lo' hi' : Fin (n + 1) → ℝ}

/-- A blended move sends only wall points to the wall. -/
theorem eq_zero_of_moved (hδa : δ ≤ a) (hsmall : ∀ v ∈ X, ‖f v‖ ≤ δ)
    (hwin : ∀ v ∈ X, (v + f v).2 ∈ Icc lo' hi' → f v = collarBlend a g v)
    {v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hv : v ∈ X) (h0 : (v + f v).1 0 = 0)
    (hbox : (v + f v).2 ∈ Icc lo' hi') : v.1 0 = 0 := by
  have h : |(f v).1 0| ≤ δ :=
    ((norm_le_pi_norm (f v).1 0).trans (norm_fst_le _)).trans (hsmall v hv)
  simp only [Prod.fst_add, Pi.add_apply] at h0
  have hva : |v.1 0| ≤ a := by
    rw [show v.1 0 = -(f v).1 0 by linarith, abs_neg]
    exact h.trans hδa
  rw [hwin v hv hbox, collarBlend_of_abs_le g hva] at h0
  simpa [flatten] using h0

/-- A shift of all the times by less than the margin stays inside. -/
theorem mem_Icc_of_abs_le (hmargin : ∀ i, lo' i + 3 * δ ≤ lo i ∧ hi i + 3 * δ ≤ hi' i)
    {t t' : Fin (n + 1) → ℝ} (ht : t ∈ Icc lo hi) (h : ∀ i, |t' i - t i| ≤ 3 * δ) :
    t' ∈ Icc lo' hi' :=
  ⟨fun i ↦ by linarith [(hmargin i).1, ht.1 i, abs_le.1 (h i)],
    fun i ↦ by linarith [(hmargin i).2, ht.2 i, abs_le.1 (h i)]⟩

/-- **The moved product.** In a narrower band and over a smaller box the image of a product under
a small blended move is a product. -/
theorem mem_image_iff_collarPoint (hδa : δ ≤ a)
    (hmargin : ∀ i, lo' i + 3 * δ ≤ lo i ∧ hi i + 3 * δ ≤ hi' i)
    (hsmall : ∀ v ∈ X, ‖f v‖ ≤ δ)
    (hwin : ∀ v ∈ X, (v + f v).2 ∈ Icc lo' hi' → f v = collarBlend a g v)
    (hband : ∀ v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ), |v.1 0| ≤ a → v.2 ∈ Icc lo' hi' →
      (v ∈ X ↔ collarPoint v ∈ X))
    {w : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hw : |w.1 0| + δ ≤ a) (hw₂ : w.1 0 ^ 2 ≤ δ)
    (hwbox : w.2 ∈ Icc lo hi) :
    w ∈ (fun v ↦ v + f v) '' X ↔ collarPoint w ∈ (fun v ↦ v + f v) '' X := by
  have hfst : ∀ v ∈ X, |(f v).1 0| ≤ δ := fun v hv ↦
    ((norm_le_pi_norm (f v).1 0).trans (norm_fst_le _)).trans (hsmall v hv)
  have hsnd : ∀ v ∈ X, ∀ i, |(f v).2 i| ≤ δ := fun v hv i ↦
    ((norm_le_pi_norm (f v).2 i).trans (norm_snd_le _)).trans (hsmall v hv)
  have hδ : 0 ≤ δ := le_trans (sq_nonneg _) hw₂
  have hw0 : |w.1 0| ≤ a := by linarith
  have hsq : ∀ i, |(collarPoint w).2 i - w.2 i| ≤ δ := fun i ↦ by
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · simpa [collarPoint] using hw₂
    · simpa [collarPoint, hi] using hδ
  have hwbox' : w.2 ∈ Icc lo' hi' := mem_Icc_of_abs_le hmargin hwbox fun i ↦ by simpa using hδ
  have hcwbox : (collarPoint w).2 ∈ Icc lo' hi' :=
    mem_Icc_of_abs_le hmargin hwbox fun i ↦ by linarith [hsq i]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hva : |v.1 0| ≤ a := by
      have h := abs_sub (((v + f v).1 0)) ((f v).1 0)
      simp only [Prod.fst_add, Pi.add_apply, add_sub_cancel_right] at h hw
      linarith [hfst v hv]
    have he := hwin v hv hwbox'
    rw [collarBlend_of_abs_le g hva] at he
    have hv0 : (v + f v).1 0 = v.1 0 := by simp [he, flatten]
    have hvbox : v.2 ∈ Icc lo' hi' := mem_Icc_of_abs_le hmargin hwbox fun i ↦ by
      simpa using (hsnd v hv i).trans (by linarith)
    have hu : collarPoint v ∈ X := (hband v hva hvbox).1 hv
    have hubox : (collarPoint v + f (collarPoint v)).2 ∈ Icc lo' hi' :=
      mem_Icc_of_abs_le hmargin hwbox fun i ↦ by
        have h₁ := abs_le.1 (hsnd v hv i)
        have h₂ := abs_le.1 (hsnd _ hu i)
        have h₃ : |(collarPoint v).2 i - v.2 i| ≤ δ := by
          rcases eq_or_ne i (Fin.last n) with rfl | hi
          · have h : v.1 0 ^ 2 ≤ δ := hv0 ▸ hw₂
            simpa [collarPoint] using h
          · simpa [collarPoint, hi] using hδ
        have h₄ := abs_le.1 h₃
        simp only [Prod.snd_add, Pi.add_apply]
        rw [abs_le]
        constructor <;> linarith
    have hu0 : |(collarPoint v).1 0| ≤ a := by simpa [collarPoint] using (abs_nonneg _).trans hw0
    have he' := hwin _ hu hubox
    rw [collarBlend_of_abs_le g hu0] at he'
    refine ⟨collarPoint v, hu, ?_⟩
    have hcp : collarPoint (collarPoint v) = collarPoint v := by
      refine Prod.ext ?_ ?_ <;> simp [collarPoint]
    rw [hcp] at he'
    simp only [he, he']
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rcases eq_or_ne i 0 with rfl | hi
      · simp [flatten, collarPoint]
      · simp [flatten, collarPoint, hi]
    · rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simp [flatten, collarPoint]
        ring
      · simp [flatten, collarPoint, hi]
  · rintro ⟨u, hu, he⟩
    have hu0 : u.1 0 = 0 := eq_zero_of_moved hδa hsmall hwin hu
      (by rw [show u + f u = collarPoint w from he]; simp [collarPoint])
      (by rw [show u + f u = collarPoint w from he]; exact hcwbox)
    have hfu := hwin u hu (by rw [show u + f u = collarPoint w from he]; exact hcwbox)
    have hua : |u.1 0| ≤ a := by rw [hu0, abs_zero]; exact (abs_nonneg _).trans hw0
    rw [collarBlend_of_abs_le g hua] at hfu
    have hcu : collarPoint u = u := Prod.ext
      (by simp [collarPoint, ← hu0]) (by simp [collarPoint, hu0])
    rw [hcu] at hfu
    let v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
      (Function.update u.1 0 (w.1 0),
        Function.update u.2 (Fin.last n) (u.2 (Fin.last n) + w.1 0 ^ 2))
    have hcv : collarPoint v = u := Prod.ext
      (by simp [v, collarPoint, ← hu0]) (by simp [v, collarPoint])
    have hvw : v + f u = w := by
      have h₁ : ∀ i, u.1 i + (f u).1 i = (collarPoint w).1 i := fun i ↦
        congrFun (congrArg Prod.fst he) i
      have h₂ : ∀ i, u.2 i + (f u).2 i = (collarPoint w).2 i := fun i ↦
        congrFun (congrArg Prod.snd he) i
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · rcases eq_or_ne i 0 with rfl | hi
        · simp [v, hfu, flatten]
        · simpa [v, collarPoint, hi] using h₁ i
      · rcases eq_or_ne i (Fin.last n) with rfl | hi
        · have h := h₂ (Fin.last n)
          simp only [collarPoint, Function.update_self] at h
          simp only [v, Prod.snd_add, Pi.add_apply, Function.update_self]
          linarith
        · simpa [v, collarPoint, hi] using h₂ i
    have hva : |v.1 0| ≤ a := by simpa [v] using hw0
    have hvbox : v.2 ∈ Icc lo' hi' := mem_Icc_of_abs_le hmargin hwbox fun i ↦ by
      rw [← hvw]
      simpa using (hsnd u hu i).trans (by linarith)
    have hv : v ∈ X := (hband v hva hvbox).2 (by rwa [hcv])
    have hfv := hwin v hv <| mem_Icc_of_abs_le hmargin hwbox fun i ↦ by
      rw [← hvw]
      simp only [Prod.snd_add, Pi.add_apply]
      have h₁ := abs_le.1 (hsnd u hu i)
      have h₂ := abs_le.1 (hsnd v hv i)
      rw [abs_le]
      constructor <;> linarith
    rw [collarBlend_of_abs_le g hva, hcv, ← hfu] at hfv
    exact ⟨v, hv, by simp only [hfv, hvw]⟩

end CobordismProgram.Collar
