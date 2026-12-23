import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCentre
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoom

/-!
# The zoomed families keep the Morse form

The coordinates of a Morse form, read at the points over vectors and rescaled about the centre,
are coordinates of each zoomed family down to the factor zero.  In them the last time is the
rescaled function of the form, whose second derivatives are those of the form at the rescaled
coordinates, and the timed rows are the first coordinates.  So the zoomed families have the form.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.exists_formReading`: the coordinates of the form.
* `CobordismGeneral.Generation.HasMorseCentre.zoom_heightAt_eq`,
  `CobordismGeneral.Generation.HasMorseCentre.rowZoom_timedAt_eq`: the zoomed times.
* `CobordismGeneral.Generation.HasMorseCentre.isMorseForm_of_times`: the form of a family with
  zoomed times.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo (zoom zoom_zero sq_mul_zoom_of_mem isSmoothAlongFibres_zoom_of_mem)
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)}

/-- **The coordinates of the form at the points over vectors**, smooth, determining the points,
with injective derivatives. -/
theorem HasMorseCentre.exists_formReading (h : HasMorseCentre σ c k) :
    ∃ (N : ℕ) (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len))
      (φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1))
      (F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ)
      (θ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1)),
      IsSmoothAlongFibres F univ ∧ (∀ q, fibreDeriv (fibreDeriv F) q ∈ morseForms k) ∧
      (∀ s, fibreDeriv F (θ (0, s), s) = 0) ∧ IsSmoothAlongFibres θ (coordDomain σ c) ∧
      ∀ q ∈ coordDomain σ c, (θ q, q.2) ∈ dom ∧
        inclLinear (n + 1) N (φ (θ q, q.2)) = coordPoint σ c q ∧ Injective (fibreDeriv θ q) ∧
        (coordPoint σ c q).2 (Fin.last n) = F (θ q, q.2) ∧
        ∀ (hk : k ≤ n) (i : Fin k),
          (coordPoint σ c q).2 (rowDir i) = θ q (i.castLE (hk.trans n.le_succ)) := by
  have hσ := h.isPatchedAround
  obtain ⟨N, dom, φ, F, hp, hF, hB, ht⟩ := h.form
  have hex : ∀ q : Coord (n + 1) × Canon.TopologicalSimplex a.len, ∃ x, q ∈ coordDomain σ c →
      (x, q.2) ∈ dom ∧ inclLinear (n + 1) N (φ (x, q.2)) = coordPoint σ c q := fun q ↦ by
    by_cases hq : q ∈ coordDomain σ c
    · obtain ⟨x, hx⟩ := hp.exists_param (hσ.coordPoint_spec hq).1
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun hq' ↦ absurd hq' hq⟩
  choose θ hθ using hex
  have hloc : ∀ q ∈ coordDomain σ c, ∃ V θ', IsOpen V ∧ q ∈ V ∧ IsSmoothAlongFibres θ' V ∧
      Injective (fibreDeriv θ' q) ∧ EqOn θ θ' V := fun q hq ↦ by
    obtain ⟨V, θ', hV, hqV, hθ', hall⟩ := hσ.exists_local_inverse hp hq
    refine ⟨V, θ', hV, hqV, hθ', (hall q hqV).2.2.2, fun q' hq' ↦ ?_⟩
    obtain ⟨hd, hx, hxe, -⟩ := hall q' hq'
    exact congrArg Prod.fst (hp.injOn (hθ q' hd).1 hx (Prod.ext
      (LeftInverse.injective projLinear_inclLinear ((hθ q' hd).2.trans hxe.symm)) rfl))
  refine ⟨N, dom, φ, F, θ, hF, hB, fun s ↦ ?_, IsSmoothAlongFibres.of_local fun q hq ↦ ?_,
    fun q hq ↦ ⟨(hθ q hq).1, (hθ q hq).2, ?_, ?_, fun hk i ↦ ?_⟩⟩
  · obtain ⟨hx, hxe⟩ := hθ _ (hσ.zero_mem_coordDomain s)
    rw [hσ.coordPoint_zero] at hxe
    exact (isCentre_inclLinear_iff hp hF (fun q hq ↦ (ht q hq).1) hx).1 (hxe.symm ▸ h.isCentre s)
  · obtain ⟨V, θ', hV, hqV, hθ', -, heq⟩ := hloc q hq
    exact ⟨V, hV, hqV, hθ'.congr hV heq⟩
  · obtain ⟨V, θ', hV, hqV, hθ', hinj, heq⟩ := hloc q hq
    have hev : (fun x ↦ θ (x, q.2)) =ᶠ[𝓝 q.1] fun x ↦ θ' (x, q.2) := by
      filter_upwards [(hV.preimage (Continuous.prodMk_left q.2)).mem_nhds
        (show (q.1, q.2) ∈ V from hqV)] with x hx
      exact heq hx
    change Injective (fderiv ℝ (fun x ↦ θ (x, q.2)) q.1)
    rw [hev.fderiv_eq]
    exact hinj
  · rw [← (hθ q hq).2, ← (ht _ (hθ q hq).1).1]
    rfl
  · rw [← (hθ q hq).2]
    exact (ht _ (hθ q hq).1).2 hk i

/-- A smooth right inverse, fibre by fibre, of a smooth map has injective derivatives along the
fibres. -/
theorem injective_fibreDeriv_of_rightInverse {P : Type} [TopologicalSpace P]
    {ξ η : Coord (n + 1) × P → Coord (n + 1)} {S T : Set (Coord (n + 1) × P)} (hS : IsOpen S)
    (hξ : IsSmoothAlongFibres ξ T) (hη : IsSmoothAlongFibres η S)
    (hmem : ∀ q ∈ S, (η q, q.2) ∈ T ∧ ξ (η q, q.2) = q.1) {q : Coord (n + 1) × P} (hq : q ∈ S) :
    Injective (fibreDeriv η q) := by
  have hid : HasFDerivAt (fun y ↦ ξ (η (y, q.2), q.2))
      (ContinuousLinearMap.id ℝ (Coord (n + 1))) q.1 := by
    refine (hasFDerivAt_id q.1).congr_of_eventuallyEq ?_
    filter_upwards [(hS.preimage (Continuous.prodMk_left q.2)).mem_nhds
      (show (q.1, q.2) ∈ S from hq)] with y hy
    exact (hmem _ hy).2
  have e := hid.unique (HasFDerivAt.comp (g := fun x ↦ ξ (x, q.2)) q.1
    (hξ.hasFDerivAt (q := (η q, q.2)) (hmem q hq).1) (hη.hasFDerivAt hq))
  intro v v' hvv'
  have e₁ := DFunLike.congr_fun e v
  have e₂ := DFunLike.congr_fun e v'
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at e₁ e₂
  rw [e₁, e₂, hvv']

/-- A zoomed translate of a function, shifted in value, has the second derivatives of the function
at the rescaled translated points. -/
theorem fibreDeriv_fibreDeriv_zoom_translate {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    {F G₀ : Coord (n + 1) × P → ℝ} {x₀ : P → Coord (n + 1)}
    (hG : ∀ q, G₀ q = F (q.1 + x₀ q.2, q.2)) (hG₀ : IsSmoothAlongFibres G₀ univ)
    (hG₀c : ∀ p, fibreDeriv G₀ (0, p) = 0) (C : Q → ℝ) (u : Q → P × ℝ) (q : Coord (n + 1) × Q) :
    fibreDeriv (fibreDeriv fun q ↦ C q.2 + zoom G₀ (q.1 - x₀ (u q.2).1, u q.2)) q =
      fibreDeriv (fibreDeriv F)
        ((u q.2).2 • (q.1 - x₀ (u q.2).1) + x₀ (u q.2).1, (u q.2).1) := by
  set F' : Coord (n + 1) × Q → ℝ := fun q ↦ C q.2 + zoom G₀ (q.1 - x₀ (u q.2).1, u q.2)
  have e₁ : ∀ y, fibreDeriv F' (y, q.2) =
      fibreDeriv (zoom G₀) (y - x₀ (u q.2).1, u q.2) := fun y ↦
    (fderiv_const_add (𝕜 := ℝ) (x := y)
      (f := fun x ↦ zoom G₀ (x - x₀ (u q.2).1, u q.2)) (C q.2)).trans
      (fderiv_comp_sub (f := fun x ↦ zoom G₀ (x, u q.2)) (x₀ (u q.2).1))
  have e₂ : fibreDeriv (fibreDeriv F') q =
      fibreDeriv (fibreDeriv (zoom G₀)) (q.1 - x₀ (u q.2).1, u q.2) := by
    change fderiv ℝ (fun y ↦ fibreDeriv F' (y, q.2)) q.1 = _
    rw [funext e₁]
    exact fderiv_comp_sub (f := fun x ↦ fibreDeriv (zoom G₀) (x, u q.2)) (x₀ (u q.2).1)
  have hG₁ : ∀ q, fibreDeriv G₀ q = fibreDeriv F (q.1 + x₀ q.2, q.2) := fun q ↦ by
    change fderiv ℝ (fun x ↦ G₀ (x, q.2)) q.1 = _
    simp only [hG]
    exact fderiv_comp_add_right (f := fun x ↦ F (x, q.2)) (x₀ q.2)
  rw [e₂, show u q.2 = ((u q.2).1, (u q.2).2) from rfl,
    fibreDeriv_fibreDeriv_zoom_of_mem isOpen_univ (fun _ _ _ _ ↦ trivial) hG₀ (hG₀c _) trivial]
  change fderiv ℝ (fun x ↦ fibreDeriv G₀ (x, (u q.2).1)) _ = _
  rw [funext fun x ↦ hG₁ (x, (u q.2).1)]
  exact fderiv_comp_add_right (f := fun x ↦ fibreDeriv F (x, (u q.2).1)) (x₀ (u q.2).1)

variable (h : HasMorseCentre σ c k)
include h

/-- The coordinates contain the multiples by factors up to one. -/
theorem HasMorseCentre.mul_smul_mem {w : Coord (n + 1)} {p : Canon.TopologicalSimplex a.len} {r : ℝ}
    (hq : (r • w, p) ∈ coordDomain σ c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((r * t) • w, p) ∈ coordDomain σ c := by
  rw [mul_comm, mul_smul]
  exact h.isRowCriticalFamily.star _ hq t ht

/-- At factors near zero a vector is in the coordinates. -/
theorem HasMorseCentre.eventually_smul_mem (w : Coord (n + 1))
    (p : Canon.TopologicalSimplex a.len) :
    ∀ᶠ r : ℝ in 𝓝 0, (r • w, p) ∈ coordDomain σ c :=
  (h.isRowCriticalFamily.isOpen.preimage (f := fun r : ℝ ↦ (r • w, p)) (by fun_prop)).mem_nhds
    (by simpa using h.isPatchedAround.zero_mem_coordDomain p)

/-- A function of the factor which is continuous along the vectors is so at zero. -/
theorem HasMorseCentre.continuousAt_zero_of_continuousOn {G : Type*} [TopologicalSpace G]
    {f : Coord (n + 1) × (Canon.TopologicalSimplex a.len × ℝ) → G}
    (hf : ContinuousOn f {q | (q.2.2 • q.1, q.2.1) ∈ coordDomain σ c}) (w : Coord (n + 1))
    (p : Canon.TopologicalSimplex a.len) : ContinuousAt (fun r : ℝ ↦ f (w, p, r)) 0 :=
  (hf.continuousAt ((h.isRowCriticalFamily.isOpen.preimage (by fun_prop)).mem_nhds
    (by simpa using h.isPatchedAround.zero_mem_coordDomain p))).comp
    (f := fun r : ℝ ↦ (w, p, r)) (by fun_prop)

variable {θ : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1)}
  (hθ : IsSmoothAlongFibres θ (coordDomain σ c))
include hθ

/-- The zoomed coordinates are continuous at zero along a vector. -/
theorem HasMorseCentre.continuousAt_rowZoom_zero (w : Coord (n + 1))
    (p : Canon.TopologicalSimplex a.len) :
    ContinuousAt (fun r : ℝ ↦ rowZoom θ (w, p, r)) 0 :=
  h.continuousAt_zero_of_continuousOn (isSmoothAlongFibres_rowZoom h.isRowCriticalFamily.isOpen
    h.isRowCriticalFamily.star hθ).continuousOn w p

/-- **The zoomed height** is the zoomed function of the form at the zoomed coordinates. -/
theorem HasMorseCentre.zoom_heightAt_eq
    {F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}
    {G₀ : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ}
    (hG : ∀ q, G₀ q = F (q.1 + θ (0, q.2), q.2)) (hG₀ : IsSmoothAlongFibres G₀ univ)
    (hG₀c : ∀ p, fibreDeriv G₀ (0, p) = 0)
    (hF : ∀ q ∈ coordDomain σ c, (coordPoint σ c q).2 (Fin.last n) = F (θ q, q.2)) :
    ∀ w p (r : ℝ), (r • w, p) ∈ coordDomain σ c →
      zoom (heightAt σ c) (w, p, r) = zoom G₀ (rowZoom θ (w, p, r), p, r) := by
  have hrow := h.isRowCriticalFamily
  have hσ := h.isPatchedAround
  have key : ∀ w p (r : ℝ), r ≠ 0 → (r • w, p) ∈ coordDomain σ c →
      zoom (heightAt σ c) (w, p, r) = zoom G₀ (rowZoom θ (w, p, r), p, r) := by
    intro w p r hr₀ hq
    refine mul_left_cancel₀ (pow_ne_zero 2 hr₀) ?_
    rw [sq_mul_zoom_of_mem hrow.isOpen hrow.smooth (hrow.critical p)
        fun t ht ↦ h.mul_smul_mem hq ht,
      sq_mul_zoom_of_mem isOpen_univ hG₀ (hG₀c p) fun _ _ ↦ trivial,
      smul_rowZoom hrow.isOpen hθ fun t ht ↦ h.mul_smul_mem hq ht, hG, hG]
    simp only [sub_add_cancel, zero_add, hrow.apply_zero, sub_zero]
    change (coordPoint σ c _).2 _ - (c p).2 _ = _
    rw [hF _ hq, ← hσ.coordPoint_zero p, hF _ (hσ.zero_mem_coordDomain p)]
  intro w p r hq
  rcases eq_or_ne r 0 with rfl | hr₀
  · have h₁ := h.continuousAt_zero_of_continuousOn (isSmoothAlongFibres_zoom_of_mem hrow.isOpen
      hrow.smooth hrow.star).continuousOn w p
    have h₂ : ContinuousAt (fun r : ℝ ↦ zoom G₀ (rowZoom θ (w, p, r), p, r)) 0 :=
      (continuousOn_univ.1 ((isSmoothAlongFibres_zoom_of_mem isOpen_univ hG₀ fun _ _ _ _ ↦
        trivial).mono (U := univ) fun _ _ ↦ trivial).continuousOn).continuousAt.comp
          (f := fun r : ℝ ↦ (rowZoom θ (w, p, r), p, r))
          ((h.continuousAt_rowZoom_zero hθ w p).prodMk (by fun_prop))
    exact ((h₁.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h₂).1 (eventually_nhdsWithin_iff.2
      ((h.eventually_smul_mem w p).mono fun r hr' hr₀ ↦ key w p r hr₀ hr'))).eq_of_nhds
  · exact key w p r hr₀ hq

/-- **The zoomed rows** are the zoomed coordinates up to the index. -/
theorem HasMorseCentre.rowZoom_timedAt_eq (hk : k ≤ n) {j : TimedDir n k} {i : Fin k}
    (hij : (rowDir i : Fin (n + 1)) = j.1.castSucc)
    (hF : ∀ q ∈ coordDomain σ c,
      (coordPoint σ c q).2 (rowDir i) = θ q (i.castLE (hk.trans n.le_succ))) :
    ∀ w p (r : ℝ), (r • w, p) ∈ coordDomain σ c →
      rowZoom (timedAt σ c k) (w, p, r) j =
        rowZoom θ (w, p, r) (i.castLE (hk.trans n.le_succ)) := by
  have hrow := h.isRowCriticalFamily
  have hσ := h.isPatchedAround
  have key : ∀ w p (r : ℝ), r ≠ 0 → (r • w, p) ∈ coordDomain σ c →
      rowZoom (timedAt σ c k) (w, p, r) j =
        rowZoom θ (w, p, r) (i.castLE (hk.trans n.le_succ)) := by
    intro w p r hr₀ hq
    refine mul_left_cancel₀ hr₀ ?_
    have e₁ := congrFun (smul_rowZoom hrow.isOpen hrow.smooth_rows
      fun t ht ↦ h.mul_smul_mem hq ht) j
    have e₂ := congrFun (smul_rowZoom hrow.isOpen hθ fun t ht ↦ h.mul_smul_mem hq ht)
      (i.castLE (hk.trans n.le_succ))
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hrow.rows_zero, Pi.zero_apply, sub_zero] at e₁
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at e₂
    rw [e₁, e₂]
    change (coordPoint σ c _).2 _ - (c p).2 _ = _
    rw [← hij, hF _ hq, ← hσ.coordPoint_zero p, hF _ (hσ.zero_mem_coordDomain p)]
  intro w p r hq
  rcases eq_or_ne r 0 with rfl | hr₀
  · have h₁ := (continuous_apply j).continuousAt.comp (h.continuousAt_zero_of_continuousOn
      (isSmoothAlongFibres_rowZoom hrow.isOpen hrow.star hrow.smooth_rows).continuousOn w p)
    have h₂ := (continuous_apply (i.castLE (hk.trans n.le_succ))).continuousAt.comp
      (h.continuousAt_rowZoom_zero hθ w p)
    exact ((h₁.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h₂).1 (eventually_nhdsWithin_iff.2
      ((h.eventually_smul_mem w p).mono fun r hr' hr₀ ↦ key w p r hr₀ hr'))).eq_of_nhds
  · exact key w p r hr₀ hq

/-- The zoomed coordinates tell the vectors over a parameter and a factor apart. -/
theorem HasMorseCentre.rowZoom_injective {N : ℕ}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
    (hread : ∀ q ∈ coordDomain σ c,
      inclLinear (n + 1) N (φ (θ q, q.2)) = coordPoint σ c q ∧ Injective (fibreDeriv θ q))
    {w w' : Coord (n + 1)} {p : Canon.TopologicalSimplex a.len} {r : ℝ}
    (hw : (r • w, p) ∈ coordDomain σ c) (hw' : (r • w', p) ∈ coordDomain σ c)
    (e : rowZoom θ (w, p, r) = rowZoom θ (w', p, r)) : w = w' := by
  have hσ := h.isPatchedAround
  rcases eq_or_ne r 0 with rfl | h0
  · rw [rowZoom_zero, rowZoom_zero] at e
    exact (hread _ (hσ.zero_mem_coordDomain _)).2 e
  · have e₃ := congrArg (r • ·) e
    rw [smul_rowZoom h.isRowCriticalFamily.isOpen hθ fun t ht ↦ h.mul_smul_mem hw ht,
      smul_rowZoom h.isRowCriticalFamily.isOpen hθ fun t ht ↦ h.mul_smul_mem hw' ht,
      sub_left_inj] at e₃
    have hp := ((hread _ hw).1.symm.trans
      ((congrArg (fun x ↦ inclLinear (n + 1) N (φ (x, p))) e₃).trans (hread _ hw').1))
    have hy := congrArg (coordAt σ c p) hp
    rw [(hσ.coordPoint_spec hw).2.1, (hσ.coordPoint_spec hw').2.1] at hy
    exact smul_right_injective _ h0 hy

omit h hθ

variable {m' N' : ℕ} {k' : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' b}
  {dom₀ : Set (Coord (n + 1) × Canon.TopologicalSimplex b.len)}
  {ψ : Coord (n + 1) × Canon.TopologicalSimplex b.len → (Fin N' → ℝ) × Coord (n + 1)}
  (hψ : IsPatchOf τ.family.total univ dom₀ ψ)
  (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × ℝ))
  (hmem : ∀ q ∈ dom₀, ((u q.2).2 • q.1, (u q.2).1) ∈ coordDomain σ c)
  (htimes : ∀ q ∈ dom₀, (ψ q).2 = zoomTimes σ c k (q.1, u q.2))

include h hψ hmem htimes in
/-- **A family with zoomed times has the Morse form** on everything, wherever its points are. -/
theorem HasMorseCentre.isMorseForm_of_times : IsMorseForm k τ.family.total univ := by
  have hσ := h.isPatchedAround
  have hrow := h.isRowCriticalFamily
  obtain ⟨N, dom, φ, F, θ, hF, hB, hcrit, hθ, hall⟩ := h.exists_formReading
  have hu : Continuous u := u.continuous
  have hopen : IsOpen dom₀ := hψ.isOpen
  -- the origin of the coordinates
  let x₀ : Canon.TopologicalSimplex a.len → Coord (n + 1) := fun p ↦ θ (0, p)
  have hx₀ : Continuous x₀ := hθ.continuousOn.comp_continuous (by fun_prop)
    fun p ↦ hσ.zero_mem_coordDomain p
  let ξ : Coord (n + 1) × Canon.TopologicalSimplex b.len → Coord (n + 1) :=
    fun q ↦ x₀ (u q.2).1 + rowZoom θ (q.1, u q.2)
  have hrz := isSmoothAlongFibres_rowZoom hrow.isOpen hrow.star hθ
  have hξ : IsSmoothAlongFibres ξ dom₀ := (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (n + 1) × Coord (n + 1) ↦ z.2) contDiff_snd
      (hx₀.comp (continuous_fst.comp hu)) _).add ((hrz.pullback hu).mono hmem)
  have hξd : ∀ q ∈ dom₀, fibreDeriv ξ q = fibreDeriv θ ((u q.2).2 • q.1, (u q.2).1) := fun q hq ↦ by
    have h₁ := hrz.hasFDerivAt (q := (q.1, u q.2)) (hmem q hq)
    rw [fibreDeriv_rowZoom hrow.isOpen hrow.star hθ (hmem q hq)] at h₁
    exact (h₁.const_add (x₀ (u q.2).1)).fderiv
  have hinj : InjOn (fun q ↦ (ξ q, q.2)) dom₀ := by
    rintro ⟨w, s⟩ hq ⟨w', s'⟩ hq' e
    obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
    exact Prod.ext (h.rowZoom_injective hθ (fun q hq ↦ ⟨(hall q hq).2.1, (hall q hq).2.2.1⟩)
      (hmem _ hq) (hmem _ hq') (add_left_cancel e₁)) rfl
  have : Nonempty (Coord (n + 1) × Canon.TopologicalSimplex b.len) := ⟨(0, stdSimplex.vertex 0)⟩
  obtain ⟨G, hGs, hG, hη⟩ := hξ.exists_openPartialHomeomorph_of_injOn hopen (fun q hq ↦
    ⟨(LinearEquiv.ofInjectiveEndo _ ((hξd q hq).symm ▸ (hall _ (hmem q hq)).2.2.1 :
      Injective (fibreDeriv ξ q).toLinearMap)).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun v ↦ rfl⟩) hinj
  let η : Coord (n + 1) × Canon.TopologicalSimplex b.len → Coord (n + 1) := fun q ↦ (G.symm q).1
  have hright : ∀ q ∈ G.target, (η q, q.2) = G.symm q ∧ (η q, q.2) ∈ dom₀ ∧
      ξ (η q, q.2) = q.1 := fun q hq ↦ by
    have e := G.right_inv hq
    rw [hG] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e' : (η q, q.2) = G.symm q := Prod.ext rfl e₂.symm
    exact ⟨e', e' ▸ hGs ▸ G.map_target hq, e'.symm ▸ e₁⟩
  have hbij : BijOn (fun q ↦ (η q, q.2)) G.target dom₀ :=
    hGs ▸ (G.symm.toPartialEquiv.bijOn).congr fun q hq ↦ (hright q hq).1.symm
  -- the rescaled function of the form
  let G₀ : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ :=
    fun q ↦ F (q.1 + x₀ q.2, q.2)
  have hG₀ : IsSmoothAlongFibres G₀ univ :=
    hF.comp (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (n + 1) × Coord (n + 1) ↦ z.1 + z.2) (contDiff_fst.add contDiff_snd)
      hx₀ univ) isOpen_univ isOpen_univ (mapsTo_univ _ _)
  have hG₀c : ∀ p, fibreDeriv G₀ (0, p) = 0 := fun p ↦ by
    refine (fderiv_comp_add_right (f := fun x ↦ F (x, p)) (x₀ p)).trans ?_
    rw [zero_add]
    exact hcrit p
  have hzG : IsSmoothAlongFibres (zoom G₀) univ :=
    (isSmoothAlongFibres_zoom_of_mem isOpen_univ hG₀ fun _ _ _ _ ↦ trivial).mono fun _ _ ↦ trivial
  let F' : Coord (n + 1) × Canon.TopologicalSimplex b.len → ℝ :=
    fun q ↦ (c (u q.2).1).2 (Fin.last n) + zoom G₀ (q.1 - x₀ (u q.2).1, u q.2)
  have hF' : IsSmoothAlongFibres F' univ :=
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (n + 1) × ℝ ↦ z.2) contDiff_snd
      ((continuous_apply (Fin.last n)).comp (continuous_snd.comp
        (hσ.continuous.comp (continuous_fst.comp hu)))) univ).add
      (((hzG.pullback hu).mono fun _ _ ↦ trivial).comp (IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord (n + 1) × Coord (n + 1) ↦ z.1 - z.2) (contDiff_fst.sub contDiff_snd)
        (hx₀.comp (continuous_fst.comp hu)) univ) isOpen_univ isOpen_univ (mapsTo_univ _ _))
  have hB' : ∀ q, fibreDeriv (fibreDeriv F') q ∈ morseForms k := fun q ↦
    fibreDeriv_fibreDeriv_zoom_translate (F := F) (x₀ := x₀) (fun _ ↦ rfl) hG₀ hG₀c
      (fun s ↦ (c (u s).1).2 (Fin.last n)) u q ▸ hB _
  -- the times in these coordinates
  have hlast := h.zoom_heightAt_eq hθ (G₀ := G₀) (fun _ ↦ rfl) hG₀ hG₀c
    fun q hq ↦ (hall q hq).2.2.2.1
  refine ⟨_, G.target, fun q ↦ ψ (η q, q.2), F',
    hψ.comp G.open_target hη hbij (fun q hq ↦ ?_), hF', hB', fun q hq ↦ ⟨?_, fun hk i ↦ ?_⟩⟩
  · exact injective_fibreDeriv_of_rightInverse G.open_target hξ hη (fun q hq ↦ (hright q hq).2) hq
  · obtain ⟨-, hd, he⟩ := hright q hq
    rw [htimes _ hd]
    change zoomTimes σ c k (η q, u q.2) (Fin.last n) = _
    rw [zoomTimes_last, hlast _ _ _ (hmem _ hd)]
    change _ + zoom G₀ (rowZoom θ (η q, u q.2), u q.2) = _
    rw [show rowZoom θ (η q, u q.2) = q.1 - x₀ (u q.2).1 from eq_sub_of_add_eq' he]
  · obtain ⟨-, hd, he⟩ := hright q hq
    let j : TimedDir n k :=
      ⟨⟨n + i - k, by omega⟩, by rw [morseStart_of_le hk]; simp only; omega⟩
    have hij : (rowDir i : Fin (n + 1)) = j.1.castSucc :=
      Fin.ext (by simp only [j, val_rowDir, Fin.val_castSucc])
    rw [htimes _ hd]
    change zoomTimes σ c k (η q, u q.2) (rowDir i) = _
    rw [hij, zoomTimes_timed, h.rowZoom_timedAt_eq hθ hk hij (fun q hq ↦ (hall q hq).2.2.2.2 hk i)
        _ _ _ (hmem _ hd), ← hij,
      ← hσ.coordPoint_zero (u q.2).1, (hall _ (hσ.zero_mem_coordDomain _)).2.2.2.2 hk i]
    exact congrFun he _

end CobordismGeneral.Generation
