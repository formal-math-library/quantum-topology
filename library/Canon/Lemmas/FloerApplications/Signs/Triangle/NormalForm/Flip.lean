/-
The half turn of the strip on normal forms and on normalised systems of signs.
-/
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedSections
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio

/-!
# Normal forms on the half turned strip

The half turn `(s, t) ↦ (1 - s, -t)` exchanges the ends, which change sign, and multiplies the
Cauchy-Riemann operator by `-1`.  A normalised system of signs is unchanged by it on normal forms
whose ends differ by one turn: the half turn of an insertion of one zero, turned once, is an
insertion of one zero.

## Main definitions

* `FarFloer.Signs.flipField`, `FarFloer.Signs.flipOut`, `FarFloer.Signs.flipBack`: the half turn
  on potentials, right-hand sides and sections.

## Main results

* `FarFloer.Signs.isPotential_flip`, `FarFloer.Signs.modelOperator_flip`: the turned normal form.
* `FarFloer.Signs.isModelSign_flip`: the orientations read on the turned strip.
* `FarFloer.Signs.sign_flip_shiftEnd_one`: a normalised system and the half turn.
-/

open scoped ContDiff Topology Pointwise
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis.StripTurn (turn turn_apply turn_turn turn_mem_strip_iff contDiff_turn
  hasFDerivAt_turn)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The potential on the half turned strip. -/
def flipField (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  -S (turn q)

/-- A section read on the half turned strip. -/
def flipBack (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun f q := f (turn q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A right-hand side read on the half turned strip. -/
def flipOut (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) :=
  -flipBack d

/-- The derivatives after the half turn have the norms of those before it. -/
theorem norm_iteratedFDerivWithin_comp_turn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × ℝ → F) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    ‖iteratedFDerivWithin ℝ n (fun q => g (turn q)) strip p‖ =
      ‖iteratedFDerivWithin ℝ n g strip (turn p)‖ := by
  let e : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ := LinearIsometryEquiv.neg ℝ
  have he : (fun q => g (turn q)) = fun q => (g ∘ e) (q + (((-1 : ℝ), (0 : ℝ)) : ℝ × ℝ)) := by
    funext q
    simp only [e, Function.comp_apply, LinearIsometryEquiv.coe_neg, turn_apply]
    congr 1
    ext <;> simp [sub_eq_add_neg, add_comm]
  have hv : ((((-1 : ℝ), (0 : ℝ)) : ℝ × ℝ) +ᵥ strip) = e ⁻¹' strip := by
    ext q
    simp only [e, mem_preimage, LinearIsometryEquiv.coe_neg, Set.mem_vadd_set_iff_neg_vadd_mem,
      strip, mem_prod, mem_univ, and_true, vadd_eq_add, Prod.fst_add, Prod.fst_neg, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hx : e (p + (((-1 : ℝ), (0 : ℝ)) : ℝ × ℝ)) = turn p := by
    simp only [e, LinearIsometryEquiv.coe_neg, turn_apply]
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [he, iteratedFDerivWithin_comp_add_right (f := g ∘ e), hv,
    e.norm_iteratedFDerivWithin_comp_right g uniqueDiffOn_strip
      (by rw [hx]; exact turn_mem_strip_iff.2 hp), hx]

/-- The half turn keeps the decaying right-hand sides. -/
theorem flipBack_mem_stripTargets {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    flipBack d f ∈ stripTargets d := by
  refine ⟨fun p hp => hf.1 _ fun h => hp (turn_mem_strip_iff.1 h),
    hf.2.1.comp contDiff_turn.contDiffOn fun p hp => turn_mem_strip_iff.2 hp, fun n => ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 n
  refine ⟨δ, hδ, C, fun p hp => ?_⟩
  show ‖iteratedFDerivWithin ℝ n (fun q => f (turn q)) strip p‖ ≤ _
  rw [norm_iteratedFDerivWithin_comp_turn f n hp]
  simpa [turn_apply] using hC _ (turn_mem_strip_iff.2 hp)

/-- The half turn keeps the admitted unknowns. -/
theorem flipBack_mem_stripSections {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripSections d) :
    flipBack d f ∈ stripSections d := by
  refine ⟨flipBack_mem_stripTargets hf.1, fun t => ?_⟩
  show f (turn (0, t)) ∈ _ ∧ f (turn (1, t)) ∈ _
  simpa [turn_apply] using And.intro (hf.2 (-t)).2 (hf.2 (-t)).1

/-- Two half turns change nothing. -/
theorem flipBack_flipBack (f : ℝ × ℝ → Fin d → ℂ) : flipBack d (flipBack d f) = f :=
  funext fun q => congrArg f (turn_turn q)

variable (d) in
/-- The half turn changes the sections. -/
def flipChange :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) where
  out := flipOut d
  back := flipBack d
  bijOn_out := by
    have hm : ∀ f ∈ targetSubmodule d, flipOut d f ∈ targetSubmodule d := fun f hf =>
      (targetSubmodule d).neg_mem (flipBack_mem_stripTargets hf)
    have hi : ∀ f, flipOut d (flipOut d f) = f := fun f => by
      simp [flipOut, flipBack_flipBack]
    exact ⟨hm, fun f _ g _ e => by rw [← hi f, ← hi g, e], fun f hf => ⟨_, hm f hf, hi f⟩⟩
  bijOn_back :=
    ⟨fun f hf => flipBack_mem_stripSections hf,
      fun f _ g _ e => by rw [← flipBack_flipBack f, ← flipBack_flipBack g, e],
      fun f hf => ⟨_, flipBack_mem_stripSections hf, flipBack_flipBack f⟩⟩
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨turn p, ℓ, turn_mem_strip_iff.2 hp, rfl⟩
  exists_form := by
    rintro q' ⟨p, ℓ, hp, rfl⟩
    refine ⟨_, ⟨turn p, ℓ, turn_mem_strip_iff.2 hp, rfl⟩, fun u _ => ?_⟩
    exact congrArg (fun x => ℓ (u x)) (turn_turn p).symm

/-- The derivative within the strip after the half turn. -/
theorem fderivWithin_comp_turn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} (hg : ContDiffOn ℝ ∞ g strip) {p : ℝ × ℝ} (hp : p ∈ strip) :
    fderivWithin ℝ (fun q => g (turn q)) strip p = -fderivWithin ℝ g strip (turn p) := by
  have h := ((hg.differentiableOn (by simp) _ (turn_mem_strip_iff.2 hp)).hasFDerivWithinAt.comp p
    (hasFDerivAt_turn p).hasFDerivWithinAt fun q hq => turn_mem_strip_iff.2 hq).fderivWithin
      (uniqueDiffOn_strip p hp)
  rw [show fderivWithin ℝ (fun q => g (turn q)) strip p = _ from h]
  simp

/-- The half turn carries the normal form of a potential to that of the turned potential. -/
theorem modelOperator_flip {u : ℝ × ℝ → Fin d → ℂ} (hu : u ∈ stripSections d) :
    modelOperator (flipField S) u = flipOut d (modelOperator S (flipBack d u)) := by
  funext p
  show _ = -(modelOperator S (fun q => u (turn q)) (turn p))
  by_cases hp : p ∈ strip
  · simp only [fieldOperator, if_pos hp, if_pos (turn_mem_strip_iff.2 hp),
      fderivWithin_comp_turn hu.1.2.1 (turn_mem_strip_iff.2 hp), turn_turn, flipField,
      neg_apply, map_neg, neg_add, neg_neg]
  · simp [fieldOperator, hp, show turn p ∉ strip from fun h => hp (turn_mem_strip_iff.1 h)]

/-- The ends of the turned potential change sign. -/
theorem diagI_neg (a : Fin d → ℝ) : diagI (-a) = -diagI a := by
  ext v k
  simp [diagI]

/-- The turned potential has the ends exchanged and with the opposite sign. -/
theorem isPotential_flip (hS : IsPotential a b S) : IsPotential (-b) (-a) (flipField S) := by
  refine ⟨(hS.contDiffOn.comp contDiff_turn.contDiffOn
    fun p hp => turn_mem_strip_iff.2 hp).neg, ?_, ?_⟩
  all_goals
    intro n
  · obtain ⟨δ, hδ, C, R, hC⟩ := hS.right n
    refine ⟨δ, hδ, C, R, fun p hp hR => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hR
    have := hC (turn p) (turn_mem_strip_iff.2 hp) (by simp [turn_apply]; linarith)
    rw [show (fun q => flipField S q - diagI (-b)) = -fun q => S (turn q) - diagI b from
      funext fun q => by simp [flipField, diagI_neg, neg_add_eq_sub],
      iteratedFDerivWithin_neg_apply uniqueDiffOn_strip hp, norm_neg,
      norm_iteratedFDerivWithin_comp_turn (fun q => S q - diagI b) n hp]
    simpa [turn_apply] using this
  · obtain ⟨δ, hδ, C, R, hC⟩ := hS.left n
    refine ⟨δ, hδ, C, R, fun p hp hR => ?_⟩
    simp only [Units.val_one, Int.cast_one, one_mul] at hR
    have := hC (turn p) (turn_mem_strip_iff.2 hp) (by simp [turn_apply]; linarith)
    rw [show (fun q => flipField S q - diagI (-a)) = -fun q => S (turn q) - diagI a from
      funext fun q => by simp [flipField, diagI_neg, neg_add_eq_sub],
      iteratedFDerivWithin_neg_apply uniqueDiffOn_strip hp, norm_neg,
      norm_iteratedFDerivWithin_comp_turn (fun q => S q - diagI a) n hp]
    simpa [turn_apply] using this

/-- A vector with no component a multiple of `π` has the opposite vector of this kind. -/
theorem isGeneric_neg (ha : IsGeneric a) : IsGeneric (-a) := fun k n h =>
  ha k (-n) (by push_cast; simp only [Pi.neg_apply] at h; linarith)

/-- Orientations are read on the half turned strip. -/
theorem isModelSign_flip (ha : IsGeneric a) (hb : IsGeneric b)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign (-b) (-a) sgn) :
    IsModelSign a b fun S f => sgn (flipField S) (f.transport (flipOut d) (flipBack d)) :=
  h.pullback (stripModel d) ha hb (flipChange d) flipField (fun _ hS => isPotential_flip hS)
    (fun S hS τ₀ hτ₀ ε hε => (hS τ₀ hτ₀ ε hε).mono fun τ hτ p hp => by
      rw [show flipField (S τ) p - flipField (S τ₀) p = -(S τ (turn p) - S τ₀ (turn p)) by
        simp only [flipField]; abel, norm_neg]
      exact hτ _ (turn_mem_strip_iff.2 hp))
    fun _ _ _ hu => modelOperator_flip hu

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- A sign system is one on the invertible constant normal forms. -/
theorem sign_noBorder_eq_one (hs : IsSignSystem sgn) (ha : IsGeneric a) :
    sgn a a (fun _ => diagI a) (noBorder d) = 1 := by
  have hf := isModelFraming_noBorder (d := d) ha
  obtain ⟨T₀, hT⟩ := hs.glue a a a ha ha ha 1 _ _ _ _ (isPotential_diagI a)
    (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) (isPotential_diagI a)
    (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) hf hf
  have e := (hT T₀ le_rfl).2
  rw [show glueField (fun _ => diagI a) (fun _ => diagI a) T₀ = fun _ => diagI a from
      funext fun p => by simp [glueField],
    show gluedBorder (noBorder d) (noBorder d) T₀ = noBorder d from eq_noBorder rfl rfl] at e
  rcases (hs.isModelSign a a ha ha).eq_one_or _ _ (isPotential_diagI a) hf with h | h
  · exact h
  · rw [h] at e
    norm_num [noBorder] at e

/-- The field of an insertion of one zero after the half turn and one turn. -/
def flipInsertion (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) q.1).comp (M (turn q))

/-- The turn, the half turn and a multiplication of right-hand sides are one multiplication. -/
theorem flipInsertion_fieldMul (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (w : ℝ × ℝ → Fin d → ℂ) :
    turnSection 1 (flipOut d fun q => M q (w q)) =
      fun q => flipInsertion M q (flipOut d w q) := by
  funext q
  simp [turnSection, flipOut, flipBack, flipInsertion]

/-- A turn undone. -/
theorem endRotation_one_neg_one (s : ℝ) (w : Fin d → ℂ) :
    FloerAnalysis.TR.endRotation (shiftEnd 1 (0 : Fin d → ℝ)) s
      (FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) s w) = w := by
  simpa using turn_inv (-1) s w

/-- The field after the half turn and the turn is smooth. -/
theorem contDiffOn_flipInsertion {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContDiffOn ℝ ∞ M strip) : ContDiffOn ℝ ∞ (flipInsertion M) strip :=
  (((FloerAnalysis.TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn).clm_comp
    (hM.comp contDiff_turn.contDiffOn fun _ hq => turn_mem_strip_iff.2 hq)

/-- The field after the half turn and the turn has the exchanged limits, turned. -/
theorem convergesAtEnd_flipInsertion {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContDiffOn ℝ ∞ M strip) {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}
    (hl : ContDiff ℝ ∞ l) (hc : ConvergesAtEnd M l σ)
    {m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hm : ∀ s w, FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) s (l (1 - s) w) =
      m s w) : ConvergesAtEnd (flipInsertion M) m (-σ) := by
  have hc' : ConvergesAtEnd (fun q => M (turn q)) (fun s => l (1 - s)) (-σ) := by
    intro n
    obtain ⟨δ, hδ, C, R, hC⟩ := hc n
    refine ⟨δ, hδ, C, R, fun q hq hR => ?_⟩
    have := hC (turn q) (turn_mem_strip_iff.2 hq) (by
      simp only [Units.val_neg, Int.cast_neg] at hR
      simp [turn_apply]
      linarith)
    rw [show (fun q : ℝ × ℝ => M (turn q) - l (1 - q.1)) =
      fun q => (fun x : ℝ × ℝ => M x - l x.1) (turn q) from funext fun q => by simp [turn_apply],
      norm_iteratedFDerivWithin_comp_turn (fun x : ℝ × ℝ => M x - l x.1) n hq]
    simpa [turn_apply] using this
  exact (((EndLimit.of_fst (FloerAnalysis.TR.contDiff_endRotation _).contDiffOn (-σ)).mul
    (endLimit_of_convergesAtEnd (R := 0)
      ((hM.comp contDiff_turn.contDiffOn fun _ hq => turn_mem_strip_iff.2 hq).mono
        inter_subset_left)
      (hl.comp (contDiff_const.sub contDiff_id)).contDiffOn hc')).congr_limit (m := m)
      fun s _ => (ContinuousLinearMap.ext fun w => hm s w).symm).convergesAtEnd

/-- The turned field at the two edges. -/
theorem flipInsertion_edge {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ∀ t : ℝ, M (0, t) = ContinuousLinearMap.id ℝ _ ∧ M (1, t) = ContinuousLinearMap.id ℝ _)
    {s : ℝ} (hs : s = 0 ∨ s = 1) (t : ℝ) :
    flipInsertion M (s, t) = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun w => by
    have hw := endRotation_shiftEnd_edge (d := d) (-1) hs w
    rcases hs with rfl | rfl <;>
      simpa [flipInsertion, turn_apply, (hM (-t)).1, (hM (-t)).2] using hw

/-- On the kernel at a point the derivative of the field changes sign and is turned. -/
theorem fderivWithin_flipInsertion {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ContDiffOn ℝ ∞ M strip) {p : ℝ × ℝ} (hp : p ∈ strip) {w : Fin d → ℂ} (hw : M p w = 0)
    (e : ℝ × ℝ) : fderivWithin ℝ (flipInsertion M) strip (turn p) e w =
      -FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) (turn p).1
        (fderivWithin ℝ M strip p e w) := by
  have hq := turn_mem_strip_iff.2 hp
  have h1 : DifferentiableWithinAt ℝ
      (fun q : ℝ × ℝ => FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) q.1) strip
      (turn p) :=
    ((((FloerAnalysis.TR.contDiff_endRotation (shiftEnd (-1) (0 : Fin d → ℝ))).comp
      contDiff_fst : ContDiff ℝ ∞ _)).differentiable (by simp) _).differentiableWithinAt
  have h2 : DifferentiableWithinAt ℝ (fun q => M (turn q)) strip (turn p) :=
    (hM.comp contDiff_turn.contDiffOn fun _ hq => turn_mem_strip_iff.2 hq).differentiableOn
      (by simp) _ hq
  unfold flipInsertion
  rw [fderivWithin_clm_comp (uniqueDiffOn_strip _ hq) h1 h2, fderivWithin_comp_turn hM hq]
  simp [turn_turn, hw]

/-- The normal forms after the half turn and the turn correspond by the field. -/
theorem operator_flipInsertion {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {n : ℕ}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    modelOperator (turnPotential 1 (flipField S')) (fun q => flipInsertion M q (ξ q)) =
      fun q => flipInsertion M q (modelOperator (flipField S) ξ q) := by
  have hη := flipBack_mem_stripSections hξ
  have hM : HasBoundedDeriv M strip := hasBoundedDeriv_of_endLimits h.contDiffOn
    (endLimit_of_convergesAtEnd (R := 0) (h.contDiffOn.mono inter_subset_left)
      (FloerAnalysis.TR.contDiff_endRotation _).contDiffOn h.right)
    (endLimit_of_convergesAtEnd (R := 0) (h.contDiffOn.mono inter_subset_left)
      contDiffOn_const h.left)
  have hMη : fieldMul M (flipBack d ξ) ∈ stripSections d :=
    ⟨clm_apply_mem_stripTargets hM hη.1, fun t => by
      simp only [fieldMul_apply, (h.edges t).1, (h.edges t).2, ContinuousLinearMap.id_apply]
      exact hη.2 t⟩
  set w := flipBack d (fieldMul M (flipBack d ξ)) with hw
  have hwm : w ∈ stripSections d := flipBack_mem_stripSections hMη
  have hu : turnSection 1 w ∈ stripSections d := by
    have := (turnChange d (-1)).bijOn_back.mapsTo hwm
    rwa [(turnChange_maps (d := d) (-1)).2, neg_neg] at this
  have e : (fun q => flipInsertion M q (ξ q)) = turnSection 1 w := by
    funext q
    simp [hw, flipInsertion, turnSection, flipBack, turn_turn]
  rw [e, modelOperator_turn _ 1 hu, (turnChange_maps (d := d) 1).1,
    (turnChange_maps (d := d) 1).2, turnSection_add, neg_add_cancel, turnSection_zero,
    modelOperator_flip hwm, hw, flipBack_flipBack,
    show (fieldMul M (flipBack d ξ) : ℝ × ℝ → Fin d → ℂ) = fun q => M q (flipBack d ξ q) from rfl,
    h.operator_comp _ hη, flipInsertion_fieldMul, modelOperator_flip hξ]

/-- The half turn followed by one turn makes an insertion of one zero again one. -/
theorem isInsertion_flip {S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin 1 → ℝ × ℝ}
    {v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ} (h : IsInsertion a b S S' M p v) :
    IsInsertion (-b) (-a) (flipField S) (turnPotential 1 (flipField S')) (flipInsertion M)
      (fun k => turn (p k))
      fun k => (v k).comp
        (FloerAnalysis.TR.endRotation (shiftEnd 1 (0 : Fin d → ℝ)) (turn (p k)).1) where
  potential := isPotential_flip h.potential
  potential' := by
    have hsum : shiftEnd 1 (-shiftEnd ((1 : ℕ) : ℤ) b) = -b := by
      funext i
      simp only [shiftEnd, Pi.neg_apply]
      split <;> push_cast <;> ring
    have := (isPotential_flip h.potential').turn 1
    rw [hsum] at this
    simpa using this
  contDiffOn := contDiffOn_flipInsertion h.contDiffOn
  map_smul_I q hq w := by
    rw [flipInsertion, ContinuousLinearMap.comp_apply, h.map_smul_I _ (turn_mem_strip_iff.2 hq),
      FloerAnalysis.TR.endRotation_smul_I]
    rfl
  edges t := ⟨flipInsertion_edge h.edges (Or.inl rfl) t, flipInsertion_edge h.edges (Or.inr rfl) t⟩
  left := convergesAtEnd_flipInsertion h.contDiffOn (FloerAnalysis.TR.contDiff_endRotation _)
    h.right fun s w => funext fun i => by
      simp only [FloerAnalysis.TR.endRotation_apply, shiftEnd, Pi.zero_apply, ← mul_assoc,
        ← Complex.exp_add, ContinuousLinearMap.id_apply]
      split
      · rw [show (((0 + 2 * Real.pi * ((-1 : ℤ) : ℝ) : ℝ)) : ℂ) * Complex.I * (s : ℂ) +
            (((0 + 2 * Real.pi * ((-((1 : ℕ) : ℤ) : ℤ) : ℝ) : ℝ)) : ℂ) * Complex.I *
              ((1 - s : ℝ) : ℂ) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, one_mul]
      · simp
  right := by
    simpa using convergesAtEnd_flipInsertion h.contDiffOn contDiff_const h.left
      (m := fun s => FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) s)
      fun _ _ => rfl
  injective := fun i j _ => Subsingleton.elim i j
  interior k := by
    refine ⟨?_, mem_univ _⟩
    have := (h.interior k).1
    simp only [turn_apply, mem_Ioo] at this ⊢
    constructor <;> linarith [this.1, this.2]
  bijective q hq hne := by
    have hE : Function.Bijective
        (FloerAnalysis.TR.endRotation (shiftEnd (-1) (0 : Fin d → ℝ)) q.1) :=
      ⟨fun x y e => by rw [← endRotation_one_neg_one q.1 x, e, endRotation_one_neg_one],
        fun z => ⟨_, turn_inv 1 q.1 z⟩⟩
    exact hE.comp (h.bijective _ (turn_mem_strip_iff.2 hq) fun ⟨k, hk⟩ =>
      hne ⟨k, by simp only [hk, turn_turn]⟩)
  surjective k z := by
    obtain ⟨w, rfl⟩ := h.surjective k z
    exact ⟨_, congrArg (v k) (endRotation_one_neg_one _ w)⟩
  eq_zero_iff k w := by
    rw [ContinuousLinearMap.comp_apply, h.eq_zero_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [flipInsertion, ContinuousLinearMap.comp_apply, turn_turn, hx, turn_inv]
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [flipInsertion, ContinuousLinearMap.comp_apply, turn_turn,
        endRotation_one_neg_one]⟩
  simpleZero k := by
    obtain ⟨w, hw, hne, hI⟩ := h.simpleZero k
    have hp : p k ∈ strip := ⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩
    refine ⟨w, by simp [flipInsertion, turn_turn, hw]; rfl, ?_⟩
    simp only [fderivWithin_flipInsertion h.contDiffOn hp hw, map_neg,
      ContinuousLinearMap.comp_apply, endRotation_one_neg_one, neg_ne_zero, hI, mul_neg]
    exact ⟨hne, trivial⟩
  apply_smul_I k w := by
    rw [ContinuousLinearMap.comp_apply, FloerAnalysis.TR.endRotation_smul_I, h.apply_smul_I]
    rfl
  operator_comp ξ hξ := operator_flipInsertion h hξ

/-- **A normalised system and the half turn.**  On normal forms whose ends differ by one turn a
normalised system of signs reads the same on the half turned strip. -/
theorem sign_flip_shiftEnd_one (hs : IsSignSystem sgn)
    (hins : ∀ a b, IsGeneric a → IsGeneric b →
      ∀ (n : ℕ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
        (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
        IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' M p v 1)
    (ha : IsGeneric a) {f : StripBorder d}
    (hS : IsPotential a (shiftEnd 1 a) S) (hf : IsModelFraming f S) :
    sgn (-shiftEnd 1 a) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) =
      sgn a (shiftEnd 1 a) S f := by
  have ha' : IsGeneric (shiftEnd 1 a) := ha.shiftEnd 1
  have hflip : IsModelSign a (shiftEnd 1 a) fun S f =>
      sgn (-shiftEnd 1 a) (-a) (flipField S) (f.transport (flipOut d) (flipBack d)) :=
    isModelSign_flip ha ha' (hs.isModelSign _ _ (isGeneric_neg ha') (isGeneric_neg ha))
  obtain ⟨η, -, hη⟩ := (hs.isModelSign _ _ ha ha').exists_eq_mul (stripModel d) ha ha' hflip
  refine (hη S f hS hf).trans ?_
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [Subsingleton.elim (shiftEnd 1 a) a] at hη ⊢
    have e := hη _ _ (isPotential_diagI a) (isModelFraming_noBorder ha)
    rw [sign_noBorder_eq_one hs ha, mul_one] at e
    rw [← e, show (flipField fun _ => diagI a) = fun _ => diagI (-a) from
        funext fun _ => (diagI_neg a).symm,
      show (noBorder 0).transport (flipOut 0) (flipBack 0) = noBorder 0 from eq_noBorder rfl rfl,
      sign_noBorder_eq_one hs (isGeneric_neg ha), one_mul]
  have := NeZero.mk hd.ne'
  have h0 : ((1 / 2, 0) : ℝ × ℝ).1 ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨S', M, p, v, h⟩ : ∃ (S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (p : Fin 1 → ℝ × ℝ) (v : Fin 1 → (Fin d → ℂ) →L[ℝ] ℂ),
      IsInsertion a a (fun _ => diagI a) S' M p v := by
    have h := isInsertion_normal (d := d) a a h0
    rw [show stdPotential a a = fun _ => diagI a from funext fun q => by
      simp only [stdPotential]; module] at h
    exact ⟨_, _, _, _, h⟩
  have hn := isModelFraming_noBorder (d := d) ha
  set Q : (ℝ × ℝ → Fin d → ℂ) → Fin (noBorder d).n → ℝ := fun _ => Fin.elim0
  have hQ : IsLift M (noBorder d) Q :=
    { mem := fun i => Fin.elim0 i, eq := fun _ _ => funext fun i => Fin.elim0 i }
  have hP : IsPotential a (shiftEnd 1 a) S' := by simpa using h.potential'
  have hb := h.isFraming_of_isLift ha ha hn hQ
  set B := StripRep.sphereSumBorder (noBorder d) M Q p v with hB
  have e1 : sgn a (shiftEnd 1 a) S' B = 1 := by
    have := hins a a ha ha 1 _ _ _ _ _ h (noBorder d) Q hn hQ
    rwa [Nat.cast_one, sign_noBorder_eq_one hs ha, one_mul] at this
  have hm := isInsertion_flip h
  rw [show (flipField fun _ => diagI a) = fun _ => diagI (-a) from
    funext fun _ => (diagI_neg a).symm] at hm
  have hn' := isModelFraming_noBorder (d := d) (isGeneric_neg ha)
  have e2 : sgn (-a) (shiftEnd 1 (-a)) (turnPotential 1 (flipField S'))
      ((B.transport (flipOut d) (flipBack d)).transport (turnSection 1)
        (turnSection (-1))) = 1 := by
    have := hins _ _ (isGeneric_neg ha) (isGeneric_neg ha) 1 _ _ _ _ _ hm (noBorder d) Q hn'
      { mem := fun i => Fin.elim0 i, eq := fun _ _ => funext fun i => Fin.elim0 i }
    rw [Nat.cast_one, sign_noBorder_eq_one hs (isGeneric_neg ha), one_mul] at this
    refine Eq.trans (congrArg _ ?_) this
    refine border_ext (funext fun u => funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i =>
      simp [turnSection, flipBack, noBorder]
      rfl
  have e3 := hs.turn _ _ (isGeneric_neg ha') (isGeneric_neg ha) _ _ 1 (isPotential_flip hP)
    ((flipChange d).isFraming
      ⟨((stripModel d).realises _ _ _ ha ha' hP).isLinearMap,
        fun u hu => ((stripModel d).realises _ _ _ ha ha' hP).mapsTo ⟨u, hu⟩,
        fun u hu => modelOperator_flip hu⟩ hb)
  rw [show shiftEnd 1 (-shiftEnd 1 a) = -a by
    funext i
    simp only [shiftEnd, Pi.neg_apply]
    split <;> push_cast <;> ring] at e3
  have e := hη S' B hP hb
  rw [e1, mul_one] at e
  rw [← e]
  show _ * _ = _
  rw [show (flipOut d : _ → _) = (flipChange d).out from rfl,
    show (flipBack d : _ → _) = (flipChange d).back from rfl, ← e3]
  exact (congrArg (· * sgn a (shiftEnd 1 a) S f) e2).trans (one_mul _)

end FarFloer.Signs
