/-
The sign of gluing at the last corner from that at the first one after one turn.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleParity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.SideBorders

/-!
# Exchanging the first and the last corner

One turn of the triangle carries a gluing at the last corner to a gluing of the half turned strip
at the first corner, up to small errors.  So orientations that are multiplicative at the first
corner are, read through the turn and the half turn, multiplicative at the last one, with the
sign of moving the strip past the triangle: the product of the two degrees.

## Main results

* `FarFloer.Signs.IsTriangleModelSign.exists_eq_of_near_append`: nearby second blocks.
* `FarFloer.Signs.IsIncomingSign.rotate`: the exchange.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis.StripTurn (turn_apply)
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleForms)
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder outgoingBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c c' : Fin d → ℝ}

/-- An orientation takes one value on two appended borders whose second blocks are near. -/
theorem IsTriangleModelSign.exists_eq_of_near_append (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) {sgn : SignFunction d} (h : IsTriangleModelSign a b c sgn) (C : ℝ)
    (g k : StripBorder d) :
    ∃ δ > 0, ∀ S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTrianglePotential a b c S → IsTrianglePotential a b c S' →
      (∀ x ∈ triangleStrip, ‖triangleWeight x • (S' x - S x)‖ ≤ δ) →
      ∀ o o' e e' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ,
        HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d S)
          (g.append (k.transport o e)) C →
        (∀ i, (fun u => k.Q (e' u) i) ∈ triangleForms d) →
        ∀ (ho : ∀ j, o (k.ψ j) ∈ triangleTargetSubmodule d)
          (ho' : ∀ j, o' (k.ψ j) ∈ triangleTargetSubmodule d),
        (∀ j, ‖(triangleSpaces d).tgt ⟨o' (k.ψ j), ho' j⟩ -
          (triangleSpaces d).tgt ⟨o (k.ψ j), ho j⟩‖ ≤ δ) →
        (∀ i (w : TriangleW d), |k.Q (e' (rep w)) i - k.Q (e (rep w)) i| ≤ δ * ‖w‖) →
          IsTriangleFraming (g.append (k.transport o' e')) S' ∧
            sgn S' (g.append (k.transport o' e')) = sgn S (g.append (k.transport o e)) := by
  obtain ⟨mg, ng, ψg, Qg, Mg⟩ := g
  obtain ⟨m, n, ψ, Q, M⟩ := k
  obtain ⟨δ, hδ, hnear⟩ := h.exists_eq_of_near ha hb hc C (mg + m) (ng + n)
  refine ⟨δ, hδ, fun S S' hS hS' hSS o o' e e' hinv hQ' ho ho' hψn hQn => ?_⟩
  obtain ⟨hQ, hψ, -⟩ := id hinv
  have hg : ∀ j : Fin mg, ψg j ∈ triangleTargetSubmodule d := fun j => by
    have : Fin.append ψg (fun j => o (ψ j)) (Fin.castAdd m j) ∈ triangleTargetSubmodule d :=
      hψ (Fin.castAdd m j)
    simpa using this
  have hgQ : ∀ i : Fin ng, (fun u => Qg u i) ∈ triangleForms d := fun i => by
    have : (fun u => Fin.append (Qg u) (Q (e u)) (Fin.castAdd n i)) ∈ triangleForms d :=
      hQ (Fin.castAdd n i)
    simpa using this
  refine hnear S S' hS hS' hSS (Fin.append ψg fun j => o (ψ j)) (Fin.append ψg fun j => o' (ψ j))
    (fun u => Fin.append (Qg u) (Q (e u))) (fun u => Fin.append (Qg u) (Q (e' u))) _ hψ
    (Fin.addCases (fun j => by simpa using hg j) fun j => by rw [Fin.append_right]; exact ho' j)
    hinv
    (Fin.addCases (fun i => by simpa using hgQ i) fun i => by
      simp only [Fin.append_right]
      exact hQ' i)
    (Fin.addCases (fun j => ?_) fun j => ?_) (Fin.addCases (fun i w => ?_) fun i w => ?_)
  · simp [hδ.le]
  · simp only [Fin.append_right]
    exact hψn j
  · simp only [Fin.append_left, sub_self, abs_zero]
    positivity
  · simp only [Fin.append_right]
    exact hQn i w

/-- The turned equations of a border moved to a side and those of the half turned border are
near each other, both read in the equations of the border itself. -/
private theorem exists_abs_rotate_sub_le {f : StripBorder d}
    (hf : ∀ i, (fun u => f.Q u i) ∈ stripForms d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ T ≥ L, ∀ i : Fin f.n,
      (fun ξ => f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back ξ)) i) ∈ triangleForms d ∧
        ∀ w : TriangleW d, |f.Q (stripShift (-sideShift 1 T) ((rotateChange d).back (rep w))) i -
          f.Q ((flipBack d ∘ stripShift (-sideShift (-1) T)) (rep w)) i| ≤ δ * ‖w‖ :=
  exists_abs_rotate_sideBorder_sub_le hf hδ

variable {s τ₀ τ₁ : SignFunction d} {κ : ℤ} {i : ZMod 2}

/-- **The exchange of the two outer corners.**  Orientations with the sign `κ` of gluing at the
first corner are, read through the turn and the half turn, orientations of gluing at the last
corner with the sign `κ` times the parity of the product of the degrees of the two pieces; the
degree `i` of the triangle is read at the turned ends. -/
theorem IsIncomingSign.rotate (hκ : IsIncomingSign (-c') (-c) a (-b) s τ₀ τ₁ κ)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (hc' : IsGeneric c')
    (hτ₀ : IsTriangleModelSign (-c) a (-b) τ₀) (hτ₁ : IsTriangleModelSign (-c') a (-b) τ₁)
    (hi : ∀ S (f : StripBorder d), IsTrianglePotential (-c) a (-b) S → IsTriangleFraming f S →
      ((f.m + f.n : ℕ) : ZMod 2) = i) :
    IsOutgoingSign a b c c'
      (fun S f => τ₀ (rotatePotential S) (f.transport (rotateChange d).out (rotateChange d).back))
      (fun S f => s (flipField S) (f.transport (flipOut d) (flipBack d)))
      (fun S f => τ₁ (rotatePotential S) (f.transport (rotateChange d).out (rotateChange d).back))
      (κ * (-1) ^ (i.val * (endParity c + endParity c').val)) := by
  intro R S S' f f' hS hR hS' hR' hf hf'
  have hnc := isGeneric_neg hc
  have hnc' := isGeneric_neg hc'
  have hnb := isGeneric_neg hb
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  set f : StripBorder d := ⟨m, n, ψ, Q, M⟩
  set f' : StripBorder d := ⟨m', n', ψ', Q', M'⟩
  set fr := f.transport (rotateChange d).out (rotateChange d).back
  set f'' := f'.transport (flipOut d) (flipBack d)
  have hR'R := (Orientation.stripModel d).realises c c' S' hc hc' hS'
  have hf'' : IsModelFraming f'' (flipField S') :=
    (flipChange d).isFraming ⟨hR'R.isLinearMap, fun u hu => hR'R.mapsTo ⟨u, hu⟩,
      fun u hu => modelOperator_flip hu⟩ hf'
  have hfr : IsTriangleFraming fr (rotatePotential S) :=
    (rotateChange d).isFraming (rotateChange_intertwines hS.isTriangleField) hf
  have hS'' := isPotential_flip hS'
  -- the bounds of the two pieces
  obtain ⟨C₀, hC₀⟩ := exists_hasInverse_triangle (K := ({()} : Set Unit)) isCompact_singleton
    hnc ha hnb (S := fun _ => rotatePotential S) (fun _ _ => hS.rotate)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hfr)
  obtain ⟨M₂, hM₂⟩ := exists_hasInverse_strip (K := ({()} : Set Unit)) isCompact_singleton
    hnc' hnc (S := fun _ => flipField S') (fun _ _ => hS'')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hf'')
  obtain ⟨K, hK, hmap⟩ := exists_norm_triangleModelMap_sub_le (d := d)
  obtain ⟨εi, hεi, hsmall⟩ := exists_pos_forall_mul_lt (K := |C₀| * (((m : ℝ) + 1) * K))
    (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ε₀, hε₀, hnear₀⟩ := hτ₀.exists_eq_of_near hnc ha hnb C₀ m n
  obtain ⟨C, δ', L₁, hδ', hside⟩ :=
    exists_hasInverse_side hf''.1 hf''.2.1 fr.m (max (2 * C₀) M₂)
  obtain ⟨δ, hδ, hnear⟩ := hτ₁.exists_eq_of_near_append hnc' ha hnb C fr f'
  -- a static potential near the turned one
  set ε := min (min εi ε₀) (δ / 2)
  have hε : 0 < ε := lt_min (lt_min hεi hε₀) (half_pos hδ)
  obtain ⟨R₁, S₁, hS₁, hR₁, hS₁n⟩ := hS.rotate.exists_static_near hε
  set Rm := max R R₁
  have hR₁m := hR₁.mono (le_max_right R R₁)
  have hR''m : IsStatic (-c') (-c) Rm (flipField S') := fun x t =>
    ⟨fun ht => by
      rw [flipField, turn_apply, (hR' (1 - x) (-t)).2 (by linarith [le_max_left R R₁]), diagI_neg],
    fun ht => by
      rw [flipField, turn_apply, (hR' (1 - x) (-t)).1 (by linarith [le_max_left R R₁]), diagI_neg]⟩
  have hfn : ∀ {r : ℝ}, ε ≤ r → ∀ p ∈ triangleStrip,
      ‖triangleWeight p • (S₁ p - rotatePotential S p)‖ ≤ r := fun hr p hp => (hS₁n p hp).trans hr
  have hi₁ : HasInverse (W := TriangleW d) rep (triangleSpaces d) (triangleModelMap d S₁) fr
      (2 * C₀) := by
    refine (hC₀ () rfl).of_near (η := K * ε) (by positivity)
      (hmap _ _ _ _ _ _ _ _ ε hS₁ hS.rotate hε.le hS₁n) ?_
    have e := (hsmall ε ((min_le_left _ _).trans (min_le_left _ _))).le
    rw [mul_assoc, mul_assoc] at e
    exact (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans e
  obtain ⟨hf₁, e₀⟩ : IsTriangleFraming fr S₁ ∧ τ₀ S₁ fr = τ₀ (rotatePotential S) fr :=
    hnear₀ _ _ hS.rotate hS₁ (hfn ((min_le_left _ _).trans (min_le_right _ _))) _ _ _ _ _ hfr.1
      hfr.1 (hC₀ () rfl) hfr.2.1 (fun j => by simp [hε₀.le])
      fun i w => by simp only [sub_self, abs_zero]; positivity
  -- the times
  obtain ⟨T₁, hT₁⟩ := hκ Rm (flipField S') S₁ f'' fr hS'' hR''m hS₁ hR₁m hf'' hf₁
  obtain ⟨T₂, hT₂⟩ := exists_isTrianglePotential_incoming (-c') (-c) a (-b) Rm
  obtain ⟨T₃, hT₃⟩ := exists_isTrianglePotential_outgoing a b c c' R
  obtain ⟨R₀, hR₀⟩ := exists_isSideSmall (-1) hfr.1 hfr.2.1 hδ'
  obtain ⟨T₄, hT₄⟩ := exists_norm_rotate_outgoingField_sub_le hS hS' hR' hR₁ hε hS₁n
  obtain ⟨T₅, hT₅⟩ := eventually_atTop.1 (eventually_all.2 fun j : Fin m' =>
    eventually_atTop.2 (exists_norm_rotate_movedTarget_sub_le (hf'.1 j) hδ))
  obtain ⟨T₆, hT₆⟩ := exists_abs_rotate_sub_le (f := f') hf'.2.1 hδ
  obtain ⟨CX, T₇, hT₇⟩ := exists_hasInverse_sideField (K := ({()} : Set Unit)) isCompact_singleton
    ha hb hc hc hc' (S := fun _ => S) (S' := fun _ => S') (fun _ _ => hS)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hS')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => isJunction_outgoing hR hR') (fun _ _ => hf) (fun _ _ => hf')
  refine ⟨max (max (max T₁ T₂) (max T₃ T₄)) (max (max T₅ T₆)
    (max (max T₇ L₁) (max (4 * R₀) (2 * Rm)))), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨⟨t₁, t₂⟩, t₃, t₄⟩, ⟨t₅, t₆⟩, ⟨t₇, tL⟩, t₀, tR⟩ := hT
  obtain ⟨hFZ, eZ⟩ := hT₁ T t₁
  have hZ := (hT₂ T t₂ _ _ hS'' hR''m hS₁ hR₁m).1
  have hX := (hT₃ T t₃ _ _ hS hR hS' hR').1
  have hFX : IsTriangleFraming (f.append (outgoingBorder f' T)) (outgoingField S S' T) := by
    have h := (hT₇ T t₇ () rfl a b c' hX).1.isTriangleFraming ha hb hc' hX
    rwa [sideBorder_one, sideField_one] at h
  refine ⟨hFX, ?_⟩
  -- the turned gluing is near the incoming one
  obtain ⟨B₂, hB₂⟩ := hS''.exists_bound
  have hinvZ := (hside (-1) T tL _ _ _ (coeFn_triangleModelMap hZ) (coeFn_triangleModelMap hS₁)
    (isModelMap_spacedStripMap hS''.contDiffOn.continuousOn hB₂)
    (fun x _ hx => (isJunction_incoming hR''m hR₁m).eq_triangle tR hx)
    (fun x _ hx => (isJunction_incoming hR''m hR₁m).eq_strip tR hx)
    fr rfl (hi₁.mono (le_max_left _ _)) (hR₀ _ (by linarith))
    ((hM₂ () rfl).mono (le_max_right _ _))).1
  have hFZ' := hinvZ.isTriangleFraming hnc' ha hnb hZ
  rw [sideField_one] at hX
  rw [sideField_neg_one] at hZ hinvZ hFZ'
  rw [show sideBorder (-1) f'' T = f'.transport (movedTarget (-1) T ∘ flipOut d)
    (flipBack d ∘ stripShift (-sideShift (-1) T)) from transport_transport _ _ _ _ _] at hinvZ
  obtain ⟨-, e₁⟩ := hnear _ _ hZ hX.rotate
    (fun p hp => (hT₄ T t₄ p hp).trans (by linarith [min_le_right (min εi ε₀) (δ / 2)])) _
    (fun v => rotateTarget d (movedTarget 1 T v)) _
    (fun ξ => stripShift (-sideShift 1 T) ((rotateChange d).back ξ)) hinvZ
    (fun i => (hT₆ T t₆ i).1) (fun j => movedTarget_mem (flipOut_mem_stripTargets (hf'.1 j)) (-1) T)
    (fun j => rotateTarget_mem (movedTarget_mem (hf'.1 j) 1 T)) (fun j => hT₅ T t₅ j)
    fun i w => (hT₆ T t₆ i).2 w
  rw [show f'.transport (movedTarget (-1) T ∘ flipOut d)
    (flipBack d ∘ stripShift (-sideShift (-1) T)) = sideBorder (-1) f'' T from
      (transport_transport _ _ _ _ _).symm] at e₁
  show τ₁ (rotatePotential (outgoingField S S' T))
      ((f.append (outgoingBorder f' T)).transport (rotateChange d).out (rotateChange d).back) = _
  rw [transport_append, ← sideBorder_one]
  refine e₁.trans ?_
  -- moving the strip past the triangle
  rw [sideBorder_neg_one] at hFZ' ⊢
  have hswap : relSign (triangleModelOperator (incomingField (flipField S') S₁ T))
      (ContactIndependence.triangleSections d) (ContactIndependence.triangleTargets d)
      (triangleForms d) ((incomingBorder f'' T).append fr) (fr.append (incomingBorder f'' T)) =
        (-1) ^ ((incomingBorder f'' T).m * fr.m + (incomingBorder f'' T).n * fr.n) :=
    (relSign_append_comm (T0 := triangleTargetSubmodule d) (Q0 := triangleForms d)
      (f := incomingBorder f'' T) (c := fr)
      (realises_triangleModelMap hnc' ha hnb hZ).isLinearMap hFZ').2
  rw [hτ₁.mul_relSign _ _ _ hZ hFZ hFZ', eZ, hswap, e₀]
  show κ * ((-1) ^ (m' * (m + n)) * (s (flipField S') f'' * τ₀ (rotatePotential S) fr)) *
      (-1) ^ (m' * m + n' * n) =
    κ * (-1) ^ (i.val * (endParity c + endParity c').val) *
      ((-1) ^ (m * (m' + n')) * (τ₀ (rotatePotential S) fr * s (flipField S') f''))
  have key : (-1 : ℤ) ^ (m' * (m + n) + (m' * m + n' * n)) =
      (-1) ^ (i.val * (endParity c + endParity c').val + m * (m' + n')) := by
    refine neg_one_pow_congr ?_
    have hp : ((m + n : ℕ) : ZMod 2) = i := hi _ fr hS.rotate hfr
    have hp' : ((m' + n' : ℕ) : ZMod 2) = endParity c + endParity c' :=
      stripParity_eq hc hc' hS' hf'
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even]
    refine Eq.congr_left ?_
    simp only [Nat.cast_add, Nat.cast_mul] at hp hp' ⊢
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hp', ← hp]
    linear_combination -((m : ZMod 2) * n') * CharTwo.two_eq_zero (R := ZMod 2)
  rw [pow_add, pow_add] at key
  linear_combination κ * τ₀ (rotatePotential S) fr * s (flipField S') f'' * key

end FarFloer.Signs
