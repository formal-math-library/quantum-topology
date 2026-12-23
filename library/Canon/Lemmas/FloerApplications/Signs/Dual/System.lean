/-
Systems of orientations read for the two subsets in the other order.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Parity
import Canon.Lemmas.FloerApplications.Signs.Dual.TurnDisc
import Canon.Lemmas.FloerApplications.Signs.Dual.TurnFamily
import Canon.Lemmas.FloerApplications.Signs.Dual.TurnGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal

/-!
# The turned system of orientations

A coherent system for `Tα`, `Tβ` gives one for `Tβ`, `Tα` and the reversed paths: the sign of a
framing is that of the turned framing times a sign of the levels of the two ends, which makes up
for the order of the blocks of a turned glued framing.

## Main definitions

* `FarFloer.Signs.turnedOrientation`: the turned system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.StripTurn (turn turn_mem_strip_iff)

noncomputable section

namespace FarFloer.Signs

/-- The signs of a turned glued framing: `X` is that of the turned blocks in their order. -/
theorem turned_glue_sign {d m n m' n' : ℕ} {t t₁ t₂ X s s' : ℤ}
    (h : (if d = 0 then s' * s else (-1) ^ (m' * (m + n)) * (s' * s)) =
      X * (-1) ^ (m * m' + n * n'))
    (hlaw : t * (-1) ^ ((m' + n') * (m + n)) = t₂ * t₁)
    (hd : d = 0 → Even (m + n) ∧ Even (m' + n')) :
    t * X = if d = 0 then t₁ * s * (t₂ * s')
      else (-1) ^ (m * (m' + n')) * (t₁ * s * (t₂ * s')) := by
  have hsq : ∀ e : ℕ, ((-1 : ℤ) ^ e) * (-1) ^ e = 1 := fun e => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hX : X = (if d = 0 then s' * s else (-1) ^ (m' * (m + n)) * (s' * s)) *
      (-1) ^ (m * m' + n * n') := by rw [h, mul_assoc, hsq, mul_one]
  rcases eq_or_ne d 0 with h0 | h0
  · obtain ⟨h1, h2⟩ := hd h0
    have he : Even (m * m' + n * n') ∧ Even ((m' + n') * (m + n)) := by
      rw [Nat.even_add] at h1 h2
      rw [Nat.even_add, Nat.even_mul, Nat.even_mul, Nat.even_mul, Nat.even_add, Nat.even_add, h1,
        h2]
      by_cases hm : Even n <;> by_cases hm' : Even n' <;> simp [hm, hm']
    rw [he.2.neg_one_pow, mul_one] at hlaw
    rw [hX, if_pos h0, if_pos h0, he.1.neg_one_pow, hlaw]
    ring
  · rw [hX, if_neg h0, if_neg h0]
    have e : (-1 : ℤ) ^ (m' * (m + n)) * (-1) ^ (m * m' + n * n') =
        (-1) ^ (m * (m' + n')) * (-1) ^ ((m' + n') * (m + n)) := by
      rw [← pow_add, ← pow_add]
      refine neg_one_pow_congr ?_
      simp only [Nat.even_add, Nat.even_mul]
      by_cases hm : Even m <;> by_cases hn : Even n <;> by_cases hm' : Even m' <;>
        by_cases hn' : Even n' <;> simp [hm, hn, hm', hn']
    linear_combination t * s' * s * e + (-1 : ℤ) ^ (m * (m' + n')) * s' * s * hlaw

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The levels of a turned border. -/
theorem turnBorder_level (b : StripBorder d) :
    (turnBorder b).m = b.m ∧ (turnBorder b).n = b.n :=
  (turnChange d).transport_level b

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A path reversed twice. -/
theorem revPath_revPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : revPath (revPath J) = J :=
  Duality.reversePath_reversePath _ J

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Reversal keeps the nearly symmetric paths. -/
theorem isNearlySymmetricPathFor_revPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {V : Set X}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h : IsNearlySymmetricPathFor q V g J) :
    IsNearlySymmetricPathFor q V g (revPath J) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨Duality.isAlmostComplexPath_reversePath _ h.1, fun s hs => h.2.1 _ (hmem s hs),
    fun s hs => h.2.2 _ (hmem s hs)⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {x y : X} {φ : WhitneyClass Tβ Tα x y}

/-- The turn intertwines the operators over the subsets in the other order. -/
theorem intertwines_turnRep_swap (hF : F.ExtendsLocally)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ (revPath J))
    {r : StripRep d X} (hr : r.IsOver φ) :
    (turnChange d).Intertwines (r.operator J) ((turnRep r).operator (revPath J)) := by
  refine intertwines_turnRep r J ?_
  have := mapsTo_turnRep (r := turnRep r) (J := revPath J) fun ξ hξ =>
    (hJ.realises two_lt_four four_ne_top hF (isOver_turnRep hr)).mapsTo ⟨ξ, hξ⟩
  rwa [turnRep_turnRep, revPath_revPath] at this

variable {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The sign of a framing in the turned system. -/
def turnedSign (o : CoherentOrientation 𝒥 Tα Tβ) (F : FramedTori (d := d) Tα Tβ)
    ⦃x y : ↥(Tβ ∩ Tα)⦄ (φ : WhitneyClass Tβ Tα (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) : ℤ :=
  turnSign (levelSum F y) (levelSum F x) *
    o.sign (x := swapPoint Tβ Tα y) (y := swapPoint Tβ Tα x) (Duality.classEquiv φ) (revPath J)
      (turnRep r) (turnBorder b)

variable [T2Space X]

/-- **The turned system of orientations.** -/
def turnedOrientation (o : CoherentOrientation 𝒥 Tα Tβ) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) (h' : MapsTo revPath 𝒥' 𝒥) :
    CoherentOrientation 𝒥' Tβ Tα where
  sign := turnedSign o F
  sign_eq_one_or x y φ J r b hJ hr hb := by
    have h := o.sign_eq_one_or (x := swapPoint Tβ Tα y) (y := swapPoint Tβ Tα x) _ _ _ _ (h' hJ)
      (isOver_turnRep hr)
      ((turnChange d).isFraming (intertwines_turnRep_swap hF (h𝒥 _ (h' hJ)) hr) hb)
    exact Int.isUnit_iff.1 ((Int.isUnit_iff.2 (turnSign_eq_one_or _ _)).mul (Int.isUnit_iff.2 h))
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    have hi := intertwines_turnRep_swap hF (h𝒥 _ (h' hJ)) hr
    have h := o.sign_mul_relSign (x := swapPoint Tβ Tα y) (y := swapPoint Tβ Tα x) _ _ _ _ _ (h' hJ)
      (isOver_turnRep hr) ((turnChange d).isFraming hi hb) ((turnChange d).isFraming hi hb')
    exact ((congrArg (turnSign _ _ * ·) h).trans (mul_assoc _ _ _).symm).trans
      (congrArg (_ * ·) ((turnChange d).relSign_transport hi hb hb'))
  sign_transport x y φ J r b b' σ hJr hJc hc hb hb' hσ := by
    have hi := fun τ hτ => intertwines_turnRep_swap hF (h𝒥 _ (h' (hJr τ hτ).1)) (hJr τ hτ).2
    refine (congrArg (turnSign _ _ * ·) (o.sign_transport (x := swapPoint Tβ Tα y)
      (y := swapPoint Tβ Tα x) _
      (fun τ => revPath (J τ)) (fun τ => turnRep (r τ)) _ _ σ
      (fun τ hτ => ⟨h' (hJr τ hτ).1, isOver_turnRep (hJr τ hτ).2⟩)
      ((Duality.continuous_reversePath _).comp_continuousOn hJc) (isContinuousFamily_turnRep hc)
      ((turnChange d).isFraming (hi 0 (left_mem_Icc.2 zero_le_one)) hb)
      ((turnChange d).isFraming (hi 1 (right_mem_Icc.2 zero_le_one)) hb')
      ((turnChange d).transportSign hi hb hb' hσ))).trans (mul_left_comm _ _ _)
  sign_reframe x y φ J r q b hJ hr hq hmap hop hb := by
    have hi := intertwines_turnRep_swap hF (h𝒥 _ (h' hJ)) hr
    unfold turnedSign
    rw [turnBorder_transport_reframe]
    have key := o.sign_reframe (x := swapPoint Tβ Tα y) (y := swapPoint Tβ Tα x) _ _ (turnRep r)
      (turnRep q.1, -q.2) _ (h' hJ) (isOver_turnRep hr) (isOver_turnRep hq)
      (fun p hp => by
        simp only [map_turnRep]
        rw [hmap _ (turn_mem_strip_iff.2 hp)]
        simp [StripTurn.turn_apply]
        ring_nf)
      (fun ξ hξ p hp => by
        have h := congrArg Neg.neg
          (hop _ (turnBack_mem_stripSections hξ) _ (turn_mem_strip_iff.2 hp))
        rw [operator_turnRep, turnBack_reframe (turnRep r), turnRep_turnRep, turnRep_turnRep,
          neg_neg, turnOut_apply, operator_turnRep]
        refine h.trans ?_
        simp [StripRep.reframe, StripTurn.turn_apply]
        ring_nf)
      ((turnChange d).isFraming hi hb)
    simp only [neg_neg] at key
    exact congrArg (turnSign _ _ * ·) key
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hst hst' hseam hb hb' := by
    have hseam' : ∀ s ∈ Icc (0 : ℝ) 1,
        (turnRep r').frame (s, |R|) = (turnRep r).frame (s, -|R|) := fun s hs => by
      simp only [frame_turnRep, StripTurn.turn_apply, neg_neg]
      exact (hseam _ ⟨by linarith [hs.2], by linarith [hs.1]⟩).symm
    have ht := h𝒥 _ (h' hJ)
    have hR := isOver_turnRep hr
    have hR' := isOver_turnRep hr'
    have hB : (turnBorder b).IsFraming ((turnRep r).operator (revPath J)) (stripSections d)
        (stripTargets d) (stripForms d) :=
      (turnChange d).isFraming (intertwines_turnRep_swap hF ht hr) hb
    have hB' : (turnBorder b').IsFraming ((turnRep r').operator (revPath J)) (stripSections d)
        (stripTargets d) (stripForms d) :=
      (turnChange d).isFraming (intertwines_turnRep_swap hF ht hr') hb'
    obtain ⟨T₀, hT₀⟩ := o.sign_glue (x := swapPoint Tβ Tα z) (y := swapPoint Tβ Tα y)
      (z := swapPoint Tβ Tα x) _ _ _ _ _ _ _ R (h' hJ) hR' hR (isStaticBeyond_turnRep hst')
      (isStaticBeyond_turnRep hst) hseam' hB' hB
    obtain ⟨T₁, hT₁⟩ := exists_isFraming_glue hF ht hR' hR (isStaticBeyond_turnRep hst')
      (isStaticBeyond_turnRep hst) hseam' hB' hB
    refine ⟨max |R| (max T₀ T₁), fun T hT ψ hψ => ?_⟩
    obtain ⟨hTR, hT0, hT1⟩ : |R| ≤ T ∧ T₀ ≤ T ∧ T₁ ≤ T :=
      ⟨(le_max_left _ _).trans hT, ((le_max_left _ _).trans (le_max_right _ _)).trans hT,
        ((le_max_right _ _).trans (le_max_right _ _)).trans hT⟩
    have hag := agreeOn_strip_turnRep_glue hr hr' hst hst' hseam hTR
    have hover := hag.isOver (isOver_turnRep hψ)
    have hold : o.sign (x := swapPoint Tβ Tα z) (y := swapPoint Tβ Tα x) (Duality.classEquiv ψ)
        (revPath J) ((turnRep r').glue (turnRep r) T)
          (gluedBorder (turnBorder b') (turnBorder b) T) = _ :=
      hT₀ T hT0 (Duality.classEquiv ψ) hover
    -- the blocks exchanged
    obtain ⟨hfr, hrel⟩ := relSign_append_comm (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (isLinearMap_operator _ _) (hT₁ T hT1)
    have hmul := o.sign_mul_relSign (x := swapPoint Tβ Tα z) (y := swapPoint Tβ Tα x) _ _ _ _ _
      (h' hJ) hover hfr (hT₁ T hT1)
    have hagree := sign_eq_of_eqOn_strip o (x := swapPoint Tβ Tα z) (y := swapPoint Tβ Tα x)
      (h' hJ) hover hag.symm hfr
    show turnSign _ _ * o.sign _ _ _ (turnBorder (gluedBorder b b' T)) = _
    rw [turnBorder_gluedBorder]
    refine (congrArg (turnSign _ _ * ·) hagree).trans ?_
    have i1 := even_index_add_levels hF ht hR hB
    have i2 := even_index_add_levels hF ht hR' hB'
    rw [(turnBorder_level b).1, (turnBorder_level b).2] at i1
    rw [(turnBorder_level b').1, (turnBorder_level b').2] at i2
    have hlaw := turnSign_mul (i := b'.m + b'.n) (j := b.m + b.n) i2 i1
    replace hmul := hmul.trans (congrArg (_ * ·) hrel)
    simp only [(transport_level _ _ (turnBorder b)).1, (transport_level _ _ (turnBorder b)).2,
      (transport_level _ _ (turnBorder b')).1, (transport_level _ _ (turnBorder b')).2,
      (turnBorder_level b).1, (turnBorder_level b).2, (turnBorder_level b').1,
      (turnBorder_level b').2] at hmul
    simp only [StripRep.gluingSign, (turnBorder_level b).1, (turnBorder_level b).2,
      (turnBorder_level b').1] at hold
    simp only [StripRep.gluingSign, turnedSign]
    refine turned_glue_sign (hold.symm.trans hmul) hlaw fun hd => ?_
    have : IsEmpty (Fin d) := by rw [hd]; infer_instance
    exact ⟨by simpa [levelSum, Int.even_add, parity_simps] using i1,
      by simpa [levelSum, Int.even_add, parity_simps] using i2⟩
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' hsum hQ hb hb' := by
    have ht := h𝒥 _ (h' hJ)
    obtain ⟨m, k, ψ, Q₀, A⟩ := b
    unfold turnedSign
    have hQ' : ∀ ξ ∈ stripSections d, (fun u => Q (turnBack d u)) (fun q => M (turn q) (ξ q)) =
        (turnBorder (⟨m, k, ψ, Q₀, A⟩ : StripBorder d)).Q ξ := fun ξ hξ => by
      show Q _ = Q₀ (turnBack d ξ)
      refine Eq.trans ?_ (hQ _ (turnBack_mem_stripSections hξ))
      congr 1
      funext q
      simp [StripTurn.turn_turn]
    have hB := (turnChange d).isFraming (intertwines_turnRep_swap hF ht hr) hb
    have hB' := (turnChange d).isFraming (intertwines_turnRep_swap hF ht hr') hb'
    rw [turnBorder_sphereSumBorder]
    rw [show (turnChange d).out = turnOut d from rfl, show (turnChange d).back =
      turnBack d from rfl,
      ← turnBorder, turnBorder_sphereSumBorder] at hB'
    exact congrArg (turnSign _ _ * ·) (o.sign_sphereSum (x := swapPoint Tβ Tα y)
      (y := swapPoint Tβ Tα x) _ _ _ _ _ _ _ _ _ _ _
      (h' hJ) (isOver_turnRep hr) (isOver_turnRep hr') (isSphereSum_turnRep hsum) hQ' hB hB')

end FarFloer.Signs

end
