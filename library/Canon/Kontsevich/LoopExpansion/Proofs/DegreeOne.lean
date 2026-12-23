/-
The term of degree one of the integral of a link without linking.
-/
import Canon.Aarhus.Proofs.FramingLiftLinking
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass

/-!
# The term of degree one and the linking numbers

A chord diagram of order one on circles is known from the numbers of feet on the circles.  For a
link with framing zero and linking numbers zero all these coefficients of the integral vanish, so
its term of degree one is zero.

## Main results

* `SkeinStructure.LoopExpansion.eq_zero_of_mem_degree_one`: the numbers of feet tell apart the
  diagrams of order one.
* `SkeinStructure.LoopExpansion.framedLinkIntegral_one_eq_zero`: the term of degree one vanishes.
* `SkeinStructure.LoopExpansion.chordCount_circleClass`: the coefficient of a strut on chord
  diagrams.
-/

open scoped Manifold
open Jacobi Jacobi.TangleSpace ChordDiagram Kontsevich StrandChord

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The numbers of feet of a code of order one are those of a chord, and its letters agree. -/
theorem exists_chordFeet_of_order_one {w : Fin n → List ℕ} (hw : IsCode w)
    (h : (OnCircles.mk w hw).order = 1) :
    ∃ a b x, w = fun c => List.replicate (chordFeet a b c) x := by
  rw [OnCircles.order_mk_eq_card, Finset.card_eq_one] at h
  obtain ⟨x, hx⟩ := h
  have hmem : ∀ c, ∀ y ∈ w c, y = x := fun c y hy => by
    have : y ∈ (ChordDiagram.flat w).toFinset := by
      rw [List.mem_toFinset]
      exact List.mem_flatten.2 ⟨w c, List.mem_ofFn.2 ⟨c, rfl⟩, hy⟩
    rwa [hx, Finset.mem_singleton] at this
  have hrep : ∀ c, w c = List.replicate (w c).length x := fun c =>
    List.eq_replicate_iff.2 ⟨rfl, hmem c⟩
  have hsum : ∑ c, (w c).length = 2 := by
    obtain ⟨c, hc⟩ : ∃ c, x ∈ w c := by
      have h1 : x ∈ (ChordDiagram.flat w).toFinset := hx ▸ Finset.mem_singleton_self x
      rw [List.mem_toFinset] at h1
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 h1
      obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hl
      exact ⟨c, hxl⟩
    rw [← hw c x hc]
    exact Finset.sum_congr rfl fun d _ => by rw [hrep d, List.count_replicate_self,
      List.length_replicate]
  obtain ⟨a, ha⟩ : ∃ a, (w a).length ≠ 0 := by
    by_contra! h0
    simp [h0] at hsum
  have hsplit := Finset.add_sum_erase Finset.univ (fun c => (w c).length) (Finset.mem_univ a)
  rw [hsum] at hsplit
  obtain ⟨b, hb⟩ : ∃ b, (fun c => (w c).length) = chordFeet a b := by
    by_cases h2 : (w a).length = 2
    · refine ⟨a, funext fun c => ?_⟩
      by_cases hc : c = a
      · subst hc
        simp [chordFeet, h2]
      · have h0 : ∑ c ∈ Finset.univ.erase a, (w c).length = 0 := by omega
        have hc0 := (Finset.sum_eq_zero_iff.1 h0) c (by simp [hc])
        simp [chordFeet, hc, hc0]
    · have h1 : (w a).length = 1 := by omega
      have hr : ∑ c ∈ Finset.univ.erase a, (w c).length = 1 := by omega
      obtain ⟨b, hb, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hr ▸ one_ne_zero)
      have hs' := Finset.add_sum_erase (Finset.univ.erase a) (fun c => (w c).length) hb
      rw [hr] at hs'
      have hba : b ≠ a := (Finset.mem_erase.1 hb).1
      refine ⟨b, funext fun c => ?_⟩
      by_cases hca : c = a
      · subst hca
        simp [chordFeet, h1, hba.symm]
      · by_cases hcb : c = b
        · subst hcb
          simp [chordFeet, hca]
          omega
        · have h0 : ∑ c ∈ (Finset.univ.erase a).erase b, (w c).length = 0 := by omega
          have hc0 := (Finset.sum_eq_zero_iff.1 h0) c (by simp [hca, hcb])
          simp [chordFeet, hca, hcb, hc0]
  exact ⟨a, b, x, funext fun c => by rw [hrep c, ← congrFun hb c]⟩

/-- **An element of degree one is zero when all its coefficients at numbers of feet are.** -/
theorem eq_zero_of_mem_degree_one {x : Space R n} (hx : x ∈ Space.degree R n 1)
    (h : ∀ a b, feetValue R (Pi.single (chordFeet a b) (1 : R)) x = 0) : x = 0 := by
  classical
  set chordFor : (Fin n → ℕ) → Space R n :=
    fun ν => Space.ofWords R fun c => List.replicate (ν c) 0
  have key : ∀ y ∈ Space.degree R n 1, y = ∑ ν ∈ (Finset.univ : Finset (Fin n × Fin n)).image
      (fun p => chordFeet p.1 p.2), feetValue R (Pi.single ν (1 : R)) y • chordFor ν := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨D, hD, rfl⟩
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      obtain ⟨a, b, z, rfl⟩ := exists_chordFeet_of_order_one hw hD
      rw [← Space.ofWords_of_isCode R hw]
      simp only [feetValue_ofWords R _ hw, List.length_replicate, Pi.single_apply]
      rw [Finset.sum_eq_single (chordFeet a b) (fun ν _ hν => by rw [if_neg hν.symm, zero_smul])
        fun hn => absurd (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩) hn,
        if_pos rfl, one_smul]
      have hinj : ∀ p ∈ flat (fun c => List.replicate (chordFeet a b c) z),
          ∀ q ∈ flat (fun c => List.replicate (chordFeet a b c) z),
          (fun _ : ℕ => 0) p = (fun _ : ℕ => 0) q → p = q := by
        intro p hp q hq _
        have hz : ∀ y ∈ flat (fun c => List.replicate (chordFeet a b c) z), y = z := fun y hy => by
          obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy
          obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hl
          exact (List.mem_replicate.1 hyl).2
        rw [hz p hp, hz q hq]
      have e : (fun c => List.replicate (chordFeet a b c) 0) =
          fun c => (List.replicate (chordFeet a b c) z).map fun _ => 0 := by
        funext c; simp
      simp only [chordFor, e]
      rw [Space.ofWords_of_isCode R (hw.map _ hinj), Space.ofWords_of_isCode R hw,
        OnCircles.mk_map hw _ hinj]
    · simp
    · intro p q _ _ hp hq
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [← hp, ← hq]
    · intro r p _ hp
      simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [← hp]
  rw [key x hx]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hν
  rw [h a b, zero_smul]

/-- Deframing kills the coefficient of a chord with both feet on one circle. -/
theorem feetValue_deframe_chordFeet_self (a : Fin n) (x : Space R n) :
    feetValue R (Pi.single (chordFeet a a) (1 : R)) (deframe R n x) = 0 := by
  refine LinearMap.congr_fun (f := (feetValue R (Pi.single (chordFeet a a) (1 : R))).comp
    (deframe R n)) (g := 0) (Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [LinearMap.comp_apply, ChordDiagram.deframe_of, OnCircles.isolateSum_mk _ hw, map_sum,
    LinearMap.zero_apply]
  have hlen : ∀ S ⊆ selfLetters w,
      feetValue R (Pi.single (chordFeet a a) (1 : R)) (Space.ofWords R (isolate w S)) =
        (Pi.single (chordFeet a a) (1 : R) : (Fin n → ℕ) → R) fun c => (w c).length := by
    intro S hS
    have hc : ∀ c y, (isolate w S c).count y = (w c).count y := fun c y =>
      count_isolate (fun z hz _ hc' =>
        count_eq_two_of_mem_selfLetters (hw.count_flat_le z) (hS hz) hc') c y
    rw [feetValue_ofWords R _ (hw.of_count_eq hc)]
    exact congrArg _ (funext fun c => (List.perm_iff_count.2 (hc c)).length_eq)
  simp only [map_smul]
  rw [Finset.sum_congr rfl fun S hS => by rw [hlen S (Finset.mem_powerset.1 hS)], ← Finset.sum_smul]
  by_cases hv : (fun c => (w c).length) = chordFeet a a
  · obtain ⟨y, hy⟩ : ∃ y, y ∈ w a := by
      refine List.exists_mem_of_length_pos ?_
      rw [congrFun hv a]
      simp [chordFeet]
    have hne : (selfLetters w).Nonempty := by
      refine ⟨y, mem_selfLetters.2 ⟨a, ?_⟩⟩
      rw [← hw a y hy]
      refine (Finset.sum_eq_single (s := Finset.univ) (f := fun c => (w c).count y) a
        (fun c _ hc => ?_)
        fun h => absurd (Finset.mem_univ a) h).symm
      have := congrFun hv c
      simp [chordFeet, hc] at this
      rw [this, List.count_nil]
    have h0 := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
    push_cast at h0
    rw [h0, zero_smul]
  · rw [Pi.single_eq_of_ne hv, smul_zero]

variable {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The term of degree one of the integral of a link with framing zero and linking numbers zero
vanishes.** -/
theorem framedLinkIntegral_one_eq_zero (hf : L.framing = 0)
    (hl : ∀ a b, a ≠ b → L.toLink.linkingNumber a b = 0) :
    (framedLinkIntegral L 1 : Space ℂ n) = 0 := by
  have hD := (framedLinkIntegral.morsePosition L).2
  have e : framedLinkIntegral L = framedIntegral.toFramed (finalIntegral L.toLink) := by
    rw [framedLinkIntegral, finalFramedIntegral_eq_foldr_toFramed, hf,
      LinkInvariance.finalIntegral_eq_of_isotopic hD.1, finalIntegral_of_isMorse hD.2]
    have : ∀ (l : List (Fin n)) (x : Space.Completed ℂ n), l.foldr (fun i y =>
        Space.Completed.connectedSum i
          (framedIntegral.expTheta ((((0 : Fin n → ℤ) i : ℤ) : ℂ) / 2)) y) x = x := by
      intro l x
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.foldr_cons, ih, Pi.zero_apply, Int.cast_zero, zero_div,
          framedIntegral.expTheta_zero, Space.Completed.connectedSum_one]
    exact this _ _
  rw [e]
  refine eq_zero_of_mem_degree_one (framedIntegral.toFramed (finalIntegral L.toLink) 1).2
    fun a b => ?_
  by_cases hab : a = b
  · subst hab
    obtain ⟨y, hy⟩ := Space.toReduced_surjective (R := ℂ) (k := n)
      (finalIntegral L.toLink 1 : ReducedSpace ℂ n)
    show feetValue ℂ _ (unframedSection ℂ n (finalIntegral L.toLink 1 : ReducedSpace ℂ n)) = 0
    rw [← hy, unframedSection_toReduced]
    exact feetValue_deframe_chordFeet_self a y
  · refine Eq.trans ?_ ((Aarhus.feetValue_toFramed_finalIntegral_one L hab).2.trans
      (by rw [hl a b hab, Int.cast_zero]))
    exact congrArg (fun g => feetValue ℂ g _)
      (funext fun ν => Pi.single_apply (chordFeet a b) (1 : ℂ) ν)

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
/-- The coefficient of a strut of the class of chord diagrams on circles is the coefficient at
its numbers of feet. -/
theorem chordCount_circleClass (a b : Fin n) (x : Space k n) :
    chordCount k (fun _ : Fin n => SiteKind.circle) a b (circleClass k n x) =
      feetValue k (Pi.single (chordFeet a b) (1 : k)) x := by
  refine LinearMap.congr_fun (f := (chordCount k (fun _ : Fin n => SiteKind.circle) a b).comp
    (circleClass k n)) (Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [LinearMap.comp_apply, circleClass_of_mk, chordCount, legCount_of,
    if_pos (show Fintype.card (codeTangle w hw).V = 0 from Fintype.card_fin 0),
    ← Space.ofWords_of_isCode k hw, feetValue_ofWords k _ hw]
  rw [Pi.single_apply]
  refine congrArg (fun μ => if μ = chordFeet a b then (1 : k) else 0) (funext fun c => ?_)
  show (codePlaces w c).length = _
  rw [codePlaces, List.length_map, List.length_finRange]

end SkeinStructure.LoopExpansion

end
