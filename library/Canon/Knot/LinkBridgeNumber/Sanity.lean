/-
Tests for the bridge number of links.
-/
import Canon.Knot.LinkBridgeNumber
import Canon.Knot.Standard
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.MorsePosition
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.TrefoilBridge

/-!
# Tests for `Knot.linkBridgeNumber`

* For one component it is `Knot.bridgeNumber`: the trefoil has bridge number `2`.
* Every component contributes at least one maximum, and the minimum is attained.
* Values: the empty link `0`, the trivial link with `n` components `n`, the Hopf link `2`.
-/

namespace Knot

namespace LinkBridgeNumberSanity

open scoped Manifold ContDiff

variable {n : ℕ}

/-- The component of a knot is the knot. -/
theorem component_eq_self (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin 1) : K.component i = K := by
  ext j t
  have hij : i = j := Subsingleton.elim i j
  show K i t _ = K j t _
  rw [hij]

/-- For a link with one component the bridge number is that of the knot. -/
theorem linkBridgeNumber_eq_bridgeNumber
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    linkBridgeNumber K = bridgeNumber K := by
  have h : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (⋃ i, heightMaxima (L.component i)) = heightMaxima L := fun L => by
    simp [component_eq_self, Set.iUnion_const]
  unfold linkBridgeNumber bridgeNumber
  simp only [h]

/-- Value. The trefoil, a link with one component, has bridge number two. -/
theorem linkBridgeNumber_leftTrefoil : linkBridgeNumber leftTrefoil = 2 :=
  (linkBridgeNumber_eq_bridgeNumber _).trans Knot.bridgeNumber_leftTrefoil

/-- Value. The empty link has bridge number zero. -/
theorem linkBridgeNumber_empty
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    linkBridgeNumber L = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨L, Link.IsotopicB.refl L, fun i => i.elim0, by simp⟩)

/-- The maxima on a Morse link are finitely many. -/
theorem finite_maxima {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) : (⋃ i, heightMaxima (L.component i)).Finite :=
  Set.finite_iUnion fun i => finite_heightMaxima _ fun _ t => hL i t

/-- The minimum is attained on a Morse link of the isotopy class. -/
theorem exists_isMorse_encard_eq
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L', L.IsotopicB L' ∧ L'.IsMorse ∧
      (⋃ i, heightMaxima (L'.component i)).encard = linkBridgeNumber L := by
  obtain ⟨L', h, hM⟩ := L.exists_isotopic_isMorse
  have hne : {b : ℕ | ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse ∧
        (⋃ i, heightMaxima (L'.component i)).encard = b}.Nonempty :=
    ⟨(finite_maxima hM).toFinset.card, L', h, hM,
      (finite_maxima hM).encard_eq_coe_toFinset_card⟩
  exact Nat.sInf_mem hne

/-- Each component has a maximum, so a link with `n` components has bridge number at least `n`. -/
theorem le_linkBridgeNumber
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    n ≤ linkBridgeNumber L := by
  obtain ⟨L', -, -, hb⟩ := exists_isMorse_encard_eq L
  choose p hp using fun i => heightMaxima_nonempty (L'.component i)
  have hinj : Function.Injective p := by
    intro i j hij
    obtain ⟨s, hs, -⟩ := hp i
    obtain ⟨t, ht, -⟩ := hp j
    exact (L'.injective (hs.trans (hij.trans ht.symm))).1
  have hsub : Set.range p ⊆ ⋃ i, heightMaxima (L'.component i) := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, hp i⟩
  have h := Set.encard_le_encard hsub
  rw [hb, ← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at h
  exact_mod_cast h

/-- A Morse link on each component of which the height is a positive multiple of the sine of the
parameter has at most one maximum on each component. -/
theorem linkBridgeNumber_le_of_height_sin
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hh : ∀ i, ∃ c > 0, L'.height i = fun t => c * Real.sin t) :
    linkBridgeNumber L ≤ n := by
  have hM : L'.IsMorse := by
    intro i t
    obtain ⟨c, hc, e⟩ := hh i
    have e1 : deriv (L'.height i) = fun t => c * Real.cos t := by
      rw [e]
      exact funext fun s => ((Real.hasDerivAt_sin s).const_mul c).deriv
    rw [e1, ((Real.hasDerivAt_cos t).const_mul c).deriv]
    intro h1 h2
    have h3 := Real.sin_sq_add_cos_sq t
    have : Real.cos t = 0 := by simpa [hc.ne'] using h1
    have : Real.sin t = 0 := by simpa [hc.ne'] using h2
    simp_all
  have hsub : (⋃ i, heightMaxima (L'.component i)) ⊆
      Set.range fun i => L' i (Real.pi / 2) := by
    rintro p hp
    obtain ⟨i, t, rfl, ht⟩ := Set.mem_iUnion.1 hp
    obtain ⟨c, hc, e⟩ := hh i
    have ht' : IsLocalMax (fun t => c * Real.sin t) t := e ▸ (ht : IsLocalMax (L'.height i) t)
    have hs : IsLocalMax Real.sin t := by
      filter_upwards [ht'] with s hs
      exact le_of_mul_le_mul_left hs hc
    obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.1 ((isLocalMax_sin_iff t).1 hs)
    refine ⟨i, ?_⟩
    show L' i (Real.pi / 2) = L' i t
    rw [← hk]
    exact ((L'.periodic i).int_mul k (Real.pi / 2)).symm
  have hle : (⋃ i, heightMaxima (L'.component i)).encard ≤ (n : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    simp
  rw [(finite_maxima hM).encard_eq_coe_toFinset_card, Nat.cast_le] at hle
  unfold linkBridgeNumber
  refine le_trans ?_ hle
  exact Nat.sInf_le ⟨L', h, hM, (finite_maxima hM).encard_eq_coe_toFinset_card⟩

/-- Value. The trivial link with `n` components has bridge number `n`: turned into a vertical
plane, each circle has one maximum, all at one height. -/
theorem linkBridgeNumber_trivialLink : linkBridgeNumber (trivialLink n) = n := by
  refine le_antisymm (linkBridgeNumber_le_of_height_sin
    ((trivialLink n).isotopic_mapEquiv_rotX (Real.pi / 2)) fun i => ⟨1 / 4, by norm_num, ?_⟩)
    (le_linkBridgeNumber _)
  funext t
  show rotX (Real.pi / 2) (latticeCircle i t) 2 = _
  rw [rotX_apply_two, latticeCircle_apply_one, latticeCircle_apply_two, Real.sin_pi_div_two]
  ring

/-- Value. The Hopf link has bridge number two, one maximum on each circle. -/
theorem linkBridgeNumber_hopfLink : linkBridgeNumber hopfLink = 2 := by
  refine le_antisymm (linkBridgeNumber_le_of_height_sin
    (hopfLink.isotopic_mapEquiv_rotX (Real.pi / 4)) fun i => ?_) (le_linkBridgeNumber _)
  refine ⟨Real.sqrt 2 / 2, by positivity, funext fun t => ?_⟩
  show rotX (Real.pi / 4) (hopfCurve i t) 2 = _
  rw [rotX_apply_two, Real.sin_pi_div_four, Real.cos_pi_div_four]
  fin_cases i <;> simp [hopfCurve] <;> ring

/-- The bridge number is an isotopy invariant. -/
theorem linkBridgeNumber_eq_of_isotopic
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : linkBridgeNumber L = linkBridgeNumber L' := by
  unfold linkBridgeNumber
  congr 1
  ext b
  constructor
  · rintro ⟨L'', h1, h2⟩
    exact ⟨L'', h.symm.trans h1, h2⟩
  · rintro ⟨L'', h1, h2⟩
    exact ⟨L'', h.trans h1, h2⟩

end LinkBridgeNumberSanity

end Knot
