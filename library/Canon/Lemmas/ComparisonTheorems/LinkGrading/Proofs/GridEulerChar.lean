/-
The Euler characteristic of the hat grid homology of a link from the free differential calculus.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Grid.MinusHomology.Proofs
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.SymmetrizedNormalisation
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Burau.FoxOrder
import Canon.Lemmas.Burau.Markov
import Canon.Lemmas.Grid.EulerCharacteristicAlexander
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.StateSumAlexander

/-!
# The Euler characteristic of hat grid homology and the group of the link

Let a grid diagram present a link of the 3-sphere.  The link is a closed braid of the braid word
of the diagram, and its group is presented by the Artin relators of the word.  By the free
differential calculus of Fox the graded Euler characteristic of the hat version of grid homology is
therefore an Alexander polynomial of the link, with the factor `∏_j (1 - t_j)` for links with
several components, and it is invariant under the inversion of the variables (Manolescu, Ozsváth,
Szabó and Thurston, Section 6).

## Main results

* `ComparisonTheorems.LinkGrading.mapDomain_neg_gradedEulerChar_of_presentsAt`: the Euler characteristic
  is symmetric.
* `ComparisonTheorems.LinkGrading.isNormalizedAlexanderPolynomial_gradedEulerChar`: for a knot it is the
  normalised Alexander polynomial.
* `ComparisonTheorems.LinkGrading.exists_gradedEulerChar_eq_smul_prod_mul`: for a link with several
  components it is the product of the `t_j^(1/2) - t_j^(-1/2)` with the symmetrised Alexander
  polynomial, up to sign.
-/

open scoped Manifold
open AddMonoidAlgebra LaurentPolynomial
open Grid (EmptyRectB IsSignFunction)

namespace ComparisonTheorems.LinkGrading

/-! ### Closed braids with one component -/

section ClosedBraid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {f : Fin 1 → Fin m}
  {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  (hC : Braid.IsClosedBraidFrom w f C)

include hC

/-- The permutation of a closed braid with one component is one cycle. -/
theorem isCycleOn_of_isClosedBraidFrom : (Braid.strandPerm w).IsCycleOn Set.univ := by
  have h : ∀ k, (Braid.strandPerm w).SameCycle (f 0) k := fun k => by
    obtain ⟨c, hc, -⟩ := hC.1 k
    rwa [Subsingleton.elim c 0] at hc
  exact ⟨(Braid.strandPerm w).bijective.bijOn_univ, fun x _ y _ => (h x).symm.trans (h y)⟩

/-- **The Burau polynomial of a closed braid with one component is an Alexander polynomial** of
the knot, if it is symmetric: the group of the knot is presented by the Artin relators of the word
with one more strand. -/
theorem isAlexanderPolynomial_alexander_of_isClosedBraidFrom
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB C.toSphere)
    (hinv : invert (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) =
      Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) :
    Alexander.IsAlexanderPolynomial ↥K.complement
      (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := (f 0).isLt; omega⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1 + 1 - 1), i = Fin.last m := ⟨_, rfl⟩
  obtain ⟨C', hC', hiso⟩ := hC.exists_isotopic_stabilised i (by simp [hi]) true
  have hst : Burau.alexander (Braid.BraidGroup.mk (m + 1 + 1) (FreeGroup.mk
      (w.map Braid.liftLetter ++ [(i, true)]))) =
      Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) := by
    rw [Braid.BraidGroup.mk_map_liftLetter_append, if_pos rfl, hi, Burau.alexander_eq,
      Burau.alexander_eq, Burau.alex_inclSucc_mul_σ,
      Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ]
    congr 3
    push_cast [Nat.add_sub_cancel]
    ring
  have := K.pathConnectedSpace_complement_sphere
  have := C'.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨Δ, hΔ⟩ := K.exists_isMultivariableAlexanderPolynomial
  obtain ⟨-, x, φ, hφ, -, hord⟩ :=
    (((hK.trans hiso.toSphere).isMultivariableAlexanderPolynomial_iff Δ).1
      hΔ).isAlexanderPolynomial
  obtain ⟨E, -⟩ := hC'.exists_mulEquiv_presentedGroup_isMeridian_of_two_le (by omega) x
  obtain ⟨j, hj⟩ := Burau.exists_eq_alexander_of_isOrder _ (isCycleOn_of_isClosedBraidFrom hC')
    (by rw [hst, hinv]) E φ hφ hord
  rw [hst] at hj
  refine Alexander.IsAlexanderPolynomial.of_associated hΔ.isAlexanderPolynomial ?_
  rcases hj with hj | hj <;> rw [hj]
  · exact associated_unit_mul_right _ _ (isUnit_T j)
  · exact (associated_unit_mul_right _ _ (isUnit_T j)).neg_right

end ClosedBraid

/-! ### The Euler characteristic -/

section EulerCharacteristic

variable {n l : ℕ} (G : Grid.Diagram n) (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k]
  {S : EmptyRectB n → ℤˣ}

/-- **The Euler characteristic of the hat version for a knot is a Burau polynomial**, that of the
braid word of the diagram: both are read off the state sum. -/
theorem gradedEulerChar_gridHomology_eq_alexander (hG : ∀ i j, G.comp i = G.comp j)
    (hcyc : (Braid.strandPerm G.braidWord).IsCycleOn Set.univ) (i : Fin n)
    (hS : IsSignFunction k S) :
    (Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)) =
      Burau.alexander (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)) := by
  have hn : 0 < n := i.pos
  have hm : 0 < G.braidStrands := G.braidStrands_pos hn
  have : Nonempty G.Component := ⟨G.comp i⟩
  set β : Braid.BraidGroup G.braidStrands :=
    Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)
  set a := Burau.alex Burau.tUnit 1 β
  set χ : ℤ[T;T⁻¹] :=
    Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S {i} d fun _ => (s : ℚ)
  set e : ℤ := (G.braidStrands : ℤ) - 1 -
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands β) with he
  -- the doubling of the exponents
  let D : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
  have hinj : Function.Injective D :=
    mapDomain_injective fun a b h => mul_left_cancel₀ two_ne_zero h
  have hT : ∀ a : ℤ, D (T a) = T (2 * a) := fun a => mapDomain_single
  have hD : D χ = T e * D a := by
    have hfac : D (1 - T (-1)) = T (-1) * (T 1 - T (-1)) := by
      rw [map_sub, map_one, hT, mul_sub, ← T_add, ← T_add]
      norm_num
    have hne : D ((1 - T (-1)) ^ (n - 1)) ≠ 0 := by
      rw [map_ne_zero_iff D hinj]
      exact pow_ne_zero _ fun h => by
        have := (single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)
        omega
    have hcard : Fintype.card G.Component = 1 :=
      Fintype.card_eq_one_iff.2 ⟨G.comp i, Quotient.ind fun j => hG j i⟩
    have hexp : T e * T (-1) ^ (n - 1) = (T ((Fintype.card G.Component : ℤ) - n + G.braidStrands -
        1 - Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands β)) : ℤ[T;T⁻¹]) := by
      rw [T_pow, ← T_add, Nat.cast_sub hn, hcard, he]
      congr 1
      push_cast
      ring
    refine mul_right_cancel₀ hne ?_
    rw [← map_mul, G.gradedEulerChar_gridHomology_singleton_mul hG i k hS]
    refine (G.mapDomain_stateSum hn).trans ?_
    rw [← hexp, hcard, Nat.sub_self, pow_zero, one_mul, map_pow, hfac, mul_pow]
    change _ * D a = _
    ring
  have ha : Burau.alexander β = T (e / 2) * a := by
    rw [Burau.alexander_eq, Nat.cast_sub hm, Nat.cast_one]
  -- the exponent is even, by the values at `1` and `-1`
  obtain ⟨q, hq⟩ : Even e := by
    have hval : ∀ u : ℤˣ, (eval₂ (RingHom.id ℤ) u).comp D = eval₂ (RingHom.id ℤ) 1 := fun u =>
      ringHom_ext' (RingHom.ext_int _ _) <| MonoidHom.ext fun b => by
        change eval₂ _ u (D (T b.toAdd)) = eval₂ _ 1 (T b.toAdd)
        rw [hT, eval₂_T, eval₂_T, zpow_mul, zpow_ofNat, Int.units_sq, one_zpow]
    have h1 := Burau.eval₂_one_alexander_of_isCycleOn β (by
      rw [← inv_inv (Braid.BraidGroup.toPerm _ β), ← Braid.strandPerm_eq_toPerm_inv]
      exact hcyc.inv)
    rw [ha, map_mul, eval₂_T, one_zpow, Units.val_one, one_mul] at h1
    have h2 : ∀ u : ℤˣ, eval₂ (RingHom.id ℤ) 1 χ = ((u ^ e : ℤˣ) : ℤ) := fun u => by
      have h := congrArg (eval₂ (RingHom.id ℤ) u) hD
      rwa [← RingHom.comp_apply, hval, map_mul, ← RingHom.comp_apply, hval, h1, eval₂_T,
        mul_one] at h
    refine (Int.negOnePow_eq_one_iff e).1 (Units.ext ((h2 (-1)).symm.trans ((h2 1).trans ?_)))
    rw [one_zpow]
  refine hinj ?_
  rw [hD, ha, map_mul, hT]
  congr 2
  omega

variable {k}

/-- A diagram of a knot has one component. -/
theorem comp_eq_of_presentsAt {G : Grid.Diagram n} {start : Fin 1 → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.PresentsAt start K) (i j : Fin n) : G.comp i = G.comp j := by
  obtain ⟨a, ha⟩ := hG.bijective.2 (G.comp i)
  obtain ⟨b, hb⟩ := hG.bijective.2 (G.comp j)
  rw [← ha, ← hb, Subsingleton.elim a b]

/-- **The Euler characteristic of the hat version is symmetric**: the half turn of a diagram
presents the same link, and grid homology is an invariant of the link. -/
theorem mapDomain_neg_gradedEulerChar_of_presentsAt {G : Grid.Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.PresentsAt start K) (hS : IsSignFunction k S) :
    mapDomain (fun v : Fin l → ℚ => -v) (mapDomain (G.regrade start)
        (Module.gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k S (Finset.univ.image start) d s)) =
      mapDomain (G.regrade start)
        (Module.gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
          G.gridHomology k S (Finset.univ.image start) d s) := by
  let e : G.Component ≃ Fin l := (Equiv.ofBijective _ hG.bijective).symm
  have he : ∀ j, e (G.comp (start j)) = j := fun j =>
    (Equiv.ofBijective _ hG.bijective).symm_apply_apply j
  have he' : ∀ j, (G.halfTurnComponent.symm.trans e) (G.halfTurn.comp (G.O (start j))) = j :=
    fun j => by rw [Equiv.trans_apply, ← G.halfTurnComponent_comp, Equiv.symm_apply_apply, he]
  obtain ⟨S₀⟩ := Grid.nonempty_signAssignment n
  rw [G.mapDomain_gradedEulerChar_gridHomology_eq start e he k hS ℤ (S₀.isSignFunction ℤ)]
  refine G.mapDomain_neg_mapDomain_gradedEulerChar start e he ℤ (S₀.isSignFunction ℤ)
    (S₀.isSignFunction ℤ) fun d s => ?_
  obtain ⟨Φ⟩ := (Grid.Diagram.minusHomology_addEquiv_of_presentsAt_proved K G G.halfTurn start
    (fun i => G.O (start i)) hG hG.halfTurn e he _ he' S₀ S₀).2 d s
  exact Φ.toIntLinearEquiv.finrank_eq

omit [IsNoetherianRing k] in
/-- For a knot the Euler characteristic over all gradings is the one over the integers. -/
theorem mapDomain_regrade_gradedEulerChar_int {G : Grid.Diagram n} {start : Fin 1 → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.PresentsAt start K) (hS : IsSignFunction k S) (Z : Finset (Fin n)) :
    mapDomain (G.regrade start)
        (Module.gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) => G.gridHomology k S Z d s) =
      mapDomain (fun (s : ℤ) (_ : Fin 1) => (s : ℚ))
        (Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S Z d fun _ => (s : ℚ)) := by
  have : Nonempty G.Component := ⟨G.comp (start 0)⟩
  rw [← G.mapDomain_gradedEulerChar_gridHomology_int (comp_eq_of_presentsAt hG) k hS]
  exact mapDomain_mapDomain' _ _ _

/-- **The Euler characteristic of the hat version for a knot is its normalised Alexander
polynomial.** -/
theorem isNormalizedAlexanderPolynomial_gradedEulerChar {G : Grid.Diagram n} {start : Fin 1 → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.PresentsAt start K) (hS : IsSignFunction k S) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
      (Module.gradedEulerChar k fun d s : ℤ =>
        G.gridHomology k S (Finset.univ.image start) d fun _ => (s : ℚ)) := by
  have hsym := mapDomain_neg_gradedEulerChar_of_presentsAt hG hS
  have hcomp := comp_eq_of_presentsAt hG
  rw [mapDomain_regrade_gradedEulerChar_int hG hS, mapDomain_mapDomain'] at hsym
  obtain ⟨L, hL, hiso⟩ := hG
  obtain ⟨C, f, hC, hLC, -⟩ := G.exists_isClosedBraidFrom_isotopic L start hL
  have hcyc := isCycleOn_of_isClosedBraidFrom hC
  rw [show Finset.univ.image start = {start 0} by ext; simp,
    gradedEulerChar_gridHomology_eq_alexander G k hcomp hcyc (start 0) hS] at hsym ⊢
  have hinv : invert (Burau.alexander (Braid.BraidGroup.mk G.braidStrands
      (FreeGroup.mk G.braidWord))) =
        Burau.alexander (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)) := by
    refine mapDomain_injective (f := fun (s : ℤ) (_ : Fin 1) => (s : ℚ))
      (fun a b h => Int.cast_injective (congrFun h 0)) (Eq.trans ?_ hsym)
    exact (mapDomain_mapDomain' _ (fun j : ℤ => -j) _).trans
      (congrArg (mapDomain · _) (funext fun s => funext fun _ => Int.cast_neg s))
  refine ⟨isAlexanderPolynomial_alexander_of_isClosedBraidFrom hC
    (hiso.symm.trans hLC.toSphere) hinv, hinv, Burau.eval₂_one_alexander_of_isCycleOn _ ?_⟩
  rw [← inv_inv (Braid.BraidGroup.toPerm _ _), ← Braid.strandPerm_eq_toPerm_inv]
  exact hcyc.inv

/-- **The Euler characteristic of the hat version for a link with several components.** -/
theorem exists_gradedEulerChar_eq_smul_prod_mul {G : Grid.Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} (hl : 1 < l)
    (hG : G.PresentsAt start K) (hS : IsSignFunction k S) :
    (∃ Δ : AddMonoidAlgebra ℤ (Fin l → ℚ), K.IsSymmetrizedAlexanderPolynomial Δ) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin l → ℚ), K.IsSymmetrizedAlexanderPolynomial Δ →
        ∃ ε : ℤˣ, mapDomain (G.regrade start)
            (Module.gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
              G.gridHomology k S (Finset.univ.image start) d s) =
          (ε : ℤ) • ((∏ j : Fin l, (single (Pi.single j (1 / 2 : ℚ)) (1 : ℤ) -
            single (Pi.single j (-1 / 2 : ℚ)) (1 : ℤ))) * Δ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have := (start ⟨0, by omega⟩).isLt; omega⟩
  obtain ⟨Δ₀, hΔ₀⟩ := K.exists_isMultivariableAlexanderPolynomial
  have hsym := mapDomain_neg_gradedEulerChar_of_presentsAt hG hS
  have h := G.exists_isUnit_mapDomain_neg_gradedEulerChar_eq_of_presentsAt start
    (Equiv.ofBijective _ hG.bijective).symm
    (fun j => (Equiv.ofBijective _ hG.bijective).symm_apply_apply j) k hl K hG hS hΔ₀
  rw [hsym] at h
  exact K.exists_eq_smul_prod_mul_of_mapDomain_neg_eq hΔ₀ hsym h

end EulerCharacteristic

end ComparisonTheorems.LinkGrading
