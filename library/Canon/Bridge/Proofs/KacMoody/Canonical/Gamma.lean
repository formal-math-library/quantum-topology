/-
The isomorphism of the idempotented quantum group with the Grothendieck category for the
polynomials of an orientation of a Dynkin graph.
-/
import Canon.Bridge.Proofs.KacMoody.AUdotClasses
import Canon.Bridge.Proofs.KacMoody.Canonical.Rescale
import Canon.KLR.OrientedDatum
import Canon.Lemmas.KLR.Positivity.OrientedParameters
import Canon.Lemmas.KacMoody.Gamma.Assembly
import Canon.Lemmas.KacMoody.Gamma.Finiteness
import Canon.Lemmas.KacMoody.SerreMate
import Canon.RootSystem.Basic

/-!
# `γ̇` for the polynomials of an orientation of a Dynkin graph

A graph of finite type is bipartite. Changing the sign of the dots of one of its two parts, and
rescaling crossings, turns the polynomials of an orientation into those of Khovanov and Lauda, so
the isomorphism `γ̇` for the latter gives one for the former and all compatible bubble
parameters.

## Main statements

* `KacMoody.exists_bijective_linearMap_AUdot_of_isScaling`: `γ̇` for a matrix that is rescaled to
  that of Khovanov and Lauda.
* `KacMoody.exists_bijective_linearMap_AUdot_oriented`: `γ̇` for an orientation of a Dynkin
  graph.
-/

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

open QuantumGroup KLRAlgebra PresentedBicategory

section Scaling

variable {I : Type u} {X : Type v} [AddCommGroup X] {C : CartanDatum I} {α : I → X}
  {h : I → X →+ ℤ} {k : Type w} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {e : I → kˣ}
  {s : I → I → kˣ} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]

/-- If rescaling turns `Q` into the matrix of Khovanov and Lauda, there is `γ̇` from the integral
form to the classes of `U` for `Q` and compatible bubble parameters, and it is bijective. -/
theorem exists_bijective_linearMap_AUdot_of_isScaling
    (hs : IsScaling e s Q (standardDatum k C)) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hsymm : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j))
    (hunit : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (hsupp : ∀ i j, i ≠ j → ∀ m ∈ (Q i j).support,
      m = Finsupp.single 0 (-C.cartan i j).toNat ∨ m 0 < (-C.cartan i j).toNat) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ γ : ∀ lam mu : X, AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
            SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))),
      (∀ lam : X, γ lam lam (AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : AUdot.Hom C α h mu nu) (y : AUdot.Hom C α h lam mu),
        γ lam nu (AUdot.comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      (∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
        γ lam mu (AUdot.divWord C α h w lam mu hw) =
          U.divClass k α h Q c C hα hQ0 hQ w lam mu hw) ∧
      ∀ lam mu : X, Function.Bijective (γ lam mu) := by
  let := U.grading k α h Q c C hα hQ0 hQ
  have hfree := fun lam mu : X => U.free_laurent_hom_of_symm C hα hQ0 hQ
    (fun i j => hsymm j i) hunit (c := c) (SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)))
    (SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu)))
  obtain ⟨γ, hone, hcomp, hdiv⟩ := U.exists_linearMap_AUdot_of_free_of_serre C α h hα k Q c hQ0
    hQ hfree fun e i j hij lam mu hw => U.sum_neg_one_pow_smul_divClass k α Q h c C hα hQ0 hQ
      hsymm hunit hsupp e i j hij lam mu hw
  refine ⟨γ, hone, hcomp, hdiv, fun lam mu => ?_⟩
  let H : IsGradedDatum C α h k Q := ⟨hα, hQ0, hQ⟩
  let H' := isGradedDatum_standardDatum (k := k) (C := C) (α := α) (h := h) hα
  let := H.grading
  let := H'.grading
  obtain ⟨K, hK, hKe, hKs, hKobj⟩ :=
    exists_shiftedHom_equivalence_U (c := c) H (fun i j => hsymm j i) hunit lam mu
  let κ : ClassHom H lam mu ≃ₗ[LaurentPolynomial ℤ] _ :=
    LinearEquiv.ofBijective (SplitGrothendieck.classMap hKs)
      (SplitGrothendieck.classMap_bijective hKs)
  let σ : ClassHom H lam mu ≃ₗ[LaurentPolynomial ℤ] ClassHom H' lam mu :=
    LinearEquiv.ofBijective (scalingClass hs H H' lam mu) (bijective_scalingClass hs H H' lam mu)
  have hbij : Function.Bijective ((κ.symm.trans σ).toLinearMap.comp (γ lam mu)) := by
    refine bijective_of_wordClass H' hα _ (fun p x hp hx => (κ.symm.trans σ).symm.injective ?_)
      fun w hw1 hw => ?_
    · have := hfree lam mu
      rw [map_zero]
      refine (smul_eq_zero.1 ?_).resolve_left hp
      rw [← map_smul, hx, map_zero]
    · show σ (κ.symm (γ lam mu _)) = _
      have hκ : κ.symm (γ lam mu (AUdot.divWord C α h w lam mu hw)) =
          wordClass H w lam mu hw := by
        rw [LinearEquiv.symm_apply_eq, hdiv w lam mu hw,
          U.divClass_eq_classOf k α h Q c C hα hQ0 hQ w hw1]
        exact (congrArg SplitGrothendieck.classOf
          (hKobj (plainWord w) ((wordAct_plainWord α w lam).trans hw) 0).symm).trans
            (SplitGrothendieck.classMap_classOf hKs _).symm
      rw [hκ]
      exact scalingClass_wordClass hs H H' w hw
  exact (EquivLike.comp_bijective (γ lam mu) (κ.symm.trans σ)).1 hbij

end Scaling

section Oriented

variable {I : Type u} (D : Digraph I)

/-- The Cartan integer of an orientation at two colours. -/
theorem cartan_oriented [hD : Fact (D.toSimpleGraphStrict = ⊥)] {i j : I} (hij : i ≠ j) :
    (graphCartanDatum D.toSimpleGraphInclusive).cartan i j =
      -((Nat.card (PLift (D.Adj i j)) + Nat.card (PLift (D.Adj j i)) : ℕ) : ℤ) :=
  graphForm_oriented D hD.out hij

open Classical in
/-- The three forms of an entry of the polynomials of an orientation, with the Cartan integer. -/
theorem orientedDatum_cases (k : Type w) [CommRing k] [hD : Fact (D.toSimpleGraphStrict = ⊥)]
    {i j : I} (hij : i ≠ j) :
    let Q : I → I → MvPolynomial (Fin 2) k := orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩
    let a := (-(graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat
    (D.Adj i j ∧ ¬ D.Adj j i ∧ a = 1 ∧ Q i j = MvPolynomial.X 1 - MvPolynomial.X 0) ∨
      (¬ D.Adj i j ∧ D.Adj j i ∧ a = 1 ∧ Q i j = MvPolynomial.X 0 - MvPolynomial.X 1) ∨
      (¬ D.Adj i j ∧ ¬ D.Adj j i ∧ a = 0 ∧ Q i j = 1) := by
  intro Q a
  have hnot : ¬ (D.Adj i j ∧ D.Adj j i) := fun h => by
    have h' : D.toSimpleGraphStrict.Adj i j := ⟨hij, h.1, h.2⟩
    rw [hD.out] at h'
    exact h'
  simp only [Q, a, cartan_oriented D hij, orientedDatum, if_neg hij, card_plift_prop]
  by_cases h1 : D.Adj i j <;> by_cases h2 : D.Adj j i
  · exact absurd ⟨h1, h2⟩ hnot
  · exact .inl ⟨h1, h2, by simp [h1, h2], by simp [h1, h2]⟩
  · exact .inr (.inl ⟨h1, h2, by simp [h1, h2], by simp [h1, h2]⟩)
  · exact .inr (.inr ⟨h1, h2, by simp [h1, h2], by simp [h1, h2]⟩)

variable [Fintype I]

/-- The vertices of a graph of finite type have a sign that changes along every edge. -/
theorem exists_sign_of_isFiniteType (G : SimpleGraph I)
    (hfin : (graphCartanDatum G).IsFiniteType) :
    ∃ ε : I → ℤˣ, ∀ i j, G.Adj i j → ε j = -ε i := by
  classical
  suffices h : ∀ S : Finset I, ∃ ε : I → ℤˣ, ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ε j = -ε i by
    obtain ⟨ε, hε⟩ := h Finset.univ
    exact ⟨ε, fun i j => hε i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨1, by simp⟩
    have hne : (fun i => if i ∈ S then (1 : ℤ) else 0) ≠ 0 := fun h => by
      simpa [hi₀] using congrFun h i₀
    have hpos := hfin _ hne
    obtain ⟨i, hi, hsum⟩ : ∃ i ∈ S, 0 < ∑ j ∈ S, (graphCartanDatum G).cartan i j := by
      refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℤ)) ?_
      simpa [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
        graphCartanDatum, Finset.sum_apply, Pi.smul_apply, ite_apply, ite_mul,
        Finset.sum_ite_mem] using hpos
    obtain ⟨ε, hε⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
    let N := (S.erase i).filter (G.Adj i)
    have hN : N.card ≤ 1 := by
      rw [← Finset.add_sum_erase S _ hi] at hsum
      have : ∀ j ∈ S.erase i, (graphCartanDatum G).cartan i j = if G.Adj i j then -1 else 0 :=
        fun j hj => by
          simp [graphCartanDatum, graphForm, (Finset.ne_of_mem_erase hj).symm]
      rw [Finset.sum_congr rfl this, (graphCartanDatum G).cartan_diag, Finset.sum_ite,
        Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul] at hsum
      change 0 < 2 + (N.card : ℤ) * -1 at hsum
      omega
    refine ⟨Function.update ε i (if hx : N.Nonempty then -ε hx.choose else 1),
      fun a ha b hb hab => ?_⟩
    have key : ∀ b ∈ S, G.Adj i b → (if hx : N.Nonempty then -ε hx.choose else 1) = -ε b :=
      fun b hb hab => by
        have hbN : b ∈ N :=
          Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(G.ne_of_adj hab).symm, hb⟩, hab⟩
        have hx : N.Nonempty := ⟨b, hbN⟩
        rw [dif_pos hx, Finset.card_le_one.1 hN _ hx.choose_spec _ hbN]
    by_cases hai : a = i
    · subst hai
      rw [Function.update_of_ne (G.ne_of_adj hab).symm, Function.update_self, key b hb hab, neg_neg]
    by_cases hbi : b = i
    · subst hbi
      rw [Function.update_of_ne hai, Function.update_self, key a ha hab.symm]
    rw [Function.update_of_ne hai, Function.update_of_ne hbi]
    exact hε a (Finset.mem_erase.2 ⟨hai, ha⟩) b (Finset.mem_erase.2 ⟨hbi, hb⟩) hab

omit [Fintype I] in
open Classical in
/-- A bipartite sign rescales the polynomials of an orientation to those of Khovanov and
Lauda. -/
theorem exists_isScaling_oriented (k : Type w) [Field k] [Fact (D.toSimpleGraphStrict = ⊥)]
    (ε : I → kˣ) (hε : ∀ i j, D.Adj i j → i ≠ j → ε j = -ε i) (hε₂ : ∀ i, ε i * ε i = 1) :
    ∃ s : I → I → kˣ, IsScaling ε s (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩)
      (standardDatum k (graphCartanDatum D.toSimpleGraphInclusive)) := by
  refine ⟨fun i j => if i = j then ε i else if D.Adj i j then ε j else 1,
    fun i => by rw [if_pos rfl, eq_inv_iff_mul_eq_one, hε₂], fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp [orientedDatum, standardDatum]
  have hsym : (graphCartanDatum D.toSimpleGraphInclusive).cartan j i =
      (graphCartanDatum D.toSimpleGraphInclusive).cartan i j := by
    rw [cartan_oriented D hij, cartan_oriented D (Ne.symm hij), add_comm]
  rcases orientedDatum_cases D k hij with ⟨h1, h2, ha, e⟩ | ⟨h1, h2, ha, e⟩ | ⟨h1, h2, ha, e⟩
  · have h0 : (graphCartanDatum D.toSimpleGraphInclusive).cartan i j ≠ 0 := by omega
    rw [e, scaleVars, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, standardDatum,
      if_neg hij, if_neg h0, hsym, ha]
    simp [hij, Ne.symm hij, h1, h2, hε i j h1 hij]
    ring
  · have h0 : (graphCartanDatum D.toSimpleGraphInclusive).cartan i j ≠ 0 := by omega
    rw [e, scaleVars, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, standardDatum,
      if_neg hij, if_neg h0, hsym, ha]
    simp [hij, Ne.symm hij, h1, h2, hε j i h2 (Ne.symm hij)]
    ring
  · have h0 : (graphCartanDatum D.toSimpleGraphInclusive).cartan i j = 0 := by
      have := (graphCartanDatum D.toSimpleGraphInclusive).cartan_nonpos i j hij
      omega
    rw [e, map_one, standardDatum, if_neg hij, if_pos h0]
    simp [hij, Ne.symm hij, h1, h2]

omit [Fintype I] in
/-- The leading coefficients of the polynomials of an orientation are units. -/
theorem isUnit_coeff_oriented (k : Type w) [Field k] [Fact (D.toSimpleGraphStrict = ⊥)] {i j : I}
    (hij : i ≠ j) :
    IsUnit ((orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j).coeff
      (Finsupp.single 0 (-(graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat)) := by
  rcases orientedDatum_cases D k hij with ⟨-, -, ha, e⟩ | ⟨-, -, ha, e⟩ | ⟨-, -, ha, e⟩ <;>
    rw [ha, e] <;> simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]

omit [Fintype I] in
/-- The leading monomial of a polynomial of an orientation is the top one in `u`. -/
theorem support_oriented (k : Type w) [Field k] [Fact (D.toSimpleGraphStrict = ⊥)] {i j : I}
    (hij : i ≠ j) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j).support) :
    m = Finsupp.single 0 (-(graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat ∨
      m 0 < (-(graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat := by
  rcases orientedDatum_cases D k hij with ⟨-, -, ha, e⟩ | ⟨-, -, ha, e⟩ | ⟨-, -, ha, e⟩ <;>
    rw [e] at hm <;> rw [ha]
  · have := MvPolynomial.support_sub (Fin 2) _ _ hm
    simp only [MvPolynomial.support_X, Finset.mem_union, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  · have := MvPolynomial.support_sub (Fin 2) _ _ hm
    simp only [MvPolynomial.support_X, Finset.mem_union, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  · simp only [MvPolynomial.support_one, Finset.mem_singleton] at hm
    exact .inl (by simp [hm])

/-- The polynomials of an orientation of a Dynkin graph are rescaled to those of Khovanov and
Lauda. -/
theorem exists_isScaling_of_isFiniteType (k : Type w) [Field k]
    [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) :
    ∃ (e : I → kˣ) (s : I → I → kˣ), IsScaling e s (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩)
      (standardDatum k (graphCartanDatum D.toSimpleGraphInclusive)) := by
  classical
  obtain ⟨ε₀, hε₀⟩ := exists_sign_of_isFiniteType _ hfin
  obtain ⟨s, hs⟩ := exists_isScaling_oriented D k
    (fun i => Units.map (Int.castRingHom k).toMonoidHom (ε₀ i))
    (fun i j hadj hij => by
      have h' : D.toSimpleGraphInclusive.Adj i j := by
        unfold Digraph.toSimpleGraphInclusive
        rw [SimpleGraph.fromRel_adj]
        exact ⟨hij, .inl hadj⟩
      rw [hε₀ i j h']
      exact Units.ext (by simp))
    (fun i => by rw [← map_mul, Int.units_mul_self, map_one])
  exact ⟨_, s, hs⟩

/-- For an orientation of a Dynkin graph and compatible bubble parameters there is `γ̇` from the
integral form to the classes of `U`, and it is bijective. -/
theorem exists_bijective_linearMap_AUdot_oriented [hD : Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type w) [Field k]
    {X : Type v} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
    (hα : ∀ i j, h i (α j) = (graphCartanDatum D.toSimpleGraphInclusive).cartan i j)
    (c : X → I → kˣ)
    [Fact (IsBubbleCompatible α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c)] :
    letI := U.grading k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c
      (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
    ∃ γ : ∀ lam mu : X,
        AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c lam)) :
          SplitGrothendieck (Shifted (U k α h (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) c))) ⟶
            SplitGrothendieck.mk (Shifted.mk (U.obj k α h _ c mu))),
      (∀ lam : X, γ lam lam (AUdot.one (graphCartanDatum D.toSimpleGraphInclusive) α h lam) =
        𝟙 _) ∧
      (∀ (lam mu nu : X) (x : AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h mu nu)
          (y : AUdot.Hom (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu),
        γ lam nu (AUdot.comp (graphCartanDatum D.toSimpleGraphInclusive) α h lam mu nu x y) =
          γ lam mu y ≫ γ mu nu x) ∧
      (∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
        γ lam mu (AUdot.divWord (graphCartanDatum D.toSimpleGraphInclusive) α h w lam mu hw) =
          U.divClass k α h _ c (graphCartanDatum D.toSimpleGraphInclusive) hα Fact.out Fact.out
            w lam mu hw) ∧
      ∀ lam mu : X, Function.Bijective (γ lam mu) := by
  obtain ⟨e, s, hs⟩ := exists_isScaling_of_isFiniteType D k hfin
  exact exists_bijective_linearMap_AUdot_of_isScaling hs hα Fact.out Fact.out
    (orientedDatum_swap _) (fun _ _ hij => isUnit_coeff_oriented D k hij)
    fun _ _ hij _ hm => support_oriented D k hij hm

end Oriented

end KacMoody

end
