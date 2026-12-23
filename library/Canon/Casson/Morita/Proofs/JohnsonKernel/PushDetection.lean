/-
The values detect the pushes that act trivially.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushKernel
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushValue

/-!
# Detection on the pushes

Where the twists of blocks and the inner elements die, the images of the brackets of the
generators of the pushes satisfy the relations of the classes of triples with `a 0` and two
classes behind.  So a map back from the classes of triples recovers the image of a push acting
trivially from its value, and in genus two all these images die.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.eq_one_of_mem_pushKernel`: the value detects.
* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_mem_of_mem_pushKernel`: the values.
* `FiniteTypeFoundations.JohnsonKernel.map_ker_eq_one_of_two`: genus two.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

variable {n : ℕ} {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)

variable (hπ : ∀ p h (hph : p + h ≤ n + 2), π (blockTwist p h hph) = 1)

include hπ in
/-- The bracket of a push with itself is one. -/
theorem bracketHom_self (u : pushGroup n) : bracketHom π hπ u u = 1 := by
  refine centreVal_injective π ?_
  rw [centreVal_bracketHom, map_one]
  simp [pushBracket, MoritaCore.omega_self]

variable (hker : π.ker ≤ (homologyHom (n + 2)).ker)
  (hinner : ∀ θ w, Realises θ w → π θ = 1)

include hπ hinner in
/-- The map back from the classes of triples on the brackets of the generators. -/
theorem exists_bracketPairs_eq :
    ∃ φ : TripleClass (n + 2) →+ Additive (Subgroup.center (pushImage π)),
      ∀ θ ∈ bracketPairs n, ∃ h : θ ∈ (homologyHom (n + 2)).ker,
        π θ = centreVal π (φ (johnsonValue ⟨θ, h⟩).toAdd).toMul := by
  let back : Fin (n + 2) ⊕ Fin (n + 2) → Option (Fin (n + 1) ⊕ Fin (n + 1)) :=
    Sum.elim (Fin.cases none fun i => some (.inl i)) (Fin.cases none fun i => some (.inr i))
  let E : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1) →
      Additive (Subgroup.center (pushImage π)) :=
    fun a b => Additive.ofMul (bracketHom π hπ (genPush b) (genPush a))
  let P : Fin (n + 2) ⊕ Fin (n + 2) → Fin (n + 2) ⊕ Fin (n + 2) →
      Additive (Subgroup.center (pushImage π)) :=
    fun c d => (back c).elim 0 fun a => (back d).elim 0 (E a)
  have hE : ∀ a b, E b a = -E a b := fun a b =>
    congrArg Additive.ofMul (bracketHom_swap π hπ (genPush a) (genPush b))
  have hP : ∀ c d, P d c = -P c d := fun c d => by
    cases hc : back c <;> cases hd : back d <;>
      simp only [P, hc, hd, Option.elim_none, Option.elim_some, neg_zero]
    exact hE _ _
  have hP0 : ∀ c, P c c = 0 := fun c => by
    cases hc : back c with
    | none => simp [P, hc]
    | some a => simp [P, E, hc, bracketHom_self]
  let χ : Fin (n + 2) ⊕ Fin (n + 2) → ℤ := fun c => if c = .inl 0 then 1 else 0
  have hback : ∀ a, back (behind (n + 1) a) = some a := fun a => by
    rcases a with i | i <;> simp [back, behind]
  have hχ : ∀ a, χ (behind (n + 1) a) = 0 := fun a => by
    rcases a with i | i <;> simp [χ, behind, Fin.succ_ne_zero]
  have hsum : ∑ j, P (.inl j) (.inr j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [P, back, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ,
      Option.elim_none, Option.elim_some, zero_add]
    simp only [E, ← ofMul_prod, prod_bracketHom_eq_one π hπ hinner, ofMul_one]
  obtain ⟨φ, hφ⟩ := tripleClass_universal
    (fun c d e => χ c • P d e + χ d • P e c + χ e • P c d) (fun c d e => by abel)
    (fun c d e => by rw [hP c e, hP d c, hP e d]; simp only [smul_neg]; abel)
    (fun c e => by rw [hP0, hP c e, smul_zero, add_zero, smul_neg]; abel)
    (fun c => by
      have h : ∀ j, χ (.inl j) • P (.inr j) c = 0 := fun j => by
        induction j using Fin.cases with
        | zero => simp [P, back]
        | succ i => simp [χ, Fin.succ_ne_zero]
      simp only [h, show ∀ j, χ (.inr j) = 0 from fun j => by simp [χ], zero_smul, zero_add,
        add_zero, ← Finset.smul_sum, hsum, smul_zero])
  let ψ : (homologyHom (n + 2)).ker →* G := (centreVal π).comp
    (MonoidHom.mk' (fun θ => (φ (johnsonValue θ).toAdd).toMul) fun θ θ' => by simp)
  let W : Subgroup (homologyHom (n + 2)).ker :=
    MonoidHom.eqLocus (π.comp (homologyHom (n + 2)).ker.subtype) ψ
  have hle : bracketPairs n ≤ W.map (homologyHom (n + 2)).ker.subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨⟨_, homologyHom_pushBracket (pushGen_mem a) (pushGen_mem b)⟩, ?_, rfl⟩
    show π (pushBracket (pushGen a) (pushGen b)) = centreVal π (φ _).toMul
    refine Eq.trans ?_ (congrArg (fun x => centreVal π (φ x).toMul) (johnsonValue_pushBracket
      (pushGen_mem a) (pushGen_mem b) _)).symm
    rw [pushVec_pushGen, pushVec_pushGen, classA_eq_single, behindVec_single, behindVec_single,
      hφ]
    simp only [hχ, zero_smul, add_zero, P, hback, Option.elim_some]
    simp [χ, E, centreVal_bracketHom]
  refine ⟨φ, fun θ hθ => ?_⟩
  obtain ⟨⟨θ', hk⟩, hW, rfl⟩ := hle hθ
  exact ⟨hk, hW⟩

variable (hval : ∀ θ : (homologyHom (n + 2)).ker, π θ = 1 → johnsonValue θ = 1)

include hπ hker hinner hval in
/-- **Detection.**  The image of a push acting trivially dies with its value. -/
theorem eq_one_of_mem_pushKernel {θ : (homologyHom (n + 2)).ker} (h : π θ ∈ pushKernel π)
    (hv : johnsonValue θ = 1) : π θ = 1 := by
  obtain ⟨φ, hφ⟩ := exists_bracketPairs_eq π hπ hinner
  rw [pushKernel_eq_bracketPairs π hπ hker] at h
  obtain ⟨θ', hθ', e⟩ := h
  obtain ⟨hk, e'⟩ := hφ θ' hθ'
  rw [← e, e', johnsonValue_congr hval (θ := ⟨θ', hk⟩) (φ := θ) e, hv]
  simp

include hπ hker hval in
/-- **The values** of the pushes acting trivially. -/
theorem johnsonValue_mem_of_mem_pushKernel {θ : (homologyHom (n + 2)).ker}
    (h : π θ ∈ pushKernel π) :
    (johnsonValue θ).toAdd ∈ AddSubgroup.closure {v | ∃ a b : Fin (n + 1) ⊕ Fin (n + 1),
      v = tripleClass (classA (n + 1)) (behindVec (Pi.single a 1))
        (behindVec (Pi.single b 1))} := by
  set V := AddSubgroup.closure {v | ∃ a b : Fin (n + 1) ⊕ Fin (n + 1),
      v = tripleClass (classA (n + 1)) (behindVec (Pi.single a 1))
        (behindVec (Pi.single b 1))} with hV
  have hle : bracketPairs n ≤
      ((AddSubgroup.toSubgroup V).comap johnsonValue).map (homologyHom (n + 2)).ker.subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨⟨_, homologyHom_pushBracket (pushGen_mem a) (pushGen_mem b)⟩, ?_, rfl⟩
    refine Eq.mpr (congrArg (· ∈ V)
      (johnsonValue_pushBracket (pushGen_mem a) (pushGen_mem b) _)) ?_
    rw [pushVec_pushGen, pushVec_pushGen, hV]
    exact AddSubgroup.subset_closure ⟨a, b, rfl⟩
  rw [pushKernel_eq_bracketPairs π hπ hker] at h
  obtain ⟨θ', hθ', e⟩ := h
  obtain ⟨⟨ψ, hk⟩, hψ, rfl⟩ := hle hθ'
  rw [← johnsonValue_congr hval (θ := ⟨ψ, hk⟩) (φ := θ) e]
  exact hψ

/-- **Genus two.**  Where the twists of blocks and the inner elements die and nothing of the
action is lost, everything acting trivially dies. -/
theorem map_ker_eq_one_of_two (π : wordStabilizer (0 + 2) →* G)
    (hπ : ∀ p h (hph : p + h ≤ 0 + 2), π (blockTwist p h hph) = 1)
    (hker : π.ker ≤ (homologyHom (0 + 2)).ker) (hinner : ∀ θ w, Realises θ w → π θ = 1) :
    ∀ θ, homologyHom 2 θ = 1 → π θ = 1 := by
  have hr := prod_bracketHom_eq_one π hπ hinner
  rw [Fin.prod_univ_one] at hr
  have hpair : ∀ a b, bracketHom π hπ (genPush b) (genPush a) = 1 := fun a b => by
    rcases a with a | a <;> rcases b with b | b <;>
      obtain rfl : a = 0 := Fin.fin_one_eq_zero a <;> obtain rfl : b = 0 := Fin.fin_one_eq_zero b
    exacts [bracketHom_self π hπ _, hr, by rw [bracketHom_swap π hπ, hr, inv_one],
      bracketHom_self π hπ _]
  have hbot : (bracketPairs 0).map π = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, bracketPairs, Subgroup.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have := congrArg (centreVal π) (hpair a b)
    rwa [centreVal_bracketHom, map_one] at this
  refine map_eq_one_of_pushGroup 0 π hπ hker fun u hu h1 => ?_
  have := map_mem_bracketPairs π hπ hker hu h1
  rwa [hbot, Subgroup.mem_bot] at this

end FiniteTypeFoundations.JohnsonKernel

end
