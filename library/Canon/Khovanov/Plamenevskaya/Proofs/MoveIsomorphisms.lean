/-
Lee's isomorphisms of the first two moves in Khovanov homology with its shifts.
-/
import Canon.Khovanov.CycleClass
import Canon.Khovanov.ReidemeisterOne.Proofs
import Canon.Khovanov.ReidemeisterII.Proofs
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.Khovanov.Transverse.ShiftedClass

/-!
# Lee's isomorphisms of the first two moves, on cycles of `H^{i,j}`

The isomorphisms of Lee's proofs of invariance, in Khovanov homology with the shifts of the
orientations, with their values on classes of cycles.

## Main results

* `KhovanovB.exists_curlEquiv`: a positive curl at the last crossing.
* `KhovanovB.exists_bigonEquiv`: a second move at the first two crossings.
-/

namespace KhovanovB

open Diagram TensorProduct

universe u

/-- At a positive crossing `a`, the smoothing of `a` loses one positive crossing and no negative
one, for the orientation that keeps the directions. -/
theorem card_filter_sign_resolve_true {D : PD} {a : D.Crossing} (o' : D.Orientation)
    (o : (D.resolve a true).Orientation) (ho : ∀ k r, o.out (k, r) = o'.out (PD.skip a k, r))
    (hsa : D.sign o' a = 1) (ε : ℤ) :
    (Finset.univ.filter fun c => D.sign o' c = ε).card =
      (Finset.univ.filter fun k => (D.resolve a true).sign o k = ε).card +
        if ε = 1 then 1 else 0 := by
  have hs : ∀ k, (D.resolve a true).sign o k = D.sign o' (PD.skip a k) := fun k => by
    simp only [PD.sign, ho]
    rfl
  have h : ((Finset.univ.filter fun c => D.sign o' c = ε).erase a).card =
      (Finset.univ.filter fun k => (D.resolve a true).sign o k = ε).card := by
    let f : (D.resolve a true).Crossing → D.Crossing := PD.skip a
    have hf : Function.Injective f := PD.skip_injective a
    rw [← Finset.card_image_of_injective _ hf]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hne, hc⟩
      obtain ⟨k, hk⟩ := PD.exists_skip_eq a c hne
      exact ⟨k, (hs k).trans ((congrArg _ hk).trans hc), hk⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨PD.skip_ne a k, (hs k).symm.trans hk⟩
  rw [← h, Finset.card_erase_eq_ite]
  by_cases hε : ε = 1
  · subst hε
    have ha : a ∈ Finset.univ.filter fun c => D.sign o' c = 1 := by simp [hsa]
    rw [if_pos ha, if_pos rfl]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 ⟨a, ha⟩)).symm
  · rw [if_neg hε, if_neg (by simp [hsa, Ne.symm hε]), add_zero]

/-- **The isomorphism of a first move with a positive crossing.**  At a positive curl at the last
crossing, the class of a cycle `y ⊗ 1 + z₀ ⊗ x` goes to the class of `z₀`, and every cycle of the
diagram without the curl is the `z₀` of such a cycle. -/
theorem exists_curlEquiv (R : Type u) [CommRing R] {D : PD} (a : D.Crossing) (ha : ∀ c, c ≤ a)
    {pos : Bool} (hm : PD.AddsCurl pos (D.resolve a true) D)
    (h : D.resolve a false = (D.resolve a true).addLoop) (o' : D.Orientation)
    (o : (D.resolve a true).Orientation) (ho : ∀ k r, o.out (k, r) = o'.out (PD.skip a k, r))
    (hsa : D.sign o' a = 1) (i j : ℤ) :
    ∃ e : homology R D o' i j ≃ₗ[R] homology R (D.resolve a true) o i j,
      (∀ (z : shiftedCycles R D o' i j) (y x : EnhancedState (D.resolve a true) → R),
        z.1 = resolveIncl R D a false
          (h ▸ circleTensor R (D.resolve a true) (y ⊗ₜ[R] 1 + x ⊗ₜ[R] DualNumber.eps)) →
        ∃ hx, e (cycleClass R D o' i j z) = cycleClass R (D.resolve a true) o i j ⟨x, hx⟩) ∧
      ∀ z₀ : shiftedCycles R (D.resolve a true) o i j,
        ∃ (z : shiftedCycles R D o' i j) (y : EnhancedState (D.resolve a true) → R),
          z.1 = resolveIncl R D a false
            (h ▸ circleTensor R (D.resolve a true) (y ⊗ₜ[R] 1 + z₀.1 ⊗ₜ[R] DualNumber.eps)) := by
  obtain ⟨-, X₁, X₂, ρ, hX₁, -, hclosed, -, -, -, -, hform, hρ, hcomm, hinj, hdeg, hsurj, he⟩ :=
    exists_reidemeisterOne_decomposition_proved R D a ha pos hm h
  have hp := card_filter_sign_resolve_true o' o ho hsa 1
  have hn := card_filter_sign_resolve_true o' o ho hsa (-1)
  have key : ∀ I J p q : ℤ, p = I → q = J + 1 →
      ∃ e : bracketHomology R D I J ≃ₗ[R] bracketHomology R (D.resolve a true) p q,
        (∀ (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D I J))
          (x : EnhancedState (D.resolve a true) → R),
          z.1 ∈ LinearMap.range (resolveIncl R D a false) → ρ z.1 = x →
          ∃ hx, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨x, hx⟩) ∧
        ∀ x : ↥(LinearMap.ker (differential R (D.resolve a true)) ⊓
            bracketPiece R (D.resolve a true) p q),
          ∃ (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D I J))
            (y : EnhancedState (D.resolve a true) → R),
            z.1 = resolveIncl R D a false
              (h ▸ circleTensor R (D.resolve a true) (y ⊗ₜ[R] 1 + x.1 ⊗ₜ[R] DualNumber.eps)) := by
    rintro I J p q rfl rfl
    obtain ⟨e, he⟩ := he p J
    refine ⟨e, fun z x hz hr => ?_, fun x => ?_⟩
    swap
    · obtain ⟨v, hv, hvx⟩ := hsurj p J x.1 x.2.2
      have hd : differential R D v = 0 :=
        hinj _ (hclosed v hv.1) (by rw [hcomm v hv.1, hvx, LinearMap.mem_ker.1 x.2.1])
      obtain ⟨y, x₁, hvy⟩ := hform v hv.1
      obtain rfl : x₁ = x.1 := by rw [← hvx, hvy, hρ]
      exact ⟨⟨v, LinearMap.mem_ker.2 hd, hv.2⟩, y, hvy⟩
    subst hr
    have hX : z.1 ∈ X₁ := (hX₁ _).2 ⟨hz, fun S _ => by
      rw [LinearMap.mem_ker.1 z.2.1, Pi.zero_apply]⟩
    have hmem : ρ z.1 ∈ LinearMap.ker (differential R (D.resolve a true)) ⊓
        bracketPiece R (D.resolve a true) p (J + 1) := by
      refine ⟨?_, hdeg p J _ ⟨hX, z.2.2⟩⟩
      refine LinearMap.mem_ker.2 ?_
      rw [← hcomm _ hX, LinearMap.mem_ker.1 z.2.1, map_zero]
    exact ⟨hmem, he z hmem hX⟩
  rw [if_pos rfl] at hp
  rw [if_neg (by decide), add_zero] at hn
  obtain ⟨e, he', hrep⟩ := key (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
      D.sign o' c = -1).card) (j - (Finset.univ.filter fun c : Fin D.numCrossings =>
      D.sign o' c = 1).card + 2 * (Finset.univ.filter fun c : Fin D.numCrossings =>
      D.sign o' c = -1).card)
    (i + (Finset.univ.filter fun c : Fin (D.resolve a true).numCrossings =>
      (D.resolve a true).sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin (D.resolve a true).numCrossings =>
      (D.resolve a true).sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin (D.resolve a true).numCrossings =>
      (D.resolve a true).sign o c = -1).card)
    (by rw [hn]) (by rw [hn, hp]; push_cast; ring)
  refine ⟨e, fun z y x hz => he' z x ⟨_, hz.symm⟩ ?_, hrep⟩
  rw [hz, hρ]

/-- **The isomorphism of a second move at the first two crossings.**  The class of a cycle goes
to the class of the cycle of Lee's formula. -/
theorem exists_bigonEquiv (R : Type u) [CommRing R] (D : PD) (a b : D.Dart)
    (hab : D.edge (a.1, a.2 + 1) = b) (hba : D.edge (b.1, b.2 + 1) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hb : (b.1 : ℕ) = 0)
    (ha : (a.1 : ℕ) = 1) (a' : (D.resolve b.1 true).Crossing) (ha' : (a' : ℕ) = 0)
    (o' : D.Orientation) (o : ((D.resolve b.1 true).resolve a' false).Orientation)
    (ho : ∀ (k : ((D.resolve b.1 true).resolve a' false).Crossing) (k' : D.Crossing) (r : ZMod 4),
      (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r))
    (m : Bool × Bool) (hm : PD.IsOrientedReidemeisterMove (.inr (.inl m))
      ⟨(D.resolve b.1 true).resolve a' false, o⟩ ⟨D, o'⟩) (i j : ℤ) :
    ∃ e : homology R ((D.resolve b.1 true).resolve a' false) o i j ≃ₗ[R] homology R D o' i j,
      ∀ z : shiftedCycles R ((D.resolve b.1 true).resolve a' false) o i j,
        let v := resolveIncl R D b.1 true (resolveIncl R (D.resolve b.1 true) a' false z.1)
        ∃ h, e (cycleClass R _ o i j z) = cycleClass R D o' i j
          ⟨(i.negOnePow : ℤ) • (v - splitOff R D b.1 a false (differentialComponent R D a.1 v)),
            h⟩ := by
  obtain ⟨X₁, X₂, X₃, -, -, -, -, -, -, -, he⟩ := homology_reidemeisterII_proved R D a b hab hba
    hoa hob hb ha a' ha' o' o ho m hm _ rfl _ rfl _ rfl _ _ _ rfl rfl rfl
  obtain ⟨e, he⟩ := he i j
  exact ⟨e, he⟩

end KhovanovB
