/-
Least placed patterns in an infinite complex with finitely many orbits of vertices.
-/
import Canon.Bridge.Proofs.EquivariantSphere.NoTies

/-!
# Least placed patterns modulo translations

A class of full patterns of a locally finite complex is given in every finite complex and is
invariant under translations. If translations take every vertex into a finite set, then the class
has a placed member of least weight and, at that weight, of least energy among all of its members
in all finite complexes, provided that the whole complex is colourable.
It lives in one finite region, where it is a least placed pattern.

## Main results

* `EquivariantSphere.exists_isLeastPlaced_mod`: the existence of such a member.
* `EquivariantSphere.IsLeastMod.carry`: its translates are least as well.
-/

open Finset

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {T : Set (Finset V)}
  {C : ∀ K : TetraComplex V, K.Pattern → Prop} {K L : TetraComplex V}

/-- A placed pattern of least weight and, at that weight, of least energy in a class of patterns
of all finite complexes. -/
structure IsLeastMod (C : ∀ K : TetraComplex V, K.Pattern → Prop) (P : K.Pattern)
    (u : Finset V × ℤ → ℝ) : Prop where
  mem : C K P
  placing : IsPlacing P u
  weight_le : ∀ (L : TetraComplex V) (Q : L.Pattern), C L Q → P.weight ≤ Q.weight
  energy_le : ∀ (L : TetraComplex V) (Q : L.Pattern) (v : Finset V × ℤ → ℝ), C L Q →
    IsPlacing Q v → Q.weight = P.weight → energy P u ≤ energy Q v

/-- At a least pattern the first variation vanishes. -/
theorem IsLeastMod.gradient_eq_zero {P : K.Pattern} {u : Finset V × ℤ → ℝ}
    (h : IsLeastMod C P u) (hR : HasNoReturn P) {x : Finset V × ℤ} (hx : x ∈ P.pts) :
    gradient P u x = 0 :=
  h.placing.gradient_eq_zero hR (fun v hv => h.energy_le K P v h.mem hv rfl) hx

/-- A carried least pattern is least. -/
theorem IsLeastMod.carry {P : K.Pattern} {u : Finset V × ℤ → ℝ} (h : IsLeastMod C P u)
    {f : V ≃ V} (hfit : Fits P L f) (hC : C L (EquivariantSphere.carry hfit)) :
    IsLeastMod C (EquivariantSphere.carry hfit) (u ∘ (movePoint f).symm) :=
  ⟨hC, hfit.isPlacing_carry h.placing,
    fun M Q hQ => hfit.weight_carry.trans_le (h.weight_le M Q hQ),
    fun M Q v hQ hv hw => (hfit.energy_carry u).trans_le
      (h.energy_le M Q v hQ hv (hw.trans hfit.weight_carry))⟩

/-- **Least placed patterns modulo translations exist** in a class of full patterns invariant
under translations whose members of least weight are connected and without returns, in a
colourable complex. -/
theorem exists_isLeastPlaced_mod (hT : ∀ s ∈ T, s.card = 4)
    (hfin : ∀ v, {s ∈ T | v ∈ s}.Finite) (hex : IsColourable T) {U : Finset V}
    (hU : ∀ v, ∃ f, IsTranslation T f ∧ f v ∈ U)
    (hfull : ∀ K P, C K P → IsFull T P)
    (hinv : ∀ (K L : TetraComplex V) (P : K.Pattern) (f : V ≃ V) (hfit : Fits P L f),
      IsTranslation T f → IsFull T (carry hfit) → C K P → C L (carry hfit))
    (hne : ∃ K P, C K P)
    (hgood : ∀ K P, C K P → (∀ L Q, C L Q → P.weight ≤ Q.weight) →
      HasNoReturn P ∧ P.IsConnected) :
    ∃ (n : ℕ) (P : (starComplex hT hfin ((spread hT hfin)^[n] U)).Pattern)
      (u : Finset V × ℤ → ℝ),
      IsLeastMod C P u ∧ HasNoReturn P ∧ P.IsConnected := by
  classical
  have hwt : ∃ n, ∃ K P, C K P ∧ P.weight = n :=
    let ⟨K, P, hP⟩ := hne; ⟨_, K, P, hP, rfl⟩
  set n := Nat.find hwt
  have hn : ∀ K P, C K P → n ≤ P.weight := fun K P hP => Nat.find_min' hwt ⟨K, P, hP, rfl⟩
  -- every member of least weight is moved into the region
  have hmove : ∀ K (Q : K.Pattern), C K Q → Q.weight = n → ∃ f,
      ∃ hfit : Fits Q (starComplex hT hfin ((spread hT hfin)^[n] U)) f,
        C _ (carry hfit) ∧ (carry hfit).weight = n := fun K Q hQ hw => by
    obtain ⟨f, hf, hfit, hfu⟩ := exists_carry_into_spread hT hfin hU (hfull K Q hQ)
      (hgood K Q hQ fun L R hR => hw.trans_le (hn L R hR)).2 hw.le
    exact ⟨f, hfit, hinv _ _ Q f hfit hf hfu hQ, hfit.weight_carry.trans hw⟩
  let C₀ : (starComplex hT hfin ((spread hT hfin)^[n] U)).Pattern → Prop :=
    fun P => C _ P ∧ P.weight = n
  obtain ⟨P, u, hP⟩ := exists_isLeastPlaced_of_noTies (C := C₀)
    (by
      obtain ⟨K, Q, hQ, hw⟩ := Nat.find_spec hwt
      obtain ⟨f, hfit, h⟩ := hmove K Q hQ hw
      exact ⟨_, h⟩)
    fun P hP _ _ hu hmin =>
      let ⟨hR, hc⟩ := hgood _ P hP.1 fun L Q hQ => hP.2.trans_le (hn L Q hQ)
      (hfull _ P hP.1).isPlacing_of_minimal hex hR hc hu hmin
  have hgoodP := hgood _ P hP.mem.1 fun L Q hQ => hP.mem.2.trans_le (hn L Q hQ)
  refine ⟨n, P, u, ⟨hP.mem.1, hP.placing, fun L Q hQ => hP.mem.2.trans_le (hn L Q hQ),
    fun L Q v hQ hv hw => ?_⟩, hgoodP⟩
  obtain ⟨f, hfit, h⟩ := hmove L Q hQ (hw.trans hP.mem.2)
  exact (hP.energy_le _ _ h (hfit.isPlacing_carry hv) (h.2.trans hP.mem.2.symm)).trans_eq
    (hfit.energy_carry v)

end EquivariantSphere

end
