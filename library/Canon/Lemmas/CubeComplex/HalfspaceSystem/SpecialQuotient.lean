/-
Separability gives finite-index subgroups with special quotient.
-/
import Canon.GroupTheory.SubgroupSeparable
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Tactic.Group

/-!
# The separability criterion of Haglund and Wise

A group acts on a locally finite median graph with finitely many orbits of vertices and finite
stabilisers. If it is residually finite, the stabilisers of hyperplanes and of their sides are
separable and the products of the stabilisers of crossing hyperplanes are closed in the profinite
topology, then a normal subgroup `N` of finite index has special quotient: it fixes no vertex
unless trivially, it carries no hyperplane to a different one next to a common vertex, it does
not exchange the sides of a hyperplane, and two hyperplanes next to a common vertex cross as
soon as a translate of one by `N` crosses the other.

Each of the finitely many configurations up to translation forbids a finite union of cosets or
of double cosets, none containing `1`; separability gives a normal subgroup of finite index
avoiding all of them.
-/

namespace CubeComplex.HalfspaceSystem

variable {G : Type*} [Group G]

/-- Some normal subgroup of finite index avoids the set. -/
private def Avoidable (s : Set G) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N, n ∉ s

/-- A finite union of avoidable sets is avoidable. -/
private theorem Avoidable.iUnion {ι : Type*} [Finite ι] {s : ι → Set G}
    (h : ∀ i, Avoidable (s i)) : Avoidable (⋃ i, s i) := by
  choose N hN hfin hs using h
  exact ⟨⨅ i, N i, Subgroup.normal_iInf_normal hN, Subgroup.finiteIndex_iInf hfin,
    fun n hn hns => let ⟨i, hi⟩ := Set.mem_iUnion.1 hns; hs i n (Subgroup.mem_iInf.1 hn i) hi⟩

/-- A set contained in an avoidable set is avoidable. -/
private theorem Avoidable.mono {s t : Set G} (h : Avoidable t) (hst : s ⊆ t) : Avoidable s :=
  let ⟨N, hN, hfin, hs⟩ := h
  ⟨N, hN, hfin, fun n hn hns => hs n hn (hst hns)⟩

/-- A coset of a separable subgroup that omits `1` is avoidable. -/
private theorem avoidable_coset {A : Subgroup G} (hA : A.IsSeparable) {c : G} (hc : c ∉ A) :
    Avoidable {g | c⁻¹ * g ∈ A} := by
  obtain ⟨K, hK, hAK, hcK⟩ := hA c hc
  refine ⟨K.normalCore, Subgroup.normalCore_normal K, inferInstance, fun n hn hns => hcK ?_⟩
  have := mul_mem (Subgroup.normalCore_le K hn) (inv_mem (hAK hns))
  simpa using this

/-- A double coset that omits `1` is avoidable when the product of the two subgroups, after
conjugation, is closed. -/
private theorem avoidable_doubleCoset {A B : Subgroup G}
    (h : ∀ x, (∀ a ∈ A, ∀ b ∈ B, a * b ≠ x) →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ n ∈ N, a * b * n ≠ x)
    {d : G} (hd : ∀ a ∈ A, ∀ b ∈ B, a * b ≠ d⁻¹) :
    Avoidable {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b * d} := by
  obtain ⟨N, hN, hfin, hsep⟩ := h d⁻¹ hd
  refine ⟨N, hN, hfin, fun n hn ⟨a, ha, b, hb, hab⟩ => ?_⟩
  refine hsep a ha b hb ((a * b)⁻¹ * n⁻¹ * (a * b)⁻¹⁻¹) (hN.conj_mem _ (inv_mem hn) _) ?_
  rw [hab]
  group

variable {V P : Type*} [MulAction G V] [MulAction G P]

open MulAction

/-- **The separability criterion.** Suppose that `G` acts on a locally finite halfspace system by
steps, with finitely many orbits of vertices and finite stabilisers, that `G` is residually
finite, that for every hyperplane its stabiliser and the subgroup keeping its sides are
separable, and that for crossing hyperplanes the product of the two stabilisers is closed in the
profinite topology. Then a normal subgroup of finite index has special quotient: it acts freely
on vertices, two hyperplanes next to a common vertex that it identifies are equal and keep their
sides, and two hyperplanes next to a common vertex cross if one crosses a translate of the
other. -/
theorem exists_finiteIndex_special {X : HalfspaceSystem V P}
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) [Group.ResiduallyFinite G]
    (hsep : ∀ p : P, (stabilizer G p).IsSeparable)
    (hside : ∀ (p : P) (A : Subgroup G),
      (∀ g, g ∈ A ↔ g • p = p ∧ ∀ v, X.side p (g • v) = X.side p v) → A.IsSeparable)
    (hdouble : ∀ p q : P, X.Crosses p q → ∀ x,
      (∀ a ∈ stabilizer G q, ∀ b ∈ stabilizer G p, a * b ≠ x) →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
        ∀ a ∈ stabilizer G q, ∀ b ∈ stabilizer G p, ∀ n ∈ N, a * b * n ≠ x) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N,
      (∀ v : V, n • v = v → n = 1) ∧
      (∀ u p q, (∃ w, X.Step u p w) → (∃ w, X.Step u q w) → n • p = q →
        p = q ∧ ∀ v, X.side p (n • v) = X.side p v) ∧
      ∀ u p q, (∃ w, X.Step u p w) → (∃ w, X.Step u q w) → X.Crosses (n • p) q →
        X.Crosses p q := by
  classical
  -- representatives of the vertices
  let rep : orbitRel.Quotient G V → V := fun i => Quotient.out i
  have exists_rep : ∀ u : V, ∃ (k : G) (i : orbitRel.Quotient G V), k • rep i = u := by
    intro u
    obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G V) u))
    exact ⟨k⁻¹, Quotient.mk (orbitRel G V) u, inv_smul_eq_iff.2 hk.symm⟩
  let next : orbitRel.Quotient G V → Set P := fun i => {p | ∃ w, X.Step (rep i) p w}
  have : ∀ i, Finite (next i) := fun i => (hnext (rep i)).to_subtype
  have exists_pair : ∀ {u p q}, (∃ w, X.Step u p w) → (∃ w, X.Step u q w) →
      ∃ (k : G) (i : orbitRel.Quotient G V) (p' q' : next i), k • p'.1 = p ∧ k • q'.1 = q := by
    rintro u p q ⟨w, hw⟩ ⟨w', hw'⟩
    obtain ⟨k, i, rfl⟩ := exists_rep u
    exact ⟨k, i, ⟨k⁻¹ • p, k⁻¹ • w, by simpa using hstep k⁻¹ hw⟩,
      ⟨k⁻¹ • q, k⁻¹ • w', by simpa using hstep k⁻¹ hw'⟩, smul_inv_smul k p, smul_inv_smul k q⟩
  -- each configuration forbids an avoidable set
  have hfix : ∀ v : V, Avoidable {g : G | g • v = v ∧ g ≠ 1} := by
    intro v
    have hf : {g : G | g • v = v ∧ g ≠ 1}.Finite := (hstab v).subset fun g hg => hg.1
    have := hf.to_subtype
    refine (Avoidable.iUnion (s := fun g : {g : G | g • v = v ∧ g ≠ 1} => {g.1}) ?_).mono
      fun g hg => Set.mem_iUnion.2 ⟨⟨g, hg⟩, rfl⟩
    rintro ⟨g, -, hg⟩
    obtain ⟨N, hN, hgN⟩ := Group.residuallyFinite_iff_exists_finiteIndex.1 ‹_› g hg
    exact ⟨N.normalCore, inferInstance, inferInstance,
      fun n hn hng => hgN (N.normalCore_le (Set.mem_singleton_iff.1 hng ▸ hn :))⟩
  have hkey : ∀ p q : P, Avoidable {g : G | g • p = q ∧
      ¬(p = q ∧ ∀ v, X.side p (g • v) = X.side p v)} := by
    intro p q
    let bad : Set G := {g | g • p = q ∧ ¬(p = q ∧ ∀ v, X.side p (g • v) = X.side p v)}
    by_cases hne : bad.Nonempty
    · obtain ⟨c, hcp, hc⟩ := hne
      by_cases hpq : p = q
      · subst hpq
        have hiff : ∀ {g : G}, g • p = p → ∀ v w : V,
            (X.side p (g • v) = X.side p (g • w) ↔ X.side p v = X.side p w) := fun {g} hg v w => by
          simpa only [hg] using side_smul_eq_iff hstep g p v w
        let A : Subgroup G :=
          { carrier := {g | g • p = p ∧ ∀ v, X.side p (g • v) = X.side p v}
            one_mem' := ⟨one_smul _ _, fun v => by rw [one_smul]⟩
            mul_mem' := fun {a b} ha hb => ⟨by rw [mul_smul, hb.1, ha.1], fun v => by
              rw [mul_smul, ha.2, hb.2]⟩
            inv_mem' := fun {a} ha => ⟨inv_smul_eq_iff.2 ha.1.symm, fun v => by
              simpa using (ha.2 (a⁻¹ • v)).symm⟩ }
        have hc' : ¬∀ v, X.side p (c • v) = X.side p v := fun h => hc ⟨rfl, h⟩
        refine (avoidable_coset (hside p A fun g => Iff.rfl) (c := c) fun h => hc' h.2).mono ?_
        rintro g ⟨hgp, hg⟩
        have hcg : (c⁻¹ * g) • p = p := by rw [mul_smul, hgp, inv_smul_eq_iff, hcp]
        -- an element fixing `p` either keeps both sides or exchanges them
        have flip : ∀ {g : G}, g • p = p → (¬∀ v, X.side p (g • v) = X.side p v) →
            ∀ v, X.side p (g • v) = !X.side p v := fun {g} hg hn v => by
          obtain ⟨w, hw⟩ := not_forall.1 hn
          have := hiff hg v w
          revert this hw
          cases X.side p (g • v) <;> cases X.side p (g • w) <;> cases X.side p v <;>
            cases X.side p w <;> simp
        refine ⟨hcg, fun v => ?_⟩
        have h₁ := flip hgp (fun h => hg ⟨rfl, h⟩) v
        have h₂ := flip hcp hc' ((c⁻¹ * g) • v)
        rw [← mul_smul, mul_inv_cancel_left, h₁, Bool.not_inj_iff] at h₂
        exact h₂.symm
      · refine (avoidable_coset (hsep p) (c := c) fun h => hpq ?_).mono fun g hg => ?_
        · rw [← hcp, mem_stabilizer_iff.1 h]
        · show (c⁻¹ * g) • p = p
          rw [mul_smul, hg.1, ← hcp, inv_smul_smul]
    · exact ⟨⊤, inferInstance, inferInstance, fun g _ hg => hne ⟨g, hg⟩⟩
  have hcross : ∀ p q : P, Avoidable {g : G | X.Crosses (g • p) q ∧ ¬X.Crosses p q} := by
    intro p q
    by_cases hpq : X.Crosses p q
    · exact ⟨⊤, inferInstance, inferInstance, fun g _ hg => hg.2 hpq⟩
    -- pairs next to a representative that are translates of `q` and `p` and cross
    let I := Σ i, {t : next i × next i //
      (∃ k : G, k • t.1.1 = q) ∧ (∃ k : G, k • p = t.2.1) ∧ X.Crosses t.1.1 t.2.1}
    have : Finite I := inferInstance
    choose k₀ hk₀ using fun t : I => t.2.2.1
    choose k₁ hk₁ using fun t : I => t.2.2.2.1
    let d : I → G := fun t => k₀ t * k₁ t
    have hd : ∀ t, X.Crosses (d t • p) q := fun t => by
      show X.Crosses ((k₀ t * k₁ t) • p) q
      have h := (t.2.2.2.2.symm).smul hstep (k₀ t)
      rw [hk₀ t] at h
      rwa [mul_smul, hk₁]
    refine (Avoidable.iUnion (s := fun t : I => {g : G | ∃ a ∈ stabilizer G q,
      ∃ b ∈ stabilizer G (d t • p), g = a * b * d t}) fun t => ?_).mono ?_
    · refine avoidable_doubleCoset (hdouble _ _ (hd t)) fun a ha b hb hab => hpq ?_
      have e : a • d t • p = p := by
        have e' : (a * b) • d t • p = p := by rw [hab, inv_smul_smul]
        rwa [mul_smul, mem_stabilizer_iff.1 hb] at e'
      simpa [e, mem_stabilizer_iff.1 ha] using (hd t).smul hstep a
    · rintro g ⟨hg, -⟩
      obtain ⟨u, hu, hu'⟩ := (hg.symm).exists_nextTo
      obtain ⟨k, i, q', r', hq', hr'⟩ := exists_pair hu hu'
      let t : I := ⟨i, ⟨(q', r'), ⟨k, hq'⟩,
        ⟨k⁻¹ * g, by rw [mul_smul, ← hr', inv_smul_smul]⟩, by
          have h := hg.symm
          rw [← hq', ← hr', crosses_smul_iff hstep] at h
          exact h⟩⟩
      have ha : k * (k₀ t)⁻¹ ∈ stabilizer G q := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 (hk₀ t).symm]
        exact hq'
      refine Set.mem_iUnion.2 ⟨t, _, ha, k₀ t * k⁻¹ * g * (d t)⁻¹, ?_, by group⟩
      show (k₀ t * k⁻¹ * g * (d t)⁻¹) • d t • p = (k₀ t * k₁ t) • p
      rw [mul_smul, inv_smul_smul, mul_smul, mul_smul (k₀ t) (k₁ t), hk₁, ← hr', mul_smul,
        inv_smul_smul]
  -- one subgroup avoiding all configurations
  obtain ⟨N, hN, hfin, hav⟩ := Avoidable.iUnion
    (s := fun i : orbitRel.Quotient G V => {g : G | g • rep i = rep i ∧ g ≠ 1}) fun i => hfix _
  obtain ⟨N', hN', hfin', hav'⟩ := Avoidable.iUnion
    (s := fun t : Σ i, next i × next i =>
      ⋃ b : Bool, if b then {g : G | g • t.2.1.1 = t.2.2.1 ∧
          ¬(t.2.1.1 = t.2.2.1 ∧ ∀ v, X.side t.2.1.1 (g • v) = X.side t.2.1.1 v)}
        else {g : G | X.Crosses (g • t.2.1.1) t.2.2.1 ∧ ¬X.Crosses t.2.1.1 t.2.2.1}) fun t =>
      Avoidable.iUnion fun b => by cases b; exacts [hcross _ _, hkey _ _]
  refine ⟨N ⊓ N', inferInstance, inferInstance, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨k, i, rfl⟩ := exists_rep v
    by_contra hne
    refine hav (k⁻¹ * n * k⁻¹⁻¹) (hN.conj_mem n hn.1 k⁻¹)
      (Set.mem_iUnion.2 ⟨i, ?_, by simpa [mul_assoc, inv_mul_eq_one] using hne⟩)
    rw [inv_inv, mul_smul, mul_smul, hv, inv_smul_smul]
  · intro u p q hp hq hnpq
    obtain ⟨k, i, p', q', rfl, rfl⟩ := exists_pair hp hq
    have hmem := hav' (k⁻¹ * n * k⁻¹⁻¹) (hN'.conj_mem n hn.2 k⁻¹)
    by_contra hbad
    refine hmem (Set.mem_iUnion.2 ⟨⟨i, p', q'⟩, Set.mem_iUnion.2 ⟨true, ?_, ?_⟩⟩)
    · rw [inv_inv, mul_smul, mul_smul, hnpq, inv_smul_smul]
    · rintro ⟨he, hv⟩
      refine hbad ⟨congrArg (k • ·) he, fun v => ?_⟩
      have h := hv (k⁻¹ • v)
      rw [inv_inv, mul_smul, mul_smul, smul_inv_smul, ← side_smul_eq_iff hstep k] at h
      simpa using h
  · intro u p q hp hq hc
    obtain ⟨k, i, p', q', rfl, rfl⟩ := exists_pair hp hq
    have hmem := hav' (k⁻¹ * n * k⁻¹⁻¹) (hN'.conj_mem n hn.2 k⁻¹)
    by_contra hbad
    refine hmem (Set.mem_iUnion.2 ⟨⟨i, p', q'⟩, Set.mem_iUnion.2 ⟨false, ?_, fun h =>
      hbad (h.smul hstep k)⟩⟩)
    rw [← crosses_smul_iff hstep k, inv_inv, mul_smul, mul_smul, smul_inv_smul]
    exact hc

end CubeComplex.HalfspaceSystem
