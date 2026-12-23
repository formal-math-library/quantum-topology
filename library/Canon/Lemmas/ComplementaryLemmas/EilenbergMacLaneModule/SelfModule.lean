import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Basic

/-!
# The Eilenberg–MacLane module of the ring

The Eilenberg–MacLane module of a commutative ring over itself is the discrete ring space regarded
as a module over itself.

## Main results

* `ComplementaryLemmas.EilenbergMacLane.isSelf_eilenbergMacLane`
-/

universe u

open Set EInfinityRingSpace
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

section

variable {D X : Type*} [TopologicalSpace D] [DiscreteTopology D] [AddCommGroup X]
  [TopologicalSpace X] [IsTopologicalAddGroup X]

theorem subsingleton_homotopyGroup_discrete (n : ℕ) (d : D) : Subsingleton (π_ (n + 1) D d) := by
  have h (γ : Ω^ (Fin (n + 1)) D d) (t) : γ t = d :=
    (PreconnectedSpace.constant inferInstance γ.1.continuous).trans (γ.2 0 ⟨0, Or.inl rfl⟩)
  refine ⟨?_⟩
  rintro ⟨γ⟩ ⟨γ'⟩
  exact congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => (h γ t).trans (h γ' t).symm)

/-- The homotopy groups of a topological group do not depend on the base point. -/
theorem subsingleton_homotopyGroup_of_zero {n : ℕ} (h : Subsingleton (π_ n X 0)) (x : X) :
    Subsingleton (π_ n X x) := by
  refine ⟨?_⟩
  rintro ⟨γ⟩ ⟨γ'⟩
  let f (γ : Ω^ (Fin n) X x) : Ω^ (Fin n) X 0 :=
    ⟨⟨fun t => γ t - x, γ.1.continuous.sub continuous_const⟩, fun t ht =>
      sub_eq_zero.2 (γ.2 t ht)⟩
  have h1 : GenLoop.Homotopic (f γ) (f γ') := Quotient.exact (h.elim ⟦f γ⟧ ⟦f γ'⟧)
  have h2 := ContinuousMap.HomotopicRel.comp_continuousMap h1
    ⟨fun y : X => y + x, continuous_add_const x⟩
  have h3 (γ : Ω^ (Fin n) X x) :
      ContinuousMap.comp ⟨fun y : X => y + x, continuous_add_const x⟩ (f γ).1 = γ.1 :=
    ContinuousMap.ext fun t => sub_add_cancel _ _
  rw [h3, h3] at h2
  exact Quotient.sound h2

/-- A map from a discrete space to a topological group without higher homotopy that is bijective on
path components is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_discrete {e : C(D, X)} (h₁ : ∀ a b, Joined (e a) (e b) → a = b)
    (h₂ : ∀ x, ∃ a, Joined (e a) x) (h : ∀ n, Subsingleton (π_ (n + 1) X 0)) :
    e.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun n d => ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact congrArg (Quot.mk _) (h₁ a b (Quotient.exact hab))
  · rintro ⟨x⟩
    obtain ⟨a, ha⟩ := h₂ x
    exact ⟨Quotient.mk _ a, Quotient.sound ha⟩
  · cases n with
    | succ n =>
      have := subsingleton_homotopyGroup_discrete n d
      have := subsingleton_homotopyGroup_of_zero (h n) (e d)
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
    | zero =>
      refine ⟨?_, ?_⟩
      · rintro ⟨γ⟩ ⟨γ'⟩ hγ
        obtain ⟨H⟩ := Quotient.exact hγ
        have h3 := h₁ (γ 0) (γ' 0)
          ⟨⟨⟨fun s => H (s, 0), by fun_prop⟩, H.map_zero_left 0, H.map_one_left 0⟩⟩
        exact congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => by rwa [Subsingleton.elim t 0])
      · rintro ⟨δ⟩
        obtain ⟨a, ⟨p⟩⟩ := h₂ (δ 0)
        exact ⟨⟦⟨.const _ a, fun _ ⟨i, _⟩ => i.elim0⟩⟧, Quotient.sound
          ⟨{ toFun := fun q => p q.1
             continuous_toFun := p.continuous.comp continuous_fst
             map_zero_left := fun _ => p.source
             map_one_left := fun t => p.target.trans (congrArg δ (Subsingleton.elim 0 t))
             prop' := fun _ _ ⟨i, _⟩ => i.elim0 }⟩⟩

end

variable {P : Operad.EInfinityPair.{u}} {k : Type u} [CommRing k]

/-- **The Eilenberg–MacLane module of the ring is the ring as a module over itself.** -/
theorem isSelf_eilenbergMacLane : (eilenbergMacLane P k k).IsSelf := by
  have : DiscreteTopology (ofCommRing P k).carrier := ⟨rfl⟩
  let e : C((ofCommRing P k).carrier, (tower k k).Space 0) :=
    ⟨fun a => elem k k a, continuous_of_discreteTopology⟩
  have he : e.IsWeakHomotopyEquiv := isWeakHomotopyEquiv_of_discrete
    (fun _ _ => eq_of_joined_elem) exists_joined_elem fun n => subsingleton_homotopyGroup (by omega)
  obtain ⟨c⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  refine ⟨e, c, he, ?_, homotopic_of_forall_eq fun q => ?_, fun i => ⟨?_⟩⟩
  · exact (congrArg (elem k k) (Fin.sum_univ_zero Fin.elim0)).trans (map_zero (elem k k))
  · exact ((congrArg (elem k k) (Fin.prod_univ_two (M := k) _)).trans
      (map_smul (elem k k) (show DiscreteNorm k from q.1) (show DiscreteNorm k from q.2))).symm
  · rintro ⟨X⟩ ⟨Y⟩
    have h0 : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact Quotient.sound ((joined_zero h0 X).symm.trans (joined_zero h0 Y))

end ComplementaryLemmas.EilenbergMacLane
