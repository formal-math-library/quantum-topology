import Canon.AlgebraicTopology.Operad.Bimodule
import Canon.AlgebraicTopology.Operad.Bimodule.Sanity

open CategoryTheory SigmaObject SigmaObject.CompMonoid.Sanity UnreducedOperad.Sanity
open scoped BigOperators

namespace HT.Witnesses.AlgebraicTopology.Operad.Bimodule

/-- A point in arity `0`, empty in every other arity (`Com ∘ ∅ ∘ Com`). -/
def pointZero : SigmaObject.{0} where
  obj n := {_x : PUnit.{1} // n = 0}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (pointZero.obj n) :=
  inferInstanceAs (DiscreteTopology {_x : PUnit.{1} // n = 0})

instance (n : ℕ) : Subsingleton (pointZero.obj n) :=
  inferInstanceAs (Subsingleton {_x : PUnit.{1} // n = 0})

theorem sum_eq_zero_of_eq_zero {k : ℕ} (js : Fin k → ℕ) (hk : k = 0) : ∑ i, js i = 0 := by
  subst hk
  simp

/-- `ℕ` (discrete) in arity `0`, empty in every other arity. -/
def natZero : SigmaObject.{0} where
  obj n := {_m : ℕ // n = 0}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (natZero.obj n) :=
  inferInstanceAs (DiscreteTopology {_m : ℕ // n = 0})

/-- The left `Com`-action on `natZero`: `[∗; m₁, …, mₖ] ↦ m₁ + ⋯ + mₖ`. -/
def natLeft : comSeq.composition natZero ⟶ natZero where
  app n := ⟨Quot.lift (fun a ↦ (⟨∑ i, (a.2.2 i).1, (Fin.equiv_iff_eq.mp ⟨a.1.2⟩).symm.trans
      (Finset.sum_eq_zero fun i _ ↦ (a.2.2 i).2)⟩ : natZero.obj n)) (by
      rintro ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ ⟨e, ⟨σ, τ, -, -, hd⟩, -⟩
      refine Subtype.ext ?_
      change ∑ i, (d i).1 = ∑ i, (d' i).1
      rw [← Equiv.sum_comp σ (fun i ↦ (d i).1)]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg Subtype.val (hd i)),
    continuous_quot_lift _ (continuous_sigma fun _ ↦ continuous_of_discreteTopology)⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- The right `Com`-action on `natZero`: `[m; ] ↦ m` (only `k = 0` occurs). -/
def natRight : natZero.composition comSeq ⟶ natZero where
  app n := ⟨Quot.lift (fun a ↦ (⟨a.2.1.1, (Fin.equiv_iff_eq.mp ⟨a.1.2⟩).symm.trans
      (sum_eq_zero_of_eq_zero _ a.2.1.2)⟩ : natZero.obj n)) (by
      rintro _ _ ⟨e, ⟨σ, τ, -, hc, -⟩, -⟩
      exact Subtype.ext ((congrArg Subtype.val hc : _) :)),
    continuous_quot_lift _ (continuous_sigma fun _ ↦ continuous_of_discreteTopology)⟩
  map_relabel _ x := by induction x using Quot.ind; rfl

/-- `ℕ` in arity `0` as a `Com`-bimodule. -/
def natBimodule : CompMonoid.Bimodule comMonoid natZero where
  left := natLeft
  right := natRight
  left_one m := Subtype.ext (by
    change ∑ _i : Fin 1, m.1 = m.1
    simp)
  right_one _ := Subtype.ext rfl
  left_assoc js ls _ _ e := Subtype.ext (by
    change ∑ m, (e m).1 = ∑ i, ∑ l, (e (finSigmaFinEquiv ⟨i, l⟩)).1
    exact sum_finSigmaFinEquiv js fun m ↦ (e m).1)
  right_assoc _ _ _ _ _ := Subtype.ext rfl
  left_right _ _ _ _ _ := Subtype.ext rfl

/-- The generator `ι : pointZero → natZero`, `∗ ↦ 1`. -/
def natGen : pointZero ⟶ natZero :=
  ⟨fun _ ↦ ⟨fun x ↦ ⟨1, x.2⟩, continuous_of_discreteTopology⟩, fun _ _ ↦ rfl⟩

instance pointComp_subsingleton (j : ℕ) :
    Subsingleton ((pointZero.composition comSeq).obj j) := by
  refine ⟨fun z z' ↦ ?_⟩
  induction z using Quot.ind with | mk z => ?_
  induction z' using Quot.ind with | mk z' => ?_
  obtain ⟨⟨⟨k, js⟩, ρ⟩, ⟨⟨⟩, hk⟩, a⟩ := z
  obtain ⟨⟨⟨k', js'⟩, ρ'⟩, ⟨⟨⟩, hk'⟩, a'⟩ := z'
  change k = 0 at hk
  change k' = 0 at hk'
  subst hk hk'
  refine Quot.sound ⟨ρ'.trans ρ.symm, ⟨Equiv.refl _, fun i ↦ i.elim0, ?_,
    Subsingleton.elim _ _, fun i ↦ i.elim0⟩, ?_⟩
  · exact Equiv.ext fun x ↦ absurd x.2 (by simp)
  · exact Equiv.ext fun x ↦ by simp

theorem pointComp_arity {j : ℕ} (w : (pointZero.composition comSeq).obj j) : j = 0 :=
  Quot.ind (β := fun _ ↦ j = 0) (fun a ↦ (Fin.equiv_iff_eq.mp ⟨a.1.2⟩).symm.trans
    (sum_eq_zero_of_eq_zero _ a.2.1.2)) w

/-- The comparison `Com ∘ (K ∘ Com) → natZero`, `[∗; [k₁; ∗], …, [kₘ; ∗]] ↦ m`. -/
abbrev natComparison (n : ℕ) :=
  (compositionMap (𝟙 comSeq) (compositionMap natGen (𝟙 comSeq) ≫ natBimodule.right) ≫
    natBimodule.left).app n

theorem natComparison_mk {n k : ℕ} (js : Fin k → ℕ) (ρ : Fin (∑ i, js i) ≃ Fin n)
    (c : comSeq.obj k) (d : ∀ i, (pointZero.composition comSeq).obj (js i)) :
    (natComparison n (compositionMk js c d ρ)).1 = k := by
  have h1 : ∀ j (w : (pointZero.composition comSeq).obj j),
      ((compositionMap natGen (𝟙 comSeq) ≫ natBimodule.right).app j w).1 = 1 := fun j w ↦
    Quot.ind (β := fun w ↦ ((compositionMap natGen (𝟙 comSeq) ≫ natBimodule.right).app j w).1
      = 1) (fun _ ↦ rfl) w
  change ∑ i, ((compositionMap natGen (𝟙 comSeq) ≫ natBimodule.right).app _ (d i)).1 = k
  simp [h1]

/-- The free `Com`-bimodule on one generator in arity `0`: `ℕ` in arity `0` (the free
commutative monoid on one generator), `ι(∗) = 1` (Rezk §23.2, example 2, `K` a point in
arity `0`). -/
def natFree : CompMonoid.FreeBimodule comMonoid pointZero where
  M := natZero
  bimod := natBimodule
  ι := natGen
  isHomeomorph n := ⟨ContinuousMap.continuous _, fun _ _ ↦ isOpen_discrete _, by
    refine ⟨fun z z' h ↦ ?_, fun y ↦ ?_⟩
    · induction z using Quot.ind with | mk z => ?_
      induction z' using Quot.ind with | mk z' => ?_
      obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := z
      obtain ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ := z'
      have hk : k = k' := (natComparison_mk js ρ c d).symm.trans
        ((congrArg Subtype.val h).trans (natComparison_mk js' ρ' c' d'))
      subst hk
      have hjs : ∀ i, js i = 0 := fun i ↦ pointComp_arity (d i)
      have hjs' : ∀ i, js' i = 0 := fun i ↦ pointComp_arity (d' i)
      refine Quot.sound ⟨ρ'.trans ρ.symm, ⟨Equiv.refl _,
        fun i ↦ finCongr ((hjs' i).trans (hjs i).symm), ?_, rfl,
        fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      · exact Equiv.ext fun x ↦ absurd x.2 (by simp [hjs'])
      · exact Equiv.ext fun x ↦ by simp
    · obtain ⟨m, rfl⟩ := y
      let pt : (pointZero.composition comSeq).obj 0 :=
        compositionMk (fun i : Fin 0 ↦ i.elim0) ⟨⟨⟩, rfl⟩ (fun i ↦ i.elim0) (finCongr (by simp))
      exact ⟨compositionMk (fun _ : Fin m ↦ 0) PUnit.unit (fun _ ↦ pt) (finCongr (by simp)),
        Subtype.ext (natComparison_mk _ _ _ _)⟩⟩

end HT.Witnesses.AlgebraicTopology.Operad.Bimodule
