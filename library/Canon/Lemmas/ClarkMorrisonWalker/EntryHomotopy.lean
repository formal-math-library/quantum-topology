/-
The entries of composites and of null homotopic maps of disoriented complexes.
-/
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.ClarkMorrisonWalker.SpreadMatrix
import Mathlib.Algebra.Homology.Homotopy

/-!
# Entries of chain maps of disoriented complexes

The entries of identities and composites of chain maps between the complexes of diagrams, and the
chain map homotopic to the identity that a family of maps lowering the height by one gives.

## Main results

* `ClarkMorrisonWalker.chainEntry_comp_eq_sum`: the entries of a composite;
* `ClarkMorrisonWalker.exists_hom_homotopic_id`: the identity less a null homotopic map.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Diagram.PD

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}

/-- An entry of a chain map between states of one height is an entry of its component there. -/
theorem chainEntry_eq_f (φ : recordComplex R ω X ⟶ recordComplex R ω Y) {r : ℤ}
    (s : X.toCode.1.StateLayer X.toCode.2 r) (t : Y.toCode.1.StateLayer Y.toCode.2 r) :
    chainEntry φ s.1 t.1 = φ.f r s t := by
  obtain ⟨a, rfl⟩ := s
  exact dif_pos t.2

/-- Between states of different heights an entry is zero. -/
theorem chainEntry_eq_zero (φ : recordComplex R ω X ⟶ recordComplex R ω Y) {a b}
    (h : ¬ Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a) :
    chainEntry φ a b = 0 :=
  dif_neg h

/-- The entries of a composite are the sums of the composites of entries. -/
theorem chainEntry_comp_eq_sum (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (ψ : recordComplex R ω Y ⟶ recordComplex R ω Z) (a : Fin X.numCrossings → Bool)
    (c : Fin Z.numCrossings → Bool) :
    chainEntry (φ ≫ ψ) a c = ∑ b, chainEntry φ a b ≫ chainEntry ψ b c := by
  by_cases h : Z.toCode.1.stateHeight Z.toCode.2 c = X.toCode.1.stateHeight X.toCode.2 a
  · let s : X.toCode.1.StateLayer X.toCode.2 _ := ⟨a, rfl⟩
    let t : Z.toCode.1.StateLayer Z.toCode.2 _ := ⟨c, h⟩
    refine (chainEntry_eq_f (φ ≫ ψ) s t).trans ?_
    refine (congrFun (congrFun (HomologicalComplex.comp_f φ ψ _) s) t).trans
      ((Mat_.comp_apply _ _ _ _).trans ?_)
    refine Eq.trans (Finset.sum_congr rfl fun u _ =>
      congrArg₂ (· ≫ ·) (chainEntry_eq_f φ s u).symm (chainEntry_eq_f ψ u t).symm) ?_
    exact sum_layer (P := fun b => Y.toCode.1.stateHeight Y.toCode.2 b =
        X.toCode.1.stateHeight X.toCode.2 a) (fun b => chainEntry φ a b ≫ chainEntry ψ b c)
      fun b hb => (congrArg (· ≫ _) (chainEntry_eq_zero φ hb)).trans Limits.zero_comp
  · refine (chainEntry_eq_zero _ h).trans (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a
    · exact (congrArg (_ ≫ ·) (chainEntry_eq_zero ψ fun e => h (e.trans hb))).trans
        Limits.comp_zero
    · exact (congrArg (· ≫ _) (chainEntry_eq_zero φ hb)).trans Limits.zero_comp

/-- The entry of the identity at a state is the identity. -/
theorem chainEntry_id_self (a : Fin X.numCrossings → Bool) :
    chainEntry (𝟙 (recordComplex R ω X)) a a = 𝟙 _ :=
  (chainEntry_eq_f _ (⟨a, rfl⟩ : X.toCode.1.StateLayer X.toCode.2 _) ⟨a, rfl⟩).trans
    ((congrFun (congrFun (HomologicalComplex.id_f _ _) _) _).trans (Mat_.id_apply_self _ _))

/-- The entry of the identity between two states is zero. -/
theorem chainEntry_id_of_ne {a b : Fin X.numCrossings → Bool} (h : a ≠ b) :
    chainEntry (𝟙 (recordComplex R ω X)) a b = 0 := by
  by_cases hr : X.toCode.1.stateHeight X.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a
  · exact (chainEntry_eq_f _ (⟨a, rfl⟩ : X.toCode.1.StateLayer X.toCode.2 _) ⟨b, hr⟩).trans
      ((congrFun (congrFun (HomologicalComplex.id_f _ _) _) _).trans
        (Mat_.id_apply_of_ne _ _ _ fun e => h (congrArg Subtype.val e)))
  · exact chainEntry_eq_zero _ hr

/-- **A family that lowers the height by one gives a chain map homotopic to the identity**, with
the entries of the identity less the two composites with the differential. -/
theorem exists_hom_homotopic_id
    (H : ∀ a b, stateObject R ω X a ⟶ stateObject R ω X b)
    (hH : ∀ a b, X.toCode.1.stateHeight X.toCode.2 b + 1 ≠ X.toCode.1.stateHeight X.toCode.2 a →
      H a b = 0) :
    ∃ ρ : recordComplex R ω X ⟶ recordComplex R ω X, Nonempty (Homotopy ρ (𝟙 _)) ∧
      ∀ a b, chainEntry ρ a b = chainEntry (𝟙 (recordComplex R ω X)) a b -
        (∑ t, X.toCode.1.edgeMap X.toCode.2 R ω a t ≫ H t b +
          ∑ t, H a t ≫ X.toCode.1.edgeMap X.toCode.2 R ω t b) := by
  let K : ∀ i j, (ComplexShape.up ℤ).Rel j i →
      ((recordComplex R ω X).X i ⟶ (recordComplex R ω X).X j) := fun i j _ s t => H s.1 t.1
  refine ⟨𝟙 _ - Homotopy.nullHomotopicMap' K,
    ⟨(Homotopy.equivSubZero.symm
      ((Homotopy.ofEq (sub_sub_cancel _ _)).trans (Homotopy.nullHomotopy' K))).symm⟩,
    fun a b => ?_⟩
  by_cases h : X.toCode.1.stateHeight X.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a
  · obtain ⟨j, hj⟩ : ∃ j, X.toCode.1.stateHeight X.toCode.2 a = j + 1 :=
      ⟨_, (sub_add_cancel _ 1).symm⟩
    let s : X.toCode.1.StateLayer X.toCode.2 (j + 1) := ⟨a, hj⟩
    let t : X.toCode.1.StateLayer X.toCode.2 (j + 1) := ⟨b, h.trans hj⟩
    refine (chainEntry_eq_f _ s t).trans ?_
    rw [HomologicalComplex.sub_f_apply]
    change (𝟙 (recordComplex R ω X) : _ ⟶ _).f (j + 1) s t -
      (Homotopy.nullHomotopicMap' K).f (j + 1) s t = _
    refine congrArg₂ (· - ·) (chainEntry_eq_f (R := R) (ω := ω) _ s t).symm ?_
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel j (j + 1) by simp)
      (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) by simp)]
    change ((recordComplex R ω X).d (j + 1) (j + 1 + 1) ≫ K (j + 1 + 1) (j + 1) rfl) s t +
      (K (j + 1) j rfl ≫ (recordComplex R ω X).d j (j + 1)) s t = _
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrFun (congrFun (congrArg (· ≫ K (j + 1 + 1) (j + 1) rfl) (CochainComplex.of_d
        (X.toCode.1.cubeObj X.toCode.2 R ω) (X.toCode.1.cubeDifferential X.toCode.2 R ω) (j + 1)))
          s) t).trans ((Mat_.comp_apply _ _ _ _).trans ?_)
      exact sum_layer (P := fun u => X.toCode.1.stateHeight X.toCode.2 u = j + 1 + 1)
        (fun u => X.toCode.1.edgeMap X.toCode.2 R ω a u ≫ H u b) fun u hu =>
          (congrArg (_ ≫ ·) (hH u b fun e => hu (by omega))).trans Limits.comp_zero
    · refine (congrFun (congrFun (congrArg (K (j + 1) j rfl ≫ ·) (CochainComplex.of_d
        (X.toCode.1.cubeObj X.toCode.2 R ω) (X.toCode.1.cubeDifferential X.toCode.2 R ω) j))
          s) t).trans ((Mat_.comp_apply _ _ _ _).trans ?_)
      exact sum_layer (P := fun u => X.toCode.1.stateHeight X.toCode.2 u = j)
        (fun u => H a u ≫ X.toCode.1.edgeMap X.toCode.2 R ω u b) fun u hu =>
          (congrArg (· ≫ _) (hH a u fun e => hu (by omega))).trans Limits.zero_comp
  · have edge : ∀ p q, X.toCode.1.stateHeight X.toCode.2 q ≠
        X.toCode.1.stateHeight X.toCode.2 p + 1 → X.toCode.1.edgeMap X.toCode.2 R ω p q = 0 :=
      fun p q hpq => edgeMap_eq_zero fun ⟨c, hc, e⟩ =>
        hpq (e ▸ X.toCode.1.stateHeight_update X.toCode.2 p c hc)
    rw [chainEntry_eq_zero _ h, chainEntry_eq_zero _ h,
      Finset.sum_eq_zero fun t _ => ?_, Finset.sum_eq_zero fun t _ => ?_, add_zero, sub_zero]
    · by_cases ht : X.toCode.1.stateHeight X.toCode.2 t + 1 = X.toCode.1.stateHeight X.toCode.2 a
      · exact (congrArg (_ ≫ ·) (edge t b (by omega))).trans Limits.comp_zero
      · exact (congrArg (· ≫ _) (hH a t ht)).trans Limits.zero_comp
    · by_cases ht : X.toCode.1.stateHeight X.toCode.2 b + 1 = X.toCode.1.stateHeight X.toCode.2 t
      · exact (congrArg (· ≫ _) (edge a t (by omega))).trans Limits.zero_comp
      · exact (congrArg (_ ≫ ·) (hH t b ht)).trans Limits.comp_zero

end ClarkMorrisonWalker

end
