import Canon.Coxeter.TitsConjecture
import Canon.GroupTheory.RightAngledArtinGroup
import Canon.Lemmas.Coxeter.ArtinTits

/-!
# Graph groups and Artin groups

Crisp and Paris attach to a Coxeter graph the group with one generator `T_s` for each vertex and
the relations `T_s T_t = T_t T_s` for `m_{s,t} = 2`. It is the Artin group of the Coxeter graph in
which all other labels are replaced by infinity, and the powers `σ_s ^ m_s` of the generators of the
Artin group of the given graph satisfy its relations. Both are proved here for
`SimpleGraph.artinGenerator`.

## Main results

* `Checks.GraphGroup.exists_mulEquiv_braidGroup`: the graph group as an Artin group.
* `Checks.GraphGroup.exists_hom_pow`: the homomorphism `T_s ↦ σ_s ^ m_s`.
-/

namespace Checks.GraphGroup

open CoxeterMatrix SimpleGraph

section Lift

variable {V : Type*} (G : SimpleGraph V) {H : Type*} [Group H]

/-- Elements that commute along the edges extend to a homomorphism. -/
theorem exists_hom (f : V → H) (hf : ∀ u v, G.Adj u v → Commute (f u) (f v)) :
    ∃ φ : G.RightAngledArtinGroup →* H, ∀ v, φ (G.artinGenerator v) = f v := by
  refine ⟨PresentedGroup.toGroup (f := f) (rels := G.edgeCommutators) ?_,
    fun v => PresentedGroup.toGroup.of _⟩
  rintro r ⟨u, v, huv, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [(hf u v huv).eq, mul_inv_cancel_right, mul_inv_cancel]

variable {G}

/-- The generators at the ends of an edge commute. -/
theorem commute_of_adj {u v : V} (h : G.Adj u v) :
    Commute (G.artinGenerator u) (G.artinGenerator v) := by
  have e := PresentedGroup.one_of_mem (rels := G.edgeCommutators) ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv] at e
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)

end Lift

variable {B : Type*} (M : CoxeterMatrix B)

open scoped Classical in
/-- The Coxeter matrix in which every entry larger than `2` is replaced by infinity. -/
noncomputable def relabel : CoxeterMatrix B where
  M := Matrix.of fun i j => if i = j then 1 else if M i j = 2 then 2 else 0
  isSymm := Matrix.IsSymm.ext fun i j => by simp [M.symmetric j i, eq_comm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]; split_ifs <;> simp

open scoped Classical in
/-- The entries equal to `2` stay where they are. -/
theorem relabel_eq_two_iff {i j : B} : relabel M i j = 2 ↔ M i j = 2 := by
  show (if i = j then 1 else if M i j = 2 then 2 else 0) = 2 ↔ _
  split_ifs with h h' <;> simp_all

open scoped Classical in
/-- Every entry off the diagonal that is not `2` becomes infinity. -/
theorem relabel_eq_zero {i j : B} (h : i ≠ j) (h' : M i j ≠ 2) : relabel M i j = 0 := by
  show (if i = j then 1 else if M i j = 2 then 2 else 0) = 0
  rw [if_neg h, if_neg h']

/-- The graph group is the Artin group of the relabelled Coxeter graph, generator by generator. -/
theorem exists_mulEquiv_braidGroup :
    ∃ e : (commutationGraph M).RightAngledArtinGroup ≃* (relabel M).BraidGroup,
      ∀ s, e ((commutationGraph M).artinGenerator s) = (relabel M).braidGenerator s := by
  obtain ⟨φ, hφ⟩ := exists_hom (commutationGraph M) (relabel M).braidGenerator
    fun u v h => braidGenerator_commute _ ((relabel_eq_two_iff M).2 h)
  let ψ : (relabel M).BraidGroup →* (commutationGraph M).RightAngledArtinGroup :=
    BraidGroup.lift (commutationGraph M).artinGenerator fun i j => by
      by_cases h : i = j
      · rw [h]
      by_cases h' : M i j = 2
      · have h₁ := (relabel_eq_two_iff M).2 h'
        have h₂ := ((relabel M).symmetric j i).trans h₁
        simpa [CoxeterSystem.braidWord, h₁, h₂, CoxeterSystem.alternatingWord] using
          (commute_of_adj (G := commutationGraph M) h').eq
      · have h₁ := relabel_eq_zero M h h'
        have h₂ := ((relabel M).symmetric j i).trans h₁
        simp [CoxeterSystem.braidWord, h₁, h₂, CoxeterSystem.alternatingWord]
  refine ⟨MonoidHom.toMulEquiv φ ψ (PresentedGroup.ext fun s => ?_)
    (BraidGroup.hom_ext fun s => ?_), hφ⟩
  · exact (congrArg ψ (hφ s)).trans (BraidGroup.lift_braidGenerator _ _ s)
  · exact (congrArg φ (BraidGroup.lift_braidGenerator _ _ s)).trans (hφ s)

/-- For integers `m_s` there is exactly one homomorphism from the graph group to the Artin group
that sends each generator to the power `m_s` of the generator of the Artin group. -/
theorem exists_hom_pow (m : B → ℤ) :
    ∃! f : (commutationGraph M).RightAngledArtinGroup →* M.BraidGroup,
      ∀ s, f ((commutationGraph M).artinGenerator s) = M.braidGenerator s ^ m s := by
  obtain ⟨f, hf⟩ := exists_hom (commutationGraph M) (fun s => M.braidGenerator s ^ m s)
    fun u v h => (braidGenerator_commute M h).zpow_zpow _ _
  exact ⟨f, hf, fun g hg => PresentedGroup.ext fun s => (hg s).trans (hf s).symm⟩

end Checks.GraphGroup
