import Canon.Coxeter.TitsConjecture.Statements
import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.TitsConjecture.Faithfulness
import Canon.Lemmas.Coxeter.TitsConjecture.Folding
import Mathlib.SetTheory.Cardinal.Order

/-!
# Tits' conjecture: the squares of the Artin generators

The proofs of the two forms of the theorem of Crisp and Paris. The Artin group of a finite
Coxeter matrix is sent to automorphisms of a free group by folding a small type graph onto it:
a generator goes to the product of the twists at the vertices above it. For each vertex a pendant
vertex is added, whose loop is moved by exactly one twist. The composite with the squaring map of
the right-angled Artin group is faithful, so the squaring map is injective.
-/

namespace CoxeterMatrix

/-- The homomorphism from the right-angled Artin group of the commutation graph that sends each
generator to the square of the Artin generator exists and is unique. -/
theorem existsUnique_squaringHom {S : Type*} (M : CoxeterMatrix S) :
    ∃! φ : M.commutationGraph.RightAngledArtinGroup →* M.BraidGroup,
      ∀ s, φ (M.commutationGraph.artinGenerator s) = M.braidGenerator s ^ 2 := by
  have h : ∀ r ∈ M.commutationGraph.edgeCommutators,
      FreeGroup.lift (fun s => M.braidGenerator s ^ 2) r = 1 := by
    rintro r ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [((M.braidGenerator_commute huv).pow_pow 2 2).eq, mul_inv_cancel_right, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup h, fun s => PresentedGroup.toGroup.of h,
    fun ψ hψ => PresentedGroup.ext fun s => (hψ s).trans (PresentedGroup.toGroup.of h).symm⟩

/-- A homomorphism on the right-angled Artin group of the commutation graph that takes the squares
of the Artin generators as values on the generators is injective. -/
theorem injective_of_apply_eq_sq {S : Type*} [Finite S] (M : CoxeterMatrix S)
    (f : M.commutationGraph.RightAngledArtinGroup →* M.BraidGroup)
    (hf : ∀ s, f (M.commutationGraph.artinGenerator s) = M.braidGenerator s ^ 2) :
    Function.Injective f := by
  classical
  obtain ⟨N, hN0, hN⟩ := M.exists_foldWidth_dvd
  let W := (S × Fin N) × Bool
  let G : SimpleGraph W :=
    { Adj := fun p q => (p.2 = false ∧ q.2 = false ∧ (M.foldGraph N).Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ p.2 ≠ q.2)
      symm := ⟨fun p q h => h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩)
        fun h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun p h => h.elim (fun h => (M.foldGraph N).irrefl h.2.2) fun h => h.2 rfl⟩ }
  let : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let σ : S × Fin N → MulAut (FreeGroup (W ⊕ W × W)) := fun v => Tits.twist G (v, false) 1
  have hrel : M.BraidRelationsHold fun s => (List.ofFn fun i => σ (s, i)).prod :=
    M.braidRelationsHold_foldProd σ hN
      (fun u v h => Tits.twist_commute G (by
        rintro (⟨-, -, h'⟩ | ⟨-, h'⟩)
        exacts [h h', h' rfl]))
      (fun u v h => Tits.twist_braid G (Or.inl ⟨rfl, rfl, h⟩))
  let ρ := BraidGroup.lift (M := M) _ hrel
  let L : S → List W := fun s => List.ofFn fun i : Fin N => ((s, i), false)
  have hL : ∀ s v, v ∈ L s → ∃ i, ((s, i), false) = v := fun s v h => List.mem_ofFn.1 h
  have hgen : Subgroup.closure (Set.range M.commutationGraph.artinGenerator) = ⊤ :=
    PresentedGroup.closure_range_of _
  refine Function.Injective.of_comp (f := ρ) ?_
  rw [← MonoidHom.coe_comp]
  refine Tits.injective_of_folding G M L M.commutationGraph.artinGenerator
    hgen (fun s t h => ?_)
    (fun s => List.nodup_ofFn.2 fun i j h => congrArg (fun p : W => p.1.2) h) (fun s => ?_)
    ?_ ?_ ?_ _ (fun s => ?_)
  · have e := PresentedGroup.one_of_mem (rels := M.commutationGraph.edgeCommutators)
      (show FreeGroup.of s * FreeGroup.of t * (FreeGroup.of s)⁻¹ * (FreeGroup.of t)⁻¹ ∈
        M.commutationGraph.edgeCommutators from ⟨s, t, h, rfl⟩)
    simp only [map_mul, map_inv] at e
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)
  · refine List.pairwise_of_forall_mem_list fun u hu v hv => ?_
    obtain ⟨i, rfl⟩ := hL s u hu
    obtain ⟨j, rfl⟩ := hL s v hv
    rintro (⟨-, -, h'⟩ | ⟨-, h'⟩)
    exacts [h'.1 rfl, h' rfl]
  · intro s t v hs ht
    obtain ⟨i, rfl⟩ := hL s v hs
    obtain ⟨j, hj⟩ := hL t _ ht
    simp only [Prod.mk.injEq] at hj
    exact hj.1.1.symm
  · intro s t hst h2 v hv
    obtain ⟨i, rfl⟩ := hL s v hv
    obtain ⟨j, hj⟩ := M.foldGraph_exists_adj hst h2 (hN s t hst h2) i
    exact ⟨((t, j), false), List.mem_ofFn.2 ⟨j, rfl⟩, Or.inl ⟨rfl, rfl, hj⟩⟩
  · intro s
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
    refine ⟨((s, 0), false), List.ofFn fun i : Fin k => ((s, i.succ), false), ((s, 0), true),
      List.ofFn_succ .., Or.inr ⟨rfl, by simp⟩, fun u hu => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    rintro (⟨h', -, -⟩ | ⟨h', -⟩)
    · exact Bool.false_ne_true h'.symm
    · exact Fin.succ_ne_zero i (congrArg Prod.snd h').symm
  · change ρ (f (M.commutationGraph.artinGenerator s)) = _
    have hs : ρ (M.braidGenerator s) = ((L s).map fun v => Tits.twist G v 1).prod := by
      rw [List.map_ofFn]
      exact BraidGroup.lift_braidGenerator _ hrel s
    rw [hf, map_pow, hs]
    rfl

/-- The squaring homomorphism identifies the right-angled Artin group of the commutation graph
with the subgroup of the Artin group generated by the squares of the generators. -/
theorem exists_mulEquiv_closure_squares {S : Type*} [Finite S] (M : CoxeterMatrix S) :
    ∃ e : M.commutationGraph.RightAngledArtinGroup ≃*
        Subgroup.closure (Set.range fun s => M.braidGenerator s ^ 2),
      ∀ s, (e (M.commutationGraph.artinGenerator s) : M.BraidGroup) =
        M.braidGenerator s ^ 2 := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_squaringHom M
  have hgen : Subgroup.closure (Set.range M.commutationGraph.artinGenerator) = ⊤ :=
    PresentedGroup.closure_range_of _
  have hrange : φ.range = Subgroup.closure (Set.range fun s => M.braidGenerator s ^ 2) := by
    rw [MonoidHom.range_eq_map, ← hgen, MonoidHom.map_closure, ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext hφ))
  exact ⟨(MonoidHom.ofInjective (injective_of_apply_eq_sq M φ hφ)).trans
    (MulEquiv.subgroupCongr hrange), hφ⟩

/-- Tits' conjecture for every Artin group on a finite set of generators.

Route: Crisp and Paris's proof, with departures; P1 to P13 are the labels of their propositions in
the source. Their action through Dehn twists on a surface (P1 to P3) is replaced by twist formulas
on a free group (`CoxeterMatrix.Tits.twist_commute`, `CoxeterMatrix.Tits.twist_braid`). P4 and P5
are `CoxeterMatrix.Tits.isTwistLike_twist` and `CrispParis.hasSquare_of_hasSquare_apply`; P6 and P7
are `TitsConjecture.exists_leading_of_square` and `TitsConjecture.injective_of_squares`, on
expressions of minimal length in place of their lemma on reduced expressions. P10, the lemma of
Brieskorn and Saito, is `Garside.Perm.alternatingWord_prod_parityLayer`; the homomorphism P11 is
`CoxeterMatrix.braidRelationsHold_foldProd`, with infinite entries read as 3; P12 and P13 are
merged in `CoxeterMatrix.Tits.injective_of_folding`, which needs no split into connected
components. -/
theorem tits_conjecture_proved {S : Type*} [Finite S] (M : CoxeterMatrix S) :
    (∃! φ : M.commutationGraph.RightAngledArtinGroup →* M.BraidGroup,
        ∀ s, φ (M.commutationGraph.artinGenerator s) = M.braidGenerator s ^ 2) ∧
      (∀ φ : M.commutationGraph.RightAngledArtinGroup →* M.BraidGroup,
        (∀ s, φ (M.commutationGraph.artinGenerator s) = M.braidGenerator s ^ 2) →
          Function.Injective φ) ∧
      ∃ e : M.commutationGraph.RightAngledArtinGroup ≃*
          Subgroup.closure (Set.range fun s => M.braidGenerator s ^ 2),
        ∀ s, (e (M.commutationGraph.artinGenerator s) : M.BraidGroup) =
          M.braidGenerator s ^ 2 :=
  ⟨existsUnique_squaringHom M, fun φ hφ => injective_of_apply_eq_sq M φ hφ,
    exists_mulEquiv_closure_squares M⟩

/-- The subgroup generated by the squares of the Artin generators is the right-angled Artin
group of the commutation graph.

Route: Crisp and Paris's proof, with departures; P1 to P13 are the labels of their propositions in
the source. Their action through Dehn twists on a surface (P1 to P3) is replaced by twist formulas
on a free group (`CoxeterMatrix.Tits.twist_commute`, `CoxeterMatrix.Tits.twist_braid`). P4 and P5
are `CoxeterMatrix.Tits.isTwistLike_twist` and `CrispParis.hasSquare_of_hasSquare_apply`; P6 and P7
are `TitsConjecture.exists_leading_of_square` and `TitsConjecture.injective_of_squares`, on
expressions of minimal length in place of their lemma on reduced expressions. P10, the lemma of
Brieskorn and Saito, is `Garside.Perm.alternatingWord_prod_parityLayer`; the homomorphism P11 is
`CoxeterMatrix.braidRelationsHold_foldProd`, with infinite entries read as 3; P12 and P13 are
merged in `CoxeterMatrix.Tits.injective_of_folding`, which needs no split into connected
components. That the squares satisfy the commutations is `CoxeterMatrix.existsUnique_squaringHom`,
that they satisfy no others is `CoxeterMatrix.injective_of_apply_eq_sq`, and the subgroup they
generate is identified by `CoxeterMatrix.exists_mulEquiv_closure_squares`. -/
theorem subgroup_squares_equiv_rightAngledArtinGroup_proved {n : ℕ} (_hn : 1 ≤ n)
    (M : CoxeterMatrix (Fin n)) :
    (∃ φ : M.commutationGraph.RightAngledArtinGroup →* M.BraidGroup,
        (∀ i, φ (M.commutationGraph.artinGenerator i) = M.braidGenerator i ^ 2) ∧
          Function.Injective φ) ∧
      ∃ e : M.commutationGraph.RightAngledArtinGroup ≃*
          Subgroup.closure (Set.range fun i => M.braidGenerator i ^ 2),
        ∀ i, (e (M.commutationGraph.artinGenerator i) : M.BraidGroup) =
          M.braidGenerator i ^ 2 := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_squaringHom M
  exact ⟨⟨φ, hφ, injective_of_apply_eq_sq M φ hφ⟩, exists_mulEquiv_closure_squares M⟩

end CoxeterMatrix
