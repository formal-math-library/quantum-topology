import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualMaps
import Canon.Lemmas.DerivedGeometry.DGModule.StrictZigzag
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours
import Canon.Lemmas.InfinityCat.Operators.ZigzagIso

/-!
# Finite semifree modules have duals

A semifree module on finitely many generators and its dual module are a dual pair in the
homotopy category of the modules over a semifree algebra.

See more: Lurie, *Higher algebra*, Proposition 7.2.4.4.

## Main results

* `DerivedGeometry.isDualPair_dual`: the dual pair.
* `DerivedGeometry.isDualisable_of_finite`: finite semifree modules are dualisable.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- The exchange of a pair in the homotopy category, with its two equations. -/
theorem swapPairHom_projection (M N : SemifreeModule R.1.obj) :
    (strictToHomotopy R).map (swapPairHom M N) ≫ pairProjection N M 0 = pairProjection M N 1 ∧
      (strictToHomotopy R).map (swapPairHom M N) ≫ pairProjection N M 1 = pairProjection M N 0 :=
  ⟨strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple N M) _ _ _ (0 : Fin 2)),
    strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple N M) _ _ _ (1 : Fin 2))⟩

/-- The projections of a pair make it a tuple of operators. -/
theorem isOperatorTuple_pairProjection (h : IsSymmetricMonoidal (modProj (algebraVertex R)))
    (M N : SemifreeModule R.1.obj) :
    IsOperatorTuple (homotopyIndex (modProj (algebraVertex R))) (pairProjection M N) := fun i =>
  match i with
  | 0 => isStronglyCocartesian_tupleProjection h ![M, N] 0
  | 1 => isStronglyCocartesian_tupleProjection h ![M, N] 1

/-- The unit map is a universal arrow. -/
theorem isStronglyCocartesian_unitOperator (h : IsSymmetricMonoidal (modProj (algebraVertex R))) :
    (homotopyIndex (modProj (algebraVertex R))).IsStronglyCocartesian (FinPtd.fold.{u + 1} 0)
      ((strictToHomotopy R).map (unitOperator R)) := by
  refine isStronglyCocartesian_strictToHomotopy R h (unitOperator R)
    (fun j => unitGensEquiv _ _) (fun j i => DGModule.Homog.ext ?_ ?_) rfl rfl HEq.rfl
  · change ∑ a ∈ fibre (unitOperator R).1.indexHom j,
      (genTuple (M := (emptyOperators R).obj)
        (unitGensEquiv _ (fibre (unitOperator R).1.indexHom j) i) a).degree = (0 : ℤ)
    exact Finset.sum_eq_zero fun a _ => (show Fin 0 from a).elim0
  · exact congrArg (fun p : PUnit.{u + 1} => ((SemifreeModule.unit R.1.obj).gen p).val)
      (Subsingleton.elim PUnit.unit i)

/-- The universal bilinear map is a universal arrow. -/
theorem isStronglyCocartesian_pairMul (h : IsSymmetricMonoidal (modProj (algebraVertex R)))
    (M N : SemifreeModule R.1.obj) :
    (homotopyIndex (modProj (algebraVertex R))).IsStronglyCocartesian (FinPtd.fold.{u + 1} 2)
      ((strictToHomotopy R).map (pairMul M N)) := by
  obtain ⟨b, hb⟩ := exists_pairMul_gensEquiv M N
  exact isStronglyCocartesian_strictToHomotopy R h _ b hb rfl rfl HEq.rfl

/-- **A finite semifree module and its dual are a dual pair.** -/
theorem isDualPair_dual (h : IsSymmetricMonoidal (modProj (algebraVertex R)))
    (M : SemifreeModule R.1.obj) [Fintype M.basis] :
    IsDualPair (homotopyIndex (modProj (algebraVertex R)))
      ((strictToHomotopy R).obj (oneOperators R M))
      ((strictToHomotopy R).obj (oneOperators R M.dual)) := by
  classical
  let N := M.dual
  let : Fintype N.basis := ‹Fintype M.basis›
  let : DecidableEq N.basis := Classical.decEq _
  obtain ⟨η, hηI, hη⟩ := exists_coevaluationHom M
  obtain ⟨ε, hεI, hε⟩ := exists_evaluationHom M
  obtain ⟨τ, hτI, hτ, hτv⟩ := exists_braidingHom M N
  obtain ⟨τ', hτ'I, hτ', -⟩ := exists_braidingHom N M
  let Φ := strictToHomotopy R
  let sgn : M.basis → ℤ := fun i => ((M.degree i * -M.degree i).negOnePow : ℤ)
  refine ⟨rfl, rfl, Φ.obj (emptyOperators R), Φ.obj (oneOperators R (SemifreeModule.unit R.1.obj)),
    Φ.obj (pairTuple N M), Φ.map (unitOperator R), pairProjection N M, Φ.map ε,
    Φ.obj (oneOperators R (pairTensor M N)), Φ.obj (pairTuple M N), pairProjection M N,
    Φ.map (pairMul M N), Φ.map η, Φ.map (swapPairHom M N), Φ.map (swapPairHom N M),
    ⟨isOperatorTuple_pairProjection h M N, isOperatorTuple_pairProjection h N M⟩,
    isStronglyCocartesian_unitOperator h, isStronglyCocartesian_pairMul h M N,
    isHomLift_strictToHomotopy R η rfl rfl (heq_of_eq hηI),
    isHomLift_strictToHomotopy R ε rfl rfl (heq_of_eq hεI),
    ⟨isHomLift_strictToHomotopy R (swapPairHom M N) rfl rfl HEq.rfl,
      swapPairHom_projection M N⟩,
    ⟨isHomLift_strictToHomotopy R (swapPairHom N M) rfl rfl HEq.rfl,
      swapPairHom_projection N M⟩, ?_, ?_⟩
  · refine isZigzag_strict (M := M) (N := N) (Equiv.refl M.basis) (fun _ => rfl) (fun _ => 1) (fun _ => 1) η ε h
      (fun _ => one_mul 1) hηI (fun x => (hη x).trans ?_) hεI fun i m => (hε i m).trans ?_
    · exact Finset.sum_congr rfl fun m _ => (one_smul ℤ _).symm
    · split
      · exact (one_smul ℤ _).symm
      · rfl
  · have hid : τ ≫ τ' = 𝟙 _ := braidingHom_comp_eq_id hτI hτ'I hτ hτ'
    have hid' : τ' ≫ τ = 𝟙 _ := braidingHom_comp_eq_id hτ'I hτI hτ' hτ
    have : IsIso (Φ.map τ') := ⟨Φ.map τ,
      ⟨(strictToHomotopy_map_eq hid').trans (Φ.map_id _),
        (strictToHomotopy_map_eq hid).trans (Φ.map_id _)⟩⟩
    have : (homotopyIndex (modProj (algebraVertex R))).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1))
        (Φ.map τ') :=
      isHomLift_strictToHomotopy R τ' rfl rfl (heq_of_eq hτ'I)
    have e₁ : Φ.map (swapPairHom N M) ≫ Φ.map (pairMul M N) =
        Φ.map (pairMul N M) ≫ Φ.map τ' :=
      (strictToHomotopy_map_eq hτ'.symm).trans (Φ.map_comp _ _)
    have e₂ : Φ.map η = Φ.map (η ≫ τ) ≫ Φ.map τ' := by
      rw [← Φ.map_comp, Category.assoc, hid, Category.comp_id]
    rw [e₁, e₂, ← Φ.map_comp (swapPairHom M N) ε]
    refine InfinityCat.IsZigzag.comp_iso ?_ (Φ.map τ')
    refine isZigzag_strict (M := N) (N := M) (Equiv.refl M.basis)
      (fun i => (neg_neg (M.degree i)).symm) sgn sgn (η ≫ τ) (swapPairHom M N ≫ ε) h
      (fun i => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]) ?_ (fun x => ?_) ?_
      fun i m => ?_
    · refine (congrArg₂ (fun (α : FinPtd.of.{u} 0 ⟶ FinPtd.of 1)
        (β : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) => α ≫ β) hηI hτI).trans ?_
      exact Category.comp_id _
    · let T := pairTensor M N
      have hmem : ∀ m, (T.gen (pairGens M N m m Finset.univ)).val ∈ T.toDGModule.deg 0 := fun m =>
        ((pairTensor_degree M N m m).trans (add_neg_cancel (M.degree m))) ▸
          (T.gen (pairGens M N m m Finset.univ)).mem
      let y : ∀ _ : Fin 1, T.toDGModule.Homog := fun _ =>
        ⟨0, ∑ m, (T.gen (pairGens M N m m Finset.univ)).val, sum_mem fun m _ => hmem m⟩
      refine (comp_maps_eq_of_not_crosses η τ (0 : Fin 1)
        (fun a : Fin 0 => a.elim0) x y fun (q : Fin 1) _ => ?_).trans ?_
      · obtain rfl : q = 0 := Fin.fin_one_eq_zero q
        exact ⟨hη x, Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0⟩
      · have hS : (0 : Fin 1) ∈ fibre τ.1.indexHom (0 : Fin 1) := by
          rw [hτI]
          exact (show (0 : Fin 1) ∈ fibre (𝟙 (FinPtd.of.{u} 1)) (0 : Fin 1) by decide)
        have hy : DGModule.slot y (0 : Fin 1)
            ⟨0, ∑ m, (T.gen (pairGens M N m m Finset.univ)).val, sum_mem fun m _ => hmem m⟩ = y :=
          Function.update_eq_self (0 : Fin 1) y
        refine ((congrArg _ hy).symm.trans ((τ.1.maps (0 : Fin 1)).map_sum (a := (0 : Fin 1)) hS y
          Finset.univ _ hmem)).trans (Finset.sum_congr rfl fun m _ => hτv _ m m ?_)
        refine (Function.update_self (0 : Fin 1) _ y).trans ?_
        exact DGModule.Homog.ext ((pairTensor_degree M N m m).trans
          (add_neg_cancel (M.degree m))).symm rfl
    · change (swapPairHom M N).1.indexHom ≫ ε.1.indexHom = _
      rw [hεI]
      funext x
      fin_cases x <;> rfl
    · have hz := genTuple_pairGens M N i m (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
      refine (swapPairHom_comp_apply M N ε hεI _ i m hz.1 hz.2).trans ?_
      refine (congrArg (((M.degree i * N.degree m).negOnePow : ℤ) • ·) (hε m i)).trans ?_
      by_cases him : i = m
      · subst him
        exact (congrArg _ (if_pos rfl)).trans (if_pos rfl).symm
      · exact ((congrArg _ (if_neg (Ne.symm him))).trans (zsmul_zero _)).trans (if_neg him).symm

/-- **Finite semifree modules are dualisable.** -/
theorem isDualisable_of_finite (M : SemifreeModule R.1.obj) [Finite M.basis] :
    IsDualisable (modProj (algebraVertex R)) (moduleObject R M) := by
  let : Fintype M.basis := Fintype.ofFinite _
  refine ⟨moduleObject R M.dual, ?_⟩
  rw [moduleObject_val, moduleObject_val]
  exact isDualPair_dual (isSymmetricMonoidal_modProj R) M

end DerivedGeometry
