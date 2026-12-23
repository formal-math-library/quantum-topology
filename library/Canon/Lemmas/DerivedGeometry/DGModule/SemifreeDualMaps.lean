import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDual
import Canon.Lemmas.DerivedGeometry.DGModule.StrictPairs

/-!
# Evaluation, coevaluation and braiding of a finite semifree module and its dual

The sum of the pairs of a generator and its dual generator is a cycle of the tensor product, so a
coevaluation; the exchange of two modules induces a map of their tensor products inverse to the
one of the opposite exchange.

## Main results

* `DerivedGeometry.exists_coevaluationHom`, `DerivedGeometry.exists_evaluationHom`.
* `DerivedGeometry.exists_braidingHom`: the braiding, with its value on generators.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A cycle of degree zero is the value of a map out of the empty tuple. -/
theorem exists_nullaryHom {T : SemifreeModule R.1.obj} {z : T.toDGModule.carrier}
    (hz : z ∈ T.toDGModule.deg 0) (hdz : T.toDGModule.d z = 0) :
    ∃ η : emptyOperators R ⟶ oneOperators R T, η.1.indexHom = FinPtd.fold.{u} 0 ∧
      ∀ x, (η.1.maps (0 : Fin 1)).toFun x = z :=
  ⟨⟨⟨𝟙 R.1, FinPtd.fold.{u} 0, fun _ =>
    { toFun := fun _ => z
      mem' := fun x => by
        rw [show ∑ a ∈ _, (x a).degree = (0 : ℤ) from
          Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0]
        exact hz
      congr' := fun _ => rfl
      map_add' := fun {a} => (show Fin 0 from a).elim0
      map_smul' := fun {a} => (show Fin 0 from a).elim0
      d_apply' := fun x => hdz.trans
        (Finset.sum_eq_zero fun (a : Fin 0) _ => a.elim0).symm }⟩, rfl⟩, rfl, fun _ => rfl⟩

/-- The degree of a generator of a tensor product of two modules. -/
theorem pairTensor_degree (M N : SemifreeModule R.1.obj) (i : M.basis) (l : N.basis) :
    (pairTensor M N).degree (pairGens M N i l Finset.univ) = M.degree i + N.degree l := by
  change ∑ c : ↥(Finset.univ : Finset (Fin 2)), ((pairTuple M N).obj c.1).degree
    (pairGens M N i l Finset.univ c) = _
  rw [show (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
    {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩} by decide, Finset.sum_pair (by decide)]
  rfl

variable (M : SemifreeModule R.1.obj) [Fintype M.basis]

/-- The differential of a pair of a generator and a dual generator. -/
theorem d_gen_pairGens (p q : M.basis) :
    (pairTensor M M.dual).toDGModule.d
        ((pairTensor M M.dual).gen (pairGens M M.dual p q Finset.univ)).val =
      ∑ j : M.basis, M.differential p j •
          ((pairTensor M M.dual).gen (pairGens M M.dual j q Finset.univ)).val +
        ∑ j : M.basis, ((M.degree p).negOnePow : ℤ) •
          ((((-M.degree q - 1 - -M.degree j) * (M.degree p + 0)).negOnePow : ℤ) •
            ((M.dualSign q j • M.differential j q) •
              ((pairTensor M M.dual).gen (pairGens M M.dual p j Finset.univ)).val)) := by
  let P : Fin 2 → SemifreeModule R.1.obj := (pairTuple M M.dual).obj
  let μ := semifreeTensorMap (𝟙 R.1.obj) P Finset.univ
  let g : Gens P Finset.univ := pairGens M M.dual p q Finset.univ
  let : Fintype (P 0).basis := ‹Fintype M.basis›
  let : Fintype (P 1).basis := ‹Fintype M.basis›
  have hμ : μ.toFun (genTuple g) = _ := semifreeTensorMap_genTuple (𝟙 R.1.obj) P Finset.univ g
  refine ((congrArg _ hμ).symm.trans (μ.d_apply' _)).trans ((Fin.sum_univ_two _).trans ?_)
  have g0 : genTuple g 0 = M.gen p := genTuple_of_mem g (Finset.mem_univ _)
  have g1 : genTuple g 1 = M.dual.gen q := genTuple_of_mem g (Finset.mem_univ _)
  have b0 : (genTuple g 0).boundary = ⟨M.degree p - 1, M.differential p,
      fun b => M.differential_mem p b⟩ := by
    rw [g0]
    exact DGModule.Homog.ext rfl (M.d_gen p)
  have b1 : (genTuple g 1).boundary = ⟨-M.degree q - 1, M.dual.differential q,
      fun b => M.dual.differential_mem q b⟩ := by
    rw [g1]
    exact DGModule.Homog.ext rfl (M.dual.d_gen q)
  have B0 : before (Finset.univ : Finset (Fin 2)) 0 (fun c => (genTuple g c).degree) = 0 := by
    rw [before, Fin.sum_univ_two]
    simp
  have B1 : before (Finset.univ : Finset (Fin 2)) 1 (fun c => (genTuple g c).degree) =
      M.degree p := by
    rw [before, Fin.sum_univ_two]
    simp only [show (0 : Fin 2) < 1 by decide, show ¬ (1 : Fin 2) < 1 by decide, if_true, if_false,
      add_zero]
    exact congrArg DGModule.Homog.degree g0
  have k0 : ∀ j : M.basis, μ.toFun (DGModule.slot (genTuple g) 0 (M.gen j)) =
      ((pairTensor M M.dual).gen (pairGens M M.dual j q Finset.univ)).val := fun j => by
    refine (μ.congr' fun (c : Fin 2) _ => ?_).trans (semifreeTensorMap_genTuple (𝟙 R.1.obj) P
      Finset.univ (pairGens M M.dual j q Finset.univ))
    match c with
    | 0 =>
      refine (Function.update_self (0 : Fin 2) _ _).trans ?_
      exact (genTuple_pairGens M M.dual j q (Finset.mem_univ _) (Finset.mem_univ _)).1.symm
    | 1 =>
      refine ((Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ _).trans g1).trans ?_
      exact (genTuple_pairGens M M.dual j q (Finset.mem_univ _) (Finset.mem_univ _)).2.symm
  have k1 : ∀ j : M.basis, μ.toFun (DGModule.slot (genTuple g) 1 (M.dual.gen j)) =
      ((pairTensor M M.dual).gen (pairGens M M.dual p j Finset.univ)).val := fun j => by
    refine (μ.congr' fun (c : Fin 2) _ => ?_).trans (semifreeTensorMap_genTuple (𝟙 R.1.obj) P
      Finset.univ (pairGens M M.dual p j Finset.univ))
    match c with
    | 0 =>
      refine ((Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).trans g0).trans ?_
      exact (genTuple_pairGens M M.dual p j (Finset.mem_univ _) (Finset.mem_univ _)).1.symm
    | 1 =>
      refine (Function.update_self (1 : Fin 2) _ _).trans ?_
      exact (genTuple_pairGens M M.dual p j (Finset.mem_univ _) (Finset.mem_univ _)).2.symm
  have E0 := μ.isGradedMultilinear.apply_slot_finsupp (M := P) (a := 0) (Finset.mem_univ 0)
    (genTuple g) (n := M.degree p - 1) (M.differential p) fun b => M.differential_mem p b
  have E1 := μ.isGradedMultilinear.apply_slot_finsupp (M := P) (a := 1) (Finset.mem_univ 1)
    (genTuple g) (n := -M.degree q - 1) (M.dual.differential q) fun b => M.dual.differential_mem q b
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [B0, b0, Int.negOnePow_zero, Units.val_one, one_smul]
    refine E0.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [B0, add_zero, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    exact congrArg (M.differential p j • ·) (k0 j)
  · rw [B1, b1]
    refine ((congrArg _ E1).trans (Finset.smul_sum ..)).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [B1]
    exact congrArg (fun v => ((M.degree p).negOnePow : ℤ) •
      ((((-M.degree q - 1 - -M.degree j) * (M.degree p + 0)).negOnePow : ℤ) •
        ((M.dualSign q j • M.differential j q) • v))) (k1 j)

/-- The coevaluation. -/
theorem exists_coevaluationHom :
    ∃ η : emptyOperators R ⟶ oneOperators R (pairTensor M M.dual),
      η.1.indexHom = FinPtd.fold.{u} 0 ∧ ∀ x, (η.1.maps (0 : Fin 1)).toFun x =
        ∑ m, ((pairTensor M M.dual).gen (pairGens M M.dual m m Finset.univ)).val := by
  refine exists_nullaryHom (sum_mem fun m _ => ?_) ?_
  · refine (congrArg (fun n => ((pairTensor M M.dual).gen (pairGens M M.dual m m Finset.univ)).val ∈
      (pairTensor M M.dual).toDGModule.deg n) ?_).mp
        ((pairTensor M M.dual).gen (pairGens M M.dual m m Finset.univ)).mem
    exact (pairTensor_degree M M.dual m m).trans (add_neg_cancel (M.degree m))
  refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun m _ => d_gen_pairGens M m m).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun m j => ((M.degree m).negOnePow : ℤ) • _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_assoc (M.dualSign j m), smul_smul, smul_smul]
  have hsign : ((M.degree j).negOnePow : ℤ) *
      (((-M.degree j - 1 - -M.degree m) * (M.degree j + 0)).negOnePow : ℤ) * M.dualSign j m = -1 := by
    simp only [SemifreeModule.dualSign, ← Units.val_mul, ← Int.negOnePow_add]
    refine (SemifreeModule.negOnePow_eq_of_zmod (n := 1) ?_).trans
      (by rw [Int.negOnePow_one, Units.val_neg, Units.val_one])
    push_cast
    generalize (M.degree j : ZMod 2) = a
    generalize (M.degree m : ZMod 2) = c
    revert a c
    decide
  rw [hsign, neg_one_zsmul, add_neg_cancel]

open Classical in
/-- The evaluation, as a strict map. -/
theorem exists_evaluationHom :
    ∃ ε : pairTuple M.dual M ⟶ oneOperators R (SemifreeModule.unit R.1.obj),
      ε.1.indexHom = FinPtd.fold.{u} 2 ∧ ∀ i m : M.basis,
        (ε.1.maps (0 : Fin 1)).toFun (genTuple (pairGens M.dual M i m Finset.univ)) =
          if i = m then ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val else 0 := by
  obtain ⟨g, hg⟩ := M.exists_evaluation
  refine ⟨⟨⟨𝟙 R.1, FinPtd.fold.{u} 2, fun j => (fibre_fold.{u} 2 j).symm ▸ g⟩, rfl⟩, rfl,
    fun i m => ?_⟩
  exact (congrFun (MultilinearMap.toFun_eqRec (fibre_fold.{u} 2 (0 : Fin 1)).symm g) _).trans (hg _)

/-- The braiding of two modules, with its value on generators. -/
theorem exists_braidingHom (M N : SemifreeModule R.1.obj) :
    ∃ τ : oneOperators R (pairTensor M N) ⟶ oneOperators R (pairTensor N M),
      τ.1.indexHom = 𝟙 _ ∧ pairMul M N ≫ τ = swapPairHom M N ≫ pairMul N M ∧
      ∀ (x : ∀ _ : Fin 1, ((pairTensor M N).toDGModule).Homog) i l,
        x 0 = (pairTensor M N).gen (pairGens M N i l Finset.univ) →
          (τ.1.maps (0 : Fin 1)).toFun x = ((M.degree i * N.degree l).negOnePow : ℤ) •
            ((pairTensor N M).gen (pairGens N M l i Finset.univ)).val := by
  obtain ⟨b, hb⟩ := exists_pairMul_gensEquiv M N
  obtain ⟨τ, hI, hτ⟩ := exists_fac_of_gensEquiv (pairMul M N) b hb
    (swapPairHom M N ≫ pairMul N M) (𝟙 _) (funext fun (x : Fin 2) => by fin_cases x <;> rfl)
  refine ⟨τ, hI, hτ, fun x i l hx => ?_⟩
  let z := genTuple (M := (pairTuple M N).obj) (pairGens M N i l Finset.univ)
  have hz := genTuple_pairGens M N i l (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
  refine Eq.trans ?_ (((congrArg (fun F : pairTuple M N ⟶ oneOperators R (pairTensor N M) =>
    (F.1.maps (0 : Fin 1)).toFun z) hτ).trans
      (swapPairHom_comp_apply M N (pairMul N M) rfl z i l hz.1 hz.2)).trans ?_)
  · refine (comp_maps_eq_of_not_crosses (pairMul M N) τ (0 : Fin 1) ?_ z x
      fun (q : Fin 1) _ => ?_).symm
    · rintro a c ⟨-, j, j', -, -, h⟩
      exact absurd h (Fin.fin_one_eq_zero j ▸ Fin.fin_one_eq_zero j' ▸ lt_irrefl _)
    obtain rfl : q = 0 := Fin.fin_one_eq_zero q
    rw [hx]
    refine ⟨(congrFun (pairMul_maps M N _) z).trans (semifreeTensorMap_genTuple _ _ _ _), ?_⟩
    exact (Finset.sum_congr (fibre_fold.{u} 2 _) fun _ _ => rfl).trans
      (sum_degree_genTuple (M := (pairTuple M N).obj) (pairGens M N i l Finset.univ))
  · exact congrArg _ ((congrFun (pairMul_maps N M _) _).trans (semifreeTensorMap_genTuple _ _ _ _))

/-- The two braidings are inverse. -/
theorem braidingHom_comp_eq_id {M N : SemifreeModule R.1.obj}
    {τ : oneOperators R (pairTensor M N) ⟶ oneOperators R (pairTensor N M)}
    {τ' : oneOperators R (pairTensor N M) ⟶ oneOperators R (pairTensor M N)}
    (hI : τ.1.indexHom = 𝟙 _) (hI' : τ'.1.indexHom = 𝟙 _)
    (hτ : pairMul M N ≫ τ = swapPairHom M N ≫ pairMul N M)
    (hτ' : pairMul N M ≫ τ' = swapPairHom N M ≫ pairMul M N) :
    τ ≫ τ' = 𝟙 _ := by
  have key : pairMul M N ≫ τ ≫ τ' = pairMul M N := by
    rw [← Category.assoc, hτ, Category.assoc, hτ', ← Category.assoc,
      swapPairHom_comp_swapPairHom, Category.id_comp]
  have hI'' : (τ ≫ τ').1.indexHom = 𝟙 _ :=
    (congrArg₂ (fun a b : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 => a ≫ b) hI hI').trans (Category.id_comp _)
  refine SemifreeOperators.hom_ext_gen hI'' fun (j : Fin 1) g => ?_
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  have hmem : (0 : Fin 1) ∈ fibre (τ ≫ τ').1.indexHom (0 : Fin 1) := by
    rw [hI'']
    exact (show (0 : Fin 1) ∈ fibre (𝟙 (FinPtd.of.{u} 1)) (0 : Fin 1) by decide)
  let x := genTuple (M := (oneOperators R (pairTensor M N)).obj) g
  let z := genTuple (M := (pairTuple M N).obj) (g ⟨0, hmem⟩)
  have hx : x 0 = (pairTensor M N).gen (g ⟨0, hmem⟩) := genTuple_of_mem g hmem
  refine Eq.trans ?_ (congrArg DGModule.Homog.val hx).symm
  refine Eq.trans (comp_maps_eq_of_not_crosses (pairMul M N) (τ ≫ τ') (0 : Fin 1) ?_ z x
    fun (q : Fin 1) _ => ?_).symm ?_
  · rintro a c ⟨-, j, j', -, -, h⟩
    exact absurd h (Fin.fin_one_eq_zero j ▸ Fin.fin_one_eq_zero j' ▸ lt_irrefl _)
  · obtain rfl : q = 0 := Fin.fin_one_eq_zero q
    rw [hx]
    refine ⟨(congrFun (pairMul_maps M N _) z).trans (semifreeTensorMap_genTuple _ _ _ _), ?_⟩
    exact (Finset.sum_congr (fibre_fold.{u} 2 _) fun _ _ => rfl).trans
      (sum_degree_genTuple (M := (pairTuple M N).obj) (g ⟨0, hmem⟩))
  · exact (congrArg (fun F : pairTuple M N ⟶ oneOperators R (pairTensor M N) =>
      (F.1.maps (0 : Fin 1)).toFun z) key).trans
        ((congrFun (pairMul_maps M N _) z).trans (semifreeTensorMap_genTuple _ _ _ _))

end DerivedGeometry
