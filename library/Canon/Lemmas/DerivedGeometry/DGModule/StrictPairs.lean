import Canon.InfinityCat.Dualisable
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DGModule.StrictTupling

/-!
# Pairs, triples and units of semifree modules

The strict maps between a module, pairs and triples that enter a triangle identity: selections,
the exchange of two modules, the associator and the unitor, with their values on generators.

## Main definitions and results

* `DerivedGeometry.swapPairHom`, `DerivedGeometry.leftAssocHom`, `DerivedGeometry.withUnitHom`.
* `DerivedGeometry.exists_leftAssocHom_gensEquiv`: the associator sends generators to generators.
* `DerivedGeometry.exists_unitorHom`: the unitor.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (M N : SemifreeModule R.1.obj)

/-- The triple `(M, N, M)`. -/
abbrev tripleTuple : SemifreeOperators R.1 :=
  ⟨FinPtd.of 3, ![M, N, M]⟩

/-- Two generators, as a tuple of generators of a pair. -/
def pairGens (i : M.basis) (l : N.basis) (S : Finset (Fin 2)) : Gens (pairTuple M N).obj S :=
  fun a => Fin.cases (motive := fun c => ((pairTuple M N).obj c).basis) i
    (Fin.cases (motive := fun c : Fin 1 => ((pairTuple M N).obj c.succ).basis) l
      fun c => c.elim0) a.1

/-- Three generators, as a tuple of generators of a triple. -/
def tripleGens (i : M.basis) (l : N.basis) (m : M.basis) (S : Finset (Fin 3)) :
    Gens (tripleTuple M N).obj S :=
  fun a => Fin.cases (motive := fun c => ((tripleTuple M N).obj c).basis) i
    (Fin.cases (motive := fun c : Fin 2 => ((tripleTuple M N).obj c.succ).basis) l
      (Fin.cases (motive := fun c : Fin 1 => ((tripleTuple M N).obj c.succ.succ).basis) m
        fun c => c.elim0)) a.1

/-- Tuples of generators of a pair are pairs of generators. -/
theorem pairGens_eta {S : Finset (Fin 2)} (g : Gens (pairTuple M N).obj S)
    (h₀ : (0 : Fin 2) ∈ S) (h₁ : (1 : Fin 2) ∈ S) :
    pairGens M N (g ⟨0, h₀⟩) (g ⟨1, h₁⟩) S = g := by
  funext a
  obtain ⟨a, ha⟩ := a
  revert ha
  refine Fin.cases (fun _ => rfl) (fun a => ?_) a
  exact Fin.cases (fun _ => rfl) (fun a => a.elim0) a

/-- The selection of the first two members of a triple. -/
noncomputable def firstTwoHom : tripleTuple M N ⟶ pairTuple M N :=
  tupleHom (ofFun.{u} ![some (0 : Fin 2), some 1, none])
    (Fin.cases (tupleProjection (tripleTuple M N) (0 : Fin 3))
      (Fin.cases (tupleProjection (tripleTuple M N) (1 : Fin 3)) fun c => c.elim0))
    (Fin.cases (by funext x; fin_cases x <;> rfl)
      (Fin.cases (by funext x; fin_cases x <;> rfl) fun c => c.elim0))

/-- The selection of the last two members of a triple. -/
noncomputable def lastTwoHom : tripleTuple M N ⟶ pairTuple N M :=
  tupleHom (ofFun.{u} ![none, some (0 : Fin 2), some 1])
    (Fin.cases (tupleProjection (tripleTuple M N) (1 : Fin 3))
      (Fin.cases (tupleProjection (tripleTuple M N) (2 : Fin 3)) fun c => c.elim0))
    (Fin.cases (by funext x; fin_cases x <;> rfl)
      (Fin.cases (by funext x; fin_cases x <;> rfl) fun c => c.elim0))

/-- The exchange of the members of a pair. -/
noncomputable def swapPairHom : pairTuple M N ⟶ pairTuple N M :=
  tupleHom (ofFun.{u} ![some (1 : Fin 2), some 0])
    (Fin.cases (tupleProjection (pairTuple M N) (1 : Fin 2))
      (Fin.cases (tupleProjection (pairTuple M N) (0 : Fin 2)) fun c => c.elim0))
    (Fin.cases (by funext x; fin_cases x <;> rfl)
      (Fin.cases (by funext x; fin_cases x <;> rfl) fun c => c.elim0))

/-- The map from the triple to the pair of the tensor product and the third member. -/
noncomputable def leftAssocHom : tripleTuple M N ⟶ pairTuple (pairTensor M N) M :=
  tupleHom (ofFun.{u} ![some (0 : Fin 2), some 0, some 1])
    (Fin.cases (firstTwoHom M N ≫ pairMul M N)
      (Fin.cases (tupleProjection (tripleTuple M N) (2 : Fin 3)) fun c => c.elim0))
    (Fin.cases (by funext x; fin_cases x <;> rfl)
      (Fin.cases (by funext x; fin_cases x <;> rfl) fun c => c.elim0))

/-- The map from a module to the empty tuple. -/
noncomputable def toEmptyHom : oneOperators R M ⟶ emptyOperators R :=
  tupleHom (fun _ => none) (fun a => (show Fin 0 from a).elim0) fun a => (show Fin 0 from a).elim0

/-- The map to the pair with the unit. -/
noncomputable def withUnitHom :
    oneOperators R M ⟶ pairTuple M (SemifreeModule.unit R.1.obj) :=
  tupleHom (ofFun.{u} ![some (0 : Fin 2)])
    (Fin.cases (𝟙 _) (Fin.cases (toEmptyHom M ≫ unitOperator R) fun c => c.elim0))
    (Fin.cases (by funext x; fin_cases x; rfl)
      (Fin.cases (by funext x; fin_cases x; rfl) fun c => c.elim0))

/-- The components of a tuple of generators of a pair. -/
theorem genTuple_pairGens (i : M.basis) (l : N.basis) {S : Finset (Fin 2)} (h₀ : (0 : Fin 2) ∈ S)
    (h₁ : (1 : Fin 2) ∈ S) :
    genTuple (pairGens M N i l S) 0 = M.gen i ∧ genTuple (pairGens M N i l S) 1 = N.gen l :=
  ⟨genTuple_of_mem _ h₀, genTuple_of_mem _ h₁⟩

/-- The value of the associator at the tensor product. -/
theorem leftAssocHom_zero (i : M.basis) (l : N.basis)
    (x : ∀ c, (((tripleTuple M N).obj c).toDGModule).Homog) (h₀ : x 0 = M.gen i)
    (h₁ : x 1 = N.gen l) :
    ((leftAssocHom M N).1.maps (0 : Fin 2)).toFun x =
      ((pairTensor M N).gen (pairGens M N i l Finset.univ)).val := by
  refine (tupleHom_maps _ _ _ _ x).trans ?_
  let y := genTuple (M := (pairTuple M N).obj) (pairGens M N i l Finset.univ)
  have hy := genTuple_pairGens M N i l (Finset.mem_univ _) (Finset.mem_univ _)
  refine (comp_maps_eq_of_not_crosses (firstTwoHom M N) (pairMul M N) (0 : Fin 1)
    (show ∀ a b : Fin 3, ¬ Crosses (ofFun.{u} ![some (0 : Fin 2), some 1, none]) a b by decide)
    x y fun (q : Fin 2) _ => ?_).trans ?_
  · match q with
    | 0 => exact ⟨(tupleHom_maps _ _ _ _ x).trans (congrArg DGModule.Homog.val (h₀.trans hy.1.symm)),
        (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, none]) (0 : Fin 2) =
          {(0 : Fin 3)} by decide) fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans
            (congrArg DGModule.Homog.degree (h₀.trans hy.1.symm)))⟩
    | 1 => exact ⟨(tupleHom_maps _ _ _ _ x).trans (congrArg DGModule.Homog.val (h₁.trans hy.2.symm)),
        (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, none]) (1 : Fin 2) =
          {(1 : Fin 3)} by decide) fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans
            (congrArg DGModule.Homog.degree (h₁.trans hy.2.symm)))⟩
  · rw [pairMul_maps]
    exact semifreeTensorMap_genTuple _ _ _ _

/-- The value of the associator at the third member. -/
theorem leftAssocHom_one (x : ∀ c, (((tripleTuple M N).obj c).toDGModule).Homog) :
    ((leftAssocHom M N).1.maps (1 : Fin 2)).toFun x = (x 2).val :=
  tupleHom_maps _ _ _ _ x

/-- The associator sends tuples of generators bijectively to generators. -/
theorem exists_leftAssocHom_gensEquiv :
    ∃ b : ∀ j, ((pairTuple (pairTensor M N) M).obj j).basis ≃
        Gens (tripleTuple M N).obj (fibre (leftAssocHom M N).1.indexHom j),
      ∀ j i, ((leftAssocHom M N).1.maps j).value (genTuple (b j i)) =
        ((pairTuple (pairTensor M N) M).obj j).gen i := by
  let α := ofFun.{u} ![some (0 : Fin 2), some 0, some 1]
  have f0 : fibre α (0 : Fin 2) = {(0 : Fin 3), 1} := by decide
  have f1 : fibre α (1 : Fin 2) = {(2 : Fin 3)} := by decide
  have m0 : (0 : Fin 3) ∈ fibre α (0 : Fin 2) := by decide
  have m1 : (1 : Fin 3) ∈ fibre α (0 : Fin 2) := by decide
  let e₀ : (pairTensor M N).basis ≃ Gens (tripleTuple M N).obj (fibre α (0 : Fin 2)) :=
    { toFun := fun g => tripleGens M N (g ⟨0, Finset.mem_univ _⟩) (g ⟨1, Finset.mem_univ _⟩)
        (g ⟨0, Finset.mem_univ _⟩) _
      invFun := fun g => pairGens M N (g ⟨0, m0⟩) (g ⟨1, m1⟩) _
      left_inv := fun g => pairGens_eta M N g _ _
      right_inv := fun g => funext fun ⟨a, ha⟩ => by
        have ha' : a ∈ ({(0 : Fin 3), 1} : Finset (Fin 3)) := f0 ▸ ha
        rcases Finset.mem_insert.1 ha' with rfl | ha'
        · rfl
        · obtain rfl := Finset.mem_singleton.1 ha'
          rfl }
  let b : ∀ j : Fin 2, ((pairTuple (pairTensor M N) M).obj j).basis ≃
      Gens (tripleTuple M N).obj (fibre α j) :=
    Fin.cases e₀ (Fin.cases (gensSingleEquiv (tripleTuple M N).obj (2 : Fin 3) f1)
      fun c => c.elim0)
  refine ⟨b, fun (j : Fin 2) i => ?_⟩
  match j with
  | 0 =>
    refine DGModule.Homog.ext ?_ ?_
    · change ∑ c ∈ fibre α (0 : Fin 2),
        (genTuple (M := (tripleTuple M N).obj) (b 0 i) c).degree = (pairTensor M N).degree i
      refine (Finset.sum_congr f0 fun _ _ => rfl).trans
        ((Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)).trans ?_)
      rw [genTuple_of_mem _ m0, genTuple_of_mem _ m1]
      refine Eq.trans ?_ (sum_degree_genTuple (M := (pairTuple M N).obj) (S := Finset.univ) i)
      refine Eq.trans ?_ (Fin.sum_univ_two (fun c : Fin 2 =>
        (genTuple (M := (pairTuple M N).obj) (S := Finset.univ) i c).degree)).symm
      erw [genTuple_of_mem _ (Finset.mem_univ _), genTuple_of_mem _ (Finset.mem_univ _)]
      rfl
    · refine (leftAssocHom_zero M N _ _ _ (genTuple_of_mem _ m0) (genTuple_of_mem _ m1)).trans ?_
      exact congrArg (fun g => ((pairTensor M N).gen g).val) (pairGens_eta M N i _ _)
  | 1 =>
    have hg := genTuple_gensSingleEquiv (tripleTuple M N).obj (2 : Fin 3) f1 i
    refine DGModule.Homog.ext ?_ ((leftAssocHom_one M N _).trans (congrArg DGModule.Homog.val hg))
    change ∑ c ∈ fibre α (1 : Fin 2),
      (genTuple (M := (tripleTuple M N).obj) (b 1 i) c).degree = M.degree i
    refine (Finset.sum_congr f1 fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans ?_)
    exact (congrArg DGModule.Homog.degree hg :)

/-- The value of adding the unit, at the module. -/
theorem withUnitHom_zero (x : ∀ _ : Fin 1, (M.toDGModule).Homog) :
    ((withUnitHom M).1.maps (0 : Fin 2)).toFun x = (x 0).val :=
  tupleHom_maps (X := oneOperators R M) (Y := pairTuple M (SemifreeModule.unit R.1.obj)) _ _ _
    (0 : Fin 2) x

/-- The value of adding the unit, at the unit. -/
theorem withUnitHom_one (x : ∀ _ : Fin 1, (M.toDGModule).Homog) :
    ((withUnitHom M).1.maps (1 : Fin 2)).toFun x =
      ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val := by
  refine (tupleHom_maps (X := oneOperators R M)
    (Y := pairTuple M (SemifreeModule.unit R.1.obj)) _ _ _ (1 : Fin 2) x).trans ?_
  exact comp_maps_eq_of_not_crosses (toEmptyHom M) (unitOperator R) (0 : Fin 1)
    (fun _ _ h => by obtain ⟨-, j, -, -, -, -⟩ := h; exact (show Fin 0 from j).elim0) x
    (fun q => (show Fin 0 from q).elim0) fun q _ => (show Fin 0 from q).elim0

/-- The unitor, with its value on generators. -/
theorem exists_unitorHom :
    ∃ r : pairTuple M (SemifreeModule.unit R.1.obj) ⟶ oneOperators R M,
      r.1.indexHom = FinPtd.fold.{u} 2 ∧ withUnitHom M ≫ r = 𝟙 _ ∧
        ∀ (x : ∀ c, (((pairTuple M (SemifreeModule.unit R.1.obj)).obj c).toDGModule).Homog) i,
          x 0 = M.gen i → x 1 = (SemifreeModule.unit R.1.obj).gen PUnit.unit →
            (r.1.maps (0 : Fin 1)).toFun x = (M.gen i).val := by
  let α := ofFun.{u} ![some (0 : Fin 2)]
  have f0 : fibre α (0 : Fin 2) = {(0 : Fin 1)} := by decide
  have f1 : ∀ a : Fin 1, a ∉ fibre α (1 : Fin 2) := by decide
  let b : ∀ j : Fin 2, ((pairTuple M (SemifreeModule.unit R.1.obj)).obj j).basis ≃
      Gens (oneOperators R M).obj (fibre α j) :=
    Fin.cases (gensSingleEquiv (oneOperators R M).obj (0 : Fin 1) f0)
      (Fin.cases
        { toFun := fun _ a => absurd a.2 (f1 a.1)
          invFun := fun _ => PUnit.unit
          left_inv := fun _ => rfl
          right_inv := fun g => funext fun a => absurd a.2 (f1 a.1) }
        fun c => c.elim0)
  have hb : ∀ j i, ((withUnitHom M).1.maps j).value (genTuple (b j i)) =
      ((pairTuple M (SemifreeModule.unit R.1.obj)).obj j).gen i := fun (j : Fin 2) i => by
    match j with
    | 0 =>
      have hg := genTuple_gensSingleEquiv (oneOperators R M).obj (0 : Fin 1) f0 i
      refine DGModule.Homog.ext ?_ ((withUnitHom_zero M _).trans (congrArg DGModule.Homog.val hg :))
      change ∑ c ∈ fibre α (0 : Fin 2),
        (genTuple (M := (oneOperators R M).obj) (b 0 i) c).degree = M.degree i
      refine (Finset.sum_congr f0 fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans ?_)
      exact (congrArg DGModule.Homog.degree hg :)
    | 1 =>
      refine DGModule.Homog.ext ?_ (withUnitHom_one M _)
      change ∑ c ∈ fibre α (1 : Fin 2),
        (genTuple (M := (oneOperators R M).obj) (b 1 i) c).degree = (0 : ℤ)
      exact Finset.sum_eq_zero fun a ha => absurd ha (f1 a)
  obtain ⟨r, hr, hcomp⟩ := exists_fac_of_gensEquiv (withUnitHom M) b hb (𝟙 _) (FinPtd.fold.{u} 2)
    (by funext x; fin_cases x; rfl)
  refine ⟨r, hr, hcomp, fun x i h₀ h₁ => ?_⟩
  let z : ∀ _ : Fin 1, (M.toDGModule).Homog := fun _ => M.gen i
  refine ((comp_maps_eq_of_not_crosses (withUnitHom M) r (0 : Fin 1)
    (show ∀ a b : Fin 1, ¬ Crosses α a b by decide) z x fun (q : Fin 2) _ => ?_).symm.trans ?_)
  · match q with
    | 0 => exact ⟨(withUnitHom_zero M z).trans (congrArg DGModule.Homog.val h₀.symm),
        (Finset.sum_congr f0 fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans
          (congrArg DGModule.Homog.degree h₀.symm))⟩
    | 1 => exact ⟨(withUnitHom_one M z).trans (congrArg DGModule.Homog.val h₁.symm),
        (Finset.sum_eq_zero fun a ha => absurd ha (f1 a)).trans
          (congrArg DGModule.Homog.degree h₁.symm)⟩
  · rw [hcomp]
    rfl

/-- The value of a map after the exchange of a pair. -/
theorem swapPairHom_comp_apply {Z : SemifreeModule R.1.obj}
    (G : pairTuple N M ⟶ oneOperators R Z) (hG : G.1.indexHom = FinPtd.fold.{u} 2)
    (x : ∀ c, (((pairTuple M N).obj c).toDGModule).Homog) (i : M.basis) (l : N.basis)
    (h₀ : x 0 = M.gen i) (h₁ : x 1 = N.gen l) :
    ((swapPairHom M N ≫ G).1.maps (0 : Fin 1)).toFun x =
      ((M.degree i * N.degree l).negOnePow : ℤ) •
        (G.1.maps (0 : Fin 1)).toFun (genTuple (pairGens N M l i Finset.univ)) := by
  let α := ofFun.{u} ![some (1 : Fin 2), some 0]
  have hy := genTuple_pairGens N M l i (Finset.mem_univ _) (Finset.mem_univ _)
  refine (comp_maps_eq (swapPairHom M N) G (0 : Fin 1) x
    (genTuple (pairGens N M l i Finset.univ)) fun (q : Fin 2) _ => ?_).trans ?_
  · match q with
    | 0 => exact ⟨(tupleHom_maps _ _ _ _ x).trans (congrArg DGModule.Homog.val (h₁.trans hy.1.symm)),
        (Finset.sum_congr (show fibre α (0 : Fin 2) = {(1 : Fin 2)} by decide) fun _ _ => rfl).trans
          ((Finset.sum_singleton _ _).trans (congrArg DGModule.Homog.degree (h₁.trans hy.1.symm)))⟩
    | 1 => exact ⟨(tupleHom_maps _ _ _ _ x).trans (congrArg DGModule.Homog.val (h₀.trans hy.2.symm)),
        (Finset.sum_congr (show fibre α (1 : Fin 2) = {(0 : Fin 2)} by decide) fun _ _ => rfl).trans
          ((Finset.sum_singleton _ _).trans (congrArg DGModule.Homog.degree (h₀.trans hy.2.symm)))⟩
  · have hS : fibre ((α : FinPtd.of.{u} 2 ⟶ FinPtd.of 2) ≫ G.1.indexHom) (0 : Fin 1) =
        {(0 : Fin 2), 1} := by
      rw [hG]
      exact (show fibre ((ofFun.{u} ![some (1 : Fin 2), some 0] : FinPtd.of.{u} 2 ⟶ FinPtd.of 2) ≫
        FinPtd.fold.{u} 2) (0 : Fin 1) = {(0 : Fin 2), 1} by decide)
    have key : ∀ δ : Fin 2 → ℤ, crossing α ({(0 : Fin 2), 1} : Finset (Fin 2)) δ = δ 0 * δ 1 := by
      intro δ
      simp [crossing, show Crosses α (0 : Fin 2) 1 by decide,
        show ¬ Crosses α (1 : Fin 2) 0 by decide, show ¬ Crosses α (0 : Fin 2) 0 by decide,
        show ¬ Crosses α (1 : Fin 2) 1 by decide]
    refine congrArg (fun z : ℤ => z • _) (congrArg Units.val (congrArg Int.negOnePow
      ((congrArg (fun U => crossing α U fun c => (x c).degree) hS).trans ((key _).trans ?_))))
    exact congrArg₂ (· * ·) (congrArg DGModule.Homog.degree h₀) (congrArg DGModule.Homog.degree h₁)

/-- The exchange is an involution. -/
theorem swapPairHom_comp_swapPairHom : swapPairHom M N ≫ swapPairHom N M = 𝟙 _ := by
  let α := ofFun.{u} ![some (1 : Fin 2), some 0]
  let F := swapPairHom M N
  refine Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _)
    (funext fun (x : Fin 2) => by fin_cases x <;> rfl) fun (j : Fin 2) x => ?_)
  change ((crossing α (fibre (α ≫ α : FinPtd.of.{u} 2 ⟶ FinPtd.of 2) j) fun c : Fin 2 =>
    (x c).degree).negOnePow : ℤ) • ((swapPairHom N M).1.maps j).toFun
      (MultilinearMap.values F.1.maps x) = (x j).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · match j with
    | 0 =>
      refine (tupleHom_maps (X := pairTuple N M) (Y := pairTuple M N) _ _ _ (0 : Fin 2) _).trans ?_
      exact tupleHom_maps (X := pairTuple M N) (Y := pairTuple N M) _ _ _ (1 : Fin 2) x
    | 1 =>
      refine (tupleHom_maps (X := pairTuple N M) (Y := pairTuple M N) _ _ _ (1 : Fin 2) _).trans ?_
      exact tupleHom_maps (X := pairTuple M N) (Y := pairTuple N M) _ _ _ (0 : Fin 2) x
  · intro a ha b hb h
    have key : ∀ (a b j : Fin 2), a ∈ fibre (α ≫ α : FinPtd.of.{u} 2 ⟶ FinPtd.of 2) j →
        b ∈ fibre (α ≫ α : FinPtd.of.{u} 2 ⟶ FinPtd.of 2) j → ¬ Crosses α a b := by decide
    exact key a b j ha hb h

end DerivedGeometry
