import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.BarComponents
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Exterior products invert coCartesian edges

A coCartesian edge of the bar construction lifts to an edge of squares whose families over
`[n + 2]` form a coCartesian edge.  The edges to the tensor products are coCartesian, so the
tensor products form a coCartesian edge over an identity, which is invertible.

## Main results

* `InfinityCat.exteriorSquares.isInvertibleEdge_value`
* `InfinityCat.IsExteriorProduct.isInvertibleEdge_app`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed SSet

namespace InfinityCat

/-- An edge of coCartesian arrows with coCartesian start has a coCartesian end. -/
theorem isCoCartesianEdge_coCartesianArrows_end {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {q : X ⟶ nerve D} (hq : InnerFibration q) {e : (coCartesianArrows q : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge q (((coCartesianArrows q).ι ≫ arrowEnd X 0).app _ e)) :
    IsCoCartesianEdge q (((coCartesianArrows q).ι ≫ arrowEnd X 1).app _ e) := by
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    SSet.yonedaEquiv.symm e ≫ (coCartesianArrows q).ι
  have hk : ∀ i : Fin 2, ((coCartesianArrows q).ι ≫ arrowEnd X i).app _ e =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry k) :=
    fun i => by
      rw [lift_const_uncurry, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hv : ∀ w : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const w) ≫ uncurry k)) := fun w => by
    rw [← ihomEdge_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 ((SSet.yonedaEquiv.symm e).app _ w).2
  rw [hk 1]
  exact isCoCartesianEdge_square hq _ (hk 0 ▸ he) (hv _) (hv _)

namespace exteriorSquares

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- An edge of squares with coCartesian edge of families has an invertible edge of values. -/
theorem isInvertibleEdge_value (hE : IsCoCartesianFibration qE) {e : (exteriorSquares qE) _⦋1⦌}
    (he : IsCoCartesianEdge (rightSelfTensored.toBase (selfTensored.toBase qE))
      ((pullback.snd _ _ : exteriorSquares qE ⟶ _).app _ e)) :
    IsInvertibleEdge (Edge.mk' ((value qE).app _ e)) := by
  have := quasicategory_nDelta_one.{u}
  have hS := selfTensored.isCoCartesianFibration_toBase hE
  have := hE.1
  have : Quasicategory E := quasicategory_of_innerFibration qE
  have h₀ := selfTensored.isCoCartesianEdge_source hE
    (rightSelfTensored.isCoCartesianEdge_source hS he)
  have hc : pullback.fst _ _ ≫ (coCartesianArrows qE).ι ≫ arrowEnd E 0 =
      (pullback.snd _ _ : exteriorSquares qE ⟶ _) ≫
        rightSelfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE := by
    have := (pullback.condition : pullback.fst _ _ ≫ _ = (pullback.snd _ _ :
      exteriorSquares qE ⟶ _) ≫ _) =≫ fst _ _
    simpa only [Category.assoc, lift_fst] using this
  have hs : IsCoCartesianEdge qE (((coCartesianArrows qE).ι ≫ arrowEnd E 0).app _
      ((pullback.fst _ _ : exteriorSquares qE ⟶ _).app _ e)) :=
    (congrArg (fun φ : exteriorSquares qE ⟶ E => IsCoCartesianEdge qE (φ.app _ e)) hc).mpr h₀
  have ht : IsCoCartesianEdge qE ((value qE).app _ e) :=
    isCoCartesianEdge_coCartesianArrows_end hE.1 hs
  refine (isInvertibleEdge_iff_edge _).2
    (IsCoCartesianEdge.isInvertibleEdge_of_base hE.1 (Edge.mk' _) ht ?_)
  change (NDelta.{u} 1).IsInvertibleEdge ((value qE ≫ qE).app _ e)
  rw [value_qE]
  refine ⟨(Edge.InvStruct.invStructId (NDelta.corolla.{u} 1)).ofEq ?_⟩
  exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (NDelta.{u} 1).map g.op _)
    (Subsingleton.elim _ _)

end exteriorSquares

namespace IsExteriorProduct

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- An exterior product carries coCartesian edges of the bar construction to invertible edges. -/
theorem isInvertibleEdge_app (hE : IsDeltaMonoidal 1 qE) (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsCoCartesianFibration qC)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) {e : (functorBar qB qC f g) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e) :
    IsInvertibleEdge (Edge.mk' (P.app _ e)) := by
  obtain ⟨hf, hg, hhB, hhC, hfg, hPv⟩ := hP
  have hc := hE.isCoCartesianFibration
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory E := quasicategory_of_innerFibration qE
  obtain ⟨h₁, h₂⟩ := functorBar.isCoCartesianEdge_components hp hqB hqC hf hg he
  have h₁' := hhB.2 _ (hf.isCoCartesianEdge_rightModule_source hp hqB h₁)
  have h₂' := hhC.2 _ ((hg.isCoCartesianEdge_module_iff hp hqC _).1 h₂).2
  have ht := exteriorSquares.trivialFibrations_fst hE hhB hhC hfg
  let ε := (trivialFibrationSection ht).app _ e
  have hε : (pullback.fst (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE)).app _ ε =
      e := congrArg (fun φ => φ.app _ e) (trivialFibrationSection_comp ht)
  obtain ⟨β, hβ⟩ := exteriorSquares.exists_barPairs hhB hhC hfg
  have hb : pullback.snd (functorBar.sides qB qC f g hB hC) (exteriorSquares.sides qE) ≫
        pullback.snd _ _ ≫ exteriorSquares.toPairs hc =
      pullback.fst _ _ ≫ β := by
    refine exteriorSquares.pairs_hom_ext ?_
    simp only [Category.assoc, ← exteriorSquares.sides_eq hc, hβ]
    exact pullback.condition.symm
  have : InnerFibration (rightSelfTensored.toOperad qE) :=
    @markedArrows.innerFibration_target _ _ _ qE _ NDelta.markedFirstArrow_arrowEnd_one hc.1
  have hβe : IsCoCartesianEdge (exteriorSquares.pairsToBase qE) (β.app _ e) := by
    refine isCoCartesianEdge_fibreProduct (qY := rightSelfTensored.toBase qE)
      (qX := selfTensored.toBase qE) (IsPullback.of_hasPullback _ _) rfl hc.1
      (fun _ => rightSelfTensored.isCoCartesianEdge_toOperad hc)
      (rightSelfTensored.isCoCartesianEdge_toBase hc ?_)
      (selfTensored.isCoCartesianEdge_toBase hc ?_)
    · have hk := congrArg (fun φ => φ ≫ fst _ _ ≫ arrowEnd E 0) hβ
      simp only [exteriorSquares.pairsToArrows, functorBar.sides, Category.assoc,
        lift_fst_assoc, rightModuleOfFunctor.arrow, map_arrowEnd] at hk
      exact (congrArg (fun φ : functorBar qB qC f g ⟶ E =>
        IsCoCartesianEdge qE (φ.app _ e)) hk).mpr h₁'
    · have hk := congrArg (fun φ => φ ≫ snd _ _ ≫ arrowEnd E 0) hβ
      simp only [exteriorSquares.pairsToArrows, functorBar.sides, Category.assoc,
        lift_snd_assoc, leftModuleOfFunctor.arrow, map_arrowEnd] at hk
      exact (congrArg (fun φ : functorBar qB qC f g ⟶ E =>
        IsCoCartesianEdge qE (φ.app _ e)) hk).mpr h₂'
  have hsq : IsCoCartesianEdge (rightSelfTensored.toBase (selfTensored.toBase qE))
      ((pullback.snd _ _ : exteriorSquares qE ⟶ _).app _
        ((pullback.snd (functorBar.sides qB qC f g hB hC)
          (exteriorSquares.sides qE)).app _ ε)) := by
    refine (congrArg (IsCoCartesianEdge · _) (exteriorSquares.toPairs_toBase hc)).mp
      ((isCoCartesianEdge_comp_iff_of_rlp (exteriorSquares.rlp_toPairs hE) _ _).2 ?_)
    exact (congrArg (IsCoCartesianEdge (exteriorSquares.pairsToBase qE))
      ((congrArg (fun φ => φ.app _ ε) hb).trans (congrArg (β.app _) hε))).mpr hβe
  have hv := exteriorSquares.isInvertibleEdge_value hc hsq
  have hl := leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hp hqC
  have : InnerFibration (leftModuleOfFunctor.toAlgebra qC g) := hl.2.2.1
  have := (hf.isCoCartesianFibration_rightModule hp hqB).1
  have : Quasicategory (rightModuleOfFunctor qB f) :=
    quasicategory_of_innerFibration (rightModuleOfFunctor.toAlgebra qB f ≫ p)
  have : InnerFibration (pullback.fst (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) :=
    ⟨MorphismProperty.pullback_fst _ _ InnerFibration.mem⟩
  have : Quasicategory (functorBar qB qC f g) := quasicategory_of_innerFibration
    (pullback.fst (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g))
  have hn := hPv.comp_left (trivialFibrationSection ht)
  rw [trivialFibrationSection_comp_assoc] at hn
  have hi : IsInvertibleEdge ((Edge.mk' e).map (P ≫ (deltaUnderlying 1 qE).ι)) :=
    (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hn (Edge.mk' e)).2
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl hv)
  obtain ⟨d, hd, hdi⟩ := exists_invertible_fibre_edge (q := qE) hi (s := NDelta.corolla 1) (by
    change ((P ≫ (deltaUnderlying 1 qE).ι) ≫ qE).app _ e = _
    rw [Category.assoc, fibre_ι_comp, comp_const]
    exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (NDelta.{u} 1).map g.op _)
      (Subsingleton.elim _ _))
  obtain rfl : d = P.app _ e := Subtype.ext hd
  exact hdi

end IsExteriorProduct

end InfinityCat
