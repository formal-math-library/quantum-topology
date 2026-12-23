/-
A complex with the empty smoothing as its only summand, and complexes of diagrams without crossings.
-/
import Canon.ClarkMorrisonWalker.Cube
import Canon.ClarkMorrisonWalker.Homology
import Canon.Lemmas.ClarkMorrisonWalker.EmptyObject
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Complexes with one smoothing

The complex with the empty smoothing in one height has its homology there and nowhere else.
Between complexes in height zero homotopic chain maps are equal.

## Main results

* `ClarkMorrisonWalker.EmptyLine.subsingleton_khFunctor`,
  `ClarkMorrisonWalker.EmptyLine.nontrivial_khFunctor`.
* `ClarkMorrisonWalker.EmptyLine.eq_of_quotient_map_eq`.
-/

namespace ClarkMorrisonWalker.EmptyLine

open CategoryTheory

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The empty smoothing in height `k`. -/
noncomputable def emptyLine (k : ℤ) : CochainComplex (Mat_ (DisCob R ω)) ℤ where
  X r := ⟨{_i : Unit // r = k}, fun _ => DisCob.of DisorientedSmoothing.empty⟩
  d _ _ := 0

variable {R ω}

/-- The modules have no differential. -/
theorem khChains_d (k i j : ℤ) : ((khChains R ω).obj (emptyLine R ω k)).d i j = 0 :=
  (DisCob.sumFunctor R ω).map_zero _ _

/-- The homology is the module of chains. -/
noncomputable def homologyEquiv (k r : ℤ) :
    (khFunctor R ω r).obj (emptyLine R ω k) ≃ₗ[R]
      ((khChains R ω).obj (emptyLine R ω k)).X r :=
  have : IsIso (((khChains R ω).obj (emptyLine R ω k)).iCycles r) :=
    HomologicalComplex.isIso_iCycles _ r (r + 1) (CochainComplex.next ℤ r) (khChains_d k _ _)
  have : IsIso (((khChains R ω).obj (emptyLine R ω k)).homologyπ r) :=
    HomologicalComplex.isIso_homologyπ _ (r - 1) r (CochainComplex.prev ℤ r) (khChains_d k _ _)
  ((asIso (((khChains R ω).obj (emptyLine R ω k)).homologyπ r)).symm ≪≫
    asIso (((khChains R ω).obj (emptyLine R ω k)).iCycles r)).toLinearEquiv

/-- Away from its height the homology vanishes. -/
theorem subsingleton_khFunctor {k r : ℤ} (h : r ≠ k) :
    Subsingleton ((khFunctor R ω r).obj (emptyLine R ω k)) :=
  have hι : IsEmpty ((emptyLine R ω k).X r).ι := ⟨fun i => h i.2⟩
  have : Subsingleton (((khChains R ω).obj (emptyLine R ω k)).X r) :=
    ⟨fun a b => funext fun i => hι.elim i⟩
  (homologyEquiv k r).toEquiv.subsingleton

/-- In its height the homology is not zero. -/
theorem nontrivial_khFunctor [Algebra R (ZMod 2)] (k : ℤ) :
    Nontrivial ((khFunctor R ω k).obj (emptyLine R ω k)) :=
  have : Nontrivial (((khChains R ω).obj (emptyLine R ω k)).X k) :=
    ⟨⟨fun _ => 𝟙 _, 0, fun h => DisCob.id_empty_ne_zero ω (congrFun h ⟨(), rfl⟩)⟩⟩
  (homologyEquiv k k).toEquiv.nontrivial

/-- Chain maps with one class between complexes in height zero are equal. -/
theorem eq_of_quotient_map_eq {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (hC : ∀ r ≠ 0, IsEmpty (C.X r).ι) (hC' : ∀ r ≠ 0, IsEmpty (C'.X r).ι) {φ ψ : C ⟶ C'}
    (h : (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ) :
    φ = ψ := by
  have H := HomotopyCategory.homotopyOfEq φ ψ h
  have hzero : ∀ i j : ℤ, i ≠ j → H.hom i j = 0 := fun i j hij => by
    funext p q
    by_cases hi : i = 0
    · exact (hC' j fun hj => hij (hi.trans hj.symm)).elim q
    · exact (hC i hi).elim p
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  rw [H.comm r, dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (r - 1) r by simp),
    hzero (r + 1) r (by omega), hzero r (r - 1) (by omega)]
  simp

/-- A diagram without crossings has its states in height zero. -/
theorem isEmpty_stateLayer (D : Diagram.PD) [IsEmpty D.Crossing] (o : D.Orientation) {r : ℤ}
    (h : r ≠ 0) : IsEmpty ((D.disorientedComplex o R ω).1.X r).ι :=
  ⟨fun s => h (s.2.symm.trans (Finset.sum_eq_zero fun c _ => isEmptyElim c))⟩

/-- The complex of a diagram without crossings and circles has a nonzero identity up to
homotopy. -/
theorem quotient_map_id_ne_zero [Algebra R (ZMod 2)] (D : Diagram.PD) [IsEmpty D.Crossing]
    (o : D.Orientation) (s : D.State) [IsEmpty (D.disorientedSmoothing o s).Circle] :
    (HomotopyCategory.quotient _ _).map (𝟙 (D.disorientedComplex o R ω).1) ≠ 0 := by
  intro h
  have he := eq_of_quotient_map_eq (R := R) (ω := ω) (fun r hr => isEmpty_stateLayer D o hr)
    (fun r hr => isEmpty_stateLayer D o hr) (ψ := 0) (h.trans (Functor.map_zero _ _ _).symm)
  have : IsEmpty (D.disorientedSmoothing o s).Source := ⟨fun x => isEmptyElim x.1⟩
  have : IsEmpty (D.disorientedSmoothing o s).Sink := ⟨fun x => isEmptyElim x.1⟩
  refine DisCob.id_ne_zero_of_isEmpty (R := R) ω (D.disorientedSmoothing o s) ?_
  have := congrFun (congrFun (congrArg (fun f => f.f (D.stateHeight o s)) he) ⟨s, rfl⟩) ⟨s, rfl⟩
  exact (Mat_.id_apply_self (C := DisCob R ω) _ _).symm.trans this

end ClarkMorrisonWalker.EmptyLine
