/-
Maps of disoriented complexes of codes with fixed slots, read between those of oriented codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeComplex
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.HomotopyComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps

/-!
# Chain maps of the two kinds of codes

A matrix between layers of the cubes of two codes with fixed slots is read, entry by entry, as
one between the layers of the oriented codes.  So chain maps, homotopies and classes up to
homotopy are read, with identities, composites, degrees and actions on chains.

## Main definitions and results

* `Diagram.PD.readEntry`, `Diagram.PD.readMatrix`, `Diagram.PD.readChainMap`.
* `Diagram.PD.readClass`, with `readClass_id`, `readClass_comp`, `readClass_quotient_map`.
* `Diagram.PD.isHomogeneous_readChainMap`, `Diagram.PD.chains_readChainMap`.
-/

noncomputable section

namespace Diagram.PD

open CategoryTheory ClarkMorrisonWalker
open Canon.ClarkMorrisonWalker (dottedMap StateHom bracketObj bracketHom DisorientedKom)

variable {P P' P'' : PD} (o : P.Orientation) (o' : P'.Orientation) (o'' : P''.Orientation)
  {R : Type} [CommRing R] {ω : Rˣ}

/-- A morphism between states of the codes with fixed slots, read between states of the codes. -/
def readEntry (s : P.State) (t : P'.State)
    (x : StateHom (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o') R ω
      (P.stateFinset s) (P'.stateFinset t)) :
    (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' t) :=
  (homEquivOfRelabellings R ω (P.codeRelabelling o (P.mem_stateFinset s))
    (P'.codeRelabelling o' (P'.mem_stateFinset t))).symm (dottedMap x)

/-- What is read, on the codes with fixed slots again. -/
theorem homEquiv_readEntry (s : P.State) (t : P'.State)
    (x : StateHom (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o') R ω
      (P.stateFinset s) (P'.stateFinset t)) :
    homEquivOfRelabellings R ω (P.codeRelabelling o (P.mem_stateFinset s))
        (P'.codeRelabelling o' (P'.mem_stateFinset t)) (readEntry o o' s t x) = dottedMap x :=
  LinearEquiv.apply_symm_apply _ _

/-- Composites are read as composites. -/
theorem readEntry_comp (s : P.State) (t : P'.State) (u : P''.State)
    (x : StateHom (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o') R ω
      (P.stateFinset s) (P'.stateFinset t))
    (y : StateHom (D := P'.toLinkDiagram o') (D' := P''.toLinkDiagram o'') R ω
      (P'.stateFinset t) (P''.stateFinset u)) :
    readEntry o o'' s u (x ≫ y) = readEntry o o' s t x ≫ readEntry o' o'' t u y := by
  apply (homEquivOfRelabellings R ω (P.codeRelabelling o (P.mem_stateFinset s))
    (P''.codeRelabelling o'' (P''.mem_stateFinset u))).injective
  rw [homEquiv_readEntry, Canon.ClarkMorrisonWalker.dottedMap_comp,
    homEquivOfRelabellings_comp _ (P'.codeRelabelling o' (P'.mem_stateFinset t)),
    homEquiv_readEntry, homEquiv_readEntry]

/-- Sums are read as sums. -/
theorem readEntry_sum {ι : Type*} (a : Finset ι) (s : P.State) (t : P'.State)
    (x : ι → StateHom (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o') R ω
      (P.stateFinset s) (P'.stateFinset t)) :
    readEntry o o' s t (∑ i ∈ a, x i) = ∑ i ∈ a, readEntry o o' s t (x i) := by
  unfold readEntry
  rw [Canon.ClarkMorrisonWalker.dottedMap_sum, map_sum]

/-- The saddles are read as the saddles. -/
theorem readEntry_edgeMap (s t : P.State) :
    readEntry o o s t (Canon.ClarkMorrisonWalker.edgeMap (R := R) ω (P.toLinkDiagram o)
      (P.stateFinset s) (P.stateFinset t)) = P.edgeMap o R ω s t :=
  (LinearEquiv.symm_apply_eq _).2 (P.codeHom_edgeMap o s t).symm

variable {o o'} in
/-- A matrix between layers, read between the layers of the codes. -/
def readMatrix {r r' : ℤ}
    (x : bracketObj R ω (P.toLinkDiagram o) r ⟶ bracketObj R ω (P'.toLinkDiagram o') r') :
    P.cubeObj o R ω r ⟶ P'.cubeObj o' R ω r' :=
  fun p q => readEntry o o' p.1 q.1 (x (P.layerEquiv o r p) (P'.layerEquiv o' r' q))

variable {o o' o''}

theorem readMatrix_comp {r r' r'' : ℤ}
    (x : bracketObj R ω (P.toLinkDiagram o) r ⟶ bracketObj R ω (P'.toLinkDiagram o') r')
    (y : bracketObj R ω (P'.toLinkDiagram o') r' ⟶ bracketObj R ω (P''.toLinkDiagram o'') r'') :
    readMatrix (x ≫ y) = readMatrix x ≫ readMatrix y := by
  funext p q
  refine Eq.trans ?_ (Mat_.comp_apply ..).symm
  refine (congrArg (readEntry o o'' p.1 q.1) (Mat_.comp_apply ..)).trans ?_
  refine (readEntry_sum o o'' _ p.1 q.1 _).trans ?_
  exact (Fintype.sum_equiv (P'.layerEquiv o' r') _ _ fun k =>
    (readEntry_comp o o' o'' p.1 k.1 q.1 _ _).symm).symm

theorem readMatrix_add {r r' : ℤ}
    (x y : bracketObj R ω (P.toLinkDiagram o) r ⟶ bracketObj R ω (P'.toLinkDiagram o') r') :
    readMatrix (x + y) = readMatrix x + readMatrix y := by
  funext p q
  refine Eq.trans ?_ (Mat_.add_apply ..).symm
  refine (congrArg (readEntry o o' p.1 q.1) (Mat_.add_apply ..)).trans ?_
  unfold readEntry
  exact (congrArg _ (Canon.ClarkMorrisonWalker.dottedMap_add _ _)).trans (map_add _ _ _)

theorem readMatrix_zero (r r' : ℤ) :
    readMatrix (0 : bracketObj R ω (P.toLinkDiagram o) r ⟶
      bracketObj R ω (P'.toLinkDiagram o') r') = 0 := by
  have h := readMatrix_add (0 : bracketObj R ω (P.toLinkDiagram o) r ⟶
    bracketObj R ω (P'.toLinkDiagram o') r') 0
  rwa [add_zero, left_eq_add] at h

/-- A vanishing entry is read as zero. -/
theorem readMatrix_apply_eq_zero {r r' : ℤ}
    {x : bracketObj R ω (P.toLinkDiagram o) r ⟶ bracketObj R ω (P'.toLinkDiagram o') r'}
    {p : P.StateLayer o r} {q : P'.StateLayer o' r'}
    (hx : x (P.layerEquiv o r p) (P'.layerEquiv o' r' q) = 0) : readMatrix x p q = 0 := by
  unfold readMatrix readEntry
  rw [hx]
  refine Eq.trans (congrArg _ (Canon.ClarkMorrisonWalker.dottedMap_zero _ _)) ?_
  exact LinearEquiv.map_zero _

/-- Relabelled at both ends alike, the identity is the identity. -/
theorem _root_.ClarkMorrisonWalker.homEquivOfRelabellings_id {S : DisorientedSmoothing}
    {S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S') :
    homEquivOfRelabellings R ω α α (𝟙 (DisCob.of S : DisCob R ω)) = 𝟙 _ := by
  refine (homEquivOfRelabellings_apply α α _).trans ?_
  refine (congrArg (fun z => otherClass _ ≫ z ≫ otherClass _)
    ((toOtherDisCob R ω).map_id (DisCob.of S))).trans ?_
  exact (congrArg (otherClass _ ≫ ·) (Category.id_comp _)).trans (otherClass_lower_upper α)

/-- Regarding combinations as dotted keeps identities. -/
theorem _root_.ClarkMorrisonWalker.dottedMap_id'
    (X : Canon.ClarkMorrisonWalker.UndottedDisorientedCob R ω) : dottedMap (𝟙 X) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

/-- The diagonal entries of the identity are read as identities. -/
theorem readMatrix_id_apply (r : ℤ) (p : P.StateLayer o r) :
    readMatrix (𝟙 (bracketObj R ω (P.toLinkDiagram o) r)) p p = 𝟙 _ := by
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (homEquivOfRelabellings_id _).symm)
  have hx := Mat_.id_apply_self (bracketObj R ω (P.toLinkDiagram o) r) (P.layerEquiv o r p)
  exact Eq.trans (congrArg (fun x => dottedMap x) hx) (dottedMap_id' _)

theorem readMatrix_id (r : ℤ) :
    readMatrix (𝟙 (bracketObj R ω (P.toLinkDiagram o) r)) = 𝟙 (P.cubeObj o R ω r) := by
  classical
  funext p q
  by_cases h : p = q
  · subst h
    exact (readMatrix_id_apply r p).trans (Mat_.id_apply_self (P.cubeObj o R ω r) p).symm
  · refine Eq.trans ?_ (Mat_.id_apply_of_ne (P.cubeObj o R ω r) p q h).symm
    exact readMatrix_apply_eq_zero (Mat_.id_apply_of_ne (bracketObj R ω (P.toLinkDiagram o) r) _ _
      fun e => h ((P.layerEquiv o r).injective e))

section complex

variable
  {g : Canon.ClarkMorrisonWalker.IsSquareZero R ω (P.toLinkDiagram o)}
  {g' : Canon.ClarkMorrisonWalker.IsSquareZero R ω (P'.toLinkDiagram o')}
  {g'' : Canon.ClarkMorrisonWalker.IsSquareZero R ω (P''.toLinkDiagram o'')}

/-- The differential is that of the code with fixed slots, read. -/
theorem disorientedComplex_d_eq_readMatrix (i j : ℤ) :
    (P.disorientedComplex o R ω).1.d i j =
      readMatrix ((Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g).d i j) := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [Canon.ClarkMorrisonWalker.disorientedComplex_d g i,
      show (P.disorientedComplex o R ω).1.d i (i + 1) = P.cubeDifferential o R ω i from
        CochainComplex.of_d ..]
    funext p q
    exact (readEntry_edgeMap o p.1 q.1).symm
  · rw [(P.disorientedComplex o R ω).1.shape i j hij, HomologicalComplex.shape _ i j hij]
    exact (readMatrix_zero i j).symm

/-- A chain map of the codes with fixed slots, read between the complexes of the codes. -/
def readChainMap (φ : Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g') :
    (P.disorientedComplex o R ω).1 ⟶ (P'.disorientedComplex o' R ω).1 where
  f r := readMatrix (φ.f r)
  comm' i j _ := by
    rw [disorientedComplex_d_eq_readMatrix (g := g), disorientedComplex_d_eq_readMatrix (g := g')]
    exact (readMatrix_comp _ _).symm.trans
      ((congrArg readMatrix (φ.comm i j)).trans (readMatrix_comp _ _))

/-- A homotopy, read. -/
def readHomotopy {φ ψ : Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g'} (H : Homotopy φ ψ) :
    Homotopy (readChainMap φ) (readChainMap ψ) where
  hom i j := readMatrix (H.hom i j)
  zero i j hij := (congrArg readMatrix (H.zero i j hij)).trans (readMatrix_zero _ _)
  comm i := by
    have hn : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hp : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
    have e := H.comm i
    rw [dNext_eq _ hn, prevD_eq _ hp] at e
    have e' := (congrArg readMatrix e).trans ((readMatrix_add _ _).trans
      (congrArg (· + readMatrix (ψ.f i)) ((readMatrix_add _ _).trans
        (congrArg₂ (· + ·) (readMatrix_comp _ _) (readMatrix_comp _ _)))))
    refine Eq.trans ?_ (congrArg (· + _) (congrArg₂ (· + ·) (dNext_eq _ hn).symm
      (prevD_eq _ hp).symm))
    rw [disorientedComplex_d_eq_readMatrix (g := g), disorientedComplex_d_eq_readMatrix (g := g')]
    exact e'

/-- Identities are read as identities. -/
theorem readChainMap_id :
    readChainMap (𝟙 (Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g)) =
      𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun r => readMatrix_id r

/-- Composites of chain maps are read as composites. -/
theorem readChainMap_comp
    (φ : Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g')
    (ψ : Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g' ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (P''.toLinkDiagram o'') g'') :
    readChainMap (φ ≫ ψ) = readChainMap φ ≫ readChainMap ψ :=
  HomologicalComplex.hom_ext _ _ fun r => readMatrix_comp (φ.f r) (ψ.f r)

/-- A class of chain maps of the codes with fixed slots, read between the codes. -/
def readClass (Φ : ((HomotopyCategory.quotient _ _).obj
      (Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g) :
        DisorientedKom R ω) ⟶
      (HomotopyCategory.quotient _ _).obj
        (Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g')) :
    (HomotopyCategory.quotient _ _).obj (P.disorientedComplex o R ω).1 ⟶
      (HomotopyCategory.quotient _ _).obj (P'.disorientedComplex o' R ω).1 :=
  (HomotopyCategory.quotient _ _).map (readChainMap
    ((HomotopyCategory.quotient _ _).map_surjective Φ).choose)

/-- The class of a chain map is read as the class of the map read. -/
theorem readClass_quotient_map
    (φ : Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g') :
    readClass ((HomotopyCategory.quotient _ _).map φ) =
      (HomotopyCategory.quotient _ _).map (readChainMap φ) :=
  HomotopyCategory.eq_of_homotopy _ _ (readHomotopy (HomotopyCategory.homotopyOfEq _ _
    ((HomotopyCategory.quotient _ _).map_surjective
      ((HomotopyCategory.quotient _ _).map φ)).choose_spec))

/-- The identity class is read as the identity. -/
theorem readClass_id :
    readClass (g := g) (g' := g) (𝟙 _) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_id]
  refine (readClass_quotient_map (𝟙 _)).trans ?_
  rw [readChainMap_id, CategoryTheory.Functor.map_id]

/-- Composites of classes are read as composites. -/
theorem readClass_comp
    (Φ : ((HomotopyCategory.quotient _ _).obj
      (Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g) :
        DisorientedKom R ω) ⟶ (HomotopyCategory.quotient _ _).obj
        (Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g'))
    (Ψ : ((HomotopyCategory.quotient _ _).obj
      (Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g') :
        DisorientedKom R ω) ⟶ (HomotopyCategory.quotient _ _).obj
        (Canon.ClarkMorrisonWalker.disorientedComplex (P''.toLinkDiagram o'') g'')) :
    readClass (Φ ≫ Ψ) = readClass Φ ≫ readClass Ψ := by
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective Φ
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective Ψ
  rw [← CategoryTheory.Functor.map_comp, readClass_quotient_map, readClass_quotient_map,
    readClass_quotient_map, readChainMap_comp, CategoryTheory.Functor.map_comp]

/-- A homogeneous chain map is read as one of its degree. -/
theorem isHomogeneous_readChainMap {d : ℤ}
    {φ : Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g'}
    (hφ : Canon.ClarkMorrisonWalker.IsHomogeneous φ d) :
    IsHomogeneous (readChainMap φ) (fun _ p => P.stateShift o p.1)
      (fun _ q => P'.stateShift o' q.1) d := by
  intro r p q
  set e := homEquivOfRelabellings R ω (P.codeRelabelling o (P.mem_stateFinset p.1))
    (P'.codeRelabelling o' (P'.mem_stateFinset q.1))
  suffices H : ∀ x, x ∈ Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofEulerChar R ω
      (d + P.stateShift o p.1 - P'.stateShift o' q.1) _ _ →
      e.symm (dottedMap x) ∈ DisCob.ofDegree R ω (d + P.stateShift o p.1 - P'.stateShift o' q.1)
        (P.disorientedSmoothing o p.1) (P'.disorientedSmoothing o' q.1) by
    refine H (φ.f r (P.layerEquiv o r p) (P'.layerEquiv o' r q)) ?_
    rw [← P.stateShift_stateFinset o p.1, ← P'.stateShift_stateFinset o' q.1]
    exact hφ r (P.layerEquiv o r p) (P'.layerEquiv o' r q)
  intro x hx
  have hm := map_ofDegree_homEquivOfRelabellings (R := R) (ω := ω)
    (P.codeRelabelling o (P.mem_stateFinset p.1)) (P'.codeRelabelling o' (P'.mem_stateFinset q.1))
    (d + P.stateShift o p.1 - P'.stateShift o' q.1)
  refine (Submodule.mem_map_equiv _).1 (hm.symm ▸ ?_)
  induction hx using Submodule.span_induction with
  | zero => rw [Canon.ClarkMorrisonWalker.dottedMap_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Canon.ClarkMorrisonWalker.dottedMap_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Canon.ClarkMorrisonWalker.dottedMap_smul]; exact Submodule.smul_mem _ c ha
  | mem z hz =>
    obtain ⟨f, hf, hχ, rfl⟩ := hz
    refine Submodule.subset_span ⟨f, ?_, rfl⟩
    rw [← hχ]
    unfold Canon.ClarkMorrisonWalker.DisorientedSurface.degree
    have h0 : (f.regions.map Canon.BarNatan.ComponentData.dots).sum = 0 :=
      Multiset.sum_eq_zero fun n hn => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hn
        exact hf a ha
    refine (congrArg (fun n : ℕ => f.eulerChar - 2 * (n : ℤ)) h0).trans ?_
    simp

/-- A chain map read acts on chains as the map does. -/
theorem chains_readChainMap (φ : Canon.ClarkMorrisonWalker.disorientedComplex (P.toLinkDiagram o) g
      ⟶ Canon.ClarkMorrisonWalker.disorientedComplex (P'.toLinkDiagram o') g') (r : ℤ)
    (v : Chains (P.disorientedComplex o R ω).1 r) :
    statesEquiv (M := (P'.disorientedComplex o' R ω).1.X r) (P'.layerEquiv o' r)
        (fun q => P'.codeChain o' R ω q.1)
        ((DisCob.sumFunctor R ω).map ((readChainMap φ).f r) v) =
      Canon.ClarkMorrisonWalker.khChainsMap φ r
        (statesEquiv (M := (P.disorientedComplex o R ω).1.X r) (P.layerEquiv o r)
          (fun p => P.codeChain o R ω p.1) v) :=
  statesEquiv_matrixAct (M := (P.disorientedComplex o R ω).1.X r)
    (N := (P'.disorientedComplex o' R ω).1.X r) (P.layerEquiv o r)
    (fun p => P.codeChain o R ω p.1) (P'.layerEquiv o' r)
    (fun q => P'.codeChain o' R ω q.1) ((readChainMap φ).f r) (fun B B' => φ.f r B B')
    (fun p q w =>
    (homEquivOfRelabellings_comp _ (P.codeRelabelling o (P.mem_stateFinset p.1)) _ w _).trans
      (congrArg (_ ≫ ·) (homEquiv_readEntry o o' p.1 q.1 _))) v

end complex

end Diagram.PD

end
