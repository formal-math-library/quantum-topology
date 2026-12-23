/-
Tests for setting the parameter of sl2 foams equal to zero.
-/
import Canon.FoamCategories.Sl2.ParameterQuotient
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedComposites
import Canon.Lemmas.FoamCategories.Sl2.DrawnDiagrams
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.ParameterZero
import Canon.Lemmas.FurtherNotions.FoamCategories.DottedCupBasis
import Mathlib.Tactic

/-!
# Tests for the quotient by the parameter

* The quotient keeps the objects, the summands, their ladders and their shifts, for instance a
  rung with shift `3`.
* The constraints are identities, summand by summand.
* A matrix of foams goes to the matrix of their classes, every matrix with parameter zero arises
  in this way, and a foam is killed exactly when it is the parameter beside another foam.
  Identities go to identities.
* The parameter goes to zero, also beside any rungs; a dot goes to a dot, the birth of a circle to
  the birth of a circle, which is neither zero nor its own negative, and the identity of the empty
  ladder does not go to zero. A sphere without dots goes to zero, one with a dot to that identity.
* After the quotient the foams from the identity web to a resolution of a link diagram are free of
  rank `2` to the number of its circles, the cups with one dot or none on each circle being a basis,
  those of degree zero from the identity web to itself are the multiples of the identity, and the
  complexes of foams of a link compute its Khovanov homology.
-/

namespace FoamCat.Sl2.ParameterQuotientSanity

open CategoryTheory PresentedBicategory Bicategory

noncomputable section

variable {m : ℕ}

/-- The objects stay. -/
theorem obj_values (a : Foam m) : ((Foam.toZero m).obj a).as.as.as = a.as.as.as :=
  rfl

/-- A shifted ladder goes to the same ladder with the same shift. -/
theorem map_shifted {a b : Shifted (FoamDiagrams m)} (f : a ⟶ b) :
    ((FoamDiagrams.toZeroShifted m).map f).1.1 = f.1.1 ∧
      ((FoamDiagrams.toZeroShifted m).map f).2 = f.2 :=
  ⟨rfl, rfl⟩

attribute [local instance] FormalSums.bicategory in
/-- The extension of a pseudofunctor to formal sums keeps the summands' index set. -/
theorem formalSums_map_ι {B C : Type*} [Bicategory B] [Bicategory C]
    [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
    [∀ a b : C, Preadditive (a ⟶ b)] [LocallyPreadditive C] (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    {a b : FormalSums B} (M : a ⟶ b) : ((formalSumsPseudofunctor F hadd).map M).ι = M.ι :=
  rfl

/-- A sum of shifted ladders goes to a sum with as many summands. -/
theorem map_summands {a b : Foam m} (M : a ⟶ b) : ((Foam.toZero m).map M).ι = M.ι :=
  formalSums_map_ι (FoamDiagrams.toZeroShifted m) (FoamDiagrams.toZeroShifted_map₂_add m) M

/-- A sum of shifted ladders goes to the sum, over the same summands, of the images of the ladders,
each with the shift that it had. -/
theorem map_keeps_shifts {a b : Foam m} (M : a ⟶ b) :
    (Foam.toZero m).map M =
      ⟨M.ι, fun i => Shifted.Hom.mk ((FoamDiagrams.toZero m).map (M.X i).1) (M.X i).2⟩ :=
  rfl

/-- The ladders themselves stay. -/
theorem map_ladder {a b : FoamDiagrams m} (f : a ⟶ b) :
    ((FoamDiagrams.toZero m).map f).1 = f.1 :=
  rfl

/-- The quotient of a shifted foam is the quotient of the foam. -/
theorem map₂_shifted {a b : Shifted (FoamDiagrams m)} {f g : a ⟶ b} (η : f ⟶ g) :
    ((FoamDiagrams.toZeroShifted m).map₂ η).1 = (FoamDiagrams.toZero m).map₂ η.1 :=
  rfl

/-- The constraint at an identity is the identity foam of the empty ladder. -/
theorem mapId_value (a : Foam m) :
    ((((Foam.toZero m).mapId a).hom : _ ⟶ _) PUnit.unit PUnit.unit).1 = 𝟙 _ := by
  show (matDiag (fun _ : PUnit => ((FoamDiagrams.toZeroShifted m).mapId a.as).hom)
    PUnit.unit PUnit.unit).1 = _
  simp [matDiag]
  rfl

/-- On a span of diagrams the quotient is the class. -/
theorem map₂_cell {a b : FoamDiagrams m} (f g : a ⟶ b) {ρ : Cell m}
    (hm : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1) :
    (FoamDiagrams.toZero m).map₂ (cell f g ρ hm) =
      cell ((FoamDiagrams.toZero m).map f) ((FoamDiagrams.toZero m).map g) ρ hm := by
  exact (substFunctor_map₂_cell (Gen.toCell m) (Gen.toCell_mem_cells m)
    (toCell_subst_mem_ideal m) f g hm).trans (cell_congr (subst_ι_self ρ))

/-- Every foam with parameter zero is the image of a foam. -/
theorem map₂_surjective {a b : FoamDiagrams m} (f g : a ⟶ b) :
    Function.Surjective fun η : f ⟶ g => (FoamDiagrams.toZero m).map₂ η := by
  intro θ
  obtain ⟨ρ, hρ, rfl⟩ := exists_cell θ
  exact ⟨cell f g ρ hρ, map₂_cell f g hρ⟩

attribute [local instance] FormalSums.bicategory in
/-- The extension of a pseudofunctor to formal sums kills a matrix exactly when it kills each
entry. -/
theorem formalSums_map₂_eq_zero_iff {B C : Type*} [Bicategory B] [Bicategory C]
    [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
    [∀ a b : C, Preadditive (a ⟶ b)] [LocallyPreadditive C] (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    {a b : FormalSums B} {M N : a ⟶ b} (φ : M ⟶ N) :
    (formalSumsPseudofunctor F hadd).map₂ φ = (fun _ _ => 0) ↔
      ∀ i j, F.map₂ (φ i j) = 0 :=
  ⟨fun h i j => congrFun (congrFun h i) j, fun h => funext fun i => funext fun j => h i j⟩

/-- A shifted foam is killed exactly when the foam is killed. -/
theorem map₂_shifted_eq_zero_iff {a b : Shifted (FoamDiagrams m)} {f g : a ⟶ b} (η : f ⟶ g) :
    (FoamDiagrams.toZeroShifted m).map₂ η = 0 ↔ (FoamDiagrams.toZero m).map₂ η.1 = 0 :=
  Subtype.ext_iff.trans Iff.rfl

/-- A matrix of foams goes to zero exactly when each of its foams does. -/
theorem map₂_eq_zero_iff {a b : Foam m} {M N : a ⟶ b} (φ : M ⟶ N) :
    (Foam.toZero m).map₂ φ = (fun _ _ => 0) ↔
      ∀ i j, (FoamDiagrams.toZeroShifted m).map₂ (φ i j) = 0 :=
  formalSums_map₂_eq_zero_iff (FoamDiagrams.toZeroShifted m)
    (FoamDiagrams.toZeroShifted_map₂_add m) φ

/-- Every foam of degree zero between shifted ladders with parameter zero lifts to such a foam. -/
theorem shifted_map₂_surjective {a b : Shifted (FoamDiagrams m)} (f g : a ⟶ b) :
    Function.Surjective fun η : f ⟶ g => (FoamDiagrams.toZeroShifted m).map₂ η := by
  intro θ
  obtain ⟨ρ, hρ, hd, e⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)).1 θ.2
  exact ⟨⟨cell f.1 g.1 ρ hρ, mk_mem_grading_deg Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h) hρ hd⟩,
    Subtype.ext ((map₂_cell _ _ hρ).trans e)⟩

attribute [local instance] FormalSums.bicategory in
/-- A pseudofunctor that is surjective on 2-morphisms stays so on matrices. -/
theorem formalSums_map₂_surjective {B C : Type*} [Bicategory B] [Bicategory C]
    [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
    [∀ a b : C, Preadditive (a ⟶ b)] [LocallyPreadditive C] (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    (hF : ∀ {a b : B} (f g : a ⟶ b), Function.Surjective fun η : f ⟶ g => F.map₂ η)
    {a b : FormalSums B} (M N : a ⟶ b) :
    Function.Surjective fun φ : M ⟶ N => (formalSumsPseudofunctor F hadd).map₂ φ := by
  intro ψ
  choose φ hφ using fun i j => hF (M.X i) (N.X j) (ψ i j)
  exact ⟨φ, funext fun i => funext fun j => hφ i j⟩

/-- Every matrix of foams with parameter zero lifts to a matrix of foams between the same sums
of shifted ladders. -/
theorem foam_map₂_surjective {a b : Foam m} (M N : a ⟶ b) :
    Function.Surjective fun φ : M ⟶ N => (Foam.toZero m).map₂ φ :=
  formalSums_map₂_surjective (FoamDiagrams.toZeroShifted m)
    (FoamDiagrams.toZeroShifted_map₂_add m) shifted_map₂_surjective M N

/-- Nothing is identified but what follows from the relations of foams and the vanishing of the
parameter. -/
theorem cell_killed_iff {a b : FoamDiagrams m} (f g : a ⟶ b) {ρ : Cell m}
    (hm : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1) :
    (FoamDiagrams.toZero m).map₂ (cell f g ρ hm) = 0 ↔
      ρ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero a.as f.1 g.1 := by
  rw [map₂_cell]
  exact cell_eq_zero_iff

/-- The parameter beside a ladder. -/
def paramOn {a b : FoamDiagrams m} (f : a ⟶ b) : f ⟶ f :=
  cell f f (paramAt a.as f.1) paramAt_mem

/-- The quotient kills the multiples of the parameter and nothing else: a foam goes to zero exactly
when it is the parameter beside another foam. -/
theorem diagram_killed_iff {a b : FoamDiagrams m} {f g : a ⟶ b} (η : f ⟶ g) :
    (FoamDiagrams.toZero m).map₂ η = 0 ↔ ∃ θ : f ⟶ g, η = paramOn f ≫ θ := by
  constructor
  · intro h
    obtain ⟨ρ, hρ, rfl⟩ := exists_cell η
    obtain ⟨_, ⟨γ, hγ, rfl⟩, i, hi, e⟩ :=
      Submodule.mem_sup.1 (mem_paramMultiples_of_mem_ideal ((cell_killed_iff f g hρ).1 h))
    refine ⟨cell f g γ hγ, ?_⟩
    rw [paramOn, cell_comp_cell, cell_eq_cell_iff, ← e]
    exact (add_sub_cancel_left _ i).symm ▸ hi
  · rintro ⟨θ, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := exists_cell θ
    rw [paramOn, cell_comp_cell, cell_killed_iff]
    have h : foamCell a.as [] .param [] ∈
        ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero a.as [] [] :=
      mem_ideal_of_mem (Or.inr ⟨rfl, rfl, rfl⟩) (foamCell_mem_cells [] .param [])
    exact mul_mem_ideal_of_mem_cells (by simpa [paramAt] using whisk_mem_ideal f.1 [] h) hγ

/-- A matrix of foams goes to zero exactly when each of its foams is the parameter beside another
foam: `FoamZero m` is the quotient by the parameter alone. -/
theorem killed_iff_multiple {a b : Foam m} {M N : a ⟶ b} (φ : M ⟶ N) :
    (Foam.toZero m).map₂ φ = (fun _ _ => 0) ↔
      ∀ i j, ∃ θ : (M.X i).1 ⟶ (N.X j).1, (φ i j).1 = paramOn (M.X i).1 ≫ θ :=
  (map₂_eq_zero_iff φ).trans (forall₂_congr fun _ _ =>
    (map₂_shifted_eq_zero_iff _).trans (diagram_killed_iff _))

/-- The parameter goes to zero wherever it sits among rungs. -/
theorem param_beside_mem {x : Option (Labels m)} (u v : List (Rung m)) :
    foamCell x u .param v ∈
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x (u ++ v) (u ++ v) := by
  have h : foamCell (wordAct Rung.act v x) [] .param [] ∈
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero (wordAct Rung.act v x) [] [] :=
    mem_ideal_of_mem (Or.inr ⟨rfl, rfl, rfl⟩) (foamCell_mem_cells [] .param [])
  simpa [whisk_foamCell] using whisk_mem_ideal u v h

/-- The quotient kills a parameter that sits among rungs. -/
theorem param_beside_to_zero {a b : FoamDiagrams m} (f g : a ⟶ b) (u v : List (Rung m))
    (hf : f.1 = u ++ v) (hg : g.1 = u ++ v)
    (hm : foamCell a.as u .param v ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1) :
    (FoamDiagrams.toZero m).map₂ (cell f g (foamCell a.as u .param v) hm) = 0 := by
  rw [cell_killed_iff, hf, hg]
  exact param_beside_mem u v

/-- The labels `2, 0` of two uprights. -/
abbrev closedPair : Labels 2 := ![2, 0]

/-- The sequence `2, 0` as an object of shifted ladders. -/
abbrev closedShifted : Shifted (FoamDiagrams 2) :=
  ⟨PresentedBicategory.mk (some closedPair)⟩

/-- The sequence `2, 0` as an object of `Foam 2`. -/
abbrev closedObj : Foam 2 := closedShifted

/-- The empty ladder on `2, 0`. -/
abbrev emptyLadder :
    (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2) ⟶
      PresentedBicategory.mk (some closedPair) :=
  homMk [] rfl

/-- The two rungs of a circle in the sheet `2, 0`. -/
abbrev circleLadder :
    (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2) ⟶
      PresentedBicategory.mk (some closedPair) :=
  homMk [.single ((1, 0) : Step 2), .single (-1, 0)] (by decide)

/-- The parameter, from `1{4}` to `1{0}`. -/
def paramFoam : Shifted.shift emptyLadder 4 ⟶ Shifted.shift emptyLadder 0 :=
  ⟨cell _ _ (foamCell (some closedPair) [] .param []) (foamCell_mem_cells [] .param []),
    mk_mem_grading_deg Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ param_mem⟩

/-- The birth of a circle, from `1{0}` to the circle with shift `1`. -/
def birthFoam : Shifted.shift emptyLadder 0 ⟶ Shifted.shift circleLadder 1 :=
  ⟨cell _ _ (foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [])
      (foamCell_mem_cells [] (.create ((1, 0) : Step 2)) []),
    mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _
      (mem_homogeneousPart_of_eq create_mem (by decide))⟩

/-- A dot on the first rung of a circle, from the circle with shift `2` to the circle. -/
def dotFoam : Shifted.shift circleLadder 2 ⟶ Shifted.shift circleLadder 0 :=
  ⟨cell _ _ (foamCell (some closedPair) [] (.rungDot ((1, 0) : Step 2)) [.single (-1, 0)])
      (foamCell_mem_cells [] (.rungDot ((1, 0) : Step 2)) [.single (-1, 0)]),
    mk_mem_grading_deg Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ rungDot_mem⟩

/-- A dot on the first rung of a circle, from the circle with shift `1` to the one with shift
`-1`. -/
def lowerDotFoam : Shifted.shift circleLadder 1 ⟶ Shifted.shift circleLadder (-1) :=
  ⟨dotFoam.1, dotFoam.2⟩

/-- The death of a circle with shift `-1`. -/
def deathFoam : Shifted.shift circleLadder (-1) ⟶ Shifted.shift emptyLadder 0 :=
  ⟨cell _ _ (foamCell (some closedPair) [] (.annihilate ((1, 0) : Step 2)) [])
      (foamCell_mem_cells [] (.annihilate ((1, 0) : Step 2)) []),
    mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _
      (mem_homogeneousPart_of_eq annihilate_mem (by decide))⟩

/-- The death of a circle with shift `1`. -/
def upperDeathFoam : Shifted.shift circleLadder 1 ⟶ Shifted.shift emptyLadder 2 :=
  ⟨deathFoam.1, deathFoam.2⟩

/-- A 1-by-1 matrix of foams after the quotient. -/
def imageEntry {f g : closedShifted ⟶ closedShifted} (η : f ⟶ g) :=
  ((Foam.toZero 2).map₂ (a := closedObj) (b := closedObj)
    ((Mat_.embedding _).map η) PUnit.unit PUnit.unit).1

/-- The rung from `2, 0` to `1, 1`. -/
abbrev rungLadder :
    (PresentedBicategory.mk (some closedPair) : FoamDiagrams 2) ⟶
      PresentedBicategory.mk (some ![1, 1]) :=
  homMk [Rung.single (((-1 : ℤˣ), 0) : Step 2)] (by decide)

/-- A single rung with shift `3` goes to the same rung with shift `3`. -/
theorem map_rung_shifted :
    ∀ i, (((Foam.toZero 2).map (X := closedObj)
        (Y := (⟨PresentedBicategory.mk (some ![1, 1])⟩ : Shifted (FoamDiagrams 2)))
        ((Mat_.embedding _).obj (Shifted.shift rungLadder 3))).X i).1.1 =
          [Rung.single (((-1 : ℤˣ), 0) : Step 2)] ∧
      (((Foam.toZero 2).map (X := closedObj)
        (Y := (⟨PresentedBicategory.mk (some ![1, 1])⟩ : Shifted (FoamDiagrams 2)))
        ((Mat_.embedding _).obj (Shifted.shift rungLadder 3))).X i).2 = 3 :=
  fun _ => ⟨rfl, rfl⟩

/-- The parameter goes to zero. -/
theorem param_to_zero : imageEntry paramFoam = 0 :=
  (map₂_cell _ _ _).trans (cell_eq_zero_iff.2
    (mem_ideal_of_mem (Or.inr ⟨rfl, rfl, rfl⟩) (foamCell_mem_cells [] .param [])))

/-- The birth of a circle goes to the birth of a circle. -/
theorem birth_to_birth :
    imageEntry birthFoam =
      cell ((FoamDiagrams.toZero 2).map emptyLadder) ((FoamDiagrams.toZero 2).map circleLadder)
        (foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [])
        (foamCell_mem_cells [] (.create ((1, 0) : Step 2)) []) :=
  map₂_cell _ _ _

/-- A dot goes to a dot. -/
theorem dot_to_dot :
    imageEntry dotFoam =
      cell ((FoamDiagrams.toZero 2).map circleLadder) ((FoamDiagrams.toZero 2).map circleLadder)
        (foamCell (some closedPair) [] (.rungDot ((1, 0) : Step 2)) [.single (-1, 0)])
        (foamCell_mem_cells [] (.rungDot ((1, 0) : Step 2)) [.single (-1, 0)]) :=
  map₂_cell _ _ _

/-- The sphere without dots, a circle that is born and dies, goes to zero. -/
theorem sphere_to_zero : imageEntry (birthFoam ≫ upperDeathFoam) = 0 := by
  have h := LocalRelation.bubble_two (x := some closedPair) ((1, 0) : Step 2) closedPair rfl rfl rfl
  refine (congrArg (FoamDiagrams.toZero 2).map₂ (cell_comp_cell _ _)).trans ?_
  exact (cell_killed_iff _ _ _).2 (mem_ideal_of_mem (Or.inl (Or.inr (Or.inl h)))
    (mul_mem_cells (foamCell_mem_cells [] (.create ((1, 0) : Step 2)) [])
      (foamCell_mem_cells [] (.annihilate ((1, 0) : Step 2)) [])))

/-- The sphere with one dot goes to the identity of the empty ladder. -/
theorem dotted_sphere_to_one : imageEntry (birthFoam ≫ lowerDotFoam ≫ deathFoam) =
    𝟙 ((FoamDiagrams.toZero 2).map emptyLadder) := by
  have h := LocalRelation.bubble_two_dot (x := some closedPair) ((1, 0) : Step 2) closedPair rfl
    rfl rfl
  have hc := foamCell_mem_cells (x := some closedPair) [] (Piece.create ((1, 0) : Step 2)) []
  have hd := foamCell_mem_cells (x := some closedPair) [] (Piece.rungDot ((1, 0) : Step 2))
    [.single (Step.reverse (1, 0))]
  have hn := foamCell_mem_cells (x := some closedPair) [] (Piece.annihilate ((1, 0) : Step 2)) []
  rw [show digonSign ((1, 0) : Step 2) closedPair = 1 by decide, one_smul, mul_assoc] at h
  refine (map₂_cell emptyLadder emptyLadder (mul_mem_cells hc (mul_mem_cells hd hn))).trans ?_
  exact cell_eq_cell_iff.2 (mem_ideal_of_mem (Or.inl (Or.inr (Or.inl h)))
    (sub_mem (mul_mem_cells hc (mul_mem_cells hd hn)) (one_mem_cells _ _)))

/-- The birth of a circle is not killed by `2` when the parameter is zero. -/
theorem two_smul_birth_notMem :
    (2 : ℤ) • foamCell (some closedPair) [] (.create ((1, 0) : Step 2)) [] ∉
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero (some closedPair) []
        [.single ((1, 0) : Step 2), .single (-1, 0)] := by
  intro h
  rw [two_smul] at h
  have hb := LocalRelation.bubble_two_dot (x := some closedPair) ((1, 0) : Step 2) closedPair rfl
    rfl rfl
  have hd := foamCell_mem_cells (x := some closedPair) [] (Piece.rungDot ((1, 0) : Step 2))
    [.single (Step.reverse (1, 0))]
  have hn := foamCell_mem_cells (x := some closedPair) [] (Piece.annihilate ((1, 0) : Step 2)) []
  have hc := foamCell_mem_cells (x := some closedPair) [] (Piece.create ((1, 0) : Step 2)) []
  have hs : digonSign ((1, 0) : Step 2) closedPair = 1 := by decide
  rw [hs, one_smul] at hb
  have h1 := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells h hd) hn
  have h2 := mem_ideal_of_mem (R := relationsZero (m := 2)) (Or.inl (Or.inr (Or.inl hb)))
    (sub_mem (mul_mem_cells (mul_mem_cells hc hd) hn) (one_mem_cells _ _))
  refine Colouring.smul_one_notMem_relationsZero (ℓ := closedPair) (by decide)
    (fun c hc => bottom_of_mem_foamCells hc) (show (2 : ℤ) ≠ 0 by norm_num) ?_
  have e := sub_mem h1 (add_mem h2 h2)
  simp only [add_mul, List.append_nil] at e
  rw [two_smul]
  convert e using 1
  abel

/-- A class that is zero with parameter zero lies in the span of the relations. -/
theorem mem_of_cell_eq_zero {a b : FoamZeroDiagrams m} {f g : a ⟶ b} {ρ : Cell m}
    {h : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod a.as f.1 g.1}
    (e : cell f g ρ h = 0) :
    ρ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero a.as f.1 g.1 :=
  cell_eq_zero_iff.1 e

/-- The birth of a circle does not go to zero nor to its own negative. -/
theorem birth_image_ne :
    imageEntry birthFoam ≠ 0 ∧ imageEntry birthFoam ≠ -imageEntry birthFoam := by
  have key : imageEntry birthFoam ≠ -imageEntry birthFoam := fun h => by
    rw [birth_to_birth] at h
    refine two_smul_birth_notMem ?_
    rw [two_smul]
    exact mem_of_cell_eq_zero (f := (FoamDiagrams.toZero 2).map emptyLadder)
      (g := (FoamDiagrams.toZero 2).map circleLadder)
      ((cell_add _ _).trans (eq_neg_iff_add_eq_zero.1 h))
  exact ⟨fun h => key (by rw [h, neg_zero]), key⟩

/-- The identity of the empty ladder does not go to zero. -/
theorem id_image_ne :
    ∀ h : (1 : Cell 2) ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod (some closedPair) [] [],
      (FoamDiagrams.toZero 2).map₂ (cell emptyLadder emptyLadder 1 h) ≠ 0 := by
  intro h e
  refine Colouring.smul_one_notMem_relationsZero (ℓ := closedPair) (by decide)
    (fun c hc => bottom_of_mem_foamCells hc) one_ne_zero ?_
  rw [one_smul]
  exact mem_of_cell_eq_zero (f := (FoamDiagrams.toZero 2).map emptyLadder)
    (g := (FoamDiagrams.toZero 2).map emptyLadder)
    ((map₂_cell emptyLadder emptyLadder h).symm.trans e)

/-! ### Link homology -/

/-- `HOM(1_ℓ, W)`, the foams from the identity webs of all shifts to a web `W` after the
quotient. -/
abbrev HomFromIdentity {ℓ : Labels m} (W : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ)) : Type :=
  DirectSum ℤ fun t => (Foam.toZero m).map (Foam.web [] t (wordAct_nil _)) ⟶ (Foam.toZero m).map W

/-- Each smoothing `s` of the crossings of a link diagram gives a web `W`, and after the quotient
`HOM(1_ℓ, W)` is free of rank `2` to the number of circles of `s`. -/
theorem rank_resolution {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Letter m)}
    {B : List (Block m)} (hB : Resolves ℓ w B) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (s : (linkDiagram ℓ w).State) :
    let W := Foam.web (resolve B (stateBit s)) 0 ((hB.wordAct_resolve _).trans hw)
    Module.Free ℤ (HomFromIdentity W) ∧
      Module.finrank ℤ (HomFromIdentity W) = 2 ^ Fintype.card ((linkDiagram ℓ w).Circle s) :=
  FurtherTheory.Sl2Foam.finrank_stateSpace_resolve h02 hB hw s

/-- The web `W` of a smoothing `s` has a foam `u` from the identity web and, up to sign, a dot on each
circle of `s`, such that after the quotient the foams `u` with one dot on each circle of a set and
none on the others are a basis of `HOM(1_ℓ, W)`. -/
theorem basis_resolution {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {w : List (Letter m)}
    {B : List (Block m)} (hB : Resolves ℓ w B) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (s : (linkDiagram ℓ w).State) :
    let v := resolve B (stateBit s)
    let hv : wordAct Rung.act v (some ℓ) = some ℓ := (hB.wordAct_resolve _).trans hw
    let Γ := (linkDiagram ℓ w).Circle s
    ∃ (u : Cell m) (dot : Γ → Cell m)
      (b : Module.Basis (Finset Γ) ℤ (HomFromIdentity (Foam.web v 0 hv))),
      (∀ c, ∃ (p q : List (Rung m)) (j : Fin m) (ε : ℤˣ), v = p ++ q ∧
        dot c = (ε : ℤ) • foamCell (some ℓ) p (.dot j) q) ∧
      ∀ L : List Γ, L.Nodup → ∃ h : u * (L.map dot).prod ∈ cellsDeg (some ℓ) [] v
          (2 * L.length - Fintype.card Γ - 0),
        b L.toFinset = DirectSum.of (fun t : ℤ => (Foam.toZero m).map
          (Foam.web [] t (wordAct_nil (some ℓ))) ⟶ (Foam.toZero m).map (Foam.web v 0 hv))
            (2 * L.length - Fintype.card Γ)
              ((Foam.toZero m).map₂ (FurtherTheory.FreeFoam.homOf h)) := by
  obtain ⟨u, dot, b, hdot, hb⟩ := FurtherNotions.Sl2Foam.exists_basis_resolve h02 hB hw s
  refine ⟨u, dot, b, fun c => ?_, hb⟩
  obtain ⟨p, q, -, j, ε, hv, -, -, h⟩ := hdot c
  exact ⟨p, q, j, ε, hv, h⟩

/-- After the quotient the foams of degree zero from the identity web to itself are the multiples
of the identity foam, each of them once. -/
theorem end_identity_web {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) :
    Function.Bijective fun k : ℤ => k • 𝟙 ((Foam.toZero m).map
      (Foam.web [] 0 (wordAct_nil _) : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ))) :=
  FurtherTheory.Sl2Foam.bijective_smul_id h02 0

/-- Every link diagram is drawn by a composite of ladders and Rickard complexes, and the complex of
graded groups `HOM(1_ℓ, -)` of its image under the foamation 2-functor and the quotient has the
Khovanov homology of the diagram. -/
theorem khovanov_homology (D : Diagram.PD) :
    ∃ (m : ℕ) (ℓ : Labels m) (w : List (Letter m)) (hℓ : IsClosedLabels ℓ)
      (hw : wordAct Letter.act w (some ℓ) = some ℓ), (linkDiagram ℓ w).Iso D ∧
        ∀ (o : (linkDiagram ℓ w).Orientation) (h k : ℤ),
          Nonempty (linkHomology hℓ w hw o h k ≃+
            KhovanovB.khovanovHomology (linkDiagram ℓ w) o h k) := by
  obtain ⟨m, ℓ, w, -, hℓ, hw, hD⟩ := exists_linkDiagram_iso D
  exact ⟨m, ℓ, w, hℓ, hw, hD, FurtherTheory.Sl2Homology.nonempty_equiv_khovanov hℓ w hw⟩

end

end FoamCat.Sl2.ParameterQuotientSanity
