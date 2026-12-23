/-
Diagrams on the cylinder over the chains of an edge that are constant at the ends.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.InfinityCat.BarResolution.Lift

/-!
# Diagrams on cylinders that are constant at the ends

A transformation of diagrams on the chains of elements of `[1]` that is an identity at both ends is
a diagram on the cylinder that is constant over the ends.

* `ComparisonTheorems.TCPresentation.exists_curry_eq_of_disjoint`: transformations that are identities
  over several disjoint parts of the shape.
* `ComparisonTheorems.TCPresentation.exists_curry_eq_of_ends`: the result.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite InfinityCat
open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst)

namespace ComparisonTheorems.TCPresentation

open Diagrams (restrictObj restrictMap)

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- A diagram on a product can be found from its diagram of diagrams and its restrictions to
disjoint subcomplexes of the first factor. -/
theorem exists_curry_eq_family {ι : Type*} (W : Diagram L (Diagrams K B)) {C : ι → K.Subcomplex}
    (hC : ∀ {i j} (e : K _⦋1⦌), e ∈ (C i).obj _ → e ∈ (C j).obj _ → i = j)
    {Z' : ∀ i, Diagram (tensorObj (C i).toSSet L) B}
    (h : ∀ i, curry (Z' i) = restrictDiagram (C i).ι W) :
    ∃ Z : Diagram (tensorObj K L) B, curry Z = W ∧
      ∀ i, Z.comap (whiskerRight (C i).ι L) = Z' i := by
  choose G' hG' using fun i => Choices.exists_uncurry_eq (Z' i) (h i)
  obtain ⟨G, hG⟩ := Choices.exists_eq_of_unique (W := W)
    (fun e _ _ a c => ∃ (i : ι) (h : e.edge ∈ (C i).obj (op ⦋1⦌)),
      c = ⟨(G' i).map (Choices.liftEdge e h) a, (G' i).iso (Choices.liftEdge e h) a⟩)
    (fun e _ _ _ _ _ ⟨i, h, hc⟩ ⟨j, h', hc'⟩ => by
      obtain rfl := hC _ h h'
      exact hc.trans hc'.symm)
    fun _ _ _ _ _ _ ⟨i, h, h'⟩ hc => (hc.eq_restrict (G' i) h).trans h'.symm
  exact ⟨G.uncurry, G.curry_uncurry, fun i => (congrArg Choices.uncurry (a₁ := G.restrict (C i).ι)
    (Choices.ext_mk fun e _ _ a => hG (e.map (C i).ι) a _ ⟨i, e.edge.2, rfl⟩)).trans (hG' i)⟩

/-- A transformation that is an identity over several disjoint parts of the shape is a diagram on
the cylinder that is constant over these parts. -/
theorem exists_curry_eq_of_disjoint {ι : Type*} {A : ι → SSet.{u}} (g : ∀ i, A i ⟶ K)
    [∀ i, Mono (g i)] (hg : ∀ {i j} (a : A i _⦋1⦌) (b : A j _⦋1⦌),
      (g i).app _ a = (g j).app _ b → i = j) {X Y : Diagrams K B} {σ : X ⟶ Y}
    (hσ : ∀ i, ∃ h, restrictMap (g i) σ = eqToHom h) :
    ∃ Z : Diagram (tensorObj K Δ[1]) B, curry Z = arrowDiagram σ ∧
      ∀ i, Z.comap (whiskerRight (g i) Δ[1]) = (X.as.comap (g i)).comap (fst (A i) Δ[1]) := by
  choose Z' h hZ' using fun i => exists_curry_eq_arrowDiagram (g i) _ (hσ i).choose_spec
  obtain ⟨Z, hZ, hZ''⟩ := exists_curry_eq_family (arrowDiagram σ)
    (C := fun i => Subcomplex.range (g i)) (fun e ⟨a, ha⟩ ⟨b, hb⟩ => hg a b (ha.trans hb.symm))
    (Z' := fun i => (Z' i).comap (whiskerRight (Subcomplex.range (g i)).ι Δ[1]))
    fun i => congrArg (restrictDiagram (Subcomplex.range (g i)).ι) (h i)
  exact ⟨Z, hZ, fun i => (congrArg (Diagram.comap (whiskerRight (Subcomplex.toRange (g i)) Δ[1]))
    (hZ'' i)).trans (hZ' i)⟩

/-! ### The ends of the edge -/

/-- The chains at an end of the edge are a part of its chains. -/
instance mono_endMap (i : Fin 2) : Mono (endMap.{u} i) := by
  let f := (DeltaN.lift.{u} 1).map fun _ : Fin 1 => SimplexCategory.δ i
  have key : ∀ x y : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌),
      (Over.map f).obj x = (Over.map f).obj y → x = y := by
    rintro ⟨x, ⟨⟨⟩⟩, a⟩ ⟨y, ⟨⟨⟩⟩, b⟩ h
    obtain rfl : x = y := congrArg Comma.left h
    injection h with _ _ h
    obtain rfl : a = b := funext fun j => (cancel_mono (SimplexCategory.δ i)).1 (congrFun h j)
    rfl
  have : (Over.map f).Faithful := ⟨fun {x y _ _} h => Over.OverMorphism.ext
    (congrArg (fun c : (Over.map f).obj x ⟶ (Over.map f).obj y => c.left) h)⟩
  exact mono_nerveMap_of_faithful (Over.map f).op fun x y h =>
    congrArg op (key x.unop y.unop (congrArg unop h))

/-- The ends of the edge have no chains in common. -/
theorem eq_of_endMap_eq {i j : Fin 2} (a b : (chainShape.{u} 0) _⦋1⦌)
    (h : (endMap i).app _ a = (endMap j).app _ b) : i = j := by
  have key (i : Fin 2) (a : (chainShape.{u} 0) _⦋1⦌) : chain ((chainShape.{u} 1).map
      (SimplexCategory.δ 1).op ((endMap i).app _ a)) 0 = i.succAbove (0 : Fin 1) := by
    rw [← NatTrans.naturality_apply]
    exact congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ _)
  have h' : i.succAbove (0 : Fin 1) = j.succAbove (0 : Fin 1) :=
    (key i a).symm.trans ((congrArg (fun e => chain ((chainShape.{u} 1).map
      (SimplexCategory.δ 1).op e) 0) h).trans (key j b))
  revert h'
  fin_cases i <;> fin_cases j <;> decide

/-- **A transformation that is an identity at both ends of the edge** is a diagram on the cylinder
that is constant over the ends. -/
theorem exists_curry_eq_of_ends {X Y : Diagrams (chainShape.{u} 1) B} {σ : X ⟶ Y}
    (hσ : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    ∃ Z : Diagram (tensorObj (chainShape.{u} 1) Δ[1]) B, curry Z = arrowDiagram σ ∧
      ∀ i, Z.comap (whiskerRight (endMap i) Δ[1]) = (X.as.comap (endMap i)).comap (fst _ Δ[1]) :=
  exists_curry_eq_of_disjoint endMap eq_of_endMap_eq hσ

end ComparisonTheorems.TCPresentation
