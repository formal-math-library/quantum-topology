/-
Diagrams on cylinders that are constant over a part of the shape.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.FixedEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Relative

/-!
# Diagrams on cylinders that are constant over a part of the shape

A transformation of diagrams that is an identity over a part of the shape is a diagram on the
cylinder that is constant over this part.

* `ComparisonTheorems.TCPresentation.curry_comap_fst`: a constant diagram on the cylinder is an identity.
* `ComparisonTheorems.TCPresentation.exists_curry_eq_left`: extension from a subcomplex of the first
  factor.
* `ComparisonTheorems.TCPresentation.exists_curry_eq_arrowDiagram`: the result.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite stdSimplex
open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]

/-- The diagram on a cylinder that is constant in the second factor is an identity. -/
theorem curry_comap_fst (X : Diagrams K B) :
    curry (X.as.comap (fst K Δ[1])) = arrowDiagram (𝟙 X) := by
  have h := curry_comap (X.as.comap (fst K Δ[0])) (SSet.const (obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[0])
  refine h.symm.trans (ext_of_lt (fun a => ?_) (fun {a b} h h' => ?_) fun _ _ h h' => by omega)
  · fin_cases a <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    exact heq_of_eq ((curry (X.as.comap (fst K Δ[0]))).map_id _)

/-- The restriction of the diagram of a transformation. -/
theorem restrictDiagram_arrowDiagram {A : SSet.{u}} (g : A ⟶ K) {X Y : Diagrams K B} (σ : X ⟶ Y) :
    restrictDiagram g (arrowDiagram σ) = arrowDiagram (Diagrams.restrictMap g σ) := by
  refine ext_of_lt (fun a => ?_) (fun {a b} h h' => ?_) fun _ _ h h' => by omega
  · fin_cases a <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

/-- The diagram of an equality is that of an identity. -/
theorem arrowDiagram_eqToHom {x y : B} (h : x = y) :
    (arrowDiagram (eqToHom h) : Diagram (Δ[1] : SSet.{u}) B) = arrowDiagram (𝟙 x) := by
  subst h
  rfl

/-- A diagram on a product can be found from its diagram of diagrams and its restriction to a
subcomplex of the first factor. -/
theorem exists_curry_eq_left (W : Diagram L (Diagrams K B)) {C : K.Subcomplex}
    {Z' : Diagram (tensorObj C.toSSet L) B} (h : curry Z' = restrictDiagram C.ι W) :
    ∃ Z : Diagram (tensorObj K L) B, curry Z = W ∧ Z.comap (whiskerRight C.ι L) = Z' := by
  obtain ⟨G', rfl⟩ := Choices.exists_uncurry_eq Z' h
  obtain ⟨G, hG⟩ := Choices.exists_eq_of_unique (W := W)
    (fun e _ _ a c => ∃ h : e.edge ∈ C.obj (op ⦋1⦌),
      c = ⟨G'.map (Choices.liftEdge e h) a, G'.iso (Choices.liftEdge e h) a⟩)
    (fun _ _ _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => h.trans h'.symm)
    fun _ _ _ _ _ _ ⟨h, h'⟩ hc => (hc.eq_restrict G' h).trans h'.symm
  exact ⟨G.uncurry, G.curry_uncurry, congrArg Choices.uncurry (a₁ := G.restrict C.ι)
    (Choices.ext_mk fun e _ _ a => hG (e.map C.ι) a _ ⟨e.edge.2, rfl⟩)⟩

/-- **A transformation that is an identity over a part of the shape is a diagram on the cylinder
that is constant over this part.** -/
theorem exists_curry_eq_arrowDiagram {A : SSet.{u}} (g : A ⟶ K) [Mono g] {X Y : Diagrams K B}
    {σ : X ⟶ Y} (h : Diagrams.restrictObj g X = Diagrams.restrictObj g Y)
    (hσ : Diagrams.restrictMap g σ = eqToHom h) :
    ∃ Z : Diagram (tensorObj K Δ[1]) B, curry Z = arrowDiagram σ ∧
      Z.comap (whiskerRight g Δ[1]) = (X.as.comap g).comap (fst A Δ[1]) := by
  let r := Subcomplex.range g
  let e : (r : SSet.{u}) ⟶ A := inv (Subcomplex.toRange g)
  have he : e ≫ g = r.ι := (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι g).symm
  have key : curry ((X.as.comap r.ι).comap (fst (r : SSet.{u}) Δ[1])) =
      restrictDiagram r.ι (arrowDiagram σ) := by
    refine (curry_comap_fst (Diagrams.restrictObj r.ι X)).trans ?_
    rw [← he]
    exact (restrictDiagram_arrowDiagram e (𝟙 (Diagrams.restrictObj g X))).symm.trans
      (congrArg (restrictDiagram e) ((arrowDiagram_eqToHom h).symm.trans
        ((congrArg arrowDiagram hσ.symm).trans (restrictDiagram_arrowDiagram g σ).symm)))
  obtain ⟨Z, hZ, hZ'⟩ := exists_curry_eq_left (arrowDiagram σ) key
  exact ⟨Z, hZ, congrArg (Diagram.comap (whiskerRight (Subcomplex.toRange g) Δ[1])) hZ'⟩

end ComparisonTheorems.TCPresentation
