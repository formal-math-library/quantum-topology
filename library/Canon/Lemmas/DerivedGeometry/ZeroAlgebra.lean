import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# The final animated algebra and the points of derived stacks over it

The constant functor at the point is an animated algebra, the zero algebra, and it is strongly
final.  So it is the product of no animated algebras, and a derived stack has, over it, a
connected and nonempty space of points.

## Main results

* `DerivedGeometry.exists_isStronglyFinal_animatedAlgebras`: animated algebras have a final one;
* `DerivedGeometry.IsDerivedStack.exists_point_over`: a derived stack has a point over it;
* `DerivedGeometry.IsDerivedStack.nonempty_edge_over`: any two such points are joined.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- The constant diagram at a strongly final vertex is strongly final in every full part of the
diagrams that contains it. -/
theorem isStronglyFinal_fullSubcomplex_const {K C : SSet.{u}} {t : C _⦋0⦌}
    (ht : IsStronglyFinal t) (P : Set (((ihom K).obj C) _⦋0⦌))
    (x : (fullSubcomplex ((ihom K).obj C) P : SSet.{u}) _⦋0⦌)
    (hx : x.1 = diagramVertex (SSet.const t : K ⟶ C)) : IsStronglyFinal x :=
  isStronglyFinal_fullSubcomplex_of_app P x fun a => by
    rw [hx, homOfVertex_diagramVertex_eq, InitialVertex.const_app_zero]
    exact ht

end InfinityCat

namespace SSet

variable {B : SSet.{u}}

/-- A left fibration that is local along a map out of a simplicial set without vertices has
extensions of all families of points over the target along every monomorphism of parameters. -/
theorem IsLocalAlong.exists_extension_of_isEmpty {T T' : Over B} {g : T ⟶ T'} [Mono g.left]
    [IsEmpty (T.left _⦋0⦌)] {W : Over B} (hW : leftFibrations W.hom) (h : IsLocalAlong g W)
    {P Q : SSet.{u}} (a : P ⟶ Q) [Mono a] (u : T'.left ⊗ P ⟶ W.left)
    (hu : u ≫ W.hom = fst _ _ ≫ T'.hom) :
    ∃ w : T'.left ⊗ Q ⟶ W.left, w ≫ W.hom = fst _ _ ≫ T'.hom ∧ (T'.left ◁ a) ≫ w = u := by
  have : IsEmpty ((T.left ⊗ Q) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (T.left _⦋0⦌ × Q _⦋0⦌))
  have : IsEmpty ((T.left ⊗ P) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (T.left _⦋0⦌ × P _⦋0⦌))
  obtain ⟨v⟩ := nonempty_hom_of_isEmpty (X := T.left ⊗ Q) W.left
  obtain ⟨w, hw, hwu, -⟩ := LeftLocalization.exists_extension
    ((isLocalAlong_iff_restricts g hW).1 h a ‹Mono a›) u v hu (hom_ext_of_isEmpty_vertex _ _)
    (hom_ext_of_isEmpty_vertex _ _)
  exact ⟨w, hw, hwu⟩

end SSet

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The constant functor at the point preserves finite products. -/
theorem isProductPreservingAlgebra_const_point :
    IsProductPreservingAlgebra k
      (SSet.const SSet.kanComplexNerve.point.{u} :
        opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) := by
  have h : ∀ a, IsTerminal (spaceAt (SSet.const SSet.kanComplexNerve.point.{u} :
      opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) a) := fun a => by
    rw [spaceAt]
    exact SSet.stdSimplex.isTerminalObj₀
  refine ⟨?_, fun R S => ?_⟩
  · have : IsIso (toUnit (spaceAt (SSet.const SSet.kanComplexNerve.point.{u} :
        opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) ⟨0⟩)) :=
      isIso_of_isTerminal (h _) isTerminalTensorUnit _
    exact isHomotopyEquivalence_of_isIso _
  · let p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u} :=
      SSet.const SSet.kanComplexNerve.point.{u}
    have : IsIso (lift (spaceMap p (R.inl S)) (spaceMap p (R.inr S))) :=
      ⟨fst _ _ ≫ (h R).from _, (h _).hom_ext _ _,
        CartesianMonoidalCategory.hom_ext _ _ ((h _).hom_ext _ _) ((h _).hom_ext _ _)⟩
    exact isHomotopyEquivalence_of_isIso _

/-- There is a final animated algebra. -/
theorem exists_isStronglyFinal_animatedAlgebras :
    ∃ Z : (animatedAlgebras k) _⦋0⦌, IsStronglyFinal Z := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine ⟨⟨diagramVertex (SSet.const SSet.kanComplexNerve.point.{u}), ?_⟩,
    isStronglyFinal_fullSubcomplex_const
      ((isStronglyFinal_iff_isHomTerminal _).2 SSet.isHomTerminal_pt.{u}) _ _ rfl⟩
  rw [vertex_mem_fullSubcomplex_iff]
  change IsProductPreservingAlgebra k _
  rw [homOfVertex_diagramVertex_eq]
  exact isProductPreservingAlgebra_const_point k

instance : IsEmpty ((nerve (Discrete (ULift.{u + 1} (Fin 0)))ᵒᵖ : SSet.{u + 1}) _⦋0⦌) :=
  ⟨fun x => isEmptyElim (x.obj 0).unop.as.down⟩

instance : IsEmpty ((nerve (Discrete (ULift.{u + 1} (Fin 0))) : SSet.{u + 1}) _⦋0⦌) :=
  ⟨fun x => isEmptyElim (x.obj 0).as.down⟩

variable {k}

/-- A final animated algebra is the product of no animated algebras. -/
theorem isProductDiagram_zero {Z : (animatedAlgebras k) _⦋0⦌} (hZ : IsStronglyFinal Z) :
    IsProductDiagram
      (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ animatedAlgebras k) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (animatedAlgebras k).op := SSet.JoyalHorn.quasicategory_op
  rw [IsProductDiagram, isColimitCocone_iff_isStronglyInitial_of_isEmpty]
  have e : (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ animatedAlgebras k).app (op ⦋0⦌)
      (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} 0))) = Z :=
    InitialVertex.const_app_zero _ _
  exact e.symm ▸ (isStronglyFinal_iff_isStronglyInitial_op Z).1 hZ

/-- The inclusion of no factors into the cone of an empty product. -/
abbrev emptyProductInclusion (Z : (animatedAlgebras k) _⦋0⦌) :
    Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 0)))).op ≫
        (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ animatedAlgebras k)) ⟶
      Over.mk (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ animatedAlgebras k) :=
  Over.homMk (nerveMap WithTerminal.incl.op) rfl

instance (Z : (animatedAlgebras k) _⦋0⦌) :
    IsEmpty ((Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 0)))).op ≫
      (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ animatedAlgebras k))).left _⦋0⦌) :=
  ⟨fun x => isEmptyElim (x.obj 0).unop.as.down⟩

instance (Z : (animatedAlgebras k) _⦋0⦌) : Mono (emptyProductInclusion Z).left := by
  have : Mono (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 0)))).op) :=
    SSet.mono_nerveMap_of_injective _ (fun a => isEmptyElim a.unop.as.down)
  exact this

variable {Y : Over (animatedAlgebras k)}

/-- A derived stack has a point over a final animated algebra. -/
theorem IsDerivedStack.exists_point_over (hY : IsDerivedStack Y)
    {Z : (animatedAlgebras k) _⦋0⦌} (hZ : IsStronglyFinal Z) :
    ∃ y : Y.left _⦋0⦌, Y.hom.app _ y = Z := by
  have : IsEmpty (((nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}) ⊗
      ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})) _⦋0⦌) :=
    ⟨fun x => x.2.2⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty
    (X := (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}) ⊗
      ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})) Y.left
  obtain ⟨w, hw, -⟩ := SSet.IsLocalAlong.exists_extension_of_isEmpty
    (g := emptyProductInclusion Z) hY.1 (hY.2.1 0 _ (isProductDiagram_zero hZ))
    (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι e
    (@hom_ext_of_isEmpty_vertex _ _ this _ _)
  let s : (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (op WithTerminal.star)
  refine ⟨w.app _ (s, stdSimplex.obj₀Equiv.symm 0), ?_⟩
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) (s, stdSimplex.obj₀Equiv.symm 0)) hw).trans
    (InitialVertex.const_app_zero _ _)

/-- Two points of a derived stack over a final animated algebra are joined by an edge. -/
theorem IsDerivedStack.nonempty_edge_over (hY : IsDerivedStack Y)
    {Z : (animatedAlgebras k) _⦋0⦌} (hZ : IsStronglyFinal Z) {y₀ y₁ : Y.left _⦋0⦌}
    (h₀ : Y.hom.app _ y₀ = Z) (h₁ : Y.hom.app _ y₁ = Z) : Nonempty (SSet.Edge y₀ y₁) := by
  obtain ⟨f, hf⟩ := exists_hom_boundaryInterval
    (Q := (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1})) (SSet.const y₀) (SSet.const y₁)
  have hfY : f ≫ Y.hom = fst _ _ ≫ SSet.const Z := by
    ext m x
    change Y.hom.app m (f.app m x) = _
    rw [hf]
    split_ifs
    · exact (congrArg (fun φ => φ.app m x.1) (SSet.const_comp y₀ Y.hom)).trans (by rw [h₀])
    · exact (congrArg (fun φ => φ.app m x.1) (SSet.const_comp y₁ Y.hom)).trans (by rw [h₁])
  obtain ⟨w, -, hwf⟩ := SSet.IsLocalAlong.exists_extension_of_isEmpty
    (g := emptyProductInclusion Z) hY.1 (hY.2.1 0 _ (isProductDiagram_zero hZ))
    (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι f hfY
  let s : (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (op WithTerminal.star)
  let e : (Δ[1] : SSet.{u + 1}) ⟶ Y.left := lift (SSet.const s) (𝟙 _) ≫ w
  have he : ∀ i : Fin 2, e.app _ (stdSimplex.obj₀Equiv.symm i) =
      if i = 0 then y₀ else y₁ := fun i => by
    change w.app _ ((SSet.const s : (Δ[1] : SSet.{u + 1}) ⟶ _).app _ _, _) = _
    rw [InitialVertex.const_app_zero]
    let z : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [boundary_obj_eq_univ 0 1 one_pos]
      exact Set.mem_univ _⟩
    have h' : w.app _ (s, z.1) = f.app _ (s, z) :=
      congrArg (fun φ : (Over.mk (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ _)).left ⊗
        (∂Δ[1] : SSet.{u + 1}) ⟶ Y.left => φ.app (op ⦋0⦌) (s, z)) hwf
    refine h'.trans ((hf _ _).trans ?_)
    fin_cases i
    · simp only [z, Fin.zero_eta, Fin.isValue]
      exact (if_pos rfl).trans (InitialVertex.const_app_zero _ _)
    · simp only [z, Fin.mk_one, Fin.isValue]
      exact (if_neg (by decide)).trans
        ((InitialVertex.const_app_zero _ _).trans (if_neg (by decide)).symm)
  refine ⟨SSet.Edge.mk (yonedaEquiv e) ?_ ?_⟩
  · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (he 0).trans (if_pos rfl)
  · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (he 1).trans (if_neg (by decide))

end DerivedGeometry
