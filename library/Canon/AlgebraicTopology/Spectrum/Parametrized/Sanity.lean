import Canon.AlgebraicTopology.Spectrum.Parametrized
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.FunctorComplexVertex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for parametrized spectra

Over a space without points there is exactly one parametrized spectrum, over a point they are the
spectra, over a totally disconnected space the families of spectra indexed by its points, and
over two points the pairs, so that the two fibres are independent, while points joined by a path
have isomorphic fibres, so that over a path connected space they are not. A map of spaces pulls
parametrized spectra back, functorially, and the pullback of a spectrum along the map to the
point has that spectrum as each of its fibres.
-/

namespace TopCat.parametrizedSpectra.Sanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

/-- Parametrized spectra over `X` are the maps from the singular simplicial set of `X` to `Sp`. -/
noncomputable def vertexEquiv (X : TopCat.{u + 1}) :
    (TopCat.parametrizedSpectra.{u} X) _⦋0⦌ ≃ (TopCat.toSSet.obj X ⟶ SSet.infinityCategoryOfSpectra.{u}) :=
  ⟨SSet.homOfVertex, SSet.diagramVertex, SSet.diagramVertex_homOfVertex_eq,
    SSet.homOfVertex_diagramVertex_eq⟩

/-- The fibre of a parametrized spectrum at a point of the base. -/
noncomputable def fibre {X : TopCat.{u + 1}} (v : (TopCat.parametrizedSpectra.{u} X) _⦋0⦌)
    (x : X) : (SSet.infinityCategoryOfSpectra.{u}) _⦋0⦌ :=
  (SSet.homOfVertex v).app _ (TopCat.toSSetObj₀Equiv.symm x)

/-- The empty space has no singular simplices, so that there is one map out of its singular
simplicial set. -/
@[instance_reducible]
noncomputable def uniqueEmptyHom :
    Unique (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 2}) ⟶
      SSet.infinityCategoryOfSpectra.{u}) :=
  have he : ∀ n, IsEmpty ((TopCat.toSSet.obj (TopCat.of PEmpty.{u + 2})).obj n) := fun n =>
    ⟨fun x => ((TopCat.toSSetObjEquiv _ n x) ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩).elim⟩
  { default :=
      { app := fun n => TypeCat.ofHom fun x => ((he n).false x).elim
        naturality := fun n m φ => by
          ext x
          exact ((he n).false x).elim }
    uniq := fun f => by
      ext n x
      exact ((he n).false x).elim }

/-- Over the empty space there is exactly one parametrized spectrum, and over a point the
parametrized spectra are the spectra. -/
theorem unique_empty_and_point_equiv :
    Nonempty (Unique ((TopCat.parametrizedSpectra.{u} (TopCat.of PEmpty.{u + 2})) _⦋0⦌)) ∧
      Nonempty ((TopCat.parametrizedSpectra.{u} (TopCat.of PUnit.{u + 2})) _⦋0⦌ ≃
        (SSet.infinityCategoryOfSpectra.{u}) _⦋0⦌) := by
  refine ⟨⟨@Equiv.unique _ _ uniqueEmptyHom (vertexEquiv _)⟩, ?_⟩
  have hT : Limits.IsTerminal (TopCat.toSSet.obj (TopCat.of PUnit.{u + 2})) :=
    TopCat.isTerminalPUnit.isTerminalObj TopCat.toSSet
  exact ⟨(vertexEquiv _).trans (((hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).homCongr
    (Iso.refl _)).trans SSet.yonedaEquiv)⟩

/-- The degeneracy from the vertices to the simplices of dimension `n`. -/
def toZero (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n :=
  (SimplexCategory.isTerminalZero.from n.unop).op

/-- Maps out of a constant simplicial set on `S` are the functions from `S` to the vertices. -/
noncomputable def constHomEquiv (S : Type u) (Y : SSet.{u}) :
    ((Functor.const SimplexCategoryᵒᵖ).obj S ⟶ Y) ≃ (S → Y _⦋0⦌) where
  toFun f := f.app (op ⦋0⦌)
  invFun g :=
    { app := fun n => TypeCat.ofHom fun s => Y.map (toZero n) (g s)
      naturality := fun n m φ => by
        ext s
        change Y.map (toZero m) (g s) = Y.map φ (Y.map (toZero n) (g s))
        rw [← Functor.map_comp_apply]
        congr 2 }
  left_inv f := by
    ext n s
    change Y.map (toZero n) (f.app _ s) = f.app n s
    rw [← NatTrans.naturality_apply]
    rfl
  right_inv g := by
    funext s
    change Y.map (toZero _) (g s) = g s
    rw [show toZero (op ⦋0⦌) = 𝟙 _ from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)]
    simp

/-- Over a totally disconnected space a parametrized spectrum is a family of spectra indexed by
the points, its fibres. -/
theorem exists_equiv_families (X : TopCat.{u + 1}) [TotallyDisconnectedSpace X] :
    ∃ e : (TopCat.parametrizedSpectra.{u} X) _⦋0⦌ ≃
        (X → (SSet.infinityCategoryOfSpectra.{u}) _⦋0⦌),
      ∀ v x, e v x = fibre v x :=
  ⟨(vertexEquiv X).trans
    ((Iso.homCongr (TopCat.toSSetIsoConst X) (Iso.refl _)).trans (constHomEquiv _ _)),
    fun _ _ => rfl⟩

/-- Over two points the two fibres are independent. -/
theorem existsUnique_two_fibres (A B : (SSet.infinityCategoryOfSpectra.{u}) _⦋0⦌) :
    ∃! v : (TopCat.parametrizedSpectra.{u} (TopCat.of (ULift.{u + 1} Bool))) _⦋0⦌,
      fibre v (ULift.up false) = A ∧ fibre v (ULift.up true) = B := by
  obtain ⟨e, he⟩ := exists_equiv_families.{u} (TopCat.of (ULift.{u + 1} Bool))
  refine ⟨e.symm fun b => bif b.down then B else A, ⟨?_, ?_⟩, fun v hv => ?_⟩
  · rw [← he, e.apply_symm_apply]
    rfl
  · rw [← he, e.apply_symm_apply]
    rfl
  · refine e.injective (funext fun b => ?_)
    rw [e.apply_symm_apply, he]
    rcases b with ⟨_ | _⟩
    · exact hv.1
    · exact hv.2

/-- The pullback `f^* : Sp^Y ⟶ Sp^X` along a map of spaces `f : X ⟶ Y`. -/
noncomputable def pullback {X Y : TopCat.{u + 1}} (f : X ⟶ Y) :
    TopCat.parametrizedSpectra.{u} Y ⟶ TopCat.parametrizedSpectra.{u} X :=
  (pre (TopCat.toSSet.map f)).app SSet.infinityCategoryOfSpectra.{u}

/-- Pulling back along the identity does nothing, and pullbacks compose contravariantly. -/
theorem pullback_id_comp {X Y Z : TopCat.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback.{u} (𝟙 X) = 𝟙 _ ∧ pullback (f ≫ g) = pullback g ≫ pullback f := by
  constructor
  · rw [pullback, CategoryTheory.Functor.map_id, pre_id]
    rfl
  · rw [pullback, CategoryTheory.Functor.map_comp, pre_map]
    rfl

/-- Every spectrum gives, by pullback along the map to the point, a parametrized spectrum with
that spectrum as each fibre: the parametrized spectra are at least as many as the spectra over
every base with a point. -/
theorem exists_constant (X : TopCat.{u + 1}) (A : (SSet.infinityCategoryOfSpectra.{u}) _⦋0⦌) :
    ∃ v : (TopCat.parametrizedSpectra.{u} X) _⦋0⦌, ∀ x : X, fibre v x = A := by
  refine ⟨SSet.diagramVertex (SSet.const A), fun x => ?_⟩
  change (SSet.homOfVertex (SSet.diagramVertex (SSet.const A))).app _ _ = A
  rw [SSet.homOfVertex_diagramVertex_eq]
  change (SSet.infinityCategoryOfSpectra.{u}).map _ A = A
  rw [show (Opposite.unop (op ⦋0⦌)).const ⦋0⦌ 0 = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply]

/-- A path in `X` gives a map to the singular simplicial set from the coherent isomorphism: a
sequence of ends of the path goes to the affine simplex on those ends, followed by the path. -/
noncomputable def pathMap {X : TopCat.{u + 1}} {x y : X} (p : Path x y) :
    nerve (ULiftHom.{u + 1} (Codiscrete (ULift.{u + 1} Bool))) ⟶ TopCat.toSSet.obj X where
  app n := TypeCat.ofHom fun f => (TopCat.toSSetObjEquiv X n).symm
    ⟨fun s => p.extend ((stdSimplex.map (fun k => (f.obj k).objDown.as.down) s).1 true),
      p.continuous_extend.comp ((continuous_apply true).comp
        (continuous_subtype_val.comp (stdSimplex.continuous_map _)))⟩
  naturality n m φ := by
    ext f
    apply (TopCat.toSSetObjEquiv X m).injective
    ext s
    change p.extend ((stdSimplex.map (fun k => (f.obj (φ.unop.toOrderHom k)).objDown.as.down) s).1 true) =
      p.extend ((stdSimplex.map (fun k => (f.obj k).objDown.as.down)
        (stdSimplex.map φ.unop.toOrderHom s)).1 true)
    rw [stdSimplex.map_comp_apply]
    rfl

/-- The two ends of a path are isomorphic vertices of the singular simplicial set. -/
theorem vertexIso_of_path {X : TopCat.{u + 1}} {x y : X} (p : Path x y) :
    (TopCat.toSSet.obj X).VertexIso (TopCat.toSSetObj₀Equiv.symm x)
      (TopCat.toSSetObj₀Equiv.symm y) := by
  have hend : ∀ b : Bool, (pathMap p).app (op ⦋0⦌) (nerveEquiv.symm (ULiftHom.objUp.{u + 1} (Codiscrete.mk (ULift.up.{u + 1} b)))) =
      TopCat.toSSetObj₀Equiv.symm (bif b then y else x) := by
    intro b
    apply (TopCat.toSSetObjEquiv X _).injective
    ext s
    change p.extend ((stdSimplex.map (fun _ => b) s).1 true) = bif b then y else x
    have hs : stdSimplex.map (fun _ => b) s = stdSimplex.vertex b := by
      rw [Subsingleton.elim s (stdSimplex.vertex 0), stdSimplex.map_vertex]
    rw [hs]
    cases b <;> simp
  have h := SSet.nonempty_hoIso_map (pathMap p)
    ((SSet.nonempty_hoIso_nerve_iff
      (ULiftHom.objUp.{u + 1} (Codiscrete.mk (ULift.up.{u + 1} false)))
      (ULiftHom.objUp.{u + 1} (Codiscrete.mk (ULift.up.{u + 1} true)))).2
      ⟨ULiftHom.up.mapIso (Codiscrete.iso _ _)⟩)
  rw [hend false, hend true] at h
  exact h

/-- Joined points of the base have isomorphic fibres, so that over a path connected space all
the fibres of a parametrized spectrum are isomorphic: they are not arbitrary families. -/
theorem vertexIso_fibre_of_joined {X : TopCat.{u + 1}}
    (v : (TopCat.parametrizedSpectra.{u} X) _⦋0⦌) {x y : X} (h : Joined x y) :
    (SSet.infinityCategoryOfSpectra.{u}).VertexIso (fibre v x) (fibre v y) :=
  SSet.nonempty_hoIso_map (SSet.homOfVertex v) (vertexIso_of_path h.somePath)

/-- On a path connected base any two fibres of a parametrized spectrum are isomorphic. -/
theorem vertexIso_fibre_of_pathConnected (X : TopCat.{u + 1}) [PathConnectedSpace X]
    (v : (TopCat.parametrizedSpectra.{u} X) _⦋0⦌) (x y : X) :
    (SSet.infinityCategoryOfSpectra.{u}).VertexIso (fibre v x) (fibre v y) :=
  vertexIso_fibre_of_joined v (PathConnectedSpace.joined x y)

/-- Parametrized spectra form an ∞-category as soon as spectra do. -/
theorem quasicategory_parametrizedSpectra (X : TopCat.{u + 1})
    [(SSet.infinityCategoryOfSpectra.{u}).Quasicategory] :
    (TopCat.parametrizedSpectra.{u} X).Quasicategory :=
  inferInstanceAs (SSet.Quasicategory ((ihom (TopCat.toSSet.obj X)).obj _))

end TopCat.parametrizedSpectra.Sanity
