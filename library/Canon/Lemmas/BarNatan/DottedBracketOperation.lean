/-
The Khovanov complex over dotted cobordisms of a tangle diagram placed into an arc diagram.
-/
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieSameCurveNat
import Canon.Lemmas.BarNatan.PlanarUnit

/-!
# The Khovanov complex over dotted cobordisms of a composite tangle diagram

Let `D` be an oriented planar arc diagram and let `T i` be oriented tangle diagrams placed into
its holes.  The Khovanov complex over dotted cobordisms of the composite diagram is isomorphic,
as a formal complex over the dotted cobordisms of degree `0` between smoothings with degree
shifts, to the complex that the operation `BarNatan.ArcDiagram.shiftedDotOp` of `D` makes of the
Khovanov complexes over dotted cobordisms of the `T i`: this is Theorem 2, part 3, of Bar-Natan,
*Khovanov's homology for tangles and cobordisms*, for the category `Cob³•/l` of Section 11.2 and
with the gradings of Section 6.

The proof follows the one for the bracket over `Cob³/l`
(`BarNatan.ArcDiagram.nonempty_bracket_wireActOriented_iso`).  The Khovanov complex over dotted
cobordisms of a diagram with `n₊` positive and `n₋` negative crossings is the formal complex of
its cube of smoothings over the dotted cobordisms of degree `0`, in which the smoothing of a
state of height `h` is shifted by `h + n₊ - 2 n₋` (`BarNatan.dottedKhovanovComplexIso`).  The
cube of the composite diagram is, up to the renaming of its coordinates, isomorphic to the cube
that the operation of `D` makes of the cubes of the pieces.  At a vertex the two smoothings
differ by a renaming of their loops, whose product cobordism has degree `0`, and the heights of
the states and the numbers of positive and of negative crossings add up, so that the two shifts
agree (`BarNatan.ArcDiagram.dottedActCubeIso`).  These isomorphisms commute with the saddles
along the edges, because planar composition of cobordisms is associative and does not depend on
the numbering of the holes, up to the renaming of loops
(`BarNatan.ArcDiagram.dottedActCubeIso_comm`).

## Main results

* `BarNatan.dottedKhovanovComplexIso`: the Khovanov complex over dotted cobordisms is the formal
  complex of a cube.
* `BarNatan.ArcDiagram.nonempty_dottedCubeComplex_act_iso`: the formal complex of the cube of a
  composite diagram is the operation applied to the formal complexes of the cubes of the pieces.
* `BarNatan.ArcDiagram.nonempty_dottedKhovanovComplex_wireActOriented_iso`: the Khovanov complex
  over dotted cobordisms of a composite diagram is the operation applied to the Khovanov
  complexes over dotted cobordisms of the pieces.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R] {k : ℕ}

namespace TangleDiagram

/-- The cobordism between two states of a tangle diagram that are equal, or joined by an edge of
the cube, lowers the height of the state by its degree: it is a product cobordism, of degree
`0`, or a saddle, of degree `-1`. -/
theorem degree_cubeCob_of_eq_or_isCubeEdge (T : TangleDiagram k) {u u' : T.State}
    (h : u = u' ∨ IsCubeEdge u u') :
    (T.cubeCob u u').degree = (cubeHeight u : ℤ) - cubeHeight u' := by
  rcases h with rfl | h
  · rw [T.degree_cubeCob, sub_self]
    exact Finset.sum_eq_zero fun c _ => if_pos rfl
  · exact T.degree_cubeCob_of_isCubeEdge h

/-- The smoothing of a tangle diagram in the state `u`, with its grading shifted up by the height
of `u` plus a constant `c`. -/
noncomputable abbrev dottedVertex (T : TangleDiagram k) (c : ℤ) (u : T.State) :
    ShiftedDotted R k :=
  ShiftedDotted.of R (T.smoothing u) (cubeHeight u + c)

/-- The class of the cobordism between two smoothings of a tangle diagram, without dots, is of
degree `0` between the smoothings shifted by the heights of the states, when the cobordism
lowers the height by its degree. -/
theorem homMk_cubeCob_mem_shiftedHom (T : TangleDiagram k) (c : ℤ) {u u' : T.State}
    (h : (T.cubeCob u u').degree = (cubeHeight u : ℤ) - cubeHeight u') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob u u')) ∈
      Cob3Dotl.shiftedHom R (T.dottedVertex R c u).obj (T.dottedVertex R c u').obj := by
  have h1 := Cob3Dotl.homMk_mem_homogeneous (R := R)
    (DottedCobordism.ofCobordism (T.cubeCob u u'))
  rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism, h,
    ← add_sub_add_right_eq_sub (cubeHeight u : ℤ) (cubeHeight u') c] at h1
  exact h1

/-- The cube of a tangle diagram over the dotted cobordisms of degree `0`, the smoothing of a
state being shifted by the height of the state plus `c`: between two states that are equal or
joined by an edge, the class of the cobordism `cubeCob` without dots, the identity or a saddle;
zero between two states for which this cobordism does not lower the height by its degree. -/
noncomputable def dottedEdge (T : TangleDiagram k) (c : ℤ) (u u' : T.State) :
    T.dottedVertex R c u ⟶ T.dottedVertex R c u' :=
  if h : (T.cubeCob u u').degree = (cubeHeight u : ℤ) - cubeHeight u' then
    ShiftedDotted.homMk R _ (T.homMk_cubeCob_mem_shiftedHom R c h)
  else 0

/-- Between two states that are equal or joined by an edge, the cube over the dotted cobordisms
of degree `0` has the class of the cobordism of the cube of the diagram, without dots. -/
theorem forget_map_dottedEdge (T : TangleDiagram k) (c : ℤ) {u u' : T.State}
    (h : u = u' ∨ IsCubeEdge u u') :
    (ShiftedDotted.forget R k).map (T.dottedEdge R c u u') =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob u u')) :=
  congrArg (ShiftedDotted.forget R k).map (dif_pos (T.degree_cubeCob_of_eq_or_isCubeEdge h))

/-- The functor to dotted cobordisms sends the maps of the cube of a tangle diagram to the
classes of their cobordisms without dots. -/
theorem toDotted_map_cubeEdgeMap (T : TangleDiagram k) (u u' : T.State) :
    (Cob3l.toDotted R k).map (T.cubeEdgeMap u u') =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob u u')) :=
  Cob3l.toDotted_map_homMk R _

/-- The cube of a tangle diagram over the dotted cobordisms of degree `0` is commutative: the
cube of the diagram is, and the functor to dotted cobordisms carries it over. -/
theorem isCommCube_dottedEdge (T : TangleDiagram k) (c : ℤ) : IsCommCube (T.dottedEdge R c) := by
  intro s s₁ s₂ t h₁ h₂ h₃ h₄
  refine (ShiftedDotted.forget R k).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, T.forget_map_dottedEdge R c (Or.inr h₁),
    T.forget_map_dottedEdge R c (Or.inr h₂), T.forget_map_dottedEdge R c (Or.inr h₃),
    T.forget_map_dottedEdge R c (Or.inr h₄)]
  have h := congrArg (Cob3l.toDotted R k).map
    (T.isCommCube_cubeEdgeMap_of_isDrawable.1 s s₁ s₂ t h₁ h₂ h₃ h₄)
  rw [Functor.map_comp, Functor.map_comp, T.toDotted_map_cubeEdgeMap R,
    T.toDotted_map_cubeEdgeMap R, T.toDotted_map_cubeEdgeMap R, T.toDotted_map_cubeEdgeMap R] at h
  exact h

/-- The map of the cube of a tangle diagram over the dotted cobordisms of degree `0` from a
state to itself is the identity. -/
theorem dottedEdge_self (T : TangleDiagram k) (c : ℤ) (u : T.State) :
    T.dottedEdge R c u u = 𝟙 _ := by
  refine (ShiftedDotted.forget R k).map_injective
    ((T.forget_map_dottedEdge R c (Or.inl rfl)).trans ?_)
  have h := congrArg (Cob3l.toDotted R k).map (T.isCommCube_cubeEdgeMap_of_isDrawable.2 u)
  rw [T.toDotted_map_cubeEdgeMap R] at h
  exact h.trans ((Cob3l.toDotted R k).map_id _)

end TangleDiagram

namespace ShiftedDotted

/-- The identity of an object of `Cob³•/l`, as an isomorphism between its copies with two equal
degree shifts. -/
noncomputable def isoOfEq (X : Cob3Dotl R k) {m m' : ℤ} (h : m = m') :
    (⟨⟨X, m⟩⟩ : ShiftedDotted R k) ≅ ⟨⟨X, m'⟩⟩ where
  hom := homMk R (𝟙 X) (h ▸ Cob3Dotl.id_mem_shiftedHom _)
  inv := homMk R (𝟙 X) (h ▸ Cob3Dotl.id_mem_shiftedHom _)
  hom_inv_id := WideSubcategory.hom_ext _ (Category.id_comp (𝟙 X))
  inv_hom_id := WideSubcategory.hom_ext _ (Category.id_comp (𝟙 X))

end ShiftedDotted

section Complex

variable {s : List Bool}

/-- The entries of the differentials of the Khovanov complex over dotted cobordisms are the
signed edge maps of the cube of the diagram over the dotted cobordisms of degree `0`, whatever
the constant in the shifts of that cube: up to sign the class of a saddle without dots, or
zero. -/
theorem forget_map_dottedKhovanovComplex_d (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (c j : ℤ)
    (a : Fin (cubeLayer T.Crossing T.numNegative j).card)
    (b : Fin (cubeLayer T.Crossing T.numNegative (j + 1)).card) :
    (ShiftedDotted.forget R s.length).map
        (((dottedKhovanovComplex R T lo so).obj.d j (j + 1) : Mat_.Hom _ _) a b) =
      (ShiftedDotted.forget R s.length).map
        (cubeEdge (T.toTangleDiagram.dottedEdge R c) lo (cubeVertex so T.numNegative j a)
          (cubeVertex so T.numNegative (j + 1) b)) := by
  have hd : (dottedBracketComplex R T lo so).d j (j + 1) =
      (Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.map
        (cubeD T.cubeFreeMap lo so T.numNegative j) := by
    change (Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.map
      ((khovanovBracket T lo so).obj.d j (j + 1)) = _
    exact congrArg _ (CochainComplex.of_d _ _ _)
  refine (ShiftedDotted.shiftComplex_d R (dottedBracketComplex R T lo so) _
    (dottedBracketComplex_d_mem_shiftedHom R T lo so) j a b).trans ?_
  rw [hd]
  change (Free.lift ℤ (Cob3.toDotl R s.length)).map
    (cubeEdge T.cubeFreeMap lo (cubeVertex so T.numNegative j a)
      (cubeVertex so T.numNegative (j + 1) b)) = _
  unfold cubeEdge
  split_ifs with h
  · rw [Functor.map_zsmul, Functor.map_zsmul,
      T.toTangleDiagram.forget_map_dottedEdge R c (Or.inr h)]
    exact congrArg _ (Cob3.lift_toDotl_freeMk R _)
  · rw [Functor.map_zero, Functor.map_zero]
    rfl

/-- **The Khovanov complex over dotted cobordisms is the formal complex of a cube.**  The
Khovanov complex over dotted cobordisms of an oriented tangle diagram with `n₊` positive and
`n₋` negative crossings is isomorphic to the formal complex of the cube of the diagram over the
dotted cobordisms of degree `0`, in which the smoothing of a state of height `h` is shifted by
`h + n₊ - 2 n₋`, with the heights lowered by `n₋`: a state of height `h` sits in homological
degree `r = h - n₋`, where the Khovanov complex shifts it by `r + n₊ - n₋`. -/
noncomputable def dottedKhovanovComplexIso (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    dottedKhovanovComplex R T lo so ≅
      (⟨cubeComplex (T.toTangleDiagram.dottedEdge R (T.numPositive - 2 * T.numNegative))
          (T.toTangleDiagram.isCommCube_dottedEdge R _) lo so T.numNegative,
        finiteLength_cubeComplex _ _ lo so _⟩ : Kom (Mat_ (ShiftedDotted R s.length))) :=
  ObjectProperty.isoMk _ (complexIsoOfEquiv (fun j => Equiv.refl _)
    (fun j a => ShiftedDotted.isoOfEq R
      (Cob3Dotl.of R (T.smoothing (cubeVertex so T.numNegative j a))) (by
        have h := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so (T.numNegative : ℤ) j a)
        change j + (T.numPositive : ℤ) - T.numNegative =
          (cubeHeight (cubeVertex so (T.numNegative : ℤ) j a) : ℤ) +
            (T.numPositive - 2 * T.numNegative)
        rw [h]
        ring))
    (fun j a b => by
      refine (ShiftedDotted.forget R s.length).map_injective ?_
      have hL : ((cubeComplex (T.toTangleDiagram.dottedEdge R (T.numPositive - 2 * T.numNegative))
          (T.toTangleDiagram.isCommCube_dottedEdge R _) lo so T.numNegative).d j (j + 1) :
            Mat_.Hom _ _) a b =
          cubeEdge (T.toTangleDiagram.dottedEdge R (T.numPositive - 2 * T.numNegative)) lo
            (cubeVertex so T.numNegative j a) (cubeVertex so T.numNegative (j + 1) b) :=
        congrFun (congrFun (cubeComplex_d _ _ lo so _ j) a) b
      refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (Functor.map_comp _ _ _).symm)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (forget_map_dottedKhovanovComplex_d R T lo so _ j a b).trans
        (congrArg (ShiftedDotted.forget R s.length).map hL.symm)))

end Complex

/-- The classes of two cobordisms without dots compose to the class of their composite. -/
theorem Cob3Dotl.homMk_ofCobordism_comp {O O' O'' : Smoothing k} (C : Cobordism O O')
    (C' : Cobordism O' O'') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ≫
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism C') =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (C.comp C')) :=
  (Cob3Dotl.homMk_comp R _ _).trans
    (congrArg (Cob3Dotl.homMk R) (DottedCobordism.ofCobordism_comp _ _).symm)

section Act

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
  (T : ∀ i, TangleDiagram (ks i)) (c : Fin d → ℤ)

/-- Along an edge, the cube that the operation of an arc diagram makes of the cubes of tangle
diagrams over the dotted cobordisms of degree `0` has the class of the cobordism obtained by
placing the cobordisms of the cubes of the diagrams into the holes, without dots. -/
theorem ArcDiagram.forget_map_operationCubeEdge_dottedEdge
    {s t : (Σ i, Fin (T i).numCrossings) → Bool} (h : IsCubeEdge s t) :
    (ShiftedDotted.forget R k).map (operationCubeEdge (D.shiftedDotOp (R := R) hD)
        (fun i => (T i).dottedEdge R (c i)) s t) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism
        (D.map fun i => (T i).cubeCob (cubeSlice s i) (cubeSlice t i))) := by
  have hg : ((fun i => (ShiftedDotted.forget R (ks i)).map
        ((T i).dottedEdge R (c i) (cubeSlice s i) (cubeSlice t i))) :
        ∀ i, Cob3Dotl.of R ((T i).smoothing (cubeSlice s i)) ⟶
          Cob3Dotl.of R ((T i).smoothing (cubeSlice t i))) =
      fun i => Cob3Dotl.homMk R (DottedCobordism.ofCobordism
        ((T i).cubeCob (cubeSlice s i) (cubeSlice t i))) :=
    funext fun i => (T i).forget_map_dottedEdge R (c i) (h.cubeSlice i)
  exact (congrArg (D.dotlMap R hD (X := fun i => Cob3Dotl.of R ((T i).smoothing (cubeSlice s i)))
      (Y := fun i => Cob3Dotl.of R ((T i).smoothing (cubeSlice t i)))) hg).trans
    ((D.dotlMap_homMk R hD fun i => DottedCobordism.ofCobordism
        ((T i).cubeCob (cubeSlice s i) (cubeSlice t i))).trans
      (congrArg (Cob3Dotl.homMk R) (D.dotMap_ofCobordism _)))

/-- The shifts of the smoothings of the pieces of a composite tangle diagram in a state add up
to the shift of the smoothing of the composite diagram: the heights of the states of the pieces
add up to the height of the state. -/
theorem ArcDiagram.sum_cubeHeight_cubeSlice_add (s : (Σ i, Fin (T i).numCrossings) → Bool) :
    ∑ i, ((cubeHeight (cubeSlice s i) : ℤ) + c i) =
      (cubeHeight (cubeReindex (D.actCrossingEquiv hD T) s) : ℤ) + ∑ i, c i := by
  have h1 : cubeHeight s = ∑ i, cubeHeight (cubeSlice s i) := cubeHeight_cubeJoin (cubeSlice s)
  rw [cubeHeight_cubeReindex, h1, Nat.cast_sum, Finset.sum_add_distrib]

/-- The isomorphism, at a vertex, between the cube that the operation of an arc diagram makes of
the cubes of tangle diagrams over the dotted cobordisms of degree `0` and the cube of the
composite tangle diagram: the product cobordism of the renaming of the loops of the smoothing,
first from the smoothings placed in two stages to the smoothings placed into the substituted
diagram, then to the substituted diagram with its holes renumbered.  Its degree is `0` and the
two shifts agree. -/
noncomputable def ArcDiagram.dottedActCubeIso (s : (Σ i, Fin (T i).numCrossings) → Bool) :
    operationCubeObj (D.shiftedDotOp (R := R) hD) (fun i => (T i).dottedVertex R (c i)) s ≅
      (D.wireAct hD T).dottedVertex R (∑ i, c i) (cubeReindex (D.actCrossingEquiv hD T) s) :=
  ShiftedDotted.isoOfIso R
      (nestIso D (fun i => (T i).arcs) (fun i => (T i).planar.smoothing_pair) hD.smoothing_pair
        (hD.subst fun i => (T i).planar).smoothing_pair (ArcDiagram.actSmoothing T s)) rfl ≪≫
    ShiftedDotted.isoOfIso R
      (reindexIso finSigmaFinEquiv (D.subst fun i => (T i).arcs)
        (ArcDiagram.actSmoothing T s)).symm
      (D.sum_cubeHeight_cubeSlice_add hD T c s)

/-- The isomorphisms `ArcDiagram.dottedActCubeIso` commute with the maps of the two cubes along
every edge: planar composition of cobordisms is associative and does not depend on the numbering
of the holes, up to the renaming of loops. -/
theorem ArcDiagram.dottedActCubeIso_comm {s t : (Σ i, Fin (T i).numCrossings) → Bool}
    (h : IsCubeEdge s t) :
    operationCubeEdge (D.shiftedDotOp (R := R) hD) (fun i => (T i).dottedEdge R (c i)) s t ≫
        (D.dottedActCubeIso R hD T c t).hom =
      (D.dottedActCubeIso R hD T c s).hom ≫ (D.wireAct hD T).dottedEdge R (∑ i, c i)
        (cubeReindex (D.actCrossingEquiv hD T) s) (cubeReindex (D.actCrossingEquiv hD T) t) := by
  refine (ShiftedDotted.forget R k).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, D.forget_map_operationCubeEdge_dottedEdge R hD T c h,
    (D.wireAct hD T).forget_map_dottedEdge R _
      (Or.inr ((isCubeEdge_cubeReindex (D.actCrossingEquiv hD T)).2 h))]
  have h3 := Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
    (subst_map_eq_transport_nestIso D (fun i => (T i).arcs) hD (fun i => (T i).planar)
      (ArcDiagram.actCob T s t))
  have h5 := Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
    (reindex_map_eq_transport finSigmaFinEquiv (D.subst fun i => (T i).arcs)
      (ArcDiagram.actSmoothing T s) (ArcDiagram.actSmoothing T t) (ArcDiagram.actCob T s t))
  have h3' := (Cob3Dotl.homMk_ofCobordism_comp R _ _).trans
    ((congrArg (fun X => Cob3Dotl.homMk R (DottedCobordism.ofCobordism X)) h3).trans
      (Cob3Dotl.homMk_ofCobordism_comp R _ _).symm)
  have h5' := (Cob3Dotl.homMk_ofCobordism_comp R _ _).trans
    ((congrArg (fun X => Cob3Dotl.homMk R (DottedCobordism.ofCobordism X)) h5).trans
      (Cob3Dotl.homMk_ofCobordism_comp R _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3'.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h5'.symm).trans
      (Category.assoc _ _ _).symm)))

/-- **The formal complex of the cube of a composite tangle diagram over the dotted cobordisms of
degree `0` is the operation of the arc diagram applied to the formal complexes of the cubes of
the pieces**, for all the auxiliary orders, all constants in the shifts of the gradings and all
shifts of the heights. -/
theorem ArcDiagram.nonempty_dottedCubeComplex_act_iso
    (lo : LinearOrder (D.wireAct hD T).Crossing) (so : LinearOrder (D.wireAct hD T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State)
    (shift : Fin d → ℤ) :
    Nonempty ((⟨cubeComplex ((D.wireAct hD T).dottedEdge R (∑ i, c i))
          ((D.wireAct hD T).isCommCube_dottedEdge R _) lo so (∑ i, shift i),
        finiteLength_cubeComplex _ _ lo so _⟩ : Kom (Mat_ (ShiftedDotted R k))) ≅
      complexOperation (D.shiftedDotOp (R := R) hD) fun i =>
        ⟨cubeComplex ((T i).dottedEdge R (c i)) ((T i).isCommCube_dottedEdge R (c i)) (lo' i)
            (so' i) (shift i),
          finiteLength_cubeComplex _ _ (lo' i) (so' i) _⟩) := by
  have hT := fun i => (T i).isCommCube_dottedEdge R (c i)
  have hdiag := fun i => (T i).dottedEdge_self R (c i)
  have hA := (D.wireAct hD T).isCommCube_dottedEdge R (∑ i, c i)
  have hE := isCommCube_operationCubeEdge (D.shiftedDotOp (R := R) hD)
    (fun i => (T i).dottedEdge R (c i)) hT hdiag
  let lo₁ : LinearOrder (Σ i, Fin (T i).numCrossings) :=
    @LinearOrder.lift' _ _ lo (D.actCrossingEquiv hD T) (D.actCrossingEquiv hD T).injective
  let so₁ : LinearOrder ((Σ i, Fin (T i).numCrossings) → Bool) :=
    @LinearOrder.lift' _ _ so (cubeReindex (D.actCrossingEquiv hD T))
      (cubeReindex_injective (D.actCrossingEquiv hD T))
  have i3 := cubeComplexReindexIso (D.actCrossingEquiv hD T) hA lo₁ lo (fun _ _ => Iff.rfl) so₁ so
    (∑ i, shift i)
  have i2 := cubeComplexMapIso hE (hA.reindex (D.actCrossingEquiv hD T))
    (D.dottedActCubeIso R hD T c) (fun s t h => D.dottedActCubeIso_comm R hD T c h) lo₁ so₁
    (∑ i, shift i)
  obtain ⟨i1⟩ := nonempty_cubeComplex_iso (operationCubeEdge (D.shiftedDotOp (R := R) hD)
    fun i => (T i).dottedEdge R (c i)) hE (sigmaLexOrder lo') lo₁ so₁ so₁ (∑ i, shift i)
  have i4 := complexOperationCubeIso (fun i => (T i).dottedEdge R (c i)) hT lo' so' shift
    (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD) hdiag hE
    (sigmaLexOrder lo') (sigmaLexOrder_lt_of_lt lo') (sigmaLexOrder_lt_iff lo') so₁
    (fun i => finiteLength_cubeComplex _ (hT i) (lo' i) (so' i) _)
    (finiteLength_cubeComplex _ hE _ so₁ _)
  exact ⟨(ObjectProperty.isoMk _ (i3.symm ≪≫ i2.symm ≪≫ i1.symm)) ≪≫ i4.symm⟩

end Act

section Bracket

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- **The Khovanov complex over dotted cobordisms of a composite tangle diagram is the operation
of the arc diagram applied to the Khovanov complexes of the pieces.**  For an oriented planar
arc diagram `D` and oriented tangle diagrams `T i` in disks, the Khovanov complex over dotted
cobordisms of the diagram obtained by placing the `T i` into the holes of `D` is isomorphic, as
a formal complex over the dotted cobordisms of degree `0` between smoothings with degree
shifts, to the complex that the operation `D.shiftedDotOp hD` of `D` makes of the Khovanov
complexes over dotted cobordisms of the `T i`; this holds for all the auxiliary orders.  The
homological degrees and the shifts of the gradings are part of the statement: they add up
because the numbers of positive and of negative crossings do. -/
theorem ArcDiagram.nonempty_dottedKhovanovComplex_wireActOriented_iso
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hO : D.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty (dottedKhovanovComplex R (D.wireActOriented hD hO T) lo so ≅
      complexOperation (D.shiftedDotOp (R := R) hD) fun i =>
        dottedKhovanovComplex R (T i) (lo' i) (so' i)) := by
  have hp : ((D.wireActOriented hD hO T).numPositive : ℤ) -
      2 * (D.wireActOriented hD hO T).numNegative =
      ∑ i, (((T i).numPositive : ℤ) - 2 * (T i).numNegative) := by
    rw [D.numPositive_wireActOriented hD hO T, D.numNegative_wireActOriented hD hO T,
      Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib, Finset.mul_sum]
  have hn : ((D.wireActOriented hD hO T).numNegative : ℤ) = ∑ i, ((T i).numNegative : ℤ) := by
    rw [D.numNegative_wireActOriented hD hO T, Nat.cast_sum]
  have key : ∀ x y : ℤ, x = ∑ i, (((T i).numPositive : ℤ) - 2 * (T i).numNegative) →
      y = ∑ i, ((T i).numNegative : ℤ) →
      Nonempty ((⟨cubeComplex ((D.wireActOriented hD hO T).toTangleDiagram.dottedEdge R x)
            ((D.wireActOriented hD hO T).toTangleDiagram.isCommCube_dottedEdge R x) lo so y,
          finiteLength_cubeComplex _ _ lo so y⟩ : Kom (Mat_ (ShiftedDotted R s.length))) ≅
        complexOperation (D.shiftedDotOp (R := R) hD) fun i =>
          ⟨cubeComplex
              ((T i).toTangleDiagram.dottedEdge R ((T i).numPositive - 2 * (T i).numNegative))
              ((T i).toTangleDiagram.isCommCube_dottedEdge R _) (lo' i) (so' i) (T i).numNegative,
            finiteLength_cubeComplex _ _ (lo' i) (so' i) _⟩) := by
    rintro x y rfl rfl
    exact D.nonempty_dottedCubeComplex_act_iso R hD (fun i => (T i).toTangleDiagram)
      (fun i => ((T i).numPositive : ℤ) - 2 * (T i).numNegative) lo so lo' so'
      fun i => ((T i).numNegative : ℤ)
  obtain ⟨a⟩ := key _ _ hp hn
  exact ⟨dottedKhovanovComplexIso R (D.wireActOriented hD hO T) lo so ≪≫ a ≪≫
    (complexOperationIso (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD) fun i =>
      dottedKhovanovComplexIso R (T i) (lo' i) (so' i)).symm⟩

end Bracket

end BarNatan
