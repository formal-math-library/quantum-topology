import Canon.Bordism.Higher.Framed
import Canon.HigherCat.NFoldLooping
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.Bordism.Higher.CircleBordism

/-!
# The framed circle as a loop at the empty bordism

The framed circle of radius `1/8` is a one-dimensional framed bordism from the empty bordism
over the interval `[0, 1/4]` to the empty bordism over `[3/4, 1]`.  Sliding the second interval
back to the first is a path of empty bordisms, so the circle, with this path, is an arrow from
the empty bordism over `[0, 1/4]` to itself: an object of the looping of the framed bordism
category at its unit.  This file builds that loop in the looping of any `Γ`-object `B` under
the framed one-dimensional bordisms, at the image of the empty tuple, and computes the cell
under it and the cell under the identity loop.

The looping is formed in `B` extended by a constant direction, whose levels `(K, 0)` are the
levels of `B⟨1⟩` at a multi-index of length one that is equal to `(K)` but not by definition;
the vertices of the framed bordisms are carried along these equalities of multi-indices.

## Main definitions

* `HigherBord.StableStrTuple.empty`: the tuple of empty structured bordisms over intervals.
* `HigherBord.circleSlideInterval`: the path from the last interval of the circle to the first.
* `HigherBord.sliceIncl i`: the map from the simplicial space of framed bordisms to the levels
  `(K, 0)` of the extended value `B⟨1⟩`.
* `HigherBord.framedCircleLoop i`: the loop over the framed circle.
* `HigherBord.framedEmptyLoop i`: the identity loop at the image of the empty tuple.
-/

universe w

open CategoryTheory Opposite Bundle HigherCat Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

section EmptyTuple

variable {d l l' : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] (F : Type)
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The tuple of `m` empty structured bordisms over given intervals. -/
def StableStrTuple.empty (n m : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    StableStrTuple F E n d m k l :=
  ⟨(I, fun _ => ∅), ⟨0, fun _ => by
    obtain ⟨τ, hI, hG⟩ := StrSimplex.exists_iUnion_graphInf (ι := Empty) (r := 0) (n := n)
      (F := F) (E := E) I (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)
    exact ⟨τ, hI, by simpa using hG⟩⟩,
    fun _ _ _ => by simp [Function.onFun, GraphInf.support]⟩

variable {F E}

/-- The preimage of an empty tuple under a map of extended simplices is the empty tuple over
the restricted intervals. -/
theorem StableStrTuple.empty_spatial (n m : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    (StableStrTuple.empty F E n m I).spatial f =
      StableStrTuple.empty F E n m fun i => (I i).spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => Set.preimage_empty))

/-- The part of an empty tuple over selected intervals is the empty tuple over them. -/
theorem StableStrTuple.empty_reindex (n m : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (StableStrTuple.empty F E n m I).reindex g =
      StableStrTuple.empty F E n m fun i => (I i).reindex (g i) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => Set.empty_inter _))

/-- A map of pointed sets carries an empty tuple to the empty tuple over the same intervals. -/
theorem StableStrTuple.empty_gamma (n : ℕ) {m m' : ℕ} (I : ∀ i : Fin d, IntSimplex (k i) l)
    (f : Fin (m + 1) → Fin (m' + 1)) :
    (StableStrTuple.empty F E n m I).gamma f = StableStrTuple.empty F E n m' I :=
  Subtype.ext (Prod.ext rfl (funext fun j => by
    show (⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), (∅ : Set (GraphInf F E d l))) = ∅
    simp))

end EmptyTuple

/-! ### The ends of the framed circle -/

/-- The constant family of the interval `[0, 1/4]`, the first interval of the framed circle. -/
noncomputable def circleSourceInterval (l : ℕ) : IntSimplex 0 l :=
  IntSimplex.const 0 l 0 (1 / 4) (by norm_num)

/-- The constant family of the interval `[3/4, 1]`, the last interval of the framed circle. -/
noncomputable def circleTargetInterval (l : ℕ) : IntSimplex 0 l :=
  IntSimplex.const 0 l (3 / 4) 1 (by norm_num)

/-- The family of intervals `[3/4 s, 1/4 + 3/4 s]` over the extended `1`-simplex, `s` being
the first barycentric coordinate: it slides the last interval of the framed circle, at the
vertex `0`, to the first one, at the vertex `1`. -/
noncomputable def circleSlideInterval : IntSimplex 0 1 where
  a _ s := 3 / 4 * s.1 0
  b _ s := 1 / 4 + 3 / 4 * s.1 0
  smooth_a _ := ⟨fun x => 3 / 4 * x 0, by fun_prop, fun _ => rfl⟩
  smooth_b _ := ⟨fun x => 1 / 4 + 3 / 4 * x 0, by fun_prop, fun _ => rfl⟩
  lt _ s := by linarith
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- At the vertex `0` the sliding interval is the last interval of the framed circle. -/
theorem circleSlideInterval_spatial_zero (f : Fin 1 → Fin 2) (hf : f 0 = 0) :
    circleSlideInterval.spatial f = circleTargetInterval 0 := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · rw [ExtSimplex.eq_vertex_zero s]
    show 3 / 4 * (ExtSimplex.map f (ExtSimplex.vertex 0)).1 0 = 3 / 4
    rw [ExtSimplex.map_vertex, hf]
    simp [ExtSimplex.vertex]
  · rw [ExtSimplex.eq_vertex_zero s]
    show 1 / 4 + 3 / 4 * (ExtSimplex.map f (ExtSimplex.vertex 0)).1 0 = 1
    rw [ExtSimplex.map_vertex, hf]
    simp [ExtSimplex.vertex]
    norm_num

/-- At the vertex `1` the sliding interval is the first interval of the framed circle. -/
theorem circleSlideInterval_spatial_one (f : Fin 1 → Fin 2) (hf : f 0 = 1) :
    circleSlideInterval.spatial f = circleSourceInterval 0 := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · rw [ExtSimplex.eq_vertex_zero s]
    show 3 / 4 * (ExtSimplex.map f (ExtSimplex.vertex 0)).1 0 = 0
    rw [ExtSimplex.map_vertex, hf]
    simp [ExtSimplex.vertex]
  · rw [ExtSimplex.eq_vertex_zero s]
    show 1 / 4 + 3 / 4 * (ExtSimplex.map f (ExtSimplex.vertex 0)).1 0 = 1 / 4
    rw [ExtSimplex.map_vertex, hf]
    simp [ExtSimplex.vertex]

/-- The part of the framed circle over the first of its two intervals is empty. -/
theorem PBordStrGamma.circle_reindex_zero :
    StableStrTuple.reindex (fun _ : Fin 1 => (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom)
        PBordStrGamma.circle =
      StableStrTuple.empty (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 fun _ => circleSourceInterval 0 := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    · rfl
    · rfl
  · refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    have h1 : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (PBordStrGamma.circle.1.2 β) :=
      ⟨z, hz1, rfl⟩
    rw [PBordStrGamma.support_circle] at h1
    obtain ⟨y, hy, hyz⟩ := h1
    have h2 := (circleSet_height hy).1
    have h3 : z.1.1.2.1 0 < 1 / 4 := (hz2 0).2
    have h4 : y.2.1 0 = z.1.1.2.1 0 := by rw [← hyz]; rfl
    linarith

/-- The part of the framed circle over the last of its two intervals is empty. -/
theorem PBordStrGamma.circle_reindex_one :
    StableStrTuple.reindex (fun _ : Fin 1 => (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom)
        PBordStrGamma.circle =
      StableStrTuple.empty (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 fun _ => circleTargetInterval 0 := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    · rfl
    · rfl
  · refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    have h1 : z.1.1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (PBordStrGamma.circle.1.2 β) :=
      ⟨z, hz1, rfl⟩
    rw [PBordStrGamma.support_circle] at h1
    obtain ⟨y, hy, hyz⟩ := h1
    have h2 := (circleSet_height hy).2
    have h3 : 3 / 4 < z.1.1.2.1 0 := (hz2 0).1
    have h4 : y.2.1 0 = z.1.1.2.1 0 := by rw [← hyz]; rfl
    linarith

/-! ### The ends of an edge -/

/-- The map `Δ[1] ⟶ K` of a `1`-simplex sends the vertex `0` to its face `d₁`. -/
theorem intervalVertex_zero_comp_yonedaEquiv_symm {K : SSet.{w}} (s : K _⦋1⦌) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm s = SSet.const (K.δ 1 s) := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero]

/-- The map `Δ[1] ⟶ K` of a `1`-simplex sends the vertex `1` to its face `d₀`. -/
theorem intervalVertex_one_comp_yonedaEquiv_symm {K : SSet.{w}} (s : K _⦋1⦌) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm s = SSet.const (K.δ 0 s) := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero]

/-! ### The levels of a simplicial space extended by a constant direction -/

/-- The diagonal functor to multi-indices of length one. -/
def oneFoldDiag : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ => 𝟭 _

/-- The multi-index of length one that a simplicial space `Y`, extended by a constant second
direction, is evaluated at in its level `(K, 0)`: it is equal to `(K)`, but not by
definition. -/
def oneFoldLevel (K : SimplexCategory) : Fin 1 → SimplexCategory :=
  fun i => (consFunctor 1).obj (K, zeroIndex 1) (Fin.cast (Nat.add_comm 1 1) i.castSucc)

/-- The multi-index under the level `(K, 0)` is `(K)`. -/
theorem oneFoldLevel_eq (K : SimplexCategory) : oneFoldLevel K = oneFoldDiag.obj K := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- The morphism of multi-indices of length one under the morphism `(φ, id)` of the levels
`(K, 0)`. -/
def oneFoldLevelMap {K K' : SimplexCategory} (φ : K ⟶ K') : oneFoldLevel K ⟶ oneFoldLevel K' :=
  fun i => (consFunctor 1).map
    ((φ, 𝟙 (zeroIndex 1)) : (K, zeroIndex 1) ⟶ (K', zeroIndex 1))
      (Fin.cast (Nat.add_comm 1 1) i.castSucc)

/-- Under the equalities of multi-indices, the morphism under `(φ, id)` is `(φ)`. -/
theorem oneFoldLevelMap_comp_eqToHom {K K' : SimplexCategory} (φ : K ⟶ K') :
    oneFoldLevelMap φ ≫ eqToHom (oneFoldLevel_eq K') =
      eqToHom (oneFoldLevel_eq K) ≫ oneFoldDiag.map φ := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show oneFoldLevelMap φ 0 ≫
      (eqToHom (oneFoldLevel_eq K') : oneFoldLevel K' ⟶ oneFoldDiag.obj K') 0 =
    (eqToHom (oneFoldLevel_eq K) : oneFoldLevel K ⟶ oneFoldDiag.obj K) 0 ≫ φ
  rw [CategoryTheory.Functor.eqToHom_proj, CategoryTheory.Functor.eqToHom_proj]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (Y : NUpleSimplicialSpace.{w} 1)

/-- A simplicial space `Y`, as a 1-uple simplicial space, extended by a constant second
direction and with its two directions renumbered: the 2-uple simplicial space whose looping
in the first direction is the looping of `Y`. -/
abbrev oneFoldExtension : NUpleSimplicialSpace.{w} (1 + 1) :=
  (renumberFunctor 1).obj ((NUpleSimplicialSpace.extensionFunctor 1).obj Y)

/-! ### The framed circle in the looping -/

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}

/-- The `Γ`-object of framed `n`-dimensional bordisms, lifted to the universe `w`. -/
abbrev frGammaLift (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}

/-- The simplicial space of framed one-dimensional bordisms: the value at `⟨1⟩` of their
`Γ`-object, at the multi-indices `(K)`. -/
abbrev frSlice : SimplicialObject SSet.{w} :=
  oneFoldDiag.op ⋙ (frGammaLift.{w} 1).obj (1 : ℕ)

variable (i : frGammaLift.{w} 1 ⟶ B)

/-- The map of simplicial spaces from the framed one-dimensional bordisms to the levels
`(K, 0)` of the extended value `B⟨1⟩`, for a map `i` of `Γ`-objects from the framed bordisms to
`B`: a simplex is carried along the equality of multi-indices and then mapped by `i`. -/
def sliceIncl : frSlice.{w} ⟶ (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice where
  app K := ((frGammaLift.{w} 1).obj (1 : ℕ)).map (eqToHom (oneFoldLevel_eq K.unop)).op ≫
    (i.app (1 : ℕ)).app (op (oneFoldLevel K.unop))
  naturality K K' φ := by
    show ((frGammaLift.{w} 1).obj (1 : ℕ)).map (oneFoldDiag.map φ.unop).op ≫
        (((frGammaLift.{w} 1).obj (1 : ℕ)).map (eqToHom (oneFoldLevel_eq K'.unop)).op ≫
          (i.app (1 : ℕ)).app (op (oneFoldLevel K'.unop))) =
      (((frGammaLift.{w} 1).obj (1 : ℕ)).map (eqToHom (oneFoldLevel_eq K.unop)).op ≫
          (i.app (1 : ℕ)).app (op (oneFoldLevel K.unop))) ≫
        (B.obj (1 : ℕ)).map (oneFoldLevelMap φ.unop).op
    rw [Category.assoc, ← (i.app (1 : ℕ)).naturality, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, oneFoldLevelMap_comp_eqToHom]

/-- The framed circle, as an arrow of the simplicial space of framed bordisms. -/
noncomputable def frSliceCircle : (frSlice.{w} _⦋1⦌) _⦋0⦌ :=
  ULift.up PBordStrGamma.circle

/-- The empty bordism over an interval, as an object of the simplicial space of framed
bordisms. -/
def frSliceEmpty (I : IntSimplex 0 0) : (frSlice.{w} _⦋0⦌) _⦋0⦌ :=
  ULift.up (StableStrTuple.empty _ _ 1 1 fun _ => I)

/-- The source of the framed circle is the empty bordism over its first interval. -/
theorem edgeSource_frSliceCircle :
    edgeSource frSlice.{w} frSliceCircle = frSliceEmpty (circleSourceInterval 0) :=
  congrArg ULift.up PBordStrGamma.circle_reindex_zero

/-- The target of the framed circle is the empty bordism over its last interval. -/
theorem edgeTarget_frSliceCircle :
    edgeTarget frSlice.{w} frSliceCircle = frSliceEmpty (circleTargetInterval 0) :=
  congrArg ULift.up PBordStrGamma.circle_reindex_one

/-- The path of empty bordisms along which the last interval of the circle slides to the
first. -/
noncomputable def frSliceSlide : Δ[1] ⟶ frSlice.{w} _⦋0⦌ :=
  SSet.yonedaEquiv.symm (ULift.up (StableStrTuple.empty _ _ 1 1 fun _ => circleSlideInterval))

/-- The path of empty bordisms starts at the empty bordism over the last interval. -/
theorem intervalVertex_zero_comp_frSliceSlide :
    intervalVertex 0 ≫ frSliceSlide.{w} = SSet.const (frSliceEmpty (circleTargetInterval 0)) := by
  refine (intervalVertex_zero_comp_yonedaEquiv_symm _).trans (congrArg SSet.const ?_)
  refine congrArg ULift.up ?_
  refine (StableStrTuple.empty_spatial 1 1 _ _).trans ?_
  congr 1
  funext i
  exact circleSlideInterval_spatial_zero _ rfl

/-- The path of empty bordisms ends at the empty bordism over the first interval. -/
theorem intervalVertex_one_comp_frSliceSlide :
    intervalVertex 1 ≫ frSliceSlide.{w} = SSet.const (frSliceEmpty (circleSourceInterval 0)) := by
  refine (intervalVertex_one_comp_yonedaEquiv_symm _).trans (congrArg SSet.const ?_)
  refine congrArg ULift.up ?_
  refine (StableStrTuple.empty_spatial 1 1 _ _).trans ?_
  congr 1
  funext i
  exact circleSlideInterval_spatial_one _ rfl

/-- The empty tuple of framed bordisms over the first interval of the circle, an object of the
value at `⟨0⟩`. -/
noncomputable def framedCircleBase : ((frGammaLift.{w} 1).obj (0 : ℕ)).Obj :=
  ULift.up (StableStrTuple.empty _ _ 1 0 fun _ => circleSourceInterval 0)

/-- The image in `B⟨0⟩` of the empty tuple over the first interval of the circle. -/
noncomputable abbrev framedCircleLoopBase : (B.obj (0 : ℕ)).Obj :=
  NUpleSimplicialSpace.objMap (i.app (0 : ℕ)) framedCircleBase

/-- The base object of the loop space, in its simplicial space of levels, is the image of the
empty bordism over the first interval of the circle. -/
theorem objZero_gammaBase_framedCircleLoopBase :
    (oneFoldExtension (B.obj (1 : ℕ))).objZero
        (gammaBase ((B ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1)
          (framedCircleLoopBase i) (1 : ℕ)) =
      ((sliceIncl i).app (op ⦋0⦌)).app (op ⦋0⦌) (frSliceEmpty (circleSourceInterval 0)) := by
  have h1 := congrArg (fun f => (f.app (op (zeroIndex 1))).app (op ⦋0⦌) framedCircleBase)
    (i.naturality (SegalGamma.unitHom (1 : ℕ)))
  have h2 : (((frGammaLift.{w} 1).map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 1))).app
      (op ⦋0⦌) framedCircleBase = frSliceEmpty (circleSourceInterval 0) :=
    congrArg ULift.up (StableStrTuple.empty_gamma 1 _ _)
  have h3 : gammaBase ((B ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1)
      (framedCircleLoopBase i) (1 : ℕ) =
      ((i.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (frSliceEmpty (circleSourceInterval 0)) :=
    h1.symm.trans (congrArg
      (fun y => ((i.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) y) h2)
  have h4 := congrArg (fun f => f.app (op ⦋0⦌) (frSliceEmpty (circleSourceInterval 0)))
    ((i.app (1 : ℕ)).naturality (eqToHom (oneFoldLevel_eq ⦋0⦌)).op)
  have h5 : (fun j => toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
      (Fin.cast (Nat.add_comm 1 1) j.castSucc) : oneFoldLevel ⦋0⦌ ⟶ zeroIndex 1) =
      eqToHom (oneFoldLevel_eq ⦋0⦌) := hom_zeroIndex_ext _ _
  show ((B.obj (1 : ℕ)).map (Quiver.Hom.op (show oneFoldLevel ⦋0⦌ ⟶ zeroIndex 1 from
      fun j => toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
        (Fin.cast (Nat.add_comm 1 1) j.castSucc)))).app (op ⦋0⦌)
      (gammaBase ((B ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1)
        (framedCircleLoopBase i) (1 : ℕ)) = _
  rw [h5, h3]
  exact h4.symm

/-- The base object of the loop space of `B⟨1⟩`, as a point of its simplicial space of
levels. -/
noncomputable abbrev framedCircleLoopZero :
    ((oneFoldExtension (B.obj (1 : ℕ))).zeroSlice _⦋0⦌) _⦋0⦌ :=
  (oneFoldExtension (B.obj (1 : ℕ))).objZero
    (gammaBase ((B ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1)
      (framedCircleLoopBase i) (1 : ℕ))

/-- The image of the framed circle, an arrow of the simplicial space of levels of the loop
space. -/
noncomputable abbrev framedCircleLoopCell :
    ((oneFoldExtension (B.obj (1 : ℕ))).zeroSlice _⦋1⦌) _⦋0⦌ :=
  ((sliceIncl i).app (op ⦋1⦌)).app (op ⦋0⦌) frSliceCircle

/-- The source of the image of the framed circle is the base object. -/
theorem edgeSource_framedCircleLoopCell :
    edgeSource (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice (framedCircleLoopCell i) =
      framedCircleLoopZero i := by
  rw [framedCircleLoopCell, edgeSource_map (sliceIncl i), edgeSource_frSliceCircle,
    framedCircleLoopZero, objZero_gammaBase_framedCircleLoopBase]

/-- The target of the image of the framed circle is the image of the empty bordism over the
last interval. -/
theorem edgeTarget_framedCircleLoopCell :
    edgeTarget (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice (framedCircleLoopCell i) =
      ((sliceIncl i).app (op ⦋0⦌)).app (op ⦋0⦌) (frSliceEmpty (circleTargetInterval 0)) := by
  rw [framedCircleLoopCell, edgeTarget_map (sliceIncl i), edgeTarget_frSliceCircle]

/-- The point of the space of arrows of the loop space over the framed circle: the image of
the framed circle, with the constant path at its source and the path along which its target
slides to the base object. -/
noncomputable def framedCircleLoopHom :
    Δ[0] ⟶ mapSpace (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice (framedCircleLoopZero i)
      (framedCircleLoopZero i) :=
  mapSpace.pathPoint (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice
    (framedCircleLoopCell i) (SSet.const (framedCircleLoopZero i))
    (frSliceSlide ≫ (sliceIncl i).app (op ⦋0⦌))
    (by rw [SSet.comp_const, edgeSource_framedCircleLoopCell])
    (SSet.comp_const _ _)
    (by rw [← Category.assoc, intervalVertex_zero_comp_frSliceSlide, SSet.const_comp,
      edgeTarget_framedCircleLoopCell])
    (by
      rw [← Category.assoc, intervalVertex_one_comp_frSliceSlide, SSet.const_comp]
      exact congrArg SSet.const (objZero_gammaBase_framedCircleLoopBase i).symm)

/-- The loop over the framed circle, an object of the looping of `B` at the image of the empty
bordism: the framed circle as a morphism from the empty bordism to itself. -/
noncomputable def framedCircleLoop :
    ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1)
      (framedCircleLoopBase i)).obj (1 : ℕ)).Obj :=
  SSet.yonedaEquiv (framedCircleLoopHom i)

/-- The cell under the loop over the framed circle is the image of the framed circle. -/
theorem toCell_framedCircleLoop :
    (NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (framedCircleLoop i) =
      ((i.app (1 : ℕ)).app (op _)).app (op ⦋0⦌)
        (ULift.up ((((PBordFrGamma 1 1).obj (1 : ℕ)).map (eqToHom (oneFoldLevel_eq ⦋1⦌)).op).app
          (op ⦋0⦌) PBordStrGamma.circle)) := by
  have h : framedCircleLoopHom i ≫ hoPullback.fst _ _ = SSet.const (framedCircleLoopCell i) := by
    unfold framedCircleLoopHom mapSpace.pathPoint
    exact hoPullback.mk_fst _ _ _ _ _
  have h2 := SSet.yonedaEquiv_comp (framedCircleLoopHom i) (hoPullback.fst _ _)
  rw [h, SSet.yonedaEquiv_const] at h2
  exact h2.symm

/-- The identity loop at the image of the empty bordism: the empty bordism over two copies of
its interval, as a morphism from the empty bordism to itself. -/
noncomputable def framedEmptyLoop :
    ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1)
      (framedCircleLoopBase i)).obj (1 : ℕ)).Obj :=
  (oneFoldExtension (B.obj (1 : ℕ))).idHom
    (gammaBase ((B ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1)
      (framedCircleLoopBase i) (1 : ℕ))

/-- The cell under the identity loop at the image of the empty bordism is the image of the
empty bordism over two copies of its interval. -/
theorem toCell_framedEmptyLoop :
    (NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (framedEmptyLoop i) =
      ((i.app (1 : ℕ)).app (op _)).app (op ⦋0⦌)
        (ULift.up ((((PBordFrGamma 1 1).obj (1 : ℕ)).map (eqToHom (oneFoldLevel_eq ⦋1⦌)).op).app
          (op ⦋0⦌) (StableStrTuple.empty _ _ 1 1 fun _ =>
            IntSimplex.const 1 0 0 (1 / 4) (by norm_num)))) := by
  have h1 : framedEmptyLoop i =
      mapSpace.idPoint (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice (framedCircleLoopZero i) :=
    NUpleSimplicialSpace.idHom_eq_idPoint _ _
  have h2 := SSet.yonedaEquiv_comp
    (hoPullback.lift (mapSpace.idPoint_comm (oneFoldExtension (B.obj (1 : ℕ))).zeroSlice
      (framedCircleLoopZero i))) (hoPullback.fst _ _)
  rw [hoPullback.lift_fst, SSet.yonedaEquiv_const] at h2
  have h3 := congrArg (fun f => f.app (op ⦋0⦌) (frSliceEmpty (circleSourceInterval 0)))
    ((sliceIncl i).naturality (SimplexCategory.σ (0 : Fin 1)).op)
  have h4 : ((frSlice.{w}).map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)
      (frSliceEmpty (circleSourceInterval 0)) =
      ULift.up (StableStrTuple.empty _ _ 1 1 fun _ =>
        IntSimplex.const 1 0 0 (1 / 4) (by norm_num)) :=
    congrArg ULift.up (StableStrTuple.empty_reindex 1 1 _ _)
  rw [h1]
  refine h2.symm.trans ?_
  show ((oneFoldExtension (B.obj (1 : ℕ))).zeroSlice.map (SimplexCategory.σ (0 : Fin 1)).op).app
    (op ⦋0⦌) (framedCircleLoopZero i) = _
  rw [framedCircleLoopZero, objZero_gammaBase_framedCircleLoopBase]
  refine h3.symm.trans ?_
  exact congrArg (fun y => ((sliceIncl i).app (op ⦋1⦌)).app (op ⦋0⦌) y) h4

end HigherBord
