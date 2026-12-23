import Canon.Bordism.Higher.ColouredPoint
import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismProgram.OneMorphisms
import Canon.HigherCat.MonoidalFun

/-!
# Framed bordisms with a domain wall

A framed bordism with a domain wall is a framed bordism `M` of dimension `n + 1` that is cut by a
hypersurface, the wall, into a negative and a positive part, such that along the wall the framing
is a framing of the wall followed by a vector that points from the negative into the positive
part.

In the model of Calaque and Scheimbauer a bordism is embedded in `ℝ^∞ × ℝ^d`.  The first
coordinate `x_0` of `ℝ^∞` records the decomposition: the negative part is where `x_0 ≤ 0`, the
positive part where `0 ≤ x_0`, and the wall is where `x_0 = 0`.  The bordism crosses this
hyperplane transversally, also inside every cut, so that the wall is a hypersurface that is
transverse to the cuts; and on the wall the last coordinate of the framing has the sign of the
differential of `x_0`.  Thus a framed bordism with a domain wall is a framed bordism with two
properties, and these bordisms form a part of the `Γ`-object of framed bordisms that is closed
under all of its structure maps.  The part with `0 ≤ x_0` of such a bordism is a framed bordism
with free boundary (`HigherBord.PBordFrBdryGamma`), the free boundary being the wall.

## Main definitions

* `CobordismProgram.PBordFrWallGamma n d`: the `Γ`-object of framed bordisms of dimension `n + 1`
  with a domain wall, with its map `forget` to the framed bordisms.
* `CobordismProgram.PBordFrWallGamma.crossing n`: the framed interval that crosses the wall once,
  a 1-morphism from a point in the negative part to a point in the positive part.
* `CobordismProgram.PBordFrWallGamma.evalCrossing n C`: evaluation of the field theories with a
  domain wall at this interval.
-/

open CategoryTheory Opposite Bundle Simplicial HigherBord

namespace CobordismProgram

noncomputable section

section Tuples

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-- An `l`-simplex of the level `k` of the space of `m`-tuples of disjoint framed bordisms of
dimension `n + 1` with a domain wall: such a simplex of the framed bordisms, every whole graph of
which crosses the hyperplane `x_0 = 0` transversally, also inside the cuts
(`HigherBord.GraphInf.IsTransverse`), and is framed along it with the last vector of the frame
pointing to the side `0 < x_0` (`HigherBord.GraphInf.IsInwardFramed`). -/
def StableWallTuple (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l //
    ∀ β, GraphInf.IsTransverse p.1.1 (p.1.2 β) ∧ GraphInf.IsInwardFramed (p.1.2 β)}

namespace StableWallTuple

/-- The conditions along the hyperplane pass to the preimage under a map of extended simplices. -/
theorem isWall_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : StableWallTuple n d m k l)
    (β : Fin m) :
    GraphInf.IsTransverse (p.1.spatial f).1.1 ((p.1.spatial f).1.2 β) ∧
      GraphInf.IsInwardFramed ((p.1.spatial f).1.2 β) :=
  ⟨(p.2 β).1.preimage_map f, fun z hz h0 => (p.2 β).2 (GraphInf.map f z) hz h0⟩

/-- The conditions along the hyperplane pass to the part over selected intervals. -/
theorem isWall_reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableWallTuple n d m k l) (β : Fin m) :
    GraphInf.IsTransverse (p.1.reindex g).1.1 ((p.1.reindex g).1.2 β) ∧
      GraphInf.IsInwardFramed ((p.1.reindex g).1.2 β) :=
  ⟨(p.2 β).1.inter_box g, fun z hz h0 => (p.2 β).2 z hz.1 h0⟩

/-- The conditions along the hyperplane pass to unions over the fibres of a map of pointed
sets. -/
theorem isWall_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableWallTuple n d m k l)
    (b : Fin m') :
    GraphInf.IsTransverse (p.1.gamma f).1.1 ((p.1.gamma f).1.2 b) ∧
      GraphInf.IsInwardFramed ((p.1.gamma f).1.2 b) :=
  ⟨GraphInf.IsTransverse.iUnion fun β => GraphInf.IsTransverse.iUnion fun _ => (p.2 β).1,
    fun z hz h0 => by
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
      exact (p.2 β).2 z hz' h0⟩

/-- The spatial structure map: that of the framed bordisms. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : StableWallTuple n d m k l) :
    StableWallTuple n d m k l' :=
  ⟨p.1.spatial f, isWall_spatial f p⟩

/-- The simplicial structure map: that of the framed bordisms. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableWallTuple n d m k l) : StableWallTuple n d m k' l :=
  ⟨p.1.reindex g, isWall_reindex g p⟩

/-- The action of a map of pointed sets: that of the framed bordisms, by unions over fibres. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableWallTuple n d m k l) :
    StableWallTuple n d m' k l :=
  ⟨p.1.gamma f, isWall_gamma f p⟩

end StableWallTuple

end Tuples

/-- The `d`-uple simplicial space of `m`-tuples of pairwise disjoint framed bordisms of dimension
`n + 1` with a domain wall, with common intervals; its structure maps are those of the framed
bordisms. -/
def PBordFrWallTuples (n d m : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StableWallTuple n d m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StableWallTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact Subtype.ext (StableStrTuple.spatial_id p.1)
      map_comp := fun f g => by
        ext p : 3
        exact Subtype.ext
          (StableStrTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p.1) }
  map g :=
    { app := fun L => TypeCat.ofHom (StableWallTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact Subtype.ext (StableStrTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p.1).symm }
  map_id K := by
    ext L p : 4
    exact Subtype.ext (StableStrTuple.reindex_id p.1)
  map_comp g h := by
    ext L p : 4
    exact Subtype.ext (StableStrTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p.1).symm

/-- The `Γ`-object of framed bordisms of dimension `n + 1` with a **domain wall**, embedded in
`ℝ^∞ × ℝ^d`, with disjoint union: framed bordisms `M` with a decomposition into a closed negative
part `M₋` and a closed positive part `M₊` that meet along a hypersurface `M₀`, the wall,
transverse to the cuts, such that along the wall the framing consists of a framing of the wall
followed by a direction that points from `M₋` into `M₊`.

The decomposition is read off the first coordinate `x_0` of `ℝ^∞`: `M₋`, `M₊` and `M₀` are the
parts with `x_0 ≤ 0`, with `0 ≤ x_0` and with `x_0 = 0`.  An `l`-simplex of level `k` at `⟨m⟩` is
an `m`-tuple of disjoint framed bordisms with common intervals whose whole graphs cross
`x_0 = 0` transversally, also inside every cut (`HigherBord.GraphInf.IsTransverse`), and on which,
over the points with `x_0 = 0`, the last coordinate of the image of a tangent vector under the
framing has the sign of the change of `x_0` along the vector
(`HigherBord.GraphInf.IsInwardFramed`): the first `n` vectors of the frame are tangent to the
wall and the last one points into `M₊`.  The structure maps are those of the framed bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: dimension n + 1 ≥ 1 in d directions (the source: d = n + 1), in the model of Calaque and Scheimbauer; the decomposition is by the sign of the first coordinate of ℝ^∞, and the frame's last vector points from M₋ into M₊, the others being tangent to the wall. -/
def PBordFrWallGamma (n d : ℕ) :
    HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordFrWallTuples n d m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableWallTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact Subtype.ext
              (StableStrTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p.1) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext
          (StableStrTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p.1) }
  map_id m := by
    ext K L p : 6
    exact Subtype.ext (StableStrTuple.gamma_id p.1)
  map_comp f g := by
    ext K L p : 6
    exact Subtype.ext
      (StableStrTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p.1)

/-- The inclusion of the framed bordisms with a domain wall among the framed bordisms, as the
part cut out by the two conditions along the hyperplane: it forgets the decomposition, which is
read off the embedding. -/
def PBordFrWallGamma.forget (n d : ℕ) : PBordFrWallGamma n d ⟶ PBordFrGamma (n + 1) d where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom Subtype.val
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The frame of the interval that crosses the wall, as a linear isomorphism from the coordinates
of `ℝ^(n+1)`: a vector `(w_0, w_1, …, w_n)` goes to `(w_1, …, w_n, w_0)`, so the coordinate
vectors of the wall come first and the direction of the interval comes last. -/
def crossingFrame (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finRotate (n + 1))).trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm

/-- The last coordinate of the frame of the interval is the coordinate along the interval. -/
theorem crossingFrame_last (n : ℕ) (w : Fin (n + 1) → ℝ) :
    crossingFrame n w (Fin.last n) = w 0 :=
  congrArg w finRotate_last

/-- The **standard framed interval that crosses the wall once**, thickened by `n` directions: a
1-morphism of the framed bordisms with a domain wall from a framed point in the negative part to
a framed point in the positive part.

Its intervals are `[0, 1/4] ≤ [3/4, 1]` in the direction `0` and `[0, 1]` in the `n` others, so it
is a vertex of the level `(1, 0, …, 0)`.  It consists of the points `(v, t)` of `ℝ × ℝ^(n+1)` with
`t` in the open cube and `v = t_0 - 1/2`, the first coordinate of `ℝ^∞` being `v`: over the first
interval it is in the negative part, over the second in the positive part, and it meets the wall
at `t_0 = 1/2`.  Its framing sends the coordinate vectors `e_1, …, e_n, e_0` to the standard
basis, in this order: a framing of the wall followed by the direction of the interval, which
points from the negative into the positive part.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the 1-morphism goes from the point in M₋ to the point in M₊, in the first direction, with v = t₀ − 1/2; both points have the frame (e₁, …, eₙ, e₀) of the interval, the standard frame of the wall followed by the direction of the interval. -/
def PBordFrWallGamma.crossing (n : ℕ) :
    (((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).obj
      (op ((HigherCat.consFunctor n).obj (⦋1⦌, HigherCat.zeroIndex n)))) _⦋0⦌ :=
  let I : ∀ i : Fin (n + 1),
      IntSimplex (((HigherCat.consFunctor n).obj (⦋1⦌, HigherCat.zeroIndex n)) i).len 0 :=
    Fin.cases
      (IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (fun _ => IntSimplex.unitFamily 0 0)
  let σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1) _ 0 :=
    StrSimplex.graphBox I (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit (crossingFrame n)
  ⟨⟨(I, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩,
    fun _ => ⟨StrSimplex.isTransverse_graphBox I _ (1 / 2) PUnit.unit _ (by simp) (by
      intro t j ht
      rw [ContinuousLinearMap.proj_apply] at ht
      rw [ht]
      fin_cases j
      · right
        show (1 / 4 : ℝ) < 1 / 2
        norm_num
      · left
        show (1 / 2 : ℝ) < 3 / 4
        norm_num), by
      rintro _ ⟨q, rfl⟩ -
      have hu : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
      show SignType.sign (crossingFrame n q.1.2.2 (Fin.last n)) =
        SignType.sign (extendZero 1 q.1.2.1 0)
      rw [extendZero_one_zero, hu, crossingFrame_last]⟩⟩

/-- Evaluation of the field theories with a domain wall at the interval that crosses the wall
once: the map from the space of symmetric monoidal functors from the framed bordisms of dimension
`n + 1` with a domain wall to `C`, to the space of all 1-morphisms of `C⟨1⟩`
(`CobordismProgram.oneMorphisms`), that sends such a theory to its value at
`PBordFrWallGamma.crossing n`.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the space of functors is the space of objects (level (0, …, 0)) of the functor space, and the space of all 1-morphisms is the level (1, 0, …, 0) of C⟨1⟩; both parts being framed, the datum has no equivariance; as for evaluation at the point, C is any small Γ-object. -/
def PBordFrWallGamma.evalCrossing (n : ℕ)
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (n + 1)) :
    (HigherCat.symmMonoidalFun (PBordFrWallGamma n (n + 1)) C).core ⟶
      oneMorphisms (C.obj (1 : ℕ)) :=
  HigherCat.symmMonoidalFun.evalAt C _ (PBordFrWallGamma.crossing n)

end

end CobordismProgram
