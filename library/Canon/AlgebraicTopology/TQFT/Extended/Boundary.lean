import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.Extension
import Canon.Lemmas.Bordism.Higher.FramedIntervalProduct

/-!
# The truncation of a fully extended framed field theory

A fully extended framed topological field theory of dimension `n + 1` with values in a
symmetric monoidal `(n + 1)`-category `C` is a symmetric monoidal functor `F` from the
`(n + 1)`-framed bordisms of dimensions `0` to `n + 1` to `C`.  The `n`-framed bordisms of
dimensions `0` to `n` are regarded inside them: a bordism `M` is regarded as its product
`M × (0, 1)` with an open interval, framed by the frame of `M` followed by the coordinate
vector of the interval, and between `n`-framed bordisms the only morphisms of dimension
`n + 1` are identities.  The truncation `τ_{≤n} F` of `F` is its restriction to the `n`-framed
bordisms, a field theory of dimension `n` with values in the `(n + 1)`-category `C`.

## Main definitions

* `HigherBord.PBordFrGamma.stabilisation n`: the map of `Γ`-objects that regards the `n`-framed
  bordisms, extended by a constant last direction, inside the `(n + 1)`-framed bordisms.
* `Bordism.ExtendedTFT.truncation F`: the truncation `τ_{≤n} F`.
-/

open CategoryTheory Opposite Bundle HigherCat
open scoped Simplicial

noncomputable section

namespace HigherBord

/-- The frame coordinates of a tangent vector of a product with a line: for frame coordinates
`e` in `ℝ^n` of the component along the first factor and the component `τ` along the line, the
frame coordinates `(e_1, …, e_n, τ)` in `ℝ^(n+1)`.  The vector of the line comes last in the
frame of the product. -/
def PBordFrGamma.frameSnoc (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun y := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp y.1) y.2)
  map_add' y y' := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_smul' c y := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  invFun e := (WithLp.toLp 2 fun i => e i.castSucc, e (Fin.last n))
  left_inv y := by
    refine Prod.ext ?_ ?_
    · ext i
      simp
    · simp
  right_inv e := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- The **stabilisation** of framed bordisms: the map of `Γ`-objects from the framed bordisms
of dimension `n` in `n` directions, extended by a constant last direction, to the framed
bordisms of dimension `n + 1` in `n + 1` directions, which sends a family of tuples of framed
bordisms `M ⊆ ℝ^∞ × ℝ^n` to the family of their products `M × (0, 1) ⊆ ℝ^∞ × ℝ^(n+1)` with the
open unit interval in the new last box coordinate (`StableStrTuple.timesInterval`).  In the
first `n` directions the intervals are kept, in the last direction all the intervals are the
interval from `0` to `1`, and the framing of a product is the framing of `M` on the vectors
tangent to `M`, followed by the coordinate along the interval (`PBordFrGamma.frameSnoc`).

It regards the `n`-framed bordisms of dimensions `0` to `n`, with only identities as morphisms
of dimension `n + 1`, inside the `(n + 1)`-framed bordisms of dimensions `0` to `n + 1`. -/
def PBordFrGamma.stabilisation (n : ℕ) :
    PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom
            (StableStrTuple.timesInterval (K := fun i => (K.unop i).len) (l := L.unop.len)
              0 1 one_pos (PBordFrGamma.frameSnoc n))
          naturality := fun L L' f => by
            ext p : 3
            exact (StableStrTuple.timesInterval_spatial (K := fun i => (K.unop i).len) 0 1
              one_pos _ f.unop.toOrderHom p).symm }
      naturality := fun K K' g => by
        ext L p : 4
        exact (StableStrTuple.timesInterval_reindex 0 1 one_pos _
          (fun i => (g.unop i).toOrderHom) p).symm }
  naturality m m' f := by
    ext K L p : 6
    exact (StableStrTuple.timesInterval_gamma (K := fun i => (K.unop i).len) 0 1 one_pos _
      f.hom.toFun p).symm

end HigherBord

namespace Bordism

open HigherBord NUpleSimplicialSpace

/-- The **truncation** `τ_{≤n} F` of the fully extended framed topological field theory `F` of
dimension `n + 1` with values in `C`: the restriction of `F` to the `n`-framed bordisms of
dimensions `0` to `n`, regarded inside the `(n + 1)`-framed bordisms of dimensions `0` to
`n + 1`.  It is a symmetric monoidal functor from the `n`-framed bordisms to `C`, a field
theory of dimension `n` with values in an `(n + 1)`-category; for `n = 2` it is a once
categorified topological field theory.

The field theory `F` is a symmetric monoidal functor to `C` from the framed bordisms of
dimension `n + 1` in `n + 1` directions (`HigherBord.PBordFrGamma (n + 1) (n + 1)`), a
homotopy coherent map of `Γ`-objects (`HigherCat.symmMonoidalFun`).  The `n`-framed bordisms
are the framed bordisms of dimension `n` in `n` directions, extended by a constant last
direction (`NUpleSimplicialSpace.extensionFunctor`), so that their morphisms of dimension
`n + 1` are identities.  They are regarded inside the `(n + 1)`-framed bordisms by the
stabilisation `PBordFrGamma.stabilisation`, which sends a framed bordism `M` to its product
`M × (0, 1)` with the open unit interval, and the truncation is the composite of `F` with the
stabilisation (`symmMonoidalFun.precomp`).

See more: freed-teleman-gapped-boundary-3d p.7
Convention: dimension n + 1 for the source's 3, in Calaque and Scheimbauer's model; C is any Γ-object of (n+1)-uple simplicial spaces, functors are homotopy coherent maps of Γ-objects; an n-framed bordism M is regarded as M × (0, 1), framed by the frame of M, then the interval's coordinate. -/
def ExtendedTFT.truncation {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj) :
    (symmMonoidalFun (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) C).Obj :=
  objMap (symmMonoidalFun.precomp (PBordFrGamma.stabilisation n) C) F

end Bordism

end
