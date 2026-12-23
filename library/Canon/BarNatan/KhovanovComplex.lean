/-
The Khovanov complex `Kh(T)` of a tangle diagram: the Khovanov bracket with degree shifts.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketDegree

/-!
# The Khovanov complex of a tangle diagram

The cobordisms between two smoothings have a degree, the local relations are homogeneous, and
so the morphisms of `Cob³/l` that are combinations of cobordisms of one degree are the
homogeneous morphisms.  A smoothing `O` with its grading shifted up by `m` is written `O{m}`,
and a morphism from `O{m}` to `O'{m'}` is a morphism from `O` to `O'` of `Cob³/l`; it is of
degree `0` between the shifted objects exactly when it is homogeneous of degree `m - m'`.
These morphisms make up the category `BarNatan.ShiftedSmoothing k`.

The Khovanov complex `Kh(T)` of an oriented tangle diagram `T` with `n₊` positive and `n₋`
negative crossings is the Khovanov bracket `[[T]]`, regarded within `Kob`, with the chain
object in degree `r` shifted by `r + n₊ - n₋` and with the same differentials, which are of
degree `0` between the shifted objects since they are made of saddles.

## Main definitions

* `BarNatan.ShiftedSmoothing`: the smoothings with degree shifts `O{m}`
  (`BarNatan.ShiftedSmoothing.mk O m`) and the morphisms of degree `0` between them, a
  preadditive category.
* `BarNatan.ShiftedSmoothing.shiftObj`: the formal direct sum `M{m}`.
* `BarNatan.ShiftedSmoothing.shiftComplex`: the complex `K` with the chain object in degree `r`
  shifted by `m r`, when the differentials of `K` are of degree `0` between the shifted objects.
* `BarNatan.khovanovComplex`: the Khovanov complex `Kh(T)`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The smoothings with `k` boundary points together with a degree shift: the pair `(O, m)`
stands for `O{m}`, the smoothing `O` with its grading shifted up by `m`. -/
def ShiftedSmoothing (k : ℕ) : Type 1 :=
  Smoothing k × ℤ

namespace ShiftedSmoothing

/-- The shifted smoothing `O{m}`. -/
def mk (O : Smoothing k) (m : ℤ) : ShiftedSmoothing k :=
  (O, m)

/-- The smoothing `O` of the shifted smoothing `O{m}`. -/
def smoothing (X : ShiftedSmoothing k) : Smoothing k :=
  X.1

/-- The shift `m` of the shifted smoothing `O{m}`. -/
def shift (X : ShiftedSmoothing k) : ℤ :=
  X.2

/-- The morphisms from `O{m}` to `O'{m'}`: the morphisms from `O` to `O'` of `Cob³/l` that are
homogeneous of degree `m - m'`, that is, of degree `0` between the shifted objects. -/
noncomputable instance : Category.{0} (ShiftedSmoothing k) where
  Hom X Y := Cob3l.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)
  id X := ⟨𝟙 _, by
    rw [sub_self]
    exact Cob3l.id_mem_homogeneous _⟩
  comp f g := ⟨f.1 ≫ g.1, by
    have h := Cob3l.comp_mem_homogeneous f.2 g.2
    rwa [sub_add_sub_cancel] at h⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- Morphisms between two shifted smoothings are added as morphisms of `Cob³/l`. -/
noncomputable instance : Preadditive (ShiftedSmoothing k) where
  homGroup X Y := inferInstanceAs
    (AddCommGroup (Cob3l.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- The formal direct sum `M{m}`: the formal direct sum of smoothings `M`, every summand with
its grading shifted up by `m`. -/
def shiftObj (M : Mat_ (Cob3l k)) (m : ℤ) : Mat_ (ShiftedSmoothing k) :=
  ⟨M.ι, fun i => mk (M.X i).smoothing m⟩

/-- The complex of formal direct sums of smoothings `K` with the chain object in degree `r`
shifted by `m r`, the differentials being those of `K`: it is defined when every entry of the
differential from degree `r` to degree `r + 1` is homogeneous of degree `m r - m (r + 1)`, that
is, of degree `0` between the shifted objects. -/
noncomputable def shiftComplex (K : CochainComplex (Mat_ (Cob3l k)) ℤ) (m : ℤ → ℤ)
    (hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
      ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))) :
    CochainComplex (Mat_ (ShiftedSmoothing k)) ℤ :=
  CochainComplex.of (fun r => shiftObj (K.X r) (m r))
    (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩)
    (fun r => by
      funext a c
      refine Subtype.ext ?_
      have h : ∑ b, K.d r (r + 1) a b ≫ K.d (r + 1) (r + 1 + 1) b c = 0 :=
        congrFun (congrFun (K.d_comp_d r (r + 1) (r + 1 + 1)) a) c
      exact (AddSubgroup.val_finsetSum _ _ _).trans h)

end ShiftedSmoothing

/-- The **Khovanov complex** `Kh(T)` of an oriented tangle diagram `T` whose ends are
prescribed by the string `s`, with `n₊` positive and `n₋` negative crossings: the complex whose
chain object in homological degree `r` is `[[T]]^r{r + n₊ - n₋}`, the chain object in degree
`r` of the Khovanov bracket of `T` regarded within `Kob`, every smoothing with its grading
shifted up by `r + n₊ - n₋`, and whose differentials are the differentials of the bracket.  It
is a formal complex of finite length over the formal direct sums of shifted smoothings, a
morphism from `O{m}` to `O'{m'}` being a morphism of `Cob³/l` homogeneous of degree `m - m'`.

See more: bar-natan-tangles-cobordisms p.26
See more: bar-natan-tangles-cobordisms p.26
Convention: the bracket is taken for the auxiliary orders `lo` of the crossings and `so` of the states; a morphism from `O{m}` to `O'{m'}` is a morphism of `Cob³/l` homogeneous of degree `m - m'`, i.e. of degree `0` between the shifted objects. -/
noncomputable def khovanovComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Kom (Mat_ (ShiftedSmoothing s.length)) :=
  ⟨ShiftedSmoothing.shiftComplex ((toKob s.length).obj (khovanovBracket T lo so)).obj
      (fun r => r + T.numPositive - T.numNegative)
      (fun r a b => by
        convert toKob_khovanovBracket_d_mem_homogeneous T lo so r a b using 2
        ring),
    -T.numNegative, (Fintype.card T.Crossing : ℤ) - T.numNegative, fun r hr =>
      @isZero_of_isEmpty (ShiftedSmoothing s.length) _ _ _
        (isEmpty_toKob_khovanovBracket_X T lo so r hr)⟩

end BarNatan
