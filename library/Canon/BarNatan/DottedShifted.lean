/-
Dotted cobordisms of degree `0` between smoothings with degree shifts, and the Khovanov complex
of a tangle diagram over them.
-/
import Canon.BarNatan.DottedKob
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.BarNatan.BracketDegree
import Canon.Lemmas.BarNatan.DottedLocal
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The dotted Khovanov complex of a tangle diagram

A dot has degree `-2`, the local relations of the category `Cob³•/l` of dotted cobordisms are
homogeneous, and so the morphisms of `Cob³•/l` that are combinations of dotted cobordisms of one
degree are the homogeneous morphisms of that degree.  A smoothing `O` with its grading shifted
up by `m` is written `O{m}`; a morphism from `O{m}` to `O'{m'}` is a morphism from `O` to `O'`
of `Cob³•/l`, and it is of degree `0` between the shifted objects exactly when it is homogeneous
of degree `m - m'`.  These morphisms make up the category `BarNatan.ShiftedDotted R k`.

The Khovanov complex of an oriented tangle diagram `T` with `n₊` positive and `n₋` negative
crossings, taken over `Cob³•/l`, is the image of the Khovanov bracket `[[T]]` in the formal
complexes over `Cob³•/l`, with the chain object in degree `r` shifted by `r + n₊ - n₋` and with
the same differentials, which are of degree `0` between the shifted objects since they are made
of saddles.

## Main definitions

* `BarNatan.Cob3Dotl.homogeneous`: the homogeneous morphisms of `Cob3Dotl R k` of a degree.
* `BarNatan.Cob3Dotl.shiftedHom`: the morphisms of degree `0` from `O{m}` to `O'{m'}`.
* `BarNatan.ShiftedDotted`: the smoothings with degree shifts `O{m}` and the morphisms of
  degree `0` between them, an `R`-linear category.
* `BarNatan.ShiftedDotted.forget`: the functor to `Cob3Dotl R k` that forgets the shifts.
* `BarNatan.ShiftedDotted.shiftComplex`: a complex over `Cob3Dotl R k` with the chain object in
  degree `r` shifted by `m r`, when its differentials are of degree `0` between the shifted
  objects.
* `BarNatan.dottedKhovanovComplex`: the Khovanov complex of a tangle diagram over `Cob³•/l`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} (R : Type) [CommRing R]

/-- The morphisms of `Cob3Dotl R k` from `O` to `O'` that are homogeneous of degree `d`: the
`R`-linear combinations of the classes of the dotted cobordisms from `O` to `O'` of degree `d`,
every dot counting `-2`. -/
noncomputable def Cob3Dotl.homogeneous (O O' : Smoothing k) (d : ℤ) :
    Submodule R (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :=
  Submodule.span R {f | ∃ C : DottedCobordism O O', C.deg = d ∧ f = Cob3Dotl.homMk R C}

variable {R}

theorem Cob3Dotl.homogeneous_eq_homDeg (O O' : Smoothing k) (d : ℤ) :
    Cob3Dotl.homogeneous R O O' d = Cob3Dotl.homDeg R O O' d := by
  unfold Cob3Dotl.homogeneous Cob3Dotl.homDeg
  simp only [DottedCobordism.deg_eq_degree]

theorem Cob3Dotl.homMk_mem_homogeneous {O O' : Smoothing k} (C : DottedCobordism O O') :
    Cob3Dotl.homMk R C ∈ Cob3Dotl.homogeneous R O O' C.deg :=
  Submodule.subset_span ⟨C, rfl, rfl⟩

theorem Cob3Dotl.id_mem_homogeneous (O : Smoothing k) :
    𝟙 (Cob3Dotl.of R O) ∈ Cob3Dotl.homogeneous R O O 0 := by
  rw [Cob3Dotl.homogeneous_eq_homDeg]
  exact Cob3Dotl.id_mem_homDeg R O

theorem Cob3Dotl.comp_mem_homogeneous {O O' O'' : Smoothing k} {d d' : ℤ}
    {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'} {g : Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O''}
    (hf : f ∈ Cob3Dotl.homogeneous R O O' d) (hg : g ∈ Cob3Dotl.homogeneous R O' O'' d') :
    f ≫ g ∈ Cob3Dotl.homogeneous R O O'' (d + d') := by
  rw [Cob3Dotl.homogeneous_eq_homDeg] at hf hg ⊢
  exact Cob3Dotl.comp_mem_homDeg R hf hg

variable (R)

/-- The morphisms of `Cob³•/l` from `O` to `O'` that are of degree `0` from `O{m}` to `O'{m'}`,
the smoothings `O` and `O'` with their gradings shifted up by `m` and by `m'`: those that are
homogeneous of degree `m - m'`. -/
noncomputable def Cob3Dotl.shiftedHom (X Y : FormalShift (Cob3Dotl R k)) :
    Submodule R (X.obj ⟶ Y.obj) :=
  Cob3Dotl.homogeneous R (Cob3Dotl.smoothing R X.obj) (Cob3Dotl.smoothing R Y.obj)
    (X.shift - Y.shift)

/-- The morphisms of degree `0` between smoothings with degree shifts: a morphism of `Cob³•/l`
from `O` to `O'`, regarded as a morphism from `O{m}` to `O'{m'}`, has degree `0` when it is
homogeneous of degree `m - m'`. -/
def Cob3Dotl.degreeZero (k : ℕ) : MorphismProperty (FormalShift (Cob3Dotl R k)) :=
  fun X Y f => f ∈ Cob3Dotl.shiftedHom R X Y

variable {R}

/-- The identity of `O` has degree `0` from `O{m}` to `O{m}`. -/
theorem Cob3Dotl.id_mem_shiftedHom (X : FormalShift (Cob3Dotl R k)) :
    𝟙 X.obj ∈ Cob3Dotl.shiftedHom R X X := by
  have h := Cob3Dotl.id_mem_homogeneous (R := R) (Cob3Dotl.smoothing R X.obj)
  rw [← sub_self X.shift] at h
  exact h

/-- The composite of two morphisms of degree `0` between shifted smoothings has degree `0`. -/
theorem Cob3Dotl.comp_mem_shiftedHom {X Y Z : FormalShift (Cob3Dotl R k)} {f : X.obj ⟶ Y.obj}
    {g : Y.obj ⟶ Z.obj} (hf : f ∈ Cob3Dotl.shiftedHom R X Y)
    (hg : g ∈ Cob3Dotl.shiftedHom R Y Z) : f ≫ g ∈ Cob3Dotl.shiftedHom R X Z := by
  have h := Cob3Dotl.comp_mem_homogeneous hf hg
  rw [sub_add_sub_cancel] at h
  exact h

variable (R)

/-- Identities have degree `0` between shifted objects, and so have the composites of morphisms
of degree `0`. -/
instance Cob3Dotl.degreeZero_isMultiplicative (k : ℕ) :
    (Cob3Dotl.degreeZero R k).IsMultiplicative where
  id_mem X := Cob3Dotl.id_mem_shiftedHom X
  comp_mem _ _ hf hg := Cob3Dotl.comp_mem_shiftedHom hf hg

noncomputable section

/-- The category of dotted cobordisms of degree `0` between smoothings with degree shifts, with
coefficients in the commutative ring `R`.  Its objects are the objects `O{m}` of the category of
formal shifts of `Cob³•/l`: a smoothing `O` with `k` boundary points together with an integer
`m`, its degree shift.  A morphism from `O{m}` to `O'{m'}` is a morphism from `O` to `O'` of
`Cob³•/l` that is an `R`-linear combination of classes of dotted cobordisms of degree `m - m'`,
a dot having degree `-2`: these are the morphisms of degree `0` between the shifted objects.
They are composed as in `Cob³•/l`.

Convention: this is the dotted analogue, by Section 11.2, of the restricted category `Cob³₀/l` of Section 10.3, and not that category, which is `BarNatan.Cob3Zero`: the morphisms are dotted cobordisms modulo their local relations, with coefficients in any commutative ring `R`; where `2` is not invertible the two differ, as a handle is then only twice a dot, and the dot is not zero.

See more: bar-natan-tangles-cobordisms p.48
See more: bar-natan-tangles-cobordisms p.51 -/
def ShiftedDotted (R : Type) [CommRing R] (k : ℕ) : Type 1 :=
  WideSubcategory (Cob3Dotl.degreeZero R k)
deriving Category

end

namespace ShiftedDotted

/-- The object `O{m}` of the category of the dotted cobordisms of degree `0`: the smoothing `O`
with `k` boundary points, with its grading shifted up by the integer `m`, the formal degree
shift.

See more: bar-natan-tangles-cobordisms p.47
See more: bar-natan-tangles-cobordisms p.48 -/
noncomputable def of (O : Smoothing k) (m : ℤ) : ShiftedDotted R k :=
  ⟨⟨Cob3Dotl.of R O, m⟩⟩

/-- A morphism of `Cob³•/l` from `O` to `O'` that is homogeneous of degree `m - m'`, as a
morphism from `O{m}` to `O'{m'}`. -/
def homMk {X Y : ShiftedDotted R k} (f : X.obj.obj ⟶ Y.obj.obj)
    (hf : f ∈ Cob3Dotl.shiftedHom R X.obj Y.obj) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The morphisms from `O{m}` to `O'{m'}` are the morphisms from `O` to `O'` of `Cob³•/l` that
are homogeneous of degree `m - m'`. -/
def homEquiv (X Y : ShiftedDotted R k) : (X ⟶ Y) ≃ Cob3Dotl.shiftedHom R X.obj Y.obj where
  toFun f := ⟨f.hom, f.property⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms between two shifted smoothings are added as morphisms of `Cob³•/l`. -/
noncomputable instance instPreadditive : Preadditive (ShiftedDotted R k) where
  homGroup X Y := (homEquiv R X Y).addCommGroup
  add_comp _ _ _ f f' g :=
    WideSubcategory.hom_ext _ (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' :=
    WideSubcategory.hom_ext _ (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- Morphisms between two shifted smoothings are multiplied by the elements of `R` as
morphisms of `Cob³•/l`. -/
noncomputable instance instLinear : Linear R (ShiftedDotted R k) where
  homModule X Y := (homEquiv R X Y).module R
  smul_comp _ _ _ r f g :=
    WideSubcategory.hom_ext _ (Linear.smul_comp (C := Cob3Dotl R k) _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g :=
    WideSubcategory.hom_ext _ (Linear.comp_smul (C := Cob3Dotl R k) _ _ _ f.hom r g.hom)

/-- The functor from the dotted cobordisms of degree `0` between shifted smoothings to
`Cob³•/l` that forgets the shifts. -/
noncomputable def forget (k : ℕ) : ShiftedDotted R k ⥤ Cob3Dotl R k where
  obj X := X.obj.obj
  map f := f.hom

instance forget_additive : (forget R k).Additive where

instance forget_linear : (forget R k).Linear R where

instance forget_faithful : (forget R k).Faithful where
  map_injective h := WideSubcategory.hom_ext _ h

/-- The formal direct sum `M{m}`: the formal direct sum of smoothings `M`, every summand with
its grading shifted up by `m`. -/
def shiftObj (M : Mat_ (Cob3Dotl R k)) (m : ℤ) : Mat_ (ShiftedDotted R k) :=
  ⟨M.ι, fun i => ⟨⟨M.X i, m⟩⟩⟩

/-- The complex of formal direct sums of smoothings `K` over `Cob³•/l` with the chain object in
degree `r` shifted by `m r`, the differentials being those of `K`: it is defined when every
entry of the differential from degree `r` to degree `r + 1` is of degree `0` between the shifted
objects, that is, homogeneous of degree `m r - m (r + 1)`. -/
noncomputable def shiftComplex (K : CochainComplex (Mat_ (Cob3Dotl R k)) ℤ) (m : ℤ → ℤ)
    (hK : ∀ r a b, K.d r (r + 1) a b ∈
      Cob3Dotl.shiftedHom R ⟨(K.X r).X a, m r⟩ ⟨(K.X (r + 1)).X b, m (r + 1)⟩) :
    CochainComplex (Mat_ (ShiftedDotted R k)) ℤ :=
  CochainComplex.of (fun r => shiftObj R (K.X r) (m r))
    (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩)
    (fun r => by
      funext a c
      refine WideSubcategory.hom_ext _ ?_
      have h : ∑ b, K.d r (r + 1) a b ≫ K.d (r + 1) (r + 1 + 1) b c = 0 :=
        congrFun (congrFun (K.d_comp_d r (r + 1) (r + 1 + 1)) a) c
      exact ((forget R k).map_sum _ _).trans h)

/-- The differentials of the shifted complex are those of the complex. -/
theorem shiftComplex_d (K : CochainComplex (Mat_ (Cob3Dotl R k)) ℤ) (m : ℤ → ℤ)
    (hK : ∀ r a b, K.d r (r + 1) a b ∈
      Cob3Dotl.shiftedHom R ⟨(K.X r).X a, m r⟩ ⟨(K.X (r + 1)).X b, m (r + 1)⟩)
    (r : ℤ) (a : (K.X r).ι) (b : (K.X (r + 1)).ι) :
    ((shiftComplex R K m hK).d r (r + 1) a b).hom = K.d r (r + 1) a b := by
  have h := CochainComplex.of_d (fun r => shiftObj R (K.X r) (m r))
    (fun r => (show shiftObj R (K.X r) (m r) ⟶ shiftObj R (K.X (r + 1)) (m (r + 1)) from
      fun a b => ⟨K.d r (r + 1) a b, hK r a b⟩)) r
  exact congrArg InducedWideCategory.Hom.hom (congrFun (congrFun h a) b)

end ShiftedDotted

/-- The image in the formal complexes over `Cob³•/l` of the Khovanov bracket of an oriented
tangle diagram: every cobordism of the bracket is regarded as a dotted cobordism without dots,
taken modulo the local relations. -/
noncomputable def dottedBracketComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    CochainComplex (Mat_ (Cob3Dotl R s.length)) ℤ :=
  ((Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (khovanovBracket T lo so).obj

/-- Every entry of a differential of the image of the Khovanov bracket over `Cob³•/l` is
homogeneous of degree `-1`: it is a saddle without dots up to sign, or zero. -/
theorem dottedBracketComplex_d_mem_homogeneous {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (r : ℤ)
    (a : ((dottedBracketComplex R T lo so).X r).ι)
    (b : ((dottedBracketComplex R T lo so).X (r + 1)).ι) :
    (dottedBracketComplex R T lo so).d r (r + 1) a b ∈ Cob3Dotl.homogeneous R
      (Cob3Dotl.smoothing R (((dottedBracketComplex R T lo so).X r).X a))
      (Cob3Dotl.smoothing R (((dottedBracketComplex R T lo so).X (r + 1)).X b)) (-1) := by
  have hd : (dottedBracketComplex R T lo so).d r (r + 1) =
      (Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.map
        (cubeD T.cubeFreeMap lo so T.numNegative r) := by
    change (Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.map
      ((khovanovBracket T lo so).obj.d r (r + 1)) = _
    exact congrArg _ (CochainComplex.of_d _ _ _)
  rw [hd]
  change (Free.lift ℤ (Cob3.toDotl R s.length)).map
    (cubeEdge T.cubeFreeMap lo (cubeVertex so T.numNegative r a)
      (cubeVertex so T.numNegative (r + 1) b)) ∈
    Cob3Dotl.homogeneous R (T.smoothing (cubeVertex so T.numNegative r a))
      (T.smoothing (cubeVertex so T.numNegative (r + 1) b)) (-1)
  unfold cubeEdge
  split_ifs with h
  · rw [Functor.map_zsmul]
    refine zsmul_mem ?_ _
    have hd : (DottedCobordism.ofCobordism (T.cubeCob (cubeVertex so T.numNegative r a)
        (cubeVertex so T.numNegative (r + 1) b))).deg = -1 := by
      rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
        T.degree_cubeCob_of_isCubeEdge h, h.2]
      push_cast
      ring
    rw [← hd]
    exact (Cob3.lift_toDotl_freeMk R _).symm ▸ Cob3Dotl.homMk_mem_homogeneous _
  · rw [Functor.map_zero]
    exact zero_mem _

/-- Every entry of the differential out of degree `r` of the image of the Khovanov bracket over
`Cob³•/l` is of degree `0` from the smoothings of degree `r` shifted by `r + n₊ - n₋` to the
smoothings of degree `r + 1` shifted by `r + 1 + n₊ - n₋`. -/
theorem dottedBracketComplex_d_mem_shiftedHom {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (r : ℤ)
    (a : ((dottedBracketComplex R T lo so).X r).ι)
    (b : ((dottedBracketComplex R T lo so).X (r + 1)).ι) :
    (dottedBracketComplex R T lo so).d r (r + 1) a b ∈ Cob3Dotl.shiftedHom R
      ⟨((dottedBracketComplex R T lo so).X r).X a, r + T.numPositive - T.numNegative⟩
      ⟨((dottedBracketComplex R T lo so).X (r + 1)).X b,
        r + 1 + T.numPositive - T.numNegative⟩ := by
  have h := dottedBracketComplex_d_mem_homogeneous R T lo so r a b
  have e : (-1 : ℤ) = r + T.numPositive - T.numNegative -
      (r + 1 + T.numPositive - T.numNegative) := by ring
  rw [e] at h
  exact h

/-- The **Khovanov complex over dotted cobordisms** of an oriented tangle diagram `T` whose
ends are prescribed by the string `s`, with `n₊` positive and `n₋` negative crossings: the
complex whose chain object in homological degree `r` is the chain object in degree `r` of the
Khovanov bracket of `T`, every smoothing with its grading shifted up by `r + n₊ - n₋`, and whose
differentials are the differentials of the bracket with every cobordism regarded as a dotted
cobordism without dots, modulo the local relations of `Cob³•/l`.  It is a formal complex of
finite length over the formal direct sums of shifted smoothings: a morphism from `O{m}` to
`O'{m'}` is a morphism of `Cob³•/l` homogeneous of degree `m - m'`, so the differentials are of
degree `0` between the shifted objects.

Convention: the bracket is taken for the auxiliary orders `lo` of the crossings and `so` of the states; this is the complex `Kh(T)` of Definition 6.4 formed over `Cob³•/l` with coefficients in any commutative ring `R`, as Section 11.2 prescribes.

See more: bar-natan-tangles-cobordisms p.26
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def dottedKhovanovComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Kom (Mat_ (ShiftedDotted R s.length)) :=
  ⟨ShiftedDotted.shiftComplex R (dottedBracketComplex R T lo so)
      (fun r => r + T.numPositive - T.numNegative)
      (dottedBracketComplex_d_mem_shiftedHom R T lo so),
    -T.numNegative, (Fintype.card T.Crossing : ℤ) - T.numNegative, fun r hr =>
      @isZero_of_isEmpty (ShiftedDotted R s.length) _ _ _
        (isEmpty_toKob_khovanovBracket_X T lo so r hr)⟩

end BarNatan
