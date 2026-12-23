/-
Tests of the Khovanov complex `Kh(T)` of a tangle diagram.
-/
import Canon.BarNatan.KhovanovComplex
import Canon.Lemmas.BarNatan.HopfChains
import Canon.Lemmas.BarNatan.KhovanovDetect

/-!
# Tests of the Khovanov complex

* The shifted smoothings: the morphisms from `O{m}` to `O'{m'}` are the morphisms homogeneous
  of degree `m - m'`; they are the smoothings with degree shifts of the library of lemmas; a
  smoothing without closed curves has, with any shift, only the integer multiples of the
  identity as endomorphisms, and the identity of a closed smoothing is no morphism between two
  different shifts of it.
* The shifted formal sum `M{m}` and the shifted complex: forgetting the shifts gives back what
  was shifted.
* `Kh(T)`: the chain object in degree `r` is the chain object of the bracket shifted by
  `r + n₊ - n₋`, the differentials are those of the bracket, signed saddles of degree `-1`; the
  complex lives in the degrees from `-n₋` to `n₊`, it begins with the smoothing of all crossings
  by their `0`-smoothing shifted by `n₊ - 2n₋` and ends with the smoothing of all crossings by
  their `1`-smoothing shifted by `2n₊ - n₋`.
* Values: a strand, the two kinks, the two Hopf links.
-/

namespace BarNatan.KhovanovComplexSanity

open CategoryTheory

variable {k : ℕ} {s : List Bool}

/-! ### Shifted smoothings, shifted formal sums and shifted complexes -/

/-- Forgetting the shifts: the functor from the shifted smoothings to `Cob³/l`. -/
noncomputable def forget (k : ℕ) : ShiftedSmoothing k ⥤ Cob3l k where
  obj X := Cob3l.of X.smoothing
  map f := f.1

/-- Forgetting the shifts is additive. -/
instance : (forget k).Additive where

/-- A morphism from `O{m}` to `O'{m'}` is a morphism from `O` to `O'` homogeneous of degree
`m - m'`, and every such morphism is one; identities and composites are those of `Cob³/l`. -/
theorem hom_iff {O O' : Smoothing k} (m m' : ℤ) (f : Cob3l.of O ⟶ Cob3l.of O') :
    (∃ g : ShiftedSmoothing.mk O m ⟶ ShiftedSmoothing.mk O' m', (forget k).map g = f) ↔
      f ∈ Cob3l.homogeneous O O' (m - m') :=
  ⟨fun ⟨g, hg⟩ => hg ▸ g.2, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩

/-- The class of a cobordism of degree `m - m'` is a morphism from `O{m}` to `O'{m'}`. -/
theorem exists_map_eq_homMk {O O' : Smoothing k} (C : Cobordism O O') (m m' : ℤ)
    (h : C.degree = m - m') :
    ∃ g : ShiftedSmoothing.mk O m ⟶ ShiftedSmoothing.mk O' m',
      (forget k).map g = Cob3l.homMk C :=
  (hom_iff m m' _).2 (h ▸ Cob3l.homMk_mem_homogeneous C)

/-- Forgetting the shifts is faithful: a morphism between shifted smoothings is determined by
its underlying morphism of `Cob³/l`. -/
theorem forget_map_injective (X Y : ShiftedSmoothing k) :
    Function.Injective ((forget k).map : (X ⟶ Y) → _) :=
  fun _ _ h => Subtype.ext h

/-- From the shifted smoothings to the smoothings with degree shifts of the library of lemmas:
the same smoothing, the same shift, the same morphisms. -/
noncomputable def toGCob3l (k : ℕ) : ShiftedSmoothing k ⥤ GCob3l k where
  obj X := ⟨X.smoothing, X.shift⟩
  map f := f

/-- From the smoothings with degree shifts of the library of lemmas back to the shifted
smoothings. -/
noncomputable def ofGCob3l (k : ℕ) : GCob3l k ⥤ ShiftedSmoothing k where
  obj Y := ShiftedSmoothing.mk Y.smoothing Y.shift
  map f := f

/-- The shifted smoothings with their morphisms are the smoothings with degree shifts of the
library of lemmas: the two categories correspond object by object and morphism by morphism,
with the same underlying morphisms of `Cob³/l`. -/
theorem toGCob3l_comp_ofGCob3l :
    toGCob3l k ⋙ ofGCob3l k = 𝟭 _ ∧ ofGCob3l k ⋙ toGCob3l k = 𝟭 _ ∧
      ∀ (X Y : ShiftedSmoothing k) (f : X ⟶ Y),
        GCob3l.Hom.val ((toGCob3l k).map f) = (forget k).map f :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- A smoothing without closed curves, with any shift, has only the integer multiples of the
identity as endomorphisms: between shifted smoothings only the morphisms of degree `0` are
left. -/
theorem exists_eq_zsmul_id (O : Smoothing k) [IsEmpty O.Loop] (m : ℤ)
    (f : ShiftedSmoothing.mk O m ⟶ ShiftedSmoothing.mk O m) : ∃ n : ℤ, f = n • 𝟙 _ := by
  have hf : (forget k).map f ∈ Cob3l.homogeneous O O (m - m) := f.2
  rw [sub_self] at hf
  obtain ⟨n, hn⟩ := Cob3l.exists_eq_zsmul_id_of_mem_homogeneous hf
  refine ⟨n, forget_map_injective _ _ (hn.trans ?_)⟩
  exact ((forget k).map_zsmul (f := 𝟙 (ShiftedSmoothing.mk O m)) (r := n)).symm

/-- The shifts are not idle: the identity of a closed smoothing `O` is homogeneous of degree
`d` only for `d = 0`, so for `m ≠ m'` no morphism from `O{m}` to `O{m'}` is the identity
of `O`. -/
theorem forget_map_ne_id (O : Smoothing 0) {m m' : ℤ} (h : m ≠ m')
    (f : ShiftedSmoothing.mk O m ⟶ ShiftedSmoothing.mk O m') :
    (forget 0).map f ≠ 𝟙 (Cob3l.of O) := by
  intro hf
  have hmem : 𝟙 (Cob3l.of O) ∈ Cob3l.homogeneous O O (m - m') := hf ▸ f.2
  have hd := Cob3l.stateDegree_eq_of_khovanovCoeff_ne_zero hmem (S := ∅) (S' := ∅)
    (by rw [Cob3l.khovanovCoeff_id, if_pos rfl]; exact one_ne_zero)
  omega

/-- The summands of `M{m}` are the summands of `M`, all with the shift `m`. -/
theorem shiftObj_X (M : Mat_ (Cob3l k)) (m : ℤ) (i : M.ι) :
    (ShiftedSmoothing.shiftObj M m).X i = ShiftedSmoothing.mk (M.X i).smoothing m :=
  rfl

/-- Forgetting the shifts of `M{m}` gives `M`. -/
theorem forget_shiftObj (M : Mat_ (Cob3l k)) (m : ℤ) :
    (forget k).mapMat_.obj (ShiftedSmoothing.shiftObj M m) = M :=
  rfl

/-- The chain objects of a shifted complex are the shifted chain objects. -/
theorem shiftComplex_X (K : CochainComplex (Mat_ (Cob3l k)) ℤ) (m : ℤ → ℤ)
    (hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
      ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))) (r : ℤ) :
    (ShiftedSmoothing.shiftComplex K m hK).X r = ShiftedSmoothing.shiftObj (K.X r) (m r) :=
  rfl

/-- The differentials of a shifted complex have the entries of the differentials of the
complex. -/
theorem shiftComplex_d_val (K : CochainComplex (Mat_ (Cob3l k)) ℤ) (m : ℤ → ℤ)
    (hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
      ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))) (r : ℤ)
    (a : (K.X r).ι) (b : (K.X (r + 1)).ι) :
    (forget k).map ((ShiftedSmoothing.shiftComplex K m hK).d r (r + 1) a b) =
      K.d r (r + 1) a b := by
  have h : (ShiftedSmoothing.shiftComplex K m hK).d r (r + 1) =
      fun a b => ⟨K.d r (r + 1) a b, hK r a b⟩ := by
    exact CochainComplex.of_d (fun r => ShiftedSmoothing.shiftObj (K.X r) (m r))
      (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩) r
  rw [h]
  rfl

/-- Forgetting the shifts of a shifted complex gives the complex back. -/
theorem forget_shiftComplex (K : CochainComplex (Mat_ (Cob3l k)) ℤ) (m : ℤ → ℤ)
    (hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
      ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))) :
    ((forget k).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (ShiftedSmoothing.shiftComplex K m hK) = K := by
  refine HomologicalComplex.ext rfl fun i j hij => ?_
  obtain rfl : i + 1 = j := hij
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  rw [Functor.mapHomologicalComplex_obj_d]
  funext a b
  exact shiftComplex_d_val K m hK i a b

/-! ### The Khovanov complex -/

/-- The chain object of `Kh(T)` in degree `r` is the chain object of the bracket in degree `r`,
shifted by `r + n₊ - n₋`. -/
theorem khovanovComplex_X (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) :
    (khovanovComplex T lo so).obj.X r =
      ShiftedSmoothing.shiftObj (((toKob s.length).obj (khovanovBracket T lo so)).obj.X r)
        (r + T.numPositive - T.numNegative) :=
  rfl

/-- Every summand of `Kh(T)` in degree `r` is a smoothing of `T` in a state with `r + n₋`
crossings smoothed by their `1`-smoothing, with the shift `r + n₊ - n₋`. -/
theorem khovanovComplex_X_X (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card) :
    ((khovanovComplex T lo so).obj.X r).X a =
        ShiftedSmoothing.mk (T.smoothing (cubeVertex so T.numNegative r a))
          (r + T.numPositive - T.numNegative) ∧
      (cubeHeight (cubeVertex so T.numNegative r a) : ℤ) = r + T.numNegative :=
  ⟨rfl, (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so _ r a)⟩

/-- Forgetting the shifts of `Kh(T)` gives the Khovanov bracket of `T` within `Kob`. -/
theorem forget_khovanovComplex (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    ((forget s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (khovanovComplex T lo so).obj = ((toKob s.length).obj (khovanovBracket T lo so)).obj :=
  forget_shiftComplex _ _ _

/-- The differentials of `Kh(T)` have the entries of the differentials of the bracket. -/
theorem khovanovComplex_d_val (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ)
    (a : (((toKob s.length).obj (khovanovBracket T lo so)).obj.X r).ι)
    (b : (((toKob s.length).obj (khovanovBracket T lo so)).obj.X (r + 1)).ι) :
    (forget s.length).map ((khovanovComplex T lo so).obj.d r (r + 1) a b) =
      ((toKob s.length).obj (khovanovBracket T lo so)).obj.d r (r + 1) a b :=
  shiftComplex_d_val ((toKob s.length).obj (khovanovBracket T lo so)).obj _ _ r a b

/-- The entry of a differential of `Kh(T)` from a state to a state with one more crossing
smoothed by its `1`-smoothing is the class of the saddle cobordism with its sign, and the other
entries are zero; every entry is homogeneous of degree `-1`. -/
theorem khovanovComplex_d_val_eq (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ)
    (a : (((toKob s.length).obj (khovanovBracket T lo so)).obj.X r).ι)
    (b : (((toKob s.length).obj (khovanovBracket T lo so)).obj.X (r + 1)).ι) :
    (forget s.length).map ((khovanovComplex T lo so).obj.d r (r + 1) a b) =
        cubeEdge T.cubeEdgeMap lo (cubeVertex so T.numNegative r a)
          (cubeVertex so T.numNegative (r + 1) b) ∧
      (forget s.length).map ((khovanovComplex T lo so).obj.d r (r + 1) a b) ∈
        Cob3l.homogeneous (T.smoothing (cubeVertex so T.numNegative r a))
          (T.smoothing (cubeVertex so T.numNegative (r + 1) b)) (-1) := by
  have h := khovanovComplex_d_val T lo so r a b
  refine ⟨h.trans ?_, ?_⟩
  · refine (congrFun (congrFun (toKob_khovanovBracket_d T lo so r) a) b).trans ?_
    change (Cob3l.quotient s.length).map
      (cubeEdge T.cubeFreeMap lo (cubeVertex so T.numNegative r a)
        (cubeVertex so T.numNegative (r + 1) b)) = _
    unfold cubeEdge
    split_ifs
    · rw [Functor.map_zsmul]
      rfl
    · exact Functor.map_zero _ _ _
  · rw [h]
    exact toKob_khovanovBracket_d_mem_homogeneous T lo so r a b

/-- `Kh(T)` lives in the homological degrees from `-n₋` to `n₊`. -/
theorem isZero_khovanovComplex_X (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ)
    (hr : r < -(T.numNegative : ℤ) ∨ (T.numPositive : ℤ) < r) :
    Limits.IsZero ((khovanovComplex T lo so).obj.X r) := by
  have hc := T.card_crossing_eq
  have : IsEmpty ((khovanovComplex T lo so).obj.X r).ι :=
    isEmpty_toKob_khovanovBracket_X T lo so r (by omega)
  exact isZero_of_isEmpty _

/-- The number of summands of `Kh(T)` in degree `r` is the number of states of `T` with
`r + n₋` crossings smoothed by their `1`-smoothing. -/
theorem card_khovanovComplex_X (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) :
    Fintype.card ((khovanovComplex T lo so).obj.X r).ι =
      (Finset.univ.filter fun t : T.State => (cubeHeight t : ℤ) = r + T.numNegative).card :=
  Fintype.card_fin _

/-- `Kh(T)` begins, in degree `-n₋`, with the smoothing of all crossings by their
`0`-smoothing, shifted by `n₊ - 2n₋`. -/
theorem khovanovComplex_X_bottom (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    Fintype.card ((khovanovComplex T lo so).obj.X (-T.numNegative)).ι = 1 ∧
      ∀ a, ((khovanovComplex T lo so).obj.X (-T.numNegative)).X a =
        ShiftedSmoothing.mk (T.smoothing fun _ => false)
          (T.numPositive - 2 * T.numNegative) := by
  have hl := cubeLayer_neg (ι := T.Crossing) T.numNegative
  refine ⟨(Fintype.card_fin _).trans (by rw [hl, Finset.card_singleton]), fun a => ?_⟩
  have ha := cubeVertex_mem so T.numNegative (-T.numNegative) a
  rw [hl, Finset.mem_singleton] at ha
  rw [(khovanovComplex_X_X T lo so _ a).1, ha]
  congr 1
  ring

/-- `Kh(T)` ends, in degree `n₊`, with the smoothing of all crossings by their `1`-smoothing,
shifted by `2n₊ - n₋`. -/
theorem khovanovComplex_X_top (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    Fintype.card ((khovanovComplex T lo so).obj.X T.numPositive).ι = 1 ∧
      ∀ a, ((khovanovComplex T lo so).obj.X T.numPositive).X a =
        ShiftedSmoothing.mk (T.smoothing fun _ => true) (2 * T.numPositive - T.numNegative) := by
  have hc : (T.numPositive : ℤ) = (Fintype.card T.Crossing : ℤ) - T.numNegative := by
    rw [T.card_crossing_eq]
    push_cast
    ring
  have hl := cubeLayer_card_sub (ι := T.Crossing) T.numNegative
  rw [← hc] at hl
  refine ⟨(Fintype.card_fin _).trans (by rw [hl, Finset.card_singleton]), fun a => ?_⟩
  have ha := cubeVertex_mem so T.numNegative T.numPositive a
  rw [hl, Finset.mem_singleton] at ha
  rw [(khovanovComplex_X_X T lo so _ a).1, ha]
  congr 1
  ring

/-- The number of summands of `Kh(T)` in a degree `r ≥ -n₋` is the binomial coefficient
`n₊ + n₋` choose `r + n₋`, and all of them carry the shift `r + n₊ - n₋`; here the numbers
`n₊ = p` and `n₋ = n` are given. -/
theorem khovanovComplex_X_eq (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) {p n : ℕ} (hp : T.numPositive = p) (hn : T.numNegative = n)
    (r : ℤ) (hr : -(n : ℤ) ≤ r) :
    Fintype.card ((khovanovComplex T lo so).obj.X r).ι = (p + n).choose (r + n).toNat ∧
      ∀ a, (((khovanovComplex T lo so).obj.X r).X a).shift = r + p - n := by
  subst hp hn
  refine ⟨(Fintype.card_fin _).trans ?_, fun a => rfl⟩
  rw [card_cubeLayer _ _ (by omega), T.card_crossing_eq]

/-! ### Values -/

open OrientedTangleDiagram

/-- A strand has no crossings; the curl of the kink `kink false a` is a positive crossing and
that of `kink true a` a negative one. -/
theorem numPositive_strand_kink : ∀ a : Bool,
    ((strand a).numPositive = 0 ∧ (strand a).numNegative = 0) ∧
      ((kink false a).numPositive = 1 ∧ (kink false a).numNegative = 0) ∧
      (kink true a).numPositive = 0 ∧ (kink true a).numNegative = 1 := by
  decide

/-- A strand without crossings: `Kh` is the strand itself, with the shift `0`, in degree `0`. -/
theorem khovanovComplex_strand (a : Bool) (lo : LinearOrder (strand a).Crossing)
    (so : LinearOrder (strand a).State) :
    (Fintype.card ((khovanovComplex (strand a) lo so).obj.X 0).ι = 1 ∧
        ∀ i, (((khovanovComplex (strand a) lo so).obj.X 0).X i).shift = 0) ∧
      ∀ r : ℤ, r ≠ 0 → Limits.IsZero ((khovanovComplex (strand a) lo so).obj.X r) := by
  have hp : (strand a).numPositive = 0 := (numPositive_strand_kink a).1.1
  have hn : (strand a).numNegative = 0 := (numPositive_strand_kink a).1.2
  obtain ⟨h1, h2⟩ := khovanovComplex_X_eq (strand a) lo so hp hn 0 (by norm_num)
  refine ⟨⟨h1.trans (by decide), fun i => (h2 i).trans (by norm_num)⟩, fun r hr => ?_⟩
  refine isZero_khovanovComplex_X (strand a) lo so r ?_
  rw [hp, hn]
  push_cast
  omega

/-- The positive kink: `Kh` has one summand with the shift `1` in degree `0` and one summand
with the shift `2` in degree `1`. -/
theorem khovanovComplex_kink_positive (a : Bool) (lo : LinearOrder (kink false a).Crossing)
    (so : LinearOrder (kink false a).State) :
    (Fintype.card ((khovanovComplex (kink false a) lo so).obj.X 0).ι = 1 ∧
        ∀ i, (((khovanovComplex (kink false a) lo so).obj.X 0).X i).shift = 1) ∧
      (Fintype.card ((khovanovComplex (kink false a) lo so).obj.X 1).ι = 1 ∧
        ∀ i, (((khovanovComplex (kink false a) lo so).obj.X 1).X i).shift = 2) ∧
      ∀ r : ℤ, r < 0 ∨ 1 < r →
        Limits.IsZero ((khovanovComplex (kink false a) lo so).obj.X r) := by
  have hp : (kink false a).numPositive = 1 := (numPositive_strand_kink a).2.1.1
  have hn : (kink false a).numNegative = 0 := (numPositive_strand_kink a).2.1.2
  obtain ⟨h1, h2⟩ := khovanovComplex_X_eq (kink false a) lo so hp hn 0 (by norm_num)
  obtain ⟨h3, h4⟩ := khovanovComplex_X_eq (kink false a) lo so hp hn 1 (by norm_num)
  refine ⟨⟨h1.trans (by decide), fun i => (h2 i).trans (by norm_num)⟩,
    ⟨h3.trans (by decide), fun i => (h4 i).trans (by norm_num)⟩, fun r hr => ?_⟩
  refine isZero_khovanovComplex_X (kink false a) lo so r ?_
  rw [hp, hn]
  push_cast
  omega

/-- The negative kink: `Kh` has one summand with the shift `-2` in degree `-1` and one summand
with the shift `-1` in degree `0`. -/
theorem khovanovComplex_kink_negative (a : Bool) (lo : LinearOrder (kink true a).Crossing)
    (so : LinearOrder (kink true a).State) :
    (Fintype.card ((khovanovComplex (kink true a) lo so).obj.X (-1)).ι = 1 ∧
        ∀ i, (((khovanovComplex (kink true a) lo so).obj.X (-1)).X i).shift = -2) ∧
      (Fintype.card ((khovanovComplex (kink true a) lo so).obj.X 0).ι = 1 ∧
        ∀ i, (((khovanovComplex (kink true a) lo so).obj.X 0).X i).shift = -1) ∧
      ∀ r : ℤ, r < -1 ∨ 0 < r →
        Limits.IsZero ((khovanovComplex (kink true a) lo so).obj.X r) := by
  have hp : (kink true a).numPositive = 0 := (numPositive_strand_kink a).2.2.1
  have hn : (kink true a).numNegative = 1 := (numPositive_strand_kink a).2.2.2
  obtain ⟨h1, h2⟩ := khovanovComplex_X_eq (kink true a) lo so hp hn (-1) (by norm_num)
  obtain ⟨h3, h4⟩ := khovanovComplex_X_eq (kink true a) lo so hp hn 0 (by norm_num)
  refine ⟨⟨h1.trans (by decide), fun i => (h2 i).trans (by norm_num)⟩,
    ⟨h3.trans (by decide), fun i => (h4 i).trans (by norm_num)⟩, fun r hr => ?_⟩
  refine isZero_khovanovComplex_X (kink true a) lo so r ?_
  rw [hp, hn]
  push_cast
  omega

/-- The positive Hopf link: `Kh` has `1`, `2`, `1` summands in the degrees `0`, `1`, `2`, with
the shifts `2`, `3`, `4`. -/
theorem khovanovComplex_hopfLink_positive (lo : LinearOrder (hopfLink true).Crossing)
    (so : LinearOrder (hopfLink true).State) :
    (Fintype.card ((khovanovComplex (hopfLink true) lo so).obj.X 0).ι = 1 ∧
        ∀ i, (((khovanovComplex (hopfLink true) lo so).obj.X 0).X i).shift = 2) ∧
      (Fintype.card ((khovanovComplex (hopfLink true) lo so).obj.X 1).ι = 2 ∧
        ∀ i, (((khovanovComplex (hopfLink true) lo so).obj.X 1).X i).shift = 3) ∧
      (Fintype.card ((khovanovComplex (hopfLink true) lo so).obj.X 2).ι = 1 ∧
        ∀ i, (((khovanovComplex (hopfLink true) lo so).obj.X 2).X i).shift = 4) ∧
      ∀ r : ℤ, r < 0 ∨ 2 < r →
        Limits.IsZero ((khovanovComplex (hopfLink true) lo so).obj.X r) := by
  have hp : (hopfLink true).numPositive = 2 := hopfLink_numPositive.1
  have hn : (hopfLink true).numNegative = 0 := hopfLink_numPositive.2.1
  obtain ⟨h1, h2⟩ := khovanovComplex_X_eq (hopfLink true) lo so hp hn 0 (by norm_num)
  obtain ⟨h3, h4⟩ := khovanovComplex_X_eq (hopfLink true) lo so hp hn 1 (by norm_num)
  obtain ⟨h5, h6⟩ := khovanovComplex_X_eq (hopfLink true) lo so hp hn 2 (by norm_num)
  refine ⟨⟨h1.trans (by decide), fun i => (h2 i).trans (by norm_num)⟩,
    ⟨h3.trans (by decide), fun i => (h4 i).trans (by norm_num)⟩,
    ⟨h5.trans (by decide), fun i => (h6 i).trans (by norm_num)⟩, fun r hr => ?_⟩
  refine isZero_khovanovComplex_X (hopfLink true) lo so r ?_
  rw [hp, hn]
  push_cast
  omega

/-- The negative Hopf link: `Kh` has `1`, `2`, `1` summands in the degrees `-2`, `-1`, `0`, with
the shifts `-4`, `-3`, `-2`. -/
theorem khovanovComplex_hopfLink_negative (lo : LinearOrder (hopfLink false).Crossing)
    (so : LinearOrder (hopfLink false).State) :
    (Fintype.card ((khovanovComplex (hopfLink false) lo so).obj.X (-2)).ι = 1 ∧
        ∀ i, (((khovanovComplex (hopfLink false) lo so).obj.X (-2)).X i).shift = -4) ∧
      (Fintype.card ((khovanovComplex (hopfLink false) lo so).obj.X (-1)).ι = 2 ∧
        ∀ i, (((khovanovComplex (hopfLink false) lo so).obj.X (-1)).X i).shift = -3) ∧
      (Fintype.card ((khovanovComplex (hopfLink false) lo so).obj.X 0).ι = 1 ∧
        ∀ i, (((khovanovComplex (hopfLink false) lo so).obj.X 0).X i).shift = -2) ∧
      ∀ r : ℤ, r < -2 ∨ 0 < r →
        Limits.IsZero ((khovanovComplex (hopfLink false) lo so).obj.X r) := by
  have hp : (hopfLink false).numPositive = 0 := hopfLink_numPositive.2.2.1
  have hn : (hopfLink false).numNegative = 2 := hopfLink_numPositive.2.2.2
  obtain ⟨h1, h2⟩ := khovanovComplex_X_eq (hopfLink false) lo so hp hn (-2) (by norm_num)
  obtain ⟨h3, h4⟩ := khovanovComplex_X_eq (hopfLink false) lo so hp hn (-1) (by norm_num)
  obtain ⟨h5, h6⟩ := khovanovComplex_X_eq (hopfLink false) lo so hp hn 0 (by norm_num)
  refine ⟨⟨h1.trans (by decide), fun i => (h2 i).trans (by norm_num)⟩,
    ⟨h3.trans (by decide), fun i => (h4 i).trans (by norm_num)⟩,
    ⟨h5.trans (by decide), fun i => (h6 i).trans (by norm_num)⟩, fun r hr => ?_⟩
  refine isZero_khovanovComplex_X (hopfLink false) lo so r ?_
  rw [hp, hn]
  push_cast
  omega

/-- The shifts matter: the two Hopf links have the same underlying diagram and hence the same
smoothings, but the lowest summand of `Kh` is shifted by `2` for the positive one and by `-4`
for the negative one; in particular no shift vanishes, and `Kh` is not the bracket with all
shifts `0`. -/
theorem shift_hopfLink_ne (lo : LinearOrder (hopfLink true).Crossing)
    (so : LinearOrder (hopfLink true).State) (lo' : LinearOrder (hopfLink false).Crossing)
    (so' : LinearOrder (hopfLink false).State)
    (i : ((khovanovComplex (hopfLink true) lo so).obj.X 0).ι)
    (j : ((khovanovComplex (hopfLink false) lo' so').obj.X (-2)).ι) :
    (((khovanovComplex (hopfLink true) lo so).obj.X 0).X i).shift ≠ 0 ∧
      (((khovanovComplex (hopfLink true) lo so).obj.X 0).X i).shift ≠
        (((khovanovComplex (hopfLink false) lo' so').obj.X (-2)).X j).shift := by
  rw [(khovanovComplex_hopfLink_positive lo so).1.2 i,
    (khovanovComplex_hopfLink_negative lo' so').1.2 j]
  decide

end BarNatan.KhovanovComplexSanity
