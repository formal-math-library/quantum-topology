/-
Tests for the dotted cobordisms of degree `0` between shifted smoothings and for the Khovanov
complex of a tangle diagram over dotted cobordisms.
-/
import Canon.BarNatan.DottedKob.Sanity
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.KhovanovComplex
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.BarNatan.DottedCircle
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace

/-!
# Tests for `ShiftedDotted` and for the dotted Khovanov complex

The category `ShiftedDotted R k`: a dotted cobordism of degree `m - m'` is a morphism from
`O{m}` to `O'{m'}`, so the disk is a morphism from `∅{1}` to the circle `○{0}` and the disk with
one dot a morphism from `∅{0}` to `○{1}`; over a ring that is not zero the disk is a morphism
from `∅{m}` to `○{m'}` only for `m - m' = 1`, and the disk with one dot only for
`m - m' = -1`.  The morphisms from `O{m}` to `O'{m'}` are exactly the combinations of dotted
cobordisms of degree `m - m'`, they are composed and added as in `Cob³•/l`, they depend only on
`m - m'`, and every morphism of `Cob³•/l` is a sum of morphisms of degree `0` between shifted
objects.  They are the morphisms of degree `0` of the graded category that the formal shifts
make of `Cob³•/l`, and they contain the images of the morphisms of degree `0` between the
shifted smoothings of `Cob³/l`.  The circle `○{m}` is the direct sum of `∅{m + 1}` and
`∅{m - 1}`, so that a trace takes on the identity of `○{m}` the sum of its values on the
identities of `∅{m + 1}` and `∅{m - 1}`.

The dotted Khovanov complex: forgetting the shifts gives the image of the Khovanov bracket; it
is the image of the Khovanov complex `Kh(T)` over `Cob³/l`, with the same shifts; the chain
object in degree `r` is shifted by `r + n₊ - n₋`; the complex begins in degree `-n₋` with the
smoothing in which every crossing has its `0`-smoothing, shifted by `n₊ - 2 n₋`, and ends in
degree `n₊` with the smoothing in which every crossing has its `1`-smoothing, shifted by
`2 n₊ - n₋`; for the curl with a positive crossing these are the shifts `1` and `2` in the
degrees `0` and `1`, and for the curl with a negative crossing the shifts `-2` and `-1` in the
degrees `-1` and `0`.  Other orders of the crossings and of the states, or another numbering of
the crossings, give an isomorphic complex; diagrams of the same oriented tangle give complexes
that are homotopy equivalent over the dotted cobordisms of degree `0`, so the complex of a curl,
with its shifts, is homotopy equivalent to the complex of the strand.
-/

namespace BarNatan

namespace DottedShiftedSanity

open CategoryTheory

variable (R : Type) [CommRing R] {k : ℕ}

/-! ### The objects of `ShiftedDotted` -/

/-- The objects of `ShiftedDotted R k` are the smoothings with a degree shift: `O{m}` is the
smoothing `O`, as an object of `Cob³•/l`, with the formal shift `m`; every object is an `O{m}`,
for one smoothing `O` and one integer `m`. -/
theorem of_eq_iff (O O' : Smoothing k) (m m' : ℤ) :
    ShiftedDotted.of R O m = ⟨⟨Cob3Dotl.of R O, m⟩⟩ ∧
      (ShiftedDotted.forget R k).obj (ShiftedDotted.of R O m) = Cob3Dotl.of R O ∧
      (ShiftedDotted.of R O m).obj.shift = m ∧
      (ShiftedDotted.of R O m = ShiftedDotted.of R O' m' ↔ O = O' ∧ m = m') ∧
      ∀ X : ShiftedDotted R k, ∃ (P : Smoothing k) (n : ℤ), X = ShiftedDotted.of R P n := by
  refine ⟨rfl, rfl, rfl, ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩,
    fun X => ⟨Cob3Dotl.smoothing R X.obj.obj, X.obj.shift, rfl⟩⟩
  · exact congrArg (fun X : ShiftedDotted R k => Cob3Dotl.smoothing R X.obj.obj) h
  · exact congrArg (fun X : ShiftedDotted R k => X.obj.shift) h

/-! ### The morphisms of `ShiftedDotted` -/

/-- The morphisms from `O{m}` to `O'{m'}` are exactly the morphisms from `O` to `O'` of
`Cob³•/l` that are `R`-linear combinations of classes of dotted cobordisms of degree
`m - m'`. -/
theorem exists_map_eq_iff {O O' : Smoothing k} (m m' : ℤ)
    (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    (∃ g : ShiftedDotted.of R O m ⟶ ShiftedDotted.of R O' m',
        (ShiftedDotted.forget R k).map g = f) ↔
      f ∈ Submodule.span R
        {x | ∃ C : DottedCobordism O O', C.deg = m - m' ∧ x = Cob3Dotl.homMk R C} :=
  ⟨fun ⟨g, hg⟩ => hg ▸ g.property, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩

/-- A dotted cobordism of degree `m - m'` is a morphism from `O{m}` to `O'{m'}`. -/
theorem exists_map_eq_homMk {O O' : Smoothing k} (C : DottedCobordism O O') (m m' : ℤ)
    (h : C.deg = m - m') :
    ∃ g : ShiftedDotted.of R O m ⟶ ShiftedDotted.of R O' m',
      (ShiftedDotted.forget R k).map g = Cob3Dotl.homMk R C :=
  (exists_map_eq_iff R m m' _).2 (Submodule.subset_span ⟨C, h, rfl⟩)

/-- The disk bounded by the circle is a morphism from `∅{1}` to `○{0}` and from `∅{0}` to
`○{-1}`; the disk with one dot is a morphism from `∅{0}` to `○{1}` and from `∅{-1}` to
`○{0}`. -/
theorem exists_map_eq_examples :
    (∃ g : ShiftedDotted.of R (Smoothing.circles 0) 1 ⟶
        ShiftedDotted.of R (Smoothing.circles 1) 0,
      (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R (DottedCobordism.cup 0)) ∧
    (∃ g : ShiftedDotted.of R (Smoothing.circles 0) 0 ⟶
        ShiftedDotted.of R (Smoothing.circles 1) (-1),
      (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R (DottedCobordism.cup 0)) ∧
    (∃ g : ShiftedDotted.of R (Smoothing.circles 0) 0 ⟶
        ShiftedDotted.of R (Smoothing.circles 1) 1,
      (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R (DottedCobordism.cup 1)) ∧
    ∃ g : ShiftedDotted.of R (Smoothing.circles 0) (-1) ⟶
        ShiftedDotted.of R (Smoothing.circles 1) 0,
      (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R (DottedCobordism.cup 1) :=
  ⟨exists_map_eq_homMk R _ _ _ (by decide), exists_map_eq_homMk R _ _ _ (by decide),
    exists_map_eq_homMk R _ _ _ (by decide), exists_map_eq_homMk R _ _ _ (by decide)⟩

/-- The saddle along an edge of the cube of a tangle diagram, from a state to a state with one
more crossing smoothed by its `1`-smoothing, regarded as a dotted cobordism without dots, is a
morphism from `O{m}` to `O'{m + 1}`: a saddle has degree `-1`. -/
theorem exists_map_eq_cubeCob (T : TangleDiagram k) {t t' : T.State} (h : IsCubeEdge t t')
    (m : ℤ) :
    ∃ g : ShiftedDotted.of R (T.smoothing t) m ⟶ ShiftedDotted.of R (T.smoothing t') (m + 1),
      (ShiftedDotted.forget R k).map g =
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob t t')) := by
  refine exists_map_eq_homMk R _ _ _ ?_
  rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
    T.degree_cubeCob_of_isCubeEdge h, h.2]
  push_cast
  ring

/-- Over a ring that is not zero, the disk bounded by the circle is a morphism from `∅{m}` to
`○{m'}` only if `m - m'` is its degree `1`, and the disk with one dot only if `m - m'` is its
degree `-1`: the disk is not a morphism from `∅{0}` to `○{0}`, nor from `∅{0}` to `○{1}`. -/
theorem exists_map_eq_homMk_cup_iff [Nontrivial R] (m m' : ℤ) :
    ((∃ g : ShiftedDotted.of R (Smoothing.circles 0) m ⟶
          ShiftedDotted.of R (Smoothing.circles 1) m',
        (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R (DottedCobordism.cup 0)) ↔
      m - m' = 1) ∧
    ((∃ g : ShiftedDotted.of R (Smoothing.circles 0) m ⟶
          ShiftedDotted.of R (Smoothing.circles 1) m',
        (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R (DottedCobordism.cup 1)) ↔
      m - m' = -1) := by
  have key : ∀ (C : DottedCobordism (Smoothing.circles 0) (Smoothing.circles 1)) (d : ℤ),
      C.deg = d → Cob3Dotl.homMk R C ≠ 0 →
      ((∃ g : ShiftedDotted.of R (Smoothing.circles 0) m ⟶
          ShiftedDotted.of R (Smoothing.circles 1) m',
        (ShiftedDotted.forget R 0).map g = Cob3Dotl.homMk R C) ↔ m - m' = d) := by
    intro C d hd hC
    refine ⟨fun ⟨g, hg⟩ => ?_, fun h => exists_map_eq_homMk R _ _ _ (hd.trans h.symm)⟩
    by_contra hne
    have h1 : Cob3Dotl.homMk R C ∈
        Cob3Dotl.homDeg R (Smoothing.circles 0) (Smoothing.circles 1) (m - m') := by
      rw [← Cob3Dotl.homogeneous_eq_homDeg, ← hg]
      exact g.property
    have h2 : Cob3Dotl.homMk R C ∈
        Cob3Dotl.homDeg R (Smoothing.circles 0) (Smoothing.circles 1) d := by
      rw [← Cob3Dotl.homogeneous_eq_homDeg, ← hd]
      exact Cob3Dotl.homMk_mem_homogeneous _
    exact hC (Submodule.disjoint_def.1 ((Cob3Dotl.iSupIndep_homDeg R (Smoothing.circles 0)
      (Smoothing.circles 1)).pairwiseDisjoint hne) _ h1 h2)
  refine ⟨key _ 1 DottedCobordism.deg_cup_zero (Cob3Dotl.homMk_cup_ne_zero R),
    key _ (-1) DottedCobordism.deg_cup_one fun h => ?_⟩
  refine Cob3Dotl.id_ne_zero R (Smoothing.circles 0) ?_
  rw [← Cob3Dotl.homMk_cup_one_comp_homMk_cap_zero, h, Limits.zero_comp]

/-- Composition and addition of the morphisms between shifted smoothings are those of
`Cob³•/l`, and two morphisms that are equal in `Cob³•/l` are equal. -/
theorem forget_map_comp_add {X Y Z : ShiftedDotted R k} (f f' : X ⟶ Y) (g : Y ⟶ Z) :
    (ShiftedDotted.forget R k).map (f ≫ g) =
        (ShiftedDotted.forget R k).map f ≫ (ShiftedDotted.forget R k).map g ∧
      (ShiftedDotted.forget R k).map (f + f') =
        (ShiftedDotted.forget R k).map f + (ShiftedDotted.forget R k).map f' ∧
      ((ShiftedDotted.forget R k).map f = (ShiftedDotted.forget R k).map f' → f = f') :=
  ⟨rfl, rfl, fun h => (ShiftedDotted.forget R k).map_injective h⟩

/-- The morphisms from `O{m}` to `O'{m'}` depend only on `m - m'`: shifting both objects by `n`
does not change them. -/
theorem exists_equiv_shift {O O' : Smoothing k} (m m' n : ℤ) :
    ∃ e : (ShiftedDotted.of R O m ⟶ ShiftedDotted.of R O' m') ≃
        (ShiftedDotted.of R O (m + n) ⟶ ShiftedDotted.of R O' (m' + n)),
      ∀ f, (ShiftedDotted.forget R k).map (e f) = (ShiftedDotted.forget R k).map f := by
  have h : ∀ f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O',
      (∃ g : ShiftedDotted.of R O m ⟶ ShiftedDotted.of R O' m',
        (ShiftedDotted.forget R k).map g = f) ↔
      ∃ g : ShiftedDotted.of R O (m + n) ⟶ ShiftedDotted.of R O' (m' + n),
        (ShiftedDotted.forget R k).map g = f := fun f => by
    rw [exists_map_eq_iff, exists_map_eq_iff, add_sub_add_right_eq_sub]
  refine ⟨⟨fun f => ⟨f.hom, ?_⟩, fun f => ⟨f.hom, ?_⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  · obtain ⟨g, hg⟩ := (h f.hom).1 ⟨f, rfl⟩
    exact hg ▸ g.property
  · obtain ⟨g, hg⟩ := (h f.hom).2 ⟨f, rfl⟩
    exact hg ▸ g.property

/-- Every morphism of `Cob³•/l` is a sum of morphisms of degree `0` between shifted objects:
the morphisms from `O{d}` to `O'{0}`, for the integers `d`, span the morphisms from `O` to
`O'`. -/
theorem iSup_span_forget_eq_top (O O' : Smoothing k) :
    ⨆ d : ℤ, Submodule.span R {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' |
        ∃ g : ShiftedDotted.of R O d ⟶ ShiftedDotted.of R O' 0,
          (ShiftedDotted.forget R k).map g = f} = ⊤ := by
  rw [← Cob3Dotl.iSup_homDeg R O O']
  refine iSup_congr fun d => le_antisymm (Submodule.span_le.2 ?_) fun f hf => ?_
  · rintro _ ⟨g, rfl⟩
    have h := (exists_map_eq_iff R d 0 _).1 ⟨g, rfl⟩
    rw [sub_zero] at h
    rw [← Cob3Dotl.homogeneous_eq_homDeg]
    exact h
  · refine Submodule.subset_span ((exists_map_eq_iff R d 0 f).2 ?_)
    rw [sub_zero]
    rw [← Cob3Dotl.homogeneous_eq_homDeg] at hf
    exact hf

/-- The morphisms of `ShiftedDotted R k` are the morphisms of degree `0` of the graded category
that the formal shifts `O{m}` make of `Cob³•/l`, graded by the degrees of the dotted
cobordisms: a morphism of degree `d` from `O` to `O'` has the degree `d + m' - m` from `O{m}`
to `O'{m'}`. -/
theorem exists_hom_eq_iff_mem_upgrade (X Y : ShiftedDotted R k) (f : X.obj ⟶ Y.obj) :
    (∃ g : X ⟶ Y, g.hom = f) ↔
      f ∈ (Cob3Dotl.homGrading R k).upgrade.homDeg X.obj Y.obj 0 := by
  have e : (0 : ℤ) - HomGrading.shiftedDegree 0 X.obj.shift Y.obj.shift =
      X.obj.shift - Y.obj.shift := by
    unfold HomGrading.shiftedDegree
    ring
  change _ ↔ f ∈ (Cob3Dotl.homDeg R (Cob3Dotl.smoothing R X.obj.obj)
    (Cob3Dotl.smoothing R Y.obj.obj)
    (0 - HomGrading.shiftedDegree 0 X.obj.shift Y.obj.shift)).toAddSubgroup
  rw [e, ← Cob3Dotl.homogeneous_eq_homDeg]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.property, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩

/-- The functor from `Cob³/l` to `Cob³•/l`, which regards a cobordism as a dotted cobordism
without dots, maps the morphisms between the shifted smoothings of the Khovanov complex over
`Cob³/l` to morphisms of `ShiftedDotted R k`: the image of a morphism from `O{m}` to `O'{m'}`,
a combination of cobordisms of degree `m - m'`, is a morphism from `O{m}` to `O'{m'}`. -/
theorem exists_map_eq_toDotted {O O' : Smoothing k} (m m' : ℤ)
    (f : ShiftedSmoothing.mk O m ⟶ ShiftedSmoothing.mk O' m') :
    ∃ g : ShiftedDotted.of R O m ⟶ ShiftedDotted.of R O' m',
      (ShiftedDotted.forget R k).map g = (Cob3l.toDotted R k).map f.1 := by
  refine (exists_map_eq_iff R m m' _).2 ?_
  have hf : f.1 ∈ Cob3l.homogeneous O O' (m - m') := f.2
  refine AddSubgroup.closure_induction (p := fun (x : Cob3l.of O ⟶ Cob3l.of O') _ =>
    (Cob3l.toDotted R k).map x ∈
    Submodule.span R {x | ∃ C : DottedCobordism O O', C.deg = m - m' ∧
      x = Cob3Dotl.homMk R C}) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    refine Submodule.subset_span ⟨DottedCobordism.ofCobordism C, ?_, ?_⟩
    · rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism, hC]
    · exact Cob3l.toDotted_map_homMk R C
  · rw [Functor.map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Functor.map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [(Cob3l.toDotted R k).map_neg]
    exact neg_mem hx

/-- **Delooping.**  In the dotted cobordisms of degree `0` the circle `○{m}` is the direct sum
of `∅{m + 1}` and `∅{m - 1}`: the disk with one dot `a` and the disk `b` from the circle, the
disk `c` and the disk with one dot `d` to the circle are morphisms between these objects, with
`c ≫ a = 1`, `d ≫ b = 1`, `c ≫ b = 0`, `d ≫ a = 0` and `a ≫ c + b ≫ d = 1`. -/
theorem exists_delooping (m : ℤ) :
    ∃ (a : ShiftedDotted.of R (Smoothing.circles 1) m ⟶
          ShiftedDotted.of R (Smoothing.circles 0) (m + 1))
      (b : ShiftedDotted.of R (Smoothing.circles 1) m ⟶
          ShiftedDotted.of R (Smoothing.circles 0) (m - 1))
      (c : ShiftedDotted.of R (Smoothing.circles 0) (m + 1) ⟶
          ShiftedDotted.of R (Smoothing.circles 1) m)
      (d : ShiftedDotted.of R (Smoothing.circles 0) (m - 1) ⟶
          ShiftedDotted.of R (Smoothing.circles 1) m),
      ((ShiftedDotted.forget R 0).map a = Cob3Dotl.homMk R (DottedCobordism.cap 1) ∧
        (ShiftedDotted.forget R 0).map b = Cob3Dotl.homMk R (DottedCobordism.cap 0) ∧
        (ShiftedDotted.forget R 0).map c = Cob3Dotl.homMk R (DottedCobordism.cup 0) ∧
        (ShiftedDotted.forget R 0).map d = Cob3Dotl.homMk R (DottedCobordism.cup 1)) ∧
      c ≫ a = 𝟙 _ ∧ d ≫ b = 𝟙 _ ∧ c ≫ b = 0 ∧ d ≫ a = 0 ∧ a ≫ c + b ≫ d = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_map_eq_homMk R (DottedCobordism.cap 1) m (m + 1)
    (DottedCobordism.deg_cap_one.trans (by ring))
  obtain ⟨b, hb⟩ := exists_map_eq_homMk R (DottedCobordism.cap 0) m (m - 1)
    (DottedCobordism.deg_cap_zero.trans (by ring))
  obtain ⟨c, hc⟩ := exists_map_eq_homMk R (DottedCobordism.cup 0) (m + 1) m
    (DottedCobordism.deg_cup_zero.trans (by ring))
  obtain ⟨d, hd⟩ := exists_map_eq_homMk R (DottedCobordism.cup 1) (m - 1) m
    (DottedCobordism.deg_cup_one.trans (by ring))
  refine ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (ShiftedDotted.forget R 0).map_injective ?_
  · exact (congrArg₂ (· ≫ ·) hc ha).trans (Cob3Dotl.homMk_cup_zero_comp_homMk_cap_one R)
  · exact (congrArg₂ (· ≫ ·) hd hb).trans (Cob3Dotl.homMk_cup_one_comp_homMk_cap_zero R)
  · exact (congrArg₂ (· ≫ ·) hc hb).trans (Cob3Dotl.homMk_cup_zero_comp_homMk_cap_zero R)
  · exact (congrArg₂ (· ≫ ·) hd ha).trans (Cob3Dotl.homMk_cup_one_comp_homMk_cap_one R)
  · exact (congrArg₂ (· + ·) (congrArg₂ (· ≫ ·) ha hc) (congrArg₂ (· ≫ ·) hb hd)).trans
      (Cob3Dotl.homMk_cap_comp_homMk_cup_add R)

/-- A trace on the dotted cobordisms of degree `0` takes on the identity of the circle `○{m}`
the sum of its values on the identities of `∅{m + 1}` and of `∅{m - 1}`: in the trace group a
circle counts `q + q⁻¹`, as in the skein module. -/
theorem trace_id_circle {A : Type} [AddCommGroup A]
    (τ : Preadditive.Trace (ShiftedDotted R 0) A) (m : ℤ) :
    τ.toFun (ShiftedDotted.of R (Smoothing.circles 1) m) (𝟙 _) =
      τ.toFun (ShiftedDotted.of R (Smoothing.circles 0) (m + 1)) (𝟙 _) +
        τ.toFun (ShiftedDotted.of R (Smoothing.circles 0) (m - 1)) (𝟙 _) := by
  obtain ⟨a, b, c, d, -, hca, hdb, -, -, h⟩ := exists_delooping R m
  rw [← h, map_add, τ.comp_comm a c, τ.comp_comm b d, hca, hdb]

/-- **Dots are no handles.**  A handle on the annulus is twice a dot as a morphism of degree `0`
from `○{m}` to `○{m + 2}`, and the dot is not zero.  So where `2 = 0` the handle is zero and the
dot is not: the category differs from one built of cobordisms without dots. -/
theorem exists_handle_eq_two_dot [Nontrivial R] (m : ℤ) :
    ∃ g h : ShiftedDotted.of R (Cob3Sanity.loops 1) m ⟶
        ShiftedDotted.of R (Cob3Sanity.loops 1) (m + 2),
      (ShiftedDotted.forget R 0).map g = (Cob3.toDotl R 0).map (Cob3.homMk
        (Cob3Sanity.connected (Cob3Sanity.loops 1) (Cob3Sanity.loops 1) 1)) ∧
      (ShiftedDotted.forget R 0).map h = Cob3Dotl.homMk R (DottedKobSanity.dotted
        (Cob3Sanity.connected (Cob3Sanity.loops 1) (Cob3Sanity.loops 1) 0) 1) ∧
      g = (2 : R) • h ∧ h ≠ 0 ∧ ((2 : R) = 0 → g = 0) := by
  obtain ⟨h, hh⟩ := exists_map_eq_homMk R (DottedKobSanity.dotted
    (Cob3Sanity.connected (Cob3Sanity.loops 1) (Cob3Sanity.loops 1) 0) 1) m (m + 2)
    (DottedKobSanity.deg_dotted.1.trans (by ring))
  refine ⟨(2 : R) • h, h, ?_, hh, rfl, fun h0 => ?_, fun h2 => by rw [h2, zero_smul]⟩
  · rw [DottedKobSanity.toDotl_map_handle, ← hh]
    exact (ShiftedDotted.forget R 0).map_smul _ _
  · rw [h0, Functor.map_zero] at hh
    have h1 := dottedFunctor_map_homMk R (DottedKobSanity.dotted
      (Cob3Sanity.connected (Cob3Sanity.loops 1) (Cob3Sanity.loops 1) 0) 1)
      (Pi.single (∅ : Finset (Cob3Sanity.loops 1).Loop) (1 : R)) Finset.univ
    have h2 := congrArg (fun f => ((dottedFunctor R).map f).hom
      (Pi.single (∅ : Finset (Cob3Sanity.loops 1).Loop) (1 : R)) Finset.univ) hh
    have h0 : (0 : R) = _ := (congrArg (fun f : (dottedFunctor R).obj _ ⟶ (dottedFunctor R).obj _ =>
      f.hom (Pi.single (∅ : Finset (Cob3Sanity.loops 1).Loop) (1 : R)) Finset.univ)
        ((dottedFunctor R).map_zero _ _)).symm.trans (h2.trans h1)
    rw [Fintype.sum_eq_single (∅ : Finset (Cob3Sanity.loops 1).Loop)
      (fun S hS => by rw [Pi.single_eq_of_ne hS, zero_mul]), Pi.single_eq_same, one_mul] at h0
    have hc : DottedCobordism.dottedEntry (DottedKobSanity.dotted
        (Cob3Sanity.connected (Cob3Sanity.loops 1) (Cob3Sanity.loops 1) 0) 1)
        (∅ : Finset (Cob3Sanity.loops 1).Loop) Finset.univ = 1 := by
      decide
    rw [hc, Int.cast_one] at h0
    exact zero_ne_one h0

/-! ### The dotted Khovanov complex -/

variable {s : List Bool}

/-- Forgetting the shifts of the dotted Khovanov complex gives the image of the Khovanov bracket
over `Cob³•/l`: the same formal sums of smoothings and the same entries of the
differentials. -/
theorem forget_dottedKhovanovComplex (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) :
    (ShiftedDotted.forget R s.length).mapMat_.obj ((dottedKhovanovComplex R T lo so).obj.X r) =
        (((Free.lift ℤ (Cob3.toDotl R s.length)).mapMat_.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (khovanovBracket T lo so).obj).X r ∧
      ∀ (a : ((dottedKhovanovComplex R T lo so).obj.X r).ι)
        (b : ((dottedKhovanovComplex R T lo so).obj.X (r + 1)).ι),
        (ShiftedDotted.forget R s.length).map
            ((dottedKhovanovComplex R T lo so).obj.d r (r + 1) a b) =
          (Free.lift ℤ (Cob3.toDotl R s.length)).map
            ((khovanovBracket T lo so).obj.d r (r + 1) a b) :=
  ⟨rfl, fun a b => ShiftedDotted.shiftComplex_d R _ _ _ r a b⟩

/-- Every summand of the chain object in degree `r` of the dotted Khovanov complex is a
smoothing of `T` in a state with `r + n₋` crossings smoothed by their `1`-smoothing, shifted
by `r + n₊ - n₋`. -/
theorem dottedKhovanovComplex_X_apply (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card) :
    ((dottedKhovanovComplex R T lo so).obj.X r).X a =
        ShiftedDotted.of R (T.smoothing (cubeVertex so T.numNegative r a))
          (r + T.numPositive - T.numNegative) ∧
      (cubeHeight (cubeVertex so T.numNegative r a) : ℤ) = r + T.numNegative :=
  ⟨rfl, (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so _ r a)⟩

/-- The entry of a differential of the dotted Khovanov complex from a state to a state with one
more crossing smoothed by its `1`-smoothing is the class of the saddle cobordism, without
dots, with the sign of the edge of the cube; the other entries are zero. -/
theorem dottedKhovanovComplex_d_apply (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card)
    (b : Fin (cubeLayer T.Crossing T.numNegative (r + 1)).card) :
    (ShiftedDotted.forget R s.length).map ((dottedKhovanovComplex R T lo so).obj.d r (r + 1) a b) =
      cubeEdge (fun t t' => Cob3Dotl.homMk R (DottedCobordism.ofCobordism (T.cubeCob t t'))) lo
        (cubeVertex so T.numNegative r a) (cubeVertex so T.numNegative (r + 1) b) := by
  refine ((forget_dottedKhovanovComplex R T lo so r).2 a b).trans ?_
  have hd : (khovanovBracket T lo so).obj.d r (r + 1) =
      cubeD T.cubeFreeMap lo so T.numNegative r := CochainComplex.of_d _ _ _
  rw [hd]
  change (Free.lift ℤ (Cob3.toDotl R s.length)).map
    (cubeEdge T.cubeFreeMap lo (cubeVertex so T.numNegative r a)
      (cubeVertex so T.numNegative (r + 1) b)) = _
  unfold cubeEdge
  split_ifs
  · rw [Functor.map_zsmul]
    exact congrArg _ (Cob3.lift_toDotl_freeMk R _)
  · exact Functor.map_zero _ _ _

/-- The differentials of the dotted Khovanov complex are of degree `0` between the shifted
objects: every entry is a combination of dotted cobordisms of degree `-1`, as a saddle is. -/
theorem dottedKhovanovComplex_d_mem (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card)
    (b : Fin (cubeLayer T.Crossing T.numNegative (r + 1)).card) :
    (ShiftedDotted.forget R s.length).map ((dottedKhovanovComplex R T lo so).obj.d r (r + 1) a b) ∈
      Submodule.span R {x | ∃ C : DottedCobordism (T.smoothing (cubeVertex so T.numNegative r a))
          (T.smoothing (cubeVertex so T.numNegative (r + 1) b)),
        C.deg = -1 ∧ x = Cob3Dotl.homMk R C} := by
  have h := (exists_map_eq_iff R (r + T.numPositive - T.numNegative)
    (r + 1 + T.numPositive - T.numNegative) _).1
    ⟨(dottedKhovanovComplex R T lo so).obj.d r (r + 1) a b, rfl⟩
  have e : r + (T.numPositive : ℤ) - T.numNegative - (r + 1 + T.numPositive - T.numNegative) =
      -1 := by ring
  rw [e] at h
  exact h

/-- The dotted Khovanov complex is the image of the Khovanov complex `Kh(T)` over `Cob³/l`
under the functor from `Cob³/l` to `Cob³•/l`: its summands are the shifted smoothings of
`Kh(T)`, with the same shifts, and every entry of its differentials is the image of the entry
of the differential of `Kh(T)`. -/
theorem dottedKhovanovComplex_eq_image (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) :
    (∀ a : ((khovanovComplex T lo so).obj.X r).ι,
      ((dottedKhovanovComplex R T lo so).obj.X r).X a =
        ShiftedDotted.of R (((khovanovComplex T lo so).obj.X r).X a).smoothing
          (((khovanovComplex T lo so).obj.X r).X a).shift) ∧
    ∀ (a : ((khovanovComplex T lo so).obj.X r).ι)
      (b : ((khovanovComplex T lo so).obj.X (r + 1)).ι),
      (ShiftedDotted.forget R s.length).map
          ((dottedKhovanovComplex R T lo so).obj.d r (r + 1) a b) =
        (Cob3l.toDotted R s.length).map ((khovanovComplex T lo so).obj.d r (r + 1) a b).1 := by
  refine ⟨fun a => rfl, fun a b => ?_⟩
  have key : ∀ (K : CochainComplex (Mat_ (Cob3l s.length)) ℤ) (m : ℤ → ℤ)
      (hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
        ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))) (a : (K.X r).ι) (b : (K.X (r + 1)).ι),
      ((ShiftedSmoothing.shiftComplex K m hK).d r (r + 1) a b).1 = K.d r (r + 1) a b := by
    intro K m hK a b
    have h : (ShiftedSmoothing.shiftComplex K m hK).d r (r + 1) =
        fun a b => ⟨K.d r (r + 1) a b, hK r a b⟩ := by
      exact CochainComplex.of_d (fun r => ShiftedSmoothing.shiftObj (K.X r) (m r))
        (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩) r
    rw [h]
  refine ((forget_dottedKhovanovComplex R T lo so r).2 a b).trans ?_
  exact (congrArg (fun x => (Cob3l.toDotted R s.length).map x) (key _ _ _ a b)).symm

/-- Every summand of the chain object in degree `r` of the dotted Khovanov complex is shifted
by `r + n₊ - n₋`. -/
theorem dottedKhovanovComplex_shift (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (i : ((dottedKhovanovComplex R T lo so).obj.X r).ι) :
    (((dottedKhovanovComplex R T lo so).obj.X r).X i).obj.shift =
      r + T.numPositive - T.numNegative :=
  rfl

/-- The number of summands of the dotted Khovanov complex in degree `r` is the number of states
of `T` with `r + n₋` crossings smoothed by their `1`-smoothing. -/
theorem card_dottedKhovanovComplex_X (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) :
    Fintype.card ((dottedKhovanovComplex R T lo so).obj.X r).ι =
      (Finset.univ.filter fun t : T.State => (cubeHeight t : ℤ) = r + T.numNegative).card :=
  Fintype.card_fin _

/-- The dotted Khovanov complex begins in degree `-n₋` with one summand, the smoothing in which
every crossing has its `0`-smoothing, shifted by `n₊ - 2 n₋`. -/
theorem dottedKhovanovComplex_X_first (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (hr : r = -T.numNegative) :
    Fintype.card ((dottedKhovanovComplex R T lo so).obj.X r).ι = 1 ∧
      ∀ i, ((dottedKhovanovComplex R T lo so).obj.X r).X i =
        ShiftedDotted.of R (T.smoothing fun _ => false)
          (T.numPositive - 2 * T.numNegative) := by
  subst hr
  have hl := cubeLayer_neg (ι := T.Crossing) T.numNegative
  refine ⟨(Fintype.card_fin _).trans (by rw [hl, Finset.card_singleton]), fun i => ?_⟩
  have hv := cubeVertex_mem so T.numNegative (-(T.numNegative : ℤ)) i
  rw [hl, Finset.mem_singleton] at hv
  rw [(dottedKhovanovComplex_X_apply R T lo so _ i).1, hv]
  congr 1
  ring

/-- The dotted Khovanov complex ends in degree `n₊` with one summand, the smoothing in which
every crossing has its `1`-smoothing, shifted by `2 n₊ - n₋`. -/
theorem dottedKhovanovComplex_X_last (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (hr : r = T.numPositive) :
    Fintype.card ((dottedKhovanovComplex R T lo so).obj.X r).ι = 1 ∧
      ∀ i, ((dottedKhovanovComplex R T lo so).obj.X r).X i =
        ShiftedDotted.of R (T.smoothing fun _ => true) (2 * T.numPositive - T.numNegative) := by
  have hr' : r = (Fintype.card T.Crossing : ℤ) - T.numNegative := by
    rw [hr, T.card_crossing_eq]
    push_cast
    ring
  subst hr'
  have hl := cubeLayer_card_sub (ι := T.Crossing) T.numNegative
  refine ⟨(Fintype.card_fin _).trans (by rw [hl, Finset.card_singleton]), fun i => ?_⟩
  have hv := cubeVertex_mem so T.numNegative ((Fintype.card T.Crossing : ℤ) - T.numNegative) i
  rw [hl, Finset.mem_singleton] at hv
  rw [(dottedKhovanovComplex_X_apply R T lo so _ i).1, hv]
  congr 1
  rw [T.card_crossing_eq]
  push_cast
  ring

/-- The dotted Khovanov complex has no summand below the degree `-n₋` nor above the degree
`n₊`. -/
theorem isEmpty_dottedKhovanovComplex_X (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (hr : r < -(T.numNegative : ℤ) ∨ (T.numPositive : ℤ) < r) :
    IsEmpty ((dottedKhovanovComplex R T lo so).obj.X r).ι := by
  refine isEmpty_toKob_khovanovBracket_X T lo so r (hr.imp id fun h => ?_)
  rw [T.card_crossing_eq]
  push_cast
  omega

/-- The dotted Khovanov complex of the curl with a positive crossing: one summand in degree `0`,
the smoothing with the `0`-smoothing shifted by `1`, one summand in degree `1`, the smoothing
with the `1`-smoothing shifted by `2`, and no summand in the other degrees.  For the curl with a
negative crossing: the shift `-2` in degree `-1` and the shift `-1` in degree `0`. -/
theorem dottedKhovanovComplex_kink (a : Bool) :
    (∀ (lo : LinearOrder (OrientedTangleDiagram.kink false a).Crossing)
        (so : LinearOrder (OrientedTangleDiagram.kink false a).State),
      (Fintype.card
          ((dottedKhovanovComplex R (OrientedTangleDiagram.kink false a) lo so).obj.X 0).ι = 1 ∧
        ∀ i, ((dottedKhovanovComplex R (OrientedTangleDiagram.kink false a) lo so).obj.X 0).X i =
          ShiftedDotted.of R ((OrientedTangleDiagram.kink false a).smoothing fun _ => false) 1) ∧
      (Fintype.card
          ((dottedKhovanovComplex R (OrientedTangleDiagram.kink false a) lo so).obj.X 1).ι = 1 ∧
        ∀ i, ((dottedKhovanovComplex R (OrientedTangleDiagram.kink false a) lo so).obj.X 1).X i =
          ShiftedDotted.of R ((OrientedTangleDiagram.kink false a).smoothing fun _ => true) 2) ∧
      ∀ r : ℤ, r < 0 ∨ 1 < r → IsEmpty
        ((dottedKhovanovComplex R (OrientedTangleDiagram.kink false a) lo so).obj.X r).ι) ∧
    ∀ (lo : LinearOrder (OrientedTangleDiagram.kink true a).Crossing)
        (so : LinearOrder (OrientedTangleDiagram.kink true a).State),
      (Fintype.card
          ((dottedKhovanovComplex R (OrientedTangleDiagram.kink true a) lo so).obj.X (-1)).ι = 1 ∧
        ∀ i, ((dottedKhovanovComplex R (OrientedTangleDiagram.kink true a) lo so).obj.X (-1)).X i =
          ShiftedDotted.of R ((OrientedTangleDiagram.kink true a).smoothing fun _ => false)
            (-2)) ∧
      (Fintype.card
          ((dottedKhovanovComplex R (OrientedTangleDiagram.kink true a) lo so).obj.X 0).ι = 1 ∧
        ∀ i, ((dottedKhovanovComplex R (OrientedTangleDiagram.kink true a) lo so).obj.X 0).X i =
          ShiftedDotted.of R ((OrientedTangleDiagram.kink true a).smoothing fun _ => true)
            (-1)) ∧
      ∀ r : ℤ, r < -1 ∨ 0 < r → IsEmpty
        ((dottedKhovanovComplex R (OrientedTangleDiagram.kink true a) lo so).obj.X r).ι := by
  have hp : (OrientedTangleDiagram.kink false a).numPositive = 1 ∧
      (OrientedTangleDiagram.kink false a).numNegative = 0 := by
    revert a; decide
  have hn : (OrientedTangleDiagram.kink true a).numPositive = 0 ∧
      (OrientedTangleDiagram.kink true a).numNegative = 1 := by
    revert a; decide
  refine ⟨fun lo so => ⟨?_, ?_, fun r hr => ?_⟩, fun lo so => ⟨?_, ?_, fun r hr => ?_⟩⟩
  · have h := dottedKhovanovComplex_X_first R _ lo so 0 (by rw [hp.2]; rfl)
    rw [hp.1, hp.2] at h
    norm_num at h
    exact h
  · have h := dottedKhovanovComplex_X_last R _ lo so 1 (by rw [hp.1]; rfl)
    rw [hp.1, hp.2] at h
    norm_num at h
    exact h
  · refine isEmpty_dottedKhovanovComplex_X R _ lo so r ?_
    rw [hp.1, hp.2]
    exact hr
  · have h := dottedKhovanovComplex_X_first R _ lo so (-1) (by rw [hn.2]; rfl)
    rw [hn.1, hn.2] at h
    norm_num at h
    exact h
  · have h := dottedKhovanovComplex_X_last R _ lo so 0 (by rw [hn.1]; rfl)
    rw [hn.1, hn.2] at h
    norm_num at h
    exact h
  · refine isEmpty_dottedKhovanovComplex_X R _ lo so r ?_
    rw [hn.1, hn.2]
    exact hr

/-! ### Invariance of the dotted Khovanov complex -/

/-- The dotted Khovanov complexes of a diagram for two choices of the orders of the crossings
and of the states are isomorphic complexes. -/
theorem nonempty_iso_dottedKhovanovComplex_orders (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    Nonempty (dottedKhovanovComplex R T lo so ≅ dottedKhovanovComplex R T lo' so') :=
  nonempty_dottedKhovanovComplex_iso_of_orders R T lo lo' so so'

/-- Two diagrams with the same crossings, arcs, over strands and directions, up to a renumbering
of the crossings and of their darts, have isomorphic dotted Khovanov complexes. -/
theorem nonempty_iso_dottedKhovanovComplex_codeIso {T T' : OrientedTangleDiagram s}
    (h : T.CodeIso T') (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (dottedKhovanovComplex R T lo so ≅ dottedKhovanovComplex R T' lo' so') :=
  nonempty_dottedKhovanovComplex_iso_of_codeIso R h lo so lo' so'

/-- Invariance with the gradings: the dotted Khovanov complexes of two diagrams of the same
oriented tangle, that is, of two diagrams related by relabellings and Reidemeister moves, are
homotopy equivalent as complexes over the formal direct sums of shifted smoothings, so by chain
maps and homotopies all of whose entries are of degree `0` between the shifted smoothings. -/
theorem nonempty_homotopyEquiv_dottedKhovanovComplex {T T' : OrientedTangleDiagram s}
    (h : (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T') (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (HomotopyEquiv (dottedKhovanovComplex R T lo so).obj
      (dottedKhovanovComplex R T' lo' so').obj) :=
  (KomH.nonempty_iso_iff _ _).1 (nonempty_komH_iso_dottedKhovanovComplex R h lo so lo' so')

/-- The first Reidemeister move with its shifts: the dotted Khovanov complex of the curl, with a
positive or a negative crossing, is homotopy equivalent, by maps of degree `0`, to the dotted
Khovanov complex of the strand. -/
theorem nonempty_homotopyEquiv_dottedKhovanovComplex_kink (b a : Bool)
    (lo : LinearOrder (OrientedTangleDiagram.kink b a).Crossing)
    (so : LinearOrder (OrientedTangleDiagram.kink b a).State)
    (lo' : LinearOrder (OrientedTangleDiagram.strand a).Crossing)
    (so' : LinearOrder (OrientedTangleDiagram.strand a).State) :
    Nonempty (HomotopyEquiv (dottedKhovanovComplex R (OrientedTangleDiagram.kink b a) lo so).obj
      (dottedKhovanovComplex R (OrientedTangleDiagram.strand a) lo' so').obj) :=
  (KomH.nonempty_iso_iff _ _).1
    ((OrientedTangleDiagram.RMove.r1 b a).nonempty_komH_iso_dottedKhovanovComplex R lo so lo' so')

/-- The dotted Khovanov complex of the strand: the strand has no crossing, and the complex has
one summand, the strand itself with the shift `0`, in degree `0`, and no summand in the other
degrees. -/
theorem dottedKhovanovComplex_strand (a : Bool)
    (lo : LinearOrder (OrientedTangleDiagram.strand a).Crossing)
    (so : LinearOrder (OrientedTangleDiagram.strand a).State) :
    (Fintype.card
        ((dottedKhovanovComplex R (OrientedTangleDiagram.strand a) lo so).obj.X 0).ι = 1 ∧
      ∀ i, ((dottedKhovanovComplex R (OrientedTangleDiagram.strand a) lo so).obj.X 0).X i =
        ShiftedDotted.of R ((OrientedTangleDiagram.strand a).smoothing fun _ => false) 0) ∧
    ∀ r : ℤ, r ≠ 0 → IsEmpty
      ((dottedKhovanovComplex R (OrientedTangleDiagram.strand a) lo so).obj.X r).ι := by
  have key : ∀ c : Bool, (OrientedTangleDiagram.strand c).numPositive = 0 ∧
      (OrientedTangleDiagram.strand c).numNegative = 0 := by
    decide
  have hp := key a
  refine ⟨?_, fun r hr => ?_⟩
  · have h := dottedKhovanovComplex_X_first R _ lo so 0 (by rw [hp.2]; rfl)
    rw [hp.1, hp.2] at h
    norm_num at h
    exact h
  · refine isEmpty_dottedKhovanovComplex_X R _ lo so r ?_
    rw [hp.1, hp.2]
    push_cast
    omega

end DottedShiftedSanity

end BarNatan
