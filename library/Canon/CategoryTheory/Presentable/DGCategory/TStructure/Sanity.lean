import Canon.CategoryTheory.Presentable.DGCategory.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.Compact.Sanity
import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive.Sanity
import Canon.Models.NerveConeConverse
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.CoconeApexNatTrans

/-!
# Tests for the corners of a square, fibre sequences and classes closed under colimits and extensions

The corners of a square are computed in nerves of preorders and of categories.  In the nerve of a
category the fibre sequences are shown to be the pullback squares of the category with a zero
object at the corner `{1}`; `V → ℚ × V → ℚ` is one in the nerve of the category of rational
vector spaces, `ℚ → 0 → 0` is not, and a fibre sequence needs a zero object.  Fibre sequences are
carried along maps preserving pullback squares and zero objects; `0 → 0 → c` is one for every
`c`, and so is `ℤ/2 → ℤ/4 → ℤ/2` in the nerve of the category of abelian groups.  Classes of
objects closed under colimits and extensions are shown to contain the initial objects, to be
stable under intersection, and are decided for the classes `{x | x ≤ a}` and `{x | a ≤ x}` of a
preorder, for a class of the square that misses a binary join and for the class of the finite
numbers of `ℕ ∪ {∞}`, which misses the join of a chain.  The class of the zero objects
is closed under colimits and extensions, although it misses the third term of `0 → 0 → ℚ`.  The
class of the modules killed by a scalar `r` is closed under colimits, and an extension of two of
them is killed by `r * r`: the class is closed under colimits and extensions for an idempotent
`r`, and it is not for the abelian groups killed by `2`, since it misses `ℤ/4`.
-/

namespace SSet

namespace TStructureSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite NerveCube HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

variable {X : SSet.{u}}

/-! ### The corners of a square -/

/-- The corners of the identity square are the four subsets of `{0, 1}`. -/
theorem cubeCorner_id (S : Finset (Fin 2)) :
    cubeCorner (𝟙 (cube.{u} 2)) S = nerveEquiv.symm ⟨S⟩ :=
  rfl

/-- The four corners of the identity square are different. -/
theorem cubeCorner_id_injective : Function.Injective (cubeCorner (𝟙 (cube.{u} 2))) :=
  fun _ _ h => congrArg ULift.down (nerveEquiv.symm.injective h)

/-- Corners are natural: the corner of `q ≫ F` at `S` is the image of the corner of `q`. -/
theorem cubeCorner_comp {Y : SSet.{u}} (q : cube.{u} 2 ⟶ X) (F : X ⟶ Y) (S : Finset (Fin 2)) :
    cubeCorner (q ≫ F) S = F.app _ (cubeCorner q S) :=
  rfl

/-- In the nerve of a preorder the corner at `S` is the value of the square at `S`. -/
theorem cubeCorner_eq_value {Q : Type u} [Preorder Q] (q : cube.{u} 2 ⟶ nerve Q)
    (S : Finset (Fin 2)) : cubeCorner q S = nerveEquiv.symm (value q ⟨S⟩) :=
  app_eq_value q _

/-- The corner at `S` of the square of a functor `F` on the subsets of `{0, 1}` is `F S`. -/
theorem cubeCorner_nerveMap {C : Type u} [SmallCategory C] (F : ULift.{u} (Finset (Fin 2)) ⥤ C)
    (S : Finset (Fin 2)) : cubeCorner (nerveMap F) S = nerveEquiv.symm (F.obj ⟨S⟩) :=
  ComposableArrows.ext₀ rfl

/-- The corners of the square `a ⊓ b → a, b → a ⊔ b` of a lattice: the corner `∅` is the meet,
the corners `{0}` and `{1}` are `a` and `b`, and the corner `{0, 1}` is the join. -/
theorem cubeCorner_latticeSquare {L : Type u} [Lattice L] (a b : L) :
    cubeCorner (nerveMap (latticeSquare a b).monotone.functor) ∅ = nerveEquiv.symm (a ⊓ b) ∧
      cubeCorner (nerveMap (latticeSquare a b).monotone.functor) {0} = nerveEquiv.symm a ∧
      cubeCorner (nerveMap (latticeSquare a b).monotone.functor) {1} = nerveEquiv.symm b ∧
      cubeCorner (nerveMap (latticeSquare a b).monotone.functor) Finset.univ =
        nerveEquiv.symm (a ⊔ b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cubeCorner_nerveMap]
    exact congrArg nerveEquiv.symm (latticeSquare_empty a b)
  · rw [cubeCorner_nerveMap]
    exact congrArg nerveEquiv.symm (latticeSquare_zero a b)
  · rw [cubeCorner_nerveMap]
    exact congrArg nerveEquiv.symm (latticeSquare_one a b)
  · rw [cubeCorner_nerveMap]
    refine congrArg nerveEquiv.symm ?_
    show (if (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) then a else a ⊓ b) ⊔
      (if (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) then b else a ⊓ b) = a ⊔ b
    simp

/-- The corners are ordered as the subsets: there is an edge from the corner at `S` to the
corner at `T` when `S ⊆ T`. -/
theorem nonempty_edge_cubeCorner (q : cube.{u} 2 ⟶ X) {S T : Finset (Fin 2)} (h : S ⊆ T) :
    Nonempty (Edge (cubeCorner q S) (cubeCorner q T)) :=
  ⟨(nerve.edgeMk (homOfLE (show (⟨S⟩ : ULift.{u} (Finset (Fin 2))) ≤ ⟨T⟩ from h))).map q⟩

/-- In the identity square the edges between corners are exactly the inclusions. -/
theorem nonempty_edge_cubeCorner_id_iff (S T : Finset (Fin 2)) :
    Nonempty (Edge (cubeCorner (𝟙 (cube.{u} 2)) S) (cubeCorner (𝟙 (cube.{u} 2)) T)) ↔ S ⊆ T :=
  ⟨fun ⟨e⟩ => ULift.down_le.2 (leOfHom (nerve.homEquiv e)), fun h => nonempty_edge_cubeCorner _ h⟩

/-- A square seen as a vertex `s` of the simplicial set of squares: its corner at `S` is the
evaluation of `s` at the vertex `S` of the square. -/
theorem cubeCorner_homOfVertex (s : ((ihom (cube.{u} 2)).obj X) _⦋0⦌) (S : Finset (Fin 2)) :
    cubeCorner (homOfVertex s) S = (evalAt X (nerveEquiv.symm ⟨S⟩)).app _ s :=
  (CompactSanity.evalAt_app_vertex s _).symm

/-- All corners of a constant square are the same vertex. -/
theorem cubeCorner_const (x : X _⦋0⦌) (S : Finset (Fin 2)) :
    cubeCorner (const x : cube.{u} 2 ⟶ X) S = x :=
  CompactSanity.const_app_vertex x _

/-! ### Fibre sequences -/

/-- A pullback square of a category with a zero object at the corner `{1}` is a fibre sequence
of its nerve: the corner `∅` is the fibre of the map from the corner `{0}` to the corner
`{0, 1}`. -/
theorem isFiberSequence_nerveMap {C : Type u} [SmallCategory C]
    (F : ULift.{u} (Finset (Fin 2)) ⥤ C) (hF : IsLimit (sqCone F)) (hz : IsZero (F.obj ⟨{1}⟩)) :
    IsFiberSequence (X := nerve C) (nerveEquiv.symm (F.obj ⟨∅⟩)) (nerveEquiv.symm (F.obj ⟨{0}⟩))
      (nerveEquiv.symm (F.obj ⟨Finset.univ⟩)) :=
  ⟨nerveMap F, isCartesianCube_nerveMap F hF, cubeCorner_nerveMap F _, cubeCorner_nerveMap F _,
    (cubeCorner_nerveMap F _).symm ▸ (CompactSanity.isZeroObject_nerve_iff_isZero _).2 hz,
    cubeCorner_nerveMap F _⟩

/-- Example: `W → ℚ × W → ℚ`, `w ↦ (0, w)` followed by the first projection, is a fibre sequence
of the nerve of the category of rational vector spaces, for every `W`. -/
theorem isFiberSequence_sqz (W : ModuleCat.{0} ℚ) :
    IsFiberSequence (X := nerve ModQ) (nerveEquiv.symm (AsSmall.up.obj W))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ (ℚ × W))))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ ℚ))) :=
  isFiberSequence_nerveMap (sqzFamily.obj (AsSmall.up.obj W)) (isLimitSqzFamily _)
    (isZero_sqzFamily _)

/-- The line `ℚ` is not a zero object of the nerve of the category of rational vector spaces:
the three terms of the fibre sequence `ℚ → ℚ × ℚ → ℚ` are not zero objects (`ℚ × ℚ` contains
`ℚ`), only the fourth corner of its square is. -/
theorem not_isZeroObject_line :
    ¬ IsZeroObject (nerve ModQ) (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ ℚ))) := fun h =>
  one_ne_zero (α := ℚ) (congrArg
    (fun k : (AsSmall.up.obj (ModuleCat.of ℚ ℚ) : ModQ) ⟶ AsSmall.up.obj (ModuleCat.of ℚ ℚ) =>
      (AsSmall.down.map k).hom (1 : ℚ))
    (((CompactSanity.isZeroObject_nerve_iff_isZero _).1 h).eq_of_src (𝟙 _) (AsSmall.up.map 0)))

/-- The fibre of a fibre sequence need not be a zero object: the zero object of the definition
sits at the fourth corner of the square, not at the fibre. -/
theorem exists_isFiberSequence_not_isZeroObject :
    ∃ (X : SSet.{1}) (a b c : X _⦋0⦌), IsFiberSequence a b c ∧ ¬ IsZeroObject X a :=
  ⟨_, _, _, _, isFiberSequence_sqz (ModuleCat.of ℚ ℚ), not_isZeroObject_line⟩

/-- A fibre sequence needs a zero object. -/
theorem exists_isZeroObject_of_isFiberSequence {a b c : X _⦋0⦌} (h : IsFiberSequence a b c) :
    ∃ z, IsZeroObject X z :=
  let ⟨q, _, _, _, hz, _⟩ := h
  ⟨cubeCorner q {1}, hz⟩

/-- The terms of a fibre sequence `a → b → c` are joined by edges `a → b` and `b → c`. -/
theorem nonempty_edge_of_isFiberSequence {a b c : X _⦋0⦌} (h : IsFiberSequence a b c) :
    Nonempty (Edge a b) ∧ Nonempty (Edge b c) := by
  obtain ⟨q, -, rfl, rfl, -, rfl⟩ := h
  exact ⟨nonempty_edge_cubeCorner q (Finset.empty_subset _),
    nonempty_edge_cubeCorner q (Finset.subset_univ _)⟩

/-- The fibre of `a → b` is reached through a zero object: there are edges `a → z → c` with `z`
a zero object. -/
theorem exists_edge_zero_of_isFiberSequence {a b c : X _⦋0⦌} (h : IsFiberSequence a b c) :
    ∃ z, IsZeroObject X z ∧ Nonempty (Edge a z) ∧ Nonempty (Edge z c) := by
  obtain ⟨q, -, rfl, rfl, hz, rfl⟩ := h
  exact ⟨_, hz, nonempty_edge_cubeCorner q (Finset.empty_subset _),
    nonempty_edge_cubeCorner q (Finset.subset_univ _)⟩

/-- Non-instance: `Δ[1]` has no zero object, hence no fibre sequence. -/
theorem not_isFiberSequence_stdSimplex_one (a b c : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ¬ IsFiberSequence a b c := fun h =>
  let ⟨z, hz⟩ := exists_isZeroObject_of_isFiberSequence h
  CompactSanity.not_isZeroObject_stdSimplex_one z hz

/-- The square has no zero object: its least vertex `∅` and its greatest vertex `{0, 1}` are
different. -/
theorem not_isZeroObject_cube (z : (cube.{u} 2) _⦋0⦌) : ¬ IsZeroObject (cube.{u} 2) z := by
  intro hz
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  have h := (CompactSanity.isZeroObject_nerve_iff_isZero x).1 hz
  have h1 : (⟨Finset.univ⟩ : ULift.{u} (Finset (Fin 2))) ≤ x := leOfHom (h.from_ _)
  have h2 : x ≤ (⟨∅⟩ : ULift.{u} (Finset (Fin 2))) := leOfHom (h.to_ _)
  exact Finset.univ_nonempty.ne_empty (Finset.subset_empty.1 (ULift.down_le.2 (h1.trans h2)))

/-- Non-instance: the identity square is a pullback square, with corners `∅`, `{0}`, `{1}` and
`{0, 1}`, but `∅ → {0} → {0, 1}` is not a fibre sequence of the square, since the corner `{1}`
is not a zero object; nor is any other triple. -/
theorem not_isFiberSequence_cube (a b c : (cube.{u} 2) _⦋0⦌) : ¬ IsFiberSequence a b c := fun h =>
  let ⟨z, hz⟩ := exists_isZeroObject_of_isFiberSequence h
  not_isZeroObject_cube z hz

/-- Degenerate case: in a terminal simplicial set every triple is a fibre sequence. -/
theorem isFiberSequence_of_isTerminal (hX : IsTerminal X) (a b c : X _⦋0⦌) :
    IsFiberSequence a b c :=
  ⟨const a, CompactSanity.isCartesianCube_of_isTerminal hX _,
    CompactSanity.eq_of_isTerminal hX _ _, CompactSanity.eq_of_isTerminal hX _ _,
    CompactSanity.isZeroObject_of_isTerminal hX _, CompactSanity.eq_of_isTerminal hX _ _⟩

/-- A map preserving pullback squares and zero objects preserves fibre sequences. -/
theorem isFiberSequence_map {Y : SSet.{u}} {F : X ⟶ Y} (hF : PreservesCartesianSquares F)
    (hz : ∀ z, IsZeroObject X z → IsZeroObject Y (F.app _ z)) {a b c : X _⦋0⦌}
    (h : IsFiberSequence a b c) : IsFiberSequence (F.app _ a) (F.app _ b) (F.app _ c) := by
  obtain ⟨q, hq, rfl, rfl, hz', rfl⟩ := h
  exact ⟨q ≫ F, hF q hq, rfl, rfl, hz _ hz', rfl⟩

/-- Characterisation: in the nerve of a category the fibre sequences are the pullback squares of
the category with a zero object at the corner `{1}`: a square `F` whose cone at `∅` over the
nonempty subsets is a limit. -/
theorem isFiberSequence_nerve_iff {C : Type u} [SmallCategory C] (a b c : (nerve C) _⦋0⦌) :
    IsFiberSequence a b c ↔ ∃ F : ULift.{u} (Finset (Fin 2)) ⥤ C, Nonempty (IsLimit (sqCone F)) ∧
      nerveEquiv.symm (F.obj ⟨∅⟩) = a ∧ nerveEquiv.symm (F.obj ⟨{0}⟩) = b ∧
      IsZero (F.obj ⟨{1}⟩) ∧ nerveEquiv.symm (F.obj ⟨Finset.univ⟩) = c := by
  constructor
  · rintro ⟨q, hq, rfl, rfl, hz, rfl⟩
    obtain ⟨F, rfl⟩ : ∃ F : ULift.{u} (Finset (Fin 2)) ⥤ C, nerveMap F = q :=
      ⟨_, InfinityCat.nerveMap_functorOfNerveMap q⟩
    rw [cubeCorner_nerveMap] at hz
    exact ⟨F, (NerveConeConverse.isCartesianCube_nerveMap_iff F).1 hq,
      (cubeCorner_nerveMap F _).symm, (cubeCorner_nerveMap F _).symm,
      (CompactSanity.isZeroObject_nerve_iff_isZero _).1 hz, (cubeCorner_nerveMap F _).symm⟩
  · rintro ⟨F, ⟨hF⟩, rfl, rfl, hz, rfl⟩
    exact isFiberSequence_nerveMap F hF hz

/-- The fibre of a map out of a zero object is a zero object: in a fibre sequence `a → b → c` of
the nerve of a category with `b` a zero object, `a` is a zero object (the kernel of `0 → c` is
`0`).  The pullback property of the square is used here: two maps into the fibre agree as soon
as they agree after the projections. -/
theorem isZeroObject_of_isFiberSequence_of_isZeroObject {C : Type u} [SmallCategory C]
    {a b c : (nerve C) _⦋0⦌} (h : IsFiberSequence a b c) (hb : IsZeroObject (nerve C) b) :
    IsZeroObject (nerve C) a := by
  obtain ⟨F, ⟨hF⟩, rfl, rfl, hz, -⟩ := (isFiberSequence_nerve_iff a b c).1 h
  have hb' : IsZero (F.obj ⟨{0}⟩) := (CompactSanity.isZeroObject_nerve_iff_isZero _).1 hb
  refine (CompactSanity.isZeroObject_nerve_iff_isZero _).2 ?_
  have hext : ∀ {y : C} (k l : y ⟶ F.obj ⟨∅⟩), k = l := fun k l => by
    refine hF.hom_ext fun U => ?_
    obtain ⟨i, hi⟩ := U.2
    have hle : (⟨{i}⟩ : ULift.{u} (Finset (Fin 2))) ≤ U.1 := Finset.singleton_subset_iff.2 hi
    have hfac : (sqCone F).π.app U =
        F.map (homOfLE (Finset.empty_subset _ : (⟨∅⟩ : ULift.{u} (Finset (Fin 2))) ≤ ⟨{i}⟩)) ≫
          F.map (homOfLE hle) :=
      (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)
    have hi0 : IsZero (F.obj ⟨{i}⟩) := by
      fin_cases i
      · exact hb'
      · exact hz
    exact (congrArg (k ≫ ·) hfac).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.map (homOfLE hle)) (hi0.eq_of_tgt _ _))).trans
        ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) hfac.symm)))
  exact hz.of_iso ⟨F.map (homOfLE (Finset.empty_subset _)), hz.to_ _, hext _ _, hz.eq_of_src _ _⟩

/-- Non-instance: in the nerve of the category of rational vector spaces `ℚ → 0 → 0` is not a
fibre sequence, although there is a square with these corners and a zero object at the corner
`{1}` (take the zero maps): the square is not a pullback, the fibre of `0 → 0` being `0`. -/
theorem not_isFiberSequence_line_zero_zero :
    ¬ IsFiberSequence (X := nerve (AsSmall.{1} (ModuleCat.{0} ℚ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ ℚ)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ PUnit)))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ PUnit))) := fun h =>
  not_isZeroObject_line (isZeroObject_of_isFiberSequence_of_isZeroObject h
    ((CompactSanity.isZeroObject_nerve_iff_isZero _).2
      (IsZero.of_full_of_faithful_of_isZero
        (AsSmall.equiv : ModuleCat.{0} ℚ ≌ AsSmall.{1} (ModuleCat.{0} ℚ)).inverse _
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)))))

/-- In the nerve of a partial order fibre sequences are degenerate: a zero object is both least
and greatest, so the three terms are equal. -/
theorem eq_of_isFiberSequence_partialOrder {Q : Type u} [PartialOrder Q] {a b c : (nerve Q) _⦋0⦌}
    (h : IsFiberSequence a b c) : a = b ∧ b = c := by
  obtain ⟨z, hz⟩ := exists_isZeroObject_of_isFiberSequence h
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
  have hx := (CompactSanity.isZeroObject_nerve_iff_isZero x).1 hz
  have key : ∀ y : (nerve Q) _⦋0⦌, y = nerveEquiv.symm x := fun y => by
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    exact congrArg nerveEquiv.symm (le_antisymm (leOfHom (hx.from_ y)) (leOfHom (hx.to_ y)))
  exact ⟨(key a).trans (key b).symm, (key b).trans (key c).symm⟩

/-- An extension of zero objects is a zero object: in a fibre sequence `a → b → c` of the nerve
of a category with `a` and `c` zero objects, `b` is a zero object.  The pullback property of the
square gives a section `b → a` of `a → b`. -/
theorem isZeroObject_of_isFiberSequence_of_isZeroObject_of_isZeroObject {C : Type u}
    [SmallCategory C] {a b c : (nerve C) _⦋0⦌} (h : IsFiberSequence a b c)
    (ha : IsZeroObject (nerve C) a) (hc : IsZeroObject (nerve C) c) :
    IsZeroObject (nerve C) b := by
  obtain ⟨F, ⟨hF⟩, rfl, rfl, hz, rfl⟩ := (isFiberSequence_nerve_iff a b c).1 h
  have ha' : IsZero (F.obj ⟨∅⟩) := (CompactSanity.isZeroObject_nerve_iff_isZero _).1 ha
  have hc' : IsZero (F.obj ⟨Finset.univ⟩) := (CompactSanity.isZeroObject_nerve_iff_isZero _).1 hc
  refine (CompactSanity.isZeroObject_nerve_iff_isZero _).2 ?_
  -- the corners that contain `1` are zero objects
  have hzV : ∀ V : nonemptySq.{u}, (0 : Fin 2) ∉ V.1.down ∨ V.1 = ⟨Finset.univ⟩ →
      IsZero (F.obj V.1) := by
    rintro ⟨⟨V⟩, hV⟩ (h0 | h1)
    · have hV1 : V = {1} := by
        obtain ⟨i, hi⟩ := hV
        ext j
        fin_cases j
        · simpa using h0
        · fin_cases i
          · exact absurd hi h0
          · simpa using hi
      subst hV1
      exact hz
    · have hV1 : V = Finset.univ := congrArg ULift.down h1
      subst hV1
      exact hc'
  -- the cone with apex `b` over the three other corners
  obtain ⟨leg, hleg⟩ : ∃ leg : ∀ V : nonemptySq.{u}, F.obj ⟨{0}⟩ ⟶ F.obj V.1,
      ∀ (V : nonemptySq.{u}) (h : (⟨{0}⟩ : ULift.{u} (Finset (Fin 2))) ≤ V.1),
        leg V = F.map (homOfLE h) :=
    ⟨fun V => if h : (0 : Fin 2) ∈ V.1.down then
        F.map (homOfLE (by exact Finset.singleton_subset_iff.2 h))
      else (hzV V (Or.inl h)).from_ _,
      fun V h => dif_pos (Finset.singleton_subset_iff.1 h)⟩
  let s : Cone (inclSq.{u} ⋙ F) :=
    { pt := F.obj ⟨{0}⟩
      π :=
        { app := leg
          naturality := fun U V f => by
            have hUV : U.1 ≤ V.1 := leOfHom f
            refine (Category.id_comp _).trans ?_
            by_cases hU : (⟨{0}⟩ : ULift.{u} (Finset (Fin 2))) ≤ U.1
            · rw [hleg U hU, hleg V (hU.trans hUV)]
              exact (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)
            · have h1 : (1 : Fin 2) ∈ V.1.down := by
                obtain ⟨i, hi⟩ := U.2
                fin_cases i
                · exact absurd (Finset.singleton_subset_iff.2 hi) hU
                · exact hUV hi
              have hVz : IsZero (F.obj V.1) := by
                by_cases hV : (0 : Fin 2) ∈ V.1.down
                · exact hzV V (Or.inr (ULift.ext _ _ (Finset.eq_univ_iff_forall.2 fun j => by
                    fin_cases j
                    exacts [hV, h1])))
                · exact hzV V (Or.inl hV)
              exact hVz.eq_of_tgt _ _ } }
  have hl : hF.lift s ≫ F.map (homOfLE
      (Finset.empty_subset _ : (⟨∅⟩ : ULift.{u} (Finset (Fin 2))) ≤ ⟨{0}⟩)) = 𝟙 _ :=
    (hF.fac s ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩).trans
      ((hleg ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩ le_rfl).trans
        ((congrArg F.map (Subsingleton.elim _ (𝟙 _))).trans (F.map_id _)))
  exact ha'.of_iso ⟨hF.lift s, F.map (homOfLE (Finset.empty_subset _)), hl, ha'.eq_of_src _ _⟩

/-- The square `z ⟶ z ⟶ c`, `z ⟶ z ⟶ c` of a zero object `z` and an object `c`, as an arrow of
arrows. -/
noncomputable def zeroArrows {C : Type 1} [SmallCategory C] {z : C} (hz : IsZero z) (c : C) :
    ComposableArrows (ComposableArrows C 1) 1 :=
  ComposableArrows.mk₁ (ComposableArrows.homMk₁ (F := .mk₁ (𝟙 z)) (G := .mk₁ (hz.to_ c))
    (𝟙 z) (hz.to_ c) (hz.eq_of_src _ _))

/-- The square with a zero object `z` at the corners `∅`, `{0}` and `{1}` and an object `c` at
the corner `{0, 1}`. -/
noncomputable def zeroSquare {C : Type 1} [SmallCategory C] {z : C} (hz : IsZero z) (c : C) :
    ULift.{1} (Finset (Fin 2)) ⥤ C :=
  sqCoord ⋙ Functor.uncurry.obj (zeroArrows hz c)

/-- The kernel of a map out of a zero object is a zero object: the square is a limit. -/
noncomputable def isLimitZeroSquare {C : Type 1} [SmallCategory C] {z : C} (hz : IsZero z) (c : C) :
    IsLimit (sqCone (zeroSquare hz c)) where
  lift s := hz.from_ s.pt
  fac s j := by
    obtain ⟨⟨U⟩, hU⟩ := j
    by_cases h1 : (1 : Fin 2) ∈ U
    · have f : sqU1 ⟶ ⟨⟨U⟩, hU⟩ := homOfLE (Finset.singleton_subset_iff.2 h1)
      rw [← (sqCone (zeroSquare hz c)).w f, ← s.w f]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (inclSq ⋙ zeroSquare hz c).map f) (hz.eq_of_tgt _ _))
    · have h0 : (0 : Fin 2) ∈ U := by
        obtain ⟨a, ha⟩ := hU
        fin_cases a
        exacts [ha, absurd ha h1]
      have hU0 : U = {0} := by
        ext i
        fin_cases i <;> simp [h0, h1]
      subst hU0
      exact hz.eq_of_tgt _ _
  uniq s m _ := hz.eq_of_tgt _ _

/-- Example: `z → z → c` is a fibre sequence of the nerve of a category, for a zero object `z`
and every object `c`: the kernel of a map out of a zero object is a zero object. -/
theorem isFiberSequence_zero_zero {C : Type 1} [SmallCategory C] {z : C} (hz : IsZero z) (c : C) :
    IsFiberSequence (X := nerve C) (nerveEquiv.symm z) (nerveEquiv.symm z) (nerveEquiv.symm c) :=
  isFiberSequence_nerveMap (zeroSquare hz c) (isLimitZeroSquare hz c) hz

/-! ### A fibre sequence of abelian groups: `ℤ/2 → ℤ/4 → ℤ/2` -/

/-- The category of abelian groups (`ℤ`-modules), made small. -/
abbrev ModZ : Type 1 := AsSmall.{1} (ModuleCat.{0} ℤ)

/-- The inclusion `ℤ/2 → ℤ/4`, `x ↦ 2x`. -/
def twoMul : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * x.cast
  map_zero' := by decide
  map_add' := by decide

/-- The reduction `ℤ/4 → ℤ/2`. -/
def redTwo : ZMod 4 →+ ZMod 2 where
  toFun x := x.cast
  map_zero' := by decide
  map_add' := by decide

/-- The reduction kills the image of the inclusion. -/
theorem redTwo_twoMul : ∀ x : ZMod 2, redTwo (twoMul x) = 0 := by decide

/-- The map `ℤ/4 → ℤ/2` with value `1` at `2` and `0` elsewhere; it is not additive. -/
def isTwo (y : ZMod 4) : ZMod 2 := if y = 2 then 1 else 0

/-- The elements of `ℤ/4` killed by the reduction are `0` and `2`, the image of the inclusion:
`isTwo` inverts the inclusion on them. -/
theorem twoMul_isTwo : ∀ y : ZMod 4, redTwo y = 0 → twoMul (isTwo y) = y := by decide

/-- `isTwo` is a retraction of the inclusion. -/
theorem isTwo_twoMul : ∀ x : ZMod 2, isTwo (twoMul x) = x := by decide

/-- `isTwo` is additive on the elements killed by the reduction. -/
theorem isTwo_add : ∀ y y' : ZMod 4, redTwo y = 0 → redTwo y' = 0 →
    isTwo (y + y') = isTwo y + isTwo y' := by decide

/-- The square `ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2`, `ℤ/2 ⟶ 0 ⟶ ℤ/2` of abelian groups, as an arrow of arrows. -/
def twoFourArrows : ComposableArrows (ComposableArrows (ModuleCat.{0} ℤ) 1) 1 :=
  ComposableArrows.mk₁ (ComposableArrows.homMk₁
    (F := .mk₁ (0 : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ PUnit))
    (G := .mk₁ (ModuleCat.ofHom redTwo.toIntLinearMap))
    (ModuleCat.ofHom twoMul.toIntLinearMap) (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ (ZMod 2))
    (zero_comp.trans (ModuleCat.hom_ext (LinearMap.ext fun x => (redTwo_twoMul x).symm))))

/-- The square `ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2`, `ℤ/2 ⟶ 0 ⟶ ℤ/2` of abelian groups. -/
def twoFourSquare : ULift.{1} (Finset (Fin 2)) ⥤ ModuleCat.{0} ℤ :=
  sqCoord ⋙ Functor.uncurry.obj twoFourArrows

/-- An additive map between `ℤ`-modules is linear. -/
def intLinearMapOfAddMonoidHom {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] (g : M →+ N) : M →ₗ[ℤ] N where
  toFun := g
  map_add' := g.map_add
  map_smul' n x := by simpa using map_intCast_smul g ℤ ℤ n x

/-- The elements of the apex of a cone over the three corners are sent into the kernel of the
reduction. -/
theorem redTwo_coneLeg (s : Cone (inclSq ⋙ twoFourSquare)) (z : s.pt) :
    redTwo ((s.π.app sqU0).hom z) = 0 :=
  (congrArg (fun f => f.hom z)
    (s.w (homOfLE (show sqU0.1 ≤ sqU01.1 from Finset.subset_univ _)))).trans
      (congrArg (fun f => f.hom z)
        (s.w (homOfLE (show sqU1.1 ≤ sqU01.1 from Finset.subset_univ _)))).symm

/-- `ℤ/2` is the kernel of the reduction `ℤ/4 → ℤ/2`: the square is a limit in abelian groups. -/
def isLimitTwoFourSquare : IsLimit (sqCone twoFourSquare) where
  lift s := ModuleCat.ofHom (intLinearMapOfAddMonoidHom
    { toFun := fun x => isTwo ((s.π.app sqU0).hom x)
      map_zero' := by
        rw [map_zero]
        rfl
      map_add' := fun x y => by
        rw [map_add]
        exact isTwo_add _ _ (redTwo_coneLeg s x) (redTwo_coneLeg s y) })
  fac s j := by
    have fac0 : ModuleCat.ofHom (intLinearMapOfAddMonoidHom
        { toFun := fun x => isTwo ((s.π.app sqU0).hom x)
          map_zero' := by
            rw [map_zero]
            rfl
          map_add' := fun x y => by
            rw [map_add]
            exact isTwo_add _ _ (redTwo_coneLeg s x) (redTwo_coneLeg s y) }) ≫
        (sqCone twoFourSquare).π.app sqU0 = s.π.app sqU0 := by
      ext x
      exact twoMul_isTwo _ (redTwo_coneLeg s x)
    obtain ⟨⟨U⟩, hU⟩ := j
    by_cases h0 : (0 : Fin 2) ∈ U
    · have f : sqU0 ⟶ ⟨⟨U⟩, hU⟩ := homOfLE (Finset.singleton_subset_iff.2 h0)
      rw [← (sqCone twoFourSquare).w f, ← s.w f]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (inclSq ⋙ twoFourSquare).map f) fac0)
    · have h1 : (1 : Fin 2) ∈ U := by
        obtain ⟨a, ha⟩ := hU
        fin_cases a
        exacts [absurd ha h0, ha]
      have hU1 : U = {1} := by
        ext i
        fin_cases i <;> simp [h0, h1]
      subst hU1
      ext x
      exact Subsingleton.elim (α := PUnit) _ _
  uniq s m hm := by
    ext v
    exact (isTwo_twoMul _).symm.trans
      (congrArg isTwo (congrArg (fun f => f.hom v) (hm sqU0)))

/-- Example: `ℤ/2 → ℤ/4 → ℤ/2`, `x ↦ 2x` followed by the reduction, is a fibre sequence of the
nerve of the category of abelian groups. -/
theorem isFiberSequence_two_four_two :
    IsFiberSequence (X := nerve ModZ) (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ (ZMod 2))))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ (ZMod 4))))
      (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℤ (ZMod 2)))) :=
  isFiberSequence_nerveMap (twoFourSquare ⋙ AsSmall.up)
    (isLimitOfPreserves (AsSmall.equiv : ModuleCat.{0} ℤ ≌ ModZ).functor isLimitTwoFourSquare)
    (IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : ModuleCat.{0} ℤ ≌ ModZ).inverse _
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)))

/-- An extension of modules killed by a scalar `r` is killed by `r * r`: in a fibre sequence
`a → b → c` of the nerve of the category of modules over a commutative ring, if `r` kills `a`
and `c`, then `r * r` kills `b`.  Multiplication by `r` on `b` is zero after the map to `c`, so
by the pullback property of the square it factors through `a`. -/
theorem mul_self_smul_eq_zero_of_isFiberSequence {R : Type} [CommRing R] (r : R)
    {a b c : (nerve (AsSmall.{1} (ModuleCat.{0} R))) _⦋0⦌} (h : IsFiberSequence a b c)
    (ha : ∀ m : (AsSmall.down.obj (nerveEquiv a) : ModuleCat.{0} R), r • m = 0)
    (hc : ∀ m : (AsSmall.down.obj (nerveEquiv c) : ModuleCat.{0} R), r • m = 0)
    (m : (AsSmall.down.obj (nerveEquiv b) : ModuleCat.{0} R)) : (r * r) • m = 0 := by
  obtain ⟨F, ⟨hF⟩, rfl, rfl, -, rfl⟩ := (isFiberSequence_nerve_iff a b c).1 h
  let G : ULift.{1} (Finset (Fin 2)) ⥤ ModuleCat.{0} R := F ⋙ AsSmall.down
  have hG : IsLimit (sqCone G) := isLimitOfPreserves
    (AsSmall.equiv : ModuleCat.{0} R ≌ AsSmall.{1} (ModuleCat.{0} R)).inverse hF
  -- multiplication by `r` on `b`, followed by a map to the corner `{0, 1}`, is zero
  have hzero : ∀ (V : nonemptySq.{1}) (hV : (⟨{0}⟩ : ULift.{1} (Finset (Fin 2))) ≤ V.1),
      (1 : Fin 2) ∈ V.1.down → (r • 𝟙 (G.obj ⟨{0}⟩)) ≫ G.map (homOfLE hV) = 0 := by
    rintro ⟨⟨V⟩, hVne⟩ hV h1
    have hV1 : V = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
      fin_cases j
      exacts [Finset.singleton_subset_iff.1 hV, h1]
    subst hV1
    rw [Linear.smul_comp, Category.id_comp]
    ext x
    exact hc ((G.map (homOfLE hV)).hom x)
  -- the cone with apex `b` over the three other corners
  obtain ⟨leg, hleg1, hleg0⟩ : ∃ leg : ∀ V : nonemptySq.{1}, G.obj ⟨{0}⟩ ⟶ G.obj V.1,
      (∀ (V : nonemptySq.{1}) (hV : (⟨{0}⟩ : ULift.{1} (Finset (Fin 2))) ≤ V.1),
        leg V = (r • 𝟙 (G.obj ⟨{0}⟩)) ≫ G.map (homOfLE hV)) ∧
      ∀ V : nonemptySq.{1}, ¬ (⟨{0}⟩ : ULift.{1} (Finset (Fin 2))) ≤ V.1 → leg V = 0 :=
    ⟨fun V => if hV : (0 : Fin 2) ∈ V.1.down then
        (r • 𝟙 (G.obj ⟨{0}⟩)) ≫ G.map (homOfLE (by exact Finset.singleton_subset_iff.2 hV))
      else 0,
      fun V hV => dif_pos (Finset.singleton_subset_iff.1 hV),
      fun V hV => dif_neg fun hV' => hV (Finset.singleton_subset_iff.2 hV')⟩
  let s : Cone (inclSq.{1} ⋙ G) :=
    { pt := G.obj ⟨{0}⟩
      π :=
        { app := leg
          naturality := fun U V f => by
            have hUV : U.1 ≤ V.1 := leOfHom f
            refine (Category.id_comp _).trans ?_
            by_cases hU : (⟨{0}⟩ : ULift.{1} (Finset (Fin 2))) ≤ U.1
            · rw [hleg1 U hU, hleg1 V (hU.trans hUV)]
              exact (congrArg ((r • 𝟙 (G.obj ⟨{0}⟩)) ≫ ·)
                ((congrArg G.map (Subsingleton.elim _ _)).trans (G.map_comp _ _))).trans
                  (Category.assoc _ _ _).symm
            · have h1 : (1 : Fin 2) ∈ V.1.down := by
                obtain ⟨i, hi⟩ := U.2
                fin_cases i
                · exact absurd (Finset.singleton_subset_iff.2 hi) hU
                · exact hUV hi
              rw [hleg0 U hU]
              refine Eq.trans ?_ zero_comp.symm
              by_cases hV : (⟨{0}⟩ : ULift.{1} (Finset (Fin 2))) ≤ V.1
              · rw [hleg1 V hV]
                exact hzero V hV h1
              · exact hleg0 V hV } }
  have hfac : hG.lift s ≫ G.map (homOfLE
      (Finset.empty_subset _ : (⟨∅⟩ : ULift.{1} (Finset (Fin 2))) ≤ ⟨{0}⟩)) =
        r • 𝟙 (G.obj ⟨{0}⟩) :=
    (hG.fac s ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩).trans
      ((hleg1 ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩ le_rfl).trans
        ((congrArg ((r • 𝟙 (G.obj ⟨{0}⟩)) ≫ ·)
          ((congrArg G.map (Subsingleton.elim _ (𝟙 _))).trans (G.map_id _))).trans
            (Category.comp_id _)))
  have h1 : (G.map (homOfLE
      (Finset.empty_subset _ : (⟨∅⟩ : ULift.{1} (Finset (Fin 2))) ≤ ⟨{0}⟩))).hom
        ((hG.lift s).hom m) = r • m :=
    congrArg (fun k : G.obj ⟨{0}⟩ ⟶ G.obj ⟨{0}⟩ => k.hom m) hfac
  exact (mul_smul r r m).trans ((congrArg (r • ·) h1.symm).trans
    ((map_smul _ r _).symm.trans ((congrArg _ (ha _)).trans (map_zero _))))

/-! ### Classes closed under colimits and extensions -/

/-- A type without elements is small in every universe. -/
theorem small_of_isEmpty' (α : Type u) [IsEmpty α] : Small.{w} α :=
  ⟨⟨PEmpty, ⟨Equiv.equivOfIsEmpty _ _⟩⟩⟩

/-- The class of all objects is closed under colimits and extensions. -/
theorem isClosedUnderColimitsAndExtensions_true :
    IsClosedUnderColimitsAndExtensions.{w} fun _ : X _⦋0⦌ => True :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

/-- A class closed under colimits and extensions contains every initial object, the colimit of
the empty diagram. -/
theorem mem_of_isHomInitial {P : X _⦋0⦌ → Prop}
    (h : IsClosedUnderColimitsAndExtensions.{w} P) {z : X _⦋0⦌} (hz : IsHomInitial X z) : P z := by
  have hK : IsInitial (nerve PEmpty.{u + 1}) := isInitialNerveOfIsEmpty _
  have hE : ∀ n, IsEmpty ((nerve PEmpty.{u + 1}).obj n) := fun n => ⟨fun x => (x.obj 0).elim⟩
  obtain ⟨c, rfl⟩ := ChainColimit.exists_coconeApex_eq_of_isInitial hK (hK.to X) z
  exact h.1 _ (fun n => @small_of_isEmpty' _ (hE n)) _ c
    (fun k => ((hE _).false k).elim)
    ((isColimitCocone_iff_isHomInitial_of_isInitial hK _ c).2 hz)

/-- A class closed under colimits and extensions contains every zero object. -/
theorem mem_of_isZeroObject {P : X _⦋0⦌ → Prop}
    (h : IsClosedUnderColimitsAndExtensions.{w} P) {z : X _⦋0⦌} (hz : IsZeroObject X z) : P z :=
  mem_of_isHomInitial h hz.1

/-- Non-instance: where an initial object exists, the empty class is not closed under colimits
and extensions. -/
theorem not_isClosedUnderColimitsAndExtensions_false {z : X _⦋0⦌} (hz : IsHomInitial X z) :
    ¬ IsClosedUnderColimitsAndExtensions.{w} fun _ : X _⦋0⦌ => False := fun h =>
  mem_of_isHomInitial h hz

/-- An intersection of classes closed under colimits and extensions is closed under colimits and
extensions; so every class generates one. -/
theorem isClosedUnderColimitsAndExtensions_forall {ι : Sort*} {P : ι → X _⦋0⦌ → Prop}
    (h : ∀ i, IsClosedUnderColimitsAndExtensions.{w} (P i)) :
    IsClosedUnderColimitsAndExtensions.{w} fun x => ∀ i, P i x :=
  ⟨fun K hK p c hp hc i => (h i).1 K hK p c (fun k => hp k i) hc,
    fun a b c habc ha hc i => (h i).2 a b c habc (ha i) (hc i)⟩

/-- Degenerate case: in a terminal simplicial set the only class closed under colimits and
extensions is the class of all objects. -/
theorem isClosedUnderColimitsAndExtensions_iff_of_isTerminal (hX : IsTerminal X)
    (P : X _⦋0⦌ → Prop) : IsClosedUnderColimitsAndExtensions.{w} P ↔ ∀ x, P x :=
  ⟨fun h x => mem_of_isZeroObject h (CompactSanity.isZeroObject_of_isTerminal hX x),
    fun h => ⟨fun _ _ _ _ _ _ => h _, fun _ b _ _ _ _ => h b⟩⟩

/-- Example: in the nerve of a preorder the class of the elements below `a` is closed under
colimits and extensions: a least upper bound of elements below `a` is below `a`. -/
theorem isClosedUnderColimitsAndExtensions_le {L : Type u} [Preorder L] (a : L) :
    IsClosedUnderColimitsAndExtensions.{w} (X := nerve L) fun x => nerveEquiv x ≤ a := by
  refine ⟨fun K _ p c hp hc => ?_, fun x y z hxyz _ hz => ?_⟩
  · exact ((isColimitCocone_nerve_iff_isLUB p c).1 hc).2 (by rintro _ ⟨k, rfl⟩; exact hp k)
  · obtain ⟨e⟩ := (nonempty_edge_of_isFiberSequence hxyz).2
    exact (leOfHom (nerve.homEquiv e)).trans hz

/-- Non-instance: in the nerve of a preorder with a least element `b`, the class of the
elements above `a` is not closed under colimits and extensions unless `a ≤ b`: it misses the
colimit `b` of the empty diagram. -/
theorem not_isClosedUnderColimitsAndExtensions_ge {L : Type u} [Preorder L] {a b : L}
    (hb : ∀ x, b ≤ x) (hab : ¬ a ≤ b) :
    ¬ IsClosedUnderColimitsAndExtensions.{w} (X := nerve L) fun x => a ≤ nerveEquiv x := fun h =>
  hab (mem_of_isHomInitial h ((isHomInitial_nerve_iff_isInitial b).2
    ⟨IsInitial.ofUniqueHom (fun y => homOfLE (hb y)) fun _ _ => Subsingleton.elim _ _⟩))

/-- Non-instance: the class of the three corners `∅`, `{0}`, `{1}` of the square contains the
initial object but is not closed under colimits and extensions: it misses the corner `{0, 1}`,
the colimit of `{0} ← ∅ → {1}`. -/
theorem not_isClosedUnderColimitsAndExtensions_ne_univ :
    ¬ IsClosedUnderColimitsAndExtensions.{u} (X := cube.{u} 2)
      fun x => x ≠ nerveEquiv.symm ⟨Finset.univ⟩ := by
  intro h
  obtain ⟨c, hc, -, hl⟩ := ExcisiveSanity.isStronglyCocartesianCube_id_two.{u} ⟨Finset.univ⟩
  refine h.1 _ (fun n => small_self _) _ c (fun k hk => ?_) hl hc
  have h2 : (nerveEquiv k).1 = (⟨Finset.univ⟩ : ULift.{u} (Finset (Fin 2))) :=
    (nerveIncl_comp_app (𝟙 (cube.{u} 2)) _ k).symm.trans
      ((congrArg nerveEquiv hk).trans (Equiv.apply_symm_apply _ _))
  have h3 := (nerveEquiv k).2.2
  rw [h2] at h3
  exact absurd h3 (by decide)

/-- Non-instance: closure is asked under all small colimits, not only under the finite ones.
In the nerve of `ℕ ∪ {∞}` the class of the finite numbers contains the least element and is not
closed under colimits and extensions: it misses `∞`, the colimit of the chain
`0 ≤ 1 ≤ 2 ≤ ⋯`. -/
theorem not_isClosedUnderColimitsAndExtensions_ne_top :
    ¬ IsClosedUnderColimitsAndExtensions.{0} (X := nerve (WithTop ℕ))
      fun x => nerveEquiv x ≠ ⊤ := by
  intro h
  let p : nerve ℕ ⟶ nerve (WithTop ℕ) :=
    nerveMap (Monotone.functor (f := fun n : ℕ => WithTop.some n)
      fun _ _ hmn => WithTop.coe_le_coe.2 hmn)
  have hp : ∀ k : (nerve ℕ) _⦋0⦌, nerveEquiv (p.app _ k) = WithTop.some (nerveEquiv k) :=
    fun _ => rfl
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p ⊤ fun _ => le_top
  refine h.1 (nerve ℕ) (fun n => small_self _) p c
    (fun k hk => WithTop.coe_ne_top ((hp k).symm.trans hk)) ?_ hc
  rw [isColimitCocone_nerve_iff_isLUB, hc]
  refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
  rw [top_le_iff]
  by_contra hne
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hne
  have hm : WithTop.some (m + 1) ≤ WithTop.some m := hb ⟨nerveEquiv.symm (m + 1), hp _⟩
  exact Nat.not_succ_le_self m (WithTop.coe_le_coe.1 hm)

/-- A class of rational vector spaces closed under colimits and extensions that contains `W` and
the line `ℚ` contains `ℚ × W`, the middle term of the fibre sequence `W → ℚ × W → ℚ`. -/
theorem mem_prod_line {P : (nerve ModQ) _⦋0⦌ → Prop}
    (h : IsClosedUnderColimitsAndExtensions.{w} P) (W : ModuleCat.{0} ℚ)
    (hW : P (nerveEquiv.symm (AsSmall.up.obj W)))
    (hℚ : P (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ ℚ)))) :
    P (nerveEquiv.symm (AsSmall.up.obj (ModuleCat.of ℚ (ℚ × W)))) :=
  h.2 _ _ _ (isFiberSequence_sqz W) hW hℚ

/-- In the nerve of the category of modules over a commutative ring the class of the modules
killed by a scalar `r` is closed under colimits (`SSet.smul_eq_zero_coconeApex`): it is closed
under colimits and extensions exactly when an extension of two modules killed by `r` is killed
by `r`. -/
theorem isClosedUnderColimitsAndExtensions_smul_eq_zero_iff {R : Type} [CommRing R] (r : R) :
    IsClosedUnderColimitsAndExtensions.{w} (X := nerve (AsSmall.{1} (ModuleCat.{0} R)))
        (fun x => ∀ m : (AsSmall.down.obj (nerveEquiv x) : ModuleCat.{0} R), r • m = 0) ↔
      ∀ a b c : (nerve (AsSmall.{1} (ModuleCat.{0} R))) _⦋0⦌, IsFiberSequence a b c →
        (∀ m : (AsSmall.down.obj (nerveEquiv a) : ModuleCat.{0} R), r • m = 0) →
        (∀ m : (AsSmall.down.obj (nerveEquiv c) : ModuleCat.{0} R), r • m = 0) →
        ∀ m : (AsSmall.down.obj (nerveEquiv b) : ModuleCat.{0} R), r • m = 0 :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ p c hp hc => smul_eq_zero_coconeApex r p hp c hc, h⟩⟩

/-- Example: the modules killed by an idempotent `e` of a commutative ring (over a product of
two rings, with `e = (1, 0)`, the modules over the second factor) form a class closed under
colimits and extensions: an extension of two of them is killed by `e * e = e`. -/
theorem isClosedUnderColimitsAndExtensions_smul_eq_zero_of_isIdempotentElem {R : Type}
    [CommRing R] {e : R} (he : IsIdempotentElem e) :
    IsClosedUnderColimitsAndExtensions.{w} (X := nerve (AsSmall.{1} (ModuleCat.{0} R)))
      fun x => ∀ m : (AsSmall.down.obj (nerveEquiv x) : ModuleCat.{0} R), e • m = 0 :=
  (isClosedUnderColimitsAndExtensions_smul_eq_zero_iff e).2 fun _ _ _ h ha hc m => by
    have h2 := mul_self_smul_eq_zero_of_isFiberSequence e h ha hc m
    rwa [he.eq] at h2

/-- Non-instance: the class of the abelian groups killed by `2`, those with `m + m = 0` for all
`m`, is closed under colimits (in the nerve of the category of abelian groups a colimit of
groups killed by `2` is killed by `2`, `SSet.add_self_eq_zero_coconeApex`), and it is not closed
under colimits and extensions: it contains `ℤ/2` and misses `ℤ/4`, the middle term of the fibre
sequence `ℤ/2 → ℤ/4 → ℤ/2`. -/
theorem not_isClosedUnderColimitsAndExtensions_two_torsion :
    ¬ IsClosedUnderColimitsAndExtensions.{w} (X := nerve (AsSmall.{1} (ModuleCat.{0} ℤ)))
      fun x => ∀ m : (AsSmall.down.obj (nerveEquiv x) : ModuleCat.{0} ℤ), m + m = 0 := by
  intro h
  have hZ2 : ∀ m : ZMod 2, m + m = 0 := by decide
  have h4 : (1 : ZMod 4) + 1 = 0 := h.2 _ _ _ isFiberSequence_two_four_two hZ2 hZ2 (1 : ZMod 4)
  revert h4
  decide

/-- Example: in the nerve of a category with a zero object the class of the zero objects is
closed under colimits and extensions.  A colimit of zero objects is a zero object, and so is
the middle term `b` of a fibre sequence `a → b → c` with `a` and `c` zero objects. -/
theorem isClosedUnderColimitsAndExtensions_isZeroObject {C : Type u} [SmallCategory C] {z : C}
    (hz : IsZero z) : IsClosedUnderColimitsAndExtensions.{w} (IsZeroObject (nerve C)) := by
  -- the natural endomorphism `x → z → x` of the identity is the identity at the zero objects
  let α : 𝟭 C ⟶ 𝟭 C :=
    { app := fun x => hz.from_ x ≫ hz.to_ x
      naturality := fun x y f =>
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hz.to_ y) (hz.eq_of_tgt _ _))).trans
          ((Category.assoc _ _ _).trans (congrArg (hz.from_ x ≫ ·) (hz.eq_of_src _ _))).symm }
  have key : ∀ x : C, α.app x = 𝟙 x ↔ IsZero x := fun x =>
    ⟨fun h => hz.of_iso ⟨hz.from_ x, hz.to_ x, h, hz.eq_of_src _ _⟩,
      fun h => h.eq_of_src _ _⟩
  have key' : ∀ v : (nerve C) _⦋0⦌, IsZeroObject (nerve C) v ↔ α.app (nerveEquiv v) = 𝟙 _ :=
    fun v => by
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
      exact (CompactSanity.isZeroObject_nerve_iff_isZero x).trans (key x).symm
  exact ⟨fun K _ p c hp hc => (key' _).2
      (app_coconeApex_eq_id α p (fun k => (key' _).1 (hp k)) c hc),
    fun a b c h ha hc =>
      isZeroObject_of_isFiberSequence_of_isZeroObject_of_isZeroObject h ha hc⟩

/-- The extension is the middle term of a fibre sequence, not the third: the class of the zero
objects of the nerve of the category of rational vector spaces is closed under colimits and
extensions, and it contains the first two terms of the fibre sequence `0 → 0 → ℚ` and not the
third. -/
theorem isClosedUnderColimitsAndExtensions_isZeroObject_and_exists_not :
    IsClosedUnderColimitsAndExtensions.{w} (IsZeroObject (nerve ModQ)) ∧
      ∃ a b c : (nerve ModQ) _⦋0⦌, IsFiberSequence a b c ∧ IsZeroObject (nerve ModQ) a ∧
        IsZeroObject (nerve ModQ) b ∧ ¬ IsZeroObject (nerve ModQ) c :=
  have hz : IsZero (AsSmall.up.obj (ModuleCat.of ℚ PUnit) : ModQ) :=
    IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : ModuleCat.{0} ℚ ≌ ModQ).inverse _
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit))
  ⟨isClosedUnderColimitsAndExtensions_isZeroObject hz, _, _, _,
    isFiberSequence_zero_zero hz (AsSmall.up.obj (ModuleCat.of ℚ ℚ)),
    (CompactSanity.isZeroObject_nerve_iff_isZero _).2 hz,
    (CompactSanity.isZeroObject_nerve_iff_isZero _).2 hz, not_isZeroObject_line⟩

end TStructureSanity

end SSet
