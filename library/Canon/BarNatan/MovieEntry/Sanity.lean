/-
Tests for the entries of the chain maps of the steps of a movie of link diagrams.
-/
import Canon.BarNatan.MovieEntry
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.KhovanovHomology.Sanity
import Canon.BarNatan.MorphismOperation.Sanity
import Canon.BarNatan.OrientedTangleDiagram.Sanity
import Canon.BarNatan.PlanarComposition.Sanity
import Canon.BarNatan.ReidemeisterEntry.Sanity
import Canon.Lemmas.BarNatan.ActEntry
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.CrossinglessBracket
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.CubeReorderIso
import Canon.Lemmas.BarNatan.HopfChains
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.MovieLocalInverse
import Canon.Lemmas.BarNatan.MovieLocalSign
import Canon.Lemmas.BarNatan.MovieNoJunk
import Canon.Lemmas.BarNatan.MovieReidemeisterThree
import Canon.Lemmas.BarNatan.MovieReidemeisterThreeSign
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.WireActEntry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Tests for the entries of the chain maps of the steps of a movie

The degree shifts of the smoothings; the identity as a homotopy equivalence of degree `0`,
brackets between which there is none, and the degrees of the entries from a curl; the cup, the
cap and the saddle of the local steps, with their degrees; the three Reidemeister moves, whose
entries are those of a homotopy equivalence of degree `0` between the brackets of the two
sides, unique up to sign and up to homotopy, with a nonzero entry for the third move; the
entries of the birth and the death of a circle and of the saddles that split a circle and merge
two circles, which are disks and pairs of pants; relabellings, which are product cobordisms;
and diagrams with crossings:
the entries of a local step commute with the differentials, the step that relabels nothing
has the entries of the identity, the entries of a relabelling are product cobordisms with
the sign of the reordering of the crossings with their `1`-smoothing and form a homotopy
equivalence of degree `0`, an isomorphism of complexes, and the entry of an interaction beside
a crossing with its `1`-smoothing changes sign when the two local diagrams have an odd number
of negative crossings, this sign being that of passing at both ends to the complexes of formula
(3) of the source, and the entries of a third Reidemeister move inside a diagram are
induced from a homotopy equivalence of the small disk that is unique up to sign and up to
homotopy; and interactions beside a closed arc of the arc diagram, whose entries are a cylinder
over the closed arc, the first closed curve before and after, together with the disk of the
birth or of the death or the pair of pants of the saddle, and the movie move MM11, closed up:
the entries of the birth of a circle beside a closed curve and of its merging with that curve
compose to the identity; and the closed curves of the pieces, which are numbered in the order of
the pieces and keep the region on their left, with the birth of a circle beside another piece
that holds a circle; and, modulo homotopy, the entries that a planar arc diagram induces
from a homotopy equivalence of degree `0` are those of an isomorphism, the chain map with the
entries of a Reidemeister move in a small disk of any diagram is an isomorphism, and a move
followed by the move back is the identity.
-/

namespace BarNatan.MovieEntrySanity

open CategoryTheory
open OrientedTangleDiagramSanity (strand kink bigon hopf)
open OrientedTangleDiagram (circles parallel turnback flat)
open PlanarCompositionSanity (whole)
open MorphismOperationSanity (coblMap_homMk)
open MovieSanity (alone noPieces solo island ring band loop empty circle Numbering actStep
  islandEmpty islandCircle ringFlat ringTurnback bandFlat bandTurnback birthStep deathStep
  splitStep mergeStep twoIslands)

/-! ### Degree shifts -/

/-- The degree shifts of the smoothings of the positive Hopf link: from `2`, when both crossings
have their `0`-smoothing, to `4`, when both have their `1`-smoothing. -/
theorem grade_hopf :
    LocalEquiv.grade OrientedTangleDiagramSanity.hopf (fun _ => false) = 2 ∧
    LocalEquiv.grade OrientedTangleDiagramSanity.hopf ![true, false] = 3 ∧
    LocalEquiv.grade OrientedTangleDiagramSanity.hopf (fun _ => true) = 4 := by
  decide

/-- The differentials of a bracket raise the degree shift by one: along an edge of the cube of
smoothings the degree shift grows by `1`. -/
theorem grade_of_isCubeEdge {s : List Bool} (L : OrientedTangleDiagram s) {a a' : L.State}
    (h : IsCubeEdge a a') : LocalEquiv.grade L a' = LocalEquiv.grade L a + 1 := by
  unfold LocalEquiv.grade
  rw [h.2]
  push_cast
  ring

/-! ### Homotopy equivalences of degree `0` -/

section LayerEntries

variable {s : List Bool} {L L' : OrientedTangleDiagram s}
  (m : ∀ (a : L.State) (a' : L'.State), Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L'.smoothing a'))

open Classical in
/-- Entries between the smoothings of two diagrams, kept between states of the same homological
degree and replaced by zero between states of different degrees. -/
noncomputable def layerEntries (a : L.State) (a' : L'.State) :
    Cob3l.of (L.smoothing a) ⟶ Cob3l.of (L'.smoothing a') :=
  if (cubeHeight a : ℤ) - L.numNegative = cubeHeight a' - L'.numNegative then m a a' else 0

/-- Between two states of the same degree the entries are kept. -/
theorem layerEntries_of_mem {j : ℤ} {a : L.State} {a' : L'.State}
    (ha : a ∈ cubeLayer L.Crossing L.numNegative j)
    (ha' : a' ∈ cubeLayer L'.Crossing L'.numNegative j) : layerEntries m a a' = m a a' := by
  rw [mem_cubeLayer_iff] at ha ha'
  exact if_pos (by omega)

/-- Entries that commute with the differentials of two brackets still do so when only the
entries between states of the same degree are kept. -/
theorem isChainMap_layerEntries (hm : IsChainMap L L' m) : IsChainMap L L' (layerEntries m) := by
  intro j a ha a' ha'
  have h1 := ((sum_cubeLayer_comp_cubeEdge L'.cubeEdgeMap inferInstance ha'
      (fun b' => layerEntries m a b')).symm.trans
    (Finset.sum_congr rfl fun b' hb' => congrArg (· ≫ cubeEdge L'.cubeEdgeMap inferInstance b' a')
      (layerEntries_of_mem m ha hb'))).trans
    (sum_cubeLayer_comp_cubeEdge L'.cubeEdgeMap inferInstance ha' (fun b' => m a b'))
  have h2 := ((sum_cubeLayer_cubeEdge_comp L.cubeEdgeMap inferInstance ha
      (fun b => layerEntries m b a')).symm.trans
    (Finset.sum_congr rfl fun b hb => congrArg (cubeEdge L.cubeEdgeMap inferInstance a b ≫ ·)
      (layerEntries_of_mem m hb ha'))).trans
    (sum_cubeLayer_cubeEdge_comp L.cubeEdgeMap inferInstance ha (fun b => m b a'))
  exact h1.trans ((hm j a ha a' ha').trans h2.symm)

/-- The chain map between two brackets with given entries only reads the entries between states
of the same degree. -/
theorem bracketHom_layerEntries (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (hm : IsChainMap L L' m) :
    bracketHom L L' so so' (layerEntries m) = bracketHom L L' so so' m := by
  have hL : IsCommCube L.cubeFreeMap := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _
  have hL' : IsCommCube L'.cubeFreeMap := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _
  have key : cubeComplexHom (hL.map_functor (Cob3l.quotient s.length))
        (hL'.map_functor (Cob3l.quotient s.length)) inferInstance so L.numNegative
        inferInstance so' L'.numNegative (layerEntries m) (isChainMap_layerEntries m hm) =
      cubeComplexHom (hL.map_functor (Cob3l.quotient s.length))
        (hL'.map_functor (Cob3l.quotient s.length)) inferInstance so L.numNegative
        inferInstance so' L'.numNegative m hm := by
    ext j : 1
    change cubeMatrix (layerEntries m) so L.numNegative j so' L'.numNegative j =
      cubeMatrix m so L.numNegative j so' L'.numNegative j
    exact cubeMatrix_congr fun a ha a' ha' => layerEntries_of_mem m ha ha'
  unfold bracketHom
  rw [dif_pos ⟨hL, hL', isChainMap_layerEntries m hm⟩, dif_pos ⟨hL, hL', hm⟩]
  exact congrArg (fun c => eqToHom _ ≫ ObjectProperty.homMk (eqToHom _ ≫ c ≫ eqToHom _) ≫
    eqToHom _) key

/-- Entries of degree `0` that commute with the differentials and give a homotopy equivalence
form a homotopy equivalence of degree `0`, once the entries between states of different
degrees, which the chain map does not read, are replaced by zero. -/
noncomputable def equivOfEntries (hc : IsChainMap L L' m)
    (hd : ∀ a a', m a a' ∈ Cob3l.homogeneous (L.smoothing a) (L'.smoothing a')
      (LocalEquiv.grade L a - LocalEquiv.grade L' a'))
    (hi : ∀ (so : LinearOrder L.State) (so' : LinearOrder L'.State),
      IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L' so so' m))) :
    LocalEquiv L L' where
  entry := layerEntries m
  comm := isChainMap_layerEntries m hc
  degree a a' := by
    unfold layerEntries
    split_ifs
    · exact hd a a'
    · exact zero_mem _
  support a a' h := if_neg h
  isEquiv so so' := by
    refine (isIso_quotient_map_bracketMap_iff so so' _).2 ?_
    rw [bracketHom_layerEntries m so so' hc]
    exact hi so so'

end LayerEntries

/-- The chain map of a homotopy equivalence of degree `0` given by its entries is never the
zero that `bracketHom` takes by default: the square faces of the cubes of the two diagrams
commute, and the entries commute with the differentials. -/
theorem localEquiv_bracketHom_conditions {s : List Bool} {L L' : OrientedTangleDiagram s}
    (φ : LocalEquiv L L') :
    IsCommCube L.cubeFreeMap ∧ IsCommCube L'.cubeFreeMap ∧ IsChainMap L L' φ.entry :=
  ⟨TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _,
    TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _, φ.comm⟩

/-- The entries of the identity matrix commute with the differentials of a bracket. -/
theorem isChainMap_cubeDelta {s : List Bool} (L : OrientedTangleDiagram s) :
    IsChainMap L L (cubeDelta fun a => Cob3l.of (L.smoothing a)) := by
  intro j a _ a' _
  rw [sum_cubeDelta_comp _ (Finset.mem_univ a)
      (fun b' => cubeEdge L.cubeEdgeMap inferInstance b' a'),
    sum_comp_cubeDelta _ (Finset.mem_univ a')
      (fun b => cubeEdge L.cubeEdgeMap inferInstance a b)]

/-- The chain map between the formal complexes of a commutative cube with its states listed in
two orders whose entries are those of the identity matrix is an isomorphism. -/
theorem isIso_cubeComplexHom_cubeDelta {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type*}
    [Category C] [Preadditive C] {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) (lo : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift : ℤ)
    (hm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι shift (j + 1),
      ∑ t', cubeDelta X s t' ≫ cubeEdge e lo t' t = ∑ s', cubeEdge e lo s s' ≫ cubeDelta X s' t) :
    IsIso (cubeComplexHom he he lo so shift lo so' shift (cubeDelta X) hm) := by
  refine ⟨cubeComplexHom he he lo so' shift lo so shift (cubeDelta X) hm, ?_, ?_⟩
  · ext j : 1
    change cubeMatrix (cubeDelta X) so shift j so' shift j ≫
      cubeMatrix (cubeDelta X) so' shift j so shift j = 𝟙 _
    rw [cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _ fun _ h => h]
    exact cubeMatrix_cubeDelta X so shift j
  · ext j : 1
    change cubeMatrix (cubeDelta X) so' shift j so shift j ≫
      cubeMatrix (cubeDelta X) so shift j so' shift j = 𝟙 _
    rw [cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _ fun _ h => h]
    exact cubeMatrix_cubeDelta X so' shift j

/-- The identity of the bracket of a diagram whose cube of cobordisms commutes, as a homotopy
equivalence of degree `0` given by its entries: the identity from every smoothing to itself and
zero between different smoothings. -/
noncomputable def idEquiv {s : List Bool} (L : OrientedTangleDiagram s)
    (h : IsCommCube L.cubeFreeMap) : LocalEquiv L L where
  entry := cubeDelta fun a => Cob3l.of (L.smoothing a)
  comm := isChainMap_cubeDelta L
  degree a a' := by
    by_cases ha : a = a'
    · subst ha
      rw [cubeDelta_self, sub_self]
      exact Cob3l.id_mem_homogeneous _
    · rw [cubeDelta_of_ne _ ha]
      exact zero_mem _
  support a a' ha := cubeDelta_of_ne _ fun e => ha (by rw [e])
  isEquiv so so' := by
    refine (isIso_quotient_map_bracketMap_iff so so' _).2 ?_
    have h' : IsCommCube L.cubeEdgeMap := h.map_functor (Cob3l.quotient s.length)
    have e1 := bracket_obj_of_isCommCube L h' inferInstance so
    have e2 := bracket_obj_of_isCommCube L h' inferInstance so'
    have : IsIso (bracketHom L L so so' (cubeDelta fun a => Cob3l.of (L.smoothing a))) := by
      unfold bracketHom
      rw [dif_pos ⟨h, h, isChainMap_cubeDelta L⟩]
      have h1 := isIso_cubeComplexHom_cubeDelta h' inferInstance so so' L.numNegative
        (isChainMap_cubeDelta L)
      have h2 : IsIso (ObjectProperty.homMk
          (eqToHom e1 ≫ cubeComplexHom h' h' inferInstance so L.numNegative inferInstance so'
            L.numNegative _ (isChainMap_cubeDelta L) ≫ eqToHom e2.symm) :
            bracket L inferInstance so ⟶ bracket L inferInstance so') :=
        (ObjectProperty.isIso_hom_iff _).1
          (IsIso.comp_isIso' (eqToIso e1).isIso_hom
            (IsIso.comp_isIso' h1 (eqToIso e2.symm).isIso_hom))
      exact IsIso.comp_isIso' (eqToIso (toKob_obj_khovanovBracket_of_isCommCube L h _ so)).isIso_hom
        (IsIso.comp_isIso' h2
          (eqToIso (toKob_obj_khovanovBracket_of_isCommCube L h _ so').symm).isIso_hom)
    infer_instance

/-- The entries of the identity equivalence of a curl: the identity of each of its two
smoothings, and zero between the two. -/
theorem idEquiv_entry (b : Bool) (h : IsCommCube (kink b).cubeFreeMap) (a a' : (kink b).State) :
    (idEquiv (kink b) h).entry a a = 𝟙 _ ∧ (a ≠ a' → (idEquiv (kink b) h).entry a a' = 0) :=
  ⟨show cubeDelta (fun u => Cob3l.of ((kink b).smoothing u)) a a = 𝟙 _ from cubeDelta_self _ a,
    fun ha => show cubeDelta (fun u => Cob3l.of ((kink b).smoothing u)) a a' = 0 from
      cubeDelta_of_ne _ ha⟩

/-- A homotopy equivalence of degree `0` from the bracket of a strand to itself has an integer
multiple of the identity as its entry: a pairing has no other endomorphisms of degree `0`. -/
theorem localEquiv_strand (φ : LocalEquiv strand strand) (a : strand.State) :
    ∃ n : ℤ, φ.entry a a = n • 𝟙 _ := by
  have hE : IsEmpty (strand.smoothing a).Loop :=
    Fintype.card_eq_zero_iff.1
      ((by decide +kernel : ∀ a : strand.State, Fintype.card (strand.smoothing a).Loop = 0) a)
  have h := φ.degree a a
  rw [sub_self] at h
  exact Cob3l.exists_eq_zsmul_id_of_mem_homogeneous h

/-- The degrees of the entries of a homotopy equivalence of degree `0` from the bracket of a
curl to the bracket of the strand: from the smoothing of the curl in the state `a`, the entry
is of degree `1` or `2` for the positive curl and of degree `-2` or `-1` for the negative
one, the lower value for the `0`-smoothing. -/
theorem localEquiv_kink_degree (b : Bool) (φ : LocalEquiv (kink b) strand) (a : (kink b).State)
    (a' : strand.State) :
    φ.entry a a' ∈ Cob3l.homogeneous ((kink b).smoothing a) (strand.smoothing a')
      (cubeHeight a + if b then -2 else 1) := by
  have h := φ.degree a a'
  have e : ∀ (b : Bool) (a : (kink b).State) (a' : strand.State),
      LocalEquiv.grade (kink b) a - LocalEquiv.grade strand a' =
        cubeHeight a + if b then -2 else 1 := by
    decide
  rwa [e b a a'] at h

/-- A homotopy equivalence of degree `0` from the bracket of a curl to the bracket of the strand
has no entry from the smoothing of the curl that is not in the degree of the strand: the
`1`-smoothing of the positive curl and the `0`-smoothing of the negative one. -/
theorem localEquiv_kink_entry_eq_zero (b : Bool) (φ : LocalEquiv (kink b) strand)
    (a : (kink b).State) (a' : strand.State) (ha : ∀ c, a c = !b) : φ.entry a a' = 0 := by
  have e : ∀ (b : Bool) (a : (kink b).State) (a' : strand.State), (∀ c, a c = !b) →
      (cubeHeight a : ℤ) - (kink b).numNegative ≠ cubeHeight a' - strand.numNegative := by
    decide
  exact φ.support a a' (e b a a' ha)

/-- A morphism of formal complexes that is an isomorphism modulo homotopy is the map of a
homotopy equivalence of the underlying complexes. -/
theorem exists_homotopyEquiv_of_isIso_map {C : Type*} [Category C] [Preadditive C]
    [Limits.HasZeroObject C] {K K' : Kom C} (m : K ⟶ K')
    (h : IsIso ((KomH.quotient C).map m)) :
    ∃ E : HomotopyEquiv K.obj K'.obj, E.hom = m.hom := by
  have hq : ∀ {K L : Kom C} (f g : K ⟶ L),
      (KomH.quotient C).map f = (KomH.quotient C).map g ↔ Nonempty (Homotopy f.hom g.hom) :=
    fun f g => @CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic C)
      Kom.congruence_homotopic _ _ f g
  obtain ⟨i, hi₁, hi₂⟩ := h.out
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective
    (X := K') (Y := K) i
  have h₁ : (KomH.quotient C).map (m ≫ g) = (KomH.quotient C).map (𝟙 K) := by
    rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
    exact (congrArg ((KomH.quotient C).map m ≫ ·) hg).trans hi₁
  have h₂ : (KomH.quotient C).map (g ≫ m) = (KomH.quotient C).map (𝟙 K') := by
    rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
    exact (congrArg (· ≫ (KomH.quotient C).map m) hg).trans hi₂
  obtain ⟨H₁⟩ := (hq _ _).1 h₁
  obtain ⟨H₂⟩ := (hq _ _).1 h₂
  exact ⟨⟨m.hom, g.hom, H₁, H₂⟩, rfl⟩

/-- The same for a chain map between two complexes that are equal to the complexes underlying
two formal complexes. -/
theorem exists_homotopyEquiv_of_isIso_map_conj {C : Type*} [Category C] [Preadditive C]
    [Limits.HasZeroObject C] {K K' : Kom C} {X X' : CochainComplex C ℤ} (e : K.obj = X)
    (e' : K'.obj = X') (f : X ⟶ X')
    (h : IsIso ((KomH.quotient C).map
      (ObjectProperty.homMk (eqToHom e ≫ f ≫ eqToHom e'.symm) : K ⟶ K'))) :
    ∃ E : HomotopyEquiv X X', E.hom = f := by
  subst e e'
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_of_isIso_map _ h
  exact ⟨E, hE.trans (by simp)⟩

/-- The entries of a homotopy equivalence of degree `0` between the brackets of two diagrams
whose cubes of cobordisms commute make up a chain map between the formal complexes of the two
cubes, by the field `comm`, and this chain map is a homotopy equivalence in the usual sense: it
has an inverse up to chain homotopy. -/
theorem localEquiv_homotopyEquiv {s : List Bool} {L L' : OrientedTangleDiagram s}
    (φ : LocalEquiv L L') (h : IsCommCube L.cubeFreeMap) (h' : IsCommCube L'.cubeFreeMap)
    (so : LinearOrder L.State) (so' : LinearOrder L'.State) :
    ∃ E : HomotopyEquiv
        (cubeComplex L.cubeEdgeMap (h.map_functor (Cob3l.quotient s.length)) inferInstance so
          L.numNegative)
        (cubeComplex L'.cubeEdgeMap (h'.map_functor (Cob3l.quotient s.length)) inferInstance so'
          L'.numNegative),
      E.hom = cubeComplexHom (h.map_functor (Cob3l.quotient s.length))
        (h'.map_functor (Cob3l.quotient s.length)) inferInstance so L.numNegative inferInstance
        so' L'.numNegative φ.entry φ.comm := by
  have hiso := φ.isIso_bracketHom so so'
  unfold bracketHom at hiso
  rw [dif_pos ⟨h, h', φ.comm⟩, Functor.map_comp, Functor.map_comp] at hiso
  have h1 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance hiso
  have h2 := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h1
  exact exists_homotopyEquiv_of_isIso_map_conj
    (bracket_obj_of_isCommCube L (h.map_functor (Cob3l.quotient s.length)) inferInstance so)
    (bracket_obj_of_isCommCube L' (h'.map_functor (Cob3l.quotient s.length)) inferInstance so')
    _ h2

/-! ### The local steps -/

section LocalSteps

/-- A sphere: the disk of the birth of a circle followed by the disk of its death is zero,
whatever the directions of the circle that is born and of the circle that dies. -/
theorem entry_birth_comp_entry_death (b : Bool) (a a'' : empty.State)
    (a' : (circle b).State) :
    (LocalStep.birth b).entry a a' ≫ (LocalStep.death b).entry a' a'' = 0 := by
  obtain rfl := state_eq_of_crossingless rfl a fun c => c.elim0
  obtain rfl := state_eq_of_crossingless rfl a' fun c => c.elim0
  obtain rfl := state_eq_of_crossingless rfl a'' fun c => c.elim0
  change Cob3l.homMk _ ≫ Cob3l.homMk _ = 0
  rw [Cob3l.homMk_comp]
  exact Cob3l.homMk_eq_zero_of_sphere _ (by cases b <;> decide +kernel)

/-- The degrees of the entries of the interactions that are no Reidemeister moves: the disks of
a birth and of a death are of degree `1`, and a saddle is of degree `-1`. -/
theorem entry_mem_homogeneous (b c : Bool) (a : empty.State) (a' : (circle b).State)
    (s : (flat c).State) (s' : (turnback c).State) :
    (LocalStep.birth b).entry a a' ∈ Cob3l.homogeneous _ _ 1 ∧
    (LocalStep.death b).entry a' a ∈ Cob3l.homogeneous _ _ 1 ∧
    (LocalStep.saddle c).entry s s' ∈ Cob3l.homogeneous _ _ (-1) := by
  obtain rfl := state_eq_of_crossingless rfl a fun c => c.elim0
  obtain rfl := state_eq_of_crossingless rfl a' fun c => c.elim0
  obtain rfl := state_eq_of_crossingless rfl s fun c => c.elim0
  obtain rfl := state_eq_of_crossingless rfl s' fun c => c.elim0
  refine ⟨?_, ?_, ?_⟩
  · have h := Cob3l.homMk_mem_homogeneous (Cobordism.ofLabel
      (O := empty.smoothing fun c => c.elim0) (O' := (circle b).smoothing fun c => c.elim0)
      (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
    rwa [show (Cobordism.ofLabel
      (O := empty.smoothing fun c => c.elim0) (O' := (circle b).smoothing fun c => c.elim0)
      (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = 1 by cases b <;> decide +kernel] at h
  · have h := Cob3l.homMk_mem_homogeneous (Cobordism.ofLabel
      (O := (circle b).smoothing fun c => c.elim0) (O' := empty.smoothing fun c => c.elim0)
      (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
    rwa [show (Cobordism.ofLabel
      (O := (circle b).smoothing fun c => c.elim0) (O' := empty.smoothing fun c => c.elim0)
      (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = 1 by cases b <;> decide +kernel] at h
  · have h := Cob3l.homMk_mem_homogeneous (Cobordism.ofLabel
      (O := (flat c).smoothing fun c => c.elim0) (O' := (turnback c).smoothing fun c => c.elim0)
      (fun _ => ()) (fun _ => rfl) (fun _ => rfl))
    rwa [show (Cobordism.ofLabel
      (O := (flat c).smoothing fun c => c.elim0) (O' := (turnback c).smoothing fun c => c.elim0)
      (fun _ => ()) (fun _ => rfl) (fun _ => rfl)).degree = -1 by cases c <;> decide +kernel] at h

/-- **The chain maps of the Reidemeister moves are homotopy equivalences.**  The entries of each
of the six Reidemeister steps, in either direction, are the entries of a homotopy equivalence of
degree `0` between the brackets of its two sides. -/
theorem exists_localEquiv_entry_eq (b a c : Bool) (h : Equiv.Perm (Fin 3)) :
    (∃ E : LocalEquiv _ _, E.entry = (LocalStep.r1 b a).entry) ∧
    (∃ E : LocalEquiv _ _, E.entry = (LocalStep.r1Inv b a).entry) ∧
    (∃ E : LocalEquiv _ _, E.entry = (LocalStep.r2 a c).entry) ∧
    (∃ E : LocalEquiv _ _, E.entry = (LocalStep.r2Inv a c).entry) ∧
    (∃ E : LocalEquiv _ _, E.entry = (LocalStep.r3 h a b c).entry) ∧
      ∃ E : LocalEquiv _ _, E.entry = (LocalStep.r3Inv h a b c).entry :=
  ⟨LocalStep.exists_localEquiv_r1 b a, LocalStep.exists_localEquiv_r1Inv b a,
    LocalStep.exists_localEquiv_r2 a c, LocalStep.exists_localEquiv_r2Inv a c,
    LocalStep.exists_localEquiv_r3 h a b c, LocalStep.exists_localEquiv_r3Inv h a b c⟩

/-- An elementary string interaction has entries of degree `0`: every entry, from the smoothing
in a state `t` to the smoothing in a state `u`, is a combination of cobordisms of one degree,
the difference of the degree shifts of the two smoothings. -/
def IsOfDegreeZero {s : List Bool} {L L' : OrientedTangleDiagram s} (σ : LocalStep L L') :
    Prop :=
  ∀ (t : L.State) (u : L'.State), σ.entry t u ∈
    Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u)

/-- **The chain maps of the Reidemeister moves are of degree `0`**: so are the entries of each
of the six Reidemeister steps, for both curls, all heights of the three strands of the third
move and all directions of the strands. -/
theorem isOfDegreeZero_reidemeister (b a c : Bool) (h : Equiv.Perm (Fin 3)) :
    IsOfDegreeZero (LocalStep.r1 b a) ∧ IsOfDegreeZero (LocalStep.r1Inv b a) ∧
    IsOfDegreeZero (LocalStep.r2 a c) ∧ IsOfDegreeZero (LocalStep.r2Inv a c) ∧
    IsOfDegreeZero (LocalStep.r3 h a b c) ∧ IsOfDegreeZero (LocalStep.r3Inv h a b c) := by
  obtain ⟨⟨E₁, h₁⟩, ⟨E₂, h₂⟩, ⟨E₃, h₃⟩, ⟨E₄, h₄⟩, ⟨E₅, h₅⟩, E₆, h₆⟩ :=
    exists_localEquiv_entry_eq b a c h
  exact ⟨fun t u => h₁ ▸ E₁.degree t u, fun t u => h₂ ▸ E₂.degree t u,
    fun t u => h₃ ▸ E₃.degree t u, fun t u => h₄ ▸ E₄.degree t u,
    fun t u => h₅ ▸ E₅.degree t u, fun t u => h₆ ▸ E₆.degree t u⟩

/-- The birth of a circle is not of degree `0`: its entry is a disk, which is of degree `1`
and which Khovanov's topological field theory does not send to zero. -/
theorem not_isOfDegreeZero_birth (b : Bool) : ¬ IsOfDegreeZero (LocalStep.birth b) := by
  intro h
  have h1 := h (fun c => c.elim0) (fun c => c.elim0)
  have e : LocalEquiv.grade empty (fun c => c.elim0) -
      LocalEquiv.grade (circle b) (fun c => c.elim0) = 0 := by cases b <;> decide
  rw [e] at h1
  have h2 := Cob3l.stateDegree_eq_of_khovanovCoeff_ne_zero h1 (S := ∅) (S' := ∅)
    (by
      change Cob3l.khovanovCoeff (Cob3l.homMk _) _ _ ≠ 0
      rw [Cob3l.khovanovCoeff_homMk]
      cases b <;> decide +kernel)
  revert h2
  cases b <;> decide +kernel

/-- **The first Reidemeister move on the curl of the source's figure**, whose `0`-smoothing has
the circle (the morphisms `G⁰` and `F⁰` of Figure 5): the entry of the step that removes the
curl, from the smoothing with the circle, is the curtain with a disk that caps the circle off,
and the entry of the step that creates the curl, to the smoothing with the circle, is the
curtain beside a punctured torus bounded by the circle, minus the curtain joined to the
circle. -/
theorem entry_r1_false (a : Bool) (t : (OrientedTangleDiagram.strand a).State) :
    (LocalStep.r1 false a).entry ![false] t = Cob3l.homMk (Cobordism.disks _ _) ∧
      (LocalStep.r1Inv false a).entry t ![false] = Cob3l.handleSubTube _ _ := by
  constructor
  · change kinkEntry false ![false] t = _
    unfold kinkEntry
    rw [if_pos rfl]
    rfl
  · change kinkEntryInv false t ![false] = _
    unfold kinkEntryInv
    rw [if_pos rfl]
    rfl

/-- **`G F = I` for the first Reidemeister move**: the entries of the step that creates a curl,
followed by those of the step that removes it, add up to the identity of the strand, for both
curls and both directions of the strand. -/
theorem sum_entry_r1Inv_comp_entry_r1 (b a : Bool)
    (t : (OrientedTangleDiagram.strand a).State) :
    ∑ s, (LocalStep.r1Inv b a).entry t s ≫ (LocalStep.r1 b a).entry s t = 𝟙 _ := by
  refine (Finset.sum_eq_single (![b] : Fin 1 → Bool) (fun s _ hs => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans
    (ReidemeisterEntrySanity.kinkEntryInv_comp_kinkEntry b t)
  exact (congrArg (· ≫ _) (ReidemeisterEntrySanity.kinkEntryInv_of_ne b t s hs)).trans
    Limits.zero_comp

/-- **`G F = I` for the second Reidemeister move**: the entries of the step that passes one
strand over the other, followed by those of the step that separates them, add up to the
identity of the two parallel strands, for all directions of the strands. -/
theorem sum_entry_r2Inv_comp_entry_r2 (a c : Bool)
    (t : (OrientedTangleDiagram.parallel a c).State) :
    ∑ s, (LocalStep.r2Inv a c).entry t s ≫ (LocalStep.r2 a c).entry s t = 𝟙 _ :=
  ReidemeisterEntrySanity.sum_bigonEntryInv_comp_bigonEntry t

/-- **The third Reidemeister move at the smoothing `111`**, for three strands at the heights
`0`, `1`, `2` and all their directions: the smoothings `111` of the two triangles are the same
picture, and the entry of the step between them is minus the product cobordism. -/
theorem entry_r3_top (a b c : Bool) :
    (LocalStep.r3 1 a b c).entry ![true, true, true] ![true, true, true] =
      -Cob3l.homMk (Cobordism.disks _ _) :=
  ReidemeisterEntrySanity.triangleEntry_one_top

/-- **The first Reidemeister move and its inverse are inverse to each other up to homotopy**,
in the small disk: the chain map of the step that removes a curl, followed by the chain map of
the step that creates it, is the identity of the bracket of the curl modulo homotopy, and the
other composite is the identity of the bracket of the strand, for all orders of the states. -/
theorem quotient_map_bracketHom_r1_comp_r1Inv (b a : Bool)
    (so : LinearOrder (OrientedTangleDiagram.kink b a).State)
    (so' : LinearOrder (OrientedTangleDiagram.strand a).State) :
    (KomH.quotient (Mat_ (Cob3l 2))).map (bracketHom _ _ so so' (LocalStep.r1 b a).entry) ≫
        (KomH.quotient (Mat_ (Cob3l 2))).map
          (bracketHom _ _ so' so (LocalStep.r1Inv b a).entry) = 𝟙 _ ∧
      (KomH.quotient (Mat_ (Cob3l 2))).map (bracketHom _ _ so' so (LocalStep.r1Inv b a).entry) ≫
        (KomH.quotient (Mat_ (Cob3l 2))).map
          (bracketHom _ _ so so' (LocalStep.r1 b a).entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r1 b a
  rw [← hE, ← hE']
  exact ⟨E.quotient_map_bracketHom_comp so so', E.symm.quotient_map_bracketHom_comp so' so⟩

/-- **The second Reidemeister move and its inverse are inverse to each other up to homotopy**,
in the small disk: the two composites of the chain maps of the two steps are the identities of
the brackets of the bigon and of the parallel strands modulo homotopy, for all orders of the
states. -/
theorem quotient_map_bracketHom_r2_comp_r2Inv (a c : Bool)
    (so : LinearOrder (OrientedTangleDiagram.bigon a c).State)
    (so' : LinearOrder (OrientedTangleDiagram.parallel a c).State) :
    (KomH.quotient (Mat_ (Cob3l 4))).map (bracketHom _ _ so so' (LocalStep.r2 a c).entry) ≫
        (KomH.quotient (Mat_ (Cob3l 4))).map
          (bracketHom _ _ so' so (LocalStep.r2Inv a c).entry) = 𝟙 _ ∧
      (KomH.quotient (Mat_ (Cob3l 4))).map (bracketHom _ _ so' so (LocalStep.r2Inv a c).entry) ≫
        (KomH.quotient (Mat_ (Cob3l 4))).map
          (bracketHom _ _ so so' (LocalStep.r2 a c).entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r2 a c
  rw [← hE, ← hE']
  exact ⟨E.quotient_map_bracketHom_comp so so', E.symm.quotient_map_bracketHom_comp so' so⟩

/-- **The third Reidemeister move and its inverse are inverse to each other up to homotopy**,
in the small disk: the two composites of the chain maps of the two steps are the identities of
the brackets of the two triangles modulo homotopy, for all heights of the three strands, all
their directions and all orders of the states. -/
theorem quotient_map_bracketHom_r3_comp_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (so : LinearOrder (OrientedTangleDiagram.triangle h a b c).State)
    (so' : LinearOrder (OrientedTangleDiagram.triangle' h a b c).State) :
    (KomH.quotient (Mat_ (Cob3l 6))).map (bracketHom _ _ so so' (LocalStep.r3 h a b c).entry) ≫
        (KomH.quotient (Mat_ (Cob3l 6))).map
          (bracketHom _ _ so' so (LocalStep.r3Inv h a b c).entry) = 𝟙 _ ∧
      (KomH.quotient (Mat_ (Cob3l 6))).map
          (bracketHom _ _ so' so (LocalStep.r3Inv h a b c).entry) ≫
        (KomH.quotient (Mat_ (Cob3l 6))).map
          (bracketHom _ _ so so' (LocalStep.r3 h a b c).entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r3 h a b c
  rw [← hE, ← hE']
  exact ⟨E.quotient_map_bracketHom_comp so so', E.symm.quotient_map_bracketHom_comp so' so⟩

/-- The entries of every elementary string interaction commute with the differentials of the
brackets of its two sides. -/
theorem isChainMap_entry_localStep {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') : IsChainMap L L' σ.entry :=
  σ.isChainMap_entry

/-- The brackets of the empty diagram and of a circle are not homotopy equivalent, as Khovanov's
field theory makes of them complexes whose homology is of rank `1` and of rank `2`: the disk of
a birth is the entry of no homotopy equivalence. -/
theorem isEmpty_localEquiv_circles (b : Bool) : IsEmpty (LocalEquiv empty (circle b)) := by
  refine ⟨fun φ => ?_⟩
  let so : LinearOrder empty.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so' : LinearOrder (circle b).State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hiso := φ.isIso_bracketHom so so'
  have h0 : IsCommCube empty.cubeFreeMap :=
    TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one _ (Nat.zero_le 1)
  have h1 : IsCommCube (circle b).cubeFreeMap :=
    TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one _ (Nat.zero_le 1)
  have e := (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).mapIso
    (asIso ((KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom _ _ so so' φ.entry)))
  rw [toKob_obj_khovanovBracket_of_isCommCube _ h0,
    toKob_obj_khovanovBracket_of_isCommCube _ h1] at e
  obtain ⟨-, ⟨e0⟩⟩ := KhovanovHomologySanity.diagramHomology_of_crossingless empty rfl
    inferInstance so
  obtain ⟨-, ⟨e1⟩⟩ := KhovanovHomologySanity.diagramHomology_of_crossingless (circle b) rfl
    inferInstance so'
  have h := (e0.symm ≪≫ e ≪≫ e1).toLinearEquiv.finrank_eq
  have h2 : ∀ n : ℕ, Module.finrank ℤ (Finset (Fin n) → ℤ) = 2 ^ n := fun n => by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin]
  exact absurd ((h2 0).symm.trans (h.trans (h2 1))) (by decide)

end LocalSteps

/-! ### The Reidemeister moves -/

section Retract

variable {s : List Bool} {L P : OrientedTangleDiagram s} [IsEmpty P.Crossing]

/-- The retraction of the bracket of a diagram `L` onto the bracket of a diagram `P` without
crossings, by the morphisms of the invariance proof, is a homotopy equivalence of degree `0`. -/
noncomputable def retractEquiv (D : LocalRetract L P) : LocalEquiv L P :=
  equivOfEntries D.toEntry D.isChainMap_toEntry D.toEntry_mem_homogeneous
    D.isIso_quotient_map_bracketHom_toEntry

/-- The inclusion of the bracket of a diagram `P` without crossings into the bracket of a
diagram `L` that retracts onto it, by the morphisms of the invariance proof, is a homotopy
equivalence of degree `0`. -/
noncomputable def inclusionEquiv (D : LocalRetract L P) : LocalEquiv P L :=
  equivOfEntries D.fromEntry D.isChainMap_fromEntry D.fromEntry_mem_homogeneous
    D.isIso_quotient_map_bracketHom_fromEntry

end Retract

/-- **The first Reidemeister move.**  The brackets of an oriented strand with a curl and of the
strand are related by homotopy equivalences of degree `0`, in both directions: the retraction
and the inclusion of the invariance proof. -/
theorem nonempty_localEquiv_kink {a c : Bool} (b : Bool) (L L' : OrientedTangleDiagram [a, c])
    (hL : L.toTangleDiagram = TangleDiagram.kink b)
    (hL' : L'.toTangleDiagram = TangleDiagram.strand) :
    Nonempty (LocalEquiv L L') ∧ Nonempty (LocalEquiv L' L) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D⟩ := nonempty_localRetract_kink b L L' hL hL'
  exact ⟨⟨retractEquiv D⟩, ⟨inclusionEquiv D⟩⟩

/-- **The second Reidemeister move.**  The brackets of two oriented strands of which one passes
over the other and back, and of the two strands apart, are related by homotopy equivalences of
degree `0`, in both directions. -/
theorem nonempty_localEquiv_bigon {a b c d : Bool} (L L' : OrientedTangleDiagram [a, b, c, d])
    (hL : L.toTangleDiagram = TangleDiagram.bigon)
    (hL' : L'.toTangleDiagram = TangleDiagram.parallel) :
    Nonempty (LocalEquiv L L') ∧ Nonempty (LocalEquiv L' L) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D⟩ := nonempty_localRetract_bigon L L' hL hL'
  exact ⟨⟨retractEquiv D⟩, ⟨inclusionEquiv D⟩⟩

/-- **The third Reidemeister move.**  The brackets of three oriented strands around a
triangle, before and after one of them is moved across the crossing of the other two, are
related by homotopy equivalences of degree `0`, in both directions, for all heights of the
three strands. -/
theorem nonempty_localEquiv_triangle {a b c d e f : Bool} (p : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f])
    (hL : L.toTangleDiagram = TangleDiagram.triangle p)
    (hL' : L'.toTangleDiagram = TangleDiagram.triangle' p) :
    Nonempty (LocalEquiv L L') ∧ Nonempty (LocalEquiv L' L) := by
  obtain ⟨⟨m, hc, hd, hi⟩, ⟨m', hc', hd', hi'⟩⟩ := exists_entries_triangle p L L' hL hL'
  exact ⟨⟨equivOfEntries m hc hd hi⟩, ⟨equivOfEntries m' hc' hd' hi'⟩⟩

/-- Two homotopy equivalences of degree `0` between the brackets of two diagrams in a small
disk agree up to sign and up to homotopy, for all orders of the states. -/
def AgreeUpToSign {s : List Bool} {L L' : OrientedTangleDiagram s} (φ ψ : LocalEquiv L L') :
    Prop :=
  ∀ (so : LinearOrder L.State) (so' : LinearOrder L'.State),
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L' so so' φ.entry) =
        (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L' so so' ψ.entry) ∨
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L' so so' φ.entry) =
        -(KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L' so so' ψ.entry)

/-- **The first Reidemeister move, up to sign.**  Two homotopy equivalences of degree `0` from
the bracket of an oriented strand with a curl to the bracket of the strand agree up to sign
and up to homotopy; so do two such equivalences in the other direction. -/
theorem agreeUpToSign_kink {a c : Bool} (b : Bool) {L L' : OrientedTangleDiagram [a, c]}
    (hL : L.toTangleDiagram = TangleDiagram.kink b)
    (hL' : L'.toTangleDiagram = TangleDiagram.strand) :
    (∀ φ ψ : LocalEquiv L L', AgreeUpToSign φ ψ) ∧ ∀ φ ψ : LocalEquiv L' L, AgreeUpToSign φ ψ :=
  ⟨fun φ ψ so so' => map_bracketHom_eq_or_eq_neg_of_kink b hL hL' so so' φ.comm φ.degree
      (φ.isIso_bracketHom so so') ψ.comm ψ.degree (ψ.isIso_bracketHom so so'),
    fun φ ψ so' so => map_bracketHom_eq_or_eq_neg_of_kink' b hL hL' so so' φ.comm φ.degree
      (φ.isIso_bracketHom so' so) ψ.comm ψ.degree (ψ.isIso_bracketHom so' so)⟩

/-- **The second Reidemeister move, up to sign.**  Two homotopy equivalences of degree `0`
from the bracket of two oriented strands of which one passes over the other and back to the
bracket of the two strands apart agree up to sign and up to homotopy; so do two such
equivalences in the other direction. -/
theorem agreeUpToSign_bigon {a b c d : Bool} {L L' : OrientedTangleDiagram [a, b, c, d]}
    (hL : L.toTangleDiagram = TangleDiagram.bigon)
    (hL' : L'.toTangleDiagram = TangleDiagram.parallel) :
    (∀ φ ψ : LocalEquiv L L', AgreeUpToSign φ ψ) ∧ ∀ φ ψ : LocalEquiv L' L, AgreeUpToSign φ ψ :=
  ⟨fun φ ψ so so' => map_bracketHom_eq_or_eq_neg_of_bigon hL hL' so so' φ.comm φ.degree
      (φ.isIso_bracketHom so so') ψ.comm ψ.degree (ψ.isIso_bracketHom so so'),
    fun φ ψ so' so => map_bracketHom_eq_or_eq_neg_of_bigon' hL hL' so so' φ.comm φ.degree
      (φ.isIso_bracketHom so' so) ψ.comm ψ.degree (ψ.isIso_bracketHom so' so)⟩

/-- **The third Reidemeister move, up to sign.**  Two homotopy equivalences of degree `0`
from the bracket of three oriented strands around a triangle to the bracket of the three
strands after one of them is moved across the crossing of the other two agree up to sign and
up to homotopy, for all heights of the three strands; so do two such equivalences in the
other direction. -/
theorem agreeUpToSign_triangle {a b c d e f : Bool} (p : Equiv.Perm (Fin 3))
    {L L' : OrientedTangleDiagram [a, b, c, d, e, f]}
    (hL : L.toTangleDiagram = TangleDiagram.triangle p)
    (hL' : L'.toTangleDiagram = TangleDiagram.triangle' p) :
    (∀ φ ψ : LocalEquiv L L', AgreeUpToSign φ ψ) ∧ ∀ φ ψ : LocalEquiv L' L, AgreeUpToSign φ ψ :=
  ⟨fun φ ψ so so' => map_bracketHom_eq_or_eq_neg_of_triangle p hL hL' so so' φ.degree
      (φ.isIso_bracketHom so so') ψ.degree (ψ.isIso_bracketHom so so'),
    fun φ ψ so' so => map_bracketHom_eq_or_eq_neg_of_triangle' p hL hL' so so' φ.degree
      (φ.isIso_bracketHom so' so) ψ.degree (ψ.isIso_bracketHom so' so)⟩

/-- A homotopy equivalence of degree `0` between the bracket of three oriented strands around
a triangle and the bracket of a diagram in the same disk, in either direction, has a nonzero
entry: the bracket of the triangle is not contractible. -/
theorem localEquiv_triangle_entry_ne_zero {a b c d e f : Bool} (p : Equiv.Perm (Fin 3))
    {L L' : OrientedTangleDiagram [a, b, c, d, e, f]}
    (hL : L.toTangleDiagram = TangleDiagram.triangle p) :
    (∀ φ : LocalEquiv L L', ∃ t u, φ.entry t u ≠ 0) ∧
      ∀ φ : LocalEquiv L' L, ∃ t u, φ.entry t u ≠ 0 := by
  let so : LinearOrder L.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so' : LinearOrder L'.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact ⟨fun φ => exists_entry_ne_zero_of_triangle p hL so so' (φ.isIso_bracketHom so so'),
    fun φ => exists_entry_ne_zero_of_triangle' p hL so so' (φ.isIso_bracketHom so' so)⟩

section Kink

variable {a c : Bool} (b : Bool) {L L' : OrientedTangleDiagram [a, c]}
  (hL : L.toTangleDiagram = TangleDiagram.kink b)
  (hL' : L'.toTangleDiagram = TangleDiagram.strand)

include hL hL'

end Kink

section Bigon

variable {a b c d : Bool} {L L' : OrientedTangleDiagram [a, b, c, d]}
  (hL : L.toTangleDiagram = TangleDiagram.bigon)
  (hL' : L'.toTangleDiagram = TangleDiagram.parallel)

include hL hL'

end Bigon

section Triangle

variable {a b c d e f : Bool} (p : Equiv.Perm (Fin 3))
  {L L' : OrientedTangleDiagram [a, b, c, d, e, f]}
  (hL : L.toTangleDiagram = TangleDiagram.triangle p)
  (hL' : L'.toTangleDiagram = TangleDiagram.triangle' p)

include hL hL'

end Triangle

/-! ### Product cobordisms of matchings -/

/-- A relation matches the elements of two types one to one: every element of the first type is
related to exactly one element of the second type, and every element of the second type to
exactly one element of the first. -/
def IsMatching {α β : Type} (R : α → β → Prop) : Prop :=
  (∀ l, ∃ l', R l l' ∧ ∀ y, R l y → y = l') ∧ ∀ l', ∃ l, R l l' ∧ ∀ y, R y l' → y = l

instance {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (R : α → β → Prop)
    [∀ l l', Decidable (R l l')] : Decidable (IsMatching R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A relation between two types that matches their elements one to one is the graph of a
bijection. -/
theorem exists_equiv_of_matching {α β : Type} {R : α → β → Prop} (h : IsMatching R) :
    ∃ f : α ≃ β, ∀ l l', R l l' ↔ f l = l' := by
  obtain ⟨h, h'⟩ := h
  choose f hf hf' using h
  choose g hg hg' using h'
  refine ⟨⟨f, g, fun l => (hg' (f l) l (hf l)).symm, fun l' => (hf' (g l') l' (hg l')).symm⟩,
    fun l l' => ⟨fun hR => (hf' l l' hR).symm, ?_⟩⟩
  rintro rfl
  exact hf l

/-- The product cobordism of a one-to-one matching of the loops of two smoothings without
boundary points is the product cobordism to the copy with renamed loops. -/
theorem ofRel_eq_ofIso {O O' : Smoothing 0} (R : O.Loop → O'.Loop → Prop) (f : O.Loop ≃ O'.Loop)
    (h : ∀ l l', R l l' ↔ f l = l') :
    Cobordism.ofRel R = Cobordism.ofIso ⟨fun q => q.elim0, f⟩ := by
  let u : Port O O' → O.Loop := Sum.elim (fun q => q.elim0) (Sum.elim id f.symm)
  have key : ∀ x y, (Cobordism.ofRel R).rel.r x y ↔ u x = u y := by
    intro x y
    constructor
    · intro hxy
      induction hxy with
      | rel x y hxy =>
        obtain ⟨l, l', rfl, rfl, hR⟩ := hxy
        exact (f.symm_apply_eq.2 ((h l l').1 hR).symm).symm
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · rcases x with q | l | l'
      · exact q.elim0
      · rcases y with q | m | m'
        · exact q.elim0
        · intro hxy
          obtain rfl : l = m := hxy
          exact Relation.EqvGen.refl _
        · intro hxy
          have hxy' : l = f.symm m' := hxy
          exact Relation.EqvGen.rel _ _ ⟨l, m', rfl, rfl, (h l m').2 (f.eq_symm_apply.1 hxy')⟩
      · rcases y with q | m | m'
        · exact q.elim0
        · intro hxy
          have hxy' : f.symm l' = m := hxy
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
            ⟨m, l', rfl, rfl, (h m l').2 (f.symm_apply_eq.1 hxy').symm⟩)
        · intro hxy
          obtain rfl : l' = m' := f.symm.injective hxy
          exact Relation.EqvGen.refl _
  refine Cobordism.ext' (fun x y => (key x y).trans ?_) (fun _ => rfl) rfl
  rcases x with q | l | l'
  · exact q.elim0
  all_goals
    rcases y with q | m | m'
    · exact q.elim0
    all_goals
      exact ⟨fun hxy => congrArg (fun z => (Sum.inr (Sum.inl z) : Port O O)) hxy,
        fun hxy => Sum.inl_injective (Sum.inr_injective hxy)⟩

/-- A connected cobordism of genus `g` with further closed components, read between renamed
smoothings, is the connected cobordism of genus `g` with these closed components. -/
theorem whole_transport {O₁ O₂ O₁' O₂' : Smoothing 0} (a : O₁.Iso O₁') (b : O₂.Iso O₂') (g : ℕ)
    (c : Multiset ℕ) :
    ((whole O₁ O₂ g).withClosed c).transport a b = (whole O₁' O₂' g).withClosed c :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl

/-- The product cobordism to a renamed copy before a connected cobordism gives the connected
cobordism of the same genus. -/
theorem ofIso_comp_whole {O₁ O₁' O₂ : Smoothing 0} (a : O₁.Iso O₁') (g : ℕ) (c : Multiset ℕ) :
    Cob3l.homMk (Cobordism.ofIso a) ≫ Cob3l.homMk ((whole O₁' O₂ g).withClosed c) =
      Cob3l.homMk ((whole O₁ O₂ g).withClosed c) := by
  rw [Cob3l.homMk_comp, Cobordism.ofIso_comp, whole_transport]

/-- The product cobordism to a renamed copy after a connected cobordism gives the connected
cobordism of the same genus. -/
theorem whole_comp_ofIso {O₁ O₂ O₂' : Smoothing 0} (b : O₂.Iso O₂') (g : ℕ) (c : Multiset ℕ) :
    Cob3l.homMk ((whole O₁ O₂ g).withClosed c) ≫ Cob3l.homMk (Cobordism.ofIso b) =
      Cob3l.homMk ((whole O₁ O₂' g).withClosed c) := by
  rw [Cob3l.homMk_comp, Cobordism.comp_ofIso, whole_transport]

/-- Product cobordisms of one-to-one matchings before and after a connected cobordism of genus
`g` give the connected cobordism of genus `g`. -/
theorem ofRel_comp_whole_comp_ofRel {O₁ O₂ O₃ O₄ : Smoothing 0} {R : O₁.Loop → O₂.Loop → Prop}
    {R' : O₄.Loop → O₃.Loop → Prop} (hR : IsMatching R) (hR' : IsMatching R') (g : ℕ) :
    Cob3l.homMk (Cobordism.ofRel R) ≫ Cob3l.homMk (whole O₂ O₃ g) ≫
        Cob3l.homMk (Cobordism.ofRel fun y x => R' x y) = Cob3l.homMk (whole O₁ O₄ g) := by
  obtain ⟨f, hf⟩ := exists_equiv_of_matching hR
  obtain ⟨f', hf'⟩ := exists_equiv_of_matching hR'
  rw [ofRel_eq_ofIso R f hf, ofRel_eq_ofIso (fun y x => R' x y) f'.symm
      (fun l l' => (hf' l' l).trans
        ⟨fun h => f'.symm_apply_eq.2 h.symm, fun h => (f'.symm_apply_eq.1 h).symm⟩)]
  exact (congrArg (_ ≫ ·) (whole_comp_ofIso _ g 0)).trans (ofIso_comp_whole _ g 0)

/-- The families of morphisms from the smoothings of a diagram to the smoothings of another,
one for every pair of states. -/
abbrev Entries {s₀ : List Bool} (L L' : OrientedTangleDiagram s₀) : Type :=
  ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')

/-! ### The entries of the steps -/

/-- The closed curves of a smoothing of a diagram without ends and without crossings are its
closed arcs. -/
theorem exists_eq_inl {T : TangleDiagram 0} (h : T.numCrossings = 0) (s : T.State)
    (l : (T.smoothing s).Loop) : ∃ n : Fin T.arcs.loops, l = Sum.inl n := by
  rcases l with n | u | γ
  · exact ⟨n, rfl⟩
  · exact (Fin.cast h u.1).elim0
  · obtain ⟨c, -⟩ := γ
    induction c using Quotient.inductionOn with
    | h z =>
      rcases z with (q | y) | y
      · exact q.elim0
      · exact (Fin.cast h y.1).elim0
      · exact (Fin.cast h y.1).elim0

section Relabel

variable {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)

/-- Between codes without crossings, a relabelling matches the closed curves one to one: the
closed arc `n` with the closed arc `π n`. -/
theorem relabelCurve_isMatching (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (a : X.State) (a' : Y.State) : IsMatching (RelabelCurve e r π a a') := by
  constructor
  · intro l
    obtain ⟨n, rfl⟩ := exists_eq_inl hX a l
    refine ⟨Sum.inl (π n), rfl, fun y hy => ?_⟩
    obtain ⟨n', rfl⟩ := exists_eq_inl hY a' y
    exact congrArg Sum.inl (Eq.symm hy)
  · intro l'
    obtain ⟨n', rfl⟩ := exists_eq_inl hY a' l'
    refine ⟨Sum.inl (π.symm n'), π.apply_symm_apply n', fun y hy => ?_⟩
    obtain ⟨n, rfl⟩ := exists_eq_inl hX a y
    exact congrArg Sum.inl (π.eq_symm_apply.2 hy)

/-- The entry of a relabelling between codes without crossings is the product cobordism to the
smoothing with renamed closed curves, the closed arc `n` being renamed to the closed arc
`π n`. -/
theorem relabelEntry_of_crossingless (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (a : X.State) (a' : Y.State) :
    ∃ b : (X.smoothing a).Iso (Y.smoothing a'),
      relabelEntry e r π a a' = Cob3l.homMk (Cobordism.ofIso b) ∧
        ∀ n, b.loop (Sum.inl n) = Sum.inl (π n) := by
  obtain ⟨f, hf⟩ := exists_equiv_of_matching (relabelCurve_isMatching e r π hX hY a a')
  refine ⟨⟨fun q => q.elim0, f⟩, ?_, fun n => (hf (Sum.inl n) (Sum.inl (π n))).1 rfl⟩
  have hE : IsEmpty (Fin X.numCrossings × Fin X.numCrossings) :=
    ⟨fun p => (Fin.cast hX p.1).elim0⟩
  unfold relabelEntry
  rw [if_pos fun c => (Fin.cast hX c).elim0, ofRel_eq_ofIso _ f hf]
  unfold cubeInvSign cubeInv
  rw [Set.eq_empty_of_isEmpty {p : Fin X.numCrossings × Fin X.numCrossings | _},
    Set.ncard_empty, pow_zero, one_smul]

end Relabel

/-- The entry of a relabelling step between two records without crossings is the product
cobordism whose cylinders join the closed curve `n` to the closed curve `π n`. -/
theorem entry_relabel_of_crossingless {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π)
    (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0) (a : X.State) (a' : Y.State) :
    ∃ b : (X.smoothing a).Iso (Y.smoothing a'),
      MovieStep.entry (.relabel e r π h) a a' = Cob3l.homMk (Cobordism.ofIso b) ∧
        ∀ n, b.loop (Sum.inl n) = Sum.inl (π n) :=
  relabelEntry_of_crossingless e r π hX hY a a'

/-! ### Brackets of diagrams without crossings -/

/-- The quotient functor onto the formal complexes modulo homotopy is additive. -/
instance quotient_additive (C : Type*) [Category C] [Preadditive C] [Limits.HasZeroObject C] :
    (KomH.quotient C).Additive where
  map_add := rfl

section Crossingless

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

/-- Between diagrams without crossings all entries commute with the differentials, which are
zero. -/
theorem isChainMap_of_crossingless (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (m : Entries X Y) : IsChainMap X Y m :=
  cubeEdge_comm_of_crossingless hX hY m

/-- The chain map between the brackets of two diagrams without crossings is never the zero
default: it is the chain map of formal complexes of cubes with the given entries. -/
theorem bracketHom_of_crossingless (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) (m : Entries X Y) :
    bracketHom X Y so so' m = crossinglessHom hX hY so so' m := by
  unfold bracketHom
  rw [dif_pos ⟨isCommCube_of_crossingless hX, isCommCube_of_crossingless hY,
    isChainMap_of_crossingless hX hY m⟩]
  rfl

/-- Chain maps between the brackets of diagrams without crossings are composed by composing
their entries. -/
theorem bracketHom_comp (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (hZ : Z.numCrossings = 0) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (so'' : LinearOrder Z.State) (m : Entries X Y) (m' : Entries Y Z) :
    bracketHom X Y so so' m ≫ bracketHom Y Z so' so'' m' =
      bracketHom X Z so so'' fun a c =>
        m a (crossinglessState hY) ≫ m' (crossinglessState hY) c := by
  rw [bracketHom_of_crossingless hX hY, bracketHom_of_crossingless hY hZ,
    bracketHom_of_crossingless hX hZ]
  exact crossinglessHom_comp hX hY hZ so so' so'' m m'

/-- The chain map between the brackets of a diagram without crossings whose entries are an
integer multiple of the entries of the identity matrix is that multiple of the identity. -/
theorem bracketHom_zsmul_cubeDelta (hX : X.numCrossings = 0) (so : LinearOrder X.State) (n : ℤ) :
    bracketHom X X so so
      (fun a c => n • cubeDelta (fun u => Cob3l.of (X.smoothing u)) a c) = n • 𝟙 _ :=
  (bracketHom_of_crossingless hX hX so so _).trans (crossinglessHom_zsmul_cubeDelta hX so n)

/-- The chain map with zero entries between the brackets of two diagrams without crossings is
zero. -/
theorem bracketHom_zero (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    bracketHom X Y so so' (fun _ _ => 0) = 0 :=
  (bracketHom_of_crossingless hX hY so so' _).trans (crossinglessHom_zero hX hY so so')

/-- Chain maps between the brackets of diagrams without crossings that are homotopic have the
same entries: nothing is lost modulo homotopy. -/
theorem eq_of_map_bracketHom_eq (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    {m m' : Entries X Y}
    (h : (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m) =
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m'))
    (a : X.State) (a' : Y.State) : m a a' = m' a a' := by
  rw [bracketHom_of_crossingless hX hY, bracketHom_of_crossingless hX hY] at h
  exact eq_of_quotient_map_crossinglessHom_eq hX hY so so' h a a'

end Crossingless

section Crossingless

variable {X Y Z : OrientedTangleDiagram []}

/-- The classes of chain maps between the brackets of diagrams without crossings are composed
by composing their entries. -/
theorem map_bracketHom_comp (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (hZ : Z.numCrossings = 0) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (so'' : LinearOrder Z.State) (m : Entries X Y) (m' : Entries Y Z) :
    (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom X Y so so' m) ≫
        (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom Y Z so' so'' m') =
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom X Z so so'' fun a c =>
          m a (crossinglessState hY) ≫ m' (crossinglessState hY) c) := by
  rw [← Functor.map_comp, bracketHom_comp hX hY hZ]

/-- A morphism that is the class of a chain map between the brackets of diagrams without
crossings, followed by such a class, is the class of the chain map with the composed entries. -/
theorem comp_map_bracketHom (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (hZ : Z.numCrossings = 0) {so : LinearOrder X.State} {so' : LinearOrder Y.State}
    {so'' : LinearOrder Z.State} {m : Entries X Y} {m' : Entries Y Z}
    {f : (⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)⟩ : KomH (Mat_ (Cob3l 0))) ⟶
      ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')⟩}
    (hf : f = (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom X Y so so' m)) :
    f ≫ (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom Y Z so' so'' m') =
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom X Z so so'' fun a c =>
          m a (crossinglessState hY) ≫ m' (crossinglessState hY) c) := by
  subst hf
  exact map_bracketHom_comp hX hY hZ so so' so'' m m'

/-- No nonzero multiple of the identity of the bracket of a link diagram without crossings
vanishes modulo homotopy. -/
theorem zsmul_id_ne_zero (hX : X.numCrossings = 0) (so : LinearOrder X.State) {n : ℤ}
    (hn : n ≠ 0) :
    n • 𝟙 (⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)⟩ : KomH (Mat_ (Cob3l 0))) ≠
      0 := fun h =>
  quotient_map_zsmul_id_ne_zero hX so hn
    ((Functor.map_zsmul (KomH.quotient (Mat_ (Cob3l 0)))).trans
      ((congrArg (n • ·) ((KomH.quotient (Mat_ (Cob3l 0))).map_id _)).trans
        (h.trans ((KomH.quotient (Mat_ (Cob3l 0))).map_zero _ _).symm)))

end Crossingless

/-- The zero entries are no homotopy equivalence between the bracket of the empty diagram and
itself: the identity of the empty smoothing is not zero in `Cob3l 0`. -/
theorem localEquiv_empty_entry_ne_zero (φ : LocalEquiv empty empty)
    (a a' : empty.State) : φ.entry a a' ≠ 0 := by
  intro h0
  let so : LinearOrder empty.State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hiso := φ.isIso_bracketHom so so
  have hφ : φ.entry = fun _ _ => 0 := funext fun b => funext fun b' => by
    obtain rfl := state_eq_of_crossingless rfl a b
    obtain rfl := state_eq_of_crossingless rfl a' b'
    exact h0
  have e : (KomH.quotient (Mat_ (Cob3l 0))).map
      (bracketHom empty empty so so φ.entry) = 0 :=
    (congrArg (fun m => (KomH.quotient (Mat_ (Cob3l 0))).map
      (bracketHom empty empty so so m)) hφ).trans
      ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom_zero rfl rfl so so)).trans
        ((KomH.quotient (Mat_ (Cob3l 0))).map_zero _ _))
  obtain ⟨i, hi, -⟩ := hiso.out
  exact zsmul_id_ne_zero (X := empty) rfl so one_ne_zero
    ((one_smul ℤ _).trans (hi.symm.trans ((congrArg (· ≫ i) e).trans Limits.zero_comp)))

set_option maxRecDepth 100000 in
/-- The identity of the circle plus the disk of its death followed by the disk of a birth is an
automorphism of the circle, but not of degree `0`: it is not the entry of a homotopy equivalence
of degree `0` between the bracket of the circle and itself. -/
theorem localEquiv_circle_entry_ne (b : Bool) (φ : LocalEquiv (circle b) (circle b))
    (a : (circle b).State) (a₀ : empty.State) :
    φ.entry a a ≠ 𝟙 _ + (LocalStep.death b).entry a a₀ ≫ (LocalStep.birth b).entry a₀ a := by
  obtain rfl := state_eq_of_crossingless rfl a fun c => c.elim0
  obtain rfl := state_eq_of_crossingless rfl a₀ fun c => c.elim0
  intro h
  have hd := φ.degree (fun c => c.elim0) (fun c => c.elim0)
  rw [sub_self, h] at hd
  change 𝟙 _ + Cob3l.homMk _ ≫ Cob3l.homMk _ ∈ _ at hd
  rw [Cob3l.homMk_comp] at hd
  refine absurd (Cob3l.stateDegree_eq_of_khovanovCoeff_ne_zero hd (S := Finset.univ) (S' := ∅) ?_)
    (by cases b <;> decide +kernel)
  rw [Cob3l.khovanovCoeff_add, Cob3l.khovanovCoeff_id, Cob3l.khovanovCoeff_homMk]
  cases b <;> decide +kernel

/-! ### Steps between diagrams with crossings -/

/-- The chain map between the bracket of a diagram whose cube of cobordisms commutes and itself
that has the entries of the identity matrix is the identity, whatever the number of
crossings. -/
theorem bracketHom_cubeDelta {s : List Bool} (L : OrientedTangleDiagram s)
    (h : IsCommCube L.cubeFreeMap) (so : LinearOrder L.State) :
    bracketHom L L so so (cubeDelta fun u => Cob3l.of (L.smoothing u)) = 𝟙 _ := by
  unfold bracketHom
  rw [dif_pos ⟨h, h, isChainMap_cubeDelta L⟩, ← one_smul ℤ (𝟙 _)]
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
    (eqToHom_conj_zsmul_id _ _ 1)
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
    (eqToHom_conj_zsmul_id _ _ 1)
  ext j : 1
  change cubeMatrix (cubeDelta fun u => Cob3l.of (L.smoothing u))
    so L.numNegative j so L.numNegative j = (1 : ℤ) • 𝟙 _
  rw [cubeMatrix_cubeDelta]
  exact (one_smul ℤ _).symm

/-- The relabelling step from a record to its relabelled record, the crossings being renumbered
by `e`, the darts at the crossing `c` rotated by `r c` and the closed curves without crossings
renumbered by `π`. -/
abbrev relabelStep {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) : MovieStep X Y :=
  .relabel e r π h

section RelabelRefl

variable {X : OrientedTangleDiagram []}

/-- For the relabelling that changes nothing, two closed curves of a smoothing are the same
curve exactly when they are equal. -/
theorem relabelCurve_refl_iff (a : X.State) (l l' : (X.smoothing a).Loop) :
    RelabelCurve (Equiv.refl _) 0 (Equiv.refl _) a a l l' ↔ l = l' := by
  rcases l with n | u | γ
  · rcases l' with n' | u' | γ'
    · exact Sum.inl_injective.eq_iff.symm
    · exact u'.2.elim0
    · exact ⟨False.elim, fun h => Sum.inl_ne_inr h⟩
  · exact u.2.elim0
  · rcases l' with n' | u' | γ'
    · exact ⟨False.elim, fun h => Sum.inr_ne_inl h⟩
    · exact u'.2.elim0
    · refine Iff.trans ?_ (Sum.inr_injective.eq_iff.trans Sum.inr_injective.eq_iff).symm
      constructor
      · rintro ⟨c, p, h1, h2⟩
        have h0 : p + (0 : Fin X.numCrossings → Fin 4) c = p := add_zero p
        rw [h0] at h2
        exact Subtype.ext (h1.symm.trans h2)
      · rintro rfl
        obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
        have h0 : ∀ (c : Fin X.numCrossings) (p : Fin 4),
            p + (0 : Fin X.numCrossings → Fin 4) c = p := fun c p => add_zero p
        rcases z with (q | ⟨c, p⟩) | ⟨i, (p | y)⟩
        · exact q.elim0
        · refine ⟨c, p, hz, ?_⟩
          rw [h0]
          exact hz
        · have hz' : Quotient.mk _ (Sum.inl (Sum.inr ⟨i, p⟩)) = γ.1 := by
            rw [← hz]
            exact Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_b _ _ _))
          refine ⟨i, p, hz', ?_⟩
          rw [h0]
          exact hz'
        · exact y.1.elim0

/-- The entries of the relabelling that changes nothing are those of the identity matrix: the
identity from every smoothing to itself and zero between different smoothings. -/
theorem relabelEntry_refl (a a' : X.State) :
    relabelEntry (Equiv.refl _) 0 (Equiv.refl _) a a' =
      cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a' := by
  by_cases ha : a = a'
  · subst ha
    have h1 : cubeInvSign inferInstance (LinearOrder.lift' (Equiv.refl (Fin X.numCrossings))
        (Equiv.refl _).injective) a = 1 := by
      have h0 : {p : Fin X.numCrossings × Fin X.numCrossings | a p.1 = true ∧ a p.2 = true ∧
          p.1 < p.2 ∧ (LinearOrder.lift' (Equiv.refl (Fin X.numCrossings))
            (Equiv.refl _).injective).lt p.2 p.1} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, -, h1, h2⟩
        exact lt_asymm h1 h2
      unfold cubeInvSign cubeInv
      rw [h0, Set.ncard_empty, pow_zero]
    unfold relabelEntry
    rw [if_pos (show ∀ c, a (Equiv.refl _ c) = a c from fun c => rfl),
      ofRel_eq_ofIso _ (Equiv.refl _) (relabelCurve_refl_iff a), h1, one_smul, cubeDelta_self,
      ← Cob3l.homMk_id]
    refine congrArg Cob3l.homMk ?_
    exact Cobordism.transport_refl _
  · rw [cubeDelta_of_ne _ ha]
    unfold relabelEntry
    exact if_neg fun h => ha (funext fun c => (h c).symm)

variable (h : X.IsRelabelling X (Equiv.refl _) 0 (Equiv.refl _))

/-- The step that relabels nothing, on a diagram with any number of crossings, has the entries
of the identity matrix. -/
theorem entry_relabel_refl (a a' : X.State) :
    MovieStep.entry (relabelStep h) a a' =
      cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a' :=
  relabelEntry_refl a a'

end RelabelRefl

/-! ### The sign of a relabelling -/

/-- Every closed curve through crossings, of a smoothing composed in an arc diagram without
boundary points whose holes have four marked points each, passes through a marked point of the
diagram. -/
theorem exists_dart_mk_eq {n : ℕ} (D : ArcDiagram (Fin n) (fun _ => 4) 0)
    (O : Fin n → Smoothing 4)
    (γ : ClosedCurve (ArcDiagram.substArc_involutive D fun i => (O i).toArcDiagram)
      ArcDiagram.substSeam_involutive) :
    ∃ (c : Fin n) (p : Fin 4), Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  rcases z with (q | ⟨c, p⟩) | ⟨i, (p | y)⟩
  · exact q.elim0
  · exact ⟨c, p, hz⟩
  · refine ⟨i, p, ?_⟩
    rw [← hz]
    exact Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_b _ _ _))
  · exact y.1.elim0

section RelabelSign

variable {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
  (h : X.IsRelabelling Y e r π)

/-- Between corresponding states of a code and of its relabelled code, a closed curve of the
first smoothing and a closed curve of the second one are the same curve exactly when the
renaming of the loops that the relabelling induces carries the first to the second. -/
theorem relabelCurve_iff (a : X.State) (l : (X.smoothing a).Loop)
    (l' : (Y.smoothing (cubeReindex e a)).Loop) :
    RelabelCurve e r π a (cubeReindex e a) l l' ↔
      (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a).loop l = l' := by
  rcases l with n | u | γ
  · rcases l' with n' | u' | γ'
    · exact Sum.inl_injective.eq_iff.symm
    · exact u'.2.elim0
    · exact ⟨False.elim, fun h => Sum.inl_ne_inr h⟩
  · exact u.2.elim0
  · rcases l' with n' | u' | γ'
    · exact ⟨False.elim, fun h => Sum.inr_ne_inl h⟩
    · exact u'.2.elim0
    · change _ ↔ Sum.inr (Sum.inr (closedCurveEquiv _ _ _ _ _ _ _ γ)) = Sum.inr (Sum.inr γ')
      refine Iff.trans ?_ (Sum.inr_injective.eq_iff.trans Sum.inr_injective.eq_iff).symm
      constructor
      · rintro ⟨c, p, h1, h2⟩
        refine Subtype.ext ?_
        rw [← h2]
        exact ((mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ (Sum.inl (Sum.inr ⟨c, p⟩)) γ).2 h1).symm
      · intro h
        obtain ⟨c, p, hz⟩ := exists_dart_mk_eq _ _ γ
        refine ⟨c, p, hz, ?_⟩
        rw [← h]
        exact (mk_eq_closedCurveEquiv_iff _ _ _ _ (TangleDiagram.relabelSubstEnd e r) _ _
          (Sum.inl (Sum.inr ⟨c, p⟩)) γ).2 hz

/-- The entries of a relabelling step.  From a state to the corresponding state of the
relabelled code, the entry is the product cobordism of the renaming of the loops of the
smoothing that the relabelling induces, with the sign `(-1)^k`, where `k` is the number of
pairs of crossings with their `1`-smoothing whose order is reversed; to every other state it
is zero. -/
theorem entry_relabel (a : X.State) :
    MovieStep.entry (relabelStep h) a (cubeReindex e a) =
        (-1 : ℤ) ^ Set.ncard {p : Fin X.numCrossings × Fin X.numCrossings |
            a p.1 = true ∧ a p.2 = true ∧ p.1 < p.2 ∧ e p.2 < e p.1} •
          Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a)) ∧
      ∀ a', a' ≠ cubeReindex e a → MovieStep.entry (relabelStep h) a a' = 0 := by
  constructor
  · change relabelEntry e r π a (cubeReindex e a) = _
    have key : Cobordism.ofRel (RelabelCurve e r π a (cubeReindex e a)) =
        Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a) :=
      ofRel_eq_ofIso _ _ (relabelCurve_iff e r π h a)
    unfold relabelEntry
    rw [if_pos fun c => cubeReindex_apply e a c, key]
    rfl
  · intro a' ha'
    change relabelEntry e r π a a' = 0
    unfold relabelEntry
    refine if_neg fun h' => ha' ?_
    funext c'
    have h1 := h' (e.symm c')
    rw [e.apply_symm_apply] at h1
    exact h1

end RelabelSign

/-- The code of two closed curves that cross twice: the code of
`BarNatan.hopfLink true` with the numbers of its two crossings exchanged. -/
def hopfSwappedCode : TangleDiagram 0 :=
  TangleDiagram.ofTable 0 2 ![6, 5, 4, 7, 2, 1, 0, 3] ![true, false] 4 ![3, 2, 1, 0, 0, 1, 2, 3] 0

/-- The two closed curves that cross twice, directed as in `BarNatan.hopfLink true`,
with the numbers of the two crossings exchanged. -/
def hopfSwapped : OrientedTangleDiagram [] where
  toTangleDiagram := hopfSwappedCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, true, true, false], ![false, false, true, true]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The record with the two crossings exchanged is a relabelling of the record of the two closed
curves that cross twice: the regions keep their numbers. -/
theorem isRelabelling_hopfSwap :
    (hopfLink true).IsRelabelling hopfSwapped (show Equiv.Perm (Fin 2) from Equiv.swap 0 1) 0
      (Equiv.refl (Fin 0)) :=
  ⟨by decide, by decide, by decide, Equiv.refl _, by decide, by decide, fun l => l.elim0,
    fun l => l.elim0⟩

/-- The step that exchanges the numbers of the two crossings of the two closed curves that
cross twice. -/
def hopfSwap : MovieStep (hopfLink true) hopfSwapped :=
  relabelStep isRelabelling_hopfSwap

/-- The sign of a relabelling: at the state in which both crossings have their `1`-smoothing,
the entry of the step that exchanges the two crossings of the two closed curves that cross
twice is minus a product cobordism. -/
theorem entry_hopfSwap :
    ∃ b : ((hopfLink true).smoothing fun _ => true).Iso (hopfSwapped.smoothing fun _ => true),
      MovieStep.entry hopfSwap (fun _ => true) (fun _ => true) =
        -Cob3l.homMk (Cobordism.ofIso b) := by
  have h1 : {p : Fin 2 × Fin 2 | true = true ∧ true = true ∧ p.1 < p.2 ∧
      Equiv.swap (0 : Fin 2) 1 p.2 < Equiv.swap (0 : Fin 2) 1 p.1} =
      {((0 : Fin 2), (1 : Fin 2))} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert p
    decide
  refine ⟨TangleDiagram.relabelStateIso (T := (hopfLink true).toTangleDiagram)
    (T' := hopfSwapped.toTangleDiagram) (Equiv.refl (Fin 0))
    (show Equiv.Perm (Fin 2) from Equiv.swap 0 1) 0 (by decide) (by decide) fun _ => true, ?_⟩
  refine ((entry_relabel (X := hopfLink true) (Y := hopfSwapped)
    (show Equiv.Perm (Fin 2) from Equiv.swap 0 1) 0 (Equiv.refl (Fin 0))
    isRelabelling_hopfSwap fun _ => true).1).trans ?_
  refine Eq.trans (congrArg (fun n : ℕ => (-1 : ℤ) ^ n • _) ((congrArg Set.ncard h1).trans
    (Set.ncard_singleton _))) ?_
  rw [pow_one]
  exact neg_one_zsmul _

/-- At the state in which both crossings have their `0`-smoothing, the entry of the same step
is a product cobordism, without a sign. -/
theorem entry_hopfSwap_zero :
    ∃ b : ((hopfLink true).smoothing fun _ => false).Iso (hopfSwapped.smoothing fun _ => false),
      MovieStep.entry hopfSwap (fun _ => false) (fun _ => false) =
        Cob3l.homMk (Cobordism.ofIso b) := by
  have h0 : {p : Fin 2 × Fin 2 | false = true ∧ false = true ∧ p.1 < p.2 ∧
      Equiv.swap (0 : Fin 2) 1 p.2 < Equiv.swap (0 : Fin 2) 1 p.1} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    revert p
    decide
  refine ⟨TangleDiagram.relabelStateIso (T := (hopfLink true).toTangleDiagram)
    (T' := hopfSwapped.toTangleDiagram) (Equiv.refl (Fin 0))
    (show Equiv.Perm (Fin 2) from Equiv.swap 0 1) 0 (by decide) (by decide) fun _ => false, ?_⟩
  refine ((entry_relabel (X := hopfLink true) (Y := hopfSwapped)
    (show Equiv.Perm (Fin 2) from Equiv.swap 0 1) 0 (Equiv.refl (Fin 0))
    isRelabelling_hopfSwap fun _ => false).1).trans ?_
  refine Eq.trans (congrArg (fun n : ℕ => (-1 : ℤ) ^ n • _) ((congrArg Set.ncard h0).trans
    (Set.ncard_empty _))) ?_
  rw [pow_zero]
  exact one_zsmul _

/-! ### Relabellings as homotopy equivalences -/

/-- A chain map between the formal complexes of two commutative cubes whose matrix of entries
has an inverse matrix of entries in every degree is an isomorphism. -/
theorem isIso_cubeComplexHom_of_inverse {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {C : Type*} [Category C] [Preadditive C] {X : (ι → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} {Y : (ι' → Bool) → C} {e' : ∀ s s', Y s ⟶ Y s'}
    (he : IsCommCube e) (he' : IsCommCube e') (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) (lo' : LinearOrder ι')
    (so' : LinearOrder (ι' → Bool)) (shift' : ℤ) (m : ∀ s t, X s ⟶ Y t)
    (hm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' (j + 1),
      ∑ t', m s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t)
    (m' : ∀ t s, Y t ⟶ X s)
    (h₁ : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ u ∈ cubeLayer ι shift j,
      ∑ t ∈ cubeLayer ι' shift' j, m s t ≫ m' t u = cubeDelta X s u)
    (h₂ : ∀ j : ℤ, ∀ t ∈ cubeLayer ι' shift' j, ∀ v ∈ cubeLayer ι' shift' j,
      ∑ s ∈ cubeLayer ι shift j, m' t s ≫ m s v = cubeDelta Y t v) :
    IsIso (cubeComplexHom he he' lo so shift lo' so' shift' m hm) := by
  have : ∀ j, IsIso ((cubeComplexHom he he' lo so shift lo' so' shift' m hm).f j) := by
    intro j
    refine ⟨cubeMatrix m' so' shift' j so shift j, ?_, ?_⟩
    · change cubeMatrix m so shift j so' shift' j ≫ cubeMatrix m' so' shift' j so shift j = 𝟙 _
      exact (cubeMatrix_comp m m' so shift j so' shift' j so shift j).trans
        ((cubeMatrix_congr (h₁ j)).trans (cubeMatrix_cubeDelta X so shift j))
    · change cubeMatrix m' so' shift' j so shift j ≫ cubeMatrix m so shift j so' shift' j = 𝟙 _
      exact (cubeMatrix_comp m' m so' shift' j so shift j so' shift' j).trans
        ((cubeMatrix_congr (h₂ j)).trans (cubeMatrix_cubeDelta Y so' shift' j))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Entries that commute with the differentials, are of degree `0`, vanish between states of
different degrees and have inverse entries in every degree form a homotopy equivalence of degree
`0`: the chain map with these entries is an isomorphism of complexes. -/
noncomputable def equivOfInverse {s : List Bool} {L L' : OrientedTangleDiagram s}
    (hL : IsCommCube L.cubeFreeMap) (hL' : IsCommCube L'.cubeFreeMap) (m : Entries L L')
    (m' : Entries L' L) (hm : IsChainMap L L' m)
    (hd : ∀ a a', m a a' ∈ Cob3l.homogeneous (L.smoothing a) (L'.smoothing a')
      (LocalEquiv.grade L a - LocalEquiv.grade L' a'))
    (hs : ∀ a a', (cubeHeight a : ℤ) - L.numNegative ≠ cubeHeight a' - L'.numNegative →
      m a a' = 0)
    (h₁ : ∀ j : ℤ, ∀ a ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ c ∈ cubeLayer L.Crossing L.numNegative j,
        ∑ b ∈ cubeLayer L'.Crossing L'.numNegative j, m a b ≫ m' b c =
          cubeDelta (fun u => Cob3l.of (L.smoothing u)) a c)
    (h₂ : ∀ j : ℤ, ∀ b ∈ cubeLayer L'.Crossing L'.numNegative j,
      ∀ d ∈ cubeLayer L'.Crossing L'.numNegative j,
        ∑ a ∈ cubeLayer L.Crossing L.numNegative j, m' b a ≫ m a d =
          cubeDelta (fun u => Cob3l.of (L'.smoothing u)) b d) : LocalEquiv L L' where
  entry := m
  comm := hm
  degree := hd
  support := hs
  isEquiv so so' := by
    refine (isIso_quotient_map_bracketMap_iff so so' _).2 ?_
    have h : IsCommCube L.cubeEdgeMap := hL.map_functor (Cob3l.quotient s.length)
    have h' : IsCommCube L'.cubeEdgeMap := hL'.map_functor (Cob3l.quotient s.length)
    have e1 := bracket_obj_of_isCommCube L h inferInstance so
    have e2 := bracket_obj_of_isCommCube L' h' inferInstance so'
    have : IsIso (bracketHom L L' so so' m) := by
      unfold bracketHom
      rw [dif_pos ⟨hL, hL', hm⟩]
      have h1 := isIso_cubeComplexHom_of_inverse h h' inferInstance so L.numNegative
        inferInstance so' L'.numNegative m hm m' h₁ h₂
      have h2 : IsIso (ObjectProperty.homMk
          (eqToHom e1 ≫ cubeComplexHom h h' inferInstance so L.numNegative inferInstance so'
            L'.numNegative m hm ≫ eqToHom e2.symm) :
            bracket L inferInstance so ⟶ bracket L' inferInstance so') :=
        (ObjectProperty.isIso_hom_iff _).1
          (IsIso.comp_isIso' (eqToIso e1).isIso_hom
            (IsIso.comp_isIso' h1 (eqToIso e2.symm).isIso_hom))
      exact IsIso.comp_isIso'
        (eqToIso (toKob_obj_khovanovBracket_of_isCommCube L hL _ so)).isIso_hom
        (IsIso.comp_isIso' h2
          (eqToIso (toKob_obj_khovanovBracket_of_isCommCube L' hL' _ so').symm).isIso_hom)
    infer_instance

section RelabelEquiv

variable {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
  (h : X.IsRelabelling Y e r π)

/-- The product cobordism of a relabelling at a state, as a morphism to the smoothing of the
corresponding state of the relabelled code: a cylinder from each closed curve to the same curve
of the relabelled code. -/
noncomputable def relabelIsoHom (a : X.State) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing (cubeReindex e a)) :=
  Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a))

/-- The product cobordism of a relabelling at a state, backwards. -/
noncomputable def relabelIsoInv (a : X.State) :
    Cob3l.of (Y.smoothing (cubeReindex e a)) ⟶ Cob3l.of (X.smoothing a) :=
  Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a).symm)

/-- The two product cobordisms of a relabelling at a state are inverse to each other. -/
theorem relabelIsoHom_comp_relabelIsoInv (a : X.State) :
    relabelIsoHom e r π h a ≫ relabelIsoInv e r π h a = 𝟙 _ ∧
      relabelIsoInv e r π h a ≫ relabelIsoHom e r π h a = 𝟙 _ :=
  ⟨(Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk
      (Cobordism.ofIso_comp_ofIso_symm _)).trans (Cob3l.homMk_id _)),
    (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk
      (Cobordism.ofIso_symm_comp_ofIso _)).trans (Cob3l.homMk_id _))⟩

/-- The entry of a relabelling between corresponding states: the product cobordism of the
renaming of the loops, with the sign of the reordering of the crossings with their
`1`-smoothing. -/
theorem relabelEntry_corresponding (a : X.State) :
    relabelEntry e r π a (cubeReindex e a) =
      cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a • relabelIsoHom e r π h a :=
  (entry_relabel e r π h a).1

/-- The entry of a relabelling between states that do not correspond is zero. -/
theorem relabelEntry_of_ne {a : X.State} {a' : Y.State} (ha : a' ≠ cubeReindex e a) :
    relabelEntry e r π a a' = 0 := by
  unfold relabelEntry
  refine if_neg fun h' => ha ?_
  funext c'
  have h1 := h' (e.symm c')
  rw [e.apply_symm_apply] at h1
  exact h1

/-- The product cobordisms of a relabelling commute with the maps of the cubes of the code and
of the relabelled code. -/
theorem relabelIsoHom_comp_cubeEdgeMap (a b : X.State) :
    relabelIsoHom e r π h a ≫ Y.cubeEdgeMap (cubeReindex e a) (cubeReindex e b) =
      X.cubeEdgeMap a b ≫ relabelIsoHom e r π h b := by
  change Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a)) ≫
      Cob3l.homMk (Y.cubeCob (fun c' => a (e.symm c')) (fun c' => b (e.symm c'))) =
    Cob3l.homMk (X.cubeCob a b) ≫
      Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 b))
  rw [Cob3l.homMk_comp, Cob3l.homMk_comp, Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
    (TangleDiagram.cubeCob_relabel π e r h.1 h.2.1 a b)]

include h in
/-- The entries of a relabelling commute with the differentials of the brackets of the code and
of the relabelled code. -/
theorem isChainMap_relabel : IsChainMap X Y (relabelEntry e r π) := by
  intro j a _ a' _
  obtain ⟨b₀, rfl⟩ := cubeReindex_surjective e a'
  rw [Finset.sum_eq_single (cubeReindex e a) (fun b' _ hb' => by
      rw [relabelEntry_of_ne e r π hb', Limits.zero_comp])
      (fun h' => (h' (Finset.mem_univ _)).elim),
    Finset.sum_eq_single b₀ (fun b _ hb => by
      rw [relabelEntry_of_ne e r π (fun h' => hb (cubeReindex_injective e h').symm),
        Limits.comp_zero])
      (fun h' => (h' (Finset.mem_univ _)).elim)]
  by_cases hE : IsCubeEdge a b₀
  · rw [cubeEdge_eq _ _ ((isCubeEdge_cubeReindex e).2 hE), cubeEdge_eq _ _ hE,
      relabelEntry_corresponding e r π h, relabelEntry_corresponding e r π h,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      relabelIsoHom_comp_cubeEdgeMap e r π h,
      cubeSign_cubeReindex e (LinearOrder.lift' e e.injective) inferInstance
        (fun i j => Iff.rfl),
      cubeInvSign_mul_cubeSign inferInstance (LinearOrder.lift' e e.injective) hE,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm]
  · rw [cubeEdge_eq_zero _ _ (fun h' => hE ((isCubeEdge_cubeReindex e).1 h')),
      cubeEdge_eq_zero _ _ hE, Limits.comp_zero, Limits.zero_comp]

/-- The entries of the inverse of a relabelling: from the state of the relabelled code that
corresponds to a state of the code, the product cobordism backwards with the same sign, and
zero from every other state. -/
noncomputable def relabelInvEntry (b : Y.State) (a : X.State) :
    Cob3l.of (Y.smoothing b) ⟶ Cob3l.of (X.smoothing a) :=
  open Classical in
  if hb : b = cubeReindex e a then
    cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
      (eqToHom (congrArg (fun u => Cob3l.of (Y.smoothing u)) hb) ≫ relabelIsoInv e r π h a)
  else 0

/-- The entries of a relabelling followed by the entries of its inverse are the entries of the
identity matrix. -/
theorem sum_relabelEntry_comp_relabelInvEntry (hneg : X.numNegative = Y.numNegative) (j : ℤ)
    (a : X.State) (ha : a ∈ cubeLayer X.Crossing X.numNegative j) (c : X.State) :
    ∑ b ∈ cubeLayer Y.Crossing Y.numNegative j,
        relabelEntry e r π a b ≫ relabelInvEntry e r π h b c =
      cubeDelta (fun u => Cob3l.of (X.smoothing u)) a c := by
  rw [Finset.sum_eq_single (cubeReindex e a) (fun b _ hb => by
      rw [relabelEntry_of_ne e r π hb, Limits.zero_comp])
      (fun h' => (h' (by
        rw [← hneg]
        exact (cubeReindex_mem_cubeLayer e a _ j).2 ha)).elim)]
  by_cases hc : c = a
  · subst hc
    rw [relabelEntry_corresponding e r π h, cubeDelta_self]
    unfold relabelInvEntry
    rw [dif_pos rfl, eqToHom_refl, Category.id_comp, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_smul, cubeInvSign_mul_self, one_zsmul]
    exact (relabelIsoHom_comp_relabelIsoInv e r π h c).1
  · unfold relabelInvEntry
    rw [dif_neg fun h' => hc (cubeReindex_injective e h').symm, Limits.comp_zero,
      cubeDelta_of_ne _ fun h' => hc h'.symm]

/-- The entries of the inverse of a relabelling followed by the entries of the relabelling are
the entries of the identity matrix. -/
theorem sum_relabelInvEntry_comp_relabelEntry (hneg : X.numNegative = Y.numNegative) (j : ℤ)
    (b : Y.State) (hb : b ∈ cubeLayer Y.Crossing Y.numNegative j) (d : Y.State) :
    ∑ a ∈ cubeLayer X.Crossing X.numNegative j,
        relabelInvEntry e r π h b a ≫ relabelEntry e r π a d =
      cubeDelta (fun u => Cob3l.of (Y.smoothing u)) b d := by
  obtain ⟨a₀, rfl⟩ := cubeReindex_surjective e b
  rw [Finset.sum_eq_single a₀ (fun a _ ha => by
      unfold relabelInvEntry
      rw [dif_neg fun h' => ha (cubeReindex_injective e h').symm, Limits.zero_comp])
      (fun h' => (h' (by
        rw [← hneg] at hb
        exact (cubeReindex_mem_cubeLayer e a₀ _ j).1 hb)).elim)]
  by_cases hd : d = cubeReindex e a₀
  · subst hd
    rw [relabelEntry_corresponding e r π h, cubeDelta_self]
    unfold relabelInvEntry
    rw [dif_pos rfl, eqToHom_refl, Category.id_comp, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_smul, cubeInvSign_mul_self, one_zsmul]
    exact (relabelIsoHom_comp_relabelIsoInv e r π h a₀).2
  · rw [relabelEntry_of_ne e r π hd, Limits.comp_zero, cubeDelta_of_ne _ fun h' => hd h'.symm]

end RelabelEquiv

/-! ### Interactions in an arc diagram with one hole -/

section OneHole

/-- The wiring diagrams without outer marked points whose only hole is the hole `0`, with marked
points directed as `s₀` says. -/
abbrev OneHoleDiagram (s₀ : List Bool) : Type :=
  ArcDiagram (Fin (0 + 1)) (fun j => (alone s₀ j).length) ([] : List Bool).length

variable {s₀ : List Bool} (D : OneHoleDiagram s₀)

/-- The orders of the closed curves that the arcs of `D` make up with the arcs of the piece
`L` in its hole. -/
abbrev SeamOrder (L : OrientedTangleDiagram s₀) : Type :=
  Fin (Fintype.card (D.SubstLoop fun j => (pieces L noPieces j).arcs)) ≃
    D.SubstLoop fun j => (pieces L noPieces j).arcs

variable (hD : D.IsDrawable)

/-- A tangle diagram with the crossings and the arcs of the diagram that the wiring diagram `D`
with one hole composes from the piece `L`. -/
noncomputable abbrev filled (L : OrientedTangleDiagram s₀) :
    TangleDiagram ([] : List Bool).length :=
  D.wireAct hD (pieces L noPieces)

variable {L L' : OrientedTangleDiagram s₀} (m : Entries L L')
  (ν : SeamOrder D L) (ν' : SeamOrder D L')
  (a : (filled D hD L).State) (a' : (filled D hD L').State)

/-- The state of the piece in the hole that a state of the composite diagram restricts to. -/
abbrev holeState : L.State := D.pieceState (pieces L noPieces) a 0

/-- The smoothing that the wiring diagram composes from the smoothing of the piece in the hole,
in the state that a state of the composite diagram restricts to. -/
abbrev holeSmoothing : Smoothing ([] : List Bool).length :=
  D.smoothing fun j => (pieces L noPieces j).smoothing (D.pieceState (pieces L noPieces) a j)

/-- In every state and for every order of the composed curves, the closed curves of the
diagram that the wiring diagram `D` with one hole composes from the piece `L` are matched one
to one with the closed curves that `D` composes from the smoothing of the piece. -/
abbrev AllMatched (D : OneHoleDiagram s₀) (L : OrientedTangleDiagram s₀) : Prop :=
  ∀ (hD : D.IsDrawable) (ν : SeamOrder D L) (s : (filled D hD L).State),
    IsMatching (D.SameCurve (pieces L noPieces) ν s)

/-- The cobordisms in the holes of a wiring diagram with one hole: the cobordism `C` in the
hole. -/
def inHole (C : Cobordism (L.smoothing (holeState D hD a)) (L'.smoothing (holeState D hD a'))) :
    ∀ j, Cobordism ((pieces L noPieces j).smoothing (D.pieceState (pieces L noPieces) a j))
      ((pieces L' noPieces j).smoothing (D.pieceState (pieces L' noPieces) a' j)) :=
  Fin.cases C fun j => j.elim0

/-- The entry that a wiring diagram with one hole induces from an entry that is the class of a
cobordism `C`: the class of the cobordism that the diagram composes from `C`, between the
product cobordisms along the same curves; there is no sign. -/
theorem wireActEntry_homMk
    (C : Cobordism (L.smoothing (holeState D hD a)) (L'.smoothing (holeState D hD a')))
    (hm : m (holeState D hD a) (holeState D hD a') = Cob3l.homMk C) :
    wireActEntry D hD m noPieces ν ν' a a' =
      Cob3l.homMk (Cobordism.ofRel (D.SameCurve (pieces L noPieces) ν a)) ≫
        Cob3l.homMk (D.map (inHole D hD a a' C)) ≫
        Cob3l.homMk (Cobordism.ofRel (Function.swap (D.SameCurve (pieces L' noPieces) ν' a'))) := by
  unfold wireActEntry
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_smul,
    ← coblMap_homMk D hD (inHole D hD a a' C)]
  congr 3
  funext j
  refine Fin.cases ?_ (fun j => j.elim0) j
  exact hm

/-- The entry that a wiring diagram with one hole induces from the class of a cobordism which it
composes to a connected cobordism of genus `g`, when the curves are matched one to one: the
class of the connected cobordism of genus `g`. -/
theorem wireActEntry_whole (hν : IsMatching (D.SameCurve (pieces L noPieces) ν a))
    (hν' : IsMatching (D.SameCurve (pieces L' noPieces) ν' a'))
    (C : Cobordism (L.smoothing (holeState D hD a)) (L'.smoothing (holeState D hD a')))
    (hm : m (holeState D hD a) (holeState D hD a') = Cob3l.homMk C) (g : ℕ)
    (hg : D.map (inHole D hD a a' C) = whole (holeSmoothing D hD a) (holeSmoothing D hD a') g) :
    wireActEntry D hD m noPieces ν ν' a a' = Cob3l.homMk (whole _ _ g) := by
  rw [wireActEntry_homMk D hD m ν ν' a a' C hm, hg]
  exact ofRel_comp_whole_comp_ofRel hν hν' g

end OneHole

/-! ### The arc diagrams of the examples -/

/-- The wiring diagram of a planar arc diagram whose only hole is the hole `0`. -/
abbrev wires {s₀ : List Bool} (D : OrientedPlanarArcCode (Fin (0 + 1)) (alone s₀) []) :
    OneHoleDiagram s₀ :=
  D.toPlanarArcCode.toArcDiagram

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Whether two closed curves are the same curve can be decided. -/
noncomputable instance decSameCurve {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0)
    (P : ∀ i, TangleDiagram (ks i))
    (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)
    {hD : D.IsDrawable} (s : (D.wireAct hD P).State) (l : ((D.wireAct hD P).smoothing s).Loop)
    (l' : (D.smoothing fun i => (P i).smoothing (D.pieceState P s i)).Loop) :
    Decidable (D.SameCurve P ν s l l') := by
  unfold ArcDiagram.SameCurve
  rcases l with n | u | γ
  · rcases l' with l | u | δ
    · dsimp only [Sum.elim_inl]
      infer_instance
    · rcases u with ⟨i, m | x⟩
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        infer_instance
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        infer_instance
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      infer_instance
  · exact u.2.elim0
  · rcases l' with l | u | δ
    · dsimp only [Sum.elim_inl]
      infer_instance
    · rcases u with ⟨i, m | x | δ⟩
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        infer_instance
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        infer_instance
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        infer_instance
    · dsimp only [Sum.elim_inl, Sum.elim_inr]
      infer_instance

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- In the examples the closed curves of a composite diagram are matched one to one with the
closed curves composed from the pieces, whatever the order of the composed curves: the empty
diagram and the circle on the island, and the two crossingless diagrams with four ends closed
up around the ring and around the band. -/
theorem sameCurve_isMatching (b c : Bool) :
    AllMatched (wires island) empty ∧ AllMatched (wires island) (circle c) ∧
    AllMatched (wires (ring b)) (flat b) ∧ AllMatched (wires (ring b)) (turnback b) ∧
    AllMatched (wires (band b)) (flat b) ∧ AllMatched (wires (band b)) (turnback b) := by
  cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The cup, the cap and the saddle, placed into the arc diagrams of the examples, give
connected cobordisms of genus `0`: a disk bounded by the circle on the island, and a pair of
pants between the one circle and the two circles around the ring or around the band. -/
theorem map_inHole (b c : Bool) :
    (∀ hD a a', (wires island).map (inHole (L := empty) (L' := circle c) (wires island) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = whole _ _ 0) ∧
    (∀ hD a a', (wires island).map (inHole (L := circle c) (L' := empty) (wires island) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = whole _ _ 0) ∧
    (∀ hD a a', (wires (ring b)).map (inHole (L := flat b) (L' := turnback b) (wires (ring b)) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = whole _ _ 0) ∧
    (∀ hD a a', (wires (band b)).map (inHole (L := flat b) (L' := turnback b) (wires (band b)) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = whole _ _ 0) := by
  cases b <;> cases c <;> decide +kernel


set_option maxRecDepth 100000 in
/-- The disk of a birth glued to the disk of a death is a closed surface of genus `0`. -/
theorem sphere_closed (c : Bool) : ∀ (hD : (wires island).IsDrawable)
    (a : (filled (wires island) hD empty).State) (a' : (filled (wires island) hD (circle c)).State)
    (a'' : (filled (wires island) hD empty).State),
    0 ∈ ((whole ((filled (wires island) hD empty).smoothing a)
      ((filled (wires island) hD (circle c)).smoothing a') 0).comp
        (whole _ ((filled (wires island) hD empty).smoothing a'') 0)).closed := by
  cases c <;> decide +kernel

/-! ### The entries of the steps -/

section Frames

section Island

variable (c : Bool) (N : Numbering island (solo empty)) (N' : Numbering island (solo (circle c)))
  (a : N.frame.State) (a' : N'.frame.State)

/-- **The entry of the birth of a circle** in the empty diagram is the class of a disk, the
connected cobordism of genus `0` from the empty smoothing to the circle, for every record of
the empty diagram and of the circle as composites, that is for all numberings `N` and `N'` of
their regions and closed curves. -/
theorem entry_birth :
    (actStep island (.birth c) noPieces N N').entry a a' = Cob3l.homMk (whole _ _ 0) :=
  (island.actEntry_eq (LocalStep.birth c).entry noPieces N.region N.seam N.isRegionGluing
      N'.region N'.seam N'.isRegionGluing a a').trans
    (wireActEntry_whole (wires island) _ (LocalStep.birth c).entry N.seam N'.seam a a'
      ((sameCurve_isMatching true c).1 _ _ a) ((sameCurve_isMatching true c).2.1 _ _ a') _ rfl 0
      ((map_inHole true c).1 _ a a'))

/-- **The entry of the death of a circle** is the class of a disk, the connected cobordism of
genus `0` from the circle to the empty smoothing. -/
theorem entry_death :
    (actStep island (.death c) noPieces N' N).entry a' a = Cob3l.homMk (whole _ _ 0) :=
  (island.actEntry_eq (LocalStep.death c).entry noPieces N'.region N'.seam N'.isRegionGluing
      N.region N.seam N.isRegionGluing a' a).trans
    (wireActEntry_whole (wires island) _ (LocalStep.death c).entry N'.seam N.seam a' a
      ((sameCurve_isMatching true c).2.1 _ _ a') ((sameCurve_isMatching true c).1 _ _ a) _ rfl 0
      ((map_inHole true c).2.1 _ a' a))

/-- A sphere: in the empty diagram, the entry of the birth of a circle followed by the entry of
its death is zero. -/
theorem entry_birth_comp_entry_death_act (a'' : N.frame.State) :
    (actStep island (.birth c) noPieces N N').entry a a' ≫
      (actStep island (.death c) noPieces N' N).entry a' a'' = 0 := by
  rw [entry_birth, entry_death, Cob3l.homMk_comp]
  exact Cob3l.homMk_eq_zero_of_sphere _
    (sphere_closed c island.toPlanarArcCode.isRegions.1 a a' a'')

end Island

section Saddle

variable (b : Bool)

/-- **The entry of a saddle that splits a circle** is the class of a pair of pants: the two
parallel strands, closed up around the ring to one circle, are reconnected to two circles, and
the entry is the connected cobordism of genus `0` from the circle to the two circles. -/
theorem entry_saddle_ring (N : Numbering (ring b) (solo (flat b)))
    (N' : Numbering (ring b) (solo (turnback b))) (a : N.frame.State) (a' : N'.frame.State) :
    (actStep (ring b) (.saddle b) noPieces N N').entry a a' = Cob3l.homMk (whole _ _ 0) :=
  ((ring b).actEntry_eq (LocalStep.saddle b).entry noPieces N.region N.seam N.isRegionGluing
      N'.region N'.seam N'.isRegionGluing a a').trans
    (wireActEntry_whole (wires (ring b)) _ (LocalStep.saddle b).entry N.seam N'.seam a a'
      ((sameCurve_isMatching b true).2.2.1 _ _ a) ((sameCurve_isMatching b true).2.2.2.1 _ _ a')
      _ rfl 0 ((map_inHole b true).2.2.1 _ a a'))

/-- **The entry of a saddle that merges two circles** is the class of a pair of pants: the two
parallel strands, closed up around the band to two circles, are reconnected to one circle, and
the entry is the connected cobordism of genus `0` from the two circles to the circle. -/
theorem entry_saddle_band (N : Numbering (band b) (solo (flat b)))
    (N' : Numbering (band b) (solo (turnback b))) (a : N.frame.State) (a' : N'.frame.State) :
    (actStep (band b) (.saddle b) noPieces N N').entry a a' = Cob3l.homMk (whole _ _ 0) :=
  ((band b).actEntry_eq (LocalStep.saddle b).entry noPieces N.region N.seam N.isRegionGluing
      N'.region N'.seam N'.isRegionGluing a a').trans
    (wireActEntry_whole (wires (band b)) _ (LocalStep.saddle b).entry N.seam N'.seam a a'
      ((sameCurve_isMatching b true).2.2.2.2.1 _ _ a)
      ((sameCurve_isMatching b true).2.2.2.2.2 _ _ a') _ rfl 0 ((map_inHole b true).2.2.2 _ a a'))

end Saddle

/-- The number of closed curves without crossings of the record of a composite diagram does
not depend on the numberings: it is that of the wiring diagram with the piece in its hole. -/
theorem loops_composite {s₀ : List Bool} (D : OrientedPlanarArcCode (Fin (0 + 1)) (alone s₀) [])
    (L : OrientedTangleDiagram s₀) {m : ℕ} (J : D.PieceRegion (withActive L noPieces) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L noPieces))) ≃ D.SeamLoop (withActive L noPieces))
    (hJ : D.IsRegionGluing (withActive L noPieces) J) :
    ((D.composite (withActive L noPieces) J ν hJ).numCrossings,
        (D.composite (withActive L noPieces) J ν hJ).arcs.loops) =
      (L.numCrossings + 0,
        (D.toPlanarArcCode.toArcDiagram.subst fun j => (pieces L noPieces j).arcs).loops) :=
  rfl

/-- The frames of these steps: a circle is born in the empty diagram, which becomes a diagram
with one closed curve; the saddle around the ring makes two closed curves of one, and the
saddle around the band one of two. -/
theorem loops_examples (b c : Bool) :
    ((wires island).subst fun j => (pieces empty noPieces j).arcs).loops = 0 ∧
    ((wires island).subst fun j => (pieces (circle c) noPieces j).arcs).loops = 1 ∧
    ((wires (ring b)).subst fun j => (pieces (flat b) noPieces j).arcs).loops = 1 ∧
    ((wires (ring b)).subst fun j => (pieces (turnback b) noPieces j).arcs).loops = 2 ∧
    ((wires (band b)).subst fun j => (pieces (flat b) noPieces j).arcs).loops = 2 ∧
    ((wires (band b)).subst fun j => (pieces (turnback b) noPieces j).arcs).loops = 1 := by
  revert b c
  decide

end Frames

/-- The entries of the steps of the examples of movies: a disk for the birth and for the death
of the circle on the island. -/
theorem entry_birthStep_deathStep (b : Bool) :
    (∀ x x', (birthStep b).entry x x' = Cob3l.homMk (whole _ _ 0)) ∧
    (∀ x x', (deathStep b).entry x x' = Cob3l.homMk (whole _ _ 0)) :=
  ⟨fun x x' => entry_birth b islandEmpty (islandCircle b) x x',
    fun x x' => entry_death b islandEmpty (islandCircle b) x' x⟩

/-- The entries of the steps of the examples of movies: a pair of pants for the saddle that
splits the circle around the ring and for the saddle that merges the two circles around the
band. -/
theorem entry_splitStep_mergeStep (a : Bool) :
    (∀ x x', (splitStep a).entry x x' = Cob3l.homMk (whole _ _ 0)) ∧
    (∀ x x', (mergeStep a).entry x x' = Cob3l.homMk (whole _ _ 0)) :=
  ⟨fun x x' => entry_saddle_ring a (ringFlat a) (ringTurnback a) x x',
    fun x x' => entry_saddle_band a (bandFlat a) (bandTurnback a) x x'⟩

/-! ### The sign of an interaction inside a diagram -/

section Sign

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (f : Entries L L') (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The number of crossings outside the hole `0` that have their `1`-smoothing in a state of the
composite diagram. -/
abbrev outsideHeight : ℕ :=
  ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ)

/-- The morphism that `D` composes from the entry of `f` in the hole `0` and, in every other
hole, from the identity if the two states agree there and from zero if not, between the
identifications of the smoothings of the two composite diagrams with the smoothings composed
from the pieces: no sign. -/
noncomputable abbrev composed :
    Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing a) ⟶
      Cob3l.of ((D.composite (withActive L' T) J' ν' hJ').smoothing a') :=
  Cob3l.homMk (Cobordism.ofRel (D.SameCurve (withActive L T) J ν hJ a)) ≫
    D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
      (X := fun j => Cob3l.of
        ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
      (Y := fun j => Cob3l.of
        ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
      (Fin.cases
        (motive := fun j =>
          Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
            Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
        (f (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0))
        (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
          (pieceState (withActive L T) a j.succ)
          (pieceState (withActive L' T) a' j.succ))) ≫
    Cob3l.homMk (Cobordism.ofRel
      (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))

/-- **No sign.**  When the two local diagrams have together an even number of negative
crossings, or when an even number of crossings outside the small disk have their `1`-smoothing,
the entry that `D` induces is the composed morphism. -/
theorem actEntry_of_even
    (h : Even (L.numNegative + L'.numNegative) ∨ Even (outsideHeight D T J ν hJ a)) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = composed D f T J ν hJ J' ν' hJ' a a' := by
  unfold OrientedPlanarArcCode.actEntry
  rw [Even.neg_one_pow (by rcases h with h | h <;> simp [h]), one_smul]

/-- **The sign.**  When the two local diagrams have together an odd number of negative
crossings and an odd number of crossings outside the small disk have their `1`-smoothing, the
entry that `D` induces is minus the composed morphism. -/
theorem actEntry_of_odd (hn : Odd (L.numNegative + L'.numNegative))
    (hh : Odd (outsideHeight D T J ν hJ a)) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = -composed D f T J ν hJ J' ν' hJ' a a' := by
  unfold OrientedPlanarArcCode.actEntry
  rw [Odd.neg_one_pow (hn.mul hh), neg_one_smul]

/-- The sign that re-signs the cube of a composite diagram, its crossings ordered piece by
piece, to the tensor-product convention of formula (3) of the source: `-1` to the sum over the
pieces of their heights times the numbers of negative crossings of the earlier pieces. -/
def resign (P : ∀ j, OrientedTangleDiagram (withActiveString s₀ ss j))
    (u : ∀ j, (P j).State) : ℤ :=
  (-1) ^ ∑ j, cubeHeight (u j) * ∑ i ∈ Finset.univ.filter (· < j), (P i).numNegative

/-- **Re-signed, the differential of a composite bracket is that of formula (3)**: on the edge
that changes the crossing `c` of the piece `i`, the two re-signings times the sign of the
composite cube are the sign of the edge in the piece times `-1` to the sum of the homological
degrees `h - n` of the earlier pieces, `h` the height and `n` the number of negative crossings
(`h - n` and `h + n` have the same parity). -/
theorem resign_mul_cubeSign
    (u : ∀ j, (pieces L T j).State) (i : Fin (d + 1)) (c : (pieces L T i).Crossing)
    (hc : u i c = false) :
    resign (withActive L T) u *
        resign (withActive L T) (Function.update u i (Function.update (u i) c true)) *
        cubeSign (D.toPlanarArcCode.toArcDiagram.actOrder D.toPlanarArcCode.isRegions.1
          (pieces L T)) (cubeJoin u)
          (cubeJoin (Function.update u i (Function.update (u i) c true))) =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < i),
          (cubeHeight (u l) + (withActive L T l).numNegative)) *
        cubeSign inferInstance (u i) (Function.update (u i) c true) := by
  rw [D.toPlanarArcCode.toArcDiagram.cubeSign_actOrder D.toPlanarArcCode.isRegions.1
    (pieces L T) u i c hc, ← mul_assoc]
  congr 1
  unfold resign
  rw [← pow_add, ← pow_add, Finset.sum_add_distrib]
  set N : Fin (d + 1) → ℕ := fun j =>
    ∑ l ∈ Finset.univ.filter (· < j), (withActive L T l).numNegative with hN
  have h : ∑ j, cubeHeight (Function.update u i (Function.update (u i) c true) j) * N j =
      (∑ j, cubeHeight (u j) * N j) + N i := by
    have : ∀ j, cubeHeight (Function.update u i (Function.update (u i) c true) j) * N j =
        cubeHeight (u j) * N j + if j = i then N j else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, if_pos rfl, cubeHeight_update_true hc, add_mul, one_mul]
      · rw [Function.update_of_ne hj, if_neg hj, add_zero]
    simp [this, Finset.sum_add_distrib]
  rw [h]
  simp only [hN]
  generalize (∑ j, cubeHeight (u j) * _) = S
  rw [show ∀ A B : ℕ, S + (S + A) + B = 2 * S + (B + A) from fun A B => by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- **The entry is that of `D(Ψ, I, …, I)` between the re-signed complexes**: between two states
that agree outside the small disk it is the composed morphism, whose only sign is that of the
re-signing at either end. -/
theorem actEntry_eq_resign_smul
    (h : ∀ j : Fin d, pieceState (withActive L T) a j.succ =
      pieceState (withActive L' T) a' j.succ) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' =
      (resign (withActive L T) (pieceState (withActive L T) a) *
        resign (withActive L' T) (pieceState (withActive L' T) a')) •
          composed D f T J ν hJ J' ν' hJ' a a' := by
  unfold OrientedPlanarArcCode.actEntry
  congr 1
  unfold resign
  rw [← pow_add]
  refine neg_one_pow_congr ?_
  have h0 : ∀ W : Fin (d + 1) → ℕ, ∑ i ∈ Finset.univ.filter (· < (0 : Fin (d + 1))), W i = 0 :=
    fun W => Finset.sum_eq_zero fun x hx =>
      absurd (Finset.mem_filter.1 hx).2 (Fin.not_lt_zero x)
  rw [Fin.sum_univ_succ (f := fun j => cubeHeight (pieceState (withActive L T) a j) * _),
    Fin.sum_univ_succ (f := fun j => cubeHeight (pieceState (withActive L' T) a' j) * _)]
  simp only [h0, mul_zero, zero_add, sum_filter_lt_succ, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  have e0 : (withActive L T 0).numNegative = L.numNegative := rfl
  have e0' : (withActive L' T 0).numNegative = L'.numNegative := rfl
  have es : ∀ l : Fin d, (withActive L T l.succ).numNegative = (T l).numNegative := fun _ => rfl
  have es' : ∀ l : Fin d, (withActive L' T l.succ).numNegative = (T l).numNegative := fun _ => rfl
  have eh : ∀ l : Fin d, cubeHeight (pieceState (withActive L' T) a' l.succ) =
      cubeHeight (pieceState (withActive L T) a l.succ) := fun l => congrArg _ (h l).symm
  simp only [e0, e0', es, es', eh]
  grind

/-- A step that keeps the number of crossings carries no sign: the entries of a third
Reidemeister move, of a birth, of a death and of a saddle inside a diagram are the morphisms
composed from the entries of the interaction in the small disk. -/
theorem entry_act_of_numCrossings_eq (σ : LocalStep L L') (hc : L.numCrossings = L'.numCrossings) :
    MovieStep.entry (.act D σ T J ν hJ J' ν' hJ') a a' =
      composed D σ.entry T J ν hJ J' ν' hJ' a a' :=
  actEntry_of_even D σ.entry T J ν hJ J' ν' hJ' a a'
    (Or.inl ⟨L'.numNegative, congrArg (· + L'.numNegative)
      (MovieSanity.localStep_numNegative σ hc)⟩)

end Sign

section SignMoves

/-- The negative crossings of the two sides of the first and of the second Reidemeister move:
the crossing of the curl `kink b c` is negative iff `b`, and exactly one of the two crossings of
`bigon b c` is negative. -/
theorem numNegative_moves (b c : Bool) :
    (OrientedTangleDiagram.kink b c).numNegative + (OrientedTangleDiagram.strand c).numNegative =
        (if b = true then 1 else 0) ∧
      (OrientedTangleDiagram.bigon b c).numNegative +
        (OrientedTangleDiagram.parallel b c).numNegative = 1 := by
  revert b c
  decide

variable {d : ℕ} {ss : Fin d → List Bool}

/-- **The sign of a first Reidemeister move inside a diagram.**  When a curl with a negative
crossing is removed, the entry of the step is the composed morphism with the sign `(-1)^h`,
where `h` is the number of crossings of the rest of the diagram with their `1`-smoothing; when
the crossing of the curl is positive there is no sign. -/
theorem entry_act_r1 (b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [c, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand c) T))
    (a : N.frame.State) (a' : N'.frame.State) :
    (actStep D (.r1 b c) T N N').entry a a' =
      (if b = true ∧ Odd (outsideHeight D T N.region N.seam N.isRegionGluing a) then -1
        else (1 : ℤ)) •
        composed D (LocalStep.r1 b c).entry T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing a a' := by
  have hn := (numNegative_moves b c).1
  by_cases h : b = true ∧ Odd (outsideHeight D T N.region N.seam N.isRegionGluing a)
  · rw [if_pos h, neg_one_smul]
    exact actEntry_of_odd D _ T N.region N.seam N.isRegionGluing N'.region N'.seam
      N'.isRegionGluing a a' (by rw [hn, if_pos h.1]; exact odd_one) h.2
  · rw [if_neg h, one_smul]
    refine actEntry_of_even D _ T N.region N.seam N.isRegionGluing N'.region N'.seam
      N'.isRegionGluing a a' ?_
    by_cases hb : b = true
    · exact Or.inr (Nat.not_odd_iff_even.1 fun ho => h ⟨hb, ho⟩)
    · exact Or.inl (by rw [hn, if_neg hb]; exact ⟨0, rfl⟩)

/-- **The sign of a second Reidemeister move inside a diagram.**  One of the two crossings that
disappear is negative, whatever the directions of the two strands: the entry of the step is the
composed morphism with the sign `(-1)^h`, where `h` is the number of crossings of the rest of
the diagram with their `1`-smoothing. -/
theorem entry_act_r2 (b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [b, c, !c, !b] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel b c) T))
    (a : N.frame.State) (a' : N'.frame.State) :
    (actStep D (.r2 b c) T N N').entry a a' =
      (-1 : ℤ) ^ outsideHeight D T N.region N.seam N.isRegionGluing a •
        composed D (LocalStep.r2 b c).entry T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing a a' := by
  have hn := (numNegative_moves b c).2
  change (-1 : ℤ) ^ (((OrientedTangleDiagram.bigon b c).numNegative +
    (OrientedTangleDiagram.parallel b c).numNegative) *
      outsideHeight D T N.region N.seam N.isRegionGluing a) • _ = _
  rw [hn, one_mul]

end SignMoves

/-! ### The local interactions, closed up -/

section Closed

set_option maxRecDepth 100000 in
/-- The disks of a birth and of a death are connected surfaces of genus `0`: the entry of the
birth of a circle is the class of the connected cobordism of genus `0` from the empty smoothing
to the circle, and the entry of its death the class of the one back. -/
theorem entry_birth_death (b : Bool) (a : empty.State) (a' : (circle b).State) :
    (LocalStep.birth b).entry a a' = Cob3l.homMk (whole _ _ 0) ∧
      (LocalStep.death b).entry a' a = Cob3l.homMk (whole _ _ 0) := by
  constructor <;> refine congrArg Cob3l.homMk ?_ <;> revert a a' <;> cases b <;> decide +kernel

variable {s₀ : List Bool}

/-- The smoothing in the only hole of a wiring diagram with one hole. -/
abbrev soloSmoothing (O : Smoothing s₀.length) : ∀ j : Fin (0 + 1), Smoothing (alone s₀ j).length :=
  Fin.cases O fun j => j.elim0

/-- The cobordism in the only hole of a wiring diagram with one hole. -/
abbrev soloCob {O O' : Smoothing s₀.length} (C : Cobordism O O') :
    ∀ j, Cobordism (soloSmoothing O j) (soloSmoothing O' j) :=
  Fin.cases C fun j => j.elim0

/-- The morphism in the only hole of a wiring diagram with one hole. -/
abbrev soloHom {O O' : Smoothing s₀.length} (g : Cob3l.of O ⟶ Cob3l.of O') :
    ∀ j, Cob3l.of (soloSmoothing O j) ⟶ Cob3l.of (soloSmoothing O' j) :=
  Fin.cases g fun j => j.elim0

/-- A wiring diagram with one hole takes the class of a cobordism to the class of the surface
glued from it. -/
theorem coblMap_soloHom (D : OneHoleDiagram s₀) (hD : D.IsDrawable) {O O' : Smoothing s₀.length}
    (C : Cobordism O O') :
    D.coblMap hD (soloHom (Cob3l.homMk C)) = Cob3l.homMk (D.map (soloCob C)) :=
  (congrArg (D.coblMap hD) (funext fun j => Fin.cases rfl (fun j => j.elim0) j)).trans
    (coblMap_homMk D hD (soloCob C))

set_option maxRecDepth 100000 in
/-- The saddle cobordism, closed up around the ring and around the band, is a connected surface
of genus `0`. -/
theorem map_soloCob_saddle (b : Bool) (s : (flat b).State) (s' : (turnback b).State) :
    (wires (ring b)).map (soloCob (O := (flat b).smoothing s) (O' := (turnback b).smoothing s')
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = whole _ _ 0 ∧
    (wires (band b)).map (soloCob (O := (flat b).smoothing s) (O' := (turnback b).smoothing s')
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = whole _ _ 0 := by
  revert s s'
  cases b <;> decide +kernel

/-- **The saddle, closed up.**  The arcs of `ring b` close the two parallel strands up to one
circle and the two strands that turn back to two circles; the morphism that this diagram
composes from the entry of the saddle is the class of a pair of pants, the connected cobordism
of genus `0` from the one circle to the two circles. -/
theorem saddle_closed (b : Bool) (s : (flat b).State) (s' : (turnback b).State) :
    (wires (ring b)).coblMap (ring b).toPlanarArcCode.isRegions.1
      (soloHom ((LocalStep.saddle b).entry s s')) = Cob3l.homMk (whole _ _ 0) :=
  (coblMap_soloHom _ _ _).trans (congrArg Cob3l.homMk (map_soloCob_saddle b s s').1)

/-- The arcs of `band b` close the two parallel strands up to two circles and the two strands
that turn back to one circle; the morphism that this diagram composes from the entry of the
saddle is the class of a pair of pants, from the two circles to the one circle. -/
theorem saddle_closed_band (b : Bool) (s : (flat b).State) (s' : (turnback b).State) :
    (wires (band b)).coblMap (band b).toPlanarArcCode.isRegions.1
      (soloHom ((LocalStep.saddle b).entry s s')) = Cob3l.homMk (whole _ _ 0) :=
  (coblMap_soloHom _ _ _).trans (congrArg Cob3l.homMk (map_soloCob_saddle b s s').2)

end Closed

/-! ### The morphism induced by a planar arc diagram -/

section ActEntry

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (f : Entries L L') (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **A morphism induces a morphism.**  If the entries `f` between the smoothings of `L` and of
`L'` commute with the differentials of the two brackets, then the entries that `D` induces
commute with the differentials of the brackets of the two composite diagrams: with the sign
`(-1)^(n * h)` they are the entries of a chain map. -/
theorem isChainMap_actEntry (hf : IsChainMap L L' f) :
    IsChainMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
      (D.actEntry f T J ν hJ J' ν' hJ') :=
  D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf

/-- **The identity induces the identity**, `D(I, …, I) = I`: from the entries of the identity of
the bracket of `L`, with the same numberings on both sides, `D` induces the entries of the
identity of the bracket of the composite diagram. -/
theorem actEntry_identity (a a' : (D.composite (withActive L T) J ν hJ).State) :
    D.actEntry (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T J ν hJ J ν hJ
        a a' =
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a a' :=
  D.actEntry_cubeDelta T J ν hJ a a'

/-- The entry that `D` induces between two states that differ at a crossing outside the small
disk is zero, and zero entries induce zero entries. -/
theorem actEntry_eq_zero (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    (∀ j : Fin d, pieceState (withActive L T) a j.succ ≠ pieceState (withActive L' T) a' j.succ →
      D.actEntry f T J ν hJ J' ν' hJ' a a' = 0) ∧
    D.actEntry (fun (b : L.State) (b' : L'.State) =>
      (0 : Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))) T J ν hJ J' ν' hJ' a a' = 0 :=
  ⟨fun _ h => D.actEntry_eq_zero_of_ne f T J ν hJ J' ν' hJ' a a' h,
    D.actEntry_zero T J ν hJ J' ν' hJ' a a'⟩

end ActEntry

section Left

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- **Closed curves that are identified have the same region on their left.**  A closed curve
without crossings of the composite diagram has on its left, in the numbering `J` of the regions,
the region on the left of the closed arc of `D` with which it is identified; or the region on
the left of the closed curve of a piece with which it is identified; or the region on the left
of an arc of `D` that the composed curve with which it is identified runs through. -/
theorem left_of_sameCurve (a : (D.composite T J ν hJ).State)
    (n : Fin (D.composite T J ν hJ).arcs.loops) :
    (∀ l, D.SameCurve T J ν hJ a (Sum.inl n) (Sum.inl l) →
      (D.composite T J ν hJ).left n = J (Sum.inl (D.left l))) ∧
    (∀ i l, D.SameCurve T J ν hJ a (Sum.inl n) (Sum.inr (Sum.inl ⟨i, Sum.inl l⟩)) →
      (D.composite T J ν hJ).left n = J (Sum.inr ⟨i, (T i).left l⟩)) ∧
    ∀ δ, D.SameCurve T J ν hJ a (Sum.inl n) (Sum.inr (Sum.inr δ)) →
      ∃ z, Quotient.mk _ (Sum.inl z) = δ.1 ∧
        (D.composite T J ν hJ).left n = (D.arcSides T J (Sum.inl z)).2 := by
  have key : ∀ k, n = (D.loopKind T ν).symm k →
      (D.composite T J ν hJ).left n = Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (D.left l₀)))
        fun y => J (Sum.inr ⟨y.1, (T y.1).left y.2⟩))
        (fun c => (OrientedPlanarArcCode.seamCrossing hJ c).2) k := by
    intro k hk
    rw [← (D.loopKind T ν).eq_symm_apply.1 hk]
    rfl
  refine ⟨fun l h => key (Sum.inl (Sum.inl l)) (Fin.ext h),
    fun i l h => key (Sum.inl (Sum.inr ⟨i, l⟩)) (Fin.ext h), fun δ h => ?_⟩
  obtain ⟨q, z, hn, hz, hδ⟩ := h
  exact ⟨z, hδ, (key (Sum.inr (ν q)) (Fin.ext (hn.trans (congrArg (fun x : Fin _ =>
      D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (T i).arcs.loops + (x : ℕ))
      (ν.symm_apply_apply q).symm)))).trans
    (congrArg (fun c => (Quotient.lift (D.arcSides T J)
      (fun _ _ h => OrientedPlanarArcCode.arcSides_eq_of_curveSetoid hJ h) c).2) hz.symm)⟩

end Left

/-- The entries of every step of a movie commute with the differentials of the brackets of the
diagram before the step and of the diagram after it. -/
theorem isChainMap_entry_movieStep {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) :
    IsChainMap X Y σ.entry :=
  σ.isChainMap_entry

/-! ### Interactions beside a closed curve -/

section Beside

open MovieSanity (aroundPair aroundRegion soloRegion numberingOfList loopData counts
  relabelCrossingless viaPerm)

/-- The number of a closed curve without crossings of a smoothing of a tangle diagram, if it is
one of the first `m` of them. -/
def firstLoops {k : ℕ} {X : TangleDiagram k} {s : X.State} (m : ℕ) :
    (X.smoothing s).Loop → Option ℕ :=
  Sum.elim (fun n => if (n : ℕ) < m then some (n : ℕ) else none) fun _ => none

/-- The cobordism of genus `0` between smoothings of two tangle diagrams that consists of a
cylinder over each of the first `m` closed curves without crossings, from the curve `n` of the
first diagram to the curve `n` of the second one, and of one more component, through the
boundary points and all the other curves. -/
def besideCylinders {k : ℕ} {X Y : TangleDiagram k} {s : X.State} {s' : Y.State} (m : ℕ) :
    Cobordism (X.smoothing s) (Y.smoothing s') :=
  Cobordism.ofLabel (Sum.elim (fun _ => none) (Sum.elim (firstLoops m) (firstLoops m)))
    (fun _ => rfl) fun _ => rfl

/-- The number of a loop of a smoothing composed by an arc diagram, if the loop is a closed arc
of the arc diagram. -/
def closedArc {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {D : ArcDiagram ι ks k} {O : ∀ i, Smoothing (ks i)} : (D.smoothing O).Loop → Option ℕ :=
  Sum.elim (fun n => some (n : ℕ)) fun _ => none

/-- The cobordism of genus `0` between two smoothings composed by one arc diagram that consists
of a cylinder over each closed arc of the arc diagram and of one more component, through the
boundary points and all the other curves. -/
def arcCylinders {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {D : ArcDiagram ι ks k} {O O' : ∀ i, Smoothing (ks i)} :
    Cobordism (D.smoothing O) (D.smoothing O') :=
  Cobordism.ofLabel (Sum.elim (fun _ => none) (Sum.elim closedArc closedArc))
    (fun _ => rfl) fun _ => rfl

/-- Product cobordisms of one-to-one matchings before and after the cobordism of a labelling of
the ports give the cobordism of the labelling read along the matchings. -/
theorem ofRel_comp_ofLabel_comp_ofRel {O₁ O₂ O₃ O₄ : Smoothing 0} {Λ : Type} [DecidableEq Λ]
    {R : O₁.Loop → O₂.Loop → Prop} {R' : O₄.Loop → O₃.Loop → Prop} (hR : IsMatching R)
    (hR' : IsMatching R') (u : Port O₂ O₃ → Λ) (v : Port O₁ O₄ → Λ)
    (hu : ∀ i, u (Sum.inl i) = u (Sum.inl (O₂.pair i)))
    (hu' : ∀ i, u (Sum.inl i) = u (Sum.inl (O₃.pair i)))
    (hv : ∀ i, v (Sum.inl i) = v (Sum.inl (O₁.pair i)))
    (hv' : ∀ i, v (Sum.inl i) = v (Sum.inl (O₄.pair i)))
    (h : ∀ l l', R l l' → v (Sum.inr (Sum.inl l)) = u (Sum.inr (Sum.inl l')))
    (h' : ∀ l l', R' l l' → v (Sum.inr (Sum.inr l)) = u (Sum.inr (Sum.inr l'))) :
    Cob3l.homMk (Cobordism.ofRel R) ≫ Cob3l.homMk (Cobordism.ofLabel u hu hu') ≫
        Cob3l.homMk (Cobordism.ofRel fun y x => R' x y) =
      Cob3l.homMk (Cobordism.ofLabel v hv hv') := by
  obtain ⟨f, hf⟩ := exists_equiv_of_matching hR
  obtain ⟨f', hf'⟩ := exists_equiv_of_matching hR'
  rw [ofRel_eq_ofIso R f hf, ofRel_eq_ofIso (fun y x => R' x y) f'.symm
      (fun l l' => (hf' l' l).trans
        ⟨fun h => f'.symm_apply_eq.2 h.symm, fun h => (f'.symm_apply_eq.1 h).symm⟩),
    Cob3l.homMk_comp, Cob3l.homMk_comp, Cobordism.comp_ofIso, Cobordism.ofIso_comp]
  have e : ∀ l, v (Sum.inr (Sum.inl l)) = u (Sum.inr (Sum.inl (f l))) := fun l =>
    h l (f l) ((hf l (f l)).2 rfl)
  have e' : ∀ l, v (Sum.inr (Sum.inr l)) = u (Sum.inr (Sum.inr (f' l))) := fun l =>
    h' l (f' l) ((hf' l (f' l)).2 rfl)
  refine congrArg Cob3l.homMk (Cobordism.ext' (fun x y => ?_) (fun _ => rfl) rfl)
  rcases x with q | l | l
  · exact q.elim0
  · rcases y with q | m | m
    · exact q.elim0
    · change u (Sum.inr (Sum.inl (f l))) = u (Sum.inr (Sum.inl (f m))) ↔ v _ = v _
      rw [e l, e m]
    · change u (Sum.inr (Sum.inl (f l))) = u (Sum.inr (Sum.inr (f' m))) ↔ v _ = v _
      rw [e l, e' m]
  · rcases y with q | m | m
    · exact q.elim0
    · change u (Sum.inr (Sum.inr (f' l))) = u (Sum.inr (Sum.inl (f m))) ↔ v _ = v _
      rw [e' l, e m]
    · change u (Sum.inr (Sum.inr (f' l))) = u (Sum.inr (Sum.inr (f' m))) ↔ v _ = v _
      rw [e' l, e' m]

section OneHole

variable {s₀ : List Bool} (D : OneHoleDiagram s₀)

/-- In every state and for every order of the composed curves, the closed arcs of the wiring
diagram `D` with one hole are the first `m` closed curves without crossings of the diagram that
`D` composes from the piece `L`, in their order: the closed curve `n < m` is the closed arc
`n`, and no other closed curve is a closed arc of `D`. -/
abbrev ClosedArcsFirst (D : OneHoleDiagram s₀) (L : OrientedTangleDiagram s₀) (m : ℕ) : Prop :=
  ∀ (hD : D.IsDrawable) (ν : SeamOrder D L) (s : (filled D hD L).State)
    (l : ((filled D hD L).smoothing s).Loop) (l' : (holeSmoothing D hD s).Loop),
    D.SameCurve (pieces L noPieces) ν s l l' → firstLoops m l = closedArc l'

variable (hD : D.IsDrawable) {L L' : OrientedTangleDiagram s₀} (m : Entries L L')
  (ν : SeamOrder D L) (ν' : SeamOrder D L')
  (a : (filled D hD L).State) (a' : (filled D hD L').State)

/-- The entry that a wiring diagram with one hole induces from the class of a cobordism which it
composes to a cylinder over each of its closed arcs and one more component of genus `0`, when
the curves are matched one to one and the closed arcs are the first `k` closed curves of the two
composite diagrams: the class of the cobordism made of the cylinders over the first `k` closed
curves and of one more component of genus `0`. -/
theorem wireActEntry_besideCylinders (hν : IsMatching (D.SameCurve (pieces L noPieces) ν a))
    (hν' : IsMatching (D.SameCurve (pieces L' noPieces) ν' a'))
    (C : Cobordism (L.smoothing (holeState D hD a)) (L'.smoothing (holeState D hD a')))
    (hm : m (holeState D hD a) (holeState D hD a') = Cob3l.homMk C) (k : ℕ)
    (hC : D.map (inHole D hD a a' C) = arcCylinders) (hk : ClosedArcsFirst D L k)
    (hk' : ClosedArcsFirst D L' k) :
    wireActEntry D hD m noPieces ν ν' a a' = Cob3l.homMk (besideCylinders k) := by
  rw [wireActEntry_homMk D hD m ν ν' a a' C hm, hC]
  exact ofRel_comp_ofLabel_comp_ofRel hν hν' _ _ _ _ _ _ (hk hD ν a) (hk' hD ν' a')

end OneHole

/-- The planar arc diagram with one hole, which carries no marked point, and one closed arc
beside the hole, which runs counterclockwise: the region `0` borders the hole, the outer circle
and the closed arc, and the region `1` is the inside of the closed arc. -/
def pond : OrientedPlanarArcCode (Fin (0 + 1)) (alone []) [] :=
  .mk (.mk { pair := aroundPair (s₀ := []) id, loops := 1 } 2 (fun _ => 0) (fun _ => 0)
    fun _ => s(0, 1)) (fun _ => (1 : Fin 2)) fun _ => Sym2.mem_mk_right _ _

/-- The planar arc diagram `ring a` with one more arc, a closed arc beside the hole and the two
arcs, which runs counterclockwise: it lies in the region `2`, and the region `3` is its
inside. -/
def ringPond (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, !a, a, !a]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [a, !a, a, !a]) ![1, 0, 3, 2]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 1 } 4 (aroundRegion (s₀ := [a, !a, a, !a]) ![2, 0, 2, 1]) (fun _ => 2)
    fun _ => s(2, 3)) (fun _ => (3 : Fin 4)) fun _ => Sym2.mem_mk_right _ _

set_option synthInstance.maxSize 1024 in
/-- The empty diagram in the hole of the pond: the regions are those of the pond. -/
def pondEmpty : Numbering pond (solo empty) :=
  .mk 2 (soloRegion pond empty id fun _ => 0)
    (numberingOfList [] List.nodup_nil (by decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel)

set_option synthInstance.maxSize 1024 in
/-- The circle in the hole of the pond: the regions `0` and `1` are those of the pond, and the
region `2` is the inside of the circle. -/
def pondCircle (c : Bool) : Numbering pond (solo (circle c)) :=
  .mk 3 (soloRegion pond (circle c) ![0, 1] ![0, 2])
    (numberingOfList [] List.nodup_nil (by cases c <;> decide +kernel))
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases c <;> decide +kernel)

/-- The closed curves of the pond with the empty diagram and with the circle in its hole: the
closed curve `0` is the closed arc of the pond, which separates the regions `0` and `1` and has
its inside on its left, before and after the birth of the circle; and the closed curve `1` is
the circle, which separates the region `0` from its inside, the region `2`, and has its inside
on its left iff `c`. -/
theorem loopData_pond (c : Bool) :
    loopData pondEmpty.frame = (2, 0, [(s(0, 1), 1)]) ∧
    loopData (pondCircle c).frame = (3, 0, [(s(0, 1), 1), (s(0, 2), if c then 2 else 0)]) := by
  cases c <;> decide +kernel

/-- The numbers of crossings and of closed curves of the diagrams in these arc diagrams: the
closed arc alone, the closed arc and the circle, and the closed arc beside the one circle and
beside the two circles that the strands make up with the two arcs of the ring. -/
theorem count_beside (b c : Bool) :
    counts pond (solo empty) = (0, 1) ∧ counts pond (solo (circle c)) = (0, 2) ∧
    counts (ringPond b) (solo (flat b)) = (0, 2) ∧
    counts (ringPond b) (solo (turnback b)) = (0, 3) := by
  cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- In the pond, too, the closed curves of a composite diagram are matched one to one with the
closed curves composed from the pieces; and the closed arc of the pond is the closed curve `0`,
before the circle of the piece. -/
theorem sameCurve_pond (c : Bool) :
    AllMatched (wires pond) empty ∧ AllMatched (wires pond) (circle c) ∧
    ClosedArcsFirst (wires pond) empty 1 ∧ ClosedArcsFirst (wires pond) (circle c) 1 := by
  cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Around the ring beside a closed arc, too, the closed curves of a composite diagram are
matched one to one with the closed curves composed from the pieces, whatever the order of the
composed curves; and the closed arc is the closed curve `0`, before the circles made of arcs of
the arc diagram and of the piece. -/
theorem sameCurve_ringPond (b : Bool) :
    AllMatched (wires (ringPond b)) (flat b) ∧ AllMatched (wires (ringPond b)) (turnback b) ∧
    ClosedArcsFirst (wires (ringPond b)) (flat b) 1 ∧
    ClosedArcsFirst (wires (ringPond b)) (turnback b) 1 := by
  cases b <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The cup, placed into the pond, gives a cylinder over the closed arc together with a disk
bounded by the circle. -/
theorem map_inHole_pond (c : Bool) :
    ∀ hD a a', (wires pond).map (inHole (L := empty) (L' := circle c) (wires pond) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = arcCylinders := by
  cases c <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The cap, placed into the pond, gives a cylinder over the closed arc together with a disk
bounded by the circle. -/
theorem map_inHole_pond' (c : Bool) :
    ∀ hD a a', (wires pond).map (inHole (L := circle c) (L' := empty) (wires pond) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = arcCylinders := by
  cases c <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The saddle, placed into the ring beside a closed arc, gives a cylinder over the closed arc
together with a pair of pants between the one circle and the two circles around the ring. -/
theorem map_inHole_ringPond (b : Bool) :
    ∀ hD a a', (wires (ringPond b)).map (inHole (L := flat b) (L' := turnback b)
      (wires (ringPond b)) hD a a'
      (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))) = arcCylinders := by
  cases b <;> decide +kernel

section Pond

variable (c : Bool) (N : Numbering pond (solo empty)) (N' : Numbering pond (solo (circle c)))
  (a : N.frame.State) (a' : N'.frame.State)

/-- **The morphism that an arc diagram with a closed arc induces from the birth of a circle**:
in the pond, whatever the numberings `N` and `N'` of the regions and of the closed curves of the
two composite diagrams, the entry that the pond induces from the entries of the birth is the
class of the cylinder over the closed curve `0`, the closed arc of the pond, together with a
disk bounded by the other closed curve of the second diagram, the new circle. -/
theorem actEntry_birth_pond :
    pond.actEntry (LocalStep.birth c).entry noPieces N.region N.seam N.isRegionGluing N'.region
        N'.seam N'.isRegionGluing a a' = Cob3l.homMk (besideCylinders 1) :=
  (pond.actEntry_eq (LocalStep.birth c).entry noPieces N.region N.seam N.isRegionGluing
      N'.region N'.seam N'.isRegionGluing a a').trans
    (wireActEntry_besideCylinders (wires pond) _ (LocalStep.birth c).entry N.seam N'.seam a a'
      ((sameCurve_pond c).1 _ _ a) ((sameCurve_pond c).2.1 _ _ a') _ rfl 1
      (map_inHole_pond c _ a a') (sameCurve_pond c).2.2.1 (sameCurve_pond c).2.2.2)

/-- **The entry of the birth of a circle beside a closed curve** is the class of the cylinder
over that curve, the closed curve `0` before and after the birth, together with a disk bounded
by the new circle. -/
theorem entry_birth_pond :
    (actStep pond (.birth c) noPieces N N').entry a a' = Cob3l.homMk (besideCylinders 1) :=
  actEntry_birth_pond c N N' a a'

/-- **The entry of the death of a circle beside a closed curve** is the class of the cylinder
over that curve together with a disk bounded by the circle that dies. -/
theorem entry_death_pond :
    (actStep pond (.death c) noPieces N' N).entry a' a = Cob3l.homMk (besideCylinders 1) :=
  (pond.actEntry_eq (LocalStep.death c).entry noPieces N'.region N'.seam N'.isRegionGluing
      N.region N.seam N.isRegionGluing a' a).trans
    (wireActEntry_besideCylinders (wires pond) _ (LocalStep.death c).entry N'.seam N.seam a' a
      ((sameCurve_pond c).2.1 _ _ a') ((sameCurve_pond c).1 _ _ a) _ rfl 1
      (map_inHole_pond' c _ a' a) (sameCurve_pond c).2.2.2 (sameCurve_pond c).2.2.1)

end Pond

/-- **The entry of a saddle that splits a circle beside a closed curve**: the two parallel
strands, closed up around the ring to one circle, are reconnected to two circles beside the
closed arc of the arc diagram, and the entry is the class of the cylinder over the closed curve
`0`, the closed arc, together with a pair of pants between the one circle and the two
circles, whatever the numberings of the regions and the order of the circles. -/
theorem entry_saddle_ringPond (b : Bool) (N : Numbering (ringPond b) (solo (flat b)))
    (N' : Numbering (ringPond b) (solo (turnback b))) (a : N.frame.State) (a' : N'.frame.State) :
    (actStep (ringPond b) (.saddle b) noPieces N N').entry a a' =
      Cob3l.homMk (besideCylinders 1) :=
  ((ringPond b).actEntry_eq (LocalStep.saddle b).entry noPieces N.region N.seam
      N.isRegionGluing N'.region N'.seam N'.isRegionGluing a a').trans
    (wireActEntry_besideCylinders (wires (ringPond b)) _ (LocalStep.saddle b).entry N.seam
      N'.seam a a' ((sameCurve_ringPond b).1 _ _ a) ((sameCurve_ringPond b).2.1 _ _ a') _ rfl 1
      (map_inHole_ringPond b _ a a') (sameCurve_ringPond b).2.2.1
      (sameCurve_ringPond b).2.2.2)

set_option maxRecDepth 100000 in
/-- **The birth of a circle beside a closed curve under Khovanov's topological field theory**,
for the numberings of `loopData_pond`: the closed arc of the pond, the closed curve `0`, keeps
its basis vector, and the new circle, the closed curve `1`, gets the basis vector `v₊`.  From
the state in which the closed arc carries `v₊` the only nonzero coefficient is `1`, at the
state in which both curves carry `v₊`; from the state in which it carries `v₋` the only nonzero
coefficient is `1`, at the state in which the closed curve `0` alone carries `v₋`. -/
theorem khovanovCoeff_entry_birth_pond (c : Bool) (x : pondEmpty.frame.State)
    (x' : (pondCircle c).frame.State) (S' : Finset ((pondCircle c).frame.smoothing x').Loop) :
    Cob3l.khovanovCoeff ((actStep pond (.birth c) noPieces pondEmpty (pondCircle c)).entry x x')
        ∅ S' = (if S' = ∅ then 1 else 0) ∧
      Cob3l.khovanovCoeff ((actStep pond (.birth c) noPieces pondEmpty (pondCircle c)).entry x x')
        Finset.univ S' = if S'.image (firstLoops 1) = {some 0} then 1 else 0 := by
  rw [entry_birth_pond, Cob3l.khovanovCoeff_homMk, Cob3l.khovanovCoeff_homMk]
  revert x x' S'
  cases c <;> decide +kernel

/-- The closed arc of the pond and the circle in its hole are the two circles made of the
parallel strands and the band, when all of them run counterclockwise: a relabelling step. -/
def pondToBand : MovieStep (pondCircle true).frame (bandFlat true).frame :=
  relabelCrossingless (by decide +kernel) (by decide +kernel)
    (viaPerm 2 (by decide +kernel) (by decide +kernel) 1) (viaPerm 3 rfl rfl 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The circle made of the strands that turn back and the band is the closed arc of the pond:
a relabelling step. -/
def bandToPond : MovieStep (bandTurnback true).frame pondEmpty.frame :=
  relabelCrossingless (by decide +kernel) (by decide +kernel)
    (viaPerm 1 (by decide +kernel) (by decide +kernel) 1) (viaPerm 2 rfl rfl 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The closed arc of the pond is the circle made of the parallel strands and the ring, when
both run counterclockwise: a relabelling step. -/
def pondToRing : MovieStep pondEmpty.frame (ringFlat false).frame :=
  relabelCrossingless (by decide +kernel) (by decide +kernel)
    (viaPerm 1 (by decide +kernel) (by decide +kernel) 1) (viaPerm 2 rfl rfl 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two circles made of the strands that turn back and the ring are the closed arc of the
pond and the circle in its hole, when all of them run counterclockwise: a relabelling step. -/
def ringToPond : MovieStep (ringTurnback false).frame (pondCircle true).frame :=
  relabelCrossingless (by decide +kernel) (by decide +kernel)
    (viaPerm 2 (by decide +kernel) (by decide +kernel) 1) (viaPerm 3 rfl rfl 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The cylinder over the closed arc of the pond together with the disk bounded by the circle,
glued to the connected cobordism of genus `0` between the two closed curves and the closed arc
alone, in either order, is the product cobordism: the disk and the pair of pants make up a
cylinder. -/
theorem besideCylinders_comp_whole :
    ∀ (x : pondEmpty.frame.State) (x' : (pondCircle true).frame.State),
      (besideCylinders 1 : Cobordism (pondEmpty.frame.smoothing x)
          ((pondCircle true).frame.smoothing x')).comp
        (whole _ (pondEmpty.frame.smoothing x) 0) = Cobordism.id _ ∧
      (whole (pondEmpty.frame.smoothing x) ((pondCircle true).frame.smoothing x') 0).comp
        (besideCylinders 1) = Cobordism.id _ := by
  decide +kernel

/-- **The movie move MM11**, closed up: a circle is born beside a closed curve and merges with
it.  The entries of the four steps, the birth beside the closed arc of the pond, a relabelling,
the saddle that merges the two circles around the band, and a relabelling, compose to the
identity: the disk of the birth and the pair of pants of the saddle make up a cylinder over the
closed curve. -/
theorem entry_birth_merge (x : pondEmpty.frame.State) (x₁ : (pondCircle true).frame.State)
    (x₂ : (bandFlat true).frame.State) (x₃ : (bandTurnback true).frame.State) :
    (actStep pond (.birth true) noPieces pondEmpty (pondCircle true)).entry x x₁ ≫
      pondToBand.entry x₁ x₂ ≫ (mergeStep true).entry x₂ x₃ ≫ bandToPond.entry x₃ x = 𝟙 _ := by
  have h₁ : ∃ b : ((pondCircle true).frame.smoothing x₁).Iso ((bandFlat true).frame.smoothing x₂),
      pondToBand.entry x₁ x₂ = Cob3l.homMk (Cobordism.ofIso b) :=
    (relabelEntry_of_crossingless _ _ _ (by decide +kernel) (by decide +kernel) x₁ x₂).imp
      fun _ hb => hb.1
  have h₂ : ∃ b : ((bandTurnback true).frame.smoothing x₃).Iso (pondEmpty.frame.smoothing x),
      bandToPond.entry x₃ x = Cob3l.homMk (Cobordism.ofIso b) :=
    (relabelEntry_of_crossingless _ _ _ (by decide +kernel) (by decide +kernel) x₃ x).imp
      fun _ hb => hb.1
  obtain ⟨b₁, h₁⟩ := h₁
  obtain ⟨b₂, h₂⟩ := h₂
  have e₂ : Cob3l.homMk (whole ((bandFlat true).frame.smoothing x₂) _ 0) ≫
      Cob3l.homMk (Cobordism.ofIso b₂) = Cob3l.homMk (whole _ _ 0) := whole_comp_ofIso b₂ 0 0
  have e₁ : Cob3l.homMk (Cobordism.ofIso b₁) ≫
      Cob3l.homMk (whole _ (pondEmpty.frame.smoothing x) 0) = Cob3l.homMk (whole _ _ 0) :=
    ofIso_comp_whole b₁ 0 0
  rw [entry_birth_pond, h₁, (entry_splitStep_mergeStep true).2 x₂ x₃, h₂, e₂, e₁,
    Cob3l.homMk_comp, (besideCylinders_comp_whole x x₁).1, Cob3l.homMk_id]

/-- **The movie move MM11 upside down**, closed up: a closed curve splits off a circle, which
dies.  The entries of the four steps, a relabelling, the saddle that splits the circle around
the ring, a relabelling, and the death beside the closed arc of the pond, compose to the
identity. -/
theorem entry_split_death (x : pondEmpty.frame.State) (x₁ : (ringFlat false).frame.State)
    (x₂ : (ringTurnback false).frame.State) (x₃ : (pondCircle true).frame.State) :
    pondToRing.entry x x₁ ≫ (splitStep false).entry x₁ x₂ ≫ ringToPond.entry x₂ x₃ ≫
      (actStep pond (.death true) noPieces (pondCircle true) pondEmpty).entry x₃ x = 𝟙 _ := by
  have h₁ : ∃ b : (pondEmpty.frame.smoothing x).Iso ((ringFlat false).frame.smoothing x₁),
      pondToRing.entry x x₁ = Cob3l.homMk (Cobordism.ofIso b) :=
    (relabelEntry_of_crossingless _ _ _ (by decide +kernel) (by decide +kernel) x x₁).imp
      fun _ hb => hb.1
  have h₂ : ∃ b : ((ringTurnback false).frame.smoothing x₂).Iso
        ((pondCircle true).frame.smoothing x₃),
      ringToPond.entry x₂ x₃ = Cob3l.homMk (Cobordism.ofIso b) :=
    (relabelEntry_of_crossingless _ _ _ (by decide +kernel) (by decide +kernel) x₂ x₃).imp
      fun _ hb => hb.1
  obtain ⟨b₁, h₁⟩ := h₁
  obtain ⟨b₂, h₂⟩ := h₂
  have e₂ : Cob3l.homMk (whole ((ringFlat false).frame.smoothing x₁) _ 0) ≫
      Cob3l.homMk (Cobordism.ofIso b₂) = Cob3l.homMk (whole _ _ 0) := whole_comp_ofIso b₂ 0 0
  have e₁ : Cob3l.homMk (Cobordism.ofIso b₁) ≫
      Cob3l.homMk (whole _ ((pondCircle true).frame.smoothing x₃) 0) =
        Cob3l.homMk (whole _ _ 0) :=
    ofIso_comp_whole b₁ 0 0
  rw [h₁, (entry_splitStep_mergeStep false).1 x₁ x₂, h₂, entry_death_pond,
    ← Category.assoc (Cob3l.homMk (whole _ _ 0)), e₂, ← Category.assoc, e₁, Cob3l.homMk_comp,
    (besideCylinders_comp_whole x x₃).2, Cob3l.homMk_id]

end Beside

/-! ### The birth of a circle beside a piece that holds a circle -/

section TwoPieces

/-- The entry that a wiring diagram induces from the class of a cobordism in its hole `0`, when
the identities of the pieces in the other holes are classes of cobordisms too and no crossing of
the two diagrams in the hole `0` is negative: the class of the cobordism that the wiring diagram
composes, between the product cobordisms along the same curves. -/
theorem wireActEntry_homMk_map {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
      ([] : List Bool).length)
    (hD : D.IsDrawable) {L L' : OrientedTangleDiagram s₀} (m : Entries L L')
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
      D.SubstLoop fun j => (pieces L T j).arcs)
    (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
      D.SubstLoop fun j => (pieces L' T j).arcs)
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State)
    (h0 : L.numNegative + L'.numNegative = 0)
    (C : ∀ j, Cobordism ((pieces L T j).smoothing (D.pieceState (pieces L T) a j))
      ((pieces L' T j).smoothing (D.pieceState (pieces L' T) a' j)))
    (hm : m (D.pieceState (pieces L T) a 0) (D.pieceState (pieces L' T) a' 0) =
      Cob3l.homMk (C 0))
    (hT : ∀ j : Fin d, cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
      (D.pieceState (pieces L T) a j.succ) (D.pieceState (pieces L' T) a' j.succ) =
        Cob3l.homMk (C j.succ)) :
    wireActEntry D hD m T ν ν' a a' =
      Cob3l.homMk (Cobordism.ofRel (D.SameCurve (pieces L T) ν a)) ≫
        Cob3l.homMk (D.map C) ≫
        Cob3l.homMk (Cobordism.ofRel (Function.swap (D.SameCurve (pieces L' T) ν' a'))) := by
  unfold wireActEntry
  rw [h0, zero_mul, pow_zero, one_smul, ← coblMap_homMk D hD C]
  congr 3
  funext j
  exact Fin.cases hm hT j

/-- The wiring diagram of the planar arc diagram without arcs that has two holes. -/
abbrev twoWires : ArcDiagram (Fin (1 + 1))
    (fun j => (withActiveString [] (fun _ : Fin 1 => []) j).length) ([] : List Bool).length :=
  twoIslands.toPlanarArcCode.toArcDiagram

/-- The diagram `L` in the hole `0`, and in the hole `1` a circle, which runs counterclockwise
iff `b`. -/
abbrev besideCircle (L : OrientedTangleDiagram []) (b : Bool) :
    ∀ j : Fin (1 + 1), TangleDiagram (withActiveString [] (fun _ : Fin 1 => []) j).length :=
  pieces L fun _ => circle b

/-- The label `0` for the loops of the smoothing in the hole `0`, and no label for the other
loops of a smoothing that the wiring diagram with two holes composes. -/
def activeLoops {O : ∀ j : Fin (1 + 1),
      Smoothing (withActiveString [] (fun _ : Fin 1 => []) j).length} :
    (twoWires.smoothing O).Loop → Option ℕ :=
  Sum.elim (fun _ => none) (Sum.elim (fun x => if x.1 = 0 then some 0 else none) fun _ => none)

/-- The cobordism of genus `0` between smoothings of two tangle diagrams that consists of a disk
bounded by the closed curve without crossings `0` of the second diagram and of one more
component, through the boundary points and all the other curves. -/
def firstDisk {k : ℕ} {X Y : TangleDiagram k} {s : X.State} {s' : Y.State} :
    Cobordism (X.smoothing s) (Y.smoothing s') :=
  Cobordism.ofLabel (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (firstLoops 1)))
    (fun _ => rfl) fun _ => rfl

/-- The numbers of crossings and of closed curves of the circle in the hole `1`, with the empty
diagram and with a circle in the hole `0`. -/
theorem count_twoIslands (b c : Bool) :
    MovieSanity.counts twoIslands (withActive empty fun _ : Fin 1 => circle b) = (0, 1) ∧
    MovieSanity.counts twoIslands (withActive (circle c) fun _ : Fin 1 => circle b) = (0, 2) := by
  cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The closed curves of the two composite diagrams are matched one to one with the closed
curves of the pieces; and the circle in the hole `0` is the closed curve `0`, before the circle
in the hole `1`. -/
theorem sameCurve_twoIslands (b c : Bool) (hD : twoWires.IsDrawable) :
    (∀ ν (s : (twoWires.wireAct hD (besideCircle empty b)).State),
      IsMatching (twoWires.SameCurve (besideCircle empty b) ν s)) ∧
    (∀ ν (s : (twoWires.wireAct hD (besideCircle (circle c) b)).State),
      IsMatching (twoWires.SameCurve (besideCircle (circle c) b) ν s)) ∧
    ∀ ν (s : (twoWires.wireAct hD (besideCircle (circle c) b)).State) l l',
      twoWires.SameCurve (besideCircle (circle c) b) ν s l l' →
        firstLoops 1 l = activeLoops l' := by
  revert hD
  cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The cup in the hole `0` and the cylinder in the hole `1` give a disk bounded by the new
circle and a cylinder. -/
theorem map_twoIslands (b c : Bool) : ∀ (hD : twoWires.IsDrawable)
    (a : (twoWires.wireAct hD (besideCircle empty b)).State)
    (a' : (twoWires.wireAct hD (besideCircle (circle c) b)).State),
    twoWires.map (fun j => Cobordism.ofLabel
      (O := (besideCircle empty b j).smoothing (twoWires.pieceState (besideCircle empty b) a j))
      (O' := (besideCircle (circle c) b j).smoothing
        (twoWires.pieceState (besideCircle (circle c) b) a' j))
      (fun _ => ()) (fun _ => rfl) fun _ => rfl) =
    Cobordism.ofLabel (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) activeLoops))
      (fun _ => rfl) fun _ => rfl := by
  cases b <;> cases c <;> decide +kernel

/-- The entries of the identity of the bracket of a circle are classes of the cylinder. -/
theorem cubeDelta_circle (b : Bool) (s s' : (circle b).State) :
    cubeDelta (fun u => Cob3l.of ((circle b).smoothing u)) s s' =
      Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl) := by
  obtain rfl : s = s' := funext fun c => c.elim0
  have h : ∀ (b : Bool) (s : (circle b).State), Cobordism.id ((circle b).smoothing s) =
      Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl := by decide +kernel
  rw [cubeDelta_self, ← Cob3l.homMk_id]
  exact congrArg Cob3l.homMk (h b s)

/-- The entry of the birth of a circle in the hole `0`, written on the wiring diagram. -/
theorem wireActEntry_birth_twoWires (b c : Bool) (hD : twoWires.IsDrawable) (ν ν')
    (a : (twoWires.wireAct hD (besideCircle empty b)).State)
    (a' : (twoWires.wireAct hD (besideCircle (circle c) b)).State) :
    wireActEntry twoWires hD (LocalStep.birth c).entry (fun _ => circle b) ν ν' a a' =
      Cob3l.homMk firstDisk := by
  have h0 : empty.numNegative + (circle c).numNegative = 0 := by cases c <;> rfl
  rw [wireActEntry_homMk_map twoWires hD _ _ ν ν' a a' h0
    (fun _ => Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) fun _ => rfl) rfl
    fun _ => cubeDelta_circle b _ _, map_twoIslands b c hD a a']
  exact ofRel_comp_ofLabel_comp_ofRel ((sameCurve_twoIslands b c hD).1 ν a)
    ((sameCurve_twoIslands b c hD).2.1 ν' a') _ _ _ _ _ _ (fun _ _ _ => rfl)
    ((sameCurve_twoIslands b c hD).2.2 ν' a')

/-- **The birth of a circle beside another piece that holds a circle.**  A circle is born in the
hole `0` of the arc diagram with two holes, whose hole `1` contains a circle.  The closed curves
of the pieces are numbered in the order of the pieces: before the birth the circle in the hole
`1` is the closed curve `0`, and after it the new circle is the closed curve `0` and the circle
in the hole `1` the closed curve `1`.  The entry is the class of the cylinder from the closed
curve `0` to the closed curve `1`, together with a disk bounded by the closed curve `0`. -/
theorem entry_birth_twoIslands (b c : Bool)
    (N : Numbering twoIslands (withActive empty fun _ : Fin 1 => circle b))
    (N' : Numbering twoIslands (withActive (circle c) fun _ : Fin 1 => circle b))
    (a : N.frame.State) (a' : N'.frame.State) :
    (actStep twoIslands (.birth c) (fun _ => circle b) N N').entry a a' =
      Cob3l.homMk firstDisk :=
  (twoIslands.actEntry_eq (LocalStep.birth c).entry (fun _ => circle b) N.region N.seam
    N.isRegionGluing N'.region N'.seam N'.isRegionGluing a a').trans
    (wireActEntry_birth_twoWires b c _ N.seam N'.seam a a')

end TwoPieces

/-! ### Reidemeister moves inside a diagram, modulo homotopy -/

section Inside

variable {d : ℕ} {ss : Fin d → List Bool}

/-- **The planar algebra operations respect homotopy equivalences.**  The entries that a planar
arc diagram induces from the entries of a homotopy equivalence of degree `0` between the
brackets of two diagrams in its hole `0` are the entries of a chain map between the brackets of
the two composite diagrams that is an isomorphism modulo homotopy, for all orders of the
states. -/
theorem isIso_quotient_map_bracketHom_actEntry {s₀ : List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (φ : LocalEquiv L L') (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom _ _ so so'
      (D.actEntry φ.entry T N.region N.seam N.isRegionGluing N'.region N'.seam
        N'.isRegionGluing))) := by
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  have key := D.isIso_quotient_map_bracketMap_actEntry T N.region N.seam N.isRegionGluing
    N'.region N'.seam N'.isRegionGluing φ.entry φ.comm so₀ so₀' (φ.isIso_bracketHom so₀ so₀') so
    so'
  rw [bracketMap_eq_bracketHom] at key
  exact key

/-- **A Reidemeister move inside a diagram induces a homotopy equivalence.**  An elementary
string interaction with a crossing on one of its two sides is a first, second or third
Reidemeister move or the inverse of one; performed in a small disk of any diagram, the chain
map with the entries of the step, between the brackets of the two diagrams, is an isomorphism
modulo homotopy, for all orders of the states. -/
theorem isIso_quotient_map_bracketHom_entry_actStep {s₀ : List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map
      (bracketHom _ _ so so' (actStep D σ T N N').entry)) := by
  obtain ⟨E, hE⟩ : ∃ E : LocalEquiv L L', E.entry = σ.entry := by
    rcases σ.exists_localEquiv_or_numCrossings_eq_zero with h | ⟨h, h'⟩
    · exact h
    · exact hσ.elim (fun h₁ => (h₁ h).elim) fun h₁ => (h₁ h').elim
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  have key := D.isIso_quotient_map_bracketMap_actEntry T N.region N.seam N.isRegionGluing
    N'.region N'.seam N'.isRegionGluing σ.entry σ.isChainMap_entry so₀ so₀'
    (hE ▸ E.isIso_bracketHom so₀ so₀') so so'
  rw [bracketMap_eq_bracketHom] at key
  exact key

/-- The entries of the two interactions `σ` and `σ'`, in opposite directions, are the two chain
maps of one homotopy equivalence between the brackets of their local pictures. -/
abbrev AreInverse {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (σ' : LocalStep L' L) : Prop :=
  ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
    L'.numNegative, E.hom = σ.entry ∧ E.inv = σ'.entry

/-- **A move and the move back, inside a diagram.**  When the entries of two interactions in
opposite directions are the two chain maps of one homotopy equivalence between the brackets of
their local pictures, the chain map with the entries of the first, performed in a small disk of
any diagram, followed by the chain map with the entries of the second, performed in the same
disk, is the identity modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_comp {s₀ : List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))
    (σ : LocalStep L L') (σ' : LocalStep L' L) (h : AreInverse σ σ')
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom _ _ so so' (actStep D σ T N N').entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D σ' T N' N).entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := h
  have key := D.quotient_map_bracketMap_actEntry_comp_of_eq T N.region N.seam N.isRegionGluing
    N'.region N'.seam N'.isRegionGluing E σ.entry σ'.entry σ.isChainMap_entry
    σ'.isChainMap_entry hE hE' so so'
  rw [bracketMap_eq_bracketHom, bracketMap_eq_bracketHom] at key
  exact key

/-- **The first Reidemeister move and its inverse, inside a diagram**: the chain map of the
step that removes a curl in a small disk of any diagram, followed by the chain map of the step
that creates the curl again in the same disk, is the identity modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_r1_comp_r1Inv (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand a) T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so so' (actStep D (.r1 b a) T N N').entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D (.r1Inv b a) T N' N).entry) = 𝟙 _ :=
  quotient_map_bracketHom_entry_actStep_comp D T N N' _ _ (LocalStep.exists_cubeEquivData_r1 b a)
    so so'

/-- The step that creates a curl in a small disk of any diagram, followed by the step that
removes it again, also induces the identity modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_r1Inv_comp_r1 (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand a) T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D (.r1Inv b a) T N' N).entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so so' (actStep D (.r1 b a) T N N').entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r1 b a
  exact quotient_map_bracketHom_entry_actStep_comp D T N' N _ _ ⟨E.symm, hE', hE⟩ so' so

/-- **The second Reidemeister move and its inverse, inside a diagram**: the chain map of the
step that separates two strands in a small disk of any diagram, followed by the chain map of the
step that passes one over the other again in the same disk, is the identity modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_r2_comp_r2Inv (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so so' (actStep D (.r2 a c) T N N').entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D (.r2Inv a c) T N' N).entry) = 𝟙 _ :=
  quotient_map_bracketHom_entry_actStep_comp D T N N' _ _ (LocalStep.exists_cubeEquivData_r2 a c)
    so so'

/-- The step that passes one strand over another in a small disk of any diagram, followed by the
step that separates them again, also induces the identity modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_r2Inv_comp_r2 (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D (.r2Inv a c) T N' N).entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so so' (actStep D (.r2 a c) T N N').entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r2 a c
  exact quotient_map_bracketHom_entry_actStep_comp D T N' N _ _ ⟨E.symm, hE', hE⟩ so' so

/-- **The third Reidemeister move and its inverse, inside a diagram**: the chain map of the step
that moves a strand across the crossing of two other strands in a small disk of any diagram,
followed by the chain map of the step that moves it back in the same disk, is the identity
modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_r3_comp_r3Inv (h : Equiv.Perm (Fin 3))
    (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so so' (actStep D (.r3 h a b c) T N N').entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D (.r3Inv h a b c) T N' N).entry) = 𝟙 _ :=
  quotient_map_bracketHom_entry_actStep_comp D T N N' _ _
    (LocalStep.exists_cubeEquivData_r3 h a b c) so so'

/-- The inverse of the third Reidemeister move in a small disk of any diagram, followed by the
move itself, also induces the identity modulo homotopy. -/
theorem quotient_map_bracketHom_entry_actStep_r3Inv_comp_r3 (h : Equiv.Perm (Fin 3))
    (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T))
    (so : LinearOrder N.frame.State) (so' : LinearOrder N'.frame.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so' so (actStep D (.r3Inv h a b c) T N' N).entry) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketHom _ _ so so' (actStep D (.r3 h a b c) T N N').entry) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r3 h a b c
  exact quotient_map_bracketHom_entry_actStep_comp D T N' N _ _ ⟨E.symm, hE', hE⟩ so' so

end Inside

end BarNatan.MovieEntrySanity
