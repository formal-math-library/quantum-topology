/-
The Khovanov complex over dotted cobordisms is an invariant of oriented tangles up to homotopy
equivalences of degree zero.
-/
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.DottedDegreePart
import Canon.Lemmas.BarNatan.DottedPlanarMorphism
import Canon.Lemmas.BarNatan.MovieLocalChainMap

/-!
# Invariance of the Khovanov complex over dotted cobordisms, with its gradings

The Khovanov complex over dotted cobordisms of an oriented tangle diagram is a formal complex
over the dotted cobordisms of degree `0` between smoothings with degree shifts.  This file
proves that, up to isomorphism in the category of such complexes modulo homotopy, it depends
only on the oriented tangle: this is the invariance theorem of Bar-Natan, *Khovanov's homology
for tangles and cobordisms*, Theorem 1, in the graded form of Section 6 (Theorem 3) and for the
category `Cob³•/l` of Section 11.2, over an arbitrary commutative ring.  With the planar algebra
of these complexes it gives the third part of the statement of Section 11.2: the Khovanov
complex over dotted cobordisms is a morphism of planar algebras.

## The route

The invariance proof over `Cob³/l` gives, for the two sides of every Reidemeister move, a chain
map between the two brackets whose entries are homogeneous of the degrees that make up for the
shifts of Section 6, and which is an isomorphism modulo homotopy (`BarNatan.LocalEquiv`).  Its
inverse and the two homotopies are not known to be homogeneous.  They are made so here:

* the morphisms of `Cob³•/l` between two smoothings are the direct sum of their homogeneous
  parts, and taking the part of a given degree commutes with composition with a homogeneous
  morphism (`BarNatan.Cob3Dotl.degPart`, `BarNatan.Cob3Dotl.comp_degPart`,
  `BarNatan.Cob3Dotl.degPart_comp`);
* hence the entries of a homotopy equivalence between two cubes over `Cob³•/l` whose first chain
  map is of degree `0` between the shifted smoothings may be replaced by their parts of degree
  `0`, and are then the entries of a homotopy equivalence over the dotted cobordisms of degree
  `0` (`BarNatan.CubeEquivData.zeroPart`);
* so the Khovanov complexes over dotted cobordisms of the two sides of a Reidemeister move are
  homotopy equivalent (`BarNatan.LocalEquiv.nonempty_homotopyEquiv_dottedKhovanovComplex`).

The passage to moves inside larger diagrams is the one of the proof over `Cob³/l`: the Khovanov
complex over dotted cobordisms does not depend on the record of the diagram
(`BarNatan.nonempty_dottedKhovanovComplex_iso_of_codeIso`), the complex of a composite diagram is
the operation of the arc diagram on the complexes of the pieces
(`BarNatan.ArcDiagram.nonempty_dottedKhovanovComplex_wireActOriented_iso`), and this operation
preserves homotopy equivalences (`BarNatan.ArcDiagram.nonempty_komH_iso_dottedComplexOp`).

## Main results

* `BarNatan.OrientedTangleDiagram.RMove.nonempty_komH_iso_dottedKhovanovComplex`: invariance
  under the Reidemeister moves.
* `BarNatan.nonempty_komH_iso_dottedKhovanovComplex`: two diagrams of one oriented tangle have
  Khovanov complexes over dotted cobordisms that are isomorphic modulo homotopy.
* `BarNatan.exists_planarAlgebra_morphism_dottedKhovanovComplex`: the Khovanov complex over
  dotted cobordisms induces a morphism of planar algebras from the oriented tangles to the
  formal complexes of dotted cobordisms of degree `0` modulo homotopy.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R] {k : ℕ}

/-! ### Parts of degree `0` between smoothings with degree shifts -/

namespace ShiftedDotted

/-- A morphism of `Cob³•/l` of degree `0` between two smoothings with degree shifts is
homogeneous of the degree that makes up for the shifts. -/
theorem mem_homDeg_of_mem_shiftedHom {X Y : FormalShift (Cob3Dotl R k)} {f : X.obj ⟶ Y.obj}
    (hf : f ∈ Cob3Dotl.shiftedHom R X Y) :
    f ∈ Cob3Dotl.homDeg R (Cob3Dotl.smoothing R X.obj) (Cob3Dotl.smoothing R Y.obj)
      (X.shift - Y.shift) := by
  unfold Cob3Dotl.shiftedHom at hf
  rwa [Cob3Dotl.homogeneous_eq_homDeg] at hf

/-- The part of degree `0` between two smoothings with degree shifts of a morphism of
`Cob³•/l` between the smoothings: its homogeneous part of the degree that makes up for the
shifts. -/
noncomputable def zeroPart (X Y : ShiftedDotted R k) :
    ((forget R k).obj X ⟶ (forget R k).obj Y) →+ (X ⟶ Y) where
  toFun f := homMk R (Cob3Dotl.degPart R (O := Cob3Dotl.smoothing R X.obj.obj)
      (O' := Cob3Dotl.smoothing R Y.obj.obj) (X.obj.shift - Y.obj.shift) f) (by
    unfold Cob3Dotl.shiftedHom
    rw [Cob3Dotl.homogeneous_eq_homDeg]
    exact Cob3Dotl.degPart_mem R _ f)
  map_zero' := (forget R k).map_injective (map_zero (Cob3Dotl.degPart R _))
  map_add' f g := by
    refine (forget R k).map_injective ?_
    rw [Functor.map_add]
    exact map_add (Cob3Dotl.degPart R _) f g

/-- A morphism of degree `0` between two smoothings with degree shifts is the part of degree
`0` of its underlying morphism of `Cob³•/l`. -/
theorem zeroPart_map {X Y : ShiftedDotted R k} (f : X ⟶ Y) :
    zeroPart R X Y ((forget R k).map f) = f :=
  (forget R k).map_injective
    (Cob3Dotl.degPart_of_mem R (mem_homDeg_of_mem_shiftedHom R f.property))

/-- Taking the part of degree `0` commutes with composition with a morphism of degree `0` on
the left. -/
theorem zeroPart_map_comp {X Y Z : ShiftedDotted R k} (f : X ⟶ Y)
    (g : (forget R k).obj Y ⟶ (forget R k).obj Z) :
    zeroPart R X Z ((forget R k).map f ≫ g) = f ≫ zeroPart R Y Z g := by
  refine (forget R k).map_injective ?_
  have h := Cob3Dotl.comp_degPart R (mem_homDeg_of_mem_shiftedHom R f.property) g
    (Y.obj.shift - Z.obj.shift)
  rw [sub_add_sub_cancel] at h
  exact h

/-- Taking the part of degree `0` commutes with composition with a morphism of degree `0` on
the right. -/
theorem zeroPart_comp_map {X Y Z : ShiftedDotted R k}
    (f : (forget R k).obj X ⟶ (forget R k).obj Y) (g : Y ⟶ Z) :
    zeroPart R X Z (f ≫ (forget R k).map g) = zeroPart R X Y f ≫ g := by
  refine (forget R k).map_injective ?_
  have h := Cob3Dotl.degPart_comp R f (mem_homDeg_of_mem_shiftedHom R g.property)
    (X.obj.shift - Y.obj.shift)
  rw [sub_add_sub_cancel] at h
  exact h

end ShiftedDotted

/-! ### Homotopy equivalences between cubes of degree `0` -/

section Cube

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V : (ι → Bool) → ShiftedDotted R k} {W : (ι' → Bool) → ShiftedDotted R k}
  {e : ∀ s s', V s ⟶ V s'} {e' : ∀ t t', W t ⟶ W t'} {lo : LinearOrder ι} {shift : ℤ}
  {lo' : LinearOrder ι'} {shift' : ℤ}

/-- **A homotopy equivalence between two cubes of degree `0` from one that forgets the shifts.**
Let two cubes over the dotted cobordisms of degree `0` be given, and the entries of a homotopy
equivalence between their images over `Cob³•/l`, where the shifts are forgotten.  If the entries
`hom` of its first chain map are morphisms of degree `0`, given by a family `m`, then `m` and the
parts of degree `0` of the other entries are the entries of a homotopy equivalence between the
two cubes. -/
noncomputable def CubeEquivData.zeroPart
    (D : CubeEquivData (X := fun s => (ShiftedDotted.forget R k).obj (V s))
      (Y := fun t => (ShiftedDotted.forget R k).obj (W t))
      (fun s s' => (ShiftedDotted.forget R k).map (e s s')) lo shift
      (fun t t' => (ShiftedDotted.forget R k).map (e' t t')) lo' shift')
    (m : ∀ s t, V s ⟶ W t) (hm : ∀ s t, (ShiftedDotted.forget R k).map (m s t) = D.hom s t) :
    CubeEquivData e lo shift e' lo' shift' where
  hom := m
  inv t s := ShiftedDotted.zeroPart R (W t) (V s) (D.inv t s)
  k s s' := ShiftedDotted.zeroPart R (V s) (V s') (D.k s s')
  k' t t' := ShiftedDotted.zeroPart R (W t) (W t') (D.k' t t')
  hom_comm j s hs t ht := by
    refine (ShiftedDotted.forget R k).map_injective ?_
    rw [Functor.map_sum, Functor.map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun t' _ => ?_)
      ((D.hom_comm j s hs t ht).trans (Finset.sum_congr rfl fun s' _ => ?_))
    · rw [Functor.map_comp, hm, map_cubeEdge]
    · rw [Functor.map_comp, hm, map_cubeEdge]
  inv_comm j t ht s hs := by
    have h := congrArg (ShiftedDotted.zeroPart R (W t) (V s)) (D.inv_comm j t ht s hs)
    refine Eq.trans (Finset.sum_congr rfl fun s' _ => ?_)
      (((map_sum (ShiftedDotted.zeroPart R (W t) (V s)) _ _).symm.trans h).trans
        ((map_sum (ShiftedDotted.zeroPart R (W t) (V s)) _ _).trans
          (Finset.sum_congr rfl fun t' _ => ?_)))
    · rw [← map_cubeEdge e (ShiftedDotted.forget R k) lo s' s, ShiftedDotted.zeroPart_comp_map]
    · rw [← map_cubeEdge e' (ShiftedDotted.forget R k) lo' t t', ShiftedDotted.zeroPart_map_comp]
  hom_inv j s hs u hu := by
    have h := congrArg (ShiftedDotted.zeroPart R (V s) (V u)) (D.hom_inv j s hs u hu)
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
      (((map_sum (ShiftedDotted.zeroPart R (V s) (V u)) _ _).symm.trans h).trans
        ((map_add (ShiftedDotted.zeroPart R (V s) (V u)) _ _).trans (congrArg₂ (· + ·)
          ((map_add (ShiftedDotted.zeroPart R (V s) (V u)) _ _).trans (congrArg₂ (· + ·)
            ((map_sum (ShiftedDotted.zeroPart R (V s) (V u)) _ _).trans
              (Finset.sum_congr rfl fun s' _ => ?_))
            ((map_sum (ShiftedDotted.zeroPart R (V s) (V u)) _ _).trans
              (Finset.sum_congr rfl fun u' _ => ?_)))) ?_)))
    · rw [← hm, ShiftedDotted.zeroPart_map_comp]
    · rw [← map_cubeEdge e (ShiftedDotted.forget R k) lo s s', ShiftedDotted.zeroPart_map_comp]
    · rw [← map_cubeEdge e (ShiftedDotted.forget R k) lo u' u, ShiftedDotted.zeroPart_comp_map]
    · rw [← map_cubeDelta V (ShiftedDotted.forget R k) s u, ShiftedDotted.zeroPart_map]
  inv_hom j t ht v hv := by
    have h := congrArg (ShiftedDotted.zeroPart R (W t) (W v)) (D.inv_hom j t ht v hv)
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
      (((map_sum (ShiftedDotted.zeroPart R (W t) (W v)) _ _).symm.trans h).trans
        ((map_add (ShiftedDotted.zeroPart R (W t) (W v)) _ _).trans (congrArg₂ (· + ·)
          ((map_add (ShiftedDotted.zeroPart R (W t) (W v)) _ _).trans (congrArg₂ (· + ·)
            ((map_sum (ShiftedDotted.zeroPart R (W t) (W v)) _ _).trans
              (Finset.sum_congr rfl fun t' _ => ?_))
            ((map_sum (ShiftedDotted.zeroPart R (W t) (W v)) _ _).trans
              (Finset.sum_congr rfl fun v' _ => ?_)))) ?_)))
    · rw [← hm, ShiftedDotted.zeroPart_comp_map]
    · rw [← map_cubeEdge e' (ShiftedDotted.forget R k) lo' t t', ShiftedDotted.zeroPart_map_comp]
    · rw [← map_cubeEdge e' (ShiftedDotted.forget R k) lo' v' v, ShiftedDotted.zeroPart_comp_map]
    · rw [← map_cubeDelta W (ShiftedDotted.forget R k) t v, ShiftedDotted.zeroPart_map]

end Cube

/-! ### The two sides of a Reidemeister move -/

section Entries

universe v u

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {C : Type u}
  [Category.{v} C] [Preadditive C] {X : (ι → Bool) → C} {Y : (ι' → Bool) → C}
  {e : ∀ s s', X s ⟶ X s'} {e' : ∀ t t', Y t ⟶ Y t'}

/-- A chain map between the formal complexes of two commutative cubes that is given by entries
and has an inverse up to homotopy is the first chain map of a homotopy equivalence given by
entries. -/
theorem exists_cubeEquivData_hom_eq {he : IsCommCube e} {he' : IsCommCube e'}
    {lo : LinearOrder ι} {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
    {so' : LinearOrder (ι' → Bool)} {shift' : ℤ} (m : ∀ s t, X s ⟶ Y t)
    (hm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' (j + 1),
      ∑ t', m s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t)
    (g : cubeComplex e' he' lo' so' shift' ⟶ cubeComplex e he lo so shift)
    (H₁ : Homotopy (cubeComplexHom he he' lo so shift lo' so' shift' m hm ≫ g) (𝟙 _))
    (H₂ : Homotopy (g ≫ cubeComplexHom he he' lo so shift lo' so' shift' m hm) (𝟙 _)) :
    ∃ D : CubeEquivData e lo shift e' lo' shift', D.hom = m := by
  obtain ⟨m', hm'⟩ := exists_cubeMatrix_eq so' shift' so shift (fun j => j) fun j => g.f j
  obtain ⟨k, hk⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j - 1)
    fun j => H₁.hom j (j - 1)
  obtain ⟨k', hk'⟩ := exists_cubeMatrix_eq so' shift' so' shift' (fun j => j - 1)
    fun j => H₂.hom j (j - 1)
  refine ⟨⟨m, m', k, k', hm, fun j t ht s hs => comm_of_cubeMatrix_eq g m' hm' j ht hs,
    fun j s hs u hu => ?_, fun j t ht v hv => ?_⟩, rfl⟩
  · exact entry_eq_of_homotopy H₁
      (fun s u => ∑ t ∈ cubeLayer ι' shift' j, m s t ≫ m' t u) (cubeDelta X) k j
      ((congrArg (cubeMatrix m so shift j so' shift' j ≫ ·) (hm' j)).trans
        (cubeMatrix_comp m m' so shift j so' shift' j so shift j))
      (cubeMatrix_cubeDelta X so shift j).symm hk hs hu
  · exact entry_eq_of_homotopy H₂
      (fun t v => ∑ s ∈ cubeLayer ι shift j, m' t s ≫ m s v) (cubeDelta Y) k' j
      ((congrArg (· ≫ cubeMatrix m so shift j so' shift' j) (hm' j)).trans
        (cubeMatrix_comp m' m so' shift' j so shift j so' shift' j))
      (cubeMatrix_cubeDelta Y so' shift' j).symm hk' ht hv

end Entries

/-- The functor from `Cob³/l` to dotted cobordisms sends a combination of cobordisms of degree
`d` to a combination of dotted cobordisms of degree `d`. -/
theorem Cob3l.toDotted_map_mem_homDeg {O O' : Smoothing k} {d : ℤ}
    {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ Cob3l.homogeneous O O' d) :
    (Cob3l.toDotted R k).map f ∈ Cob3Dotl.homDeg R O O' d := by
  refine AddSubgroup.closure_induction (p := fun (x : Cob3l.of O ⟶ Cob3l.of O') _ =>
    (Cob3l.toDotted R k).map x ∈ Cob3Dotl.homDeg R O O' d) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    rw [Cob3l.toDotted_map_homMk, ← hC, ← DottedCobordism.degree_ofCobordism]
    exact Cob3Dotl.homMk_mem_homDeg R _
  · rw [Functor.map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Functor.map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [Functor.map_neg]
    exact neg_mem hx

namespace LocalEquiv

variable {s : List Bool} {L L' : OrientedTangleDiagram s}

/-- The entries of a homotopy equivalence of degree `0` between the brackets of two oriented
tangle diagrams are the entries of the first chain map of a homotopy equivalence between the
formal complexes of their cubes. -/
theorem exists_cubeEquivData (E : LocalEquiv L L') :
    ∃ D : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative, D.hom = E.entry := by
  obtain ⟨-, so⟩ := L.nonempty_linearOrder
  obtain ⟨-, so'⟩ := L'.nonempty_linearOrder
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopy_of_isIso_quotient_map_bracketHom L L' so so' E.entry
    L.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    L'.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable E.comm
    ((isIso_quotient_map_bracketMap_iff so so' E.comm).1 (E.isEquiv so so'))
  exact exists_cubeEquivData_hom_eq E.entry E.comm g H₁ H₂

/-- The entries of a homotopy equivalence of degree `0` between the brackets of two oriented
tangle diagrams, regarded as dotted cobordisms without dots, are morphisms of degree `0` between
the smoothings shifted as in the Khovanov complexes. -/
theorem toDotted_map_entry_mem_shiftedHom (E : LocalEquiv L L') (a : L.State) (b : L'.State) :
    (Cob3l.toDotted R s.length).map (E.entry a b) ∈ Cob3Dotl.shiftedHom R
      (L.toTangleDiagram.dottedVertex R (L.numPositive - 2 * L.numNegative) a).obj
      (L'.toTangleDiagram.dottedVertex R (L'.numPositive - 2 * L'.numNegative) b).obj := by
  unfold Cob3Dotl.shiftedHom
  rw [Cob3Dotl.homogeneous_eq_homDeg]
  have h := Cob3l.toDotted_map_mem_homDeg R (E.degree a b)
  have e : LocalEquiv.grade L a - LocalEquiv.grade L' b =
      ((cubeHeight a : ℤ) + (L.numPositive - 2 * L.numNegative)) -
        ((cubeHeight b : ℤ) + (L'.numPositive - 2 * L'.numNegative)) := by
    unfold LocalEquiv.grade
    ring
  rw [e] at h
  exact h

/-- **A homotopy equivalence of degree `0` between two brackets gives a homotopy equivalence
over the dotted cobordisms of degree `0`**, between the formal complexes of the cubes of the two
diagrams in which the smoothing of a state of height `h` is shifted by `h + n₊ - 2 n₋`. -/
theorem nonempty_homotopyEquiv_dottedCubeComplex (E : LocalEquiv L L')
    (so : LinearOrder L.State) (so' : LinearOrder L'.State) :
    Nonempty (HomotopyEquiv
      (cubeComplex (L.toTangleDiagram.dottedEdge R (L.numPositive - 2 * L.numNegative))
        (L.toTangleDiagram.isCommCube_dottedEdge R _) inferInstance so L.numNegative)
      (cubeComplex (L'.toTangleDiagram.dottedEdge R (L'.numPositive - 2 * L'.numNegative))
        (L'.toTangleDiagram.isCommCube_dottedEdge R _) inferInstance so' L'.numNegative)) := by
  obtain ⟨D₀, hD₀⟩ := E.exists_cubeEquivData
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : CubeEquivData
      (X := fun a => (ShiftedDotted.forget R s.length).obj
        (L.toTangleDiagram.dottedVertex R (L.numPositive - 2 * L.numNegative) a))
      (Y := fun b => (ShiftedDotted.forget R s.length).obj
        (L'.toTangleDiagram.dottedVertex R (L'.numPositive - 2 * L'.numNegative) b))
      (fun a a' => (ShiftedDotted.forget R s.length).map
        (L.toTangleDiagram.dottedEdge R (L.numPositive - 2 * L.numNegative) a a'))
      inferInstance L.numNegative
      (fun b b' => (ShiftedDotted.forget R s.length).map
        (L'.toTangleDiagram.dottedEdge R (L'.numPositive - 2 * L'.numNegative) b b'))
      inferInstance L'.numNegative,
      ∀ a b, D₁.hom a b = (Cob3l.toDotted R s.length).map (E.entry a b) :=
    ⟨(D₀.map (Cob3l.toDotted R s.length)).congr
      (fun a a' h => (L.toTangleDiagram.toDotted_map_cubeEdgeMap R a a').trans
        (L.toTangleDiagram.forget_map_dottedEdge R _ (Or.inr h)).symm)
      (fun b b' h => (L'.toTangleDiagram.toDotted_map_cubeEdgeMap R b b').trans
        (L'.toTangleDiagram.forget_map_dottedEdge R _ (Or.inr h)).symm),
      fun a b => by rw [← hD₀]; rfl⟩
  have D₂ := CubeEquivData.zeroPart R D₁
    (fun a b => ShiftedDotted.homMk R _ (E.toDotted_map_entry_mem_shiftedHom R a b))
    (fun a b => (hD₁ a b).symm)
  obtain ⟨h₁⟩ := D₂.nonempty_homotopy (L.toTangleDiagram.isCommCube_dottedEdge R _)
    (L'.toTangleDiagram.isCommCube_dottedEdge R _) so so'
  obtain ⟨h₂⟩ := D₂.symm.nonempty_homotopy (L'.toTangleDiagram.isCommCube_dottedEdge R _)
    (L.toTangleDiagram.isCommCube_dottedEdge R _) so' so
  exact ⟨⟨_, _, h₁, h₂⟩⟩

/-- **The Khovanov complexes over dotted cobordisms of two oriented tangle diagrams whose
brackets are homotopy equivalent by a chain map of degree `0` are homotopy equivalent**, as
complexes over the dotted cobordisms of degree `0`, for all the auxiliary orders. -/
theorem nonempty_homotopyEquiv_dottedKhovanovComplex (E : LocalEquiv L L')
    (lo : LinearOrder L.Crossing) (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing)
    (so' : LinearOrder L'.State) :
    Nonempty (HomotopyEquiv (dottedKhovanovComplex R L lo so).obj
      (dottedKhovanovComplex R L' lo' so').obj) := by
  obtain ⟨e₀⟩ := E.nonempty_homotopyEquiv_dottedCubeComplex R so so'
  obtain ⟨i₁⟩ := Kom.nonempty_homotopyEquiv_of_iso (dottedKhovanovComplexIso R L lo so)
  obtain ⟨j₁⟩ := nonempty_cubeComplex_iso
    (L.toTangleDiagram.dottedEdge R (L.numPositive - 2 * L.numNegative))
    (L.toTangleDiagram.isCommCube_dottedEdge R _) lo Fin.instLinearOrder so so L.numNegative
  obtain ⟨j₂⟩ := nonempty_cubeComplex_iso
    (L'.toTangleDiagram.dottedEdge R (L'.numPositive - 2 * L'.numNegative))
    (L'.toTangleDiagram.isCommCube_dottedEdge R _) Fin.instLinearOrder lo' so' so' L'.numNegative
  obtain ⟨i₂⟩ := Kom.nonempty_homotopyEquiv_of_iso (dottedKhovanovComplexIso R L' lo' so').symm
  exact ⟨i₁.trans ((HomotopyEquiv.ofIso j₁).trans (e₀.trans ((HomotopyEquiv.ofIso j₂).trans i₂)))⟩

end LocalEquiv

/-! ### Relabelling, moves inside larger diagrams and the invariance theorem -/

/-- **Relabelling.**  The formal complexes of the cubes over the dotted cobordisms of degree
`0` of two tangle diagrams with the same crossings, arcs and over strands, up to a renumbering
of the crossings and of their darts, are isomorphic, for all the auxiliary orders. -/
theorem TangleDiagram.CodeIso.nonempty_dottedCubeComplex_iso {T T' : TangleDiagram k}
    (h : T.CodeIso T') {c c' shift shift' : ℤ} (hc : c = c') (hs : shift = shift')
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
    (so' : LinearOrder T'.State) :
    Nonempty ((⟨cubeComplex (T.dottedEdge R c) (T.isCommCube_dottedEdge R c) lo so shift,
        finiteLength_cubeComplex _ _ lo so _⟩ : Kom (Mat_ (ShiftedDotted R k))) ≅
      ⟨cubeComplex (T'.dottedEdge R c') (T'.isCommCube_dottedEdge R c') lo' so' shift',
        finiteLength_cubeComplex _ _ lo' so' _⟩) := by
  subst hc hs
  obtain ⟨hl, e, r, hp, ho⟩ := h
  obtain ⟨a, ha⟩ := TangleDiagram.exists_cubeCob_eq_transport hl e r hp ho
  let θ : ∀ u : T.State, T.dottedVertex R c u ≅ T'.dottedVertex R c (cubeReindex e u) :=
    fun u => ShiftedDotted.isoOfIso R (a u)
      (congrArg (fun n : ℕ => (n : ℤ) + c) (cubeHeight_cubeReindex e u).symm)
  have hθ : IsCubeHom (T.dottedEdge R c)
      (fun u u' => T'.dottedEdge R c (cubeReindex e u) (cubeReindex e u'))
      (fun u => (θ u).hom) := by
    intro u u' hu
    refine (ShiftedDotted.forget R k).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, T.forget_map_dottedEdge R c (Or.inr hu),
      T'.forget_map_dottedEdge R c (Or.inr ((isCubeEdge_cubeReindex e).2 hu))]
    have h3 := Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ (ha u u')
    exact ((Cob3Dotl.homMk_ofCobordism_comp R _ _).trans
      ((congrArg (fun X => Cob3Dotl.homMk R (DottedCobordism.ofCobordism X)) h3).trans
        (Cob3Dotl.homMk_ofCobordism_comp R _ _).symm)).symm
  let lo₁ : LinearOrder T.Crossing := @LinearOrder.lift' _ _ lo' e e.injective
  let so₁ : LinearOrder T.State :=
    @LinearOrder.lift' _ _ so' (cubeReindex e) (cubeReindex_injective e)
  obtain ⟨i1⟩ := nonempty_cubeComplex_iso (T.dottedEdge R c) (T.isCommCube_dottedEdge R c) lo lo₁
    so so₁ shift
  have i2 := cubeComplexMapIso (T.isCommCube_dottedEdge R c)
    ((T'.isCommCube_dottedEdge R c).reindex e) θ hθ lo₁ so₁ shift
  have i3 := cubeComplexReindexIso e (T'.isCommCube_dottedEdge R c) lo₁ lo' (fun _ _ => Iff.rfl)
    so₁ so' shift
  exact ⟨ObjectProperty.isoMk _ (i1 ≪≫ i2 ≪≫ i3)⟩

variable {s : List Bool}

/-- **Invariance under relabelling.**  The Khovanov complexes over dotted cobordisms of two
oriented tangle diagrams with the same crossings, arcs, over strands and directions, up to a
renumbering of the crossings and of their darts, are isomorphic complexes, for all the auxiliary
orders. -/
theorem nonempty_dottedKhovanovComplex_iso_of_codeIso {T T' : OrientedTangleDiagram s}
    (h : T.CodeIso T') (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (dottedKhovanovComplex R T lo so ≅ dottedKhovanovComplex R T' lo' so') := by
  have hn := h.numNegative_eq
  have hp : T.numPositive = T'.numPositive := by
    have h1 := T.numPositive_add_numNegative
    have h2 := T'.numPositive_add_numNegative
    have h3 : T.numCrossings = T'.numCrossings := Fin.equiv_iff_eq.1 ⟨h.2.choose⟩
    omega
  obtain ⟨i⟩ := h.toTangleDiagram.nonempty_dottedCubeComplex_iso R
    (c := (T.numPositive : ℤ) - 2 * T.numNegative)
    (c' := (T'.numPositive : ℤ) - 2 * T'.numNegative) (shift := T.numNegative)
    (shift' := T'.numNegative) (by rw [hn, hp]) (by rw [hn]) lo so lo' so'
  exact ⟨dottedKhovanovComplexIso R T lo so ≪≫ i ≪≫ (dottedKhovanovComplexIso R T' lo' so').symm⟩

/-- The Khovanov complexes over dotted cobordisms of an oriented tangle diagram for two choices
of the orders of the crossings and of the states are isomorphic complexes. -/
theorem nonempty_dottedKhovanovComplex_iso_of_orders (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    Nonempty (dottedKhovanovComplex R T lo so ≅ dottedKhovanovComplex R T lo' so') := by
  obtain ⟨j⟩ := nonempty_cubeComplex_iso
    (T.toTangleDiagram.dottedEdge R (T.numPositive - 2 * T.numNegative))
    (T.toTangleDiagram.isCommCube_dottedEdge R _) lo lo' so so' T.numNegative
  exact ⟨dottedKhovanovComplexIso R T lo so ≪≫ ObjectProperty.isoMk _ j ≪≫
    (dottedKhovanovComplexIso R T lo' so').symm⟩

/-- **A move inside a larger planar diagram, over dotted cobordisms.**  Let oriented tangle
diagrams in disks be placed into the holes of an oriented planar arc diagram `D`, and let the
diagrams `T i` and `T' i` agree in all holes but one, where their Khovanov complexes over dotted
cobordisms are isomorphic modulo homotopy for all orders.  Then the Khovanov complexes over
dotted cobordisms of the two composite diagrams are isomorphic modulo homotopy, for all
orders. -/
theorem ArcDiagram.nonempty_komH_iso_dottedKhovanovComplex_wireActOriented {d : ℕ}
    {ss : Fin d → List Bool} (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hD : D.IsDrawable) (hO : D.IsOrientedBy ss s) (T T' : ∀ i, OrientedTangleDiagram (ss i))
    (i₀ : Fin d) (hne : ∀ j, j ≠ i₀ → T j = T' j)
    (h₀ : ∀ (lo₁ : LinearOrder (T i₀).Crossing) (so₁ : LinearOrder (T i₀).State)
      (lo₂ : LinearOrder (T' i₀).Crossing) (so₂ : LinearOrder (T' i₀).State),
      Nonempty ((⟨dottedKhovanovComplex R (T i₀) lo₁ so₁⟩ :
        KomH (Mat_ (ShiftedDotted R (ss i₀).length))) ≅
          ⟨dottedKhovanovComplex R (T' i₀) lo₂ so₂⟩))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : LinearOrder (D.wireActOriented hD hO T').Crossing)
    (so' : LinearOrder (D.wireActOriented hD hO T').State) :
    Nonempty ((⟨dottedKhovanovComplex R (D.wireActOriented hD hO T) lo so⟩ :
      KomH (Mat_ (ShiftedDotted R s.length))) ≅
        ⟨dottedKhovanovComplex R (D.wireActOriented hD hO T') lo' so'⟩) := by
  have ord : ∀ {t : List Bool} (A : OrientedTangleDiagram t),
      LinearOrder A.Crossing × LinearOrder A.State :=
    fun A => Classical.choice A.nonempty_linearOrder
  obtain ⟨a⟩ := D.nonempty_dottedKhovanovComplex_wireActOriented_iso R hD hO T lo so
    (fun i => (ord (T i)).1) (fun i => (ord (T i)).2)
  obtain ⟨a'⟩ := D.nonempty_dottedKhovanovComplex_wireActOriented_iso R hD hO T' lo' so'
    (fun i => (ord (T' i)).1) (fun i => (ord (T' i)).2)
  have key : ∀ i, Nonempty ((⟨dottedKhovanovComplex R (T i) (ord (T i)).1 (ord (T i)).2⟩ :
      KomH (Mat_ (ShiftedDotted R (ss i).length))) ≅
        ⟨dottedKhovanovComplex R (T' i) (ord (T' i)).1 (ord (T' i)).2⟩) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      exact h₀ _ _ _ _
    · have hAB : ∀ A B : OrientedTangleDiagram (ss i), A = B →
          Nonempty ((⟨dottedKhovanovComplex R A (ord A).1 (ord A).2⟩ :
            KomH (Mat_ (ShiftedDotted R (ss i).length))) ≅
              ⟨dottedKhovanovComplex R B (ord B).1 (ord B).2⟩) := by
        rintro A _ rfl
        exact ⟨Iso.refl _⟩
      exact hAB _ _ (hne i hi)
  obtain ⟨c⟩ := D.nonempty_komH_iso_dottedComplexOp R hD _ _ key
  obtain ⟨b⟩ := (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a)
  obtain ⟨b'⟩ := (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a')
  exact ⟨b ≪≫ c ≪≫ b'.symm⟩

/-- **Invariance under the Reidemeister moves, over dotted cobordisms and with the gradings.**
If an oriented tangle diagram arises from another one by a Reidemeister move, then their
Khovanov complexes over dotted cobordisms are isomorphic in the category of formal complexes
over the dotted cobordisms of degree `0` modulo homotopy, for all orders of the crossings and of
the states. -/
theorem OrientedTangleDiagram.RMove.nonempty_komH_iso_dottedKhovanovComplex
    {T T' : OrientedTangleDiagram s} (h : T.RMove T') :
    ∀ (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
      (so' : LinearOrder T'.State),
      Nonempty ((⟨dottedKhovanovComplex R T lo so⟩ : KomH (Mat_ (ShiftedDotted R s.length))) ≅
        ⟨dottedKhovanovComplex R T' lo' so'⟩) := by
  induction h with
  | r1 b a =>
    intro lo so lo' so'
    obtain ⟨E, -⟩ := LocalStep.exists_localEquiv_r1 b a
    exact (KomH.nonempty_iso_iff _ _).2
      (E.nonempty_homotopyEquiv_dottedKhovanovComplex R lo so lo' so')
  | r2 a c =>
    intro lo so lo' so'
    obtain ⟨E, -⟩ := LocalStep.exists_localEquiv_r2 a c
    exact (KomH.nonempty_iso_iff _ _).2
      (E.nonempty_homotopyEquiv_dottedKhovanovComplex R lo so lo' so')
  | r3 h a b c =>
    intro lo so lo' so'
    obtain ⟨E, -⟩ := LocalStep.exists_localEquiv_r3 h a b c
    exact (KomH.nonempty_iso_iff _ _).2
      (E.nonempty_homotopyEquiv_dottedKhovanovComplex R lo so lo' so')
  | symm _ ih =>
    intro lo so lo' so'
    exact (ih lo' so' lo so).map CategoryTheory.Iso.symm
  | @relabel s T T' T'' _ hiso ih =>
    intro lo so lo'' so''
    obtain ⟨lo', so'⟩ := T'.nonempty_linearOrder
    obtain ⟨i1⟩ := ih lo so lo' so'
    obtain ⟨a⟩ := nonempty_dottedKhovanovComplex_iso_of_codeIso R hiso.codeIso lo' so' lo'' so''
    obtain ⟨i2⟩ := (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a)
    exact ⟨i1 ≪≫ i2⟩
  | @act d ss s D T T' i m m' J ν hJ J' ν' hJ' _ hj ih =>
    intro lo so lo' so'
    obtain ⟨lo₁, so₁⟩ := (D.toPlanarArcCode.toArcDiagram.wireActOriented
      D.toPlanarArcCode.isRegions.1 D.oriented T).nonempty_linearOrder
    obtain ⟨lo₂, so₂⟩ := (D.toPlanarArcCode.toArcDiagram.wireActOriented
      D.toPlanarArcCode.isRegions.1 D.oriented T').nonempty_linearOrder
    obtain ⟨a1⟩ := nonempty_dottedKhovanovComplex_iso_of_codeIso R
      (OrientedPlanarArcCode.isActOriented_composite hJ ν).codeIso lo so lo₁ so₁
    obtain ⟨i1⟩ := (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a1)
    obtain ⟨i2⟩ :=
      D.toPlanarArcCode.toArcDiagram.nonempty_komH_iso_dottedKhovanovComplex_wireActOriented R
        D.toPlanarArcCode.isRegions.1 D.oriented T T' i hj ih lo₁ so₁ lo₂ so₂
    obtain ⟨a3⟩ := nonempty_dottedKhovanovComplex_iso_of_codeIso R
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν').codeIso lo' so' lo₂ so₂
    obtain ⟨i3⟩ := (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a3)
    exact ⟨i1 ≪≫ i2 ≪≫ i3.symm⟩

/-- **The Khovanov complex over dotted cobordisms is an invariant of oriented tangles up to
homotopy equivalences of degree `0`.**  If two oriented tangle diagrams are related by a chain
of relabellings and Reidemeister moves, then their Khovanov complexes over dotted cobordisms are
isomorphic in the category of formal complexes over the dotted cobordisms of degree `0` modulo
homotopy, for all orders of the crossings and of the states. -/
theorem nonempty_komH_iso_dottedKhovanovComplex_of_eqvGen {A B : OrientedTangleDiagram s}
    (h : Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
      T.Iso T' ∨ OrientedTangleDiagram.RMove T T') A B) :
    ∀ (lo : LinearOrder A.Crossing) (so : LinearOrder A.State)
      (lo' : LinearOrder B.Crossing) (so' : LinearOrder B.State),
      Nonempty ((⟨dottedKhovanovComplex R A lo so⟩ : KomH (Mat_ (ShiftedDotted R s.length))) ≅
        ⟨dottedKhovanovComplex R B lo' so'⟩) := by
  induction h with
  | rel A B h =>
    intro lo so lo' so'
    rcases h with h | h
    · obtain ⟨a⟩ := nonempty_dottedKhovanovComplex_iso_of_codeIso R h.codeIso lo so lo' so'
      exact (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a)
    · exact h.nonempty_komH_iso_dottedKhovanovComplex R lo so lo' so'
  | refl A =>
    intro lo so lo' so'
    obtain ⟨a⟩ := nonempty_dottedKhovanovComplex_iso_of_orders R A lo lo' so so'
    exact (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a)
  | symm A B _ ih => exact fun lo so lo' so' => (ih lo' so' lo so).map Iso.symm
  | trans A B C _ _ ih1 ih2 =>
    intro lo so lo' so'
    obtain ⟨lo₀, so₀⟩ := B.nonempty_linearOrder
    obtain ⟨i1⟩ := ih1 lo so lo₀ so₀
    obtain ⟨i2⟩ := ih2 lo₀ so₀ lo' so'
    exact ⟨i1 ≪≫ i2⟩

/-- **The Khovanov complex over dotted cobordisms of an oriented tangle.**  Two diagrams of one
oriented tangle have Khovanov complexes over dotted cobordisms that are isomorphic in the
category of formal complexes over the dotted cobordisms of degree `0` modulo homotopy, for all
orders of the crossings and of the states: up to homotopy equivalences of degree `0` the
complex depends on the tangle only. -/
theorem nonempty_komH_iso_dottedKhovanovComplex {T T' : OrientedTangleDiagram s}
    (h : (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T') (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty ((⟨dottedKhovanovComplex R T lo so⟩ : KomH (Mat_ (ShiftedDotted R s.length))) ≅
      ⟨dottedKhovanovComplex R T' lo' so'⟩) :=
  nonempty_komH_iso_dottedKhovanovComplex_of_eqvGen R (Quot.eqvGen_exact h) lo so lo' so'

/-- **The Khovanov complex over dotted cobordisms is a morphism of planar algebras.**  The
isomorphism classes of the formal complexes of dotted cobordisms of degree `0` modulo homotopy
form a planar algebra `B` whose operations are induced by the operations `D.dottedComplexOp` of
the planar arc diagrams.  There is a map `Φ` from the oriented tangles to these classes that
sends the tangle of every diagram to the class of its Khovanov complex over dotted cobordisms,
for all the auxiliary orders, and `Φ` is a morphism from the oriented planar algebra `C` of the
oriented tangles to `B` regarded as an oriented planar algebra, `B'`. -/
theorem exists_planarAlgebra_morphism_dottedKhovanovComplex :
    let Cl := fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k))))
    ∃ (B : PlanarAlgebraB Cl) (Φ : ∀ s, OrientedTangle s → Cl s.length)
      (C : OrientedPlanarAlgebra OrientedTangle)
      (B' : OrientedPlanarAlgebra fun s => Cl s.length),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.dottedComplexOp Ω⟩) ∧
      (∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder (Fin T.numCrossings))
        (so : LinearOrder (Fin T.numCrossings → Bool)),
        Φ s (Quot.mk _ T) = Quotient.mk _ ⟨dottedKhovanovComplex R T lo so⟩) ∧
      OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ :=
  exists_planarAlgebra_dottedKhovanovComplex R
    (fun _ _ _ h => nonempty_komH_iso_dottedKhovanovComplex R h)
    (fun _ _ _ h lo so lo' so' =>
      (nonempty_dottedKhovanovComplex_iso_of_codeIso R h lo so lo' so').elim fun a =>
        (KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a))

end BarNatan
