import Canon.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.ModelMove
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarEuler
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.PlanarRelabel
import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.WireAct

/-!
# Invariance of the Khovanov bracket: from local moves to tangle diagrams

Bar-Natan proves the invariance of the formal Khovanov bracket under the Reidemeister moves
(*Khovanov's homology for tangles and cobordisms*, Theorem 1) for the three local pictures of
the moves, and then appeals to the planar algebra structure: a move takes place in a hole of a
planar arc diagram, and the bracket of the composite diagram is the operation of the arc diagram
applied to the brackets of the pieces.  This file carries out that reduction.

* `BarNatan.nonempty_bracket_obj_iso_of_codeIso`: the brackets of two codes of one oriented tangle
  diagram (a renumbering of the crossings with rotations of the numbering of their darts) are
  isomorphic complexes.
* `BarNatan.OrientedTangleDiagram.RMove.nonempty_bracket_iso`: if the brackets of the two sides
  of every local move are homotopy equivalent, then the brackets of two tangle diagrams in the
  disk that differ by a Reidemeister move are isomorphic modulo homotopy.
* `BarNatan.nonempty_bracket_iso_of_eqvGen`: hence the bracket modulo homotopy depends only on
  the oriented tangle.

All statements hold for all orders of the crossings and of the states.
-/

open CategoryTheory

namespace BarNatan

section Cube

universe v u

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {C : Type u}
  [Category.{v} C] [Preadditive C]

/-- Two commutative cubes whose vertices are isomorphic along a renaming `f` of the coordinates,
by isomorphisms that commute with the maps of the cubes, have isomorphic formal complexes, for
all orders of the coordinates and of the vertices. -/
theorem nonempty_cubeComplex_iso_of_reindex (f : ι ≃ ι') {X : (ι → Bool) → C}
    {X' : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {e' : ∀ s s', X' s ⟶ X' s'}
    (he : IsCommCube e) (he' : IsCommCube e') (θ : ∀ s, X s ≅ X' (cubeReindex f s))
    (hθ : ∀ s s', (θ s).hom ≫ e' (cubeReindex f s) (cubeReindex f s') = e s s' ≫ (θ s').hom)
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (lo' : LinearOrder ι')
    (so' : LinearOrder (ι' → Bool)) (shift : ℤ) :
    Nonempty (cubeComplex e he lo so shift ≅ cubeComplex e' he' lo' so' shift) := by
  let lo₁ : LinearOrder ι := @LinearOrder.lift' _ _ lo' f f.injective
  obtain ⟨i1⟩ := nonempty_cubeComplex_iso e he lo lo₁ so so shift
  have i2 := cubeComplexMapIso he (he'.reindex f) θ (fun s t _ => (hθ s t).symm) lo₁ so shift
  have i3 := cubeComplexReindexIso f he' lo₁ lo' (fun _ _ => Iff.rfl) so so' shift
  exact ⟨i1 ≪≫ i2 ≪≫ i3⟩

end Cube

/-- The sign of a crossing does not change when the numbering of its darts is rotated by `ρ`
and the over strand is renamed accordingly; here `b p` tells whether the strand is directed away
from the dart `p`, and `o` whether the strand through the darts `1` and `3` is the over
strand. -/
theorem sign_rot : ∀ b : Fin 4 → Bool, (∀ p, b (p + 2) = !b p) → ∀ (ρ : Fin 4) (o : Bool),
    ((b (0 - ρ) == b (1 - ρ)) != (o != decide (ρ = 1 ∨ ρ = 3))) = ((b 0 == b 1) != o) := by
  decide

variable {s : List Bool}

namespace OrientedTangleDiagram

/-- Two oriented tangle diagrams with the same crossings, arcs, over strands and directions have
the same crossings, arcs and over strands. -/
theorem CodeIso.toTangleDiagram {T T' : OrientedTangleDiagram s} (h : T.CodeIso T') :
    T.toTangleDiagram.CodeIso T'.toTangleDiagram := by
  obtain ⟨hl, e, r, hp, ho, -⟩ := h
  exact ⟨hl, e, r, hp, ho⟩

/-- Two oriented tangle diagrams with the same crossings, arcs, over strands and directions have
the same number of negative crossings. -/
theorem CodeIso.numNegative_eq {T T' : OrientedTangleDiagram s} (h : T.CodeIso T') :
    T.numNegative = T'.numNegative := by
  obtain ⟨-, e, r, -, ho, hst⟩ := h
  have hsign : ∀ c, T'.sign (e c) = T.sign c := by
    intro c
    have h0 : ∀ p : Fin 4, T'.start (Sum.inr ⟨e c, p⟩) = T.start (Sum.inr ⟨c, p - r c⟩) := by
      intro p
      have := hst (Sum.inr ⟨c, p - r c⟩)
      change T'.start (Sum.inr ⟨e c, p - r c + r c⟩) = _ at this
      rwa [sub_add_cancel] at this
    unfold OrientedTangleDiagram.sign
    rw [h0 0, h0 1, ho c,
      sign_rot (fun p => T.start (Sum.inr ⟨c, p⟩)) (fun p => T.start_opp c p) (r c) (T.oddOver c)]
  unfold OrientedTangleDiagram.numNegative
  refine Finset.card_equiv e fun c => ?_
  rw [Finset.mem_filter, Finset.mem_filter, hsign c]
  simp

end OrientedTangleDiagram

/-- **Invariance under relabelling.**  The brackets of two oriented tangle diagrams with the same
crossings, arcs, over strands and directions, up to a renumbering of the crossings and of their
darts, are isomorphic complexes, for all orders of the crossings and of the states. -/
theorem nonempty_bracket_obj_iso_of_codeIso {T T' : OrientedTangleDiagram s} (h : T.CodeIso T')
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
    (so' : LinearOrder T'.State) :
    Nonempty ((bracket T lo so).obj ≅ (bracket T' lo' so').obj) := by
  obtain ⟨e, θ, hθ⟩ := h.toTangleDiagram.exists_cubeEdgeMap_iso
  by_cases hc : IsCommCube T.cubeEdgeMap
  · have hc' : IsCommCube T'.cubeEdgeMap :=
      IsCommCube.of_reindex e (IsCommCube.of_isCubeHom hc θ fun s t _ => (hθ s t).symm)
    rw [bracket_obj_of_isCommCube T hc, bracket_obj_of_isCommCube T' hc', h.numNegative_eq]
    exact nonempty_cubeComplex_iso_of_reindex e hc hc' θ hθ lo so lo' so' _
  · have hc' : ¬ IsCommCube T'.cubeEdgeMap := fun hc' =>
      hc (IsCommCube.of_isCubeHom (hc'.reindex e) (fun s => (θ s).symm)
        (IsCubeHom.inv θ fun s t _ => (hθ s t).symm))
    rw [bracket_obj_of_not_isCommCube T hc, bracket_obj_of_not_isCommCube T' hc']
    exact ⟨Iso.refl _⟩

/-- The brackets of an oriented tangle diagram for two choices of the orders of the crossings
and of the states are isomorphic in the category of formal complexes modulo homotopy. -/
theorem nonempty_bracket_iso_of_orders (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    Nonempty ((⟨bracket T lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅ ⟨bracket T lo' so'⟩) := by
  obtain ⟨φ⟩ := nonempty_bracket_obj_iso T lo lo' so so'
  exact (KomH.nonempty_iso_iff (bracket T lo so) (bracket T lo' so')).2
    ⟨HomotopyEquiv.ofIso φ⟩

/-- The brackets of two oriented tangle diagrams with the same crossings, arcs, over strands and
directions are isomorphic in the category of formal complexes modulo homotopy, for all orders of
the crossings and of the states. -/
theorem nonempty_bracket_iso_of_codeIso {T T' : OrientedTangleDiagram s} (h : T.CodeIso T')
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
    (so' : LinearOrder T'.State) :
    Nonempty ((⟨bracket T lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅ ⟨bracket T' lo' so'⟩) := by
  obtain ⟨φ⟩ := nonempty_bracket_obj_iso_of_codeIso h lo so lo' so'
  exact (KomH.nonempty_iso_iff (bracket T lo so) (bracket T' lo' so')).2
    ⟨HomotopyEquiv.ofIso φ⟩

/-- The brackets of two records of one oriented tangle diagram are isomorphic in the category of
formal complexes modulo homotopy, for all orders of the crossings and of the states. -/
theorem nonempty_bracket_iso_of_iso {T T' : OrientedTangleDiagram s} (h : T.Iso T')
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
    (so' : LinearOrder T'.State) :
    Nonempty ((⟨bracket T lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅ ⟨bracket T' lo' so'⟩) :=
  nonempty_bracket_iso_of_codeIso h.codeIso lo so lo' so'

namespace TangleDiagram

/-- The cube of a tangle diagram is commutative, and its maps from a state to itself are
identities: the diagram lies in the disk. -/
theorem isCommCube_cubeEdgeMap_of_isDrawable {k : ℕ} (T : TangleDiagram k) :
    IsCommCube T.cubeEdgeMap ∧ ∀ u : T.State, T.cubeEdgeMap u u = 𝟙 _ := by
  have hO : T.HasComposedArcs := fun s q => ArcDiagram.IsDrawable.smoothing_pair T.planar _ q
  obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard T.planar fun _ => ⟨2, rfl⟩
  exact ⟨T.isCommCube_cubeEdgeMap ht hO, T.cubeEdgeMap_self hO⟩

/-- The cube of formal combinations of cobordisms of a tangle diagram is commutative: the
diagram lies in the disk, and no local relation is needed for that. -/
theorem isCommCube_cubeFreeMap_of_isDrawable {k : ℕ} (T : TangleDiagram k) :
    IsCommCube T.cubeFreeMap := by
  have hO : T.HasComposedArcs := fun s q => ArcDiagram.IsDrawable.smoothing_pair T.planar _ q
  obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard T.planar fun _ => ⟨2, rfl⟩
  exact T.isCommCube_cubeFreeMap ht hO

/-- There are linear orders of the crossings and of the states of a tangle diagram. -/
theorem nonempty_linearOrder {k : ℕ} (T : TangleDiagram k) :
    Nonempty (LinearOrder T.Crossing × LinearOrder T.State) :=
  ⟨inferInstance, LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)⟩

end TangleDiagram

/-- **The Khovanov bracket of a tangle diagram, regarded within `Kob`**, is the formal complex
of the cube of the classes of its edge cobordisms modulo the local relations: the complex
`bracket T lo so` with which the proofs work. -/
theorem toKob_obj_khovanovBracket {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (toKob s.length).obj (khovanovBracket T lo so) = bracket T lo so :=
  toKob_obj_khovanovBracket_of_isCommCube T T.isCommCube_cubeFreeMap_of_isDrawable lo so

/-- **A move inside a larger planar diagram.**  Let oriented tangle diagrams in disks be placed
into the holes of an oriented planar arc diagram `D`, and let the diagrams `T i` and `T' i`
agree in all holes but one, where their brackets are isomorphic modulo homotopy for all orders.
Then the brackets of the two composite diagrams are isomorphic modulo homotopy, for all
orders. -/
theorem ArcDiagram.nonempty_bracket_iso_wireActOriented {d : ℕ} {ss : Fin d → List Bool}
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD : D.IsDrawable)
    (hO : D.IsOrientedBy ss s) (T T' : ∀ i, OrientedTangleDiagram (ss i)) (i₀ : Fin d)
    (hne : ∀ j, j ≠ i₀ → T j = T' j)
    (h₀ : ∀ (lo₁ : LinearOrder (T i₀).Crossing) (so₁ : LinearOrder (T i₀).State)
      (lo₂ : LinearOrder (T' i₀).Crossing) (so₂ : LinearOrder (T' i₀).State),
      Nonempty ((⟨bracket (T i₀) lo₁ so₁⟩ : KomH (Mat_ (Cob3l (ss i₀).length))) ≅
        ⟨bracket (T' i₀) lo₂ so₂⟩))
    (lo : LinearOrder (D.wireActOriented hD hO T).Crossing)
    (so : LinearOrder (D.wireActOriented hD hO T).State)
    (lo' : LinearOrder (D.wireActOriented hD hO T').Crossing)
    (so' : LinearOrder (D.wireActOriented hD hO T').State) :
    Nonempty ((⟨bracket (D.wireActOriented hD hO T) lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅
      ⟨bracket (D.wireActOriented hD hO T') lo' so'⟩) := by
  have hT : ∀ i, (T i).arcs.IsDrawable := fun i => (T i).planar
  have hT' : ∀ i, (T' i).arcs.IsDrawable := fun i => (T' i).planar
  obtain ⟨ψ, hψ⟩ := D.exists_nested_iso_reindex_subst (fun i => (T i).arcs) finSigmaFinEquiv
    (ArcDiagram.exists_subst_map_iso D (fun i => (T i).arcs) hD hT)
    (ArcDiagram.exists_reindex_map_iso finSigmaFinEquiv (D.subst fun i => (T i).arcs)
      (ArcDiagram.IsDrawable.subst hD hT).smoothing_pair)
  obtain ⟨ψ', hψ'⟩ := D.exists_nested_iso_reindex_subst (fun i => (T' i).arcs) finSigmaFinEquiv
    (ArcDiagram.exists_subst_map_iso D (fun i => (T' i).arcs) hD hT')
    (ArcDiagram.exists_reindex_map_iso finSigmaFinEquiv (D.subst fun i => (T' i).arcs)
      (ArcDiagram.IsDrawable.subst hD hT').smoothing_pair)
  exact D.nonempty_iso_bracket_wireActOriented hD hO (D.coblOp hD) (fun P => Iso.refl _)
    (fun P P' C => (Category.comp_id _).trans ((D.coblOp_map hD C).trans (Category.id_comp _).symm))
    (D.isSlotAdditive_coblOp hD) T T' ψ hψ ψ' hψ'
    (fun i => (T i).isCommCube_cubeEdgeMap_of_isDrawable.1)
    (fun i => (T i).isCommCube_cubeEdgeMap_of_isDrawable.2)
    (fun i => (T' i).isCommCube_cubeEdgeMap_of_isDrawable.1)
    (fun i => (T' i).isCommCube_cubeEdgeMap_of_isDrawable.2)
    i₀ hne h₀ lo so lo' so'

/-- **From local moves to Reidemeister moves.**  Suppose that the brackets of the two sides of
every local Reidemeister move are homotopy equivalent.  If an oriented tangle diagram arises
from another one by a Reidemeister move, then their brackets are isomorphic in the category of
formal complexes modulo homotopy, for all orders of the crossings and of the states. -/
theorem OrientedTangleDiagram.RMove.nonempty_bracket_iso
    (hloc : ∀ {s : List Bool} (L L' : OrientedTangleDiagram s),
      TangleDiagram.ModelMove L.toTangleDiagram L'.toTangleDiagram →
      ∀ (lo : LinearOrder L.Crossing) (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing)
        (so' : LinearOrder L'.State),
        Nonempty (HomotopyEquiv (bracket L lo so).obj (bracket L' lo' so').obj))
    {T T' : OrientedTangleDiagram s} (h : T.RMove T') :
    ∀ (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
      (so' : LinearOrder T'.State),
      Nonempty ((⟨bracket T lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅ ⟨bracket T' lo' so'⟩) := by
  induction h with
  | r1 b a =>
    intro lo so lo' so'
    exact (KomH.nonempty_iso_iff _ _).2 (hloc _ _ (TangleDiagram.ModelMove.r1 b) lo so lo' so')
  | r2 a c =>
    intro lo so lo' so'
    exact (KomH.nonempty_iso_iff _ _).2 (hloc _ _ TangleDiagram.ModelMove.r2 lo so lo' so')
  | r3 h a b c =>
    intro lo so lo' so'
    exact (KomH.nonempty_iso_iff _ _).2 (hloc _ _ (TangleDiagram.ModelMove.r3 h) lo so lo' so')
  | symm _ ih =>
    intro lo so lo' so'
    exact (ih lo' so' lo so).map CategoryTheory.Iso.symm
  | @relabel s T T' T'' _ hiso ih =>
    intro lo so lo'' so''
    obtain ⟨lo', so'⟩ := T'.nonempty_linearOrder
    obtain ⟨i1⟩ := ih lo so lo' so'
    obtain ⟨i2⟩ := nonempty_bracket_iso_of_iso hiso lo' so' lo'' so''
    exact ⟨i1 ≪≫ i2⟩
  | @act d ss s D T T' i m m' J ν hJ J' ν' hJ' _ hj ih =>
    intro lo so lo' so'
    obtain ⟨lo₁, so₁⟩ := (D.toPlanarArcCode.toArcDiagram.wireActOriented
      D.toPlanarArcCode.isRegions.1 D.oriented T).nonempty_linearOrder
    obtain ⟨lo₂, so₂⟩ := (D.toPlanarArcCode.toArcDiagram.wireActOriented
      D.toPlanarArcCode.isRegions.1 D.oriented T').nonempty_linearOrder
    obtain ⟨i1⟩ := nonempty_bracket_iso_of_codeIso
      (OrientedPlanarArcCode.isActOriented_composite hJ ν).codeIso lo so lo₁ so₁
    obtain ⟨i2⟩ := D.toPlanarArcCode.toArcDiagram.nonempty_bracket_iso_wireActOriented
      D.toPlanarArcCode.isRegions.1 D.oriented T T' i hj ih lo₁ so₁ lo₂ so₂
    obtain ⟨i3⟩ := nonempty_bracket_iso_of_codeIso
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν').codeIso lo' so' lo₂ so₂
    exact ⟨i1 ≪≫ i2 ≪≫ i3.symm⟩

/-- **The bracket is an invariant of oriented tangles.**  Suppose that the brackets of the two
sides of every local Reidemeister move are homotopy equivalent.  If two oriented tangle diagrams
are related by a chain of relabellings and Reidemeister moves, then their brackets are
isomorphic in the category of formal complexes modulo homotopy, for all orders of the crossings
and of the states. -/
theorem nonempty_bracket_iso_of_eqvGen
    (hloc : ∀ {s : List Bool} (L L' : OrientedTangleDiagram s),
      TangleDiagram.ModelMove L.toTangleDiagram L'.toTangleDiagram →
      ∀ (lo : LinearOrder L.Crossing) (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing)
        (so' : LinearOrder L'.State),
        Nonempty (HomotopyEquiv (bracket L lo so).obj (bracket L' lo' so').obj))
    {A B : OrientedTangleDiagram s}
    (h : Relation.EqvGen (fun T T' : OrientedTangleDiagram s =>
      T.Iso T' ∨ OrientedTangleDiagram.RMove T T') A B) :
    ∀ (lo : LinearOrder A.Crossing) (so : LinearOrder A.State)
      (lo' : LinearOrder B.Crossing) (so' : LinearOrder B.State),
      Nonempty ((⟨bracket A lo so⟩ : KomH (Mat_ (Cob3l s.length))) ≅ ⟨bracket B lo' so'⟩) := by
  induction h with
  | rel A B h =>
    intro lo so lo' so'
    rcases h with h | h
    · exact nonempty_bracket_iso_of_iso h lo so lo' so'
    · exact h.nonempty_bracket_iso hloc lo so lo' so'
  | refl A => exact fun lo so lo' so' => nonempty_bracket_iso_of_orders A lo lo' so so'
  | symm A B _ ih => exact fun lo so lo' so' => (ih lo' so' lo so).map Iso.symm
  | trans A B C _ _ ih1 ih2 =>
    intro lo so lo' so'
    obtain ⟨lo₀, so₀⟩ := B.nonempty_linearOrder
    obtain ⟨i1⟩ := ih1 lo so lo₀ so₀
    obtain ⟨i2⟩ := ih2 lo₀ so₀ lo' so'
    exact ⟨i1 ≪≫ i2⟩

end BarNatan
