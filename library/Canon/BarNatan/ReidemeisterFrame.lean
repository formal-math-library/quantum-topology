/-
The local map of a Reidemeister frame: the chain map of degree `0` between the Khovanov complexes
of two link diagrams that differ by a Reidemeister move inside a disk.
-/
import Canon.BarNatan.KhovanovComplex
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.BracketMapDegree
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieLocalChainMap

/-!
# The local map of a Reidemeister frame

Two oriented link diagrams that differ by one Reidemeister move differ inside a disk, the frame
of the move, and agree outside it.  The proof of the invariance of the Khovanov bracket gives a
chain map between the brackets of the two tangle diagrams inside the frame; placed into the
outer part of the diagrams by the planar algebra operation, with the identity on the outer part,
it becomes a chain map between the brackets of the two link diagrams.  Its matrix entries are
homogeneous of the difference of the degree shifts of the two brackets, so it is a morphism
between the brackets with their homological and quantum shifts, the Khovanov complexes of the two
link diagrams: the local map of the frame.

## Main definitions

* `BarNatan.LocalStep.IsReidemeister`: the elementary string interactions in their local form
  that are Reidemeister moves.
* `BarNatan.reidemeisterFrameMap`: the local map of a Reidemeister frame.
-/

open CategoryTheory

namespace BarNatan

/-- An elementary string interaction in its local form is a **Reidemeister move**: a first,
second or third move or the inverse of one; the birth and the death of a circle and the saddle
are not. -/
def LocalStep.IsReidemeister {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') : Prop :=
  σ.rec (r1 := fun _ _ => True) (r1Inv := fun _ _ => True) (r2 := fun _ _ => True)
    (r2Inv := fun _ _ => True) (r3 := fun _ _ _ _ => True) (r3Inv := fun _ _ _ _ => True)
    (birth := fun _ => False) (death := fun _ => False) (saddle := fun _ => False)

/-- The entries of the chain map of a Reidemeister move are those of a homotopy equivalence of
degree `0` between the brackets of its two sides. -/
theorem LocalStep.IsReidemeister.exists_localEquiv : ∀ {s : List Bool}
    {L L' : OrientedTangleDiagram s} {σ : LocalStep L L'}, σ.IsReidemeister →
    ∃ E : LocalEquiv L L', E.entry = σ.entry
  | _, _, _, .r1 b a, _ => LocalStep.exists_localEquiv_r1 b a
  | _, _, _, .r1Inv b a, _ => LocalStep.exists_localEquiv_r1Inv b a
  | _, _, _, .r2 a c, _ => LocalStep.exists_localEquiv_r2 a c
  | _, _, _, .r2Inv a c, _ => LocalStep.exists_localEquiv_r2Inv a c
  | _, _, _, .r3 h a b c, _ => LocalStep.exists_localEquiv_r3 h a b c
  | _, _, _, .r3Inv h a b c, _ => LocalStep.exists_localEquiv_r3Inv h a b c
  | _, _, _, .birth _, h => h.elim
  | _, _, _, .death _, h => h.elim
  | _, _, _, .saddle _, h => h.elim

/-- A chain map `f` between complexes of formal direct sums of smoothings whose entries in the
degree `r` are homogeneous of degree `m r - m' r` commutes with the differentials of the two
complexes with their chain objects shifted by `m` and by `m'`, its entries being taken as
morphisms of degree `0` between the shifted smoothings. -/
theorem ShiftedSmoothing.shiftComplex_comm {k : ℕ} {K K' : CochainComplex (Mat_ (Cob3l k)) ℤ}
    {m m' : ℤ → ℤ}
    {hK : ∀ r a b, K.d r (r + 1) a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
      ((K.X (r + 1)).X b).smoothing (m r - m (r + 1))}
    {hK' : ∀ r a b, K'.d r (r + 1) a b ∈ Cob3l.homogeneous ((K'.X r).X a).smoothing
      ((K'.X (r + 1)).X b).smoothing (m' r - m' (r + 1))}
    (f : K ⟶ K')
    (hf : ∀ r a b, f.f r a b ∈ Cob3l.homogeneous ((K.X r).X a).smoothing
      ((K'.X r).X b).smoothing (m r - m' r))
    (r r' : ℤ) (h : (ComplexShape.up ℤ).Rel r r') :
    ((fun a b => ⟨f.f r a b, hf r a b⟩ :
        (ShiftedSmoothing.shiftComplex K m hK).X r ⟶
          (ShiftedSmoothing.shiftComplex K' m' hK').X r)) ≫
        (ShiftedSmoothing.shiftComplex K' m' hK').d r r' =
      (ShiftedSmoothing.shiftComplex K m hK).d r r' ≫
        ((fun a b => ⟨f.f r' a b, hf r' a b⟩ :
          (ShiftedSmoothing.shiftComplex K m hK).X r' ⟶
            (ShiftedSmoothing.shiftComplex K' m' hK').X r')) := by
  obtain rfl : r + 1 = r' := h
  have hd : (ShiftedSmoothing.shiftComplex K m hK).d r (r + 1) =
      fun a b => ⟨K.d r (r + 1) a b, hK r a b⟩ := by
    exact CochainComplex.of_d (fun r => ShiftedSmoothing.shiftObj (K.X r) (m r))
      (fun r a b => ⟨K.d r (r + 1) a b, hK r a b⟩) r
  have hd' : (ShiftedSmoothing.shiftComplex K' m' hK').d r (r + 1) =
      fun a b => ⟨K'.d r (r + 1) a b, hK' r a b⟩ := by
    exact CochainComplex.of_d (fun r => ShiftedSmoothing.shiftObj (K'.X r) (m' r))
      (fun r a b => ⟨K'.d r (r + 1) a b, hK' r a b⟩) r
  rw [hd, hd']
  funext a c
  refine Subtype.ext ?_
  have h : ∑ b, f.f r a b ≫ K'.d r (r + 1) b c = ∑ b, K.d r (r + 1) a b ≫ f.f (r + 1) b c :=
    congrFun (congrFun (f.comm r (r + 1)) a) c
  refine ((AddSubgroup.val_finsetSum _ _ _).trans h).trans ?_
  symm
  exact AddSubgroup.val_finsetSum _ _ _

section Frame

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (ρ : {σ : LocalStep L L' // σ.IsReidemeister})
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **The chain map of a Reidemeister move inside a link diagram has degree `0`.**  Every matrix
entry, in the homological degree `r`, of the chain map of the step of a movie in which the move
`ρ` takes place in the hole `0` of `D` is homogeneous of the difference of the shifts
`r + n₊ - n₋` of the two link diagrams. -/
theorem movieMap_act_f_mem_homogeneous (r : ℤ)
    (a : (((toKob 0).obj (khovanovBracket (D.composite (withActive L T) J ν hJ)
      Fin.instLinearOrder (so _))).obj.X r).ι)
    (b : (((toKob 0).obj (khovanovBracket (D.composite (withActive L' T) J' ν' hJ')
      Fin.instLinearOrder (so _))).obj.X r).ι) :
    ((Movie.map so ((Movie.nil _).snoc (.act D ρ.1 T J ν hJ J' ν' hJ'))).hom.f r) a b ∈
      Cob3l.homogeneous _ _
        (r + (D.composite (withActive L T) J ν hJ).numPositive -
            (D.composite (withActive L T) J ν hJ).numNegative -
          (r + (D.composite (withActive L' T) J' ν' hJ').numPositive -
            (D.composite (withActive L' T) J' ν' hJ').numNegative)) := by
  obtain ⟨E, hE⟩ := ρ.2.exists_localEquiv
  have e : Movie.map so ((Movie.nil _).snoc (.act D ρ.1 T J ν hJ J' ν' hJ')) =
      bracketMap _ _ (so _) (so _) (D.actEntry ρ.1.entry T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry ρ.1.entry T J ν hJ J' ν' hJ' ρ.1.isChainMap_entry) :=
    Category.id_comp _
  rw [e]
  have h := bracketMap_f_mem_homogeneous (so _) (so _) _
    (D.isChainMap_actEntry ρ.1.entry T J ν hJ J' ν' hJ' ρ.1.isChainMap_entry) 0
    (D.actEntry_mem_homogeneous ρ.1.entry T J ν hJ J' ν' hJ' 0 fun t u =>
      (add_zero (LocalEquiv.grade L t - LocalEquiv.grade L' u)).symm ▸ hE ▸ E.degree t u)
    r a b
  convert h using 2
  ring

/-- The **local map of a Reidemeister frame**: the chain map between the Khovanov complexes of
two oriented link diagrams that differ by one Reidemeister move inside a disk, the frame.

The frame is the hole `0` of the oriented planar arc diagram `D`.  The tangle diagrams `L` and
`L'` inside it are the two sides of the Reidemeister move `ρ` in its local form: a first, second
or third move, or the inverse of one.  The outer part of the two link diagrams, the same for
both, is made of `D` and of the tangle diagrams `T j` in its other holes; the two link diagrams
are the composites of `D` with `L`, respectively `L'`, and the `T j`, recorded with the
numberings `J`, `J'` of their regions and the orders `ν`, `ν'` of their closed curves through
the seams.

The local map goes from the Khovanov complex of the first link diagram to that of the second:
the brackets with their homological shift and with the smoothings in homological degree `r`
shifted by `r + n₊ - n₋`.  Its entry between two states of the two link diagrams is the entry
that `D` composes from the frame map in the hole `0` and from the identities of the brackets of
the `T j` in the other holes; the frame map is the chain map between the brackets of `L` and
`L'` that the proof of the invariance of the bracket builds: of its two chain maps, inverse to
each other up to homotopy, the one in the direction of `ρ`.  These are the entries of the chain
map of the movie whose only step is the move `ρ` in the frame, and each of them is homogeneous
of the difference of the shifts of its two smoothings.

See more: bar-natan-tangles-cobordisms p.30
Convention: the coefficients are the integers; the outer diagram is a planar arc diagram around the frame with tangle diagrams in its other holes; the complexes are `khovanovComplex`, the brackets with their shifts over `Cob³/l`, crossings ordered by their numbers and the states of a diagram `Z` by `so Z`. -/
noncomputable def reidemeisterFrameMap
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (ρ : {σ : LocalStep L L' // σ.IsReidemeister})
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') :
    khovanovComplex (D.composite (withActive L T) J ν hJ) Fin.instLinearOrder (so _) ⟶
      khovanovComplex (D.composite (withActive L' T) J' ν' hJ') Fin.instLinearOrder (so _) :=
  ObjectProperty.homMk
    { f := fun r a b =>
        ⟨(Movie.map so ((Movie.nil _).snoc (.act D ρ.1 T J ν hJ J' ν' hJ'))).hom.f r a b,
          movieMap_act_f_mem_homogeneous so D ρ T J ν hJ J' ν' hJ' r a b⟩
      comm' := ShiftedSmoothing.shiftComplex_comm _
        (movieMap_act_f_mem_homogeneous so D ρ T J ν hJ J' ν' hJ') }

end Frame

end BarNatan
