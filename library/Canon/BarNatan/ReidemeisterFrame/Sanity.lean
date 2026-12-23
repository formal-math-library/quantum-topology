/-
Tests of the local map of a Reidemeister frame.
-/
import Canon.BarNatan.GradedHomology.Sanity
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.ReidemeisterFrame
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.CrossinglessBracket
import Canon.Lemmas.BarNatan.HomologyPartDegree
import Canon.Lemmas.BarNatan.KhovanovBracketHom
import Canon.Lemmas.BarNatan.MovieLocalInverse

/-!
# Tests of the local map of a Reidemeister frame

The local map `BarNatan.reidemeisterFrameMap` is tested against what the source says about it.
The two link diagrams are taken with numberings `N`, `N'` of their regions and of their closed
curves through the seams, and `frameMap` is the chain map between their brackets beneath the
local map: the same entries, with the degree shifts of the smoothings forgotten.

* The frames are those of the three Reidemeister moves and of their inverses, the interactions
  with a crossing.
* The frame maps are the explicit chain maps of the invariance proof: the local map has the
  entries that the outer diagram induces from `kinkEntry` and `kinkEntryInv` for the first move
  and its inverse, from `bigonEntry` and `bigonEntryInv` for the second, from `triangleEntry`
  and `triangleEntryInv` for the third.
* The local maps of a move and of the inverse move in the same frame are inverse to each other
  modulo homotopy, for each of the three moves.
* The local map is a homotopy equivalence: an isomorphism modulo homotopy, whatever the outer
  diagram; it induces isomorphisms on the homology under every additive functor.
* The local map is the chain map of the step of a movie in which the move takes place, and the
  only morphism between the two Khovanov complexes above this chain map.
* The local map is not null-homotopic when one of the two link diagrams has no crossing, as for
  the curl that the outer arc closes up to a circle; there it is not its own negative either.
* The map on the Khovanov homology preserves both gradings: the induced homomorphism on `Hⁱ`
  carries the group `H^{i,j}` of the first link diagram bijectively onto the group `H^{i,j}` of
  the second.  So the closed curl has the Khovanov homology of the circle, in the bidegrees
  `(0, 1)` and `(0, -1)`.
-/

namespace BarNatan.ReidemeisterFrameSanity

open CategoryTheory MovieSanity

/-! ### The frames -/

/-- The elementary string interactions that are Reidemeister moves are those with a crossing on
one of their two sides: the first, second and third moves and their inverses, and no birth,
death or saddle. -/
theorem isReidemeister_iff : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L'), σ.IsReidemeister ↔ L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0
  | _, _, _, .r1 _ _ => ⟨fun _ => Or.inl Nat.one_ne_zero, fun _ => trivial⟩
  | _, _, _, .r1Inv _ _ => ⟨fun _ => Or.inr Nat.one_ne_zero, fun _ => trivial⟩
  | _, _, _, .r2 _ _ => ⟨fun _ => Or.inl (Nat.succ_ne_zero 1), fun _ => trivial⟩
  | _, _, _, .r2Inv _ _ => ⟨fun _ => Or.inr (Nat.succ_ne_zero 1), fun _ => trivial⟩
  | _, _, _, .r3 _ _ _ _ => ⟨fun _ => Or.inl (Nat.succ_ne_zero 2), fun _ => trivial⟩
  | _, _, _, .r3Inv _ _ _ _ => ⟨fun _ => Or.inl (Nat.succ_ne_zero 2), fun _ => trivial⟩
  | _, _, _, .birth _ => ⟨False.elim, fun h => h.elim (fun h => h rfl) fun h => h rfl⟩
  | _, _, _, .death _ => ⟨False.elim, fun h => h.elim (fun h => h rfl) fun h => h rfl⟩
  | _, _, _, .saddle _ => ⟨False.elim, fun h => h.elim (fun h => h rfl) fun h => h rfl⟩

/-- The frame map of a Reidemeister frame, the chain map between the brackets of the two tangle
diagrams inside the frame, is a homotopy equivalence: its entries are those of a homotopy
equivalence of degree `0`. -/
theorem exists_localEquiv_frame {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}
    (ρ : {σ : LocalStep L L' // σ.IsReidemeister}) :
    ∃ E : LocalEquiv L L', E.entry = ρ.1.entry := by
  obtain ⟨σ, hσ⟩ := ρ
  rcases σ.exists_localEquiv_or_numCrossings_eq_zero with h | ⟨h, h'⟩
  · exact h
  · exact ((isReidemeister_iff σ).1 hσ).elim (fun h₁ => (h₁ h).elim) fun h₁ => (h₁ h').elim

/-! ### The local map between two numbered composite diagrams -/

section Numbered

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (ρ : {σ : LocalStep L L' // σ.IsReidemeister})
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))

/-- The chain map between the brackets beneath the local map of the Reidemeister frame of the
move `ρ` in the hole `0` of `D`: the local map between the Khovanov complexes of the two link
diagrams, recorded with the numberings `N` and `N'` of their regions and of their closed curves
through the seams, with the degree shifts of the smoothings forgotten. -/
noncomputable abbrev frameMap :
    (toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _)) ⟶
      (toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _)) :=
  khovanovBracketHom (reidemeisterFrameMap so D ρ T N.region N.seam N.isRegionGluing N'.region
    N'.seam N'.isRegionGluing)

/-- **The local map of a Reidemeister frame is the chain map of a step of a movie**: the step in
which the Reidemeister move of the frame takes place inside the outer diagram. -/
theorem frameMap_eq_map :
    frameMap so D ρ T N N' =
      (MovieStep.act D ρ.1 T N.region N.seam N.isRegionGluing N'.region N'.seam
        N'.isRegionGluing).map (so _) (so _) := by
  have e : Movie.map so ((Movie.nil _).snoc (.act D ρ.1 T N.region N.seam N.isRegionGluing
      N'.region N'.seam N'.isRegionGluing)) =
      (MovieStep.act D ρ.1 T N.region N.seam N.isRegionGluing N'.region N'.seam
        N'.isRegionGluing).map (so _) (so _) :=
    Category.id_comp _
  rw [← e]
  rfl

/-- **The local map is the frame map composed with the identity of the outer part.**  It is the
chain map between the brackets of the two link diagrams whose entry between two states is the
entry that the outer diagram `D` induces from the entries of the frame map in the hole `0` and
from the identities in the other holes. -/
theorem frameMap_eq :
    frameMap so D ρ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry ρ.1.entry T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry ρ.1.entry T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing ρ.1.isChainMap_entry) :=
  frameMap_eq_map so D ρ T N N'

/-- **The local map is determined by the chain map beneath it.**  A morphism between the
Khovanov complexes of the two link diagrams is the local map of the frame exactly when the
chain map between the brackets beneath it is the chain map of the step of a movie in which the
move takes place. -/
theorem eq_reidemeisterFrameMap_iff
    (φ : khovanovComplex N.frame Fin.instLinearOrder (so _) ⟶
      khovanovComplex N'.frame Fin.instLinearOrder (so _)) :
    φ = reidemeisterFrameMap so D ρ T N.region N.seam N.isRegionGluing N'.region N'.seam
        N'.isRegionGluing ↔
      khovanovBracketHom φ =
        (MovieStep.act D ρ.1 T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing).map (so _) (so _) :=
  ⟨fun h => h ▸ frameMap_eq_map so D ρ T N N', fun h =>
    khovanovBracketHom_injective (h.trans (frameMap_eq_map so D ρ T N N').symm)⟩

variable {D T} in
/-- The bracket of the link diagram with the numbering `N`, as an object of the category of
formal complexes modulo homotopy. -/
noncomputable abbrev frameObj : KomH (Mat_ (Cob3l 0)) :=
  (KomH.quotient (Mat_ (Cob3l 0))).obj
    ((toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _)))

/-- The class of the local map of the frame modulo homotopy: its image in the category of formal
complexes modulo homotopy. -/
noncomputable abbrev frameClass : frameObj so N ⟶ frameObj so N' :=
  (KomH.quotient (Mat_ (Cob3l 0))).map (frameMap so D ρ T N N')

/-- **The local map, degree by degree.**  In the degree `j` the local map of a Reidemeister
frame is the matrix whose entry from a state of the first link diagram to a state of the second
one, both of degree `j`, is the entry that the outer diagram induces from the entries of the
frame map, between the identifications of the chain objects of the two brackets with the formal
direct sums of the smoothings of degree `j`. -/
theorem frameMap_hom_f (j : ℤ) :
    (frameMap so D ρ T N N').hom.f j =
      eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
          (toKob_obj_khovanovBracket_obj _ inferInstance (so _))) ≫
        cubeMatrix (D.actEntry ρ.1.entry T N.region N.seam N.isRegionGluing
          N'.region N'.seam N'.isRegionGluing) (so _) N.frame.numNegative j (so _)
          N'.frame.numNegative j ≫
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
          (toKob_obj_khovanovBracket_obj _ inferInstance (so _))).symm :=
  (congrArg (fun φ => φ.hom.f j) (frameMap_eq so D ρ T N N')).trans
    (bracketMap_hom_f _ _ (so _) (so _) _ _ j)

/-- **The local map of a Reidemeister frame is a homotopy equivalence**: an isomorphism modulo
homotopy between the brackets of the two link diagrams, whatever the outer diagram, the
numberings and the orders of the states. -/
theorem isIso_quotient_map_frameMap :
    IsIso (frameClass so D ρ T N N') := by
  obtain ⟨E, hE⟩ := exists_localEquiv_frame ρ
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  unfold frameClass
  rw [frameMap_eq]
  exact D.isIso_quotient_map_bracketMap_actEntry T N.region N.seam N.isRegionGluing N'.region
    N'.seam N'.isRegionGluing ρ.1.entry ρ.1.isChainMap_entry so₀ so₀'
    (hE ▸ E.isIso_bracketHom so₀ so₀') (so _) (so _)

/-- **The local map of a Reidemeister frame induces isomorphisms on homology**, under every
additive functor from `Cob³/l` to an abelian category and in every degree. -/
theorem isIso_homology_map_frameMap {A : Type 1} [Category.{0} A] [Abelian A]
    (F : Cob3l 0 ⥤ A) [F.Additive] (i : ℤ) :
    IsIso ((homology F i).map (frameClass so D ρ T N N')) :=
  haveI := isIso_quotient_map_frameMap so D ρ T N N'
  inferInstance

/-- **No multiple of the local map is null-homotopic** when the second link diagram has no
crossing: the local map is not null-homotopic, and not homotopic to its negative. -/
theorem zsmul_quotient_map_frameMap_ne_zero (hc : N'.frame.numCrossings = 0) {n : ℤ}
    (hn : n ≠ 0) :
    n • frameClass so D ρ T N N' ≠ 0 := by
  obtain ⟨E, hE⟩ := exists_localEquiv_frame ρ
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  unfold frameClass
  rw [frameMap_eq]
  exact D.zsmul_quotient_map_bracketMap_actEntry_ne_zero T N.region N.seam N.isRegionGluing
    N'.region N'.seam N'.isRegionGluing ρ.1.entry ρ.1.isChainMap_entry so₀ so₀'
    (hE ▸ E.isIso_bracketHom so₀ so₀') hc (so _) (so _) hn

/-- **The local maps of two moves in opposite directions in the same frame are inverse to each
other modulo homotopy**, when the entries of their frame maps are the two chain maps `F` and
`G` of one homotopy equivalence between the brackets of the two tangle diagrams: their classes
are the two directions of one isomorphism of the category of formal complexes modulo
homotopy. -/
theorem frameMap_comp_frameMap (ρ' : {σ : LocalStep L' L // σ.IsReidemeister})
    (h : ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap
      inferInstance L'.numNegative, E.hom = ρ.1.entry ∧ E.inv = ρ'.1.entry) :
    ∃ e : frameObj so N ≅ frameObj so N', e.hom = frameClass so D ρ T N N' ∧
      e.inv = frameClass so D ρ' T N' N := by
  obtain ⟨E, hE, hE'⟩ := h
  have key : frameClass so D ρ T N N' ≫ frameClass so D ρ' T N' N = 𝟙 _ ∧
      frameClass so D ρ' T N' N ≫ frameClass so D ρ T N N' = 𝟙 _ := by
    unfold frameClass
    rw [frameMap_eq, frameMap_eq]
    exact ⟨D.quotient_map_bracketMap_actEntry_comp_of_eq T N.region N.seam N.isRegionGluing
        N'.region N'.seam N'.isRegionGluing E ρ.1.entry ρ'.1.entry ρ.1.isChainMap_entry
        ρ'.1.isChainMap_entry hE hE' (so _) (so _),
      D.quotient_map_bracketMap_actEntry_comp_of_eq T N'.region N'.seam N'.isRegionGluing
        N.region N.seam N.isRegionGluing E.symm ρ'.1.entry ρ.1.entry ρ'.1.isChainMap_entry
        ρ.1.isChainMap_entry hE' hE (so _) (so _)⟩
  exact ⟨⟨_, _, key.1, key.2⟩, rfl, rfl⟩

end Numbered

/-! ### The frame maps are the chain maps of the invariance proof -/

section Explicit

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {ss : Fin d → List Bool}

/-- **The first move that removes a curl.**  The frame map is the chain map `G` of the first
move of the invariance proof: the local map has the entries that the outer diagram induces from
the entries `kinkEntry b`, the curtain with the disk that caps the circle of the curl off (for
the curl whose `0`-smoothing has the circle). -/
theorem frameMap_r1 (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand a) T)) :
    frameMap so D ⟨.r1 b a, trivial⟩ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry (L := OrientedTangleDiagram.kink b a) (L' := OrientedTangleDiagram.strand a)
          (fun s t => kinkEntry b s t) T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry _ T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing (LocalStep.r1 b a).isChainMap_entry) :=
  frameMap_eq_map so D _ T N N'

/-- **The first move that creates a curl.**  The frame map is the chain map `F` of the first
move of the invariance proof, with the entries `kinkEntryInv b`: the curtain with a punctured
torus minus the curtain joined to the new circle (for the curl whose `0`-smoothing has the
circle). -/
theorem frameMap_r1Inv (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.strand a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.kink b a) T)) :
    frameMap so D ⟨.r1Inv b a, trivial⟩ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry (L := OrientedTangleDiagram.strand a) (L' := OrientedTangleDiagram.kink b a)
          (fun s t => kinkEntryInv b s t) T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry _ T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing (LocalStep.r1Inv b a).isChainMap_entry) :=
  frameMap_eq_map so D _ T N N'

/-- **The second move that separates two strands.**  The frame map is the chain map `G` of the
second move of the invariance proof, with the entries `bigonEntry`. -/
theorem frameMap_r2 (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T)) :
    frameMap so D ⟨.r2 a c, trivial⟩ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry (L := OrientedTangleDiagram.bigon a c) (L' := OrientedTangleDiagram.parallel a c)
          (fun s t => bigonEntry s t) T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry _ T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing (LocalStep.r2 a c).isChainMap_entry) :=
  frameMap_eq_map so D _ T N N'

/-- **The second move that passes a strand over another one.**  The frame map is the chain map
`F` of the second move of the invariance proof, with the entries `bigonEntryInv`. -/
theorem frameMap_r2Inv (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T)) :
    frameMap so D ⟨.r2Inv a c, trivial⟩ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry (L := OrientedTangleDiagram.parallel a c) (L' := OrientedTangleDiagram.bigon a c)
          (fun s t => bigonEntryInv s t) T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry _ T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing (LocalStep.r2Inv a c).isChainMap_entry) :=
  frameMap_eq_map so D _ T N N'

/-- **The third move.**  The frame map is the chain map of the third move of the invariance
proof, the comparison of the two cones over the equivalence of the second move, with the
entries `triangleEntry h`. -/
theorem frameMap_r3 (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T)) :
    frameMap so D ⟨.r3 h a b c, trivial⟩ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry (L := OrientedTangleDiagram.triangle h a b c) (L' := OrientedTangleDiagram.triangle' h a b c)
          (fun s t => triangleEntry h s t) T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry _ T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing (LocalStep.r3 h a b c).isChainMap_entry) :=
  frameMap_eq_map so D _ T N N'

/-- **The third move, backwards.**  The frame map is the partner chain map of the third move
of the invariance proof, with the entries `triangleEntryInv h`. -/
theorem frameMap_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T)) :
    frameMap so D ⟨.r3Inv h a b c, trivial⟩ T N N' =
      bracketMap N.frame N'.frame (so _) (so _)
        (D.actEntry (L := OrientedTangleDiagram.triangle' h a b c) (L' := OrientedTangleDiagram.triangle h a b c)
          (fun s t => triangleEntryInv h s t) T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing)
        (D.isChainMap_actEntry _ T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing (LocalStep.r3Inv h a b c).isChainMap_entry) :=
  frameMap_eq_map so D _ T N N'

end Explicit

/-! ### A move and its inverse -/

section Inverse

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {ss : Fin d → List Bool}

/-- **The first Reidemeister move and its inverse**: in the same frame, the local map that
removes a curl and the local map that creates it are inverse to each other modulo homotopy,
the two directions of one isomorphism modulo homotopy. -/
theorem frameMap_r1_comp_r1Inv (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand a) T)) :
    ∃ e : frameObj so N ≅ frameObj so N', e.hom = frameClass so D ⟨.r1 b a, trivial⟩ T N N' ∧
      e.inv = frameClass so D ⟨.r1Inv b a, trivial⟩ T N' N :=
  frameMap_comp_frameMap so D _ T N N' _ (LocalStep.exists_cubeEquivData_r1 b a)

/-- **The second Reidemeister move and its inverse**: in the same frame, the local map that
separates two strands and the local map that passes one over the other are inverse to each
other modulo homotopy, the two directions of one isomorphism modulo homotopy. -/
theorem frameMap_r2_comp_r2Inv (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T)) :
    ∃ e : frameObj so N ≅ frameObj so N', e.hom = frameClass so D ⟨.r2 a c, trivial⟩ T N N' ∧
      e.inv = frameClass so D ⟨.r2Inv a c, trivial⟩ T N' N :=
  frameMap_comp_frameMap so D _ T N N' _ (LocalStep.exists_cubeEquivData_r2 a c)

/-- **The third Reidemeister move and its inverse**: in the same frame, the local maps of the
move of a strand across a crossing, in the two directions, are inverse to each other modulo
homotopy, the two directions of one isomorphism modulo homotopy. -/
theorem frameMap_r3_comp_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T)) :
    ∃ e : frameObj so N ≅ frameObj so N', e.hom = frameClass so D ⟨.r3 h a b c, trivial⟩ T N N' ∧
      e.inv = frameClass so D ⟨.r3Inv h a b c, trivial⟩ T N' N :=
  frameMap_comp_frameMap so D _ T N N' _ (LocalStep.exists_cubeEquivData_r3 h a b c)

end Inverse

/-! ### The curl closed up to a circle -/

/-- **The closed curl.**  The curl in the hole of the diagram with one arc, which closes it up,
and the strand in the same hole, which the arc closes up to a circle, form a Reidemeister frame
of the first move.  Its local map onto the bracket of the circle is an isomorphism modulo
homotopy; it is not null-homotopic and not homotopic to its negative. -/
theorem frameMap_closedCurl
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (b a : Bool) :
    IsIso (frameClass so (loop a) ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a)) ∧
      frameClass so (loop a) ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a) ≠ 0 ∧
      frameClass so (loop a) ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a) ≠
        -frameClass so (loop a) ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a) := by
  have hc : (loopStrand a).frame.numCrossings = 0 :=
    (numCrossings_withActive (loop a) (OrientedTangleDiagram.strand a) noPieces _ _ _).trans rfl
  refine ⟨isIso_quotient_map_frameMap so _ _ _ _ _, fun h0 => ?_, fun h0 => ?_⟩
  · exact zsmul_quotient_map_frameMap_ne_zero so (loop a) ⟨.r1 b a, trivial⟩ noPieces
      (loopKink b a) (loopStrand a) hc one_ne_zero ((one_smul ℤ _).trans h0)
  · refine zsmul_quotient_map_frameMap_ne_zero so (loop a) ⟨.r1 b a, trivial⟩ noPieces
      (loopKink b a) (loopStrand a) hc two_ne_zero ?_
    rw [two_smul]
    nth_rewrite 1 [h0]
    exact neg_add_cancel _

/-! ### The map on the Khovanov homology and its two gradings -/

section Grading

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (ρ : {σ : LocalStep L L' // σ.IsReidemeister})
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))

/-- **The map on the Khovanov homology preserves both gradings.**  The homomorphism that the
local map of a Reidemeister frame induces on the homology under Khovanov's topological field
theory goes from `Hⁱ` of the first link diagram to `Hⁱ` of the second, for every homological
degree `i`, and sends the classes of quantum degree `j` to classes of quantum degree `j`. -/
theorem homology_map_frameClass_mem (i j : ℤ)
    (x : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      (frameObj so N))
    (hx : x ∈ khovanovHomologyPart N.frame Fin.instLinearOrder (so _) i j) :
    (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        (frameClass so D ρ T N N') x ∈
      khovanovHomologyPart N'.frame Fin.instLinearOrder (so _) i j := by
  have h := homologyPart_map_le_of_homogeneous (frameMap so D ρ T N N') _
    (fun i p p' => khovanovBracketHom_f_mem_homogeneous _ i p p') i
    (j - (i + N.frame.numPositive - N.frame.numNegative))
  have h2 := h (Submodule.mem_map_of_mem hx)
  have e : j - (i + N.frame.numPositive - N.frame.numNegative) +
      ((N.frame.numPositive : ℤ) - N.frame.numNegative -
        ((N'.frame.numPositive : ℤ) - N'.frame.numNegative)) =
      j - (i + N'.frame.numPositive - N'.frame.numNegative) := by
    ring
  rw [e] at h2
  exact h2

/-- **The map on the Khovanov homology is an isomorphism of bigraded groups.**  The
homomorphism that the local map of a Reidemeister frame induces on `Hⁱ` is injective, and
every class of the group `H^{i,j}` of the second link diagram is the image of a class of the
group `H^{i,j}` of the first, for all `i` and `j`: the Khovanov homology groups of the two
diagrams are isomorphic in every bidegree. -/
theorem exists_mem_homology_map_frameClass_eq (i j : ℤ) :
    Function.Injective ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        (frameClass so D ρ T N N')) ∧
      ∀ y ∈ khovanovHomologyPart N'.frame Fin.instLinearOrder (so _) i j,
        ∃ x ∈ khovanovHomologyPart N.frame Fin.instLinearOrder (so _) i j,
          (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
            (frameClass so D ρ T N N') x = y := by
  have := isIso_homology_map_frameMap so D ρ T N N'
    (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i
  have hb : Function.Bijective ((homology (khovanovTQFT ⋙
      inducedFunctor GradedModuleCatB.carrier) i).map (frameClass so D ρ T N N')) :=
    ConcreteCategory.bijective_of_isIso _
  refine ⟨hb.1, fun y hy => ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f :
        (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
          ⟨(toKob 0).obj (khovanovBracket N.frame Fin.instLinearOrder (so _))⟩ →ₗ[ℤ]
        (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
          ⟨(toKob 0).obj (khovanovBracket N'.frame Fin.instLinearOrder (so _))⟩,
        ∀ z, f z = (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
          (frameClass so D ρ T N N') z :=
      ⟨((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        (frameClass so D ρ T N N')).hom, fun _ => rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, f x = y := (hb.2 y).imp fun x hx => (hf x).trans hx
    have hX := (GradedHomologySanity.isInternal_khovanovHomologyPart N.frame Fin.instLinearOrder
      (so _) i).submodule_iSup_eq_top
    have hY := (GradedHomologySanity.isInternal_khovanovHomologyPart N'.frame Fin.instLinearOrder
      (so _) i).submodule_iSupIndep j
    have hx' : x ∈ khovanovHomologyPart N.frame Fin.instLinearOrder (so _) i j ⊔
        ⨆ (k) (_ : k ≠ j), khovanovHomologyPart N.frame Fin.instLinearOrder (so _) i k := by
      rw [← iSup_split_single, hX]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 hx'
    have hle :
        (⨆ (k) (_ : k ≠ j), khovanovHomologyPart N.frame Fin.instLinearOrder (so _) i k) ≤
          (⨆ (k) (_ : k ≠ j),
            khovanovHomologyPart N'.frame Fin.instLinearOrder (so _) i k).comap f :=
      iSup₂_le fun k hk z hz => Submodule.mem_iSup_of_mem k
        (Submodule.mem_iSup_of_mem hk
          ((hf z).symm ▸ homology_map_frameClass_mem so D ρ T N N' i k z hz))
    have hsum : f a + f b = y := (f.map_add a b).symm.trans hx
    have hzero : f b = 0 := by
      refine Submodule.disjoint_def.1 hY _ ?_ (hle hb')
      rw [eq_sub_of_add_eq' hsum]
      exact Submodule.sub_mem _ hy
        ((hf a).symm ▸ homology_map_frameClass_mem so D ρ T N N' i j a ha)
    rw [hzero, add_zero] at hsum
    exact ⟨a, ha, (hf a).symm.trans hsum⟩

end Grading

/-- A diagram without crossings that is one closed curve, a circle, has its Khovanov homology in
the bidegrees `(0, 1)` and `(0, -1)`: the group `H^{i,j}` is not zero exactly there. -/
theorem khovanovHomologyPart_ne_bot_iff_of_circle (X : OrientedTangleDiagram [])
    (hc : X.numCrossings = 0) (hl : X.arcs.loops = 1) (lo : LinearOrder X.Crossing)
    (so : LinearOrder X.State) (i j : ℤ) :
    khovanovHomologyPart X lo so i j ≠ ⊥ ↔ i = 0 ∧ (j = 1 ∨ j = -1) := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨e, he⟩ :=
      GradedHomologySanity.exists_linearEquiv_khovanovHomologyPart_of_crossingless X hc lo so
    have hS : ∀ S : Finset (Fin X.arcs.loops), S.card = 0 ∨ S.card = 1 := fun S => by
      have h := S.card_le_univ
      rw [Fintype.card_fin] at h
      exact Nat.le_one_iff_eq_zero_or_eq_one.1 (h.trans hl.le)
    have hl' : (X.arcs.loops : ℤ) = 1 := by
      rw [hl]
      rfl
    constructor
    · intro hne
      refine ⟨rfl, ?_⟩
      by_contra hj
      refine hne (eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℤ).2 (e.injective
        ((funext fun S => ?_).trans e.map_zero.symm)))
      by_contra hxS
      have h := (he j x).1 hx S hxS
      rw [hl'] at h
      rcases hS S with h0 | h0 <;> rw [h0] at h
      · exact hj (Or.inl (h.symm.trans (by norm_num)))
      · exact hj (Or.inr (h.symm.trans (by norm_num)))
    · rintro ⟨-, hj⟩ hbot
      classical
      have key : ∀ S₀ : Finset (Fin X.arcs.loops),
          (X.arcs.loops : ℤ) - 2 * S₀.card = j → False := fun S₀ hS₀ => by
        have hmem : e.symm (Pi.single S₀ 1) ∈ khovanovHomologyPart X lo so 0 j := by
          refine (he j _).2 fun S hS => ?_
          rw [e.apply_symm_apply] at hS
          by_cases hSS : S = S₀
          · exact hSS ▸ hS₀
          · exact (hS (Pi.single_eq_of_ne hSS 1)).elim
        rw [hbot] at hmem
        have h0 := congrFun ((e.apply_symm_apply (Pi.single S₀ 1)).symm.trans
          ((congrArg e ((Submodule.mem_bot ℤ).1 hmem)).trans e.map_zero)) S₀
        rw [Pi.single_eq_same] at h0
        exact one_ne_zero h0
      rcases hj with rfl | rfl
      · exact key ∅ (by rw [hl', Finset.card_empty]; norm_num)
      · exact key Finset.univ (by rw [hl', Finset.card_univ, Fintype.card_fin, hl]; norm_num)
  · exact ⟨fun h => (h (GradedHomologySanity.khovanovHomologyPart_eq_bot_of_crossingless X hc
      lo so i j hi)).elim, fun h => (hi h.1).elim⟩

/-- **The closed curl has the Khovanov homology of the circle.**  The local map of the first
move that removes the curl of the closed curl induces a bijection from the group `H^{i,j}` of
the closed curl onto the group `H^{i,j}` of the circle, for all `i` and `j`.  So the group
`H^{i,j}` of the closed curl, a diagram of the unknot with one crossing, is not zero exactly in
the bidegrees `(0, 1)` and `(0, -1)`, as for the circle: the two gradings of the curl and of
the circle correspond with no shift. -/
theorem khovanovHomologyPart_closedCurl
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (b a : Bool) (i j : ℤ) :
    khovanovHomologyPart (loopKink b a).frame Fin.instLinearOrder (so _) i j ≠ ⊥ ↔
      i = 0 ∧ (j = 1 ∨ j = -1) := by
  obtain ⟨hinj, hsurj⟩ := exists_mem_homology_map_frameClass_eq so (loop a)
    ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a) i j
  have hmaps := homology_map_frameClass_mem so (loop a) ⟨.r1 b a, trivial⟩ noPieces
    (loopKink b a) (loopStrand a) i j
  have h1 : khovanovHomologyPart (loopKink b a).frame Fin.instLinearOrder (so _) i j = ⊥ ↔
      khovanovHomologyPart (loopStrand a).frame Fin.instLinearOrder (so _) i j = ⊥ := by
    refine ⟨fun h => eq_bot_iff.2 fun y hy => ?_, fun h => eq_bot_iff.2 fun x hx => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hsurj y hy
      have hx0 : x = 0 := (Submodule.eq_bot_iff _).1 h x hx
      rw [hx0]
      exact (Submodule.mem_bot ℤ).2 (map_zero _)
    · have hx0 := (Submodule.eq_bot_iff _).1 h _ (hmaps x hx)
      exact (Submodule.mem_bot ℤ).2 (hinj (hx0.trans (map_zero _).symm))
  rw [Ne, h1]
  exact khovanovHomologyPart_ne_bot_iff_of_circle _
    ((numCrossings_withActive (loop a) (OrientedTangleDiagram.strand a) noPieces _ _ _).trans
      rfl)
    (Prod.mk.inj ((counts_frame _).trans (count_examples a b).2.2.2.2.2.2.2)).2 _ _ i j

/-- **The map of the closed curl on the Khovanov homology.**  The homomorphism that the local
map of the first move induces from `Hⁱ` of the closed curl to `Hⁱ` of the circle is not zero on
the group `H^{i,j}` of the closed curl exactly in the bidegrees `(0, 1)` and `(0, -1)`, those
of the Khovanov homology of the unknot. -/
theorem homology_map_frameClass_closedCurl
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (b a : Bool) (i j : ℤ) :
    (∃ x ∈ khovanovHomologyPart (loopKink b a).frame Fin.instLinearOrder (so _) i j,
        (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
          (frameClass so (loop a) ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a))
            x ≠ 0) ↔
      i = 0 ∧ (j = 1 ∨ j = -1) := by
  obtain ⟨hinj, -⟩ := exists_mem_homology_map_frameClass_eq so (loop a)
    ⟨.r1 b a, trivial⟩ noPieces (loopKink b a) (loopStrand a) i j
  rw [← khovanovHomologyPart_closedCurl so b a i j, Submodule.ne_bot_iff]
  refine ⟨fun ⟨x, hx, hne⟩ => ⟨x, hx, fun h0 => hne ?_⟩, fun ⟨x, hx, hne⟩ =>
    ⟨x, hx, fun h0 => hne (hinj (h0.trans (map_zero _).symm))⟩⟩
  rw [h0]
  exact map_zero _

end BarNatan.ReidemeisterFrameSanity
