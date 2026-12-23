import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Bridge.Proofs.KhovanovRozansky.Homology
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMoves
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Parity
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Tangle.LinkCodeMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Degree

/-!
# The link homology and the other part of the library's

The complex of a diagram of a link has homology in the parity of its Seifert circles only:
Alexander's theorem and Reidemeister's reduce this to closed braids.  So the link homology is
the homology of the translated code.

## Main results

* `Canon.Bridge.KhovanovRozansky.nonempty_linkHomology_linearEquiv`: `linkHomology` of a diagram
  of a link is the homology of the translated code.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (resolutionParity khovanovRozanskyHomology)

variable (n : ℕ) {D : Diagram.PD} {o : D.Orientation} {k : ℕ}
  {L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- The parity of the Seifert circles is that of the crossings and the components. -/
theorem resolutionParity_toLinkDiagram (hD : D.IsDiagramOf o L) :
    resolutionParity (D.toLinkDiagram o) = (D.numCrossings : ZMod 2) + k := by
  have h := (D.toLinkDiagram o).even_numSeifertCircles_add
  rw [show (D.toLinkDiagram o).numComponents = D.numComponentsB from
      D.numComponents_slotCode (D.underInPos o), hD.numComponents_eq,
    ← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, Nat.cast_add] at h
  rw [resolutionParity, eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h),
    ZMod.neg_eq_self_mod_two]
  rfl

/-- The complex of a diagram of a link has homology in one parity only, that of the circles of
its oriented smoothing. -/
theorem subsingleton_homology_linkComplex (hD : D.IsDiagramOf o L) {e : ZMod 2}
    (he : e ≠ resolutionParity (D.toLinkDiagram o)) (i j : ℤ) :
    Subsingleton ((_root_.KhovanovRozansky.linkComplex n D o e j).homology i) := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨m, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hiso : L₀.IsotopicB L := hiso₀.trans h01.symm
  have hB : (Braid.closureDiagram w₀).IsDiagramOf (Braid.closureOrientation w₀) L :=
    Diagram.PD.IsDiagramOf.of_isotopic hL₀.isDiagramOf hiso
  have hm : resolutionParity ((Braid.closureDiagram w₀).toLinkDiagram
      (Braid.closureOrientation w₀)) = (m : ZMod 2) := by
    rw [resolutionParity, Diagram.PD.numSeifertCircles_toLinkDiagram]
    refine congrArg Nat.cast ((congrArg (Braid.closureDiagram w₀).numCircles ?_).trans
      (Braid.numCircles_closureDiagram_not w₀))
    funext c
    rw [Diagram.PD.seifertResolution]
    erw [Braid.sign_closureOrientation w₀ c]
    cases (w₀.get c).2 <;> rfl
  have hBp := resolutionParity_toLinkDiagram hB
  rw [hm] at hBp
  have hchain := (Diagram.PD.IsDiagramOf.planarChain hD hB).eqvGen_isCodeMove
    (_root_.KhovanovRozansky.linkOrientation D o).toRaw
    (_root_.KhovanovRozansky.linkOrientation _ (Braid.closureOrientation w₀)).toRaw
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨φ⟩ := _root_.KhovanovRozansky.nonempty_homology_linkComplex_linearEquiv_of_eqvGen n o
    (Braid.closureOrientation w₀) hchain e _ rfl i j
  have := _root_.KhovanovRozansky.Rasmussen.subsingleton_homology_linkComplex_closureDiagram n w₀
    (e + ((D.numCrossings : ZMod 2) + ((Braid.closureDiagram w₀).numCrossings : ZMod 2))) (by
      intro h
      apply he
      rw [resolutionParity_toLinkDiagram hD]
      have key : ∀ e a b c m : ZMod 2, e + (a + b) = m → m = b + c → e = a + c := by decide
      exact key _ _ _ _ _ h hBp) i j
  exact φ.toEquiv.subsingleton

/-- The link homology of a diagram of a link is the homology of the translated code. -/
theorem nonempty_linkHomology_linearEquiv (hD : D.IsDiagramOf o L) (i j : ℤ) :
    Nonempty (_root_.KhovanovRozansky.linkHomology n D o i j ≃ₗ[ℚ]
      khovanovRozanskyHomology n (D.toLinkDiagram o) i j) := by
  obtain ⟨φ⟩ := nonempty_homology_linkComplex_linearEquiv n D o i j
  have hv := fun e he => subsingleton_homology_linkComplex n hD (e := e) he i j
  have h2 : resolutionParity (D.toLinkDiagram o) = 0 ∨ resolutionParity (D.toLinkDiagram o) = 1 :=
    (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
  rcases h2 with h | h <;> rw [h] at φ hv
  · have := hv 1 (by decide)
    let := uniqueOfSubsingleton
      (0 : (_root_.KhovanovRozansky.linkComplex n D o 1 j).homology i)
    exact ⟨(LinearEquiv.prodUnique (R := ℚ)).trans φ⟩
  · have := hv 0 (by decide)
    let := uniqueOfSubsingleton
      (0 : (_root_.KhovanovRozansky.linkComplex n D o 0 j).homology i)
    exact ⟨(LinearEquiv.uniqueProd (R := ℚ)).trans φ⟩

end Canon.Bridge.KhovanovRozansky
