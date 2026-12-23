/-
The Khovanov bracket with embedded cobordisms is a morphism of planar algebras.
-/
import Canon.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.DiskCob3.DrawingInvariance
import Canon.Lemmas.BarNatan.DiskCob3.PlanarFunctors
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.WiringAlgebra

/-!
# The Khovanov bracket with embedded cobordisms is a morphism of planar algebras

A planar arc diagram acts on tangles and on formal complexes of cobordisms embedded in cylinders.
Here it is deduced from the invariance of the Khovanov bracket under Reidemeister moves that, up to
homotopy, the bracket respects these actions (Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, Theorem 2).

## Main results

* `BarNatan.OrientedTangle.nonempty_diskKobH_iso`: the complexes of two diagrams of one oriented
  tangle are isomorphic modulo homotopy.
* `BarNatan.isMorphism_diskBracket`: the bracket is a morphism of planar algebras.
* `BarNatan.exists_planarAlgebra_diskKob_of_rMove`: the planar algebras of formal complexes, and the
  bracket as a morphism to the latter.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- If Reidemeister moves do not change the complexes of drawn tangle diagrams modulo homotopy, then
the complexes of all drawings of all diagrams of one oriented tangle are isomorphic modulo
homotopy. -/
theorem OrientedTangle.nonempty_diskKobH_iso {s : List Bool}
    (hR : ∀ {T T' : OrientedTangleDiagram s}, T.RMove T' →
      ∀ (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
        (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State),
        Nonempty ((⟨P.complex lo so T.numNegative⟩ : DiskKobH s.length) ≅
          ⟨P'.complex lo' so' T'.numNegative⟩))
    {T T' : OrientedTangleDiagram s} (h : OrientedTangle.mk T = OrientedTangle.mk T') :
    ∀ (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
      (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State),
      Nonempty ((⟨P.complex lo so T.numNegative⟩ : DiskKobH s.length) ≅
        ⟨P'.complex lo' so' T'.numNegative⟩) := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel T T' h => exact h.elim (fun h P P' => P.nonempty_komH_iso h P') fun h => hR h
  | refl T => exact fun P P' => P.nonempty_komH_iso (.refl T) P'
  | symm T T' _ ih =>
    exact fun P P' lo so lo' so' => (ih P' P lo' so' lo so).map CategoryTheory.Iso.symm
  | trans T T₁ T' _ _ ih ih' =>
    intro P P' lo so lo' so'
    obtain ⟨P₁⟩ : Nonempty T₁.Drawing := PlanarArcDiagram.nonempty_drawing _
    obtain ⟨lo₁, so₁⟩ := T₁.nonempty_linearOrder
    obtain ⟨a⟩ := ih P P₁ lo so lo₁ so₁
    obtain ⟨b⟩ := ih' P₁ P' lo₁ so₁ lo' so'
    exact ⟨a ≪≫ b⟩

/-- **The Khovanov bracket with embedded cobordisms is a morphism of planar algebras**: let `Φ` send
the tangle of every oriented tangle diagram to the class modulo homotopy of its complex.  Then `Φ`
respects the operations of all oriented planar arc diagrams, which act on complexes by their
underlying unoriented diagrams. -/
theorem isMorphism_diskBracket {C : OrientedPlanarAlgebra OrientedTangle}
    (hC : OrientedTangle.IsPlanarAlgebra C)
    (Φ : ∀ s, OrientedTangle s → Quotient (isIsomorphicSetoid (DiskKobH s.length)))
    (hΦ : ∀ (s : List Bool) (T : OrientedTangleDiagram s) (P : T.Drawing)
      (lo : LinearOrder T.Crossing) (so : LinearOrder T.State),
      Φ s (OrientedTangle.mk T) = Quotient.mk _ ⟨P.complex lo so T.numNegative⟩) :
    C.IsMorphism diskFunctors.komH.toOriented Φ := by
  intro d ss s D x
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨T, rfl⟩ : ∃ T : ∀ i, OrientedTangleDiagram (ss i), x = fun i => .mk (T i) :=
    ⟨fun i => (x i).out, funext fun i => (OrientedTangle.mk_out (x i)).symm⟩
  obtain ⟨U, hU⟩ := D.exists_isActOriented T
  obtain ⟨Q⟩ := PlanarArcDiagram.nonempty_drawing (.mk D.toPlanarArcCode)
  have P i : (T i).Drawing := (PlanarArcDiagram.nonempty_drawing _).some
  obtain ⟨R⟩ : Nonempty U.Drawing := PlanarArcDiagram.nonempty_drawing _
  have lo i := (T i).nonempty_linearOrder.some
  obtain ⟨lo', so'⟩ := U.nonempty_linearOrder
  obtain ⟨a⟩ := TangleDiagram.Drawing.nonempty_complex_iso_complexOp hU.isPlacement Q P R lo' so'
    (fun i => (lo i).1) (fun i => (lo i).2) fun i => (T i).numNegative
  have hn : U.numNegative = ∑ i, (T i).numNegative := hU.codeIso.numNegative_eq.trans
    (ArcDiagram.numNegative_wireActOriented _ D.toPlanarArcCode.isRegions.1 D.oriented T)
  rw [hC.op_mk hU, hΦ s U R lo' so', hn, Nat.cast_sum]
  refine (Quotient.sound ((KomH.nonempty_iso_iff _ _).2 (Kom.nonempty_homotopyEquiv_of_iso a))).trans
    ((Q.komH_op _).symm.trans ?_)
  exact congrArg (diskFunctors.komH.op _) (funext fun i => (hΦ _ (T i) (P i) _ _).symm)

/-- **Theorem 2 of the source, given invariance under Reidemeister moves.**

1. The isomorphism classes of the formal complexes of cobordisms embedded in cylinders form a planar
   algebra, on which a planar arc diagram acts by the operation of any of its drawings.
2. These operations send families of complexes that are isomorphic modulo homotopy to complexes that
   are isomorphic modulo homotopy; so the classes of complexes modulo homotopy form a planar algebra
   with the same operations.
3. The Khovanov bracket of a tangle diagram, as a class modulo homotopy, depends on the oriented
   tangle only, and it respects the operations of oriented planar arc diagrams. -/
theorem exists_planarAlgebra_diskKob_of_rMove
    (hR : ∀ {s : List Bool} {T T' : OrientedTangleDiagram s}, T.RMove T' →
      ∀ (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
        (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State),
        Nonempty ((⟨P.complex lo so T.numNegative⟩ : DiskKobH s.length) ≅
          ⟨P'.complex lo' so' T'.numNegative⟩)) :
    (∃ A : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (DiskKob k)),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (P : D.Drawing)
        (Ω : ∀ i, DiskKob (ks i)),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (P.complexOp Ω)) ∧
    (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (P : D.Drawing)
      (Ω Ω' : ∀ i, DiskKob (ks i)),
        (∀ i, Nonempty (Iso (C := DiskKobH (ks i)) ⟨Ω i⟩ ⟨Ω' i⟩)) →
        Nonempty (Iso (C := DiskKobH k) ⟨P.complexOp Ω⟩ ⟨P.complexOp Ω'⟩)) ∧
    ∃ B : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (DiskKobH k)),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (P : D.Drawing)
        (Ω : ∀ i, DiskKob (ks i)),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨P.complexOp Ω⟩) ∧
      ∃ Φ : ∀ s, OrientedTangle s → Quotient (isIsomorphicSetoid (DiskKobH s.length)),
        (∀ (s : List Bool) (T : OrientedTangleDiagram s) (P : T.Drawing)
          (lo : LinearOrder T.Crossing) (so : LinearOrder T.State),
          Φ s (OrientedTangle.mk T) =
            Quotient.mk _ ⟨(toDiskKob s.length).obj (diskBracket T P lo so)⟩) ∧
        ∃ (C : OrientedPlanarAlgebra OrientedTangle)
          (B' : OrientedPlanarAlgebra fun s => Quotient (isIsomorphicSetoid (DiskKobH s.length))),
          OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ := by
  have hΦ {s : List Bool} (x : OrientedTangle s) : ∃ c : Quotient (isIsomorphicSetoid
      (DiskKobH s.length)), ∀ (T : OrientedTangleDiagram s) (P : T.Drawing)
        (lo : LinearOrder T.Crossing) (so : LinearOrder T.State), OrientedTangle.mk T = x →
          c = Quotient.mk _ ⟨P.complex lo so T.numNegative⟩ := by
    obtain ⟨T, rfl⟩ := Quot.exists_rep x
    obtain ⟨P⟩ : Nonempty T.Drawing := PlanarArcDiagram.nonempty_drawing _
    obtain ⟨lo, so⟩ := T.nonempty_linearOrder
    exact ⟨Quotient.mk _ ⟨P.complex lo so T.numNegative⟩, fun T' P' lo' so' h =>
      Quotient.sound (OrientedTangle.nonempty_diskKobH_iso hR h.symm P P' lo so lo' so')⟩
  choose Φ hΦ using @hΦ
  refine ⟨⟨diskFunctors.kom, fun _ P => P.kom_op⟩, fun _ P _ _ => P.nonempty_komH_iso,
    diskFunctors.komH, fun _ P => P.komH_op, @Φ, fun s T P lo so => ?_,
    OrientedTangle.planarAlgebra, diskFunctors.komH.toOriented,
    OrientedTangle.isPlanarAlgebra_planarAlgebra, diskFunctors.komH.isOrientedForm_toOriented,
    isMorphism_diskBracket OrientedTangle.isPlanarAlgebra_planarAlgebra @Φ
      fun s T P lo so => hΦ _ T P lo so rfl⟩
  rw [toDiskKob_obj_diskBracket T]
  exact hΦ _ T P lo so rfl

end BarNatan
