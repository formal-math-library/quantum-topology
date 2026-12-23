import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal

/-!
# Orbits over an induced space

A simplicial group `H` maps to `G` and a simplicial set `P` with an action of `G` is induced from
a part `P'` with an action of `H`: every simplex is a translate of one of the part, and only `H`
moves the part to itself.  Then the orbits under `H` of a diagram paired with the part are those
under `G` paired with `P`.  This replaces the frames of an oriented bundle by the positive ones.

## Main definitions

* `CobordismProgram.Oriented.inducedOrbits`: the comparison.

## Main results

* `CobordismProgram.Oriented.isIso_inducedOrbits`: it is an isomorphism.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram.Oriented

variable {D : Type} [SmallCategory D] {G H : SSet.{0}} [GrpObj G] [GrpObj H] {F : D ⥤ SSet.{0}}
  {P P' : SSet.{0}} [∀ d, ModObj G (F.obj d)] [∀ d, ModObj H (F.obj d)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
  [∀ (d d' : D) (f : d ⟶ d'), IsModHom H (F.map f)] [ModObj G P] [ModObj H P']
  (χ : H ⟶ G) (v : P' ⟶ P)
  (hF : ∀ d c (h : H.obj c) (x : (F.obj d).obj c),
    smulApp H (F.obj d) h x = smulApp G (F.obj d) (χ.app c h) x)
  (hv : ∀ c (h : H.obj c) (q : P'.obj c),
    v.app c (smulApp H P' h q) = smulApp G P (χ.app c h) (v.app c q))

/-- Orbits under the smaller group paired with the part map to the orbits paired with `P`. -/
def inducedOrbits :
    CobordismLow.PairOrbit.diagram H F P' ⟶ CobordismLow.PairOrbit.diagram G F P :=
  CobordismLow.PairOrbit.desc (fun d ↦ F.obj d ◁ v ≫ CobordismLow.PairOrbit.pairing G F P d)
    (fun d d' f ↦ by
      ext c z
      rfl)
    fun d c h x q ↦ by
      refine Eq.trans ?_
        (CobordismLow.PairOrbit.pairing_invariant G F P d c (χ.app c h) x (v.app c q))
      exact congrArg₂ (fun y z ↦ (CobordismLow.PairOrbit.pairing G F P d).app c (y, z))
        (hF d c h x) (hv c h q)

/-- **Orbits over an induced space are those over the part.** -/
theorem isIso_inducedOrbits
    (hsurj : ∀ c (p : P.obj c), ∃ g q, smulApp G P g (v.app c q) = p)
    (hstab : ∀ c (g : G.obj c) (q q' : P'.obj c), smulApp G P g (v.app c q) = v.app c q' →
      ∃ h, χ.app c h = g ∧ smulApp H P' h q = q') :
    IsIso (inducedOrbits (F := F) χ v hF hv) := by
  have : ∀ d, IsIso ((inducedOrbits (F := F) χ v hF hv).app d) := fun d ↦ by
    have : ∀ c, IsIso (((inducedOrbits (F := F) χ v hF hv).app d).app c) := fun c ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun z w e ↦ ?_, fun z ↦ ?_⟩
      · induction z using Quot.ind with
        | _ z =>
          induction w using Quot.ind with
          | _ w =>
            obtain ⟨g, hg⟩ := CobordismLow.PairOrbit.rel_of_mk_eq (G := G) (F := F) (S := P)
              (z := (z.1, v.app c z.2)) (w := (w.1, v.app c w.2)) e
            obtain ⟨h, rfl, hh⟩ := hstab c g z.2 w.2 (congrArg Prod.snd hg).symm
            exact Quot.sound ⟨h, Prod.ext ((congrArg Prod.fst hg).trans (hF d c h z.1).symm)
              hh.symm⟩
      · induction z using Quot.ind with
        | _ z =>
          obtain ⟨g, q, hq⟩ := hsurj c z.2
          refine ⟨Quot.mk _ (smulApp G (F.obj d) (invApp G g) z.1, q),
            Quot.sound ⟨g, Prod.ext ?_ hq.symm⟩⟩
          show z.1 = smulApp G (F.obj d) g (smulApp G (F.obj d) (invApp G g) z.1)
          rw [← mulApp_smulApp, mulApp_invApp, oneApp_smulApp]
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismProgram.Oriented
