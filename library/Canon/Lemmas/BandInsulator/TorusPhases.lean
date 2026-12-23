import Canon.AltlandZirnbauer.Crystalline
import Canon.Lemmas.BandInsulator.LatticeTorus
import Canon.Lemmas.FreeFermion.MomentumGroups
import Canon.Lemmas.FreeFermion.TorusSplit

/-!
# K-groups of the Brillouin torus by degree

The values at a basis identify the Brillouin torus with inversion with the torus of momenta.  So
its groups `KR^{-q}` and `K^{-q}` are the phases of the class of degree `q` on it, and split into
binomially many groups of a point.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.circlesEquiv`: the Brillouin torus as a product of circles.
* `AltlandZirnbauer.LatticeSymmetry.nonempty_realTorus_equiv`: phases of a real class on it.
* `AltlandZirnbauer.LatticeSymmetry.nonempty_complexTorus_equiv`: phases of a complex class on it.
-/

noncomputable section

open KTheory FreeFermion

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- The Brillouin torus as a product of circles: the values at the basis. -/
def circlesEquiv : σ.Torus ≃ₜ FreeFermion.Torus d :=
  σ.torusEquiv.symm.trans (Homeomorph.piCongrRight fun _ => AddCircle.homeomorphCircle one_ne_zero)

/-- The coordinates are the values at the basis. -/
theorem circlesEquiv_apply (χ : σ.Torus) (j : Fin d) :
    σ.circlesEquiv χ j = χ (σ.basisVector j) := by
  obtain ⟨x, rfl⟩ := σ.torusEquiv.surjective χ
  rw [torusEquiv_apply, ofPoint_basisVector]
  show AddCircle.homeomorphCircle one_ne_zero (σ.torusEquiv.symm (σ.ofPoint x) j) = _
  rw [← torusEquiv_apply, Homeomorph.symm_apply_apply, AddCircle.homeomorphCircle_apply]

/-- The inversion of characters is the inversion of the coordinates. -/
theorem circlesEquiv_conj (χ : σ.Torus) :
    σ.circlesEquiv (σ.realTorus.conj χ) = torusInv d (σ.circlesEquiv χ) :=
  funext fun j => (σ.circlesEquiv_apply _ j).trans
    (congrArg Inv.inv (σ.circlesEquiv_apply χ j)).symm

instance : CompactSpace σ.realTorus.carrier := inferInstanceAs (CompactSpace σ.Torus)

instance : T2Space σ.realTorus.carrier := inferInstanceAs (T2Space σ.Torus)

/-- Phases on the Brillouin torus are phases on the torus of momenta. -/
def phasesTorus (G : Symm) :
    Phases G (momAct G σ.realTorus.conj) ∅ ≃+ Phases G (momAct G (torusInv d)) ∅ :=
  Phases.mapEquiv (X := σ.realTorus.carrier) (X' := FreeFermion.Torus d)
    ⟨σ.circlesEquiv.symm, σ.circlesEquiv.symm.continuous⟩
    ⟨σ.circlesEquiv, σ.circlesEquiv.continuous⟩
    ⟨fun i z => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
        refine σ.circlesEquiv.injective ((σ.circlesEquiv.apply_symm_apply _).trans ?_)
        exact ((σ.circlesEquiv_conj _).trans
          (congrArg (torusInv d) (σ.circlesEquiv.apply_symm_apply z))).symm,
      fun _ h => h.elim⟩
    ⟨fun i χ => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true, ContinuousMap.id_apply]
        exact σ.circlesEquiv_conj χ,
      fun _ h => h.elim⟩
    σ.circlesEquiv.symm_apply_apply σ.circlesEquiv.apply_symm_apply

/-- **The phases of a real class on the Brillouin torus**: the group `KR^{-s}` of the torus, and
binomially many groups of a point. -/
theorem nonempty_realTorus_equiv (s : ZMod 8) :
    Nonempty (Phases (realClass s) (momAct _ σ.realTorus.conj) ∅ ≃+
      higherKR s.val σ.realTorus ∅ (Set.mapsTo_empty _ _)) ∧
    Nonempty (Phases (realClass s) (momAct _ σ.realTorus.conj) ∅ ≃+
      ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
        higherKR (s - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅ (Set.mapsTo_empty _ _))) := by
  refine ⟨(nonempty_higherKR σ.realTorus isClosed_empty (Set.mapsTo_empty _ _) s.val).map fun a =>
    (congrSymm (congrArg realClass (ZMod.natCast_zmod_val s).symm) σ.realTorus.conj _).trans
      a.symm, ?_⟩
  obtain ⟨b⟩ := torusPhases_realClass s d
  exact ⟨(σ.phasesTorus _).trans (b.trans (AddEquiv.piCongrRight fun j =>
    AddEquiv.piCongrRight fun _ =>
      (congrPoint (congrArg realClass (ZMod.natCast_zmod_val _).symm)).trans
        (nonempty_higherKR_point _).some.symm))⟩

/-- Momenta are not moved in the complex classes. -/
theorem momAct_complexClass {X : Type} [TopologicalSpace X] (s : ZMod 2) (τ τ' : C(X, X)) :
    momAct (complexClass s) τ = momAct (complexClass s) τ' :=
  funext fun i => by
    match s with
    | ⟨0, _⟩ => exact i.elim
    | ⟨1, _⟩ => rfl

/-- **The phases of a complex class on the Brillouin torus**: the group `K^{-s}` of the torus, and
binomially many groups of a point. -/
theorem nonempty_complexTorus_equiv (s : ZMod 2) :
    Nonempty (Phases (complexClass s) (momAct _ σ.realTorus.conj) ∅ ≃+
      higherK s.val (BrillouinTorus σ.translations) ∅) ∧
    Nonempty (Phases (complexClass s) (momAct _ σ.realTorus.conj) ∅ ≃+
      ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
        higherK (s - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅)) := by
  refine ⟨(nonempty_higherK (BrillouinTorus σ.translations) isClosed_empty s.val).map fun a =>
    (congrAct (momAct_complexClass s σ.realTorus.conj (ContinuousMap.id σ.Torus)) _).trans
      ((congrSymm (congrArg complexClass (ZMod.natCast_zmod_val s).symm) _ _).trans a.symm), ?_⟩
  obtain ⟨b⟩ := torusPhases_complexClass s d
  exact ⟨(σ.phasesTorus _).trans (b.trans (AddEquiv.piCongrRight fun j =>
    AddEquiv.piCongrRight fun _ =>
      (congrPoint (congrArg complexClass (ZMod.natCast_zmod_val _).symm)).trans
        (nonempty_higherK_point _).some.symm))⟩

end AltlandZirnbauer.LatticeSymmetry

end
