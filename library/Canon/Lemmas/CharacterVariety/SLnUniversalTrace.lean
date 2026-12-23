import Canon.Skein.CharacterVariety.Trace

/-!
# The trace of the universal `SL_n`-representation

For a group `G`, the universal representation `j : G → SL_n(Rep_n^R(G))` (`Skein.universalRep`)
and the algebra map `h_ρ : Rep_n^R(G) → S` of a representation `ρ : G → SL_n(S)`
(`Skein.SLRepRing.lift`):

* `Skein.SLRepRing.lift_entry_universalRep`: `h_ρ` sends the entries of `j g` to those of `ρ g`;
* `Skein.SLRepRing.lift_trace_universalRep`: `h_ρ (Tr (j g)) = Tr (ρ g)`;
* `Skein.conjAction_trace_universalRep`, `Skein.trace_universalRep_mem_characterRing`: the trace
  `Tr (j g)` is fixed by the conjugation action of `GL_n(R)`, so it lies in the ring of
  invariants;
* `Skein.SLRepRing.lift_eq_zero_of_mem_nilradical`: into a reduced ring, `h_ρ` vanishes on the
  nilpotent invariants.
-/

open MvPolynomial Matrix
open scoped MatrixGroups

namespace Skein

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- The algebra map of a representation `ρ` sends the entries of the universal representation at
`g` to the entries of `ρ g`. -/
theorem SLRepRing.lift_entry_universalRep {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) (g : G) (i j : Fin n) :
    SLRepRing.lift ρ ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      (ρ g : Matrix (Fin n) (Fin n) S) i j :=
  aeval_X (R := R) (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2)
    (g, i, j)

/-- The algebra map of a representation `ρ` sends the trace of the universal representation at
`g` to the trace of `ρ g`. -/
theorem SLRepRing.lift_trace_universalRep {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) (g : G) :
    SLRepRing.lift ρ (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace =
      (ρ g : Matrix (Fin n) (Fin n) S).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, SLRepRing.lift_entry_universalRep]

/-- The trace of the universal representation is fixed by the conjugation action of `GL_n(R)`. -/
theorem conjAction_trace_universalRep (A : GL (Fin n) R) (g : G) :
    conjAction R n G A (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace =
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace := by
  rw [conjAction, SLRepRing.lift_trace_universalRep]
  change ((((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
      GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A :
        GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G))).trace = _
  rw [trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- The trace of the universal representation lies in the ring of invariants of the conjugation
action. -/
theorem trace_universalRep_mem_characterRing (g : G) :
    (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace ∈
      characterRing R n G :=
  Algebra.mem_iInf.2 fun A => (AlgHom.mem_equalizer _ _ _).2 (conjAction_trace_universalRep A g)

/-- The algebra map of a representation in a reduced ring vanishes on the nilpotent invariants. -/
theorem SLRepRing.lift_eq_zero_of_mem_nilradical {S : Type*} [CommRing S] [Algebra R S]
    [IsReduced S] (ρ : G →* SL(n, S)) {a : characterRing R n G}
    (ha : a ∈ nilradical (characterRing R n G)) :
    (SLRepRing.lift ρ).comp (characterRing R n G).val a = 0 :=
  ((mem_nilradical.1 ha).map _).eq_zero

end Skein
