import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Holonomic
import Canon.Lemmas.SatakeTheory.ModuleNotions.ExponentialModule

/-!
# The twist of the functions is the exponential module

Conjugation by the exponential of a function turns the action of operators on functions into that
of the connection `d + dF`.

## Main definitions

* `ClassicalLanglands.expTwistStructureModuleIso`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry SatakeTheory TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [NoetherianSpace X.left] (F : Γ(X.left, ⊤))

open FlatConnection in
/-- In the pairs of the connection `d + dF` the endomorphism is the conjugated operator. -/
theorem snd_apply_of_mem_pairs {W : X.left.Opens}
    {z : Pairs ((forgetAction X).obj (structureModule X)) W}
    (hz : z ∈ (exponentialConnection F).pairs W) (V : {V : X.left.Opens // V ≤ W})
    (s : Γ(X.left, V.1)) :
    (show Γ(X.left, V.1) from z.2 V s) = (expConjugation F W z.1).1 V s := by
  induction hz using Algebra.adjoin_induction generalizing s with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩
    · rw [functionPair_fst, expConjugation_mulOn]
      exact congrArg (· * s) (restrictSections_self X V.1 (restrictSections X V.2 a))
    · have h : restrictSections X V.2 (v.1 ⟨W, le_rfl⟩ (restrictSections X le_top F)) =
          v.1 V (restrictSections X le_top F) := by
        rw [v.2.1 ⟨W, le_rfl⟩ V V.2, restrictSections_restrictSections]
      rw [fieldPair_fst, expConjugation_of_isVectorField F hv]
      exact congrArg (fun b : Γ(X.left, V.1) => v.1 V s + b * s) h.symm
  | algebraMap r =>
    have h : (expConjugation F W (algebraMap k (differentialOperatorsOn X W) r)).1 V s = r • s := by
      rw [AlgEquiv.commutes]
      rfl
    refine Eq.trans ?_ h.symm
    change restrictSections X le_rfl (algebraMap k Γ(X.left, V.1) r) * s = r • s
    rw [restrictSections_self, Algebra.smul_def]
  | add a b _ _ ha hb =>
    have h : (expConjugation F W (a.1 + b.1)).1 V s =
        (expConjugation F W a.1).1 V s + (expConjugation F W b.1).1 V s := by
      rw [map_add]
      rfl
    exact (congrArg₂ (· + ·) (ha s) (hb s)).trans h.symm
  | mul a b _ _ ha hb =>
    have h : (expConjugation F W (a.1 * b.1)).1 V s =
        (expConjugation F W a.1).1 V ((expConjugation F W b.1).1 V s) := by
      rw [map_mul]
      rfl
    exact ((ha _).trans (congrArg ((expConjugation F W a.1).1 V) (hb s))).trans h.symm

variable [Smooth X.hom]

/-- Operators act on the exponential module by their conjugates. -/
theorem act_exponentialConnection {W : X.left.Opens} (P : differentialOperatorsOn X W)
    (s : Γ(X.left, W)) :
    (show Γ(X.left, W) from (exponentialConnection F).act P s) =
      (expConjugation F W P).1 ⟨W, le_rfl⟩ s := by
  refine (exponentialConnection F).ext_of_pairs ![P, P] fun T hT z hz hzP => ?_
  have h0 : (z 0).1 = restrictOperators X hT P := hzP 0
  have h1 : restrictSections X hT ((expConjugation F W P).1 ⟨W, le_rfl⟩ s) =
      (expConjugation F T (restrictOperators X hT P)).1 ⟨T, le_rfl⟩ (restrictSections X hT s) := by
    rw [← restrictOperators_expConjugation]
    exact (expConjugation F W P).2.1 ⟨W, le_rfl⟩ ⟨T, hT⟩ hT s
  refine ((exponentialConnection F).res_act hT P s).trans (Eq.trans ?_ h1.symm)
  rw [← h0]
  exact ((exponentialConnection F).act_eq (hz 0) _).trans
    (snd_apply_of_mem_pairs F (hz 0) ⟨T, le_rfl⟩ (restrictSections X hT s))

/-- **The twist of the functions is the exponential module.** -/
def expTwistStructureModuleIso :
    (expTwist F).obj (structureModule X) ≅ exponentialModule F :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id Γ(X.left, U.unop)) }
        fun U P s => (act_exponentialConnection F P s).symm
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id Γ(X.left, U.unop)) }
        fun U P s => act_exponentialConnection F P s }

end ClassicalLanglands

end
