import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Idempotent
import Canon.Lemmas.HomotopyFinite.Weight
import Mathlib.Analysis.Convex.Contractible

/-!
# The real line as a contractible module

In the model of separate continuity the real line is a left module over the discrete monoid of the
natural numbers, by multiplication. It is contractible, so it is weakly equivalent to the module
with one point, though it is not isomorphic to it.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree DeltaGeneratedQuillen

noncomputable section

namespace ComplementaryLemmas.SeparateSmash.RealLine

open LSmashStructure.SAlgebra (Mod.weakEquivalences relSmashMap)

/-- The real line, based at `0`, on which the natural numbers act by multiplication. -/
def line : (alg ℕ).Mod :=
  lmod (X := ℝ) (x₀ := 0) (fun a x => a * x) (fun a => continuous_const_mul (a : ℝ))
    (fun x => by simp) (fun x => by simp) (fun a => by simp) fun a b x => by push_cast; ring

/-- The module with one point. -/
def point : (alg ℕ).Mod :=
  lmod (X := PUnit) (x₀ := ⟨⟩) (fun _ x => x) (fun _ => continuous_id) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ _ _ => rfl

/-- The map from a module to the point. -/
def toPoint (M : (alg ℕ).Mod) : M ⟶ point :=
  modHom (N := point) (fun _ => PUnit.unit) continuous_const rfl fun _ _ => rfl

/-- The base point of a module. -/
def ofPoint (M : (alg ℕ).Mod) : point ⟶ M :=
  modHom (M := point) (fun _ => pt M.obj.carrier) continuous_const rfl fun a _ =>
    (actFn_pt M a).symm

/-- The module with one point is terminal. -/
def isTerminalPoint : IsTerminal point :=
  .ofUniqueHom toPoint fun _ _ => mod_hom_ext fun _ => rfl

/-- The real line is weakly equivalent to the point. -/
theorem weakEquivalences_toPoint : Mod.weakEquivalences (alg ℕ) (toPoint line) :=
  (SpectrumEquivalence.isWeakEquivalence_iff _).2 fun V => by
    obtain rfl : V = BasedSetModel.V0 := Subsingleton.elim _ _
    let e := (ContractibleSpace.hequiv ℝ PUnit.{1}).some
    have h : IsPiBijective e.toFun := HomotopyFinite.isPiBijective_of_homotopyEquiv e
    rwa [show e.toFun = (⟨fun _ => PUnit.unit, continuous_const⟩ : C(ℝ, PUnit.{1})) from rfl] at h

/-- The base point of the real line is a weak equivalence. -/
theorem weakEquivalences_ofPoint : Mod.weakEquivalences (alg ℕ) (ofPoint line) :=
  SpectrumEquivalence.IsWeakEquivalence.of_postcomp weakEquivalences_toPoint
    (SpectrumEquivalence.isWeakEquivalence_id _)

/-- An isomorphism of based spaces is injective. -/
theorem injective_fn {M N : Space} (f : M ⟶ N) [IsIso f] : Function.Injective (fn f) :=
  Function.LeftInverse.injective (g := fn (inv f)) (congr_fn (IsIso.hom_inv_id f))

/-- Smashing over `ℕ` with `ℕ` itself does not make the map from the real line to the point an
isomorphism. -/
theorem not_isIso_relSmashMap_toPoint :
    ¬ IsIso (relSmashMap (idemRight fun a : ℕ => mul_comm a 1) (toPoint line)) := fun h => by
  let i := idemIso (mul_one (1 : ℕ)) fun a => mul_comm a 1
  let x (r : ℝ) : FixedPt (A := ℕ) 1 line := ⟨r, actFn_one line r⟩
  have hp (y z : FixedPt (A := ℕ) 1 point) : y = z :=
    Subtype.ext (Subsingleton.elim (α := PUnit) y.1 z.1)
  have h₁ : x 1 = x 0 := injective_fn ((i line).inv ≫
    relSmashMap (idemRight fun a : ℕ => mul_comm a 1) (toPoint line) ≫ (i point).hom) (hp _ _)
  exact one_ne_zero (α := ℝ) (congrArg Subtype.val h₁)

/-- The natural numbers as a discrete module. -/
def naturals : (alg ℕ).Mod :=
  lmod (X := ℕ) (x₀ := 0) (fun a x => a * x) (fun _ => continuous_of_discreteTopology) zero_mul
    one_mul mul_zero mul_assoc

/-- In the derived category the identity of the natural numbers does not factor through the
point. -/
theorem Q_map_id_ne : (Mod.weakEquivalences (alg ℕ)).Q.map (𝟙 naturals) ≠
    (Mod.weakEquivalences (alg ℕ)).Q.map (toPoint naturals ≫ ofPoint naturals) := fun h => by
  have h₁ : ZerothHomotopy.mk (1 : ℕ) = ZerothHomotopy.mk 0 :=
    congrArg (fun k : (Cantor.pi0 ℕ).obj naturals ⟶ (Cantor.pi0 ℕ).obj naturals =>
      k (ZerothHomotopy.mk (1 : ℕ))) (Cantor.pi0_map_eq h)
  obtain ⟨γ⟩ : Joined (1 : ℕ) 0 := Quotient.exact h₁
  have h₂ := eq_of_totallyDisconnectedSpace γ.toContinuousMap 0 1
  exact one_ne_zero (γ.source.symm.trans (h₂.trans γ.target))

/-- If `e = 0`, the module `eM` is a point. -/
theorem subsingleton_fixedPt (M : (alg ℕ).Mod) : Subsingleton (FixedPt (A := ℕ) 0 M) :=
  ⟨fun x y => Subtype.ext (x.2.symm.trans ((actFn_zero M x.1).trans
    ((actFn_zero M y.1).symm.trans y.2)))⟩

end ComplementaryLemmas.SeparateSmash.RealLine
