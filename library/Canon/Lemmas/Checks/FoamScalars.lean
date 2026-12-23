/-
State spaces of webs over all polynomials.
-/
import Canon.LinkPoly.FoamEvaluation.FoamMap
import Canon.Lemmas.Soergel.BlockBimodule.FreeBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# State spaces of webs over all polynomials

Robert and Wagner define the state space of a web and the map of a foam over the ring of all
polynomials in the pigments. In the library both are taken over the symmetric polynomials, among
which the evaluations of closed foams lie. Here the notions of the source are written down and
shown to be the extension of scalars of those of the library: the polynomials are a free module
over the symmetric ones.

## Main definitions

* `FullStateSpace N k Γ`: the state space over all polynomials.
* `fullFoamMap N k W`: the map of a foam.

## Main results

* `exists_equiv_tensor`: the comparison, for all webs and foams.
-/

open scoped TensorProduct

noncomputable section

namespace Checks.FoamScalars

open GlFoam

variable (N : ℕ) (k : Type) [CommRing k] {Γ Γ' : PlaneWeb}

/-- The polynomials over a domain are free over the symmetric ones. -/
theorem exists_basis [IsDomain k] :
    ∃ ι : Type, Nonempty (Module.Basis ι (SymPoly N k) (MvPolynomial (Fin N) k)) := by
  have h : Soergel.blockInvariants k (fun _ : Fin N => ()) =
      MvPolynomial.symmetricSubalgebra (Fin N) k := by
    ext f
    refine ⟨fun hf σ => ?_, fun hf i j _ => hf _⟩
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact MvPolynomial.rename_id_apply f
    | swap_mul σ i j _ ih =>
      rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, ih]
      exact hf i j rfl
  have key : ∀ S : Subalgebra k (MvPolynomial (Fin N) k),
      Soergel.blockInvariants k (fun _ : Fin N => ()) = S →
        ∃ ι : Type, Nonempty (Module.Basis ι S (MvPolynomial (Fin N) k)) := by
    rintro _ rfl
    exact ⟨_, ⟨Soergel.blockBasis fun _ _ _ _ _ _ => rfl⟩⟩
  exact key _ h

/-- The functional of a foam `G` out of a web on the combinations of foams into it: the evaluation
of the composite with `G`. -/
def functional (G : FoamBetween Γ PlaneWeb.empty) :
    (FoamBetween PlaneWeb.empty Γ →₀ MvPolynomial (Fin N) k) →ₗ[MvPolynomial (Fin N) k]
      MvPolynomial (Fin N) k :=
  Finsupp.linearCombination _ fun F => ((F.stack G).toDecoratedFoam.polynomialValue N k).1

/-- **The state space over all polynomials**: the combinations of foams into the web, divided by
those on which the functionals of all foams out of it vanish. -/
abbrev FullStateSpace (Γ : PlaneWeb) : Type :=
  (FoamBetween PlaneWeb.empty Γ →₀ MvPolynomial (Fin N) k) ⧸
    ⨅ G : FoamBetween Γ PlaneWeb.empty, LinearMap.ker (functional N k G)

/-- Composing with a foam keeps the common kernel of the functionals. -/
theorem iInf_ker_le (W : FoamBetween Γ Γ') :
    ⨅ G : FoamBetween Γ PlaneWeb.empty, LinearMap.ker (functional N k G) ≤
      (⨅ G : FoamBetween Γ' PlaneWeb.empty, LinearMap.ker (functional N k G)).comap
        (Finsupp.lmapDomain (MvPolynomial (Fin N) k) (MvPolynomial (Fin N) k)
          fun F => F.stack W) := by
  intro x hx
  simp only [Submodule.mem_comap, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  intro G
  rw [← hx (W.stack G), functional, functional, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain]
  refine congrArg (fun v => Finsupp.linearCombination _ v x) (funext fun F => ?_)
  exact congrArg Subtype.val (polynomialValue_stack_assoc N k F W G)

/-- **The map of a foam over all polynomials**, induced by composing with it. -/
def fullFoamMap (W : FoamBetween Γ Γ') :
    FullStateSpace N k Γ →ₗ[MvPolynomial (Fin N) k] FullStateSpace N k Γ' :=
  Submodule.mapQ _ _ _ (iInf_ker_le N k W)

/-- The map from the combinations of foams over all polynomials to the extension of scalars of the
state space of the library. -/
def toTensor (Γ : PlaneWeb) :
    (FoamBetween PlaneWeb.empty Γ →₀ MvPolynomial (Fin N) k) →ₗ[MvPolynomial (Fin N) k]
      MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ :=
  Finsupp.linearCombination _ fun F => 1 ⊗ₜ StateSpace.foamClass N k F

/-- A combination over the symmetric polynomials has class zero exactly if it pairs to zero with
every foam out of the web. -/
theorem mk_eq_zero_iff (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N k) :
    (Submodule.Quotient.mk u : StateSpace N k Γ) = 0 ↔ ∀ G : FoamBetween Γ PlaneWeb.empty,
      (u.sum fun F a => a * (F.stack G).toDecoratedFoam.polynomialValue N k) = 0 := by
  have key (G : FoamBetween Γ PlaneWeb.empty) : foamPairing N k Γ u (Finsupp.single G 1) =
      u.sum fun F a => a * (F.stack G).toDecoratedFoam.polynomialValue N k := by
    rw [foamPairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun F _ => by simp
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  refine ⟨fun h G => by rw [← key, h]; rfl, fun h => Finsupp.lhom_ext' fun G => ?_⟩
  refine LinearMap.ext_ring ?_
  simpa using (key G).trans (h G)

/-- The coordinates, in a basis of the polynomials over the symmetric ones, of the image of a
combination of foams. -/
theorem equivFinsupp_toTensor {ι : Type} [DecidableEq ι]
    (b : Module.Basis ι (SymPoly N k) (MvPolynomial (Fin N) k))
    (x : FoamBetween PlaneWeb.empty Γ →₀ MvPolynomial (Fin N) k) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (toTensor N k Γ x) i =
      Submodule.Quotient.mk (x.mapRange (fun p => b.repr p i) (by simp)) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [LinearMap.map_zero, LinearEquiv.map_zero, Finsupp.mapRange_zero]
    rfl
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearEquiv.map_add, Finsupp.add_apply, hx, hy,
      ← Submodule.Quotient.mk_add, Finsupp.mapRange_add (fun p q => by simp)]
  | single F p =>
    rw [toTensor, Finsupp.linearCombination_single, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Finsupp.mapRange_single,
      StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The combinations that go to zero in the extension of scalars are those of the source. -/
theorem ker_toTensor [IsDomain k] :
    LinearMap.ker (toTensor N k Γ) =
      ⨅ G : FoamBetween Γ PlaneWeb.empty, LinearMap.ker (functional N k G) := by
  classical
  obtain ⟨ι, ⟨b⟩⟩ := exists_basis N k
  ext x
  have h1 : toTensor N k Γ x = 0 ↔ ∀ i, (Submodule.Quotient.mk
      (x.mapRange (fun p => b.repr p i) (by simp)) : StateSpace N k Γ) = 0 := by
    rw [← (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff, Finsupp.ext_iff]
    simp only [equivFinsupp_toTensor, Finsupp.zero_apply]
  have h2 (G : FoamBetween Γ PlaneWeb.empty) (i : ι) :
      ((x.mapRange (fun p => b.repr p i) (by simp)).sum fun F a =>
        a * (F.stack G).toDecoratedFoam.polynomialValue N k) = b.repr (functional N k G x) i := by
    rw [Finsupp.sum_mapRange_index (by simp), functional, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun F _ => ?_
    have : x F • ((F.stack G).toDecoratedFoam.polynomialValue N k).1 =
        (F.stack G).toDecoratedFoam.polynomialValue N k • x F := mul_comm _ _
    rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  rw [h1]
  simp only [mk_eq_zero_iff, h2]
  exact ⟨fun h G => (b.repr.map_eq_zero_iff).1 (Finsupp.ext fun i => h i G),
    fun h i G => by rw [h G]; simp⟩

/-- The map to the extension of scalars is surjective. -/
theorem toTensor_surjective : Function.Surjective (toTensor N k Γ) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add t t' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := h'
    exact ⟨x + y, map_add _ x y⟩
  | tmul p v =>
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add u u' h h' =>
      obtain ⟨x, hx⟩ := h
      obtain ⟨y, hy⟩ := h'
      exact ⟨x + y, by rw [map_add, hx, hy, Submodule.Quotient.mk_add, TensorProduct.tmul_add]⟩
    | single F a =>
      refine ⟨Finsupp.single F (a • p), ?_⟩
      rw [toTensor, Finsupp.linearCombination_single, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, TensorProduct.smul_tmul, StateSpace.foamClass, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The state spaces and maps of the source are those of the library with scalars extended from
the symmetric to all polynomials**: the state space over all polynomials is the extension of
scalars, the class of a foam being the class of the foam, and the map of a foam is the extension
of its map. -/
theorem exists_equiv_tensor [IsDomain k] :
    ∃ e : ∀ Γ : PlaneWeb, FullStateSpace N k Γ ≃ₗ[MvPolynomial (Fin N) k]
        MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ,
      (∀ Γ (F : FoamBetween PlaneWeb.empty Γ),
        e Γ (Submodule.Quotient.mk (Finsupp.single F 1)) = 1 ⊗ₜ StateSpace.foamClass N k F) ∧
      ∀ Γ Γ' (W : FoamBetween Γ Γ') (x : FullStateSpace N k Γ),
        e Γ' (fullFoamMap N k W x) =
          (StateSpace.foamMap N k W).baseChange (MvPolynomial (Fin N) k) (e Γ x) := by
  let e (Γ : PlaneWeb) := (Submodule.quotEquivOfEq _ _ (ker_toTensor N k (Γ := Γ)).symm).trans
    ((toTensor N k Γ).quotKerEquivOfSurjective (toTensor_surjective N k))
  have he (Γ) (x : FoamBetween PlaneWeb.empty Γ →₀ MvPolynomial (Fin N) k) :
      e Γ (Submodule.Quotient.mk x) = toTensor N k Γ x := rfl
  refine ⟨e, fun Γ F => ?_, fun Γ Γ' W x => ?_⟩
  · rw [he, toTensor, Finsupp.linearCombination_single, one_smul]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [fullFoamMap, Submodule.mapQ_apply, he, he]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single F p =>
      simp [toTensor, StateSpace.foamMap_foamClass]

end Checks.FoamScalars
