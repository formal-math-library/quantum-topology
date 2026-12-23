import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Nonzero
import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.Skein.IntervalCollapse.Tangle
import Canon.Lemmas.Skein.MullerShift
import Canon.Lemmas.Surface.ModelTriangle
import Canon.QuantumTrace.ReducedTrace.Proofs

/-!
# A homomorphism to a ring without zero divisors which keeps the edges

Let `P` be an end locus around the marked points of a triangulated marked surface and `V` an open
subset with a smooth ideal triangulation, which contains the interior and `P`.  The plus lift to
`V`, the quotient by the bad arcs and the quantum trace of `V` send the skein algebra of `P` to a
balanced Chekhov–Fock algebra.  Over a domain this has no zero divisors, and the images of the
edges are not zero.

## Main results

* `Canon.IdealTriangulation.exists_algHom_apply_liftValue_ne_zero`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface
open _root_.Skein (MullerSkein StatedTangle StatedSurfaceTangle StatedSkein ReducedStatedSkein)

universe u

variable {S : MarkedSurface} {T : IdealTriangulation S} {B : ShiftBoxes S}
  {V : TopologicalSpace.Opens S.carrier} {P : Set S.carrier}

/-- **The edges survive in a ring without zero divisors.** -/
theorem exists_algHom_apply_liftValue_ne_zero (hS : S.BoundaryMarked)
    (hV : ∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ V) (hsub : (S.marked : Set S.carrier) ⊆ P)
    (hsep : ∀ p ∈ S.marked, ∀ q ∈ S.marked, q ∈ connectedComponentIn P p → q = p)
    (hPb : P ⊆ (𝓡∂ 2).boundary S.carrier) (hPV : P ⊆ V)
    (hcompP : ∀ x y : V, (x : S.carrier) ∈ P → (y : S.carrier) ∈ P →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        connectedComponentIn P (x : S.carrier) = connectedComponentIn P (y : S.carrier))
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V)
    (hgap : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ V)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary V, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary V) x))
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier)
    (hVb : _root_.Surface.IsPuncturedBordered (o.restrictOpens V)) {F E : Type}
    (lam : _root_.Surface.IdealTriangulation V F E)
    (hlam : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens V))
    {k : Type u} [CommRing k] [IsDomain k] {v : kˣ}
    (harc : ∀ (X X' : StatedTangle (𝓡∂ 2) P Unit) (U' : StatedSurfaceTangle (𝓡∂ 2) V),
      X.IsContractibleArcUnion X' → X'.IsPlusLift V U' →
        StatedSkein.mk (o.restrictOpens V) k v U' = 0)
    (hex : HasLiftExchange hS o v)
    (F₀ : MullerSkein o (S.marked : Set S.carrier) k (v ^ 2) →ₐ[k] MullerSkein o P k (v ^ 2))
    (hF₀ : ∀ (U₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (U : _root_.Skein.MarkedTangle (𝓡∂ 2) P), U.1.1 = U₀.1.1 →
      F₀ (MullerSkein.mk o _ k (v ^ 2) U₀) = MullerSkein.mk o P k (v ^ 2) U) :
    ∃ (D : Type u) (_ : Ring D) (_ : NoZeroDivisors D) (_ : Nontrivial D) (_ : Algebra k D),
      Function.Injective (algebraMap k D) ∧
      ∃ θ : MullerSkein o P k (v ^ 2) →ₐ[k] D,
        ∀ i L, T.IsEdgeLink i L → θ (F₀ (liftValue hS o v L)) ≠ 0 := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : kˣ, w⁻¹ = v := ⟨v⁻¹, inv_inv v⟩
  have := lam.finite_faces
  have := Fintype.ofFinite F
  obtain ⟨⟨TrS, hTr⟩, hker⟩ := _root_.Skein.quantumTrace_ker_eq_badArcIdeal_proved k w
    (o.restrictOpens V) _root_.Surface.ModelTriangle.orientation
    _root_.Surface.ModelTriangle.triangulation _root_.Surface.ModelTriangle.isIdealTriangle
    hVb lam hlam
  obtain ⟨-, TrR, -, hinj⟩ := hker TrS hTr
  obtain ⟨τ, hτ⟩ := MullerSkein.exists_algHom_plusLift (V := V) (o := o) hV hPV hPb hcompP k w⁻¹
    harc
  set A := ↥(_root_.Skein.ChekhovFock.balanced w lam.side)
  have : NoZeroDivisors (_root_.Skein.ChekhovFock k w lam.side) :=
    inferInstanceAs (NoZeroDivisors (_root_.Skein.QuantumTorus k w _))
  have : Nontrivial (_root_.Skein.ChekhovFock k w lam.side) :=
    inferInstanceAs (Nontrivial (_root_.Skein.QuantumTorus k w _))
  let ι : ReducedStatedSkein (o.restrictOpens V) k w⁻¹ →ₐ[k] Aᵐᵒᵖ := AlgHom.opComm.symm TrR
  have hι : Function.Injective ι := fun a b e =>
    MulOpposite.op_injective (hinj (MulOpposite.op_injective e))
  refine ⟨Aᵐᵒᵖ, inferInstance, inferInstance, inferInstance, inferInstance, fun a b e => ?_,
    ι.comp ((ReducedStatedSkein.ofStatedSkein (o.restrictOpens V) k w⁻¹).comp τ),
    fun i L hL => ?_⟩
  · have h1 := congrArg (fun z : Aᵐᵒᵖ => ((MulOpposite.unop z : A) :
      _root_.Skein.ChekhovFock k w lam.side)) e
    simp only [MulOpposite.algebraMap_apply, MulOpposite.unop_op] at h1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h1
    have : Module.Free k (_root_.Skein.ChekhovFock k w lam.side) :=
      Module.Free.of_basis (_root_.Skein.QuantumTorus.basis w _)
    exact smul_left_injective k (one_ne_zero (α := _root_.Skein.ChekhovFock k w lam.side)) h1
  · refine hL.apply_liftValue_ne_zero (V := V) (B := B) hS hV (hsub.trans hPV)
      (fun x y hx hy h => Subtype.ext (hsep _ hy _ hx ?_)) htail hgap hnc (o.restrictOpens V) hlam
          w⁻¹
      o hex
      ((ι.comp ((ReducedStatedSkein.ofStatedSkein (o.restrictOpens V) k w⁻¹).comp τ)).comp
        F₀).toLinearMap ι.toLinearMap hι fun W U hU => ?_
    · rw [← hcompP x y (hsub hx) (hsub hy) h]
      exact mem_connectedComponentIn (hsub hx)
    · obtain ⟨n, m, c, a, σ, hpar, hset, hends⟩ := W.2
      let W' : StatedTangle (𝓡∂ 2) P Unit :=
        ⟨W.1, n, m, c, a, σ, hpar.of_subset_of_separated hsub hsep, hset, hends⟩
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, hF₀ W W' rfl,
        hτ W' U ⟨hU.1, hU.2.1, hU.2.2⟩]

end Canon.IdealTriangulation
