/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ClassicalColourTrace
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.StrandTrace
import Canon.Bridge.Proofs.MarkedSkein.MullerClassical
import Canon.Bridge.Proofs.MullerSkein.SeedBounds.BalancedTrace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Transport
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The trace of a loop is the value of its band graph

A triangulation of a surface with all marked points on the boundary embeds the classical skein
algebra in a field, the edges going to algebraically independent elements.  A loop without
crossings then goes to the value of the band graph of the path of the strand of its colouring,
arcs and boundary segments weighted by the images of their edges.

The embedding factors through the torus of the edges, where a homomorphism is determined by the
images of the edges.  So it is the trace of every choice of boxes of slides, and one embedding
serves all loops, wherever their slides are.

## Main results

* `Canon.MarkedSurface.exists_classicalTrace_bandValue`: the trace and its values.
-/

noncomputable section

namespace Canon.MarkedSurface

open MulOpposite Skein TriangleGluing BasedQuantumTorus

variable {X : MarkedSurface}

open scoped Classical in
/-- **The trace of a loop is its band value.** The classical skein algebra embeds in a field so
that the edges of a triangulation go to algebraically independent elements and every loop without
crossings to the value of the band graph of the path of its strand, for any boxes of slides. -/
theorem exists_classicalTrace_bandValue (hX : X.BoundaryMarked)
    (hX₁ : ¬X.HasOncePuncturedSphereComponent) (U : IdealTriangulation X) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (Θ : ClassicalSkeinAlgebra X →+* K)
      (w : Fin U.numEdges → K), Function.Injective Θ ∧ AlgebraicIndependent ℤ w ∧
      (∀ e L, U.IsEdgeLink e L → Θ (ClassicalSkeinAlgebra.mk L.toCurveDiagram) = w e) ∧
      ∀ (B : ShiftBoxes X) (D : CurveDiagram X) (cD : Fin U.numFaces × Fin 3 → ℕ)
        (hc : B.HasNormalColour U D cD), D.numCurves = 1 → (∀ i, D.isArc i = false) →
        ∀ {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} (φ : F → Fin U.numFaces)
          (lab : ι ⊕ E → Fin U.numEdges),
          (∀ g k, U.gluing.side (φ g) k = lab (side g k)) →
          ∀ (d : ℕ) (p : _root_.MarkedSurface.CrossingPath side d),
            IsStrandPath hc.isCornerData φ p →
            Θ (ClassicalSkeinAlgebra.mk D) = p.bandValue fun l => w (lab l) := by
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_classical hX hX₁
  obtain ⟨μ₁, hμ₁, hbal, hval⟩ := hX.hasBalancedTraces_any (1 : ℤˣ) U
  obtain ⟨φ₁, hφ₁, hgen, -⟩ := U.exists_torusEmbedding hX μ₁ hμ₁ hbal hval
  have hcyc := U.not_transGen_nextCorner hX
  -- Laurent polynomials and their field of fractions
  let A := Fin U.numEdges → ℤ
  let P := AddMonoidAlgebra ℤ A
  let K := FractionRing P
  let ι₀ : P →+* K := algebraMap P K
  have hι₀ : Function.Injective ι₀ := IsFractionRing.injective P K
  have : CharZero K := by
    refine charZero_of_injective_ringHom (R := ℤ) (f := ι₀.comp (algebraMap ℤ P)) (hι₀.comp ?_)
    intro a b h
    have := congrArg (fun x : P => x.coeff 0) h
    simpa [AddMonoidAlgebra.intCast_def] using this
  let χ : Multiplicative A →* K := (ι₀ : P →* K).comp (AddMonoidAlgebra.of ℤ A)
  have hmul : ∀ a b : A, (AddMonoidAlgebra.single a (1 : ℤ) : P) * AddMonoidAlgebra.single b 1 =
      (((1 : ℤˣ)⁻¹ ^ (a ⬝ᵥ U.gluing.skewAdjacency.mulVec b) : ℤˣ) : ℤ) •
        AddMonoidAlgebra.single (a + b) 1 := fun a b => by
    simp [AddMonoidAlgebra.single_mul_single]
  let ev : U.gluing.ChekhovFockAlgebra (1 : ℤˣ)⁻¹ →ₐ[ℤ] P :=
    lift (fun a => AddMonoidAlgebra.single a 1) AddMonoidAlgebra.one_def.symm hmul
  have hev : ∀ x a, (ev x).coeff a =
      (basis (1 : ℤˣ)⁻¹ U.gluing.skewAdjacency).repr x a := fun x a => by
    induction (basis (1 : ℤˣ)⁻¹ U.gluing.skewAdjacency).mem_span x using Submodule.span_induction
      with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [basis_apply, lift_monomial, basis_repr_monomial, AddMonoidAlgebra.coeff_single]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | smul r x _ hx =>
      rw [map_smul, map_smul]
      exact congrArg (r * ·) hx
  obtain ⟨ψE, hψE, hψEgen, -⟩ := U.gluing.exists_edgeTorusHom hcyc (1 : ℤˣ)
  -- the opposite of the Chekhov–Fock algebra maps to the field
  let evop : (U.gluing.ChekhovFockAlgebra (1 : ℤˣ)⁻¹)ᵐᵒᵖ →+* K :=
    (ι₀.comp ev.toRingHom).fromOpposite fun _ _ => mul_comm _ _
  have hevop : Function.Injective evop := fun x y h => by
    refine unop_injective ((basis (1 : ℤˣ)⁻¹ U.gluing.skewAdjacency).repr.injective ?_)
    ext a
    rw [← hev, ← hev]
    exact congrArg (fun z : P => z.coeff a) (hι₀ h)
  let g : BasedQuantumTorus (1 : ℤˣ) U.gluing.orientationMatrix →+* K := evop.comp ψE.toRingHom
  let Θ₀ : MullerAlgebra X ℤ 1 →+* K := g.comp φ₁.toRingHom
  have hΘ₀ : Function.Injective Θ₀ := (hevop.comp hψE).comp hφ₁
  -- it is the trace of any boxes of slides
  choose L₀ hL₀ using fun e => U.exists_isEdgeLink hX e
  have hg : ∀ e, g (gen (1 : ℤˣ) U.gluing.orientationMatrix e) =
      ι₀ (AddMonoidAlgebra.single (U.gluing.edgeVector e) 1) := fun e => by
    show ι₀ (ev (unop (ψE _))) = _
    rw [gen, hψEgen, unop_op, lift_monomial]
    congr 2
    simp [Pi.single_apply, ite_smul]
  have huniq : ∀ μ : MullerAlgebra X ℤ 1 →ₐ[ℤ] (U.gluing.ChekhovFockAlgebra (1 : ℤˣ)⁻¹)ᵐᵒᵖ,
      (∀ e L, U.IsEdgeLink e L → μ (MullerAlgebra.mk ℤ 1 L) =
        op (monomial (1 : ℤˣ)⁻¹ U.gluing.skewAdjacency (U.gluing.edgeVector e))) →
      Θ₀ = evop.comp μ.toRingHom := fun μ hμ => by
    symm
    refine ringHom_eq_comp_of_apply_gen (x := fun e => MullerAlgebra.mk ℤ 1 (L₀ e)) hφ₁
      (fun e => hgen e _ (hL₀ e)) _ g (fun r => ?_) fun e => ?_
    · show evop.comp μ.toRingHom _ = _
      simp only [eq_intCast, map_intCast]
    · show ι₀ (ev (unop (μ _))) = _
      rw [hμ e _ (hL₀ e), unop_op, lift_monomial, hg]
  let Θ : ClassicalSkeinAlgebra X →+* K := Θ₀.comp ψ.symm.toRingHom
  have hΘ : ∀ L, Θ (ClassicalSkeinAlgebra.mk L.toCurveDiagram) =
      Θ₀ (MullerAlgebra.mk ℤ 1 L) := fun L => by
    show Θ₀ (ψ.symm _) = _
    rw [← hψ, ψ.symm_apply_apply]
  let w : Fin U.numEdges → K := fun e => χ (Multiplicative.ofAdd (U.gluing.edgeVector e))
  have hind : AlgebraicIndependent ℤ w := by
    have hv := U.gluing.edgeVector_linearIndependent hcyc
    let g : (Fin U.numEdges →₀ ℕ) →+ A :=
      { toFun := fun m => ∑ e, (m e : ℤ) • U.gluing.edgeVector e
        map_zero' := by simp
        map_add' := fun m m' => by simp [add_smul, Finset.sum_add_distrib] }
    have hg : Function.Injective g := fun m m' h => by
      ext e
      have := Fintype.linearIndependent_iff.1 hv (fun i => (m i : ℤ) - m' i)
        (by simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero, g] using h) e
      omega
    have haeval : (MvPolynomial.aeval w : MvPolynomial (Fin U.numEdges) ℤ →ₐ[ℤ] K) =
        (IsScalarTower.toAlgHom ℤ P K).comp (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ g) := by
      refine MvPolynomial.algHom_ext fun e => ?_
      have : g (Finsupp.single e 1) = U.gluing.edgeVector e := by
        simp [g, Finsupp.single_apply]
      rw [MvPolynomial.aeval_X]
      simp [w, χ, ι₀, MvPolynomial.X, MvPolynomial.monomial, this, AddMonoidAlgebra.of,
        AddMonoidAlgebra.mapDomainAlgHom]
    rw [algebraicIndependent_iff_injective_aeval, haeval]
    exact hι₀.comp (AddMonoidAlgebra.mapDomain_injective hg)
  refine ⟨K, inferInstance, inferInstance, Θ, w, hΘ₀.comp ψ.symm.injective,
    by convert hind <;> first | rfl | exact Subsingleton.elim _ _,
    fun e L hL => ?_, fun B D cD hc hone harc F ι E side φ lab hlab d p hp => ?_⟩
  · rw [hΘ]
    show g (φ₁ _) = _
    rw [hgen e L hL, hg]
    rfl
  · obtain ⟨hD, -⟩ := id hc
    obtain ⟨μ, -, hedge, hloop⟩ := B.exists_classicalColourTrace U
    rw [hp.bandValue_eq_sum_spotStates hcyc lab hlab χ,
      show ClassicalSkeinAlgebra.mk D = ClassicalSkeinAlgebra.mk hD.flatLink.toCurveDiagram from
        rfl, hΘ, huniq μ hedge]
    show ι₀ (ev (unop (μ _))) = _
    simp only [χ, MonoidHom.coe_comp, MonoidHom.coe_coe, Function.comp_apply, ← map_sum]
    refine congrArg ι₀ (AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_))
    rw [hev, hloop D hD cD hc harc a, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr (Finset.ext fun s => by simp) fun s _ => ?_
    by_cases hs : IsSpotState hc.isCornerData s
    · simp [hs, AddMonoidAlgebra.of, Finsupp.single_apply, eq_comm]
    · simp [hs]

end Canon.MarkedSurface

end
