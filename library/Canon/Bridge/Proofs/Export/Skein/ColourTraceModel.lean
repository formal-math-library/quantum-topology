/-
The colour trace on the skein algebra of marked tangles of a model surface.
-/
import Canon.Bridge.Proofs.Export.Skein.BalancedTrace
import Canon.Bridge.Proofs.Export.Skein.ColourTrace
import Canon.Lemmas.Skein.QuantumTorusLattice

/-!
# The colour trace in the Chekhov–Fock algebra of a labelling

The trace of a diagram with a normal colouring passes to the skein algebra of marked tangles of a
surface of the older part of the library, and to the Chekhov–Fock algebra of a labelling of the sides.  A
diagram is sent to the class by its lifts, and a coefficient keeps its exponent.

## Main results

* `Export.exists_colourTrace_model`: the trace.
-/

noncomputable section

open scoped Manifold ContDiff
open MulOpposite

namespace Export

open Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes

open scoped Classical in
/-- **The colour trace on marked tangles.**  An injective map of the skein algebra of marked
tangles to the Chekhov–Fock algebra of the labelling, with balanced values, sends the class by
lifts of a diagram with a normal colouring to an element with the colouring as greatest exponent
and a power of the parameter there, with all exponents from dominated signings, the classes of
edges to powers times the shifted monomials, and keeps the signings where the parameter becomes
one in characteristic zero. -/
theorem exists_colourTrace_model {S : Canon.MarkedSurface} (hb : S.BoundaryMarked)
    (B : ShiftBoxes S) (T : Canon.IdealTriangulation S) {F E : Type*} [Fintype F]
    {side : F → Fin 3 → E} (eE : Fin T.numEdges ≃ E) (eF : Fin T.numFaces ≃ F)
    (hside : ∀ f n, eE (T.gluing.side f n) = side (eF f) n) {k : Type*} [CommRing k] (v : kˣ) :
    ∃ μ : Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) k (v ^ 2) →ₐ[k] Skein.ChekhovFock k v side,
      Function.Injective μ ∧ (∀ x, μ x ∈ Skein.ChekhovFock.balanced v side) ∧
      (∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
        let r := (Skein.QuantumTorus.basis v (Surface.edgeForm side)).repr
          (μ (liftValue hb (Manifold.Orientation.ofOther S.orientation) v hD.flatLink))
        let n : E → ℤ := fun e => T.gluing.edgeSum (fun l => (c l : ℤ)) (eE.symm e)
        (∀ ε : ℤˣ, (ε = 1 ∨ ∀ i, D.isArc i = false) →
          ∃ z : ℤ, r (fun e => (ε : ℤ) * n e) = ((v ^ z : kˣ) : k)) ∧
        (∀ a, r a ≠ 0 → a ≤ n ∧
          ∃ (M M' : Fin T.numFaces × Fin 3 → ℕ → Prop) (m : Fin T.numEdges → ℕ),
            (T.gluing.IsDominatedSigning c M M' ∧ ∀ l,
              Relation.ReflTransGen (IsSimplePositiveMove (Canon.TriangleGluing.sideCount c l))
                ((Finset.range (Canon.TriangleGluing.sideCount c l)).filter (M l))
                ((Finset.range (Canon.TriangleGluing.sideCount c l)).filter (M' l))) ∧
            (∀ h, m (T.gluing.side h.1 h.2) =
              ((Finset.range (Canon.TriangleGluing.sideCount c h)).filter (M h)).card) ∧
            a = fun e => n e - 2 * m (eE.symm e)) ∧
        ∀ (R' : Type*) [CommRing R'] [CharZero R'] (ψ : k →+* R'),
          Units.map (ψ : k →* R') v = 1 →
          ∀ (M : Fin T.numFaces × Fin 3 → ℕ → Prop) (m : Fin T.numEdges → ℕ),
            T.gluing.IsSigning c M →
            (∀ h, m (T.gluing.side h.1 h.2) =
              ((Finset.range (Canon.TriangleGluing.sideCount c h)).filter (M h)).card) →
            ψ (r fun e => n e - 2 * m (eE.symm e)) ≠ 0) ∧
      ∀ i, ∃ z : ℤ, ∀ L, T.IsEdgeLink i L →
        μ (liftValue hb (Manifold.Orientation.ofOther S.orientation) v L) =
          ((v ^ z : kˣ) : k) •
            Skein.ChekhovFock.monomial v side (T.gluing.edgeVector i ∘ eE.symm) := by
  obtain ⟨ψ, hψ, hψv⟩ := T.exists_bijective_algHom_liftValue hb v
  obtain ⟨μ, hinj, hbal, hlead, hsupp, hpow, hedge, hchar⟩ := exists_colourTrace_of_type B T v
  obtain ⟨θ, hθ, hθm⟩ := exists_chekhovFockHom T.gluing eE eF hside v
  let Ψ := AlgEquiv.ofBijective ψ hψ
  have hval : ∀ L, (θ.comp (μ.comp Ψ.symm.toAlgHom))
      (liftValue hb (Manifold.Orientation.ofOther S.orientation) v L) =
        θ (μ (MullerAlgebra.mk k v L)) := fun L => by
    simp only [AlgHom.comp_apply]
    congr 2
    show Ψ.symm _ = _
    rw [AlgEquiv.symm_apply_eq]
    exact (hψv L).symm
  have hr : ∀ L (a : E → ℤ), (Skein.QuantumTorus.basis v (Surface.edgeForm side)).repr
      ((θ.comp (μ.comp Ψ.symm.toAlgHom))
        (liftValue hb (Manifold.Orientation.ofOther S.orientation) v L)) a =
      (Canon.BasedQuantumTorus.basis v⁻¹ T.gluing.skewAdjacency).repr
        (unop (μ (MullerAlgebra.mk k v L))) (a ∘ eE) := fun L a => by
    rw [hval L, show μ (MullerAlgebra.mk k v L) = op (unop (μ (MullerAlgebra.mk k v L))) from rfl,
      ← repr_chekhovFockHom eE θ hθm]
    simp [Function.comp_assoc]
  have hbalθ : ∀ y : T.gluing.ChekhovFockAlgebra v⁻¹, y ∈ T.gluing.balancedAlgebra v⁻¹ →
      θ (op y) ∈ Skein.ChekhovFock.balanced v side := by
    intro y hy
    refine Submodule.span_induction
      (p := fun y _ => θ (op y) ∈ Skein.ChekhovFock.balanced v side) ?_ (by simp) ?_ ?_ hy
    · rintro _ ⟨a, ha, rfl⟩
      rw [hθm, Skein.ChekhovFock.monomial_eq_e]
      refine Skein.QuantumTorus.e_mem_latticeSubalgebra (fun f => ?_)
      obtain ⟨g, rfl⟩ := eF.surjective f
      simpa only [Function.comp_apply, ← hside, eE.symm_apply_apply] using ha g
    · intro y z _ _ ihy ihz
      simpa only [op_add, map_add] using add_mem ihy ihz
    · intro r y _ ihy
      simpa only [op_smul, map_smul] using Subalgebra.smul_mem _ ihy r
  refine ⟨θ.comp (μ.comp Ψ.symm.toAlgHom), hθ.comp (hinj.comp Ψ.symm.injective),
    fun x => hbalθ _ (hbal _), fun D hD c hc => ⟨fun ε hε => ?_, fun a ha => ?_,
      fun R' _ _ f hf M m hM hm => ?_⟩, fun i => ?_⟩
  · obtain ⟨z, hz⟩ := hpow D hD c hc ε hε
    refine ⟨z, ?_⟩
    rw [hr, ← hz]
    congr 1
    funext e
    simp
  · rw [hr] at ha
    obtain ⟨M, M', m, hM, hm, he⟩ := hsupp D hD c hc _ ha
    refine ⟨fun e => ?_, M, M', m, hM, hm, funext fun e => ?_⟩
    · simpa using (hlead D hD c hc).2 _ ha (eE.symm e)
    · simpa using congrFun he (eE.symm e)
  · rw [hr]
    convert hchar R' f hf D hD c hc M m hM hm using 3
    funext e
    simp
  · obtain ⟨z, hz⟩ := hedge i
    refine ⟨z, fun L hL => ?_⟩
    rw [hval L, hz L hL, op_smul, map_smul, hθm]

end Export

end
