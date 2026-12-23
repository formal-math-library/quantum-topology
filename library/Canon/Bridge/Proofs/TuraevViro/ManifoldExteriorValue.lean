/-
The state sums of the exteriors of tubes in closed oriented 3-manifolds.
-/
import Canon.Bridge.Proofs.TQFT.ClosedValue
import Canon.Bridge.Proofs.TQFT.ExteriorNorm
import Canon.Bridge.Proofs.TuraevViro.ManifoldTubesDouble
import Canon.Bridge.Proofs.TuraevViro.ToriDimension
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Double.Proofs

/-!
# The state sums of exteriors of tubes as sums of squared values

Outside framed tubes in a closed oriented 3-manifold, connected or not, the state sum of even
colours at an odd level `2 m + 1` is a power of `η` times the sum of the squared norms of the values
of the manifold on the cores coloured by `0, …, m - 1`.  Without tubes it is the manifold itself,
whose double is the manifold beside its reverse.

## Main results

* `Canon.IsClosedFunctional.apply_reverse_empty`
* `Canon.IsFramedLinkTubes.so3TuraevViroSum_exterior_eq_sum`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- At the empty link the functional of the reversed manifold is the conjugate of that of the
manifold. -/
theorem IsClosedFunctional.apply_reverse_empty (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {M : ClosedOrientedManifold 3} {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : IsClosedFunctional θ p Φ) {Ψ : SkeinModule M.reverse.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΨ : IsClosedFunctional θ p Ψ) :
    Ψ (SkeinModule.mk M.reverse.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.reverse.carrier)) =
      conj (Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier))) := by
  obtain ⟨W, ψ, hψ, hW, w⟩ :=
    exists_linkedBordism_of_link M (FramedLink.emptyLink (𝓡 3) M.carrier)
  have e := hΦ W ψ hψ _ hW
  have er : θ W.reverse = LinkDiagram.bhmvKappa p a ^ W.reverse.weight *
      Ψ (SkeinModule.mk M.reverse.orientation ℂ a
        (FramedLink.emptyLink (𝓡 3) M.reverse.carrier)) :=
    hΨ W.reverse ψ (isOrientationPreserving_neg_neg_iff.2 hψ) _
      (hW.trans ((iUnion_eq_empty.2 fun i => i.elim0).trans
        (iUnion_eq_empty.2 fun i => i.elim0).symm))
  rw [show W.reverse.weight = -W.weight from rfl, w, neg_zero, zpow_zero, one_mul,
    LinkedBordism.thetaValue_reverse ha hp hθ (fun V x y => LinkedBordism.IsThetaValue.unique
      fun A hA L s t hs ht => by
        obtain ⟨Φ', hΦ', -⟩ := A.exists_pairFunctional hp ha
        exact (hΦ' L s hs).trans (hΦ' L t ht).symm), e, w, zpow_zero, one_mul] at er
  exact er.symm

namespace IsFramedLinkTubes

open TubeExterior

variable {k : ℕ} {M : ClosedOrientedManifold 3} {t : Fin k → Circle × ℂ → M.carrier}

/-- The outside of tubes has a double whose value is the sum of the squared values of the manifold
on the coloured cores. -/
private theorem exists_double_value (h : IsFramedLinkTubes M.orientation t) {m : ℕ} (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ (2 * m + 1) Φ)
    (C : FramedLink (𝓡 3) M.carrier) (e : Fin k ≃ Fin C.numComponents)
    (hC : ∀ j u, C.band (e j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover)
      ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) :
    CompactSpace ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (o : ManifoldOrientation (𝓡∂ 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (N : ClosedOrientedManifold 3),
      IsDouble o N.orientation ∧
      N.IsMultiplicativeSO3RTInvariant (2 * m + 1) a
        ((∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach M.orientation a C
          fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
  have hp : 3 ≤ 2 * m + 1 := by omega
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · obtain ⟨hcomp, cs, hM, o, hval, hpos, hbd⟩ := h.exists_oriented_exterior
    refine ⟨hcomp, cs, hM, o, M.disjointUnion M.reverse, ?_, ?_⟩
    · have hsurj : ∀ z, z ∈ (⋃ i, t i '' {p : Circle × ℂ | ‖p.2‖ < 1})ᶜ := fun z hz => by
        obtain ⟨i, -⟩ := mem_iUnion.1 hz
        exact isEmptyElim i
      let i₁ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → M.carrier ⊕ M.carrier := Sum.inl ∘ Subtype.val
      let i₂ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → M.carrier ⊕ M.carrier := Sum.inr ∘ Subtype.val
      have hdis : ∀ x y, i₁ x ≠ i₂ y := fun x y e => Sum.inl_ne_inr e
      have hb : (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = ∅ :=
        eq_empty_iff_forall_notMem.2 fun x hx => by
          obtain ⟨i, -⟩ := (hbd x).1 hx
          exact isEmptyElim i
      have hvd : MDifferentiable (𝓡∂ 3) (𝓡 3)
          (Subtype.val : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → M.carrier) :=
        hval.mdifferentiable (by simp)
      refine ⟨i₁, i₂, (continuous_inl.comp continuous_subtype_val).isClosedEmbedding
          (Sum.inl_injective.comp Subtype.val_injective),
        (continuous_inr.comp continuous_subtype_val).isClosedEmbedding
          (Sum.inr_injective.comp Subtype.val_injective),
        isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
          ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) |>.comp hvd)
          ((ManifoldOrientation.isOrientationPreserving_inl _ _).comp hpos
            ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp)) hvd),
        isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
          ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) |>.comp hvd)
          ((ManifoldOrientation.isOrientationPreserving_inr _ _).comp
            (isOrientationPreserving_neg_neg_iff.2 hpos)
            ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp)) hvd), ?_, ?_, ?_⟩
      · refine eq_univ_of_forall ?_
        rintro (z | z)
        · exact Or.inl ⟨⟨z, hsurj z⟩, rfl⟩
        · exact Or.inr ⟨⟨z, hsurj z⟩, rfl⟩
      · rw [hb, image_empty, eq_empty_iff_forall_notMem]
        rintro _ ⟨⟨x, rfl⟩, y, hy⟩
        exact hdis x y hy.symm
      · intro x hx
        simp [hb] at hx
    · obtain ⟨Ψ, hΨ⟩ := exists_closedFunctional hp ha hθ M.reverse
      obtain ⟨Φ₂, hΦ₂⟩ := exists_closedFunctional hp ha hθ (M.disjointUnion M.reverse)
      have hz : Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier)) *
          Ψ (SkeinModule.mk M.reverse.orientation ℂ a
            (FramedLink.emptyLink (𝓡 3) M.reverse.carrier)) =
          ((∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach M.orientation a C
            fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
        have : IsEmpty (Fin C.numComponents) := e.symm.isEmpty
        have hC0 : ∀ P : Fin C.numComponents → ℂ[X],
            SkeinModule.threadEach M.orientation a C P =
              SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier) := fun P => by
          rw [SkeinModule.threadEach,
            show (Fintype.piFinset fun c => (P c).support) = {fun c => isEmptyElim c} from
              Finset.eq_singleton_iff_unique_mem.2
                ⟨Fintype.mem_piFinset.2 fun c => isEmptyElim c, fun _ _ => Subsingleton.elim _ _⟩,
            Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
          obtain ⟨-, -, -, -, -, f, -⟩ := C.isParallelCopies_parallel fun c => isEmptyElim c
          exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
            ((iUnion_eq_empty.2 fun j => isEmptyElim (f j).1).trans
              (iUnion_eq_empty.2 fun j => j.elim0).symm))
        rw [hΦ.apply_reverse_empty hp ha hθ hΨ, Complex.mul_conj', Fintype.sum_unique, hC0]
        push_cast
        rfl
      rw [← hz, ← IsClosedFunctional.apply_union₂_empty hp ha hθ hΦ hΨ hΦ₂]
      exact hΦ₂.isMultiplicativeSO3RTInvariant hp hodd ha hθ _
  · obtain ⟨hcomp, cs, hM, o, N, κ, hκ, hD⟩ := exists_isDouble_closedTubesExterior h
    refine ⟨hcomp, cs, hM, o, N, hD, ?_⟩
    obtain ⟨l, hl, -, hdim⟩ := exists_finrank_bhmvSpace_tori_le hm ha hθ k
    have hy : ∀ i u, ((FramedLink.emptyLink (collarModel 2)
        (tubesWeighted h l hl).bordism.carrier).band i u).proj ∈
          (collarModel 2).interior (tubesWeighted h l hl).bordism.carrier := fun i => i.elim0
    set y := (tubesWeighted h l hl).withLink (FramedLink.emptyLink _ _) hy
    have hsum : θ (y.reverse.comp y) = _ :=
      thetaValue_double_eq_sum l hl hm ha hθ hdim h hΦ C e hC hy
    obtain ⟨Φ₂, hΦ₂⟩ := exists_closedFunctional hp ha hθ N
    have heq : (y.reverse.comp y.reverse.reverse).IsEquivalent (y.reverse.comp y) :=
      LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _)
    have hw : (y.reverse.comp y.reverse.reverse).weight = 0 :=
      heq.weight_eq.trans (weight_reverse_comp_self h l hl)
    have hθN := hΦ₂ (y.reverse.comp y.reverse.reverse) κ.symm hκ.symm_diffeomorph
      (FramedLink.emptyLink (𝓡 3) N.carrier) (by
        rw [LinkedBordism.support_comp, show y.reverse.link.support = ∅ from
            iUnion_eq_empty.2 fun i => Fin.elim0 i,
          show y.reverse.reverse.link.support = ∅ from iUnion_eq_empty.2 fun i => Fin.elim0 i,
          image_empty, image_empty, union_empty,
          show (FramedLink.emptyLink (𝓡 3) N.carrier).support = ∅ from
            iUnion_eq_empty.2 fun i => Fin.elim0 i]
        exact image_empty _)
    rw [hw, zpow_zero, one_mul, LinkedBordism.thetaValue_congr hp ha hθ heq, hsum] at hθN
    rw [hθN]
    exact hΦ₂.isMultiplicativeSO3RTInvariant hp hodd ha hθ N

/-- **The state sum outside tubes in a closed manifold.**  At the odd level `2 m + 1` the state sum
of even colours of every triangulation of the space outside framed tubes in a closed oriented
3-manifold is a power of `η` times the sum of the squared norms of the values of the manifold on
the cores with the colours below `m`. -/
theorem so3TuraevViroSum_exterior_eq_sum (h : IsFramedLinkTubes M.orientation t) {m : ℕ}
    (hm : 1 ≤ m) {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (2 * m + 1 : ℕ)))
    (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * m + 1 : ℕ)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ (2 * m + 1) Φ)
    (C : FramedLink (𝓡 3) M.carrier) (e : Fin k ≃ Fin C.numComponents)
    (hC : ∀ j u, C.band (e j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover)
      ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (G : GluedTriangulation ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) :
    G.so3TuraevViroSum (2 * m + 1) q =
      ((2 * Real.sin (2 * Real.pi / (2 * m + 1 : ℕ)) / Real.sqrt (2 * m + 1 : ℕ) : ℝ) : ℂ) ^
          (-eulerCharacteristic ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) *
        ((∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach M.orientation a C
          fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
  have hp : 3 ≤ 2 * m + 1 := by omega
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) := by
    rw [ha, show (Real.pi : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
      2 * Real.pi * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨hcomp, cs, hM, o, N, hD, hx⟩ := h.exists_double_value hm hprim hθ hΦ C e hC
  obtain ⟨-, -, -, hall⟩ :=
    so3TuraevViroSum_eq_rtInvariant_double_proved _ o (2 * m + 1) hp ⟨m, rfl⟩ q hq a ha
  obtain ⟨z, -, hz⟩ := hall N hD
  exact hz _ hx G

end IsFramedLinkTubes

end Canon

end
