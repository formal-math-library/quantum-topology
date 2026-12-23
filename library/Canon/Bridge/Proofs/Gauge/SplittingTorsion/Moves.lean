/-
Middle surfaces of flows are joined by maps homotopic to the identity and stabilisations.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.BirthBendHomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Edge
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Birth
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# Splittings of middle surfaces up to homotopy

Along an edge of middle surfaces the sides are moved by the time-one maps of flows, after at most
one bend of a birth, so by a homeomorphism homotopic to the identity after at most one standard
stabilisation. A property of splittings that these two moves keep is then the same at all middle
surfaces of a connected manifold.

* `Gauge.SplittingTorsion.exists_homotopic_move`.
* `Gauge.SplittingTorsion.iff_of_homotopic_moves`.
-/

open Set
open Canon
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.SplittingTorsion

/-- A set moved by flows is carried by a homeomorphism homotopic to the identity. -/
theorem exists_homeomorph_of_isFlowMovable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {U V : Set M}
    (h : IsFlowMovable n U V) :
    ∃ φ : M ≃ₜ M, (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      φ '' U = V := by
  induction h with
  | refl => exact ⟨Homeomorph.refl M, ContinuousMap.Homotopic.refl _, image_id U⟩
  | tail _ hs ih =>
    obtain ⟨φ, hφ, hφU⟩ := ih
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
    have hc : Continuous fun z : ℝ × M => ψ z.1 z.2 := hψ.contMDiff.continuous
    let e : M ≃ₜ M :=
      { toFun := ψ 1
        invFun := ψ (-1)
        left_inv := fun x => by rw [← hψ.map_add]; simp [hψ.map_zero]
        right_inv := fun x => by rw [← hψ.map_add]; simp [hψ.map_zero]
        continuous_toFun := hc.comp (Continuous.prodMk_right 1)
        continuous_invFun := hc.comp (Continuous.prodMk_right (-1)) }
    have he : (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) :=
      ContinuousMap.Homotopic.symm ⟨
        { toFun := fun z => ψ z.1 z.2
          continuous_toFun := hc.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          map_zero_left := hψ.map_zero
          map_one_left := fun _ => rfl }⟩
    refine ⟨φ.trans e, by simpa using he.comp hφ, ?_⟩
    rw [← hφU, ← image_comp]
    rfl

variable {M : ClosedOrientedManifold 3}

/-- Along an edge of middle surfaces a homeomorphism homotopic to the identity carries the sides,
or a standard stabilisation of them, onto the next sides. -/
theorem exists_homotopic_move {N N' : SplittingNode M} (h : N.IsEdge N') :
    ∃ φ : M.carrier ≃ₜ M.carrier,
      (⟨φ, φ.continuous⟩ : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) ∧
        ((N'.genus = N.genus ∧ φ '' closure N.middle.lowSide = closure N'.middle.lowSide ∧
            φ '' N.middle.lowSideᶜ = N'.middle.lowSideᶜ) ∨
          (N'.genus = N.genus + 1 ∧ ∃ U V,
            CassonHeegaard.IsStabilisation (closure N.middle.lowSide) N.middle.lowSideᶜ U V ∧
              φ '' U = closure N'.middle.lowSide ∧ φ '' V = N'.middle.lowSideᶜ)) := by
  rcases h with ⟨hg, hm⟩ | ⟨hg, W, hst, hm⟩
  · obtain ⟨f, hf, hfW⟩ := exists_homeomorph_of_isFlowMovable hm
    exact ⟨f, hf, .inl ⟨hg, by rw [f.image_closure, hfW],
      by rw [image_compl_eq f.bijective, hfW]⟩⟩
  · obtain ⟨f, hf, hfW⟩ := exists_homeomorph_of_isFlowMovable hm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbend⟩ := hst
    obtain ⟨φ, hφ, U, V, hUV, hU, hV⟩ := exists_homotopic_isStabilisation hbend
      N.middle.closure_compl_closure_lowSide
    refine ⟨φ.trans f, by simpa using hf.comp hφ, .inr ⟨hg, U, V, hUV, ?_, ?_⟩⟩
    · rw [show ⇑(φ.trans f) = f ∘ φ from rfl, image_comp, hU, f.image_closure, hfW]
    · rw [show ⇑(φ.trans f) = f ∘ φ from rfl, image_comp, hV, f.image_closure,
        image_compl_eq f.bijective, f.image_closure, hfW, N'.middle.closure_compl_closure_lowSide]

/-- A property of splittings kept by homeomorphisms homotopic to the identity and by standard
stabilisations is the same at all middle surfaces of a connected manifold. -/
theorem iff_of_homotopic_moves [ConnectedSpace M.carrier]
    {Q : ℕ → Set M.carrier → Set M.carrier → Prop}
    (hhomeo : ∀ f : M.carrier ≃ₜ M.carrier,
      (⟨f, f.continuous⟩ : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier) →
      ∀ g U V, IsHeegaardSplitting g U V → (Q g U V ↔ Q g (f '' U) (f '' V)))
    (hstab : ∀ g U V U' V', IsHeegaardSplitting g U V → IsHeegaardSplitting (g + 1) U' V' →
      CassonHeegaard.IsStabilisation U V U' V' → (Q g U V ↔ Q (g + 1) U' V'))
    (N N' : SplittingNode M) :
    Q N.genus (closure N.middle.lowSide) N.middle.lowSideᶜ ↔
      Q N'.genus (closure N'.middle.lowSide) N'.middle.lowSideᶜ := by
  induction SplittingNode.eqvGen_isEdge N N' with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel N N' he =>
    have hs := N.isHeegaardSplitting_lowSide
    obtain ⟨φ, hφ, ⟨hg, hU, hV⟩ | ⟨hg, A, B, hst, hA, hB⟩⟩ := exists_homotopic_move he
    · rw [← hU, ← hV, hg]
      exact hhomeo φ hφ _ _ _ hs
    · have hAB : IsHeegaardSplitting (N.genus + 1) A B := by
        simpa [hg, ← hA, ← hB, ← image_comp] using
          N'.isHeegaardSplitting_lowSide.image φ.symm
      rw [← hA, ← hB, hg]
      exact (hstab _ _ _ _ _ hs hAB hst).trans (hhomeo φ hφ _ _ _ hAB)

end Gauge.SplittingTorsion
