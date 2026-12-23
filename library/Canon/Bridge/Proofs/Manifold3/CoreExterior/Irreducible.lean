/-
The exterior of an essential knot in an irreducible 3-manifold is irreducible.
-/
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# Exteriors of essential cores are irreducible

Let the core of a tube in an irreducible 3-manifold be not null-homotopic. A sphere off the core
bounds a ball, which does not contain the core, as a ball is contractible; so the ball misses
every connected set around the core that misses the sphere. Hence the complement of the core and
the exterior of the tube are irreducible.

## Main results

* `Manifold3.CoreExterior.exists_ball_avoiding`
* `Manifold3.CoreExterior.isIrreducible_compl_tubeCore`
* `Manifold3.CoreExterior.isIrreducible_knotExterior`
-/

noncomputable section

open Set Metric Topology
open Canon (SolidTorus IsTube tubeCore knotExterior)

namespace Manifold3.CoreExterior

variable {X : Type*} [TopologicalSpace X]

/-- The core of a tube, as a loop in the space. -/
def coreLoop {τ : SolidTorus → X} (hτ : IsTube τ) : C(Circle, X) :=
  ⟨fun z => τ (SolidTorus.core z),
    hτ.isEmbedding.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem range_coreLoop {τ : SolidTorus → X} (hτ : IsTube τ) :
    range (coreLoop hτ) = tubeCore τ := rfl

/-- A loop in an embedded closed ball is null-homotopic. -/
theorem nullhomotopic_of_range_subset {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X}
    (hf : IsEmbedding f) (γ : C(Circle, X)) (hγ : range γ ⊆ range f) : γ.Nullhomotopic := by
  let g : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun z => hf.toHomeomorph.symm ⟨γ z, hγ (mem_range_self z)⟩,
      hf.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have h : γ = (⟨f, hf.continuous⟩ : C(_, X)).comp g := ContinuousMap.ext fun z =>
    (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ z, hγ (mem_range_self z)⟩)).symm
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  rw [h]
  exact ((id_nullhomotopic _).comp_left g).comp_right _

variable [T2Space X] {τ : SolidTorus → X}

/-- A bicollared sphere bounds a ball that misses a connected set which contains the essential
core of a tube and misses the sphere. -/
theorem exists_ball_avoiding (hirr : IsIrreducible X) (hτ : IsTube τ)
    (hess : ¬ (coreLoop hτ).Nullhomotopic) {D : Set X} (hD : IsPreconnected D)
    (hcore : tubeCore τ ⊆ D) {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X}
    (hc : IsOpenEmbedding c) (hDc : Disjoint D (range fun s => c (s, 0))) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = (range fun s => c (s, 0)) ∧
      Disjoint D (range f) := by
  obtain ⟨f, hf, hopen, hfS⟩ := hirr c hc
  refine ⟨f, hf, hopen, hfS, ?_⟩
  rcases subset_image_or_disjoint_range hf hopen hD (hfS.symm ▸ hDc) with h | h
  · refine (hess (nullhomotopic_of_range_subset hf _ ?_)).elim
    rw [range_coreLoop]
    exact (hcore.trans h).trans (image_subset_range _ _)
  · exact h

/-- The complement of an essential core in an irreducible 3-manifold is irreducible. -/
theorem isIrreducible_compl_tubeCore (hirr : IsIrreducible X) (hτ : IsTube τ)
    (hess : ¬ (coreLoop hτ).Nullhomotopic) : IsIrreducible ↥(tubeCore τ)ᶜ := by
  intro c hc
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hop : IsOpen (tubeCore τ)ᶜ :=
    (range_coreLoop hτ ▸ (isCompact_range (coreLoop hτ).continuous).isClosed).isOpen_compl
  obtain ⟨f, hf, hopen, hfS, hdis⟩ := exists_ball_avoiding hirr hτ hess
    (range_coreLoop hτ ▸ isPreconnected_range (coreLoop hτ).continuous) subset_rfl
    (hop.isOpenEmbedding_subtypeVal.comp hc)
    (disjoint_right.2 (by rintro _ ⟨s, rfl⟩; exact (c (s, 0)).2))
  exact exists_ball_subtype_of_range_subset hf hopen (hfS.trans (range_comp _ _))
    fun y hy h => disjoint_left.1 hdis h hy

/-- The exterior of a tube about an essential core in an irreducible 3-manifold without boundary
is irreducible. -/
theorem isIrreducible_knotExterior [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (hirr : IsIrreducible X) (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic) :
    IsIrreducible (knotExterior τ) := by
  intro c hc
  have hemb : IsOpenEmbedding fun p => (c p : X) :=
    isOpenEmbedding_of_continuous_of_injective rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  have hE : knotExterior τ = (τ '' SolidTorus.openPart)ᶜ := by
    simp only [knotExterior, Canon.tubeExterior, iUnion_const]
  have hD : IsPreconnected (τ '' SolidTorus.openPart) := by
    refine IsPreconnected.image ?_ τ hτ.isEmbedding.continuous.continuousOn
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    have : PreconnectedSpace (ball (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    convert isPreconnected_range (f := fun q : Circle × ball (0 : ℂ) 1 =>
      ((q.1, ⟨q.2, ball_subset_closedBall q.2.2⟩) : SolidTorus)) (by fun_prop) using 1
    ext p
    exact ⟨fun hp => ⟨(p.1, ⟨p.2, mem_ball_zero_iff.2 hp⟩), rfl⟩,
      fun ⟨q, hq⟩ => hq ▸ mem_ball_zero_iff.1 q.2.2⟩
  obtain ⟨f, hf, hopen, hfS, hdis⟩ := exists_ball_avoiding hirr hτ hess hD
    (by
      rintro _ ⟨z, rfl⟩
      exact ⟨SolidTorus.core z, by simp [SolidTorus.openPart, SolidTorus.core], rfl⟩)
    hemb (disjoint_right.2 (by rintro _ ⟨s, rfl⟩; exact hE.subset (c (s, 0)).2))
  exact exists_ball_subtype_of_range_subset hf hopen (hfS.trans (range_comp _ _))
    fun y hy => hE.superset fun h => disjoint_left.1 hdis h hy

end Manifold3.CoreExterior

end
