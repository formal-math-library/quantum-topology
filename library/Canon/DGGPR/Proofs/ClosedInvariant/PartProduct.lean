import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.Lemmas.DGGPR.PartMaps

/-!
# Products over the components of closed cobordisms

An invariant of connected closed decorated cobordisms extends to all closed ones: a power of a
scalar `δ` with the weight as exponent times the product of the values of the components.

## Main results

* `DGGPR.ClosedInvariant.exists_partProduct`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB Set TopologicalSpace
open Function hiding Injective

noncomputable section

universe w v u

namespace DGGPR

namespace ClosedInvariant

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RigidCategory K] {k : Type w} [Field k]
  (R : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K) DecoratedSurface.empty →
    k → Prop)
  {X M N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K) DecoratedSurface.empty}
  {j : M.toBordismB.carrier → X.toBordismB.carrier}

/-- The chosen value of the part of `X` with the points `U`. -/
def valueAt (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
    DecoratedSurface.empty) (U : Set X.toBordismB.carrier) : k :=
  Classical.epsilon fun z => ∃ P i, X.IsPart P i ∧ range i = U ∧ R P z

variable {R}

/-- The values of a part are those of the same part of the whole. -/
theorem valueAt_image (h : X.IsPart M j) (U : Set M.toBordismB.carrier) :
    valueAt R X (j '' U) = valueAt R M U := by
  refine congrArg Classical.epsilon (funext fun z => propext ⟨?_, ?_⟩)
  · rintro ⟨P, i, hi, hr, hz⟩
    choose i' hi' using fun x => (hr.le.trans (image_subset_range j U)) (mem_range_self x)
    obtain rfl : j ∘ i' = i := funext hi'
    exact ⟨P, i', h.of_comp hi, image_injective.2 h.injective (by rw [← range_comp, hr]), hz⟩
  · rintro ⟨P, i, hi, rfl, hz⟩
    exact ⟨P, j ∘ i, h.comp hi, range_comp _ _, hz⟩

/-- The image of a component in a part is a component. -/
theorem image_connectedComponent (h : X.IsPart M j) (x : M.toBordismB.carrier) :
    j '' connectedComponent x = connectedComponent (j x) := by
  have hj := h.isLocalDiffeomorph.contMDiff.continuous
  have ho := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hr : connectedComponent (j x) ⊆ range j :=
    IsClopen.connectedComponent_subset ⟨(isCompact_range hj).isClosed, ho.isOpen_range⟩
      (mem_range_self x)
  refine (hj.image_connectedComponent_subset x).antisymm fun y hy => ?_
  obtain ⟨y, rfl⟩ := hr hy
  exact mem_image_of_mem j ((isPreconnected_connectedComponent.preimage_of_isOpenMap h.injective ho
    hr).subset_connectedComponent mem_connectedComponent hy)

/-- The product of the values of the components. -/
theorem finprod_valueAt_image (h : X.IsPart M j) :
    ∏ᶠ U ∈ connectedComponent '' range j, valueAt R X U =
      ∏ᶠ U ∈ range connectedComponent, valueAt R M U := by
  rw [← image_univ, image_image]
  simp only [← image_connectedComponent h]
  rw [← image_image (image j), image_univ,
    finprod_mem_image (image_injective.2 h.injective).injOn]
  exact finprod_mem_congr rfl fun U _ => valueAt_image h U

/-- **An invariant of connected closed cobordisms extends to all closed ones**: weights give powers
of `δ` and disjoint unions products. -/
theorem exists_partProduct {S : DecoratedSurface K} (hS : S = DecoratedSurface.empty) {δ : k}
    (hδ : δ ≠ 0) {R : DecoratedCobordism S S → k → Prop}
    (hR : ∀ (X X' : DecoratedCobordism S S)
      (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier),
      ConnectedSpace X'.toBordismB.carrier → X.toBordismB.orientation.Preserves
        X'.toBordismB.orientation ψ → X.graph.figure.map ψ = X'.graph.figure →
      ∀ z z', R X z → R X' z' → z = z') :
    ∃ Z : DecoratedCobordism S S → k,
      (∀ X, IsEmpty X.toBordismB.carrier → Z X = δ ^ X.weight) ∧
      (∀ X z, ConnectedSpace X.toBordismB.carrier → R X z → Z X = δ ^ X.weight * z) ∧
      (∀ M N X, M.IsGluing N X → Z X = Z M * Z N) ∧
      ∀ X X', X.IsDiffeomorphic X' → Z X = Z X' := by
  subst hS
  have hdiffeo : ∀ {X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
      DecoratedSurface.empty}
      (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier),
      X.toBordismB.orientation.Preserves X'.toBordismB.orientation ψ →
      X.graph.figure.map ψ = X'.graph.figure → X'.IsPart X ψ := fun ψ ho hf =>
    ⟨ψ.isLocalDiffeomorph, ψ.injective, ho, by
      rw [← hf, show range ψ = univ from ψ.surjective.range_eq, BordismFigure.part_univ]⟩
  refine ⟨fun X => δ ^ X.weight * ∏ᶠ U ∈ range connectedComponent, valueAt R X U,
    fun X h => ?_, fun X z h hz => ?_, fun M N X h => ?_, fun X X' h => ?_⟩
  · simp [range_eq_empty]
  · have hr : range (connectedComponent (α := X.toBordismB.carrier)) = {univ} := by
      simp [PreconnectedSpace.connectedComponent_eq_univ]
    have hid : X.IsPart X id := by
      exact hdiffeo (Diffeomorph.refl _ _ _) X.toBordismB.orientation.preservesAt_id
        (BordismFigure.map_id_eq _)
    obtain ⟨P, i, hi, hr', hz'⟩ := Classical.epsilon_spec
      (p := fun z => ∃ P i, X.IsPart P i ∧ range i = univ ∧ R P z) ⟨z, X, id, hid, range_id, hz⟩
    simp only [hr, finprod_mem_singleton]
    refine congrArg _ (hR P X (hi.isLocalDiffeomorph.diffeomorphOfBijective
      ⟨hi.injective, range_eq_univ.1 hr'⟩) h hi.preserves ?_ _ _ hz' hz)
    exact hi.figure.symm.trans (by rw [hr', BordismFigure.part_univ])
  · obtain ⟨j₁, j₂, h₁, h₂, hc, hw⟩ := h.exists_isPart
    have hfin : ∀ Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
        DecoratedSurface.empty, (range (connectedComponent (α := Y.toBordismB.carrier))).Finite :=
      fun Y => by
        have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1))
          Y.toBordismB.carrier
        have := Canon.finite_connectedComponents Y.toBordismB.carrier
        refine (finite_range fun c : ConnectedComponents Y.toBordismB.carrier =>
          ConnectedComponents.mk ⁻¹' {c}).subset ?_
        rintro _ ⟨y, rfl⟩
        exact ⟨y, connectedComponents_preimage_singleton⟩
    have hdisj : Disjoint (connectedComponent '' range j₁) (connectedComponent '' range j₂) := by
      rw [disjoint_left]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, e⟩
      have hb : j₂ b ∈ connectedComponent (j₁ a) := e ▸ mem_connectedComponent
      rw [← image_connectedComponent h₁] at hb
      exact hc.subset (mem_range_self b) (image_subset_range _ _ hb)
    dsimp only
    rw [← image_univ (f := connectedComponent (α := X.toBordismB.carrier)),
      ← union_compl_self (range j₁), ← hc, image_union,
      finprod_mem_union hdisj ((hfin X).subset (image_subset_range _ _))
        ((hfin X).subset (image_subset_range _ _)), finprod_valueAt_image h₁,
      finprod_valueAt_image h₂, hw, zpow_add₀ hδ, mul_mul_mul_comm]
  · obtain ⟨ψ, hψ, hfig, hw⟩ := h
    have h := finprod_valueAt_image (R := R) (hdiffeo ψ hψ.1 hfig)
    rw [show range ψ = univ from ψ.surjective.range_eq, image_univ] at h
    simp only [hw, h]

end ClosedInvariant

end DGGPR

end
