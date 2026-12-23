import Canon.Lemmas.DGGPR.ConnectedValue
import Canon.Lemmas.DGGPR.PartMaps

/-!
# Multiplicative invariants of closed decorated cobordisms

An invariant of connected closed decorated cobordisms extends to all closed ones: the value is a
factor for the weight times the product of the values of the components.

## Main results

* `DGGPR.DecoratedCobordism.IsPart.exists_diffeomorph_of_range_eq`: two parts with the same points
  are diffeomorphic.
* `DGGPR.DecoratedCobordism.exists_multiplicative`: the extension, multiplicative under disjoint
  unions.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB Set

universe w v u

namespace DGGPR.DecoratedCobordism

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RigidCategory K]
  {X P Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K) DecoratedSurface.empty}
  {j : P.toBordismB.carrier → X.toBordismB.carrier}
  {q : Q.toBordismB.carrier → X.toBordismB.carrier}

/-- Two parts of a closed cobordism with the same points are diffeomorphic, with their graphs. -/
theorem IsPart.exists_diffeomorph_of_range_eq (h : X.IsPart P j) (h' : X.IsPart Q q)
    (hr : range j = range q) :
    ∃ ψ : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.toBordismB.carrier,
      P.toBordismB.orientation.Preserves Q.toBordismB.orientation ψ ∧
        P.graph.figure.map ψ = Q.graph.figure := by
  choose i hi using fun x => hr.subset (mem_range_self x)
  obtain rfl : q ∘ i = j := funext hi
  refine (h'.of_comp h).exists_diffeomorph (eq_univ_of_forall fun y => ?_)
  obtain ⟨x, hx⟩ := hr.superset (mem_range_self y)
  exact ⟨x, h'.injective hx⟩

/-- A part carries the component of a point onto the component of its image. -/
theorem IsPart.image_connectedComponent (h : X.IsPart P j) (a : P.toBordismB.carrier) :
    j '' connectedComponent a = connectedComponent (j a) := by
  have hj := h.isLocalDiffeomorph.contMDiff.continuous
  have ho := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hr : connectedComponent (j a) ⊆ range j :=
    IsClopen.connectedComponent_subset ⟨(isCompact_range hj).isClosed, ho.isOpen_range⟩
      (mem_range_self a)
  refine (hj.image_connectedComponent_subset a).antisymm fun x hx => ?_
  obtain ⟨b, rfl⟩ := hr hx
  exact mem_image_of_mem j ((isPreconnected_connectedComponent.preimage_of_isOpenMap h.injective ho
    hr).subset_connectedComponent mem_connectedComponent hx)

/-- Different components of a part lie in different components of the whole. -/
theorem IsPart.injective_connectedComponentsMap (h : X.IsPart P j) :
    Function.Injective h.isLocalDiffeomorph.contMDiff.continuous.connectedComponentsMap := by
  intro c d hcd
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
  have h1 := ConnectedComponents.coe_eq_coe.1 hcd
  rw [← h.image_connectedComponent, ← h.image_connectedComponent] at h1
  exact ConnectedComponents.coe_eq_coe.2 (h.injective.image_injective h1)

variable (X) in
/-- Every component of a closed cobordism occurs as a part. -/
theorem exists_isPart_component (c : ConnectedComponents X.toBordismB.carrier) :
    ∃ (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K) DecoratedSurface.empty)
      (j : P.toBordismB.carrier → X.toBordismB.carrier),
      X.IsPart P j ∧ range j = ConnectedComponents.mk ⁻¹' {c} := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  obtain ⟨P, j, h, hr, -⟩ := X.exists_isPart
    ⟨_, (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
    ((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe) 0
  exact ⟨P, j, h, hr⟩

/-- **Invariants of connected closed cobordisms extend to all closed ones.** For an invariant `f`
and a factor `a` there is a function `τ` that is multiplicative under composites of closed
cobordisms, has the value `a ^ n` on the cobordism without points of weight `n` and `a ^ n * f X` on
every connected cobordism `X` of weight `n`. -/
theorem exists_multiplicative {k : Type w} [CommGroupWithZero k]
    (f : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
      DecoratedSurface.empty → k) {a : k} (ha : a ≠ 0)
    (hf : ∀ (P Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
        DecoratedSurface.empty)
      (ψ : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.toBordismB.carrier),
      P.toBordismB.orientation.Preserves Q.toBordismB.orientation ψ →
        P.graph.figure.map ψ = Q.graph.figure → f P = f Q) :
    ∃ τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
        DecoratedSurface.empty → k,
      (∀ M N X, M.IsGluing N X → τ X = τ N * τ M) ∧
      (∀ X, IsEmpty X.toBordismB.carrier → τ X = a ^ X.weight) ∧
      ∀ X, ConnectedSpace X.toBordismB.carrier → τ X = a ^ X.weight * f X := by
  choose P j hP hr using exists_isPart_component (K := K)
  have hfin (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
      DecoratedSurface.empty) : Finite (ConnectedComponents X.toBordismB.carrier) := by
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
    infer_instance
  -- the components of a part have the values that they have in the whole
  have key {X M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
      DecoratedSurface.empty} {i : M.toBordismB.carrier → X.toBordismB.carrier} (hi : X.IsPart M i)
      (c : ConnectedComponents M.toBordismB.carrier) : f (P M c) =
        f (P X (hi.isLocalDiffeomorph.contMDiff.continuous.connectedComponentsMap c)) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨ψ, h1, h2⟩ := (hi.comp (hP M x)).exists_diffeomorph_of_range_eq (hP X _) (by
      rw [range_comp, hr, hr, connectedComponents_preimage_singleton, hi.image_connectedComponent]
      exact connectedComponents_preimage_singleton.symm)
    exact hf _ _ ψ h1 h2
  refine ⟨fun X => a ^ X.weight * ∏ᶠ c, f (P X c), fun M N X h => ?_, fun X hX => ?_,
    fun X hX => ?_⟩ <;> beta_reduce
  · obtain ⟨j₁, j₂, h₁, h₂, hc, hw⟩ := h.exists_isPart
    set m₁ := h₁.isLocalDiffeomorph.contMDiff.continuous.connectedComponentsMap
    set m₂ := h₂.isLocalDiffeomorph.contMDiff.continuous.connectedComponentsMap
    have hb : Function.Bijective (Sum.elim m₁ m₂) := by
      refine ⟨Function.Injective.sumElim h₁.injective_connectedComponentsMap
        h₂.injective_connectedComponentsMap fun c d hcd => ?_, fun c => ?_⟩
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
        have h3 := ConnectedComponents.coe_eq_coe'.1 hcd.symm
        rw [← h₁.image_connectedComponent] at h3
        obtain ⟨z, -, hz⟩ := h3
        exact hc.subset (mem_range_self y) ⟨z, hz⟩
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        by_cases hx : x ∈ range j₁
        · obtain ⟨y, rfl⟩ := hx
          exact ⟨.inl y, rfl⟩
        · obtain ⟨y, rfl⟩ := hc.superset hx
          exact ⟨.inr y, rfl⟩
    have := Fintype.ofFinite (ConnectedComponents M.toBordismB.carrier)
    have := Fintype.ofFinite (ConnectedComponents N.toBordismB.carrier)
    have h4 : ∏ᶠ c, f (P X c) = (∏ᶠ c, f (P M c)) * ∏ᶠ c, f (P N c) := by
      rw [← finprod_eq_of_bijective (f := Sum.elim (fun c => f (P M c)) fun c => f (P N c))
        (g := fun c => f (P X c)) _ hb (by rintro (c | c); exacts [key h₁ c, key h₂ c]),
        finprod_eq_prod_of_fintype, Fintype.prod_sum_type, finprod_eq_prod_of_fintype,
        finprod_eq_prod_of_fintype]
      rfl
    rw [h4, hw, zpow_add₀ ha]
    ac_rfl
  · have : IsEmpty (ConnectedComponents X.toBordismB.carrier) :=
      ⟨fun c => hX.false (ConnectedComponents.surjective_coe c).choose⟩
    rw [finprod_of_isEmpty, mul_one]
  · let c : ConnectedComponents X.toBordismB.carrier := .mk (Classical.arbitrary _)
    have : Unique (ConnectedComponents X.toBordismB.carrier) :=
      ⟨⟨c⟩, fun _ => Subsingleton.elim _ _⟩
    have hX' : X.IsPart X id :=
      ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph, Function.injective_id,
        X.toBordismB.orientation.preservesAt_id, by
          rw [range_id, BordismFigure.part_univ, BordismFigure.map_id_eq]⟩
    obtain ⟨ψ, h1, h2⟩ := (hP X default).exists_diffeomorph_of_range_eq hX' (by
      rw [hr, range_id]
      exact eq_univ_of_forall fun _ => Subsingleton.elim _ _)
    rw [finprod_unique, hf _ _ ψ h1 h2]

end DGGPR.DecoratedCobordism
