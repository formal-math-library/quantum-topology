/-
Bundles with an identification of their pull-back: automorphisms.
-/
import Canon.Lemmas.FiniteGauge.CompatiblePoints
import Canon.Lemmas.FiniteGauge.RelativeBundle
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# Automorphisms and gauge transformations that fix the path transport

The automorphisms of a bundle with an identification of its pull-back correspond to the gauge
transformations, `1` on the subspace, that fix its path transport.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace PrincipalBundleB

variable {ι : C(Y, X)} {Q : PrincipalBundleB Γ Y}

/-- An endomorphism of a bundle with an identification of its pull-back induces the identity
of the pull-back. -/
theorem pullbackFunctor_map_left_eq_id (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (φ : a ⟶ a) : (pullbackFunctor Γ ι).map φ.left = 𝟙 _ := by
  have : IsIso a.hom := isIso_hom a.hom
  exact (cancel_mono a.hom).1 ((CostructuredArrow.w φ).trans (Category.id_comp _).symm)

/-- An endomorphism of a bundle with an identification of its pull-back does not move the
points over the subspace: the group element by which it moves a chosen point is `1` there. -/
theorem gaugeDiff_mapPoints_left_eq_one (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (φ : a ⟶ a) (S : ∀ x, a.left.proj ⁻¹' {x}) {x : X} (hx : x ∈ Set.range ι) :
    a.left.gaugeDiff S (Hom.mapPoints φ.left S) x = 1 := by
  obtain ⟨y, rfl⟩ := hx
  have h : a.left.pullbackPoints ι (Hom.mapPoints φ.left S) = a.left.pullbackPoints ι S := by
    change Hom.mapPoints ((pullbackFunctor Γ ι).map φ.left) (a.left.pullbackPoints ι S) = _
    rw [pullbackFunctor_map_left_eq_id a φ]
    rfl
  rw [← gaugeDiff_pullbackPoints, h, gaugeDiff_self]

/-- The gauge transformation by which an endomorphism of a bundle with an identification of
its pull-back moves a choice of points fixes the path transport relative to these points. -/
theorem gauge_gaugeDiff_mapPoints_left (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (φ : a ⟶ a) (S : ∀ x, a.left.proj ⁻¹' {x}) :
    (a.left.toPathTransport S).gauge (a.left.gaugeDiff S (Hom.mapPoints φ.left S)) =
      a.left.toPathTransport S := by
  rw [← toPathTransport_eq_gauge, toPathTransport_mapPoints]

/-- The gauge transformation, `1` on the subspace and fixing the path transport, by which an
automorphism of a bundle with an identification of its pull-back moves a choice of points. -/
def costructuredArrowAutGauge (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (S : ∀ x, a.left.proj ⁻¹' {x}) (α : Aut a) :
    {k : X → Γ // (∀ x ∈ Set.range ι, k x = 1) ∧
      (a.left.toPathTransport S).gauge k = a.left.toPathTransport S} :=
  ⟨a.left.gaugeDiff S (Hom.mapPoints α.hom.left S),
    fun _ hx => gaugeDiff_mapPoints_left_eq_one a α.hom S hx,
    gauge_gaugeDiff_mapPoints_left a α.hom S⟩

/-- An automorphism of a bundle with an identification of its pull-back is determined by the
gauge transformation by which it moves a choice of points. -/
theorem costructuredArrowAutGauge_injective (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (S : ∀ x, a.left.proj ⁻¹' {x}) : Function.Injective (costructuredArrowAutGauge a S) := by
  intro α β h
  have hk : a.left.gaugeDiff S (Hom.mapPoints α.hom.left S) =
      a.left.gaugeDiff S (Hom.mapPoints β.hom.left S) := congrArg Subtype.val h
  have hpts : Hom.mapPoints α.hom.left S = Hom.mapPoints β.hom.left S := by
    funext x
    apply Subtype.ext
    rw [← a.left.op_gaugeDiff_smul S (Hom.mapPoints α.hom.left S) x,
      ← a.left.op_gaugeDiff_smul S (Hom.mapPoints β.hom.left S) x, hk]
  exact Iso.ext (CostructuredArrow.hom_ext _ _ (hom_ext_of_mapPoints_eq _ _ S hpts))

/-- Every gauge transformation that is `1` on the subspace and fixes the path transport is the
one by which some automorphism of the bundle with an identification moves the chosen points. -/
theorem costructuredArrowAutGauge_surjective [LocallyPathConnectedSpace X]
    (a : CostructuredArrow (pullbackFunctor Γ ι) Q) (S : ∀ x, a.left.proj ⁻¹' {x}) :
    Function.Surjective (costructuredArrowAutGauge a S) := by
  rintro ⟨k, hk1, hk⟩
  set S₁ : ∀ x, a.left.proj ⁻¹' {x} := fun x =>
    ⟨MulOpposite.op (k x) • (S x : a.left.TotalSpace),
      (a.left.isQuotientCoveringMap.map_smul _).trans (S x).2⟩ with hS₁
  have hτ : a.left.toPathTransport S = a.left.toPathTransport S₁ := by
    rw [hS₁, toPathTransport_smul, hk]
  obtain ⟨φ, hφ⟩ := exists_hom_mapPoints_eq S S₁ hτ
  have hpull : a.left.pullbackPoints ι S₁ = a.left.pullbackPoints ι S := by
    funext y
    apply Subtype.ext
    apply Subtype.ext
    change (y, MulOpposite.op (k (ι y)) • (S (ι y) : a.left.TotalSpace)) = (y, (S (ι y)).1)
    rw [hk1 (ι y) ⟨y, rfl⟩, MulOpposite.op_one, one_smul]
  have hw : (pullbackFunctor Γ ι).map φ ≫ a.hom = a.hom := by
    refine hom_ext_of_mapPoints_eq _ _ (a.left.pullbackPoints ι S) ?_
    change Hom.mapPoints a.hom (a.left.pullbackPoints ι (Hom.mapPoints φ S)) = _
    rw [hφ, hpull]
  have := CostructuredArrow.isGroupoid_of_isGroupoid (pullbackFunctor Γ ι) Q
  refine ⟨asIso (CostructuredArrow.homMk φ hw : a ⟶ a), Subtype.ext ?_⟩
  funext x
  change a.left.gaugeDiff S (Hom.mapPoints φ S) x = k x
  rw [hφ, gaugeDiff_eq_iff]

/-- The automorphisms of a bundle with an identification are as many as the gauge
transformations, `1` on the subspace, which fix its path transport. -/
theorem card_aut_costructuredArrow [LocallyPathConnectedSpace X]
    (a : CostructuredArrow (pullbackFunctor Γ ι) Q) (S : ∀ x, a.left.proj ⁻¹' {x}) :
    Nat.card (Aut a) = Nat.card {k : X → Γ // (∀ x ∈ Set.range ι, k x = 1) ∧
      (a.left.toPathTransport S).gauge k = a.left.toPathTransport S} :=
  Nat.card_congr (Equiv.ofBijective (costructuredArrowAutGauge a S)
    ⟨costructuredArrowAutGauge_injective a S, costructuredArrowAutGauge_surjective a S⟩)

end PrincipalBundleB

end FiniteGauge
