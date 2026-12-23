/-
The relative first Pontryagin class of a p₁-structure does not depend on the collapsed bundle.
-/
import Canon.Lemmas.Bordism.P1.RelativeNumber
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexifiedMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FundamentalValue
import Canon.Lemmas.RelativeCohomology.ForgetPoint

/-!
# Uniqueness of the relative first Pontryagin class of a p₁-structure

The complex bundle over `W/M` to which the complexified tangent bundle of `W` descends is determined
by the p₁-structure on `M` up to isomorphism, and its second Chern class comes from exactly one
class relative to the base point.  So there is at most one relative first Pontryagin class.

## Main results

* `BordismB.CollapsedComplexTangentBundle.bundleMap`: the map `TW ⊗ ℂ → E`, as a map of bundles.
* `BordismB.CollapsedComplexTangentBundle.exists_iso`: uniqueness of the bundle.
* `BordismB.CollapsedComplexTangentBundle.existsUnique_relativeClass`: the relative class of one
  bundle.
* `BordismB.exists_isRelativeP1Class`: if there is a collapsed bundle, there are exactly one
  relative first Pontryagin class and number.
-/

open AlgebraicTopology Bundle KTheory Manifold
open ComparisonTheorems.FramingNumber
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

namespace ComparisonTheorems.FramingNumber

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : X → Type} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {E E' : Collapse X A → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace G E)] [FiberBundle G E]
  [VectorBundle ℂ G E] [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace G E')] [FiberBundle G E']
  [VectorBundle ℂ G E']

/-- A family of complex linear maps between the fibres of two bundles over the collapsed space is
continuous when its composition with a map onto the first from the complexification of a bundle over
the space is, on the vectors `v ⊗ 1`. -/
theorem continuous_collapse_complexified
    (φ : ∀ x, Complexified (V x) ≃ₗ[ℂ] E (collapseIncl A x))
    (hφ : Continuous fun p : TotalSpace F V =>
      TotalSpace.mk' G (collapseIncl A p.proj) (φ p.proj (realVector p.2)))
    (h : ∀ b, E b →ₗ[ℂ] E' b)
    (hh : Continuous fun p : TotalSpace F V =>
      TotalSpace.mk' G (collapseIncl A p.proj) (h _ (φ p.proj (realVector p.2)))) :
    Continuous fun p : TotalSpace G E => TotalSpace.mk' G p.proj (h p.proj p.2) :=
  continuous_collapse_total φ (continuous_complexified_total (fun x => (φ x).toLinearMap) hφ) h
    (continuous_complexified_total (fun x => (h _).comp (φ x).toLinearMap) hh)

end ComparisonTheorems.FramingNumber

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : Bounding (𝓡 3) M o}
  {α : P1Lift o 0}

namespace CollapsedComplexTangentBundle

variable (X : CollapsedComplexTangentBundle W α)

/-- The map from the complexified tangent bundle to the collapsed bundle. -/
def bundleMap : BundleMap ℂ (Complexified BoundingModel)
    (fun x : W.carrier => Complexified (TangentSpace boundingCorners x))
    (EuclideanSpace ℂ (Fin 4)) X.E where
  baseMap := collapse W
  fiberEquiv := X.fiberEquiv
  continuous_toFun := by
    have (x : W.carrier) : ContinuousSMul ℝ (TangentSpace boundingCorners x) :=
      continuousSMul_fibre BoundingModel (TangentSpace boundingCorners) x
    exact continuous_complexified_total (F := BoundingModel) (g := collapse W)
      (E := (TangentSpace boundingCorners : W.carrier → Type))
      (fun x => (X.fiberEquiv x).toLinearMap) X.continuous_fiberEquiv

/-- The isomorphism of a complexified tangent space onto the fibre over a given point of the
collapsed space. -/
def fiberAt {x : W.carrier} {b : CollapsedSpace W} (h : collapse W x = b) :
    Complexified (TangentSpace boundingCorners x) ≃ₗ[ℂ] X.E b :=
  h ▸ X.fiberEquiv x

/-- The isomorphism onto the fibre over a given point, in the total space. -/
theorem mk_fiberAt {x : W.carrier} {b : CollapsedSpace W} (h : collapse W x = b)
    (v : Complexified (TangentSpace boundingCorners x)) :
    TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) b (X.fiberAt h v) =
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapse W x) (X.fiberEquiv x v) := by
  subst h
  rfl

/-- The images in the fibre over the base point of the vectors tangent to the manifold at a boundary
point. -/
theorem fiberAt_realVector_collar (p : M)
    (h : collapse W (W.collar (halfLineMk 0, p)) = collapsePoint _)
    (w : TangentSpace boundingCorners (W.collar (halfLineMk 0, p))) :
    X.fiberAt h (realVector w) = X.framePoint (collarValue W α (halfLineMk 0, p) w) :=
  TotalSpace.mk_inj.1 ((X.mk_fiberAt h _).trans (X.fiberEquiv_collar p w))

/-- Two complex linear maps of the complexified tangent space that agree on the tangent vectors are
equal. -/
theorem hom_ext_tangent {x : W.carrier} {U : Type*} [AddCommMonoid U] [Module ℂ U]
    {f g : Complexified (TangentSpace boundingCorners x) →ₗ[ℂ] U}
    (h : ∀ v, f (realVector v) = g (realVector v)) : f = g :=
  have := continuousSMul_fibre BoundingModel (TangentSpace boundingCorners) x
  complexified_hom_ext ((trivializationAt BoundingModel
    (TangentSpace boundingCorners : W.carrier → Type) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x)) h

/-- Uniqueness of the collapsed bundle on the fibres. -/
theorem exists_fiber_equiv (Y : CollapsedComplexTangentBundle W α) (b : CollapsedSpace W) :
    ∃ h : X.E b ≃ₗ[ℂ] Y.E b,
      ∀ (x : W.carrier) (hx : collapse W x = b) (v : Complexified (TangentSpace boundingCorners x)),
        h (X.fiberAt hx v) = Y.fiberAt hx v := by
  by_cases hb : b = collapsePoint _
  · subst hb
    refine ⟨X.framePoint.symm.trans Y.framePoint, fun x hx v => ?_⟩
    obtain ⟨p, rfl⟩ := exists_collar_zero (collapseIncl_eq_point_iff.1 hx)
    refine LinearMap.congr_fun (hom_ext_tangent
      (f := (X.framePoint.symm.trans Y.framePoint).toLinearMap.comp (X.fiberAt hx).toLinearMap)
      (g := (Y.fiberAt hx).toLinearMap) fun w => ?_) v
    change Y.framePoint (X.framePoint.symm (X.fiberAt hx (realVector w))) = Y.fiberAt hx _
    rw [X.fiberAt_realVector_collar, Y.fiberAt_realVector_collar, LinearEquiv.symm_apply_apply]
  · obtain ⟨x, rfl⟩ : ∃ x, collapse W x = b :=
      collapse_cases (motive := fun b => b ≠ collapsePoint _ → ∃ x, collapse W x = b)
        (fun x _ => ⟨x, rfl⟩) (fun h => (h rfl).elim) b hb
    refine ⟨(X.fiberEquiv x).symm.trans (Y.fiberEquiv x), fun y hy v => ?_⟩
    obtain rfl : y = x := (collapseIncl_eq_iff.1 hy).resolve_right
      fun h => hb (collapseIncl_of_mem h.2)
    exact congrArg (Y.fiberEquiv y) ((X.fiberEquiv y).symm_apply_apply v)

/-- **Uniqueness of the collapsed bundle.**  Any two complex bundles to which the complexified
tangent bundle descends by the same p₁-structure are isomorphic by an isomorphism that respects the
maps from the complexified tangent bundle. -/
theorem exists_iso (Y : CollapsedComplexTangentBundle W α) :
    ∃ h : ∀ b, X.E b ≃ₗ[ℂ] Y.E b,
      (Continuous fun p : TotalSpace (EuclideanSpace ℂ (Fin 4)) X.E =>
        TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) p.proj (h p.proj p.2)) ∧
      ∀ (x : W.carrier) (v : Complexified (TangentSpace boundingCorners x)),
        h _ (X.fiberEquiv x v) = Y.fiberEquiv x v := by
  choose h h' using X.exists_fiber_equiv Y
  have hX : ∀ (x : W.carrier) (v : Complexified (TangentSpace boundingCorners x)),
      h _ (X.fiberEquiv x v) = Y.fiberEquiv x v := fun x => h' _ x rfl
  refine ⟨h, ?_, hX⟩
  have (x : W.carrier) : ContinuousSMul ℝ (TangentSpace boundingCorners x) :=
    continuousSMul_fibre BoundingModel (TangentSpace boundingCorners) x
  refine continuous_collapse_complexified (F := BoundingModel)
    (V := (TangentSpace boundingCorners : W.carrier → Type)) X.fiberEquiv X.continuous_fiberEquiv
    (fun b => (h b).toLinearMap) (Y.continuous_fiberEquiv.congr fun p => ?_)
  exact congrArg (TotalSpace.mk' _ _) (hX p.proj (realVector p.2)).symm

/-- **The second Chern class of the collapsed bundle comes from exactly one class relative to the
base point.** -/
theorem existsUnique_relativeClass :
    ∃! e : relativeCohomology ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4,
      IsChernClass (EuclideanSpace ℂ (Fin 4)) X.E 2
        (-relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e) := by
  have : Nonempty (CollapsedSpace W) := ⟨collapsePoint _⟩
  obtain ⟨c, hc⟩ : ∃ c : singularCohomologyB ℤ (CollapsedSpace W) ℤ 4,
      IsChernClass (EuclideanSpace ℂ (Fin 4)) X.E 2 c :=
    (existsUnique_isChernClass (F := EuclideanSpace ℂ (Fin 4)) (V := X.E) .of_compactSpace 2).exists
  have h := relativeCohomology.forget_singleton_bijective ℤ ℤ
    (collapsePoint (boundingCorners.boundary W.carrier)) 2
  obtain ⟨e, he⟩ := h.2 (-c)
  obtain rfl : c = -relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e := by
    rw [he, neg_neg]
  refine ⟨e, hc, fun e' he' => h.1 ?_⟩
  have h₁ := IsChernClass.unique he' hc
  exact neg_injective h₁

variable {X} in
/-- **The relative class does not depend on the bundle** to which the complexified tangent bundle
descends. -/
theorem relativeClass_unique {Y : CollapsedComplexTangentBundle W α}
    {e e' : relativeCohomology ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4}
    (h : IsChernClass (EuclideanSpace ℂ (Fin 4)) X.E 2
      (-relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e))
    (h' : IsChernClass (EuclideanSpace ℂ (Fin 4)) Y.E 2
      (-relativeCohomology.forget ℤ (CollapsedSpace W) ℤ {collapsePoint _} 4 e')) : e = e' := by
  obtain ⟨φ, hφ, -⟩ := X.exists_iso Y
  let Φ : BundleMap ℂ (EuclideanSpace ℂ (Fin 4)) X.E (EuclideanSpace ℂ (Fin 4)) Y.E :=
    { baseMap := id, fiberEquiv := φ, continuous_toFun := hφ }
  refine (relativeCohomology.forget_singleton_bijective ℤ ℤ _ 2).1 (neg_injective
    ((IsChernClass.eq_map Φ rfl h h').trans ?_))
  exact LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 4) _

end CollapsedComplexTangentBundle

/-- **If the complexified tangent bundle descends, there are exactly one relative first Pontryagin
class and exactly one relative first Pontryagin number.** -/
theorem exists_isRelativeP1Class (X : CollapsedComplexTangentBundle W α) :
    ∃ c n, (∀ c', IsRelativeP1Class W α c' ↔ c' = c) ∧
      ∀ n', IsRelativeP1Number W α n' ↔ n' = n := by
  obtain ⟨e, he, -⟩ := X.existsUnique_relativeClass
  obtain ⟨z, hz⟩ : ∃ z : singularChain W.carrier 4, IsFundamentalCycle W.orientation z := by
    obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
    revert z
    rw [finrank_euclideanSpace_fin]
    exact fun z hz => ⟨z, hz⟩
  set c := relativeCohomology.map ℤ ℤ 4 (collapse W)
    (fun _ hx => KTheory.collapseIncl_of_mem hx) e with hc
  have hclass : ∀ c', IsRelativeP1Class W α c' ↔ c' = c := fun c' =>
    ⟨fun ⟨Y, e', he', h⟩ => by
      rw [← h, CollapsedComplexTangentBundle.relativeClass_unique he' he],
    fun h => ⟨X, e, he, h.symm⟩⟩
  exact ⟨c, relativeCohomology.evalChain ℤ ℤ z hz.2.1 c, hclass, fun n' =>
    ⟨fun ⟨c', z', hz', hc', h⟩ => by
      rw [← h, (hclass c').1 hc']
      exact evalChain_eq_of_isFundamentalCycle W hz' hz c,
    fun h => ⟨c, z, hz, (hclass c).2 rfl, h.symm⟩⟩⟩

end BordismB
