import Canon.Bordism.Higher.TangentialType
import Canon.Bordism.Higher.Spherophilic.Sanity
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Checks.TangentialTypes.Classification
import Canon.Lemmas.Checks.TangentialTypes.Replacement
import Canon.Models.DiagramSpectra.LoopPostcomp

/-!
# Tests of types of tangential structure

* A map `θ : X → BO(d)` gives a type whose bundle has the plane `θ x` as fibre at `x`; the
  identity of `BO(d)` gives the type that asks nothing, with every plane among its fibres.
* Over a paracompact Hausdorff space every type is that of a map to `BO(d)`, unique up to
  homotopy; over any space it becomes one on a weakly equivalent space.
* Every fibre has dimension `d`, so no type of rank `d` is one of rank `d + 1`.
* The spaces may be empty, or disconnected, and every bundle over every space is a type.
* The bundle matters: the planes of `ℝ³` form a type of surfaces that the sphere has in every
  component, framings are a type that it has not.
-/

namespace HigherBord

namespace TangentialTypeSanity

open Bundle Module CobordismProgram

/-- The type of a map to `BO(d)`. -/
noncomputable def ofMap {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) : TangentialType d where
  space := X
  bundle := { E := TangentialFibre θ }

/-- Framings: one point and the trivial bundle. -/
noncomputable def framing (d : ℕ) : TangentialType d where
  space := PUnit
  bundle := VectorBundleOfRank.trivial ℝ PUnit d

/-- The fibre of the type of a map at a point is the plane that the map gives. -/
theorem ofMap_fibre {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d)) (x : (ofMap θ).space) :
    Nonempty ((ofMap θ).bundle.E x ≃ₗ[ℝ] (θ x).1) :=
  ⟨LinearEquiv.refl ℝ _⟩

/-- In the type that asks nothing every plane is a fibre. -/
theorem exists_fibre_eq_plane {d : ℕ} (P : TopCat.infiniteGrassmannian d) :
    ∃ x : (ofMap (ContinuousMap.id (TopCat.infiniteGrassmannian d))).space,
      Nonempty ((ofMap (ContinuousMap.id (TopCat.infiniteGrassmannian d))).bundle.E x ≃ₗ[ℝ] P.1) :=
  ⟨P, ofMap_fibre (ContinuousMap.id (TopCat.infiniteGrassmannian d)) P⟩

/-- **Types are maps to `BO(d)`.** Over a paracompact Hausdorff space every type is that of a map to
`BO(d)`, which is unique up to homotopy. -/
theorem exists_isomorphic_ofMap {d : ℕ} (ξ : TangentialType d) [T2Space ξ.space]
    [ParacompactSpace ξ.space] : ∃ θ : C(ξ.space, TopCat.infiniteGrassmannian d),
      ξ.bundle.Isomorphic (ofMap θ).bundle ∧ ∀ θ' : C(ξ.space, TopCat.infiniteGrassmannian d),
        ξ.bundle.Isomorphic (ofMap θ').bundle → θ.Homotopic θ' :=
  Checks.TangentialTypes.exists_classifyingMap ξ.bundle

/-- Maps of a compact space to `BO(d)` give isomorphic types exactly when they are homotopic. -/
theorem isomorphic_ofMap_iff {d : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    (θ₀ θ₁ : C(X, TopCat.infiniteGrassmannian d)) :
    (ofMap θ₀).bundle.Isomorphic (ofMap θ₁).bundle ↔ θ₀.Homotopic θ₁ :=
  (Checks.TangentialTypes.homotopic_iff_isomorphic θ₀ θ₁).symm

/-- **Every type comes from a map to `BO(d)`, up to weak equivalence.** The type of a map to `BO(d)`
maps to it, isomorphically on the fibres, over a weak equivalence. -/
theorem exists_isWeakHomotopyEquiv {d : ℕ} (ξ : TangentialType d) : ∃ (Y : Type)
    (_ : TopologicalSpace Y) (θ : C(Y, TopCat.infiniteGrassmannian d)) (p : C(Y, ξ.space))
    (h : ∀ y : Y, TangentialFibre θ y ≃ₗ[ℝ] ξ.bundle.E (p y)), p.IsWeakHomotopyEquiv ∧
      Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) =>
        (⟨p v.proj, h v.proj v.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.bundle.E) := by
  obtain ⟨Y, _, θ, p, h, hp, hc⟩ := Checks.TangentialTypes.exists_replacement ξ.bundle
  refine ⟨Y, inferInstance, θ, p, h,
    DiagramSpectraModels.isWeakHomotopyEquiv_of_help fun n f F hf => ?_, hc⟩
  obtain ⟨L, hL, hL'⟩ := hp n F f hf
  refine ⟨L, hL, ?_⟩
  rw [show p.comp L = F from ContinuousMap.ext hL']
  exact .refl F

/-- Every fibre has dimension `d`. -/
theorem finrank_bundle : ∀ (d : ℕ) (ξ : TangentialType d) (x : ξ.space),
    finrank ℝ (ξ.bundle.E x) = d := fun d ξ x =>
  ((trivializationAt (EuclideanSpace ℝ (Fin d)) ξ.bundle.E x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt _ _ x)).finrank_eq.trans finrank_euclideanSpace_fin

/-- A fibre of a type of rank `d` is no space of dimension `d + 1`. -/
theorem not_linearEquiv_succ {d : ℕ} (ξ : TangentialType d) (x : ξ.space) :
    IsEmpty (ξ.bundle.E x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨fun e => by
    have h := e.finrank_eq
    rw [finrank_bundle, finrank_euclideanSpace_fin] at h
    omega⟩

/-- The space may be empty. -/
theorem exists_isEmpty_space : ∀ d : ℕ, ∃ ξ : TangentialType d, IsEmpty ξ.space := fun d =>
  ⟨{ space := Empty, bundle := VectorBundleOfRank.trivial ℝ Empty d },
    inferInstanceAs (IsEmpty Empty)⟩

/-- The space may be disconnected. -/
theorem exists_not_preconnected : ∀ d : ℕ, ∃ ξ : TangentialType d, ¬ PreconnectedSpace ξ.space :=
  fun d => ⟨{ space := Bool, bundle := VectorBundleOfRank.trivial ℝ Bool d }, fun h => by
    have := h.isPreconnected_univ.subsingleton (Set.mem_univ true) (Set.mem_univ false)
    exact Bool.noConfusion this⟩

/-- **Every bundle is a type.** Every bundle of rank `d`, over any space, is that of a type: a map
that is isomorphic on the fibres lies over a homeomorphism. -/
theorem exists_isHomeomorph : ∀ (d : ℕ) (X : Type) [TopologicalSpace X]
    (E : VectorBundleOfRank ℝ X d), ∃ (ξ : TangentialType d) (f : X → ξ.space)
      (h : ∀ x, E.E x ≃ₗ[ℝ] ξ.bundle.E (f x)), IsHomeomorph f ∧
        Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin d)) E.E =>
          (⟨f v.proj, h v.proj v.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) ξ.bundle.E) :=
  fun _ X _ E => ⟨⟨X, E⟩, id, fun _ => LinearEquiv.refl ℝ _, IsHomeomorph.id, continuous_id⟩

/-- Framings of surfaces are a type that the sphere has not. -/
theorem not_isSpherophilic_framing :
    ¬ IsSpherophilic (EuclideanSpace ℝ (Fin 2)) (framing 2).bundle.E :=
  SpherophilicSanity.not_isSpherophilic_framing

/-- Some type of surfaces with nonempty space is one that the sphere has in every component. -/
theorem exists_isSpherophilic : ∃ ξ : TangentialType 2, Nonempty ξ.space ∧
    IsSpherophilic (EuclideanSpace ℝ (Fin 2)) ξ.bundle.E :=
  ⟨{ space := RealGrassmannian 2 (EuclideanSpace ℝ (Fin 3)),
     bundle := { E := fun P => RealGrassmannian.Tautological 2 (EuclideanSpace ℝ (Fin 3)) P } },
    ⟨SpherophilicSanity.gaussPlane ⟨EuclideanSpace.single 0 1, by simp⟩⟩,
    SpherophilicSanity.isSpherophilic_tautological⟩

end TangentialTypeSanity

end HigherBord
