/-
Tests of images of diagrams and tautological maps.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.FloerAnalysis.Naturality.Based.Sanity
import Canon.FloerAnalysis.Naturality.LevelMap.Sanity
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.Naturality.System.SphereTurn
import Canon.Lemmas.FloerTheory.ReflectedTorus
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.FloerAnalysis.Naturality.TransportIso
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Tactic

/-!
# Tests for `FloerAnalysis.IsImageDiagram`, `IsTransport` and `IsTautologicalMap`

* The standard diagram of the three-sphere is its own image under the identity and images
  compose; the identification of the surfaces is unique, and the circles of each kind and the
  basepoint go along, as do the genus and the upper handlebody once the lower one does.
* A diagram with another basepoint, the same diagram under a shear that moves the lower circle
  and the diagram under the exchange of the handlebodies, which may fix the surface, are not
  images.
* The identity carries a tuple to itself alone; a matching of a generator with itself gives the
  identity on every complex.
* Transport by the identity fixes the data on the times between zero and one; the tautological map
  of the identity is the identity and nothing else, and there is none between different structures.
* A diagram pushed along any based diffeomorphism is an image with the same path as transport; for
  a rotation of the sphere it differs from the diagram.
* A transport is by a biholomorphic map: a reflection of the sphere carries the standard diagram to
  itself and transports no path.  The half turn has a tautological map between different vertices
  that is not zero.
* On an image the generators of a structure are carried bijectively to those of the pushed
  structure, with their gradings; the tautological map to an image exists, is bijective, composes
  functorially and is the identity for an isotopy that fixes the generators.
-/

namespace FloerAnalysis.DiagramImageSanity

open scoped Manifold ContDiff Polynomial
open HeegaardFloer BasedThreeManifold

/-! ### Images -/

section Image

variable {X X' X'' : BasedThreeManifold}

/-- The surface of a diagram is the standard surface of its genus. -/
theorem isOfType_surface (D : AnalyticDiagram X.orientation) :
    Surface.IsOfType D.Surface D.genus 0 0 :=
  have ⟨e⟩ := D.isDiagram.isPointed.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  Surface.isOfType_of_homeomorph_standard
    ((D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr D.isDiagram.complexStructure.range_eq)).trans e)

/-- The upper handlebody is the surface with all that lies outside the lower handlebody. -/
theorem upperBody_eq (D : AnalyticDiagram X.orientation) :
    D.upperBody = D.lowerBodyᶜ ∪ Set.range D.inclusion := by
  rw [D.isDiagram.complexStructure.range_eq]
  have h := D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ
  ext x
  have := h.ge (Set.mem_univ x)
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff] at this ⊢
  tauto

/-- A diagram is its own image under the identity. -/
theorem isImageDiagram_id (D : AnalyticDiagram X.orientation) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D (Homeomorph.refl D.Surface) :=
  ⟨rfl, Set.image_id _, Set.image_id _, rfl, by simp only [Diffeomorph.coe_refl, Set.image_id],
    by simp only [Diffeomorph.coe_refl, Set.image_id], rfl⟩

/-- Example: the standard diagram of the three-sphere, with any chosen point. -/
theorem exists_isImageDiagram_sphere (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D : AnalyticDiagram (sphere3 w).orientation) (h : D.Surface ≃ₜ D.Surface),
      IsImageDiagram (Diffeomorph.refl (𝓡 3) (sphere3 w).carrier ∞) D D h := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨AnalyticDiagramSanity.cliffordDiagram hι, _, isImageDiagram_id (X := sphere3 w) _⟩

/-- The basepoint in the manifold goes to the basepoint. -/
theorem map_inclusion_basepoint {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {D : AnalyticDiagram X.orientation}
    {D' : AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram d D D' h) :
    d (D.inclusion D.basepoint) = D'.inclusion D'.basepoint := by
  rw [← hh.2.2.2.2.2.2]
  exact (congrFun hh.2.2.2.1 D.basepoint).symm

/-- The genus and the upper handlebody go along with the surface and the lower handlebody. -/
theorem isImageDiagram_iff_lowerBody {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
    {D : AnalyticDiagram X.orientation} {D' : AnalyticDiagram X'.orientation}
    {h : D.Surface ≃ₜ D'.Surface} : IsImageDiagram d D D' h ↔
      d '' D.lowerBody = D'.lowerBody ∧ D'.inclusion ∘ h = d ∘ D.inclusion ∧
        (Set.range fun i => d '' Set.range (D.inclusion ∘ D.lower i)) =
          (Set.range fun i => Set.range (D'.inclusion ∘ D'.lower i)) ∧
        (Set.range fun i => d '' Set.range (D.inclusion ∘ D.upper i)) =
          (Set.range fun i => Set.range (D'.inclusion ∘ D'.upper i)) ∧
        h D.basepoint = D'.basepoint := by
  refine ⟨fun ⟨_, h₁, _, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨?_, h₁, ?_, h₂, h₃⟩⟩
  · exact (isOfType_surface D').genus_unique ((isOfType_surface D).of_homeomorph h)
  · have e : d '' D.lowerBodyᶜ = (d '' D.lowerBody)ᶜ := Set.image_compl_eq d.bijective
    rw [upperBody_eq D, upperBody_eq D', Set.image_union, e, h₁, ← Set.range_comp, ← h₂,
      h.surjective.range_comp]

/-- The identification of the surfaces is determined by the map. -/
theorem image_unique {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {D : AnalyticDiagram X.orientation}
    {D' : AnalyticDiagram X'.orientation} {h h' : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram d D D' h) (hh' : IsImageDiagram d D D' h') : h = h' :=
  Homeomorph.ext fun p => D'.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hh.2.2.2.1 p).trans (congrFun hh'.2.2.2.1 p).symm)

/-- The identification of the surfaces carries lower circles to lower circles. -/
theorem lower_mapsTo {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {D : AnalyticDiagram X.orientation}
    {D' : AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram d D D' h) (i : Fin (D.genus + 1 - 1)) (p : Circle) :
    ∃ j, h (D.lower i p) ∈ Set.range (D'.lower j) := by
  obtain ⟨j, hj⟩ := hh.2.2.2.2.1.subset ⟨i, rfl⟩
  obtain ⟨u, hu⟩ := hj.ge (Set.mem_image_of_mem d (Set.mem_range_self p))
  exact ⟨j, u, D'.isDiagram.complexStructure.isEmbedding.injective
    (hu.trans (congrFun hh.2.2.2.1 _).symm)⟩

/-- It carries upper circles to upper circles. -/
theorem upper_mapsTo {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {D : AnalyticDiagram X.orientation}
    {D' : AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram d D D' h) (i : Fin (D.genus + 1 - 1)) (p : Circle) :
    ∃ j, h (D.upper i p) ∈ Set.range (D'.upper j) := by
  obtain ⟨j, hj⟩ := hh.2.2.2.2.2.1.subset ⟨i, rfl⟩
  obtain ⟨u, hu⟩ := hj.ge (Set.mem_image_of_mem d (Set.mem_range_self p))
  exact ⟨j, u, D'.isDiagram.complexStructure.isEmbedding.injective
    (hu.trans (congrFun hh.2.2.2.1 _).symm)⟩

/-- Non-example: a map of the three-sphere may keep the handlebodies, the upper circle and the
basepoint and still not give an image, as it moves the lower circle. -/
theorem exists_not_isImageDiagram_shear (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D : AnalyticDiagram (sphere3 w).orientation) (d : (sphere3 w).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (sphere3 w).carrier),
      ∀ h, ¬ IsImageDiagram (X := sphere3 w) (X' := sphere3 w) d D D h := by
  obtain ⟨D, d, h, i, p, -, -, hc, -, -, hn⟩ := exists_map_moving_lower_circle
  refine ⟨D, d, fun k hk => ?_⟩
  obtain ⟨j, hj⟩ := lower_mapsTo (X := sphere3 w) (X' := sphere3 w) hk i p
  rw [D.isDiagram.complexStructure.isEmbedding.injective
    ((congrFun hk.2.2.2.1 _).trans (congrFun hc _).symm)] at hj
  exact hn j hj

/-- Non-example: a map of the three-sphere may fix the surface, so the circles and the basepoint,
and still not give an image, as it exchanges the two balls. -/
theorem exists_not_isImageDiagram_exchange :
    ∃ (D : AnalyticDiagram StabilisationExample.baseSphere.orientation)
      (d : StabilisationExample.baseSphere.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        StabilisationExample.baseSphere.carrier),
      (∀ q, d (D.inclusion q) = D.inclusion q) ∧
      ∀ h, ¬ IsImageDiagram d D D h := by
  obtain ⟨D, d, -, hd, -, x, hx, hn⟩ := FloerTheory.ReflectedTorus.exists_exchanged_diagram
  exact ⟨D, d, hd, fun h hh => hn (hh.2.1.subset ⟨x, hx, rfl⟩)⟩

/-- Images compose. -/
theorem isImageDiagram_comp {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {e : X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X''.carrier}
    {D : AnalyticDiagram X.orientation} {D' : AnalyticDiagram X'.orientation}
    {D'' : AnalyticDiagram X''.orientation} {h : D.Surface ≃ₜ D'.Surface}
    {k : D'.Surface ≃ₜ D''.Surface} (hh : IsImageDiagram d D D' h)
    (hk : IsImageDiagram e D' D'' k) : IsImageDiagram (d.trans e) D D'' (h.trans k) := by
  obtain ⟨g₁, l₁, u₁, c₁, a₁, b₁, z₁⟩ := hh
  obtain ⟨g₂, l₂, u₂, c₂, a₂, b₂, z₂⟩ := hk
  have hcirc : ∀ {n n' : ℕ} (A : Fin n → Set X.carrier) (B : Fin n' → Set X'.carrier),
      (Set.range fun i => d '' A i) = Set.range B →
      (Set.range fun i => d.trans e '' A i) = Set.range fun i => e '' B i := by
    intro n n' A B hAB
    rw [show (fun i => d.trans e '' A i) = (fun s => e '' s) ∘ fun i => d '' A i from
        funext fun i => Set.image_comp e d (A i), Set.range_comp, hAB, ← Set.range_comp]
    rfl
  refine ⟨g₂.trans g₁, by rw [Diffeomorph.coe_trans, Set.image_comp, l₁, l₂],
    by rw [Diffeomorph.coe_trans, Set.image_comp, u₁, u₂], ?_,
    (hcirc _ _ a₁).trans a₂, (hcirc _ _ b₁).trans b₂, ?_⟩
  · funext p
    exact (congrFun c₂ (h p)).trans (congrArg e (congrFun c₁ p))
  · exact (congrArg k z₁).trans z₂

/-- Non-example: two diagrams of the three-sphere that differ in the basepoint alone. -/
theorem exists_not_isImageDiagram_id (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ D D' : AnalyticDiagram (sphere3 w).orientation,
      ∀ h, ¬ IsImageDiagram (Diffeomorph.refl (𝓡 3) (sphere3 w).carrier ∞) D D' h := by
  obtain ⟨D, D', h, -, -, -, -, hc, -, -, hne⟩ := exists_diagrams_ne_basepoint
  refine ⟨D, D', fun k hk => hne (D'.isDiagram.complexStructure.isEmbedding.injective ?_)⟩
  exact (congrFun hc D.basepoint).trans (map_inclusion_basepoint hk)

/-- The exchange of the two pairs of coordinates, as a diffeomorphism of the three-sphere. -/
noncomputable def swapDiffeomorph :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  { toEquiv := Manifold.sphereEquiv Manifold.swapPairs
    contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
    contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }

/-- Non-example: a map of the three-sphere that exchanges the two solid tori does not carry the
standard diagram to itself. -/
theorem exists_not_isImageDiagram_swap (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D : AnalyticDiagram (sphere3 w).orientation),
      ∀ h, ¬ IsImageDiagram (X := sphere3 w) (X' := sphere3 w) swapDiffeomorph D D h := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  refine ⟨AnalyticDiagramSanity.cliffordDiagram hι, fun h hh => ?_⟩
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hp : p ∈ solidTorusLe := by simp [solidTorusLe, p]
  have : Manifold.sphereEquiv Manifold.swapPairs p ∈ solidTorusLe :=
    hh.2.1.subset (Set.mem_image_of_mem (Manifold.sphereEquiv Manifold.swapPairs) hp)
  simp [solidTorusLe, p, Manifold.swapPairs_apply] at this
  norm_num at this

end Image

/-! ### Tuples and coefficients -/

section Tuples

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n : ℕ}

/-- A map carries a tuple to the tuple of the images and to nothing else. -/
theorem carries_mk_iff {h : S → S'} (p : Fin n → S) (x' : SymmetricProductSpace S' n) :
    Carries h (SymmetricProductSpace.mk p) x' ↔ x' = SymmetricProductSpace.mk (h ∘ p) := by
  constructor
  · rintro ⟨q, σ, hq, rfl⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 hq
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨τ.trans σ.symm, by subst hτ; funext i; simp⟩
  · rintro rfl
    exact ⟨p, Equiv.refl _, rfl, rfl⟩

/-- The identity carries a tuple to itself alone. -/
theorem carries_id_iff (x x' : SymmetricProductSpace S n) : Carries id x x' ↔ x' = x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact carries_mk_iff p x'

/-- The matching of every generator with itself gives the identity on every complex. -/
theorem levelMap_pointCoefficient_eq {G : Type*} (L : Set ℤ) :
    levelMap (pointCoefficient fun x y : G => x = y) L = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [levelMap, Finsupp.linearCombination_single, LinearMap.id_apply]
  rw [finsum_eq_single _ p]
  · simp [pointCoefficient]
  · rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero, pointCoefficient, if_neg]
    rintro ⟨hj, hy⟩
    exact hne (Prod.ext hy.symm (Subtype.ext (show (j : ℤ) = (p.2 : ℤ) by simp at hj; omega)))

/-- The maps of tuples compose: carried by `h` and then by `k` is carried by `k ∘ h`. -/
theorem carries_comp_iff {S'' : Type*} [TopologicalSpace S''] {h : S → S'} {k : S' → S''}
    (x : SymmetricProductSpace S n) (z : SymmetricProductSpace S'' n) :
    Carries (k ∘ h) x z ↔ ∃ y : SymmetricProductSpace S' n, Carries h x y ∧ Carries k y z := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine ⟨fun hz => ⟨_, (carries_mk_iff p _).2 rfl, (carries_mk_iff (h ∘ p) z).2
    ((carries_mk_iff p z).1 hz)⟩, ?_⟩
  rintro ⟨y, hy, hz⟩
  exact hy.comp hz

end Tuples

/-! ### Transport and the tautological map -/

section Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {n : ℕ}

/-- The identity intertwines a path with itself. -/
theorem intertwinesPaths_id (J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    IntertwinesPaths id J J := by
  refine ⟨id, fun x => (carries_id_iff x x).2 rfl, fun r _ x v => ?_⟩
  erw [mfderiv_id]
  rfl

/-- The identity intertwines two paths only if they agree at all times between zero and one. -/
theorem eq_of_intertwinesPaths_id {J J' : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    (h : IntertwinesPaths id J J') {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : J r = J' r := by
  obtain ⟨F, hF, hJ⟩ := h
  obtain rfl : F = id := funext fun x => (carries_id_iff x (F x)).1 (hF x)
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  have := hJ r hr x v
  erw [mfderiv_id] at this
  exact this

end Transport

section Tautological

variable {X : BasedThreeManifold}

/-- Data are their own transport by the identity. -/
theorem isTransport_id (D : AnalyticDiagram X.orientation) (J : D.StructurePath) :
    IsTransport (Diffeomorph.refl (𝓡 3) X.carrier ∞) D J D J (Homeomorph.refl D.Surface) :=
  ⟨isImageDiagram_id D, mdifferentiable_id, mdifferentiable_id, intertwinesPaths_id J⟩

/-- Transport by the identity fixes the path at the times between zero and one. -/
theorem eq_of_isTransport_id {D : AnalyticDiagram X.orientation} {J J' : D.StructurePath}
    {h : D.Surface ≃ₜ D.Surface} (hh : IsTransport (Diffeomorph.refl (𝓡 3) X.carrier ∞) D J D J' h) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : J r = J' r := by
  obtain rfl := image_unique hh.1 (isImageDiagram_id D)
  exact eq_of_intertwinesPaths_id hh.2.2.2 hr

/-- The tautological map of the identity is the identity and nothing else. -/
theorem isTautologicalMap_id_iff (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J f (D.spinGenerators s)) :
    IsTautologicalMap (BasedDiffeomorphism.refl X) f s s D J D J m ↔ m = LinearMap.id := by
  have hcoef : (pointCoefficient fun x y : D.spinGenerators s => Carries id x.1.1 y.1.1) =
      pointCoefficient fun x y : D.spinGenerators s => x = y := by
    have : (fun x y : D.spinGenerators s => Carries id x.1.1 y.1.1) = fun x y => x = y :=
      funext fun x => funext fun y => propext ((carries_id_iff _ _).trans
        ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => by rw [h]⟩)
    rw [this]
  constructor
  · rintro ⟨-, h, ht, hm⟩
    obtain rfl := image_unique ht.1 (isImageDiagram_id D)
    change InducesOnHomology (levelMap (pointCoefficient fun x y : D.spinGenerators s =>
      Carries id x.1.1 y.1.1) f.levels) m at hm
    rw [hcoef, levelMap_pointCoefficient_eq] at hm
    exact LevelMapSanity.inducesOnHomology_unique hm LevelMapSanity.inducesOnHomology_id
  · rintro rfl
    refine ⟨?_, _, isTransport_id D J, ?_⟩
    · obtain ⟨t, ht⟩ := BasedDiffeomorphism.exists_pushesForward (BasedDiffeomorphism.refl X) s
      exact BasedDiffeomorphism.eq_of_pushesForward_refl ht ▸ ht
    change InducesOnHomology (levelMap (pointCoefficient fun x y : D.spinGenerators s =>
      Carries id x.1.1 y.1.1) f.levels) LinearMap.id
    rw [hcoef, levelMap_pointCoefficient_eq]
    exact LevelMapSanity.inducesOnHomology_id

/-- Non-example: the identity has no tautological map between different structures. -/
theorem not_isTautologicalMap_id_of_ne (f : Flavour)
    {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hne : s' ≠ s)
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J f (D.spinGenerators s')) :
    ¬ IsTautologicalMap (BasedDiffeomorphism.refl X) f s s' D J D J m :=
  fun h => hne (BasedDiffeomorphism.eq_of_pushesForward_refl h.1)

/-- The identity has a tautological map only between the groups of one path: the analytic data go
along with the diagram. -/
theorem eq_of_isTautologicalMap_id {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {D : AnalyticDiagram X.orientation} {J J' : D.StructurePath}
    {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' f (D.spinGenerators s)}
    (hm : IsTautologicalMap (BasedDiffeomorphism.id X) f s s D J D J' m) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : J r = J' r := by
  obtain ⟨-, h, hh, -⟩ := hm
  exact eq_of_isTransport_id hh hr

/-- A tautological map runs only between a diagram and its image: the basepoint goes along. -/
theorem map_basepoint_of_isTautologicalMap {X' : BasedThreeManifold}
    {d : BasedDiffeomorphism X X'} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier} {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath}
    {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s')}
    (hm : IsTautologicalMap d f s s' D J D' J' m) :
    d (D.inclusion D.basepoint) = D'.inclusion D'.basepoint := by
  obtain ⟨-, h, hh, -⟩ := hm
  exact map_inclusion_basepoint hh.1

/-- A transport is by a holomorphic map with holomorphic inverse. -/
theorem mdifferentiable_of_isTransport {X' : BasedThreeManifold}
    {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath}
    {h : D.Surface ≃ₜ D'.Surface} (hh : IsTransport d D J D' J' h) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm :=
  ⟨hh.2.1, hh.2.2.1⟩

end Tautological

/-- Non-example: a reflection of the three-sphere carries the standard diagram to itself, as an
image, and reverses its surface, so that it transports no path to any path. -/
theorem exists_isImageDiagram_not_isTransport
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D : AnalyticDiagram (sphere3 w).orientation)
      (d : (sphere3 w).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (sphere3 w).carrier),
      (∃ h, IsImageDiagram (X := sphere3 w) (X' := sphere3 w) d D D h) ∧
        ∀ J J' h, ¬ IsTransport (X := sphere3 w) (X' := sphere3 w) d D J D J' h := by
  obtain ⟨D, d, h, hl, hu, hc, ha, hb, hz, hn⟩ :=
    FloerTheory.ReflectedTorus.exists_reflected_diagram
  have hI : IsImageDiagram (X := sphere3 w) (X' := sphere3 w) d D D h :=
    ⟨rfl, hl, hu, hc, ha, hb, hz⟩
  refine ⟨D, d, ⟨h, hI⟩, fun J J' k hk => hn ?_⟩
  rw [image_unique (X := sphere3 w) (X' := sphere3 w) hI hk.1]
  exact hk.2.1

/-- Example: the half turn of the three-sphere, isotopic to the identity, has a tautological map
between two different vertices of the sphere, which carries some class to one that is not zero. -/
theorem exists_isTautologicalMap_turn :
    ∃ (n n' : FloerVertex StabilisationExample.baseSphere Flavour.minus SphereVertices.frameClass)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup),
      n ≠ n' ∧ IsTautologicalMap SphereVertices.turn Flavour.minus SphereVertices.frameClass
        SphereVertices.frameClass n.diagram n.path n'.diagram n'.path m ∧ ∃ v, m v ≠ 0 := by
  obtain ⟨n, n', h, m, v, hne, -, hv, hm, -⟩ := FloerTheory.NaturalitySystem.exists_isImage_turn
  exact ⟨n, n', m.toLinearMap, hne, hm, v, fun h0 => hv (m.map_eq_zero_iff.1 h0)⟩

/-! ### Pushing along a diffeomorphism -/

section Pushed

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass}

/-- Pushing the diagram forward along any based diffeomorphism gives an image, by the identity of
the surface. -/
theorem exists_isImageDiagram_pushed (d : BasedDiffeomorphism X X')
    (D : AnalyticDiagram X.orientation) :
    ∃ (D' : AnalyticDiagram X'.orientation) (h : D.Surface ≃ₜ D'.Surface),
      IsImageDiagram d.toDiffeomorph D D' h :=
  ⟨_, _, isImageDiagram_carriedDiagram d D⟩

/-- The same path on the pushed diagram is a transport of the path. -/
theorem exists_isTransport_pushed (d : BasedDiffeomorphism X X')
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath) :
    ∃ (D' : AnalyticDiagram X'.orientation) (J' : D'.StructurePath) (h : D.Surface ≃ₜ D'.Surface),
      IsTransport d.toDiffeomorph D J D' J' h :=
  ⟨_, _, _, isTransport_carriedDiagram d D J⟩

/-- Example: the half turn of the three-sphere about the chosen point pushes the standard diagram,
with any path, to an image with a transported path whose surface lies elsewhere pointwise. -/
theorem exists_isTransport_rotation :
    ∃ (D D' : AnalyticDiagram (sphere3 northPole).orientation)
      (h : D.Surface ≃ₜ D'.Surface), (∀ J : D.StructurePath, ∃ J' : D'.StructurePath,
        IsTransport (BasedDiffeomorphism.rotation Real.pi).toDiffeomorph D J D' J' h) ∧
        D'.inclusion ∘ h ≠ D.inclusion := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let D : AnalyticDiagram (sphere3 northPole).orientation :=
    AnalyticDiagramSanity.cliffordDiagram hι
  refine ⟨D, carriedDiagram (BasedDiffeomorphism.rotation Real.pi) D, Homeomorph.refl D.Surface,
    fun J => ⟨_, isTransport_carriedDiagram _ D J⟩, fun he => ?_⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨WithLp.toLp 2 ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2, 0], by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, div_pow]
      norm_num⟩
  have hq : q ∈ solidTorusLe ∩ solidTorusGe := by
    simp [solidTorusLe, solidTorusGe, q, div_pow]
  obtain ⟨p, hp⟩ := D.isDiagram.complexStructure.range_eq.ge hq
  have h : BasedDiffeomorphism.rotation Real.pi q = q := by
    have h' := congrFun he p
    simp only [Function.comp_apply] at h'
    rw [← hp]
    exact h'
  have h2 : Manifold.rotLastTwo (Circle.exp Real.pi) (q : EuclideanSpace ℝ (Fin 4)) 2 =
      (q : EuclideanSpace ℝ (Fin 4)) 2 :=
    congrArg (fun r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (r : EuclideanSpace ℝ (Fin 4)) 2) h
  simp [-Circle.coe_exp, q, BasedDiffeomorphism.re_circleExp] at h2
  nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

/-- Naturality of `Spin^c` structures: on a transported diagram, the tuples carried from the
generators of `s` are exactly the generators of the pushed structure, one for each. -/
theorem exists_equiv_spinGenerators (d : BasedDiffeomorphism X X') (hs : d.PushesForward s s')
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsTransport d.toDiffeomorph D J D' J' h) :
    ∃ e : D.spinGenerators s ≃ D'.spinGenerators s',
      ∀ x y, Carries h x.1.1 y.1.1 ↔ y = e x := by
  have hid : IsImageDiagram (BasedDiffeomorphism.id X').toDiffeomorph (carriedDiagram d D) D' h :=
    isImageDiagram_carriedDiagram_iff.2 (by rw [BasedDiffeomorphism.id_comp]; exact hh.1)
  have hc := HeegaardFloer.Conjugation.isConjugateDiagram_conjugateDiagram (carriedDiagram d D)
  obtain ⟨e₁, he₁⟩ := hc.exists_matching (s := s') rfl
    (HeegaardFloer.Conjugation.conj_conj_class s')
  obtain ⟨e₂, he₂⟩ := (hid.isConjugateDiagram hh.2.1).exists_matching
    (s := SmoothEulerStructure.conj s') (HeegaardFloer.Conjugation.conj_conj_class s') rfl
  have hg : D.spinGenerators s = (carriedDiagram d D).spinGenerators s' :=
    (spinGenerators_pushforwardDiagram D d.toDiffeomorph d.preserves hs).symm
  let e₀ : D.spinGenerators s ≃ (carriedDiagram d D).spinGenerators s' := Equiv.setCongr hg
  refine ⟨e₀.trans (e₁.trans e₂), fun x y => ?_⟩
  have hx : Carries h x.1.1 ((e₂ (e₁ (e₀ x)))).1.1 := by
    have := ((he₁ (e₀ x) _).2 rfl).comp ((he₂ (e₁ (e₀ x)) _).2 rfl)
    have ec : ((HeegaardFloer.Conjugation.conjugateHomeomorph (carriedDiagram d D)).symm.trans h) ∘
        (HeegaardFloer.Conjugation.conjugateHomeomorph (carriedDiagram d D)) = h :=
      funext fun q => congrArg h
        ((HeegaardFloer.Conjugation.conjugateHomeomorph (carriedDiagram d D)).symm_apply_apply q)
    rwa [ec] at this
  exact ⟨fun hy => Subtype.ext (Subtype.ext (Carries.unique hy hx)), fun hy => hy ▸ hx⟩

/-- To every image of a vertex there is exactly one tautological map, and it is bijective. -/
theorem existsUnique_isTautologicalMap (d : BasedDiffeomorphism X X') (hs : d.PushesForward s s')
    {n : FloerVertex X f s} {n' : FloerVertex X' f s'} (hn : n.IsImage d n') :
    ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, Function.Bijective m ∧
      ∀ m', IsTautologicalMap d f s s' n.diagram n.path n'.diagram n'.path m' ↔ m' = m := by
  obtain ⟨m, hm, hb⟩ := exists_isTautologicalMap hs hn
  exact ⟨m, hb, fun m' => ⟨fun h => h.unique hm, fun h => h ▸ hm⟩⟩

/-- Functoriality: the tautological map of `e` after that of `d` is that of `e ∘ d`. -/
theorem isTautologicalMap_comp {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X''}
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath}
    {D'' : AnalyticDiagram X''.orientation} {J'' : D''.StructurePath}
    {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s')}
    {m' : D'.homology J' f (D'.spinGenerators s') →ₗ[(ZMod 2)[X]]
      D''.homology J'' f (D''.spinGenerators s'')}
    (hm : IsTautologicalMap d f s s' D J D' J' m)
    (hm' : IsTautologicalMap e f s' s'' D' J' D'' J'' m') :
    IsTautologicalMap (e.comp d) f s s'' D J D'' J'' (m' ∘ₗ m) := by
  obtain ⟨hs, h, hh, hi⟩ := hm
  obtain ⟨hs', k, hk, hi'⟩ := hm'
  have hI : IsImageDiagram (e.comp d).toDiffeomorph D D'' (h.trans k) :=
    isImageDiagram_comp hh.1 hk.1
  refine ⟨hs.comp hs', h.trans k, ⟨hI, hk.2.1.comp hh.2.1, hh.2.2.1.comp hk.2.2.1,
    hh.2.2.2.comp hk.2.2.2
      (exists_diffeomorph_carries_of_mdifferentiable hh.2.1 hh.2.2.1 (by rw [hh.1.1]))
      (exists_diffeomorph_carries_of_mdifferentiable hk.2.1 hk.2.2.1 (by rw [hk.1.1]))⟩, ?_⟩
  obtain ⟨a, ha⟩ := exists_equiv_spinGenerators d hs hh
  obtain ⟨b, hb⟩ := exists_equiv_spinGenerators e hs' hk
  have hc := hi'.comp hi
  change InducesOnHomology (levelMap (pointCoefficient fun (x : D'.spinGenerators s')
    (y : D''.spinGenerators s'') => Carries k x.1.1 y.1.1) f.levels ∘ₗ
      levelMap (pointCoefficient fun (x : D.spinGenerators s) (y : D'.spinGenerators s') =>
        Carries h x.1.1 y.1.1) f.levels) (m' ∘ₗ m) at hc
  rw [levelMap_pointCoefficient_equiv a ha, levelMap_pointCoefficient_equiv b hb,
    ← Finsupp.lmapDomain_comp, Prod.map_comp_map, Function.comp_id, ← Equiv.coe_trans] at hc
  change InducesOnHomology (levelMap (pointCoefficient fun (x : D.spinGenerators s)
    (y : D''.spinGenerators s'') => Carries (k ∘ h) x.1.1 y.1.1) f.levels) (m' ∘ₗ m)
  rw [levelMap_pointCoefficient_equiv (a.trans b) fun x y => ⟨fun hy => Subtype.ext (Subtype.ext
      (Carries.unique hy (((ha x _).2 rfl).comp ((hb (a x) _).2 rfl)))),
    fun hy => hy ▸ ((ha x _).2 rfl).comp ((hb (a x) _).2 rfl)⟩]
  exact hc

/-- A diffeomorphism isotopic to the identity that carries data to themselves and fixes the points
in which the circles of the two kinds meet has the identity as its tautological map, and only it. -/
theorem isTautologicalMap_isotopic_iff {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {h : D.Surface ≃ₜ D.Surface}
    (ht : IsTransport d.toDiffeomorph D J D J h)
    (hfix : ∀ i j, ∀ p ∈ Set.range (D.lower i) ∩ Set.range (D.upper j),
      d (D.inclusion p) = D.inclusion p)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J f (D.spinGenerators s)) :
    IsTautologicalMap d f s s D J D J m ↔ m = LinearMap.id :=
  FurtherTheory.Naturality.isTautologicalMap_iff_eq_id hd ht hfix m

/-- The grading is natural: functions that agree at carried generators are relative gradings of
the two diagrams together. -/
theorem isRelativeGrading_transport_iff {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s')
    {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsTransport d.toDiffeomorph D J D' J' h) {M : D.Generator → ℤ} {M' : D'.Generator → ℤ}
    (hM : ∀ x ∈ D.spinGenerators s, ∀ y : D'.Generator, Carries h x.1 y.1 → M' y = M x) :
    D'.IsRelativeGrading (D'.spinGenerators s') M' ↔
      D.IsRelativeGrading (D.spinGenerators s) M :=
  FurtherTheory.Naturality.isRelativeGrading_iff hs hh.1 hh.2.1 hM

end Pushed

end FloerAnalysis.DiagramImageSanity
