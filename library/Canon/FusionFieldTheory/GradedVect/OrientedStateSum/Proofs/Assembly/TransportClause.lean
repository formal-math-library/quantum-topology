/-
The morphisms of diffeomorphisms on the vectors of bundles.
-/
import Canon.Bordism.Monoidal
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors
import Canon.Lemmas.Bordism.Category

/-!
# The transport clause

A surface embedded in the planar bordisms has the vectors of the classes of bundles on it.  A
path of structured surfaces that moves it along a diffeomorphism carries the vector of a class to
that of its pull-back along the inverse.  So, if the cell of a bordism followed by the cylinder of
the diffeomorphism is the cell of the bordism followed by a morphism, and a functor takes this
morphism to that of such a path, then this is the morphism required of the diffeomorphism by the
clause of the handlebodies.

## Main definitions and results

* `FusionFieldTheory.surfacePoints`: the points of an embedded surface in the planar bordisms.
* `FusionFieldTheory.bundleVector_comp_motion`: the vectors along a motion.
* `FusionFieldTheory.exists_transport`: **the transport clause.**
-/

open CategoryTheory Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {B : Type} [TopologicalSpace B] {G : Type} [Group G]

/-- The points of an embedded surface in the bordisms of dimension two, over the vertex. -/
def surfacePoints {S : Type} [TopologicalSpace S] {r : ℕ}
    (e : C(S, (Fin r → ℝ) × (Fin 2 → ℝ))) : C(S, TotalInf 2 0) :=
  ⟨fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)), by
    refine Continuous.prodMk (continuous_pi fun i => ?_)
      ((continuous_snd.comp e.continuous).prodMk continuous_const)
    by_cases h : i < r
    · simp only [extendZero, h, dite_true]
      exact (continuous_apply (⟨i, h⟩ : Fin r)).comp (continuous_fst.comp e.continuous)
    · simpa [extendZero, h] using continuous_const⟩

/-- The points of an embedded compact surface are embedded. -/
theorem isEmbedding_surfacePoints {S : Type} [TopologicalSpace S] [CompactSpace S] {r : ℕ}
    {e : C(S, (Fin r → ℝ) × (Fin 2 → ℝ))} (he : Function.Injective e) :
    IsEmbedding (surfacePoints e) :=
  ((surfacePoints e).continuous.isClosedEmbedding fun _ _ h => he (Prod.ext
    (congrArg (fun z : Total r 2 0 => z.1) (Total.toInf_injective h))
    (congrArg (fun z : Total r 2 0 => z.2.1) (Total.toInf_injective h)))).isEmbedding

variable {m : ℕ} {D : NUpleSimplicialSpace.{0} (m + 1)}
  (g : (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
    D.obj (op (zeroIndex (m + 1))))
  {C₁ : Type*} [Category C₁] {one : C₁} (Λ : hoCat D ⥤ C₁)
  (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B g).app (op ⦋0⦌) c)))
  (hv : IsPathNatural B g Λ v)
  (W : PrincipalBundleB G B) [Nonempty W.TotalSpace]
  (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
  {S S' : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [TopologicalSpace S']
  [CompactSpace S'] [T2Space S'] {d : ℕ}
  (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S (Fin d → ℝ), x ∈ e.source)
  (hS' : ∀ x : S', ∃ e : OpenPartialHomeomorph S' (Fin d → ℝ), x ∈ e.source)
  {p p' : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  (hp : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p)
  (hp' : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p')

/-- The end of the closed cells of a path of surfaces under the map to the objects. -/
theorem intervalVertex_comp_familyLift_comp
    (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ) (i : Fin 2)
    (hi : StableStrTuple.spatial (fun _ : Fin 1 => i) (SSet.yonedaEquiv σ) = p) :
    intervalVertex i ≫ familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g =
      SSet.const (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)) := by
  have h := congrArg SSet.yonedaEquiv
    ((intervalVertex_comp_eq_spatial σ i).trans (congrArg SSet.const hi))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) ?_).trans (SSet.const_comp _ _))
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact familyLift_app_vertex 2 _ _ σ hσ _ _ (h.trans (SSet.yonedaEquiv_const _)) hp

variable {r r' : ℕ} {e : C(S, (Fin r → ℝ) × (Fin 2 → ℝ))}
  {e' : C(S', (Fin r' → ℝ) × (Fin 2 → ℝ))}
  (he : Function.Injective e) (he' : Function.Injective e')
  (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (surfacePoints e))
  (hsupp' : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p'.1.2 0) = range (surfacePoints e'))

include hv hp in
/-- **The vectors along a motion.** A path of structured surfaces that moves each point of an
embedded surface to its image carries the vector of a class to that of its pull-back along the
inverse. -/
theorem bundleVector_comp_motion (h : S ≃ₜ S')
    (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
    (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
    (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p')
    (Φ : C(ℝ × S, TotalInf 2 1)) (hinj : Function.Injective Φ)
    (hrange : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ)
    (htime : ∀ t x, (Φ (t, x)).2.2.1 1 = t)
    (hΦ₀ : ∀ x, atVertex (Φ (0, x)) = surfacePoints e x)
    (hΦ₁ : ∀ x, atVertex (Φ (1, x)) = surfacePoints e' (h x)) (P : BundleClass G S) :
    bundleVector g Λ v W hW hS hp (surfacePoints e)
        (isEmbedding_surfacePoints he) hsupp P ≫
      Λ.map (pathHom (familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g)
        (intervalVertex_comp_familyLift_comp g hp σ hσ 0 hσ₀)
        (intervalVertex_comp_familyLift_comp g hp' σ hσ 1 hσ₁)) =
      bundleVector g Λ v W hW hS' hp' (surfacePoints e')
        (isEmbedding_surfacePoints he') hsupp' (classPullback (h.symm : C(S', S)) P) :=
  bundleVector_comp_pathHom g Λ v hv W hW hS hS' hp (surfacePoints e)
    (isEmbedding_surfacePoints he) hsupp hp' (surfacePoints e') (isEmbedding_surfacePoints he')
    hsupp' h σ hσ hσ₀ hσ₁ Φ hinj hrange htime hΦ₀ hΦ₁ _ _ P

include hv in
/-- **The transport clause** of `FusionFieldTheory.exists_handleVectors`: the morphism of a
diffeomorphism on the vectors of the classes of bundles on a surface and on the vector of a
bordism into it. See the module's doc. -/
theorem exists_transport {C₃ : Type*} [Category C₃]
    {L : ClosedOrientedManifold 2} [CompactSpace L.carrier] [T2Space L.carrier]
    (hL : ∀ x : L.carrier, ∃ c : OpenPartialHomeomorph L.carrier (Fin d → ℝ), x ∈ c.source)
    {r₀ : ℕ} {eL : C(L.carrier, (Fin r₀ → ℝ) × (Fin 2 → ℝ))} (heL : Function.Injective eL)
    (hsuppL : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (surfacePoints eL))
    (Fz : C₃ ⥤ hoCat D) {x₀ x : C₃}
    (i : Λ.obj (Fz.obj x₀) ≅ one)
    (τ : hoCat.mk (X := D)
      (g.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) (planar E) (zeroIndex 0) p hp)) ≅ Fz.obj x)
    (a : (ClosedOrientedManifold.empty 2 ⟶ L) → (x₀ ⟶ x))
    (f : ClosedOrientedManifold.empty 2 ⟶ L)
    (hmap : ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
      (hφ : L.orientation.Preserves L.orientation φ),
      ∃ (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
        (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
        (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p)
        (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p)
        (Φ : C(ℝ × L.carrier, TotalInf 2 1)) (T₃ : x ⟶ x),
        Function.Injective Φ ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φ ∧
        (∀ t y, (Φ (t, y)).2.2.1 1 = t) ∧
        (∀ y, atVertex (Φ (0, y)) = surfacePoints eL y) ∧
        (∀ y, atVertex (Φ (1, y)) = surfacePoints eL (φ y)) ∧
        a (f ≫ (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = a f ≫ T₃ ∧
        Fz.map T₃ = τ.inv ≫ pathHom (familyLift 2 (planar E) (zeroIndex 0) σ hσ ≫ g)
          (intervalVertex_comp_familyLift_comp g hp σ hσ 0 hσ₀)
          (intervalVertex_comp_familyLift_comp g hp σ hσ 1 hσ₁) ≫ τ.hom)
    (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ) :
    ∃ T : Λ.obj (Fz.obj x) ⟶ Λ.obj (Fz.obj x),
      (∀ P, (bundleVector g Λ v W hW hL hp (surfacePoints eL)
          (isEmbedding_surfacePoints heL) hsuppL P ≫ Λ.map τ.hom) ≫ T =
        bundleVector g Λ v W hW hL hp (surfacePoints eL) (isEmbedding_surfacePoints heL) hsuppL
          (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P) ≫ Λ.map τ.hom) ∧
      i.inv ≫ (Fz ⋙ Λ).map (a (f ≫ (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom)) =
        (i.inv ≫ (Fz ⋙ Λ).map (a f)) ≫ T := by
  obtain ⟨σ, hσ, hσ₀, hσ₁, Φ, T₃, hinj, hrange, htime, hΦ₀, hΦ₁, ha, hT₃⟩ := hmap φ hφ
  refine ⟨Λ.map (Fz.map T₃), fun P => ?_, ?_⟩
  · rw [Category.assoc, ← Λ.map_comp, hT₃, Iso.hom_inv_id_assoc, Λ.map_comp, ← Category.assoc,
      bundleVector_comp_motion g Λ v hv W hW hL hL hp hp heL heL hsuppL hsuppL φ.toHomeomorph σ hσ
        hσ₀ hσ₁ Φ hinj hrange htime hΦ₀ hΦ₁ P]
    rfl
  · rw [ha, Functor.map_comp, Category.assoc]
    rfl

end FusionFieldTheory
