/-
The deck group of a lifted piece and its action on lifted simplices.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Setting
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Fold
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside

/-!
# The deck group of a lifted piece

The deck transformations of a universal covering are the fundamental group by the loops that they
give, they permute the lifted simplices freely and with finitely many orbits, and they move the
planes over the boundary as the fundamental group does.

## Main definitions

* `TorusTheorem.deckLoopEquiv`: the deck group as the fundamental group.

## Main results

* `TorusTheorem.image_deck_mem`: lifted faces go to lifted faces.
* `TorusTheorem.eq_one_of_image_deck`: the action on lifted faces is free.
* `TorusTheorem.exists_finite_reps`: there are finitely many orbits of lifted faces.
-/

open Set Topology Geometry
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron IsSimplexLift liftedFaces)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T]

section Cover

variable {p : T → M} (hp : Canon.IsUniversalCover p) (w₀ : T)

/-- The loop of a composite of deck transformations is the product of the loops. -/
theorem deckLoop_mul (δ ε : Canon.deckTransformations p) :
    hp.deckLoop w₀ (δ * ε) = hp.deckLoop w₀ δ * hp.deckLoop w₀ ε := by
  have := hp.simplyConnectedSpace
  have hc : Continuous fun e => δ • e := δ.1.continuous
  let Γ := PathConnectedSpace.somePath w₀ (δ • w₀)
  let Γ' := PathConnectedSpace.somePath w₀ (ε • w₀)
  simp only [Canon.IsUniversalCover.deckLoop, ← mul_inv_rev]
  congr 1
  rw [hp.pathClass_eq (Γ.trans (Γ'.map hc) : Path w₀ ((δ * ε) • w₀)), hp.pathClass_eq Γ,
    hp.pathClass_eq Γ']
  show FundamentalGroup.fromPath _ =
    FundamentalGroup.fromPath (((qmk _).cast rfl _).trans ((qmk _).cast rfl _))
  rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
  congr 2
  ext t
  simp only [Path.map_coe, Path.cast_coe, Function.comp_apply]
  show p ((Γ.trans (Γ'.map hc)) t) = _
  simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs
  · rfl
  · exact δ.2 _

/-- The deck group of a universal covering is the fundamental group, by the loops of its
elements. -/
def deckLoopEquiv [LocallyPathConnectedSpace T] :
    Canon.deckTransformations p ≃* FundamentalGroup M (p w₀) :=
  MulEquiv.ofBijective (MonoidHom.mk' (hp.deckLoop w₀) (deckLoop_mul hp w₀))
    ⟨fun δ ε he => by
      have := hp.simplyConnectedSpace
      have h : hp.pathClass w₀ (δ • w₀) = (hp.pathClass w₀ (ε • w₀)).cast rfl
          ((δ.2 w₀).trans (ε.2 w₀).symm) := by
        have h' := inv_injective (show hp.deckLoop w₀ δ = hp.deckLoop w₀ ε from he)
        calc hp.pathClass w₀ (δ • w₀)
            = ((hp.pathClass w₀ (δ • w₀)).cast rfl (δ.2 w₀).symm).cast rfl (δ.2 w₀) := by simp
          _ = _ := by
            rw [show (hp.pathClass w₀ (δ • w₀)).cast rfl (δ.2 w₀).symm =
              (hp.pathClass w₀ (ε • w₀)).cast rfl (ε.2 w₀).symm from h']
            simp
      have hw : δ • w₀ = ε • w₀ :=
        hp.eq_of_pathClass_eq w₀ ((δ.2 w₀).trans (ε.2 w₀).symm) h.symm
      refine Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
        δ.1.continuous ε.1.continuous (funext fun y => (δ.2 y).trans (ε.2 y).symm) w₀ hw))),
      hp.deckLoop_surjective w₀⟩

/-- The equivalence takes a deck transformation to its loop. -/
@[simp] theorem deckLoopEquiv_apply [LocallyPathConnectedSpace T]
    (δ : Canon.deckTransformations p) : deckLoopEquiv hp w₀ δ = hp.deckLoop w₀ δ :=
  rfl

include hp in
/-- A deck transformation with a fixed point is the identity. -/
theorem eq_one_of_smul_eq {δ : Canon.deckTransformations p} {t : T} (h : δ • t = t) : δ = 1 := by
  have := hp.simplyConnectedSpace
  exact Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
    δ.1.continuous continuous_id (funext fun y => δ.2 y) t h)))

/-- The piece of a point moved by a deck transformation is moved by its loop. -/
theorem pieceAt_smul {A : Set M} (δ : Canon.deckTransformations p) {t : T} (ht : p t ∈ A) :
    hp.pieceAt w₀ A (δ • t) ((δ.2 t).symm ▸ ht) =
      hp.deckLoop w₀ δ • hp.pieceAt w₀ A t ht :=
  hp.pieceAt_deck w₀ δ t ht _

end Cover

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {p : T → M} {K : SimplicialComplex ℝ E}
  {ρ : E → M} {coord : M → E}

omit [TopologicalSpace M] in
/-- A deck transformation takes a lift of a simplex to one. -/
theorem isSimplexLift_deck (δ : Canon.deckTransformations p) {s : Finset E} {σ : E → T}
    (hσ : IsSimplexLift p ρ s σ) : IsSimplexLift p ρ s fun y => δ • σ y :=
  ⟨δ.1.continuous.comp_continuousOn hσ.1, fun y hy => (δ.2 _).trans (hσ.2 y hy)⟩

omit [TopologicalSpace M] in
/-- A deck transformation takes lifted faces to lifted faces. -/
theorem image_deck_mem (δ : Canon.deckTransformations p) {a : Finset T}
    (ha : a ∈ liftedFaces p K ρ) : a.image (δ • ·) ∈ liftedFaces p K ρ := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  exact ⟨s, hs, _, isSimplexLift_deck δ hσ, by rw [Finset.image_image]; rfl⟩

omit [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A deck transformation keeps what lies below. -/
theorem image_deck_coord (δ : Canon.deckTransformations p) (a : Finset T) :
    (a.image (δ • ·)).image (coord ∘ p) = a.image (coord ∘ p) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun t _ => congrArg coord (δ.2 t)

variable [ChartedSpace (EuclideanHalfSpace 3) M] {K₂ : SimplicialComplex ℝ E}

/-- A deck transformation that keeps a lifted face is the identity. -/
theorem eq_one_of_image_deck (hp : Canon.IsUniversalCover p)
    (h : IsCoveredPolyhedron p K K₂ ρ coord) {a : Finset T} (ha : a ∈ liftedFaces p K ρ)
    {δ : Canon.deckTransformations p} (hδ : a.image (δ • ·) = a) : δ = 1 := by
  obtain ⟨t, ht⟩ : a.Nonempty := by
    obtain ⟨s, hs, σ, -, rfl⟩ := ha
    exact (K.nonempty_of_mem_faces hs).image σ
  exact eq_one_of_smul_eq hp (h.injOn_coord ha (hδ ▸ Finset.mem_image_of_mem _ ht) ht
    (congrArg coord (δ.2 t)))

/-- The lifted faces have finitely many orbits under the deck transformations. -/
theorem exists_finite_reps [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    (h : IsCoveredPolyhedron p K K₂ ρ coord) :
    ∃ R : Set (Finset T), R.Finite ∧ R ⊆ liftedFaces p K ρ ∧ ∀ a ∈ liftedFaces p K ρ,
      ∃ b ∈ R, ∃ δ : Canon.deckTransformations p, a = b.image (δ • ·) := by
  have hex : ∀ s ∈ K.faces, ∃ b, b ∈ liftedFaces p K ρ ∧ b.image (coord ∘ p) = s := by
    intro s hs
    obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨z, hz⟩ := h.image_subset_range
      (mem_image_of_mem ρ (K.convexHull_subset_space hs (subset_convexHull ℝ _ hy)))
    obtain ⟨σ, hσ, -⟩ := h.exists_lift (h.subset hs) (subset_convexHull ℝ _ hy) hz
    exact ⟨s.image σ, ⟨s, hs, σ, hσ, rfl⟩, h.image_coord (h.subset hs) hσ⟩
  choose! f hf hfs using hex
  refine ⟨f '' K.faces, h.finite_K.image f, image_subset_iff.2 hf, fun a ha => ?_⟩
  have hs := h.image_coord_mem ha
  obtain ⟨s, hs', σ, hσ, hb⟩ := hf _ hs
  obtain ⟨s₁, hs₁, τ, hτ, rfl⟩ := ha
  have e₁ := h.image_coord (h.subset hs₁) hτ
  have e₂ := hfs _ hs
  rw [hb, h.image_coord (h.subset hs') hσ, e₁] at e₂
  subst e₂
  obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces hs'
  have hy' := subset_convexHull ℝ (s : Set E) hy
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq h.isCoveringMap
    (show p (τ y) = p (σ y) by rw [hσ.2 y hy', hτ.2 y hy'])
  refine ⟨_, mem_image_of_mem f hs, δ, ?_⟩
  rw [hb, Finset.image_image]
  exact Finset.image_congr fun v hv => (h.eqOn_lift hτ (isSimplexLift_deck δ hσ) hy' hδ.symm
    (subset_convexHull ℝ _ hv))

end TorusTheorem
