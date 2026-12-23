/-
Families of claspers with one node read over star charts.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Bridge
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Manifold3.FiniteType

/-!
# Families of claspers with one node over star charts

Claspers with one node and three edges in disjoint regions are read over star charts as Y-graphs
with disjoint neighbourhoods, and a gluing of surgery on any subfamily as one on the tubes of
the Y-graphs, with the same map outside a compact set.

## Main results

* `FiniteTypeFoundations.Cutting.exists_starFamily`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Clasper Canon.Clasper

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A family of claspers with one node and three edges is read as one of Y-graphs**, for given
numberings of their constituents by kinds, and a gluing on a subfamily as one on their tubes, with
the same map outside a compact set. -/
theorem exists_starFamily {n : ℕ} {P : Fin n → Canon.GraphClasper o.toOther}
    {ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M}
    (hP : ∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧ (P i).numEdges = 3 ∧
      (P i).IsSurgeryLink (ρ i))
    (hd : Pairwise fun i j => Disjoint (P i).region (P j).region) {nl nd nn : Fin n → ℕ}
    (f : ∀ i, Fin (nl i) ⊕ Fin (nd i) ⊕ Fin (nn i) ≃ Fin (P i).numConstituents)
    (hf : ∀ i c, (P i).kind (f i c) = kindOf c) :
    let S := fun i => ModelBridge.backModel.clasper (P i) (f i) (hf i)
    let U := fun i => ⋃ c, ModelBridge.backModel.starChart (P i) (f i) c '' chartDomain c
    ∃ τ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M,
      (∀ i, (S i).IsYGraph ∧
        (S i).IsSurgeryTube (U i) (fun x => Canon.solidTorusCover (τ i x))) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ (T : Finset (Fin n)) {N : Type} [TopologicalSpace N] [T2Space N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
        {o' : Manifold.Orientation (𝓡 3) N}
        {σ : (Σ i : T, Fin (P i).numEdges × Bool) → Circle × ℂ → N} {ψ : M → N},
        Canon.IsFramedSurgeryGluing o.toOther o'.toOther
          (fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2) σ ψ →
        ∃ σ' ψ', Canon.IsFramedSurgeryGluing o.toOther o'.toOther
          (fun c : Σ i : T, Fin (P i).numEdges × Bool => τ c.1 c.2) σ' ψ' ∧
          ψ' =ᶠ[cocompact M] ψ := by
  intro S U
  obtain ⟨m, hm⟩ := ModelBridge.exists_backModel_isCarrying
  choose hconn hallow hnodes τ D htube hsub hDout hor hcar using fun i =>
    ModelBridge.backModel.exists_carriedLink_clasper hm (hP i).1 (hP i).2.1 (f i) (hf i)
  have hU : ∀ i, U i ⊆ (P i).region := fun i =>
    iUnion_subset (ModelBridge.backModel.image_starChart_subset (P i) (f i) (hf i))
  obtain ⟨Φ, hΦ, hΦeq, hΦout⟩ := Canon.exists_diffeomorph_eqOn
    (W := fun i => (P i).region) hd D hDout hor
  let τ' : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M := fun i x => Φ ∘ τ i x
  have hcarΦ : ∀ i, (P i).IsCarriedLink Φ (Equiv.refl _) (τ i) := fun i =>
    (hcar i).congr fun x p => hΦeq i (hU i (hsub i x ⟨p, rfl⟩))
  have hτ' : ∀ i x, range (τ' i x) ⊆ (P i).region := fun i x => by
    rintro _ ⟨p, rfl⟩
    have hp := hU i (hsub i x ⟨p, rfl⟩)
    show Φ (τ i x p) ∈ _
    by_contra hn
    rw [hΦeq i hp] at hn
    have h := (D i).injective (hDout i _ hn)
    exact hn (h.symm ▸ hp)
  have hyGraph : ∀ i, (S i).IsYGraph := fun i => by
    have h2 := (S i).two_mul_numEdges_eq
    obtain ⟨-, -, hn, hE, -⟩ := hP i
    have hd0 : (S i).numDiskLeaves = 0 := (hallow i).1
    have hn1 : (S i).numNodes = 1 := (hnodes i).trans hn
    have hE3 : (S i).numEdges = 3 := hE
    exact ⟨hn1, by omega, hd0, hconn i⟩
  refine ⟨τ, fun i => ⟨hyGraph i, htube i⟩, fun i j hij => (hd hij).mono (hU i) (hU j),
    fun T {N} _ _ _ _ {o'} {σ ψ} g => ?_⟩
  -- both kinds of tubes start in the planes of the canonical ones
  choose κ hκ hκτ using fun i : T => (P i).exists_canonicalLink
  let I := Σ i : T, Fin (P i).numEdges × Bool
  have hreg : ∀ {η : ∀ i : T, Fin (P i).numEdges × Bool → Circle × ℂ → M},
      (∀ i x, range (η i x) ⊆ (P i).region) → (∀ i, Canon.IsFramedLinkTubes o.toOther (η i)) →
      Canon.IsFramedLinkTubes o.toOther fun c : I => η c.1 c.2 := fun {η} hη hl =>
    ⟨fun c => (hl c.1).tube c.2, by
      rintro ⟨i, x⟩ ⟨j, y⟩ hne
      rcases eq_or_ne i j with rfl | hij
      · exact (hl i).disjoint fun h => hne (congrArg _ h)
      · exact (hd (Subtype.coe_ne_coe.2 hij)).mono (hη i x) (hη j y), inferInstance⟩
  have hκin : ∀ (i : T) x, range (κ i x) ⊆ (P i).region := fun i x =>
    ((hκ i).2 x).1.trans interior_subset
  have hl' : Canon.IsFramedLinkTubes o.toOther fun c : I => τ' c.1 c.2 :=
    hreg (fun i => hτ' i) fun i =>
      { tube := fun x => ((hcar i.1).link.tube _).comp_of_subset (subset_univ _) Φ.injective.injOn
          (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
        disjoint := fun x y hxy => by
          show Disjoint (range (Φ ∘ τ i x)) (range (Φ ∘ τ i y))
          simp only [range_comp]
          exact (disjoint_image_iff Φ.injective).2 ((hcar i.1).link.disjoint hxy)
        finite := inferInstance }
  have hcore' : ∀ (i : T) x, Canon.coreCircle (τ' i x) = (P i).halfEdgeImage x hairpin :=
    fun i => (hcarΦ i).core
  have hplane' : ∀ (i : T) x z, ∀ᶠ t : ℝ in 𝓝 0,
      τ' i x (z, (t : ℂ)) ∈ (P i).halfEdgeImage x framingPlane := fun i => (hcarΦ i).plane
  obtain ⟨σ₁, ψ₁, g₁, h₁⟩ := g.exists_eqOn
    (hreg hκin fun i => (hκ i).1) (fun c => ((hP c.1).2.2.2.2.2 c.2).2.1.trans
      ((hκ c.1).2 c.2).2.1.symm)
    fun c => hκτ c.1 (hP c.1).2.2.2.2.1.tube (fun x => ((hP c.1).2.2.2.2.2 x).2.1)
      (eventually_plane (hP c.1).2.2.2.2) c.2
  obtain ⟨σ₂, ψ₂, g₂, h₂⟩ := g₁.exists_eqOn_symm hl'
    (fun c => (hcore' c.1 c.2).trans ((hκ c.1).2 c.2).2.1.symm)
    fun c => hκτ c.1 (fun x => hl'.tube ⟨c.1, x⟩) (hcore' c.1) (hplane' c.1) c.2
  have g₃ := g₂.comp_diffeomorph Φ.symm hΦ.symm_diffeomorph
  have he : (fun c : I => Φ.symm ∘ τ' c.1 c.2) = fun c : I => τ c.1 c.2 := funext fun c =>
    funext fun p => Φ.symm_apply_apply _
  rw [he] at g₃
  refine ⟨_, _, g₃, ?_⟩
  filter_upwards [(isCompact_iUnion fun i => (P i).isCompact_region).compl_mem_cocompact]
    with x hx
  have hxr : ∀ i, x ∉ (P i).region := fun i h => hx (mem_iUnion.2 ⟨i, h⟩)
  have hxκ : ∀ c : I, x ∉ range (κ c.1 c.2) := fun c h => hxr _ (hκin _ _ h)
  show ψ₂ (Φ x) = ψ x
  rw [hΦout x hxr, h₂ x hxκ, h₁ x hxκ]

end FiniteTypeFoundations.Cutting

end
