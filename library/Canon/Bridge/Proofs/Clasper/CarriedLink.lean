/-
Framed links carried onto the links of graph claspers by diffeomorphisms.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Framed links carried onto the links of graph claspers

A framed link is carried onto the link of a graph clasper by an orientation-preserving
diffeomorphism when this takes its cores to the hairpins of the clasper and its framings into the
framing planes.  The two framed links then have the same results of surgery, and so do families of
them, as long as the diffeomorphisms have disjoint supports.

## Main results

* `Canon.GraphClasper.IsCarriedLink.isFramedSurgery_iff`: one clasper.
* `Canon.GraphClasper.isFramedSurgery_iff_carried`: a family of claspers.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

/-- Surgery on a framed link and on its image under an orientation-preserving diffeomorphism of
the manifold have the same results. -/
theorem isFramedSurgery_comp_iff {ι : Type*} {τ : ι → Circle × ℂ → M}
    (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hD : IsOrientationPreserving o o D) :
    IsFramedSurgery o o' (fun i => D ∘ τ i) ↔ IsFramedSurgery o o' τ := by
  refine ⟨fun ⟨σ, ψ, g⟩ => ?_, fun ⟨σ, ψ, g⟩ => ⟨σ, _, g.comp_diffeomorph D hD⟩⟩
  have g' := g.comp_diffeomorph D.symm hD.symm_diffeomorph
  have e : (fun i => D.symm ∘ (D ∘ τ i)) = τ := funext fun i => funext fun p =>
    D.symm_apply_apply _
  rw [e] at g'
  exact ⟨σ, _, g'⟩

omit [T2Space M] in
/-- A family of diffeomorphisms with disjoint supports has a common extension. -/
theorem exists_diffeomorph_eqOn {ι : Type*} [Finite ι] {W : ι → Set M}
    (hW : Pairwise fun a b => Disjoint (W a) (W b)) (Φ : ι → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hΦ : ∀ a, ∀ x ∉ W a, Φ a x = x)
    (hor : ∀ a, IsOrientationPreserving o o (Φ a)) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o o D ∧ (∀ a, EqOn D (Φ a) (W a)) ∧
      ∀ x, (∀ a, x ∉ W a) → D x = x := by
  classical
  have := Fintype.ofFinite ι
  have hmap : ∀ a, MapsTo (Φ a) (W a) (W a) := fun a x hx => by
    by_contra h
    exact h (((Φ a).injective (hΦ a _ h)).symm ▸ hx)
  suffices H : ∀ s : Finset ι, ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o o D ∧
      (∀ a ∈ s, EqOn D (Φ a) (W a)) ∧ ∀ x, (∀ a ∈ s, x ∉ W a) → D x = x by
    obtain ⟨D, h, h', h''⟩ := H Finset.univ
    exact ⟨D, h, fun a => h' a (Finset.mem_univ a), fun x hx => h'' x fun a _ => hx a⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 3) M ∞, isOrientationPreserving_id o, by simp, fun _ _ => rfl⟩
  | insert b s hb ih =>
    obtain ⟨D, hD, hDs, hDfix⟩ := ih
    refine ⟨D.trans (Φ b), (hor b).comp hD ((Φ b).mdifferentiable (by simp))
      (D.mdifferentiable (by simp)), fun a ha x hx => ?_, fun x hx => ?_⟩
    · show Φ b (D x) = Φ a x
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [hDfix x fun c hc hxc => disjoint_left.1
          (hW fun e : a = c => hb (e ▸ hc)) hx hxc]
      · rw [hDs a ha hx]
        exact hΦ b _ (disjoint_left.1 (hW fun e : a = b => hb (e ▸ ha)) (hmap a hx))
    · show Φ b (D x) = x
      rw [hDfix x fun a ha => hx a (Finset.mem_insert_of_mem ha)]
      exact hΦ b _ (hx b (Finset.mem_insert_self b s))

namespace GraphClasper

variable {P : GraphClasper o}

/-- The map `Φ` carries the framed link `τ`, numbered through `e`, onto the link of the graph
clasper `P`: the cores onto the hairpins, the framings into the framing planes near them. -/
structure IsCarriedLink (P : GraphClasper o) {κ : Type*} (Φ : M → M)
    (e : κ ≃ Fin P.numEdges × Bool) (τ : κ → Circle × ℂ → M) : Prop where
  /-- The solid tori form a framed link. -/
  link : IsFramedLinkTubes o τ
  /-- The cores go onto the hairpins. -/
  core : ∀ i, coreCircle (Φ ∘ τ i) = P.halfEdgeImage (e i) hairpin
  /-- The framings go into the framing planes. -/
  plane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, Φ (τ i (z, (t : ℂ))) ∈ P.halfEdgeImage (e i) framingPlane

omit [T2Space M] in
theorem IsCarriedLink.congr {κ : Type*} {Φ Ψ : M → M}
    {e : κ ≃ Fin P.numEdges × Bool} {τ : κ → Circle × ℂ → M} (h : P.IsCarriedLink Φ e τ)
    (he : ∀ i p, Ψ (τ i p) = Φ (τ i p)) : P.IsCarriedLink Ψ e τ where
  link := h.link
  core i := by
    have : Ψ ∘ τ i = Φ ∘ τ i := funext (he i)
    rw [this, h.core i]
  plane i z := by simpa only [he] using h.plane i z

/-- Surgery on a framed link that is carried onto the link of a graph clasper is surgery on the
clasper. -/
theorem IsCarriedLink.isFramedSurgery_iff {κ : Type*} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {e : κ ≃ Fin P.numEdges × Bool} {τ : κ → Circle × ℂ → M} (h : P.IsCarriedLink Φ e τ)
    (hΦ : IsOrientationPreserving o o Φ) {ρ : Fin P.numEdges × Bool → Circle × ℂ → M}
    (hρ : P.IsSurgeryLink ρ) : IsFramedSurgery o o' τ ↔ IsFramedSurgery o o' ρ := by
  have := h.link.finite
  let τ' : Fin P.numEdges × Bool → Circle × ℂ → M := fun i => Φ ∘ τ (e.symm i)
  have hl : IsFramedLinkTubes o τ' :=
    { tube := fun i => (h.link.tube _).comp_of_subset (subset_univ _) Φ.injective.injOn
        (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
      disjoint := fun i j hij => by
        show Disjoint (range (Φ ∘ τ (e.symm i))) (range (Φ ∘ τ (e.symm j)))
        simp only [range_comp]
        exact (disjoint_image_iff Φ.injective).2 (h.link.disjoint (e.symm.injective.ne hij))
      finite := inferInstance }
  rw [hρ.isFramedSurgery_iff_of_plane hl
    (fun i => by simpa only [τ', e.apply_symm_apply] using h.core (e.symm i))
    fun i z => by simpa only [τ', comp_apply, e.apply_symm_apply] using h.plane (e.symm i) z,
    ← isFramedSurgery_comp_iff Φ hΦ]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · exact hs.reindex e.symm
  · have := hs.reindex e
    simpa only [τ', comp_def, e.symm_apply_apply] using this

/-- Surgery on a family of framed links, each carried onto the link of its graph clasper by a
diffeomorphism supported in its own one of some disjoint sets, is surgery on the family of
claspers. -/
theorem isFramedSurgery_iff_carried {ι : Type*} [Finite ι] {P : ι → GraphClasper o}
    {W : ι → Set M} (hW : Pairwise fun a b => Disjoint (W a) (W b))
    (hPW : ∀ a, (P a).region ⊆ W a) {κ : ι → Type*}
    {τ : ∀ a, κ a → Circle × ℂ → M} (hτW : ∀ a i, range (τ a i) ⊆ W a)
    {Φ : ι → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : ∀ a, ∀ x ∉ W a, Φ a x = x)
    (hor : ∀ a, IsOrientationPreserving o o (Φ a))
    {e : ∀ a, κ a ≃ Fin (P a).numEdges × Bool} (h : ∀ a, (P a).IsCarriedLink (Φ a) (e a) (τ a))
    {ρ : ∀ a, Fin (P a).numEdges × Bool → Circle × ℂ → M}
    (hρ : ∀ a, (P a).IsSurgeryLink (ρ a)) :
    IsFramedSurgery o o' (fun c : Σ a, κ a => τ c.1 c.2) ↔
      IsFramedSurgery o o' fun c : Σ a, Fin (P a).numEdges × Bool => ρ c.1 c.2 := by
  obtain ⟨D, hD, hDeq, -⟩ := exists_diffeomorph_eqOn hW Φ hΦ hor
  have h' : ∀ a, (P a).IsCarriedLink D (e a) (τ a) := fun a =>
    (h a).congr fun i p => hDeq a (hτW a i ⟨p, rfl⟩)
  let τ' : ∀ a, Fin (P a).numEdges × Bool → Circle × ℂ → M := fun a i => D ∘ τ a ((e a).symm i)
  have hDW : ∀ a i, range (τ' a i) ⊆ W a := fun a i => by
    rintro _ ⟨p, rfl⟩
    show D (τ a _ p) ∈ W a
    have hx := hτW a ((e a).symm i) ⟨p, rfl⟩
    rw [hDeq a hx]
    by_contra hn
    exact hn (((Φ a).injective (hΦ a _ hn)).symm ▸ hx)
  have hl : IsFramedLinkTubes o fun c : Σ a, Fin (P a).numEdges × Bool => τ' c.1 c.2 :=
    { tube := fun c => ((h c.1).link.tube _).comp_of_subset (subset_univ _) D.injective.injOn
        (fun p _ => D.isLocalDiffeomorph p) fun p _ => hD p
      disjoint := by
        rintro ⟨a, i⟩ ⟨b, j⟩ hne
        show Disjoint (range (τ' a i)) (range (τ' b j))
        by_cases hab : a = b
        · subst hab
          simp only [τ', range_comp]
          exact (disjoint_image_iff D.injective).2 ((h a).link.disjoint
            ((e a).symm.injective.ne fun he => hne (by rw [he])))
        · exact (hW hab).mono (hDW a i) (hDW b j)
      finite := inferInstance }
  have hl' : IsFramedLinkTubes o fun c : Σ a, Fin (P a).numEdges × Bool => ρ c.1 c.2 :=
    { tube := fun c => (hρ c.1).1.tube c.2
      disjoint := by
        rintro ⟨a, i⟩ ⟨b, j⟩ hne
        show Disjoint (range (ρ a i)) (range (ρ b j))
        by_cases hab : a = b
        · subst hab
          exact (hρ a).1.disjoint fun he => hne (by rw [he])
        · exact (hW hab).mono ((((hρ a).2 i).1.trans interior_subset).trans (hPW a))
            ((((hρ b).2 j).1.trans interior_subset).trans (hPW b))
      finite := inferInstance }
  rw [← isFramedSurgery_comp_iff D hD, ← isFramedSurgery_iff_family
    (fun a b hab => (hW hab).mono (hPW a) (hPW b)) hl hl'
    (fun a i => by simpa only [τ', (e a).apply_symm_apply] using (h' a).core ((e a).symm i))
    (fun a i => ((hρ a).2 i).2.1)
    (fun a i z => by
      simpa only [τ', comp_apply, (e a).apply_symm_apply] using (h' a).plane ((e a).symm i) z)
    fun a i z => by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact ((hρ a).2 i).2.2 z t ht]
  constructor
  · exact fun hs => hs.reindex (Equiv.sigmaCongrRight fun a => (e a).symm)
  · intro hs
    have := hs.reindex (Equiv.sigmaCongrRight e)
    rwa [show ((fun c : Σ a, Fin (P a).numEdges × Bool => τ' c.1 c.2) ∘ Equiv.sigmaCongrRight e) =
      fun c : Σ a, κ a => D ∘ τ c.1 c.2 from funext fun ⟨a, i⟩ =>
        show (D ∘ τ a ((e a).symm (e a i))) = _ by rw [(e a).symm_apply_apply]] at this

end GraphClasper

end Canon
