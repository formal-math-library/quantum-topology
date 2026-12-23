/-
Gluings of surgery moved between framed links carried onto the link of a graph clasper.
-/
import Canon.Bridge.Proofs.Clasper.CarriedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeIndependence

/-!
# Gluings on carried framed links

Surgery on two framed links with the same cores and framing planes is given by gluings which agree
on any closed set that misses the cores: both are moved to thin tubes about the cores.  For a
framed link carried onto the link of a graph clasper by a diffeomorphism `Φ`, a gluing on the link
of the clasper gives one on the framed link which is `ψ ∘ Φ` away from the cores.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_eqOn_symm`: moving a gluing to tubes with planes in its own.
* `Canon.GraphClasper.exists_gluing_eqOn`: moving a gluing between tubes of one clasper.
* `Canon.GraphClasper.IsCarriedLink.exists_gluing`: moving a gluing to a carried framed link.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)
open BorromeanTubes (squeeze)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}

/-- A gluing on tubes gives one on tubes whose real annuli lie near the cores in theirs, with the
same map away from the given tubes. -/
theorem IsFramedSurgeryGluing.exists_eqOn_symm {ι : Type*} {τ τ' : ι → Circle × ℂ → M}
    {σ : ι → Circle × ℂ → N} {ψ : M → N} (g : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (hl' : IsFramedLinkTubes o τ') (hcore : ∀ i, coreCircle (τ' i) = coreCircle (τ i))
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ τ i '' {q | q.2.im = 0}) :
    ∃ σ' ψ', IsFramedSurgeryGluing o o₁ τ' σ' ψ' ∧ ∀ x, (∀ i, x ∉ range (τ i)) → ψ' x = ψ x := by
  obtain ⟨S, R, δ, Φ, hlS, hS0, hR0, hSR, hδ, heq, hΦ, hfix⟩ :=
    g.link.exists_straightening_family hl' hcore hplane
  obtain ⟨σ₁, g₁⟩ := (g.comp_diffeomorph Φ hΦ).of_germ hlS hδ heq
  have e : (fun i => (τ' i ∘ S i) ∘ (S i).symm) = τ' :=
    funext fun i => funext fun q => congrArg (τ' i) ((S i).apply_symm_apply q)
  have hz : ∀ (P : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)),
      (∀ q, (P q).2 = 0 ↔ q.2 = 0) → ∀ q, (P.symm q).2 = 0 ↔ q.2 = 0 := fun P hP q => by
    rw [← hP (P.symm q), P.apply_symm_apply]
  have g₂ := g₁.precomp (fun i => (S i).symm) (fun i => (R i).symm) (e.symm ▸ hl')
    (fun i => hz _ (hS0 i)) (fun i => hz _ (hR0 i)) fun i q hq => by
      apply (R i).injective
      show R i ((R i).symm (exchangeCircles q)) = R i (exchangeCircles ((S i).symm q))
      rw [(R i).apply_symm_apply, hSR i _ (fun h => hq ((hz _ (hS0 i) q).1 h)),
        (S i).apply_symm_apply]
  refine ⟨_, _, e ▸ g₂, fun x hx => congrArg ψ ?_⟩
  conv_lhs => rw [← hfix x hx]
  exact Φ.symm_apply_apply x

namespace GraphClasper

variable {P : GraphClasper o} {τ τ' : Fin P.numEdges × Bool → Circle × ℂ → M}

/-- A gluing on tubes about the link of a graph clasper that start in the framing planes gives one
on any other such tubes, with the same map on a given closed set that misses the link. -/
theorem exists_gluing_eqOn {σ : Fin P.numEdges × Bool → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o o₁ τ σ ψ)
    (hcore : ∀ i, coreCircle (τ i) = P.halfEdgeImage i hairpin)
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ i (z, (t : ℂ)) ∈ P.halfEdgeImage i framingPlane)
    (hl' : IsFramedLinkTubes o τ')
    (hcore' : ∀ i, coreCircle (τ' i) = P.halfEdgeImage i hairpin)
    (hplane' : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ P.halfEdgeImage i framingPlane)
    {A : Set M} (hA : IsClosed A) (hd : ∀ i, Disjoint (P.halfEdgeImage i hairpin) A) :
    ∃ σ' ψ', IsFramedSurgeryGluing o o₁ τ' σ' ψ' ∧ ∀ x ∈ A, ψ' x = ψ x := by
  obtain ⟨κ, hκ, hκτ⟩ := P.exists_canonicalLink
  obtain ⟨ε, hε, hl, hW, hc⟩ := hκ.1.exists_squeeze (W := fun _ => Aᶜ)
    (fun _ => hA.isOpen_compl) fun i => by
      rw [(hκ.2 i).2.1]
      exact (hd i).subset_compl_right
  set κ' : Fin P.numEdges × Bool → Circle × ℂ → M :=
    fun i => κ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2)
  have hsqueeze : ∀ i (w : ℂ), (squeeze (ε i) w).im = 0 → w.im = 0 := fun i w hw => by
    have hs : √(1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simpa [squeeze, OpenPartialHomeomorph.univUnitBall_apply, (hε i).ne', hs] using hw
  have hin : ∀ (ρ : Fin P.numEdges × Bool → Circle × ℂ → M), IsFramedLinkTubes o ρ →
      (∀ i, coreCircle (ρ i) = P.halfEdgeImage i hairpin) →
      (∀ i z, ∀ᶠ t : ℝ in 𝓝 0, ρ i (z, (t : ℂ)) ∈ P.halfEdgeImage i framingPlane) →
      (∀ i, coreCircle (ρ i) = coreCircle (κ' i)) ∧
        ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, ρ i (z, (t : ℂ)) ∈ κ' i '' {q | q.2.im = 0} := by
    intro ρ hρ hρc hρp
    have hcc : ∀ i, coreCircle (ρ i) = coreCircle (κ' i) := fun i => by
      rw [hρc i, hc i, (hκ.2 i).2.1]
    refine ⟨hcc, fun i z => ?_⟩
    have h0 : ρ i (z, ((0 : ℝ) : ℂ)) ∈ range (κ' i) := by
      rw [Complex.ofReal_zero]
      exact coreCircle_subset_range _ (hcc i ▸ ⟨z, rfl⟩)
    have hcont : Continuous fun t : ℝ => ρ i (z, (t : ℂ)) :=
      (hρ.tube i).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal)
    filter_upwards [hκτ hρ.tube hρc hρp i z,
      hcont.continuousAt.eventually_mem ((hl.tube i).isOpenEmbedding.isOpen_range.mem_nhds h0)]
      with t ⟨q, hq, hqt⟩ ⟨q', hq'⟩
    have e : q = (q'.1, squeeze (ε i) q'.2) :=
      (hκ.1.tube i).isOpenEmbedding.injective (hqt.trans hq'.symm)
    exact ⟨q', hsqueeze i _ (congrArg (fun p : Circle × ℂ => p.2.im) e ▸ hq), hq'⟩
  have hout : ∀ x ∈ A, ∀ i, x ∉ range (κ' i) := fun x hx i hi => hW i hi hx
  obtain ⟨hcc, hpp⟩ := hin τ g.link hcore hplane
  obtain ⟨σ₁, ψ₁, g₁, h₁⟩ := g.exists_eqOn hl hcc hpp
  obtain ⟨hcc', hpp'⟩ := hin τ' hl' hcore' hplane'
  obtain ⟨σ₂, ψ₂, g₂, h₂⟩ := g₁.exists_eqOn_symm hl' hcc' hpp'
  exact ⟨σ₂, ψ₂, g₂, fun x hx => (h₂ x (hout x hx)).trans (h₁ x (hout x hx))⟩

/-- A gluing on the link of a graph clasper gives one on every framed link that `Φ` carries onto
it, whose map is `ψ ∘ Φ` on the preimage of a given closed set that misses the link. -/
theorem IsCarriedLink.exists_gluing {κ : Type*} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {e : κ ≃ Fin P.numEdges × Bool} {η : κ → Circle × ℂ → M} (h : P.IsCarriedLink Φ e η)
    (hΦ : IsOrientationPreserving o o Φ) (hτ : P.IsSurgeryLink τ)
    {σ : Fin P.numEdges × Bool → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o o₁ τ σ ψ)
    {A : Set M} (hA : IsClosed A) (hd : ∀ i, Disjoint (P.halfEdgeImage i hairpin) A) :
    ∃ σ' f, IsFramedSurgeryGluing o o₁ η σ' f ∧ ∀ x, Φ x ∈ A → f x = ψ (Φ x) := by
  have := h.link.finite
  let η' : Fin P.numEdges × Bool → Circle × ℂ → M := fun i => Φ ∘ η (e.symm i)
  have hl : IsFramedLinkTubes o η' :=
    { tube := fun i => (h.link.tube _).comp_of_subset (subset_univ _) Φ.injective.injOn
        (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
      disjoint := fun i j hij => by
        show Disjoint (range (Φ ∘ η (e.symm i))) (range (Φ ∘ η (e.symm j)))
        simp only [range_comp]
        exact (disjoint_image_iff Φ.injective).2 (h.link.disjoint (e.symm.injective.ne hij))
      finite := inferInstance }
  obtain ⟨σ₁, χ, g₁, h₁⟩ := exists_gluing_eqOn g (fun i => (hτ.2 i).2.1)
    (fun i z => by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact (hτ.2 i).2.2 z t ht) hl
    (fun i => by simpa only [η', e.apply_symm_apply] using h.core (e.symm i))
    (fun i z => by simpa only [η', comp_apply, e.apply_symm_apply] using h.plane (e.symm i) z)
    hA hd
  have g₂ := (g₁.comp_diffeomorph Φ.symm hΦ.symm_diffeomorph).reindex e
  have he : ((fun i => Φ.symm ∘ η' i) ∘ e) = η := funext fun i => funext fun p => by
    show Φ.symm (Φ (η (e.symm (e i)) p)) = η i p
    rw [Φ.symm_apply_apply, e.symm_apply_apply]
  rw [he] at g₂
  exact ⟨_, _, g₂, fun x hx => h₁ (Φ x) hx⟩

end GraphClasper

end Canon
