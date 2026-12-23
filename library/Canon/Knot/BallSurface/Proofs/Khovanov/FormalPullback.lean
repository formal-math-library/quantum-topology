/-
Formal values whose reverse pulls dots back along a graph of births and saddles.
-/
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Bridge.Proofs.BarNatan.ShownStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.Bridge.Proofs.Knot.Movie.TraceEuler
import Canon.Bridge.Proofs.Lasagna.CableBraid.Values.FormalValues
import Canon.Bridge.Proofs.LevineZemke.BirthPullback
import Canon.Bridge.Proofs.LevineZemke.CarriedDots
import Canon.Bridge.Proofs.LevineZemke.Labelling
import Canon.Knot.BallSurface.Proofs.Khovanov.Values
import Canon.Lemmas.Combinatorics.SaddleGraphPullback
import Canon.Lemmas.Knot.Cobordism.LevelTrack

/-!
# Formal values pulled back along graphs

A cobordism between frames without deaths is labelled by a graph of births and saddles in which
every component has the vertex of an upper circle, of the same Euler characteristic, along which
formal values of it and of its reverse pull dots back, up to one sign.  This is kept by isotopies and
stacks, and holds for traces.  Only formal values of Bar-Natan's theory occur, as no sign matters
for telling two maps apart, so the functorial theory with signs is not needed.

## Main results

* `TopologicalFour.BallSurfaces.IsPulledBack.of_isotopicB`,
  `TopologicalFour.BallSurfaces.IsPulledBack.stack`;
* `TopologicalFour.BallSurfaces.isPulledBack_of_trace`.
-/

noncomputable section

open CategoryTheory MvPolynomial Set
open scoped Manifold ContDiff
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (Chains EqOnHomology formalChains formalChains_comp componentAction
  khovanovDifferential isPlanar_diagram khovanovDifferential_comp_componentAction)
open Canon.LinkCobordism (drawnBracket)
open Knot Knot.LinkCobordism

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

section graph

variable {ι κ μ : Type*}

/-- Every component of the graph has the vertex of an upper circle. -/
def IsTopRooted (g : SaddleGraph ι κ) : Prop :=
  ∀ v, ∃ j, g.component (g.root j) = g.component v

/-- Graphs with all components rooted above compose to one. -/
theorem IsTopRooted.comp {g : SaddleGraph ι κ} {g' : SaddleGraph κ μ} (h : IsTopRooted g)
    (h' : IsTopRooted g') : IsTopRooted (g.comp g') := by
  let up : κ ⊕ g'.born → ι ⊕ (g.born ⊕ g'.born) :=
    Sum.elim (Sum.map id Sum.inl ∘ g.root) (Sum.inr ∘ Sum.inr)
  have hlow : ∀ v w, g.component v = g.component w →
      (g.comp g').component (Sum.map id Sum.inl v) =
        (g.comp g').component (Sum.map id Sum.inl w) :=
    fun _ _ e => congrArg (Quot.map (Sum.map id Sum.inl) fun _ _ he =>
      Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨_, he, rfl⟩))) e
  have hup : ∀ v, ∃ k, (g.comp g').component ((g.comp g').root k) =
      (g.comp g').component (up v) := fun v => by
    obtain ⟨k, hk⟩ := h' v
    exact ⟨k, congrArg (Quot.map up fun _ _ he =>
      Multiset.mem_add.2 (.inr (Multiset.mem_map.2 ⟨_, he, rfl⟩))) hk⟩
  rintro (i | b | b)
  · obtain ⟨j, hj⟩ := h (.inl i)
    obtain ⟨k, hk⟩ := hup (.inl j)
    exact ⟨k, hk.trans (hlow _ _ hj)⟩
  · obtain ⟨j, hj⟩ := h (.inr b)
    obtain ⟨k, hk⟩ := hup (.inl j)
    exact ⟨k, hk.trans (hlow _ _ hj)⟩
  · exact hup (.inr b)

end graph

/-- The chains of a formal map commute with the differentials. -/
theorem khovanovDifferential_comp_formalChains {Z W : Canon.DrawnDiagram}
    (φ : drawnBracket Z ⟶ drawnBracket W) :
    khovanovDifferential GaussianInt W.diagram ∘ₗ formalChains GaussianInt φ =
      formalChains GaussianInt φ ∘ₗ khovanovDifferential GaussianInt Z.diagram :=
  Canon.LinkHomology.formalChains_comm φ (isPlanar_diagram Z) (isPlanar_diagram W)

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}

/-- A cobordism between frames has a map of formal brackets as formal value. -/
theorem exists_map_isFormalValue (S : Knot.LinkCobordism F.link G.link) :
    ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
      S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) := by
  obtain ⟨-, T, J, φ, hT, hφ, rfl⟩ := S.toSlab.exists_isFormalValue F.toDrawing G.toDrawing
  exact ⟨φ, T, J, φ, hT, hφ, rfl⟩

/-- A stack has the composite of the maps of its parts as formal value. -/
theorem isFormalValue_stack_map {S : Knot.LinkCobordism F.link G.link}
    {T : Knot.LinkCobordism G.link H.link}
    {φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    {ψ : drawnBracket G.drawnDiagram ⟶ drawnBracket H.drawnDiagram}
    (hS : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ))
    (hT : T.toSlab.IsFormalValue G.toDrawing H.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    (S.stack T).toSlab.IsFormalValue F.toDrawing H.toDrawing ((toKobUpToSign ℤ).map (φ ≫ ψ)) := by
  rw [Functor.map_comp]
  exact isFormalValue_stack hS hT

/-- Cobordisms whose composite is the product have maps that cancel on homology, up to sign. -/
theorem eqOnHomology_of_isIsotopicRelBoundary_stack (R : Type*) [CommRing R]
    {S : Knot.LinkCobordism F.link G.link} {T : Knot.LinkCobordism G.link F.link}
    (hS : (cylinder F.link).toSlab.IsIsotopicRelBoundary (S.stack T).toSlab)
    {φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    {φ' : drawnBracket G.drawnDiagram ⟶ drawnBracket F.drawnDiagram}
    (hφ : S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ))
    (hφ' : T.toSlab.IsFormalValue G.toDrawing F.toDrawing ((toKobUpToSign ℤ).map φ')) :
    ∃ σ : ℤˣ, EqOnHomology R
      ((σ : ℤ) • (formalChains R φ' ∘ₗ formalChains R φ)) LinearMap.id := by
  let M := Canon.LinkHomology.identityRelabelling (X.1.toLinkDiagram X.2)
  obtain ⟨χ, hχ⟩ := Canon.LinkHomology.exists_isFormalStepMap_relabel ℤ
    F.toDrawing.isPlanar_ofLinkDiagram F.toDrawing.isPlanar_ofLinkDiagram M
  have h₁ := Canon.LinkCobordism.IsFormalValue.of_cylinder_matched
    (isCylinder_toSlab F.link) (V := F.toDrawing) (V' := F.toDrawing) M
    ⟨fun _ _ => rfl, fun _ => rfl⟩ hχ
  rw [Canon.LinkHomology.eq_id_of_isFormalStepMap_relabel _ rfl rfl hχ] at h₁
  obtain ⟨σ, hσ⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq R
    (Z := F.drawnDiagram) (Z' := F.drawnDiagram)
    (Canon.LinkCobordism.IsFormalValue.eq h₁ ((isFormalValue_stack_map hφ hφ').of_isotopic hS))
  refine ⟨σ, ?_⟩
  rw [Canon.LinkHomology.formalChains_id, formalChains_comp] at hσ
  exact hσ.symm

/-- The cobordism pulls back along a graph that labels it, of its Euler characteristic and rooted
above: the maps of it and of its reverse carry a polynomial at the upper frame to the one that the
graph pulls back, up to one sign. -/
def IsPulledBack (F : Frame X) (G : Frame Y) (S : Knot.LinkCobordism F.link G.link) : Prop :=
  ∃ g, S.IsLabelledBy g ∧ IsTopRooted g ∧
    AlgebraicTopology.eulerCharacteristic S.surface = g.euler ∧
    ∃ (φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram)
      (φ' : drawnBracket G.drawnDiagram ⟶ drawnBracket F.drawnDiagram) (σ : ℤˣ),
      S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ) ∧
        S.reverse.toSlab.IsFormalValue G.toDrawing F.toDrawing ((toKobUpToSign ℤ).map φ') ∧
        ∀ q, EqOnHomology GaussianInt
          ((σ : ℤ) • (formalChains GaussianInt φ' ∘ₗ
            componentAction GaussianInt G.drawnDiagram q ∘ₗ formalChains GaussianInt φ))
          (componentAction GaussianInt F.drawnDiagram (g.pullback q))

variable {S S' : Knot.LinkCobordism F.link G.link} {T : Knot.LinkCobordism G.link H.link}

/-- Pulling back passes along isotopies. -/
theorem IsPulledBack.of_isotopicB (hS : S.IsotopicB S') (h : IsPulledBack F G S) :
    IsPulledBack F G S' := by
  obtain ⟨g, hl, hg, he, φ, φ', σ, hv, hv', hq⟩ := h
  exact ⟨g, hl.of_isotopicB hS, hg, (eulerCharacteristic_eq_of_isotopicB hS).symm.trans he, φ, φ', σ,
    hv.of_isotopic (isIsotopicRelBoundary_toSlab hS.symm),
    hv'.of_isotopic (isIsotopicRelBoundary_toSlab hS.reverse.symm), hq⟩

/-- Pulling back passes to stacks, along the composite graph. -/
theorem IsPulledBack.stack (h : IsPulledBack F G S) (h' : IsPulledBack G H T) :
    IsPulledBack F H (S.stack T) := by
  obtain ⟨g, hl, hg, he, φ, φ', σ, hv, hv', hq⟩ := h
  obtain ⟨g', hl', hg', he', ψ, ψ', τ, hw, hw', hr⟩ := h'
  refine ⟨g.comp g', hl.stack hl', hg.comp hg',
    by rw [eulerCharacteristic_stack, he, he', SaddleGraph.euler_comp],
    φ ≫ ψ, ψ' ≫ φ', σ * τ, isFormalValue_stack_map hv hw,
    (isFormalValue_stack_map hw' hv').of_isotopic
      (isIsotopicRelBoundary_toSlab (isotopic_reverse_stack S T)), fun q => ?_⟩
  refine EqOnHomology.trans ?_ ((hq (g'.pullback q)).trans
    (EqOnHomology.of_eq (congrArg _ (SaddleGraph.pullback_comp g g' q).symm)))
  have e := (((hr q).comp_right (khovanovDifferential_comp_formalChains φ)).comp_left
    (khovanovDifferential_comp_formalChains φ')).zsmul (σ : ℤ)
  refine EqOnHomology.trans (EqOnHomology.of_eq ?_) e
  rw [formalChains_comp, formalChains_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    ← Units.val_mul]
  rfl

variable {E : Knot.LinkCobordism F.link G.link}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- **A moving family is a track.** -/
theorem isTrack_of_trace (h : IsTrace F G E Φ e) : E.IsTrack :=
  isTrack_of_levels h.1 h.2.2.2

/-- A component on a moving family stays one component. -/
theorem eq_of_isLinked {n m : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {E : Knot.LinkCobordism L L'}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {e : Fin n ≃ Fin m} (hs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (h0 : Φ 0 = L)
    (h1 : ∀ i θ, Φ 1 i θ = L' (e i) θ)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier) {i : Fin n}
    {j : Fin m}
    (hl : E.toSlab.IsLinked 0 1 (L := L.toPeriodOne) (L' := L'.toPeriodOne) i j) :
    j = e i := by
  obtain ⟨a, b, hab⟩ := hl
  let A : Fin n → Set (EuclideanSpace ℝ (Fin 3) × ℝ) := fun k =>
    (fun p : ℝ × ℝ => (Φ p.1 k p.2, p.1)) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
  have hA : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (Φ t k θ, t) ∈ A k := fun k t ht θ => by
    obtain ⟨θ', hθ', he⟩ := ((Φ t).periodic k).exists_mem_Ico₀ (by positivity) θ
    exact ⟨(t, θ'), ⟨ht, Ico_subset_Icc_self hθ'⟩, Prod.ext he.symm rfl⟩
  have huniq : ∀ {p k k'}, p ∈ A k → p ∈ A k' → k = k' := by
    rintro _ k k' ⟨⟨t, θ⟩, -, rfl⟩ ⟨⟨t', θ'⟩, -, he⟩
    obtain rfl : t' = t := congrArg Prod.snd he
    exact ((Φ t').injective (congrArg Prod.fst he :)).1.symm
  have hcov : ∀ u, ∃ k, hab.somePath u ∈ A k := fun u => by
    obtain ⟨hC, ht⟩ := hab.somePath_mem u
    obtain ⟨k, θ, hθ⟩ := mem_iUnion.1 ((hlev _ ht _).1 hC.1)
    exact ⟨k, (show (Φ (hab.somePath u).2 k θ, (hab.somePath u).2) = hab.somePath u from
      Prod.ext hθ rfl) ▸ hA k _ ht θ⟩
  choose f hf using hcov
  have hcont : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).2 <|
    continuous_iff_isClosed.2 fun s _ => by
      have e : f ⁻¹' s = ⋃ k ∈ s, hab.somePath ⁻¹' A k := Set.ext fun u =>
        ⟨fun hu => mem_biUnion hu (hf u), fun hu => by
          obtain ⟨k, hk, hu⟩ := mem_iUnion₂.1 hu
          exact show f u ∈ s from huniq hu (hf u) ▸ hk⟩
      exact e ▸ (Set.toFinite s).isClosed_biUnion fun k _ =>
        ((isCompact_Icc.prod isCompact_Icc).image
          ((hs k).continuous.prodMk continuous_fst)).isClosed.preimage hab.somePath.continuous
  have hconst := hcont.apply_eq_of_preconnectedSpace 0 1
  have hi : f 0 = i := huniq (hf 0) (by
    rw [Path.source]
    exact (congrArg (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
      ((L i (2 * Real.pi * a), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ)) h0) ▸
        hA i 0 ⟨le_rfl, zero_le_one⟩ _)
  have hj : f 1 = e.symm j := huniq (hf 1) (by
    rw [Path.target]
    have := hA (e.symm j) 1 ⟨zero_le_one, le_rfl⟩ (2 * Real.pi * b)
    rwa [h1, e.apply_symm_apply] at this)
  rw [← hi, hconst, hj, e.apply_symm_apply]

/-- **A moving family with a value that carries the dots pulls back along the graph of its
bijection of components.** -/
theorem isPulledBack_of_trace (h : IsTrace F G E Φ e)
    {φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram}
    (hv : E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ))
    (hφ : E.toSlab.CarriesDots 0 1 GaussianInt F.drawnDiagram G.drawnDiagram
      (formalChains GaussianInt φ)) :
    IsPulledBack F G E := by
  refine ⟨SaddleGraph.ofMap e.symm, h.isLabelledBy, fun v => ?_, ?_, ?_⟩
  · rcases v with i | b
    · exact ⟨e i, congrArg _ (congrArg Sum.inl (e.symm_apply_apply i))⟩
    · exact b.elim
  · rw [h.eulerCharacteristic_eq]
    simp [SaddleGraph.euler, SaddleGraph.ofMap]
    exact_mod_cast (Fintype.card_eq_zero (α := Empty)).symm
  obtain ⟨φ', hv'⟩ := exists_map_isFormalValue E.reverse
  obtain ⟨σ, hσ⟩ := eqOnHomology_of_isIsotopicRelBoundary_stack GaussianInt
    (isIsotopicRelBoundary_toSlab (isTrack_of_trace h).isotopicB_stack_reverse) hv hv'
  have he : ∀ i, EqOnHomology GaussianInt
      (componentAction GaussianInt G.drawnDiagram (MvPolynomial.X (e i)) ∘ₗ
        formalChains GaussianInt φ)
      (formalChains GaussianInt φ ∘ₗ
        componentAction GaussianInt F.drawnDiagram (MvPolynomial.X i)) := fun i => by
    obtain ⟨j, hl, he⟩ := hφ i
    obtain rfl : j = e i := eq_of_isLinked h.1 h.2.1 h.2.2.1 h.2.2.2 hl
    exact he
  refine ⟨φ, φ', σ, hv, hv', fun q => EqOnHomology.trans ?_
    (EqOnHomology.of_eq (congrArg _ (SaddleGraph.pullback_ofMap _ q).symm))⟩
  -- move the polynomial to the lower end and cancel the round trip
  have hren := @Canon.LinkHomology.eqOnHomology_componentAction_rename_source GaussianInt _
    F.drawnDiagram G.drawnDiagram e _ he (rename e.symm q)
  have hq : rename e (rename e.symm q) = q :=
    (rename_rename _ _ _).trans (by rw [e.self_comp_symm]; exact rename_id_apply _)
  replace hren := (EqOnHomology.of_eq (congrArg (fun r => componentAction GaussianInt
    G.drawnDiagram r ∘ₗ formalChains GaussianInt φ) hq.symm)).trans hren
  refine (((hren.comp_left (khovanovDifferential_comp_formalChains φ')).zsmul _).trans ?_)
  rw [← LinearMap.comp_assoc, ← LinearMap.smul_comp]
  exact (hσ.comp_right (khovanovDifferential_comp_componentAction GaussianInt _ _)).trans
    (EqOnHomology.of_eq (LinearMap.id_comp _))

end TopologicalFour.BallSurfaces

end
