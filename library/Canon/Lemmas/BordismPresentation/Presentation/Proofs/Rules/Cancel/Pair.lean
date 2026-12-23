/-
Diffeomorphisms of a closed surface carry any two pairs of circles crossing once to one another.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Configuration
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopLift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.NonseparatingClass
import Canon.Lemmas.Manifold.OpensExtend
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Crossings
import Canon.Surface.CutSystem.Action.Proofs.Transitive
import Canon.Surface.Wajnryb.Proofs.ChainsSmoothing

/-!
# Pairs of circles which cross once

On a connected closed surface a non-separating curve is carried to any other by a product of
twists, and the curves crossing a given one once are carried to one another by twists and an
isotopy which keep it.  So the orientation-preserving diffeomorphisms act transitively on pairs
of embedded circles crossing once, up to homotopy and reversal; on a surface with several
components the component of the pairs is moved and the others are left alone.  A sphere has no
such pair.

## Main results

* `BordismPresentation.CrossingPair.exists_diffeomorph_image_eq`: smooth pairs.
* `BordismPresentation.CrossingPair.not_crossOnce_of_simplyConnected`: none on a sphere.
* `BordismPresentation.CrossingPair.exists_diffeomorph_sameCircle`: pairs of circles in one
  component of a closed surface.
-/

open Set Function Topology
open scoped Manifold ContDiff
open BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation.CrossingPair

section Connected

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve which meets another once has a complement which is connected. -/
theorem isConnected_compl_of_meetsOnce [ConnectedSpace F] (o : Canon.ManifoldOrientation (𝓡 2) F)
    {x y : Canon.SimpleClosedCurve (𝓡 2) F} (h : x.MeetsOnce y) : IsConnected y.rangeᶜ := by
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hsub : x.range ⊆ y.range := fun z _ => by_contra fun hz => hne ⟨z, hz⟩
    obtain ⟨q, hq⟩ := ncard_eq_one.1 h.2
    have hx : x.range = {q} := (inter_eq_left.2 hsub).symm.trans hq
    obtain ⟨n, hn⟩ := x.injective_mod 0 (1 / 2)
      ((hx.subset (mem_range_self (0 : ℝ)) : x 0 = q).trans
        (hx.subset (mem_range_self (1 / 2 : ℝ)) : x (1 / 2) = q).symm)
    have h2 : (2 * n : ℤ) = 1 := by
      exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
    omega
  · rw [compl_eq_univ_sdiff]
    exact Canon.isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ (subset_univ _)
      (subset_univ x.range) h.1.symm (by rw [inter_comm, h.2]; exact odd_one)

/-- **Smooth pairs which meet once** on a connected surface are carried to one another by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_image_eq [ConnectedSpace F] (o : Manifold.Orientation (𝓡 2) F)
    {x y x₀ y₀ : Canon.SimpleClosedCurve (𝓡 2) F} (h : x.MeetsOnce y) (h₀ : x₀.MeetsOnce y₀) :
    ∃ φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ φ '' x.range = x₀.range ∧
      φ '' y.range = y₀.range := by
  have hcut : ∀ {a b : Canon.SimpleClosedCurve (𝓡 2) F}, a.MeetsOnce b →
      Canon.IsCutSystem fun _ : Fin 1 => b := fun {a b} hab =>
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij,
      by simpa [iUnion_const] using isConnected_compl_of_meetsOnce o.toOther hab⟩
  obtain ⟨T, hT, hTy⟩ := Canon.exists_isTwistGenerated_image_eq o.toOther (hcut h₀) (hcut h)
  obtain ⟨t, rfl, -⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  have ht : Injective t := t.injective
  have ha : (x.mapDiffeomorph t).MeetsOnce y₀ := by
    refine ⟨(h.1.mapDiffeomorph t).of_range_eq rfl
      ((hTy 0).symm.trans (y.range_mapDiffeomorph t).symm), ?_⟩
    rw [x.range_mapDiffeomorph, ← hTy 0, ← image_inter ht, ncard_image_of_injective _ ht]
    exact h.2
  obtain ⟨u, hu, k, hk, hky, hkx⟩ :=
    Canon.CarriedKeeping.of_meetsOnce o.toOther isOpen_univ (subset_univ _) (subset_univ _)
      (subset_univ _) ha h₀
  obtain ⟨-, huy⟩ := Canon.toDiffeomorph_keeps hu
  obtain ⟨φ, hφ, hφo⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    ((Canon.IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId).comp
      ((Canon.TwistWord.isTwistGenerated_toDiffeomorph u).comp hT))
  refine ⟨φ, hφo, ?_, ?_⟩
  · rw [hφ, image_comp, image_comp, ← x.range_mapDiffeomorph t, hkx]
  · rw [hφ, image_comp, image_comp, hTy 0, huy, hky]

variable [CompactSpace F]

/-- An isotopy makes two circles crossing once smooth curves meeting once. -/
theorem exists_meetsOnce {γ δ : C(Circle, F)} (hγ : IsEmbedding γ) (hδ : IsEmbedding δ)
    (h : Surface.CrossOnce (range γ) (range δ)) :
    ∃ (k : F ≃ₜ F) (x y : Canon.SimpleClosedCurve (𝓡 2) F),
      Canon.AreIsotopic (Homeomorph.refl F) k ∧ x.MeetsOnce y ∧ x.range = k '' range γ ∧
      y.range = k '' range δ := by
  let c : ℕ → Set F := fun i => if i = 1 then range γ else range δ
  have hc : Surface.IsCurveChain fun i : Fin 2 => c (i + 1) := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => absurd j.isLt (by omega)⟩
    · fin_cases i
      exacts [⟨γ, hγ, rfl⟩, ⟨δ, hδ, rfl⟩]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact h
  obtain ⟨k, z, hk, hz, hr⟩ := Surface.IsCurveChain.exists_smooth (by norm_num) hc
  exact ⟨k, z 1, z 2, hk, ⟨hz.isTransverse 1 le_rfl le_rfl, hz.ncard_inter 1 le_rfl le_rfl⟩,
    hr 1 le_rfl (by norm_num), hr 2 (by norm_num) le_rfl⟩

/-- **Circles crossing once** of a connected surface are carried to one another up to homotopy
and reversal. -/
theorem exists_diffeomorph_sameCircle_of_connected [ConnectedSpace F]
    (o : Manifold.Orientation (𝓡 2) F) {γ δ γ₀ δ₀ : C(Circle, F)} (hγ : IsEmbedding γ)
    (hδ : IsEmbedding δ) (hγ₀ : IsEmbedding γ₀) (hδ₀ : IsEmbedding δ₀)
    (h : Surface.CrossOnce (range γ) (range δ)) (h₀ : Surface.CrossOnce (range γ₀) (range δ₀)) :
    ∃ φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧
      SameCircle ((φ.toHomeomorph : C(F, F)).comp γ) γ₀ ∧
      SameCircle ((φ.toHomeomorph : C(F, F)).comp δ) δ₀ := by
  obtain ⟨k, x, y, hk, hxy, hx, hy⟩ := exists_meetsOnce hγ hδ h
  obtain ⟨k₀, x₀, y₀, hk₀, hxy₀, hx₀, hy₀⟩ := exists_meetsOnce hγ₀ hδ₀ h₀
  obtain ⟨φ, hφ, hφx, hφy⟩ := exists_diffeomorph_image_eq o hxy hxy₀
  refine ⟨φ, hφ, ?_⟩
  suffices key : ∀ {α β : C(Circle, F)}, IsEmbedding α → IsEmbedding β →
      φ '' (k '' range α) = k₀ '' range β →
      SameCircle ((φ.toHomeomorph : C(F, F)).comp α) β from
    ⟨key hγ hγ₀ (by rw [← hx, ← hx₀, hφx]), key hδ hδ₀ (by rw [← hy, ← hy₀, hφy])⟩
  intro α β hα hβ he
  have h1 : SameCircle ((k : C(F, F)).comp α) α := sameCircle_of_areIsotopic hk α
  have h2 : SameCircle ((k₀ : C(F, F)).comp β) β := sameCircle_of_areIsotopic hk₀ β
  have h3 : SameCircle ((φ.toHomeomorph : C(F, F)).comp ((k : C(F, F)).comp α))
      ((k₀ : C(F, F)).comp β) :=
    sameCircle_of_range_eq (φ.toHomeomorph.isEmbedding.comp (k.isEmbedding.comp hα))
      (k₀.isEmbedding.comp hβ) (by
        show range (φ ∘ k ∘ α) = range (k₀ ∘ β)
        rwa [range_comp, range_comp, range_comp])
  exact ((h1.map _).symm.trans h3).trans h2

/-- **A simply connected surface has no circles crossing once.** -/
theorem not_crossOnce_of_simplyConnected [SimplyConnectedSpace F]
    (o : Manifold.Orientation (𝓡 2) F) {γ δ : C(Circle, F)} (hγ : IsEmbedding γ)
    (hδ : IsEmbedding δ) : ¬Surface.CrossOnce (range γ) (range δ) := fun h => by
  have hS : ∀ x : F, ∃ e : OpenPartialHomeomorph F ℂ, x ∈ e.source := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  have hn : IsPreconnected (range γ)ᶜ :=
    Surface.isPreconnected_compl_of_crossOnce hS ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ h
  obtain ⟨x, k, -, hkx, ε, hε, hh⟩ := Nonseparating.exists_smooth_homotopic hγ
  obtain ⟨z, hz⟩ := Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace γ
  refine Canon.SimpleClosedCurve.not_loopHomotopic_const o.toOther x ?_ z ?_
  · rw [← hkx, ← image_compl_eq (f := ⇑k) k.bijective]
    exact hn.image k k.continuous.continuousOn
  · have hc : Surface.LoopHomotopic (fun t => x (ε * t)) fun _ => z :=
      hh.symm.trans (Surface.LoopHomotopic.of_homotopic hz (fun _ => rfl) fun _ => rfl)
    have hc' := hc.comp_mul hε
    rcases hε with rfl | rfl <;> simpa using hc'

end Connected

variable {M : BordismB.ClosedOrientedManifold 2}

/-- **Circles crossing once in one component** of a closed surface are carried to one another up
to homotopy and reversal by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_sameCircle {γ δ γ₀ δ₀ : C(Circle, M.carrier)} (hγ : IsEmbedding γ)
    (hδ : IsEmbedding δ) (hγ₀ : IsEmbedding γ₀) (hδ₀ : IsEmbedding δ₀)
    (h : Surface.CrossOnce (range γ) (range δ)) (h₀ : Surface.CrossOnce (range γ₀) (range δ₀))
    (hc : γ₀ 1 ∈ connectedComponent (γ 1)) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier, M.orientation.Preserves M.orientation φ ∧
      SameCircle ((φ.toHomeomorph : C(M.carrier, M.carrier)).comp γ) γ₀ ∧
      SameCircle ((φ.toHomeomorph : C(M.carrier, M.carrier)).comp δ) δ₀ := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  let U : TopologicalSpace.Opens M.carrier :=
    ⟨connectedComponent (γ 1), isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hcc : ∀ (α : C(Circle, M.carrier)), α 1 ∈ connectedComponent (γ 1) → ∀ u, α u ∈ U :=
    fun α hα u => by
      show α u ∈ connectedComponent (γ 1)
      rw [connectedComponent_eq hα]
      exact (isPreconnected_range α.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩
  have hmeet : ∀ {α β : C(Circle, M.carrier)}, Surface.CrossOnce (range α) (range β) →
      α 1 ∈ connectedComponent (γ 1) → β 1 ∈ connectedComponent (γ 1) := fun {α β} hαβ hα => by
    obtain ⟨φ, -, hp, -, -⟩ := hαβ
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hp.ge rfl
    rw [connectedComponent_eq (hv.trans hu.symm ▸ hcc α hα u : β v ∈ connectedComponent (γ 1))]
    exact (isPreconnected_range β.continuous).subset_connectedComponent ⟨v, rfl⟩ ⟨1, rfl⟩
  let j : C(U, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hres : ∀ α : C(Circle, M.carrier), IsEmbedding α → α 1 ∈ connectedComponent (γ 1) →
      ∃ α' : C(Circle, U), IsEmbedding α' ∧ j.comp α' = α := fun α hα hα1 =>
    ⟨⟨fun u => ⟨α u, hcc α hα1 u⟩, α.continuous.subtype_mk _⟩, hα.codRestrict _ _, rfl⟩
  obtain ⟨γ', hγ', eγ⟩ := hres γ hγ mem_connectedComponent
  obtain ⟨δ', hδ', eδ⟩ := hres δ hδ (hmeet h mem_connectedComponent)
  obtain ⟨γ₀', hγ₀', eγ₀⟩ := hres γ₀ hγ₀ hc
  obtain ⟨δ₀', hδ₀', eδ₀⟩ := hres δ₀ hδ₀ (hmeet h₀ hc)
  have hcross : ∀ {α β : C(Circle, U)}, Surface.CrossOnce (range (j.comp α)) (range (j.comp β)) →
      Surface.CrossOnce (range α) (range β) := fun {α β} hαβ => by
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp] at hαβ
    exact hαβ.of_image U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_diffeomorph_sameCircle_of_connected
    (M.orientation.restrictOpens U) hγ' hδ' hγ₀' hδ₀'
    (hcross (by rwa [eγ, eδ])) (hcross (by rwa [eγ₀, eδ₀]))
  obtain ⟨φ, hφ, hφU, -⟩ := Manifold.exists_diffeomorph_extend_opens_preserves Φ hΦ
    isCompact_univ fun p hp => absurd (mem_univ p) hp
  have key : ∀ {α β : C(Circle, U)}, SameCircle ((Φ.toHomeomorph : C(U, U)).comp α) β →
      SameCircle ((φ.toHomeomorph : C(M.carrier, M.carrier)).comp (j.comp α)) (j.comp β) :=
    fun {α β} hαβ => by
      have e : (φ.toHomeomorph : C(M.carrier, M.carrier)).comp (j.comp α) =
          j.comp ((Φ.toHomeomorph : C(U, U)).comp α) := ContinuousMap.ext fun u => hφU (α u)
      exact e ▸ hαβ.map j
  exact ⟨φ, hφ, eγ ▸ eγ₀ ▸ key h1, eδ ▸ eδ₀ ▸ key h2⟩

end BordismPresentation.CrossingPair
