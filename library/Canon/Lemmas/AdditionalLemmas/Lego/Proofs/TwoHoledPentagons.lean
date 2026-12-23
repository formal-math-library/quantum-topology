/-
The labels of curves of a torus with two holes cancel round pentagons.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.HomotopicCurves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PuncturedModel
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledExchange
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledFusion
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledGluing
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledIdentity
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledLongitude
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledLoops
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPentagon
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledTwists

/-!
# Pentagons in a torus with two holes

Let two disjoint curves of a torus with two holes be crossed once each by a third one.  They are the
curves of a standard marking in which the third one is the closed seam.  The relation of the twists,
the half twist and the exchange gives nine moves which lead round through this marking, and the
curves which these moves keep are the given ones.  So their labels cancel round the pentagon.

## Main results

* `AdditionalLemmas.Lego.hasCurve_of_homotopic`: the image of a curve under a homeomorphism.
* `AdditionalLemmas.Lego.IsEssentialLabel.isPentagonal`: the labels cancel round pentagons.
-/

open Set Surface Surface.Planar StableMappingClass
open BordismPresentation BordismPresentation.CurveComplex BordismPresentation.Markings
open Path.Homotopic.Quotient (trans_assoc trans_symm_trans symm_trans_eq symm_symm_eq)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

section Images

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {g n : ℕ} {h : S ≃ₜ S}

/-- Homeomorphisms which preserve orientation and the marked points carry standard markings to
standard markings. -/
theorem exists_isImage (hS : IsOfType S g n 0) (ho : PreservesInside X.orientation X.orientation h)
    (hm : h '' X.markedPoints = X.markedPoints) (M : StandardMarking X) :
    ∃ N : StandardMarking X, Marking.IsImage h M.1 N.1 :=
  have hπ := isInnerModel_homeomorph hS h ho hm M.1
  ⟨pushStd hπ M.2 M, push_interior hπ M.1⟩

variable [T2Space S] [CompactSpace S] {P : Finset (standard 1)} [CompactSpace (standard 1)]
  {e : puncturedTorus P ≃ₜ ↥(I.interior S)}

/-- **Images of curves.**  If a homeomorphism carries a curve of a marking to one homotopic to `Z`,
then the image of the marking has the curve `Z`. -/
theorem hasCurve_of_homotopic (hS : IsOfType S 1 n 0) {M N : StandardMarking X}
    (hN : Marking.IsImage h M.1 N.1) {ρ δ : C(Circle, S)} (hρ : Function.Injective ρ)
    (hδ : Function.Injective δ) (hc : range ρ ∈ M.1.curves)
    {Z : {C : Set (puncturedTorus P) // IsEssentialCurve C}} (hZ : range δ = place e Z.1)
    (hh : ((h : C(S, S)).comp ρ).Homotopic δ) : HasCurve e (cls N) Z := by
  have hr : range ((h : C(S, S)).comp ρ) = h '' range ρ := range_comp h ρ
  have hc' : range ((h : C(S, S)).comp ρ) ∈ N.1.curves := by
    rw [hr, hN.1]
    exact mem_image_of_mem _ hc
  obtain ⟨D, hD⟩ := exists_place (e := e) hS hc'
  exact ⟨N, D, rfl, hD ▸ hc', classOf_eq_of_homotopic (h.injective.comp hρ) hδ hD.symm hZ hh⟩

end Images

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {D : Set (Set S)} {V c : Set S}
  {f : Bool → ℂ → S} {σ τ υ : S ≃ₜ S}

/-- The closed seam lies in the closed pairs of pants. -/
theorem longitude_subset : longitude ⊆ closedPants := fun z hz => by
  rw [longitude, ← Path.range_segment] at hz
  obtain ⟨t, rfl⟩ := hz
  exact (leftRight t).2

namespace IsGluing

variable (hf : IsGluing X D V (!·) f)
include hf

/-- Images under the closed charts. -/
theorem image_map {i : Bool} {C : Set ℂ} (hC : C ⊆ closedPants) :
    hf.map i '' {z | (z : ℂ) ∈ C} = f i '' C :=
  Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hC hz⟩, hz, rfl⟩)

/-- The right hole of the second pair of pants is the left hole of the first one. -/
theorem image_right_eq : f false '' holeCircle 1 = f true '' holeCircle (-1) := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨z, hz, rfl⟩
  · have hz : ‖z - 1‖ = 1 / 2 := mem_sphere_iff_norm.1 hz
    exact ⟨_, mem_sphere_iff_norm.2 ((congrArg _ (sub_neg_eq_add _ _)).trans
      ((norm_mirror z).2.trans hz)), hf.map_mirror false z (.inl hz)⟩
  · have hz : ‖z + 1‖ = 1 / 2 := by simpa [holeCircle, mem_sphere_iff_norm] using hz
    exact ⟨_, mem_sphere_iff_norm.2 ((norm_mirror z).1.trans hz), hf.map_mirror true z (.inr hz)⟩

/-- **The half twist** of the pair of pants over the boundary circles, on three classes of paths. -/
theorem exists_mapClass_halfTwist {M : Marking X} {φ ψ : ℂ → S} (hφ : M.IsStandardChart φ)
    (hψ : M.IsStandardChart ψ) (hc : c ∈ M.curves) (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c)
    (hφo : ∀ z, ‖z‖ = 2 → φ z ∉ c)
    (hd : Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles))
    (hb : ∀ z, IsHole z → ψ z ∈ (𝓡∂ 2).boundary S) {Φ Ψ : C(closedPants, S)}
    (hΦφ : ∀ z : closedPants, Φ z = φ z) (hΨψ : ∀ z : closedPants, Ψ z = ψ z)
    (kl : Ψ left = hf.map true outer) (kr : Ψ right = hf.map false outer) (ko : Ψ outer = Φ outer)
    (kc : Φ left = Φ right)
    (u : hf.there = (mapClass Ψ kl ko (.mk leftOuter)).trans
      ((mapClass Φ rfl rfl (.mk rightOuter)).symm.trans
        ((mapClass Φ kc rfl (.mk leftOuter)).trans (mapClass Ψ kr ko (.mk rightOuter)).symm)))
    (v : hf.back = (mapClass Ψ kl kr (.mk leftRight)).symm)
    (r : rightTail (hf.map true) = (mapClass Ψ kl ko (.mk leftOuter)).trans
      ((rightTail Φ).trans (mapClass Ψ kl ko (.mk leftOuter)).symm))
    (R : mapClass Ψ kr kr (.mk rightLoop) = (rim (hf.map false)).symm)
    (hσψ : ∀ z ∈ holedDisc 2 pantsHoles, σ (ψ z) = ψ (halfTwist z))
    (hσ : ∀ x ∉ ψ '' holedDisc 2 pantsHoles, σ x = x) :
    ∃ hσi : ∀ i, σ (hf.map i outer) = hf.map (!i) outer,
      mapClass (σ : C(S, S)) (hσi true) (hσi false) hf.there =
        hf.back.trans (hf.there.trans ((rim (hf.map false)).symm.trans hf.back)) ∧
      mapClass (σ : C(S, S)) (hσi false) (hσi true) hf.back =
        hf.back.symm.trans (rim (hf.map false)) ∧
      mapClass (σ : C(S, S)) (hσi true) (hσi true) (rightTail (hf.map true)) =
        hf.back.trans ((rightTail (hf.map true)).trans hf.back.symm) := by
  have ho : ψ outerPoint = φ outerPoint := (hΨψ outer).symm.trans (ko.trans (hΦφ outer))
  have hσΨ : ∀ z, σ (Ψ z) = Ψ (halfTwistMap z) := fun z => by
    rw [hΨψ, hσψ _ z.2, hΨψ]
    rfl
  refine ⟨?_, hf.mapClass_halfTwist kl kr ko kc u v r R _ hσΨ fun z => ?_⟩
  · rintro (_ | _)
    · rw [← kr, hσΨ, halfTwistMap_right, kl]
      rfl
    · rw [← kl, hσΨ, halfTwistMap_left, kr]
      rfl
  · rw [hΦφ]
    have key : φ z ∈ φ '' openHoledDisc 2 pantsHoles ∪ c → σ (φ z) = φ z := fun h => hσ _ (by
      rintro ⟨w, hw, e⟩
      exact apply_notMem_piece hφ.1 hψ.1 hc (hφo _ norm_outer) hd hb ho hw (e ▸ h))
    rcases open_or_outer_or_hole z.2 with h | h | h
    · exact key (.inl (mem_image_of_mem φ h))
    · obtain ⟨w, hw, e⟩ := (image_outer_eq hφ.1 hψ.1 ho).superset
        (mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 h))
      rw [← e, hσψ _ (circle_subset outer_mem_circles hw),
        halfTwist_outer (mem_sphere_zero_iff_norm.1 hw).ge]
    · refine key (.inr ?_)
      rcases h with h | h
      · exact hh 1 (by simp [pantsHoles]) ▸ mem_image_of_mem φ (mem_sphere_iff_norm.2 h)
      · exact hh (-1) (by simp [pantsHoles]) ▸
          mem_image_of_mem φ (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add]))

/-- The right hole as a loop. -/
theorem exists_holeLoop : ∃ ρ : C(Circle, S), Function.Injective ρ ∧
    range ρ = f true '' holeCircle 1 ∧
      ∀ t : unitInterval, ρ (Circle.exp (2 * Real.pi * t)) = hf.map true (rightLoop t) := by
  obtain ⟨ρ, hρ, hρr, hρt⟩ := hf.isDouble.exists_holeLoop true
  refine ⟨ρ, hρ, ?_, hρt⟩
  rw [← hf.image_map (C := holeCircle 1) (circle_subset right_mem_circles), hρr]
  simp only [holeCircle, mem_sphere_iff_norm]

variable [T2Space S] [CompactSpace S] {P : Finset (standard 1)} [CompactSpace (standard 1)]
  {e : puncturedTorus P ≃ₜ ↥((𝓡∂ 2).interior S)} {M N : StandardMarking X}
  {C : {C : Set (puncturedTorus P) // IsEssentialCurve C}}

/-- **The right hole** is kept up to isotopy by a homeomorphism which keeps its loop. -/
theorem hasCurve_hole (hS : IsOfType S 1 2 0) (hσ : σ (hf.map true outer) = hf.map false outer)
    (h : mapClass (σ : C(S, S)) hσ hσ (rightTail (hf.map true)) =
      hf.back.trans ((rightTail (hf.map true)).trans hf.back.symm))
    (hc : f true '' holeCircle 1 ∈ M.1.curves) (hC : f true '' holeCircle 1 = place e C.1)
    (hN : Marking.IsImage σ M.1 N.1) : HasCurve e (cls N) C := by
  obtain ⟨ρ, hρ, hρr, hρt⟩ := hf.exists_holeLoop
  refine hasCurve_of_homotopic hS hN hρ hρ (hρr ▸ hc) (hρr.trans hC)
    (homotopic_of_mapClass_rightTail (q := rightLoop.map (hf.map true).continuous) hρt hρt
      hσ (hf.back.trans (mapClass (hf.map true) rfl rfl (.mk rightOuter)).symm) ?_)
  rw [h, rightTail, mapClass_trans _ rfl, mapClass_trans _ rfl, mapClass_symm, symm_trans_eq,
    symm_symm_eq]
  simp only [trans_assoc]
  rfl

/-- **The closed seam** is the image of the right hole under a homeomorphism which carries the loop
of the latter to the two crossings, also after the exchange of the pairs of pants. -/
theorem hasCurve_seam (hS : IsOfType S 1 2 0)
    (hτ : ∀ i, ∀ z ∈ holedDisc 2 pantsHoles, τ (f i z) = f (!i) z)
    {k : homeoGroup X.orientation (∅ : Set S)} (hυ : ∀ x, υ x = τ ((k : S ≃ₜ S) x))
    (hk : hf.act k (rightTail (hf.map true)) = hf.there.trans hf.back)
    (hc : f true '' holeCircle 1 ∈ M.1.curves) (hC : ⋃ i, f i '' longitude = place e C.1)
    (hN : Marking.IsImage υ M.1 N.1) : HasCurve e (cls N) C := by
  obtain ⟨ρ, hρ, hρr, hρt⟩ := hf.exists_holeLoop
  obtain ⟨ζ, hζ, hζr, p, Q, hζt, hQ⟩ := hf.isDouble.exists_seamLoop fun i => (hf.isNext i).right_eq
  simp only [hf.image_map longitude_subset] at hζr
  have hτζ : range ((τ : C(S, S)).comp ζ) = place e C.1 := by
    have h : ∀ i, τ '' (f i '' longitude) = f (!i) '' longitude := fun i =>
      (image_image _ _ _).trans (image_congr fun z hz => hτ i z (longitude_subset hz))
    rw [← hC, ← Bool.involutive_not.surjective.iUnion_comp]
    exact (range_comp τ ζ).trans (by simp only [hζr, image_iUnion, h])
  refine hasCurve_of_homotopic hS hN hρ (δ := (τ : C(S, S)).comp ζ) (τ.injective.comp hζ)
    (hρr ▸ hc) hτζ ?_
  rw [show ((υ : S ≃ₜ S) : C(S, S)).comp ρ = (τ : C(S, S)).comp (((k : S ≃ₜ S) : C(S, S)).comp ρ)
    from ContinuousMap.ext fun t => hυ _]
  exact (ContinuousMap.Homotopic.refl _).comp
    (homotopic_of_mapClass_rightTail hρt hζt _ Q (hk.trans hQ))

end IsGluing

variable [T2Space S] [CompactSpace S] {P : Finset (standard 1)} [CompactSpace (standard 1)]
  [ConnectedSpace (puncturedTorus P)] {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  {e : puncturedTorus P ≃ₜ ↥((𝓡∂ 2).interior S)}
  {L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
    {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ}
  {G : {C : Set (puncturedTorus P) // IsEssentialCurve C} → StandardMarking X → Γ}

/-- **Pentagons.**  The labels of the curves of a torus with two holes cancel round pentagons. -/
theorem IsEssentialLabel.isPentagonal (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ)
    (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S 1 2 0) : IsPentagonal L := by
  intro x y z hxy hxz hyz X' Y Z hX hY hZ hne
  have hZi := isInnerCurve_place (e := e) Z.2
  -- the marking with the first two curves, and the fusion
  obtain ⟨N, f, hs, hf, hN, hr, hl, hfZ⟩ := exists_gluing_of_crossOnce (X := X) hS
    (isInnerCurve_place Y.2) (isInnerCurve_place X'.2)
    (compat_place e (by rw [hX, hY]; exact hxy.symm) hne.symm)
    (Z.2.1.image (Topology.IsEmbedding.subtypeVal.comp e.isEmbedding)) hZi.1
    (by rw [hY, hZ]; exact crossOnce_place e hyz) (by rw [hX, hZ]; exact crossOnce_place e hxz)
  rw [← hf.image_right_eq] at hl
  have hfZ : ⋃ i, f i '' longitude = place e Z.1 :=
    (iSup_bool_eq (f := fun i => f i '' _)).trans hfZ
  obtain ⟨M, φ, ψ, Φ, Ψ, hNM, hφ, hψ, hc, hh, hφo, hm, hd, hψl, hψr, hΦφ, hΨψ, kl, kr, ko, kc,
    u, v, r, R⟩ := hf.exists_fusion hs
  have hb : ∀ z, IsHole z → ψ z ∈ (𝓡∂ 2).boundary S := by
    have h : ∀ {w : ℂ}, ‖w‖ = 1 / 2 → ‖-4 * conj w‖ = 2 := fun h => by
      rw [norm_mul, RCLike.norm_conj, h]
      norm_num
    rintro z (hz | hz)
    exacts [hψr z hz ▸ hf.outer_mem _ _ (h hz), hψl z hz ▸ hf.outer_mem _ _ (h hz)]
  -- the homeomorphisms and their relation
  obtain ⟨σ, τ, κ, hσψ, hσ, hσo, hσm, hσM, hτf, hτo, hτm, hτN, hκ⟩ :=
    hf.exists_halfTwist_exchange hS hs hψ hψl hψr
  obtain ⟨hσi, σ₁, σ₂, σ₃⟩ := hf.exists_mapClass_halfTwist hφ hψ hc hh hφo hd hb hΦφ hΨψ kl kr ko
    kc u v r R hσψ hσ
  obtain ⟨A, hA, -⟩ := hf.exists_rightTwist true
  obtain ⟨A', hA', -⟩ := hf.exists_rightTwist false
  obtain ⟨B, hB, -, B₁, B₂, B₃⟩ := hf.exists_longitudeTwist hφ hψ hc hh hφo hm hd hb hΦφ hΨψ kl kr
    ko kc u v r
  obtain ⟨A₁, A₂, A₃⟩ := hf.act_twist_true hS hA
  obtain ⟨A₁', A₂', A₃'⟩ := hf.act_twist_false hS hA'
  have he := hf.mk_mul_eq hS A₁ A₂ A₃ B₁ B₂ B₃ A₁' A₂' A₃' (fun i z => hτf i z z.2) hκ hσi σ₁ σ₂ σ₃
  have hs₁ : hf.act (A * B * A) (rightTail (hf.map true)) = hf.there.trans hf.back := by
    simp only [IsGluing.act_mul, IsGluing.act_trans, A₁, A₂, A₃, B₃, trans_assoc, trans_symm_trans]
  generalize hsdef : A * B * A = s at he hs₁
  -- the images of the markings
  have hk : ∀ {υ : S ≃ₜ S}, PreservesInside X.orientation X.orientation υ →
      υ '' X.markedPoints = X.markedPoints → ∀ (k : homeoGroup X.orientation (∅ : Set S))
        (M : StandardMarking X), ∃ M' : StandardMarking X,
          Marking.IsImage (υ * (k : S ≃ₜ S)) M.1 M'.1 := fun ho hm k M => by
    obtain ⟨M', h⟩ := exists_isImage hS ho hm (imageStd k M)
    exact ⟨M', (isImage_imageMarking k M.1).trans h⟩
  obtain ⟨M₀, h₀⟩ := exists_isImage hS hσo hσm M
  obtain ⟨M₁, h₁⟩ := hk hσo hσm s M
  obtain ⟨M₂, h₂⟩ := hk hσo hσm s N
  obtain ⟨M₃, h₃⟩ := hk hσo hσm (s * A'⁻¹) N
  obtain ⟨M₄, h₄⟩ := hk hτo hτm s N
  obtain ⟨M₅, h₅⟩ := hk hτo hτm s M
  obtain ⟨M₆, h₆⟩ := exists_isImage hS hτo hτm M
  have hcN : f true '' holeCircle 1 ∈ N.1.curves := by
    rw [hN, hr]
    exact .inl rfl
  have hcN' : f false '' holeCircle 1 ∈ N.1.curves := by
    rw [hN, hl]
    exact .inr rfl
  have hsp := spells_twoHoled hS hNM hcN hc hcN' hφ hh hA hB hA' (congrArg _ hsdef.symm) hσo hσm
    hτo hτm hκ he hσM hτN h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have hp := hθ.relator (hS.interior (𝓡∂ 2) X.finrank_eq_two) .torus_two_holes (M := M₀)
    (L := [M₁, M₂, M₃, M₄, M₅, M₆, N, M, M₀])
    (fun _ _ _ _ => agreeOutside_interior (isConnected_interior X hS) _ _) hsp rfl
  simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.prod_cons, List.prod_nil, mul_one] at hp
  -- the curves
  have hinv : ∀ {k : homeoGroup X.orientation (∅ : Set S)},
      hf.act k (rightTail (hf.map true)) = rightTail (hf.map true) →
        hf.act k⁻¹ (rightTail (hf.map true)) = rightTail (hf.map true) := fun {k} h => by
    conv_lhs => rw [← h]
    exact (hf.act_mul (i := true) (j := true)).symm.trans (by rw [inv_mul_cancel, hf.act_one])
  have hs₂ : hf.act (κ * s) (rightTail (hf.map true)) = hf.there.trans hf.back := by
    refine (mapClass_eq_of_mk_eq he (hf.map_outer_mem true) (hf.map_outer_mem true) _ _ _ _ _).trans
      (show hf.act (s * A⁻¹ * A') (rightTail (hf.map true)) = _ from ?_)
    rw [hf.act_mul, hf.act_mul, A₃', hinv A₃, hs₁]
  have hs₃ : hf.act (κ * (s * A'⁻¹)) (rightTail (hf.map true)) = hf.there.trans hf.back := by
    rw [← mul_assoc, hf.act_mul, hinv A₃', hs₂]
  have hσκ : ∀ (k : homeoGroup X.orientation (∅ : Set S)) (x : S),
      (σ * (k : S ≃ₜ S)) x = τ (((κ * k : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) x) :=
    fun k x => (hκ _).symm
  have hy : ∀ a ∈ [cls N, cls M, cls M₀], HasCurve e a Y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨N, Y, rfl, hr ▸ hcN, rfl⟩, ⟨M, Y, rfl, hr ▸ hc, rfl⟩,
      hf.hasCurve_hole hS (hσi true) σ₃ hc hr h₀⟩
  have hz : ∀ a ∈ [cls M₁, cls M₂, cls M₃, cls M₄, cls M₅], HasCurve e a Z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hf.hasCurve_seam hS hτf (hσκ s) hs₂ hc hfZ h₁,
      hf.hasCurve_seam hS hτf (hσκ s) hs₂ hcN hfZ h₂,
      hf.hasCurve_seam hS hτf (hσκ _) hs₃ hcN hfZ h₃,
      hf.hasCurve_seam hS hτf (fun _ => rfl) hs₁ hcN hfZ h₄,
      hf.hasCurve_seam hS hτf (fun _ => rfl) hs₁ hc hfZ h₅⟩
  have hx : ∀ a ∈ [cls M₆, cls N], HasCurve e a X' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨M₆, X', rfl, ?_, rfl⟩, ⟨N, X', rfl, hl ▸ hcN', rfl⟩⟩
    rw [h₆.1, ← hl]
    exact ⟨_, hc, (image_image _ _ _).trans (image_congr fun z hz =>
      hτf true z (circle_subset right_mem_circles hz))⟩
  obtain ⟨C, D, hYC, hCZ, hXD, hDZ, h⟩ := hG.mul_eq_of_moves hθ h4 hS (by norm_num) hsp.isChain
    (by simpa only [mul_assoc] using hp) hy hz hx
  exact exists_pentagon_of_near hG.isCocycle hxz hyz hX hY hZ (by rw [hX, hY]; exact hxy) hYC hCZ
    hXD hDZ h

end AdditionalLemmas.Lego
