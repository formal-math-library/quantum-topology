/-
The discs and the retraction at the ends of a strand.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandStage

/-!
# The frame at a strand

In the surface of a stage the discs at the ends of the strands are planes about their centres.
Off the centres of the discs at some arcs the surface retracts onto the surface of the stage with
these arcs not filled.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_retract_discs`
* `CyclicSurgery.TubedPosition.SolidParam.exists_capDiscs`, `exists_capDiscs_of_clopen`
-/

open Set Function Metric Topology FundamentalGroup
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

/-- A loop is null after a map at a name of the image if it is null after the map. -/
theorem mapOfEq_eq_one_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {x : X} {y : Y} (h : f x = y) {c : FundamentalGroup X x} :
    mapOfEq f h c = 1 ↔ FundamentalGroup.map f x c = 1 := by
  subst h
  rw [mapOfEq_rfl_apply]

/-- A map onto the group at the image is onto the group at any name of the image. -/
theorem surjective_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {x : X} {y : Y} (h : f x = y) (hs : Surjective (FundamentalGroup.map f x)) :
    Surjective (mapOfEq f h) := by
  subst h
  intro c
  obtain ⟨d, hd⟩ := hs c
  exact ⟨d, (mapOfEq_rfl_apply f d).trans hd⟩

/-- Renaming the set of values does not change them. -/
theorem coe_trans_setCongr {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {A B : Set W}
    (Φ : X ≃ₜ A) (h : A = B) (p : X) : ((Φ.trans (Homeomorph.setCongr h)) p : W) = Φ p :=
  rfl

namespace TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  {P : TubedPosition W} (E : P.SolidParam) (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))

include hW hflat in
/-- **The retraction off the centres.** -/
theorem exists_retract_discs {A B : Set Circle} (hU : IsArcs P.num (A ∪ B)) :
    ∃ e : C(↥(E.stageSurface (A ∪ B) \ E.centres B), E.stageSurface A),
      (∀ y : ↥(E.stageSurface (A ∪ B) \ E.centres B),
        (y : W) ∉ E.hat '' (ball 0 1 ×ˢ caps P B) → (e y : W) = y) ∧
      ∀ y : ↥(E.stageSurface (A ∪ B) \ E.centres B), (y : W) ∈ E.hat '' (ball 0 1 ×ˢ caps P B) →
        (e y : W) ∈ E.hat '' (sphere 0 1 ×ˢ caps P B) := by
  obtain ⟨h, hh, hhe, hho⟩ := E.exists_capSectors hU hW hflat subset_union_right
    (subset_refl (E.stageSurface (A ∪ B))) (by
      rintro _ ⟨⟨z, θ⟩, ⟨-, hθ⟩, rfl⟩
      exact E.hat_cap_mem_stageSurface ⟨.inr hθ.1, hθ.2⟩ z)
  obtain ⟨r, hr, H, hHr, -⟩ := FundamentalGroup.Sector.exists_retraction hhe hho
  have hball : ∀ y : E.stageSurface (A ∪ B),
      y ∈ h '' {p | ‖p.1.1‖ < 1} ↔ (y : W) ∈ E.hat '' (ball 0 1 ×ˢ caps P B) := fun y => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨mem_ball_zero_iff.2 hp, p.2.2⟩, (hh p).symm⟩
    · rintro ⟨⟨z, θ⟩, ⟨hz, hθ⟩, e⟩
      exact ⟨⟨(z, θ), ball_subset_closedBall hz, hθ⟩, mem_ball_zero_iff.1 hz,
        Subtype.ext ((hh _).trans e)⟩
  have hmem : ∀ y : ↥(E.stageSurface (A ∪ B) \ E.centres B),
      (⟨y, y.2.1⟩ : E.stageSurface (A ∪ B)) ∈ FundamentalGroup.Sector.coreless h := by
    rintro y ⟨p, hp, e⟩
    exact y.2.2 ⟨p, ⟨hp, p.2.2⟩, (hh p).symm.trans (congrArg Subtype.val e)⟩
  let a : C(↥(E.stageSurface (A ∪ B) \ E.centres B), FundamentalGroup.Sector.coreless h) :=
    ⟨fun y => ⟨⟨y, y.2.1⟩, hmem y⟩, by fun_prop⟩
  have hout : ∀ x : FundamentalGroup.Sector.outside h, ((x.1 : _) : W) ∈ E.stageSurface A := by
    rintro ⟨⟨y, hy⟩, hyo⟩
    by_cases hyr : y ∈ range E.hat
    swap
    · exact (E.mem_stageSurface_iff_of_notMem_range hyr).2
        ((E.mem_stageSurface_iff_of_notMem_range hyr).1 hy)
    obtain ⟨⟨z, θ⟩, rfl⟩ := hyr
    have hnb : ¬ (‖z‖ < 1 ∧ θ ∈ caps P B) := fun hb =>
      hyo ((hball _).2 ⟨(z, θ), ⟨mem_ball_zero_iff.2 hb.1, hb.2⟩, rfl⟩)
    rw [E.hat_mem_stageSurface] at hy ⊢
    rcases hy with h1 | ⟨h1, h2⟩ | ⟨h1, h2 | h2, h3⟩
    · exact .inl h1
    · exact .inr (.inl ⟨h1, h2.1, fun h => h2.2 (.inl h)⟩)
    · exact .inr (.inr ⟨h1, h2, h3⟩)
    · exact .inl ⟨not_lt.1 fun hlt => hnb ⟨hlt, h2, h3⟩, h3⟩
  refine ⟨⟨fun y => ⟨((r (a y)).1 : W), hout _⟩, by fun_prop⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have hyo : (⟨y, y.2.1⟩ : E.stageSurface (A ∪ B)) ∈ FundamentalGroup.Sector.outside h :=
      fun hc => hy ((hball _).1 hc)
    exact congrArg (fun q : FundamentalGroup.Sector.outside h => ((q.1 : _) : W))
      (hr ⟨_, hyo⟩)
  · obtain ⟨q, -, hq⟩ := (hball ⟨y, y.2.1⟩).2 hy
    have h1 := hHr 0 (a y) ⟨q, hq⟩
    rw [H.apply_zero] at h1
    obtain ⟨p, hp⟩ := h1
    have hpo : h p ∈ FundamentalGroup.Sector.outside h := hp.symm ▸ (r (a y)).2
    refine ⟨p, ⟨mem_sphere_zero_iff_norm.2
      ((FundamentalGroup.Sector.apply_mem_outside_iff hhe p).1 hpo), p.2.2⟩, ?_⟩
    exact (hh p).symm.trans (congrArg Subtype.val hp)

include hW hflat in
/-- **The discs about the centres** in a part of the surface that is open and closed in it. -/
theorem exists_capDiscs_of_clopen {U B : Set Circle} (hU : IsArcs P.num U) (hBU : B ⊆ U)
    {C : Set W} (hC : C ⊆ E.stageSurface U) (hCc : IsClosed C)
    (hrest : IsClosed (E.stageSurface U \ C)) {X : Type}
    [TopologicalSpace X] (Φ : X ≃ₜ C) {R : Set X}
    (hR : ∀ p, p ∈ R ↔ (Φ p : W) ∈ E.centres B) :
    ∃ d : X → ℂ → X, (∀ p ∈ R, IsOpenEmbedding (d p)) ∧ (∀ p ∈ R, d p 0 = p) ∧
      (∀ p ∈ R, range (d p) ∩ R ⊆ {p}) ∧
      (∀ p ∈ R, ∀ p' ∈ R, p ≠ p' → Disjoint (range (d p)) (range (d p'))) ∧
      ∀ p, ∀ θ ∈ caps P B, (Φ p : W) = E.hat (0, θ) → ∀ w, (Φ (d p w) : W) = E.hat (w, θ) := by
  classical
  have hsub : ∀ θ ∈ caps P B, θ ∈ caps P U := fun θ hθ => ⟨hBU hθ.1, hθ.2⟩
  have hi : IsOpenEmbedding (Set.inclusion hC) := by
    refine ⟨IsEmbedding.inclusion hC, ?_⟩
    rw [Set.range_inclusion, show {x : E.stageSurface U | (x : W) ∈ C} =
      Subtype.val ⁻¹' (E.stageSurface U \ C)ᶜ by ext x; simp]
    exact hrest.isOpen_compl.preimage continuous_subtype_val
  have hmem : ∀ θ ∈ caps P B, E.hat (0, θ) ∈ C → ∀ w, E.hat (w, θ) ∈ C :=
    fun θ hθ h w => E.hat_mem_of_clopen hCc hrest (hsub θ hθ) h w
  have hang : ∀ p ∈ R, ∃ θ ∈ caps P B, (Φ p : W) = E.hat (0, θ) := fun p hp => by
    obtain ⟨⟨z, θ⟩, ⟨rfl : z = 0, hθ⟩, e⟩ := (hR p).1 hp
    exact ⟨θ, hθ, e.symm⟩
  let d : X → ℂ → X := fun p w =>
    if hp : ∃ θ ∈ caps P B, (Φ p : W) = E.hat (0, θ) then
      Φ.symm ⟨E.hat (w, hp.choose),
        hmem _ hp.choose_spec.1 (hp.choose_spec.2 ▸ (Φ p).2) w⟩ else p
  have hd : ∀ p, ∀ θ (hθ : θ ∈ caps P B) (e : (Φ p : W) = E.hat (0, θ)),
      d p = Φ.symm ∘ fun w => (⟨E.hat (w, θ), hmem θ hθ (e ▸ (Φ p).2) w⟩ : C) :=
    fun p θ hθ e => by
    have hp : ∃ θ ∈ caps P B, (Φ p : W) = E.hat (0, θ) := ⟨θ, hθ, e⟩
    have he : hp.choose = θ := congrArg Prod.snd
      (E.isOpenEmbedding_hat.injective (hp.choose_spec.2.symm.trans e))
    funext w
    rw [show d p w = Φ.symm ⟨E.hat (w, hp.choose),
      hmem _ hp.choose_spec.1 (hp.choose_spec.2 ▸ (Φ p).2) w⟩ from dif_pos hp]
    exact congrArg Φ.symm (Subtype.ext (by show E.hat _ = E.hat _; rw [he]))
  have hcentre : ∀ p, ∀ θ (hθ : θ ∈ caps P B) (e : (Φ p : W) = E.hat (0, θ)),
      Φ.symm ⟨E.hat (0, θ), hmem θ hθ (e ▸ (Φ p).2) 0⟩ = p := fun p θ hθ e =>
    Φ.symm_apply_eq.2 (Subtype.ext e.symm)
  have hdis : ∀ p ∈ R, ∀ p' ∈ R, p ≠ p' → Disjoint (range (d p)) (range (d p')) := by
    intro p hp p' hp' hne
    obtain ⟨θ, hθ, e⟩ := hang p hp
    obtain ⟨η, hη, e'⟩ := hang p' hp'
    rw [hd p θ hθ e, hd p' η hη e', range_comp, range_comp]
    refine disjoint_image_of_injective Φ.symm.injective (disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
      hne (Φ.injective (Subtype.ext (e.trans (Eq.trans ?_ e'.symm)))))
    rw [show θ = η from congrArg Prod.snd
      (E.isOpenEmbedding_hat.injective (congrArg Subtype.val (hz.trans hw.symm)))]
  refine ⟨d, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, hdis, fun p θ hθ e w => ?_⟩
  · obtain ⟨θ, hθ, e⟩ := hang p hp
    rw [hd p θ hθ e]
    exact Φ.symm.isOpenEmbedding.comp
      (IsOpenEmbedding.of_comp _ hi (E.isOpenEmbedding_capDisc hU hW hflat (hsub θ hθ)))
  · obtain ⟨θ, hθ, e⟩ := hang p hp
    rw [hd p θ hθ e]
    exact hcentre p θ hθ e
  · rintro q ⟨hq, hqR⟩
    by_contra hne
    obtain ⟨η, hη, e⟩ := hang q hqR
    refine disjoint_left.1 (hdis p hp q hqR fun h => hne h.symm) hq ⟨0, ?_⟩
    rw [hd q η hη e]
    exact hcentre q η hη e
  · rw [hd p θ hθ e, Function.comp_apply, Homeomorph.apply_symm_apply]

include hW hflat in
/-- **The discs about the centres.** -/
theorem exists_capDiscs {U B : Set Circle} (hU : IsArcs P.num U) (hBU : B ⊆ U) {X : Type}
    [TopologicalSpace X] (Φ : X ≃ₜ E.stageSurface U) {R : Set X}
    (hR : ∀ p, p ∈ R ↔ (Φ p : W) ∈ E.centres B) :
    ∃ d : X → ℂ → X, (∀ p ∈ R, IsOpenEmbedding (d p)) ∧ (∀ p ∈ R, d p 0 = p) ∧
      (∀ p ∈ R, range (d p) ∩ R ⊆ {p}) ∧
      (∀ p ∈ R, ∀ p' ∈ R, p ≠ p' → Disjoint (range (d p)) (range (d p'))) ∧
      ∀ p, ∀ θ ∈ caps P B, (Φ p : W) = E.hat (0, θ) → ∀ w, (Φ (d p w) : W) = E.hat (w, θ) :=
  E.exists_capDiscs_of_clopen hW hflat hU hBU subset_rfl
    (E.frontier_stage hU hflat ▸ isClosed_frontier) (by simp) Φ hR

end TubedPosition.SolidParam

end CyclicSurgery

end
