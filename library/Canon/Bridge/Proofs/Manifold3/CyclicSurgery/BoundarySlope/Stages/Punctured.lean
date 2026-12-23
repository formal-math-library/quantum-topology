/-
The punctured levels of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Push
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.RadialPuncture
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Surface
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture

/-!
# Punctured levels

Taking the closed bands of some unfilled tubes out of the surface of a stage leaves the surface of
the stage with these tubes filled less the centres of their meridian discs.

## Main definitions

* `CyclicSurgery.TubedPosition.SolidParam.caps`, `centres`: the angles and the centres of the
  meridian discs that border some sectors.
* `CyclicSurgery.TubedPosition.SolidParam.capDisc`: such a disc, with the straight surface beyond
  its rim, as a plane in the surface of the stage.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_punctured_homeomorph`
-/

open Set Function Metric Topology

noncomputable section

namespace CyclicSurgery.TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] {P : TubedPosition W} (E : P.SolidParam)
  {A B : Set Circle}

variable (P) in
/-- The angles of the meridian discs that border the sectors over a set of angles. -/
def caps (B : Set Circle) : Set Circle := {θ | θ ∈ B ∧ ((θ : ℂ) ^ P.num).im = 0}

theorem finite_caps (B : Set Circle) : (caps P B).Finite :=
  (finite_zeroAngles P.num_pos).subset fun _ h => h.2

/-- The centres of these discs. -/
def centres (B : Set Circle) : Set W := E.hat '' ({0} ×ˢ caps P B)

theorem hat_cap_mem_stageSurface {θ : Circle} (hθ : θ ∈ caps P A) (w : ℂ) :
    E.hat (w, θ) ∈ E.stageSurface A := by
  rw [E.hat_mem_stageSurface]
  rcases le_total ‖w‖ 1 with h | h
  exacts [.inr (.inr ⟨h, hθ⟩), .inl ⟨h, hθ.2⟩]

/-- A meridian disc bordering a filled sector, with the straight surface beyond it, as a plane in
the surface of the stage. -/
def capDisc {θ : Circle} (hθ : θ ∈ caps P A) (w : ℂ) : E.stageSurface A :=
  ⟨E.hat (w, θ), E.hat_cap_mem_stageSurface hθ w⟩

variable [T2Space W] [SecondCountableTopology W] (hA : IsArcs P.num A) (hB : IsArcs P.num B)
  (hAB : Disjoint A B) (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))

section Disc

include hA hW hflat

/-- The discs are open in the surface. -/
theorem isOpenEmbedding_capDisc {θ : Circle} (hθ : θ ∈ caps P A) :
    IsOpenEmbedding (E.capDisc hθ) := by
  have hc : Continuous (E.capDisc hθ) :=
    (E.isOpenEmbedding_hat.continuous.comp (by fun_prop)).subtype_mk _
  have hi : Injective (E.capDisc hθ) := fun z w h =>
    congrArg Prod.fst (E.isOpenEmbedding_hat.injective (congrArg Subtype.val h))
  exact .of_continuous_injective_isOpenMap hc hi fun U hU =>
    Canon.isOpen_image_of_planeCharts
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, trivial⟩)
      (E.hasPlaneCharts_stageSurface hA hW hflat) hU hc.continuousOn hi.injOn

omit hA hW hflat [T2Space W] [SecondCountableTopology W] in
/-- Discs at different angles are apart. -/
theorem disjoint_range_capDisc {θ η : Circle} (hθ : θ ∈ caps P A) (hη : η ∈ caps P A)
    (h : θ ≠ η) : Disjoint (range (E.capDisc hθ)) (range (E.capDisc hη)) :=
  disjoint_left.2 fun _ ⟨_, hz⟩ ⟨_, hw⟩ => h (congrArg Prod.snd (E.isOpenEmbedding_hat.injective
    (congrArg Subtype.val (hz.trans hw.symm))))

end Disc

omit [T2Space W] [SecondCountableTopology W] in
/-- The surface of a stage less the bands over some unfilled arcs is the surface with these filled
less their meridian discs. -/
theorem stageSurface_diff_band (hB : IsArcs P.num B) (hAB : Disjoint A B) :
    E.stageSurface A \ E.band B =
      E.stageSurface (A ∪ B) \ E.hat '' (closedBall 0 1 ×ˢ caps P B) := by
  ext x
  by_cases hr : x ∈ range E.hat
  swap
  · have h1 : x ∉ E.band B := fun h => hr (image_subset_range _ _ h)
    have h2 : x ∉ E.hat '' (closedBall 0 1 ×ˢ caps P B) := fun h => hr (image_subset_range _ _ h)
    simp only [Set.mem_sdiff, h1, h2, not_false_iff, and_true,
      E.mem_stageSurface_iff_of_notMem_range hr]
  obtain ⟨⟨z, θ⟩, rfl⟩ := hr
  simp only [Set.mem_sdiff, E.hat_mem_stageSurface, E.hat_mem_band,
    E.isOpenEmbedding_hat.injective.mem_set_image, mem_prod, mem_closedBall_zero_iff, caps,
    mem_ofPred_eq, mem_union]
  by_cases hθB : θ ∈ B
  · have hθA : θ ∉ A := fun h => disjoint_left.1 hAB h hθB
    have hneg : θ ∈ negAngles P.num := hB.subset hθB
    simp only [hθB, hθA, hneg, not_false_iff, or_true, and_true, true_and, and_false, false_and,
      or_false, not_true]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact ⟨.inl h, fun h' => hne (le_antisymm h'.1 h.1)⟩
      · exact absurd h hne
    · rintro ⟨h | h, hne⟩
      · exact ⟨.inl h, fun h' => hne ⟨h'.le, h.2⟩⟩
      · exact absurd (h.resolve_left id) hne
  · simp only [hθB, or_false, false_and, and_false, not_false_iff, and_true]

include hA hB hAB hW hflat

/-- **The punctured level.**  The surface of a stage less the bands over some unfilled arcs is
the surface with these arcs filled less the centres of their discs, by a homeomorphism which
changes nothing off the discs of radius two. -/
theorem exists_punctured_homeomorph :
    ∃ Φ : ↥(E.stageSurface (A ∪ B) \ E.centres B) ≃ₜ ↥(E.stageSurface A \ E.band B),
      ∀ x : ↥(E.stageSurface (A ∪ B) \ E.centres B),
        (x : W) ∉ E.hat '' (closedBall 0 2 ×ˢ caps P B) → (Φ x : W) = x := by
  have := (finite_caps (P := P) B).to_subtype
  have hsub : ∀ θ : caps P B, (θ : Circle) ∈ caps P (A ∪ B) := fun θ => ⟨.inr θ.2.1, θ.2.2⟩
  let d : caps P B → ℂ → E.stageSurface (A ∪ B) := fun θ => E.capDisc (hsub θ)
  obtain ⟨h, hid⟩ := exists_homeomorph_compl_discs (d := d)
    (fun θ => E.isOpenEmbedding_capDisc (hA.union hB) hW hflat (hsub θ))
    fun θ η hne => E.disjoint_range_capDisc (hsub θ) (hsub η) fun e => hne (Subtype.ext e)
  have hdisc : ∀ (c : ℝ) (y : E.stageSurface (A ∪ B)),
      y ∈ ⋃ θ, d θ '' closedBall 0 c ↔ (y : W) ∈ E.hat '' (closedBall 0 c ×ˢ caps P B) :=
    fun c y => by
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨θ, w, hw, rfl⟩
        exact ⟨(w, θ), ⟨hw, θ.2⟩, rfl⟩
      · rintro ⟨⟨w, θ⟩, ⟨hw, hθ⟩, e⟩
        exact ⟨⟨θ, hθ⟩, w, hw, Subtype.ext e⟩
  have hpt : ∀ y : E.stageSurface (A ∪ B), y ∈ range (fun θ => d θ 0) ↔ (y : W) ∈ E.centres B :=
    fun y => by
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨(0, θ), ⟨rfl, θ.2⟩, rfl⟩
      · rintro ⟨⟨w, θ⟩, ⟨rfl : w = 0, hθ⟩, e⟩
        exact ⟨⟨θ, hθ⟩, Subtype.ext e⟩
  have heq := E.stageSurface_diff_band hB hAB
  let a : ↥(E.stageSurface (A ∪ B) \ E.centres B) ≃ₜ ↥((range fun θ => d θ 0)ᶜ) :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, fun h => x.2.2 ((hpt _).1 h)⟩
      invFun := fun x => ⟨x.1, x.1.2, fun h => x.2 ((hpt _).2 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let b : ↥((⋃ θ, d θ '' closedBall 0 1)ᶜ) ≃ₜ ↥(E.stageSurface A \ E.band B) :=
    { toFun := fun x => ⟨x.1, heq ▸ ⟨x.1.2, fun h => x.2 ((hdisc 1 _).2 h)⟩⟩
      invFun := fun x => ⟨⟨x, (heq.le x.2).1⟩, fun h => (heq.le x.2).2 ((hdisc 1 _).1 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(a.trans h.symm).trans b, fun x hx => ?_⟩
  have h2 : ∀ θ, (a x : E.stageSurface (A ∪ B)) ∉ d θ '' closedBall 0 2 :=
    fun θ hθ => hx ((hdisc 2 _).1 (mem_iUnion.2 ⟨θ, hθ⟩))
  let x' : ↥((⋃ θ, d θ '' closedBall 0 1)ᶜ) := ⟨(a x).1, fun h => by
    obtain ⟨θ, hθ⟩ := mem_iUnion.1 h
    exact h2 θ (image_mono (closedBall_subset_closedBall one_le_two) hθ)⟩
  have e : h.symm (a x) = x' := h.symm_apply_eq.2 (Subtype.ext (hid x' h2).symm)
  show ((b (h.symm (a x))) : W) = x
  rw [e]
  rfl

end CyclicSurgery.TubedPosition.SolidParam
