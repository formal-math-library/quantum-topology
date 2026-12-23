/-
The closed-up surface of a composite near the closed-up surfaces of the two 1-morphisms.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Rim

/-!
# Closed-up surfaces of composites, near a point

Let the surface of `h` be a gluing of the surfaces of `f` and `g`.  Off the bounding surface of
the middle object the closed-up surface of `f` sits in that of `h` by a local diffeomorphism which
is the identity on the bounding surface of the first object and the inclusion on the surface of
`f`, and likewise for `g`.  The two statements here give these maps through a common
parametrisation near the given point.

## Main results

* `BordismB.CSig.exists_surface_map_left`, `exists_surface_map_right`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

variable {A B C : Obj} {f : Hom A B} {g : Hom B C} {h : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}

/-- Near a point off the bounding surface of the middle object, the closed-up surface of the
first factor is, along the bounding surface of the first object and the surface, that of the
composite. -/
theorem exists_surface_map_left (hh : BordismB.IsGluing f.bordism g.bordism h.bordism a₁ a₂)
    {z : f.closed.carrier} (hz : z ∉ range f.inclOut) :
    ∃ (G : BordismB (empty 1) B.manifold) (w₀ : G.carrier) (c : G.carrier → f.closed.carrier)
      (ψ : G.carrier → h.closed.carrier), c w₀ = z ∧
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ c w₀ ∧
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ ψ w₀ ∧
      ∀ w, (∃ p, c w = f.inclIn p ∧ ψ w = h.inclIn p) ∨
        ∃ p, c w = f.inclBordism p ∧ ψ w = h.inclBordism (a₁ p) := by
  obtain ⟨G, af₁, af₂, c, hG, hC, hI, hS⟩ := f.isClosedUp
  obtain ⟨G', b₁, b₂, c', hG', hC', hI', hS'⟩ := h.isClosedUp
  have hcomp : ∀ y, b₁ (A.bounding.outCollar (halfLineMk 0, y)) =
      (b₂ ∘ a₁) (f.bordism.inCollar (halfLineMk 0, y)) := fun y =>
    (hG'.seam y).trans (congrArg b₂ (hh.inCollar_zero y).symm)
  obtain ⟨w₀, rfl⟩ : z ∈ range c :=
    (hC.range_union.ge (mem_univ z)).resolve_right hz
  have hout : w₀ ∉ G.outCollar '' {p | p.1.1 0 = 0} := fun hm => by
    obtain ⟨y, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hm
    exact hz ⟨_, (hC.seam y).symm⟩
  let ψ := hG.desc b₁ (b₂ ∘ a₁)
  have hψ : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ ψ w₀ ∧
      ψ w₀ ∉ G'.outCollar '' {p | p.1.1 0 = 0} := by
    have hseam : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ ψ
        (af₁ (A.bounding.outCollar (halfLineMk 0, y))) := fun y => by
      refine hG.isLocalDiffeomorphAt_desc_seam hcomp y
        (isLocalDiffeomorphAt_congr_of_eventuallyEq (hG'.isLocalDiffeomorphAt_bicollar y) ?_)
      obtain ⟨ε, hε, hin⟩ := hh.exists_inCollar
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hε)] with p hp
      simp only [bicollar, comp_apply]
      split_ifs with hs
      · rfl
      · refine congrArg b₂ (hin _ ?_).symm
        exact (halfLineCoord_mk_of_nonneg (le_of_lt (not_le.1 hs))).trans_lt hp
    rcases hG.range_union.ge (mem_univ w₀) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have hoff : ψ (af₁ p) ∉ G'.outCollar '' {p | p.1.1 0 = 0} := by
        rw [show ψ (af₁ p) = b₁ p from hG.desc_left _ _ p]
        exact hG'.left_not_mem_outSeam p
      by_cases hp : p ∈ A.bounding.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hp
        exact ⟨hseam y, hoff⟩
      · exact ⟨hG.isLocalDiffeomorphAt_desc_left hp (hG'.isLocalDiffeomorphAt_left p hp), hoff⟩
    · have hout' : p ∉ f.bordism.outCollar '' {p | p.1.1 0 = 0} := fun hm =>
        hout ((hG.right_mem_outSeam_iff p).2 hm)
      have hoff : ψ (af₂ p) ∉ G'.outCollar '' {p | p.1.1 0 = 0} := by
        rw [show ψ (af₂ p) = b₂ (a₁ p) from hG.desc_right hcomp p]
        exact fun hm => hh.left_not_mem_outSeam p ((hG'.right_mem_outSeam_iff _).1 hm)
      by_cases hp : p ∈ f.bordism.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hp
        exact ⟨hG.seam y ▸ hseam y, hoff⟩
      · exact ⟨hG.isLocalDiffeomorphAt_desc_right hcomp hp
          (IsLocalDiffeomorphAt.comp (𝓡∂ (1 + 1)) G'.carrier
            (hh.isLocalDiffeomorphAt_left p hout')
            (hG'.isLocalDiffeomorphAt_right _ fun hm => hp ((hh.left_mem_inSeam_iff p).1 hm))),
          hoff⟩
  refine ⟨G, w₀, c, c' ∘ ψ, rfl, hC.isLocalDiffeomorphAt_left w₀ hout,
    IsLocalDiffeomorphAt.comp (𝓡∂ (1 + 1)) h.closed.carrier hψ.1
      (hC'.isLocalDiffeomorphAt_left _ hψ.2), fun w => ?_⟩
  rcases hG.range_union.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl ⟨p, (congrFun hI p).symm,
      (congrArg c' (hG.desc_left b₁ (b₂ ∘ a₁) p)).trans (congrFun hI' p).symm⟩
  · exact Or.inr ⟨p, (congrFun hS p).symm,
      (congrArg c' (hG.desc_right hcomp p)).trans (congrFun hS' (a₁ p)).symm⟩

/-- Near a point off the bounding surface of the middle object, the closed-up surface of the
second factor is, along the surface and the bounding surface of the last object, that of the
composite. -/
theorem exists_surface_map_right (hh : BordismB.IsGluing f.bordism g.bordism h.bordism a₁ a₂)
    {z : g.closed.carrier} (hz : z ∉ range g.inclIn) :
    ∃ (H : BordismB B.manifold (empty 1)) (w₀ : H.carrier) (c : H.carrier → g.closed.carrier)
      (ψ : H.carrier → h.closed.carrier), c w₀ = z ∧
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ c w₀ ∧
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ ψ w₀ ∧
      ∀ w, (∃ p, c w = g.inclBordism p ∧ ψ w = h.inclBordism (a₂ p)) ∨
        ∃ p, c w = g.inclOut p ∧ ψ w = h.inclOut p := by
  obtain ⟨Gg, bg₁, bg₂, cg, hGg, hCg, hgI, hgS⟩ := g.isClosedUp
  obtain ⟨G', b₁, b₂, c', hG', hC', hI', hS'⟩ := h.isClosedUp
  have hH := isGluing_glue g.bordism C.bounding.reverse
  have hA : IsGluing B.bounding (glue g.bordism C.bounding.reverse) g.closed g.inclIn
      (hH.desc (cg ∘ bg₂) g.inclOut) := hgI ▸ hGg.assoc hH hCg
  have hcg : ∀ y, (cg ∘ bg₂) (g.bordism.outCollar (halfLineMk 0, y)) =
      g.inclOut (C.bounding.reverse.inCollar (halfLineMk 0, y)) :=
    IsGluing.assoc_compat hGg hCg
  have hcomp : ∀ y, (c' ∘ b₂ ∘ a₂) (g.bordism.outCollar (halfLineMk 0, y)) =
      h.inclOut (C.bounding.reverse.inCollar (halfLineMk 0, y)) := fun y =>
    (congrArg (c' ∘ b₂) (hh.outCollar_zero y)).trans (IsGluing.assoc_compat hG' hC' y)
  obtain ⟨w₀, rfl⟩ : z ∈ range (hH.desc (cg ∘ bg₂) g.inclOut) :=
    (hA.range_union.ge (mem_univ z)).resolve_left hz
  have hin : w₀ ∉ (glue g.bordism C.bounding.reverse).inCollar '' {p | p.1.1 0 = 0} := fun hm => by
    obtain ⟨y, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hm
    exact hz ⟨_, hA.seam y⟩
  let ψ := hH.desc (c' ∘ b₂ ∘ a₂) h.inclOut
  have hψ : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ ψ w₀ := by
    have hseam : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ ψ
        (glueInl g.bordism C.bounding.reverse (g.bordism.outCollar (halfLineMk 0, y))) :=
        fun y => by
      refine hH.isLocalDiffeomorphAt_desc_seam hcomp y
        (isLocalDiffeomorphAt_congr_of_eventuallyEq (hC'.isLocalDiffeomorphAt_bicollar y) ?_)
      obtain ⟨ε, hε, ho⟩ := hh.exists_outCollar
      obtain ⟨ε', hε', ho'⟩ := hG'.exists_outCollar
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (neg_neg_of_pos (lt_min hε hε')))] with p hp
      simp only [bicollar, comp_apply]
      split_ifs with hs
      · have hlt : (halfLineMk (-p.1)).1 0 < min ε ε' :=
          (halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs)).trans_lt (neg_lt.1 hp)
        exact congrArg c' ((congrArg b₂ (ho (_, p.2) (hlt.trans_le (min_le_left _ _)))).trans
          (ho' (_, p.2) (hlt.trans_le (min_le_right _ _)))).symm
      · rfl
    rcases hH.range_union.ge (mem_univ w₀) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · by_cases hp : p ∈ g.bordism.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hp
        exact hseam y
      · have hp' : p ∉ g.bordism.inCollar '' {p | p.1.1 0 = 0} := fun hm =>
          hin ((hH.left_mem_inSeam_iff p).2 hm)
        refine hH.isLocalDiffeomorphAt_desc_left hp
          (IsLocalDiffeomorphAt.comp (𝓡∂ (1 + 1)) h.closed.carrier
            (IsLocalDiffeomorphAt.comp (𝓡∂ (1 + 1)) G'.carrier
              (hh.isLocalDiffeomorphAt_right p hp')
              (hG'.isLocalDiffeomorphAt_right _ (hh.right_not_mem_inSeam p)))
            (hC'.isLocalDiffeomorphAt_left _ fun hm =>
              hp ((hh.right_mem_outSeam_iff p).1 ((hG'.right_mem_outSeam_iff _).1 hm))))
    · by_cases hp : p ∈ C.bounding.reverse.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_image_collar_zero_iff _ _).1 hp
        exact hH.seam y ▸ hseam y
      · exact hH.isLocalDiffeomorphAt_desc_right hcomp hp (hC'.isLocalDiffeomorphAt_right p hp)
  refine ⟨_, w₀, _, ψ, rfl, hA.isLocalDiffeomorphAt_right w₀ hin, hψ, fun w => ?_⟩
  rcases hH.range_union.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl ⟨p, (hH.desc_left _ _ p).trans (congrFun hgS p).symm,
      (hH.desc_left _ _ p).trans (congrFun hS' (a₂ p)).symm⟩
  · exact Or.inr ⟨p, hH.desc_right hcg p, hH.desc_right hcomp p⟩

end BordismB.CSig

end
