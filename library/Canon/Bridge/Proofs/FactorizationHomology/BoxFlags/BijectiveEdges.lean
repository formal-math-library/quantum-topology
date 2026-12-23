import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace

/-!
# Little cubes that only renumber are invertible

The infinity-operad of little cubes is a quasicategory.  A morphism whose map of pointed sets is a
bijection is joined to the renumbering of the cubes, each little cube growing to the whole cube,
so its edge is invertible.

## Main results

* `InfinityCat.LittleCubesOperad.isInvertibleEdge_of_bijective`
-/

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {n : ℕ}

/-- The spaces of morphisms of little cubes have Kan complexes of singular simplices. -/
instance CubeFam.kanComplex_sHom (a b : CubeFam n) :
    KanComplex (SimplicialCategory.sHom a b) :=
  TopCat.kanComplex_toSSet_obj (TopCat.of (a ⟶ b))

namespace LittleCubesOperad

/-- The infinity-operad of little cubes is a quasicategory. -/
instance quasicategory : Quasicategory (LittleCubesOperad n) :=
  inferInstanceAs (Quasicategory (SimplicialNerve (CubeFam n)))

end LittleCubesOperad

namespace RectEmb

/-- The segment from a rectilinear embedding to the identity. -/
def toIdentity (c : RectEmb n) (t : unitInterval) : RectEmb n :=
  ofCoeff (fun i => (1 - (t : ℝ)) * c.scale i + t) (fun i => (1 - (t : ℝ)) * c.shift i)
    (fun i => by
      rcases eq_or_lt_of_le t.2.2 with h | h
      · simp [h]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (c.scale_pos i)) t.2.1)
    (fun i => by
      have ht := t.2.1
      have ht' := sub_nonneg.2 t.2.2
      obtain ⟨h₁, h₂⟩ := c.shift_bounds i
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ ht',
        mul_le_mul_of_nonneg_left h₂ ht'])

/-- The segment depends continuously on the time. -/
theorem continuous_toIdentity (c : RectEmb n) : Continuous (c.toIdentity) := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _ <;> fun_prop

theorem toIdentity_zero (c : RectEmb n) : c.toIdentity 0 = c := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · show (1 - ((0 : unitInterval) : ℝ)) * c.scale i + ((0 : unitInterval) : ℝ) = c.scale i
    simp
  · show (1 - ((0 : unitInterval) : ℝ)) * c.shift i = c.shift i
    simp

theorem toIdentity_one (c : RectEmb n) : c.toIdentity 1 = RectEmb.id n := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · show (1 - ((1 : unitInterval) : ℝ)) * c.scale i + ((1 : unitInterval) : ℝ) = 1
    simp
  · show (1 - ((1 : unitInterval) : ℝ)) * c.shift i = 0
    simp

end RectEmb

namespace CubeFam

/-- The renumbering of cubes along a bijection. -/
def renumbering {a b : ℕ} (e : Fin a ≃ Fin b) : Hom n a b :=
  ⟨fun i => Sum.inr ⟨e i, RectEmb.id n⟩, fun _ _ _ _ _ hne h h' =>
    absurd (e.injective ((Sigma.mk.inj (Sum.inr.inj h)).1.trans
      (Sigma.mk.inj (Sum.inr.inj h')).1.symm)) hne⟩

/-- A renumbering is an isomorphism. -/
theorem renumbering_comp {a b : ℕ} (e : Fin a ≃ Fin b) :
    Hom.comp (renumbering e) (renumbering e.symm) = Hom.id n a := by
  refine Subtype.ext (funext fun i => ?_)
  show Slot.comp (renumbering e.symm).1 (Sum.inr ⟨e i, RectEmb.id n⟩) = _
  rw [Slot.comp_inr_inr _ _ _ (rfl : (renumbering (n := n) e.symm).1 (e i) = _)]
  refine congrArg Sum.inr ?_
  rw [e.symm_apply_apply]
  refine congrArg (Sigma.mk i) (Subtype.ext ?_)
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [RectEmb.comp, RectEmb.id, RectEmb.scale, RectEmb.shift]

end CubeFam

namespace LittleCubesOperad

/-- A morphism whose map of pointed sets is a bijection has an invertible edge. -/
theorem isInvertibleEdge_of_bijective {a b : ℕ} (f : CubeFam.Hom n a b) (e : Fin a ≃ Fin b)
    (he : ∀ i, CubeFam.Hom.index f i = some (e i)) :
    IsInvertibleEdge (Edge.mk' (edge f)) := by
  have hslot : ∀ i, ∃ c : RectEmb n, f.1 i = Sum.inr ⟨e i, c⟩ := fun i => by
    have hi : (f.1 i).index = some (e i) := he i
    rcases h : f.1 i with u | ⟨j, c⟩
    · rw [h] at hi
      exact absurd hi (by simp [CubeFam.Slot.index])
    · rw [h] at hi
      obtain rfl : j = e i := Option.some_injective _ hi
      exact ⟨c, rfl⟩
  choose c hc using hslot
  have hdisj : ∀ d : Fin a → RectEmb n,
      CubeFam.Slot.IsDisjoint (fun i => (Sum.inr ⟨e i, d i⟩ : CubeFam.Slot n b)) :=
    fun _ _ _ _ _ _ hne h h' => absurd (e.injective ((Sigma.mk.inj (Sum.inr.inj h)).1.trans
      (Sigma.mk.inj (Sum.inr.inj h')).1.symm)) hne
  have hf : f = ⟨fun i => Sum.inr ⟨e i, c i⟩, hdisj c⟩ := Subtype.ext (funext hc)
  have hpath : Joined f (CubeFam.renumbering e) := by
    refine ⟨⟨⟨fun t => ⟨fun i => Sum.inr ⟨e i, (c i).toIdentity t⟩, hdisj _⟩,
      Continuous.subtype_mk (continuous_pi fun i => continuous_inr.comp
        ((continuous_sigmaMk (i := e i)).comp (c i).continuous_toIdentity)) _⟩, ?_, ?_⟩⟩
    · refine Eq.trans (Subtype.ext (funext fun i => ?_)) hf.symm
      exact congrArg (fun d => (Sum.inr ⟨e i, d⟩ : CubeFam.Slot n b)) (c i).toIdentity_zero
    · exact Subtype.ext (funext fun i => congrArg (fun d => (Sum.inr ⟨e i, d⟩ : CubeFam.Slot n b))
        (c i).toIdentity_one)
  obtain ⟨S, h₀, h₁, h₂⟩ := (exists_two_simplex_iff_joined f (CubeFam.renumbering e)).2 hpath
  let i : @Iso (CubeFam n) _ a b :=
    ⟨CubeFam.renumbering e, CubeFam.renumbering e.symm, CubeFam.renumbering_comp e,
      CubeFam.renumbering_comp e.symm⟩
  have hiso : IsInvertibleEdge (Edge.mk' (edge (CubeFam.renumbering (n := n) e))) :=
    isInvertibleEdge_of_edge_eq (f := (@nerve.edgeMk (CubeFam n) _ a b i.hom).map (ofNerve n)) rfl
      ((@isInvertibleEdge_edgeMk_of_isIso (CubeFam n) _ a b i.hom i.isIso_hom).map (ofNerve n))
  rw [isInvertibleEdge_iff_isEquivalenceEdge] at hiso ⊢
  have hone : IsEquivalenceEdge_o (Edge.mk' ((LittleCubesOperad n).δ 0 S)) :=
    isEquivalenceEdge_of_edge_eq (e := Edge.id (vertex n b))
      (h₀.trans (σ_zero_vertex b).symm).symm
      ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (isInvertibleEdge_id (vertex n b)))
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) h₁
    ((Canon.isEquivalenceEdge_triangle S hone).1 ?_)
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) h₂.symm hiso

end LittleCubesOperad

end InfinityCat

end
