/-
Inverses of spans of trivial fibrations over a fixed simplicial set.
-/
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Spans of trivial fibrations over a base

For trivial fibrations `f : M ⟶ L` and `g : M ⟶ L'` over a fixed simplicial set, a section of `g`
followed by `f` has an inverse over it up to invertible homotopies over it (Lurie, *Higher topos
theory*, 2.2.3.3).

## Main results

* `FieldTheoryResults.DefectTriple.SpanInverse.trivialFibrations_fromPreimage`.
* `FieldTheoryResults.DefectTriple.SpanInverse.exists_inverse`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.SpanInverse

variable {M L L' T : SSet.{u}}

/-- A trivial fibration restricts to one over each part of its target. -/
theorem trivialFibrations_fromPreimage {f : M ⟶ L} (hf : trivialFibrations f)
    (A : L.Subcomplex) : trivialFibrations (A.fromPreimage f) := by
  intro X Y i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := hf i hi
  have sq' : CommSq (a ≫ Subcomplex.ι _) i f (b ≫ A.ι) :=
    ⟨by rw [Category.assoc, ← Subcomplex.fromPreimage_ι, reassoc_of% sq.w]⟩
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift sq'.lift ?_, ?_, ?_⟩
  · rintro d _ ⟨y, rfl⟩
    exact (congrArg (· ∈ A.obj d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right d) y)).mpr (b.app d y).2
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
    exact (congrArg (i ≫ ·) (Subcomplex.lift_ι _ _)).trans sq'.fac_left
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc]
    exact (congrArg (· ≫ f) (Subcomplex.lift_ι _ _)).trans sq'.fac_right

/-- Whiskering keeps transformations invertible. -/
theorem isInvertibleTransformation_whisker {K : M ⊗ Δ[1] ⟶ M} (hK : IsInvertibleTransformation K)
    (φ : L ⟶ M) (f : M ⟶ L) : IsInvertibleTransformation (φ ▷ Δ[1] ≫ K ≫ f) := fun x => by
  refine isInvertibleEdge_of_edge_eq (f := (Edge.mk'
    (SSet.yonedaEquiv (lift (SSet.const (φ.app _ x)) (𝟙 Δ[1]) ≫ K))).map f) ?_
      ((hK (φ.app _ x)).map f)
  refine (SSet.yonedaEquiv_comp _ f).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [Category.assoc, lift_whiskerRight_assoc, const_comp]

/-- **The inverse of a span of trivial fibrations over a base.** -/
theorem exists_inverse {f : M ⟶ L} {g : M ⟶ L'} (hf : trivialFibrations f)
    (hg : trivialFibrations g) {fT : L ⟶ T} {gT : L' ⟶ T} (hfg : f ≫ fT = g ≫ gT)
    (r : L' ⟶ M) (hr : r ≫ g = 𝟙 L') :
    ∃ s : L ⟶ L', s ≫ gT = fT ∧
      (∃ H : L ⊗ Δ[1] ⟶ L, ι₀ ≫ H = 𝟙 L ∧ ι₁ ≫ H = s ≫ r ≫ f ∧ H ≫ fT = fst _ _ ≫ fT ∧
        IsInvertibleTransformation H) ∧
      ∃ H' : L' ⊗ Δ[1] ⟶ L', ι₀ ≫ H' = 𝟙 L' ∧ ι₁ ≫ H' = (r ≫ f) ≫ s ∧
        H' ≫ gT = fst _ _ ≫ gT ∧ IsInvertibleTransformation H' := by
  let j : L ⟶ M := trivialFibrationSection hf
  have hj : j ≫ f = 𝟙 L := trivialFibrationSection_comp hf
  refine ⟨j ≫ g, by rw [Category.assoc, ← hfg, reassoc_of% hj], ?_, ?_⟩
  · obtain ⟨K, k₀, k₁, hKg, hK⟩ := exists_invertibleTransformation_of_comp_eq hg (f := 𝟙 M)
      (g := g ≫ r) (by rw [Category.id_comp, Category.assoc, hr, Category.comp_id])
    refine ⟨j ▷ Δ[1] ≫ K ≫ f, ?_, ?_, ?_, isInvertibleTransformation_whisker hK j f⟩
    · rw [ι₀_comp_assoc, reassoc_of% k₀, hj]
    · rw [ι₁_comp_assoc, reassoc_of% k₁, Category.assoc]
    · rw [Category.assoc, Category.assoc, hfg, reassoc_of% hKg]
      rw [whiskerRight_fst_assoc, ← hfg, reassoc_of% hj]
  · obtain ⟨K, k₀, k₁, hKf, hK⟩ := exists_invertibleTransformation_of_comp_eq hf (f := 𝟙 M)
      (g := f ≫ j) (by rw [Category.id_comp, Category.assoc, hj, Category.comp_id])
    refine ⟨r ▷ Δ[1] ≫ K ≫ g, ?_, ?_, ?_, isInvertibleTransformation_whisker hK r g⟩
    · rw [ι₀_comp_assoc, reassoc_of% k₀, hr]
    · rw [ι₁_comp_assoc, reassoc_of% k₁, Category.assoc]
    · rw [Category.assoc, Category.assoc, ← hfg, reassoc_of% hKf]
      rw [whiskerRight_fst_assoc, hfg, reassoc_of% hr]

end FieldTheoryResults.DefectTriple.SpanInverse

end
