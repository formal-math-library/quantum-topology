/-
The surface without the link is injective on fundamental groups.
-/
import Canon.Knot.StateSurface.Proofs.Injective.CircleDiscs
import Canon.Knot.StateSurface.Proofs.Injective.Cover
import Canon.Knot.StateSurface.Proofs.Injective.Values

/-!
# The state surface less the link is injective on fundamental groups

The surface less the link of a drawing of an adequate code has a cover along its discs and bands,
over which the values of the loops are free words, so only trivial loops die in the complement.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_surfaceCover`
* `SkeinStructure.StateSurface.Drawing.IsPathValue.injective_map_compl`
-/

noncomputable section

open Set
open scoped Manifold
open Path.Homotopic (Quotient)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {G : Type} [Group G] {R κ : Fin C.numCrossings × Fin 4 → G}
  {φ : ℝ × ℝ → G} {ι : FreeGroup (Fin C.numCrossings) →* G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}

/-- A drawing of an adequate code has discs at the ends of its bands, each with one circle, and a
cover of the surface less the link along them. -/
theorem exists_surfaceCover (hA : C.toUnorientedDiagram.IsAAdequate)
    (hfree : ∀ i, ∃ x, V.comp x = i) :
    ∃ e, d.IsEndDisc e ∧ (∀ c c' σ σ', e c σ = e c' σ' →
      C.toUnorientedDiagram.circleAt (endSlot c σ) =
        C.toUnorientedDiagram.circleAt (endSlot c' σ')) ∧
      ∃ 𝒞, d.IsSurfaceCover e 𝒞 := by
  obtain ⟨e, he⟩ := d.exists_isEndDisc
  have hne := fun c => endDisc_ne d he hfree hA c
  obtain ⟨𝒞, hs, ht, hm, hz, hdisc, hband⟩ := d.exists_graphCover he hne
  exact ⟨e, he, fun c c' σ σ' h => circleAt_eq_of_isEndDisc d he hfree h, 𝒞,
    fun c => congrFun hs c, fun c => congrFun ht c, hm, hz,
    fun j z hz' => hdisc j _ (mem_range_self z),
    fun c σ s u y hs hu hσ hy => hband c σ s u y hs (Ioo_subset_Icc_self hu) hσ hy⟩

/-- Values of paths make the surface less the link injective on fundamental groups. -/
theorem IsPathValue.injective_map_compl (h : d.IsPathValue R φ Φ) (hφ : V.IsFaceLabel R φ)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
    (hκ : ∀ x y, C.toUnorientedDiagram.circleAt x = C.toUnorientedDiagram.circleAt y → κ x = κ y)
    (hedge : ∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹)
    (hι : Function.Injective ι) (hA : C.toUnorientedDiagram.IsAAdequate)
    (hfree : ∀ i, ∃ x, V.comp x = i) [PathConnectedSpace ↥(F \ L.carrier)]
    (y : ↥(F \ L.carrier)) : Function.Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ : C(↥(F \ L.carrier), ↥L.carrierᶜ)) y) := by
  obtain ⟨e, he, hcirc, 𝒞, h𝒞⟩ := exists_surfaceCover (d := d) hA hfree
  let back : C(↥L.carrierᶜ, ↥L.toPeriodOne.complement) :=
    ⟨fun p => ⟨p.1, fun hp => p.2 ((Knot.Link.image_toPeriodOne L).subset hp)⟩,
      continuous_subtype_val.subtype_mk _⟩
  intro a b hab
  induction a using Path.Homotopic.Quotient.ind with
  | mk α =>
  induction b using Path.Homotopic.Quotient.ind with
  | mk β =>
  have h1 := (Path.Homotopic.Quotient.eq.1 hab).map back
  let γ : Quotient y y := (Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk β).symm
  have hval : Φ ((Path.Homotopic.Quotient.mk α).map surfaceInclusion) =
      Φ ((Path.Homotopic.Quotient.mk β).map surfaceInclusion) := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    exact congrArg Φ (Path.Homotopic.Quotient.eq.2 h1)
  have hγ : γ = Path.Homotopic.Quotient.refl y := by
    refine h.eq_refl_of_cover hφ he hdehn hκ hedge hcirc h𝒞 hι γ ?_
    simp only [γ, Canon.map_trans_pathClass, h.mul, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_map, h.map_symm]
    simp only [← Path.Homotopic.Quotient.mk_map] at hval
    rw [hval, inv_mul_cancel]
  calc Path.Homotopic.Quotient.mk α
      = γ.trans (Path.Homotopic.Quotient.mk β) := by
        simp only [γ, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
    _ = Path.Homotopic.Quotient.mk β := by rw [hγ, Path.Homotopic.Quotient.refl_trans]

end SkeinStructure.StateSurface.Drawing

end
