import Canon.Bridge.Proofs.FactorizationHomology.Finality.FibreUnit

/-!
# The diagonal property of a slice from a cover by slices

Let a monotone family of arrows to a vertex cancel, and let the mapping simplices of the maps
factoring through them model the spaces of maps to the vertex and their products.  If the slices
over the sources have the diagonal property in the parts with vertices in a class, so has the
slice over the vertex.

## Main results

* `SSet.coneSlice.isDiagonalEquivalence_of_arrows`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe w v

noncomputable section

namespace SSet.coneSlice

open overVertex (fullSlice forget)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}

/-- The part landing in an arrow, inside the part with vertices in a class. -/
def landingInIso (G : Arrow (point y)) :
    (landingIn (Q := Q) (factorPart G) : SSet.{max w v}) ≅ (arrowPart G Q : SSet.{max w v}) where
  hom :=
    { app := fun _ ↦ ↾fun z ↦ ⟨z.1.1, z.2, z.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2.1⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem landingInIso_hom_toPart (G : Arrow (point y)) :
    (landingInIso (Q := Q) G).hom ≫ toPart (arrowPart G Q) arrowPart_le =
      (landingIn (Q := Q) (factorPart G)).ι ≫ toPart (fullSlice y Q) le_rfl :=
  rfl

variable [Quasicategory (SimplicialNerve C)] {T : SSet.{max w v}} (G : T _⦋0⦌ → Arrow (point y))

/-- The slice over a vertex has the diagonal property in the part with vertices in a class if the
slices over the sources of a monotone family of arrows have it, and the maps factoring through
them model the spaces of maps and their products. -/
theorem isDiagonalEquivalence_of_arrows
    (hmono : ∀ (e : T _⦋1⦌) (A : C), factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A)
    (x : T _⦋0⦌ → (SimplicialNerve C) _⦋0⦌) (hx : ∀ t, point (x t) = (G t).obj)
    (hD : ∀ t, IsDiagonalEquivalence (toPart (fullSlice (x t) Q) le_rfl))
    (hK : ∀ z, KanComplex (homSpace z y))
    (hKG : ∀ t z, KanComplex (upPart.{w} (factorPart (G t) (point z)) : SSet.{max w v}))
    (h₁ : ∀ z, Q z → Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ upPart.{w} (factorPart (G t) (point z))).ι ≫
        snd T (homSpace z y)))
    (h₂ : ∀ z z', Q z → Q z' → Canon.IsWeakEquivalence
      ((mappingSimplex (pairFamily (fun t ↦ upPart.{w} (factorPart (G t) (point z)))
        fun t ↦ upPart.{w} (factorPart (G t) (point z')))).ι ≫
          snd T (homSpace z y ⊗ homSpace z' y))) :
    IsDiagonalEquivalence (toPart (fullSlice y Q) le_rfl) := by
  have := quasicategory_fullSubcomplex (X := SimplicialNerve C) Q
  have hQ : ∀ a : (Δ[0] : SSet.{max w v}) ⟶
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v}), Q (underVertex a) := fun a ↦ by
    have h := (yonedaEquiv a).2 0
    rwa [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
      Functor.map_id_apply] at h
  have hF : ∀ e : T _⦋1⦌, landingIn (Q := Q) (factorPart (G (T.δ 1 e))) ≤
      landingIn (factorPart (G (T.δ 0 e))) :=
    fun e _ _ hσ ↦ landing_mono (hmono e) _ hσ
  have hmP : ∀ (z : (SimplicialNerve C) _⦋0⦌) (e : T _⦋1⦌),
      upPart.{w} (factorPart (G (T.δ 1 e)) (point z)) ≤
        upPart.{w} (factorPart (G (T.δ 0 e)) (point z)) :=
    fun z e _ _ hf ↦ hmono e _ _ hf
  refine IsDiagonalEquivalence.of_cover (F := fun t ↦ landingIn (Q := Q) (factorPart (G t)))
    isRightFibration_toPart_fullSlice hF (fun t ↦ ?_) (fun t ↦ ?_) (fun a ↦ ?_) fun a b ↦ ?_
  · rw [← landingInIso_hom_toPart (G t)]
    exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
      (isRightFibration_toPart_arrowPart (hx t))
  · exact IsDiagonalEquivalence.of_iso (landingInIso (G t)).symm
      ((Iso.inv_comp_eq _).2 (landingInIso_hom_toPart (G t)).symm)
      (isDiagonalEquivalence_toPart_arrowPart_of (hx t) (hD t))
  · have := hK (underVertex a)
    refine (mappingSimplex.isWeakEquivalence_snd_iff_of_map
      (upPart_le_preimage_fibreUnit a fun t ↦ factorPart (G t)) (hmP _)
      (fun e _ _ hσ ↦ hF e _ hσ) (isWeakEquivalence_fibreUnit a) fun t ↦ ?_).1 (h₁ _ (hQ a))
    have := hKG t (underVertex a)
    exact isWeakEquivalence_fibreMap_fibreUnit a (fun t ↦ factorPart (G t)) t
  · have := hK (underVertex a)
    have := hK (underVertex b)
    refine (isWeakEquivalence_snd_pairFamily_iff (hmP _) (hmP _)
      (fun e _ _ hσ ↦ hF e _ hσ) (fun e _ _ hσ ↦ hF e _ hσ)
      (upPart_le_preimage_fibreUnit a fun t ↦ factorPart (G t))
      (upPart_le_preimage_fibreUnit b fun t ↦ factorPart (G t))
      (isWeakEquivalence_fibreUnit a) (isWeakEquivalence_fibreUnit b) (fun t ↦ ?_)
      fun t ↦ ?_).1 (h₂ _ _ (hQ a) (hQ b))
    · have := hKG t (underVertex a)
      exact isWeakEquivalence_fibreMap_fibreUnit a (fun t ↦ factorPart (G t)) t
    · have := hKG t (underVertex b)
      exact isWeakEquivalence_fibreMap_fibreUnit b (fun t ↦ factorPart (G t)) t

end SSet.coneSlice
