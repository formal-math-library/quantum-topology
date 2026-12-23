/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.IndexSums
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.Recolour
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.Spanning

/-!
# Expansion of vectors in the colours of the arcs

A rule splits every colour of every degree into finitely many colours by partial isometries.  It
expands the vector of a filling into the sum of the vectors of the fillings with one part at every
arc.  The expansion keeps the laws of vectors and, for the surgery formula, the closed values.

## Main definitions

* `ShortProofs.SurgeryHQFT.ColourRule`: rules.
* `ShortProofs.SurgeryHQFT.splitFilling`, `colourExpansion`: the parts and the expansion.

## Main results

* `ShortProofs.SurgeryHQFT.keepsGluing_colourExpansion`, `keepsUnion_colourExpansion`: the laws.
* `ShortProofs.SurgeryHQFT.colourExpansion_closed`: the closed values.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique FurtherProofs.HQFTComparison
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A rule that splits the colours of each degree by partial isometries. -/
structure ColourRule (S : BraidedGCrossed k G C) where
  /-- The number of parts. -/
  card : G → C → ℕ
  /-- The parts. -/
  colour : G → C → ℕ → C
  /-- The morphisms to the parts. -/
  proj : ∀ g A i, A ⟶ colour g A i
  /-- The morphisms from the parts. -/
  incl : ∀ g A i, colour g A i ⟶ A
  mem : ∀ {g A}, S.grading.component g A → ∀ i, S.grading.component g (colour g A i)
  sum_eq : ∀ {g A}, S.grading.component g A →
    ∑ i ∈ Finset.range (card g A), proj g A i ≫ incl g A i = 𝟙 A
  proj_incl_proj : ∀ {g A}, S.grading.component g A → ∀ i,
    proj g A i ≫ incl g A i ≫ proj g A i = proj g A i
  incl_proj_incl : ∀ {g A}, S.grading.component g A → ∀ i,
    incl g A i ≫ proj g A i ≫ incl g A i = incl g A i

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {H : HQFT.{0} X x 2 k} (ρ : ColourRule S)

/-- The choices of a part at every arc. -/
def choices (P : Filling S φ) : Finset (P.graph.Arc → ℕ) :=
  Fintype.piFinset fun a => Finset.range (ρ.card (P.colouring.degree a) (P.colouring.colour a))

/-- The colour of an arc for a choice of a part. -/
def splitColour (P : Filling S φ) (κ : P.graph.Arc → ℕ) (a : P.graph.Arc) : C :=
  ρ.colour (P.colouring.degree a) (P.colouring.colour a) (κ a)

/-- The filling with the chosen part at every arc. -/
def splitFilling (P : Filling S φ) (κ : P.graph.Arc → ℕ) : Filling S φ :=
  recolour P (splitColour ρ P κ) (fun a => ρ.mem (P.colouring.colour_mem a) _) fun c =>
    rowMap S (P.colouring.inputs c) (fun _ a => ρ.incl _ _ (κ a)) ≫ P.colouring.hom c ≫
      rowMap S (P.colouring.outputs c) (fun _ a => ρ.proj _ _ (κ a))

/-- The vector of the filling with the chosen parts, in the space of the surface of the filling. -/
def splitVector (w : ∀ P : Filling S φ, H.space P.surface) (P : Filling S φ)
    (κ : P.graph.Arc → ℕ) : H.space P.surface :=
  w (splitFilling ρ P κ)

/-- The expansion of the vector of a filling. -/
def colourExpansion (w : ∀ P : Filling S φ, H.space P.surface) (P : Filling S φ) :
    H.space P.surface :=
  ∑ κ ∈ choices ρ P, splitVector ρ w P κ

variable {P P' Q : Filling S φ} {j : P.bare.W → Q.bare.W}

/-- An image has as many parts as the arc. -/
theorem card_arcImage (F : P.GraphImage Q j) (a : P.graph.Arc) :
    ρ.card (Q.colouring.degree (arcImage F a)) (Q.colouring.colour (arcImage F a)) =
      ρ.card (P.colouring.degree a) (P.colouring.colour a) := by
  rw [degree_image F a]
  exact congrArg _ (F.colour_eq a)

/-- The parts of an image are images of parts. -/
theorem exists_graphImage_split (F : P.GraphImage Q j) (κ : Q.graph.Arc → ℕ) :
    ∃ F' : (splitFilling ρ P (κ ∘ arcImage F)).GraphImage (splitFilling ρ Q κ) j,
      F'.index = F.index := by
  have hcol : ∀ a, splitColour ρ Q κ (arcImage F a) = splitColour ρ P (κ ∘ arcImage F) a :=
    fun a => by
      unfold splitColour
      rw [degree_image F a, show Q.colouring.colour (arcImage F a) = _ from F.colour_eq a]
      rfl
  have hin : ∀ {g g' : G} {A A' : C} (i : ℕ) (hg : g' = g) (hA : A' = A)
      (h : ρ.colour g' A' i = ρ.colour g A i),
      ρ.incl g' A' i = eqToHom h ≫ ρ.incl g A i ≫ eqToHom hA.symm := by
    rintro g g' A A' i rfl rfl h
    simp
  have hpr : ∀ {g g' : G} {A A' : C} (i : ℕ) (hg : g' = g) (hA : A' = A)
      (h : ρ.colour g' A' i = ρ.colour g A i),
      ρ.proj g' A' i = eqToHom hA ≫ ρ.proj g A i ≫ eqToHom h.symm := by
    rintro g g' A A' i rfl rfl h
    simp
  refine ⟨graphImageRecolour F hcol fun c => ?_, rfl⟩
  obtain ⟨h, h', hc⟩ := F.hom_eq c
  have hi := rowMap_of_map (S := S) (inputs_image F c) hcol F.colour_eq
    (fun a => ρ.incl (Q.colouring.degree a) (Q.colouring.colour a) (κ a))
    (fun a => ρ.incl (P.colouring.degree a) (P.colouring.colour a) (κ (arcImage F a)))
    fun a => hin (κ (arcImage F a)) (degree_image F a) (F.colour_eq a) (hcol a)
  have ho := rowMap_of_map (S := S) (outputs_image F c) F.colour_eq hcol
    (fun a => ρ.proj (Q.colouring.degree a) (Q.colouring.colour a) (κ a))
    (fun a => ρ.proj (P.colouring.degree a) (P.colouring.colour a) (κ (arcImage F a)))
    fun a => hpr (κ (arcImage F a)) (degree_image F a) (F.colour_eq a) (hcol a)
  refine ⟨rowObj_of_map (inputs_image F c) hcol,
    (rowObj_of_map (outputs_image F c) hcol).symm, ?_⟩
  have key : ∀ {A A' B B' E E' L L' : C} (h₁ : A = A') (f₁ : A' ⟶ B') (h₂ : B' = B) (h₃ : B = B')
      (f₂ : B' ⟶ E') (h₄ : E' = E) (h₅ : E = E') (f₃ : E' ⟶ L') (h₆ : L' = L),
      (eqToHom h₁ ≫ f₁ ≫ eqToHom h₂) ≫ (eqToHom h₃ ≫ f₂ ≫ eqToHom h₄) ≫
          eqToHom h₅ ≫ f₃ ≫ eqToHom h₆ =
        eqToHom h₁ ≫ (f₁ ≫ f₂ ≫ f₃) ≫ eqToHom h₆ := by
    rintro A _ B _ E _ L _ rfl f₁ rfl h₃ f₂ rfl h₅ f₃ rfl
    simp
  exact (congrArg₂ (fun a b => a ≫ b) hi (congrArg₂ (fun a b => a ≫ b) hc ho)).trans
    (key _ _ _ _ _ _ _ _ _)

variable {w : ∀ P : Filling S φ, H.space P.surface}

/-- The expansion keeps gluing. -/
theorem keepsGluing_colourExpansion (hw : KeepsGluing H w) :
    KeepsGluing H (colourExpansion ρ w) := by
  intro P W Q f g e F he hb hmap
  unfold colourExpansion
  rw [map_sum, map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun κ _ => ?_) (sum_piFinset_comp (bijective_arcImage F hb)
    (fun a => Finset.range (ρ.card (Q.colouring.degree a) (Q.colouring.colour a))) _
    (fun a => congrArg Finset.range (card_arcImage ρ F a))
    fun κ => H.act e (H.τ W (H.act f (splitVector ρ w P κ))))
  obtain ⟨F', hF'⟩ := exists_graphImage_split ρ F κ
  exact hw (splitFilling ρ P (κ ∘ arcImage F)) W (splitFilling ρ Q κ) f g e F' he
    (hF' ▸ hb) hmap

/-- The expansion keeps disjoint unions. -/
theorem keepsUnion_colourExpansion (hw : KeepsUnion H w) :
    KeepsUnion H (colourExpansion ρ w) := by
  intro P P' Q D₀ D₁ F F' hi hj hcompl
  unfold colourExpansion
  rw [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  refine (map_sum (H.tensorIso D₁) _ _).trans (Eq.trans (Finset.sum_congr rfl fun κ _ => ?_)
    (sum_piFinset_sum (bijective_arcImage_sum F F' hcompl)
      (fun a => Finset.range (ρ.card (Q.colouring.degree a) (Q.colouring.colour a))) _ _
      (fun a => congrArg Finset.range (card_arcImage ρ F a))
      (fun a => congrArg Finset.range (card_arcImage ρ F' a))
      fun κ₁ κ₂ => (splitVector ρ w P κ₁) ⊗ₜ[k]
        (splitVector ρ w P' κ₂)))
  obtain ⟨G₁, h₁⟩ := exists_graphImage_split ρ F κ
  obtain ⟨G₂, h₂⟩ := exists_graphImage_split ρ F' κ
  exact hw (splitFilling ρ P (κ ∘ arcImage F)) (splitFilling ρ P' (κ ∘ arcImage F'))
    (splitFilling ρ Q κ) D₀ D₁ G₁ G₂ hi hj (h₁ ▸ h₂ ▸ hcompl)

/-- An expansion of values on closed fillings is one value. -/
theorem colourExpansion_closed_congr {v : ∀ P : Filling S φ, H.space P.surface}
    (hclosed : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M),
      H.unitIso P.surface h (w P) = H.unitIso P.surface h (v P))
    (P : Filling S φ) (h : IsEmpty P.surface.M) :
    H.unitIso P.surface h (colourExpansion ρ w P) =
      H.unitIso P.surface h (colourExpansion ρ v P) := by
  simp only [colourExpansion, map_sum]
  exact Finset.sum_congr rfl fun κ _ => hclosed (splitFilling ρ P κ) h

variable [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] {D : k}
  {v : ∀ P : Filling S φ, H.space P.surface}

/-- **The expansion has the closed values of the surgery vectors.** -/
theorem colourExpansion_closed (hunit : Bijective (algebraMap k (End (𝟙_ C))))
    (hmod : S.IsGModular)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v P)} = ⊤)
    (hunion : KeepsUnion H v)
    (hclosed : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P) ∧
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
          (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
          H.unitIso P.surface h (v P) = Q.value D N R fun a => (hR a).mem)
    (P : Filling S φ) (h : IsEmpty P.surface.M) :
    H.unitIso P.surface h (colourExpansion ρ v P) = H.unitIso P.surface h (v P) := by
  obtain ⟨N, R, hR⟩ := hmod.1.exists_representativeSet
  refine closed_eq_of_connected v _ hunion (keepsUnion_colourExpansion ρ hunion)
    (fun P h hW => ?_) (fun P h hc => ?_) P h
  · have : IsEmpty (Fin P.graph.coupons) := ⟨fun c => hW.elim (P.graph.coupon c 0)⟩
    have harc : IsEmpty P.graph.Arc := ⟨fun a => IsEmpty.false a.1⟩
    have h₁ := unitIso_vector_of_isEmpty H v hspan hunion P h hW
    simp only [colourExpansion, map_sum, h₁, choices]
    rw [Finset.sum_eq_single (fun a => (harc.false a).elim)
      (fun b _ hb => (hb (funext fun a => (harc.false a).elim)).elim)
      fun hn => (hn (Fintype.mem_piFinset.2 fun a => (harc.false a).elim)).elim]
    exact unitIso_vector_of_isEmpty H v hspan hunion (splitFilling ρ P _) h hW
  · obtain ⟨⟨Q⟩, hQ⟩ := hclosed P h hc
    rw [hQ Q N R fun a => hR.isRepresentativeSimples a]
    simp only [colourExpansion, map_sum]
    have hval : ∀ κ, H.unitIso P.surface h (splitVector ρ v P κ) =
        D ^ (-(Q.components : ℤ) - 1) * ∑ l : ∀ c, Fin (N (Q.linkDegree c)),
          (∏ c, PivotalCategoryB.scalarDim k (R _ (l c))) *
            Q.drawnTrace (A := splitColour ρ P κ) (fun a => ρ.mem (P.colouring.colour_mem a) _)
              (fun c => (hR.isRepresentativeSimples _).mem (l c)) fun c =>
                rowMap S (P.colouring.inputs c) (fun _ a => ρ.incl _ _ (κ a)) ≫ P.colouring.hom c ≫
                  rowMap S (P.colouring.outputs c) (fun _ a => ρ.proj _ _ (κ a)) := fun κ =>
      ((hclosed (splitFilling ρ P κ) h hc).2 (recolourPresentation Q _ _ _) N R
        fun a => hR.isRepresentativeSimples a).trans
          (value_recolourPresentation Q _ _ _ D N R fun a => (hR.isRepresentativeSimples a).mem)
    refine (Finset.sum_congr rfl fun κ _ => hval κ).trans ?_
    simp only [Q.value_eq_sum_drawnTrace]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [← Finset.mul_sum]
    refine congrArg _ ?_
    symm
    refine (Q.drawnTrace_eq_sum hunit P.colouring.colour_mem (B := fun c => R _ (l c))
      (fun c => (hR.isRepresentativeSimples _).mem (l c)) P.colouring.hom
      (M := fun a => Fin (ρ.card (P.colouring.degree a) (P.colouring.colour a)))
      (U := fun a i => ρ.colour (P.colouring.degree a) (P.colouring.colour a) i)
      (fun a i => ρ.mem (P.colouring.colour_mem a) i) (fun a i => ρ.proj _ _ i)
      (fun a i => ρ.incl _ _ i)
      (fun a => (Fin.sum_univ_eq_sum_range
        (fun i => ρ.proj _ _ i ≫ ρ.incl (P.colouring.degree a) (P.colouring.colour a) i) _).trans
          (ρ.sum_eq (P.colouring.colour_mem a)))
      (fun a i => ρ.proj_incl_proj (P.colouring.colour_mem a) i)
      (fun a i => ρ.incl_proj_incl (P.colouring.colour_mem a) i)
      (M' := fun _ => Unit) (W := fun c _ => R _ (l c))
      (fun c _ => (hR.isRepresentativeSimples _).mem (l c)) (fun c _ => 𝟙 _) (fun c _ => 𝟙 _)
      (fun c => by simp) fun c _ => by simp).trans ?_
    simp only [Fintype.sum_unique]
    refine Finset.sum_bij' (fun κ _ a => (κ a).val)
      (fun κ hκ a => ⟨κ a, Finset.mem_range.1 (Fintype.mem_piFinset.1 hκ a)⟩)
      (fun κ _ => Fintype.mem_piFinset.2 fun a => Finset.mem_range.2 (κ a).isLt)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) fun κ _ => rfl

end ShortProofs.SurgeryHQFT

end
