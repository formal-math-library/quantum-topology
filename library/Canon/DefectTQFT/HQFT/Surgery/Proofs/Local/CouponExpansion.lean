/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.CouponLinear
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.IndexSums
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.Recolour
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.Spanning

/-!
# Expansion of vectors in the morphisms of the coupons

A rule writes every morphism as a finite combination, depending on the labels of its two rows: the
group elements, degrees and colours.  It expands the vector of a filling into the combination of
the vectors of the fillings with one term at every coupon.  The expansion keeps the
laws of vectors and, for the surgery formula, the closed values.

## Main definitions

* `ShortProofs.SurgeryHQFT.couponLabels`: the labels at a coupon.
* `ShortProofs.SurgeryHQFT.HomRule`: rules.
* `ShortProofs.SurgeryHQFT.termFilling`, `couponExpansion`: the terms and the expansion.

## Main results

* `ShortProofs.SurgeryHQFT.keepsGluing_couponExpansion`, `keepsUnion_couponExpansion`: the laws.
* `ShortProofs.SurgeryHQFT.couponExpansion_closed`: the closed values.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique FurtherProofs.HQFTComparison
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The group elements, degrees and colours along a row. -/
def rowLabels {ι : Type} (d : ι → G) (V : ι → C) (r : List (G × ι)) : List (G × G × C) :=
  r.map fun e => (e.1, d e.2, V e.2)

omit [Group G] [Category.{v} C] [Preadditive C] [MonoidalCategory C] in
/-- The labels along the image of a row are those along the row, when they correspond. -/
theorem rowLabels_map {ι ι' : Type} {j : ι → ι'} {d : ι' → G} {V : ι' → C} {d' : ι → G}
    {V' : ι → C} (hd : ∀ a, d (j a) = d' a) (hV : ∀ a, V (j a) = V' a) (r : List (G × ι)) :
    rowLabels d V (r.map (Prod.map id j)) = rowLabels d' V' r := by
  simp [rowLabels, List.map_map, Function.comp_def, hd, hV]

variable (k G C) in
/-- A rule that writes every morphism between rows with given labels as a finite combination. -/
structure HomRule where
  /-- The number of terms. -/
  card : List (G × G × C) × List (G × G × C) → ∀ {A B : C}, (A ⟶ B) → ℕ
  /-- The coefficients. -/
  coeff : List (G × G × C) × List (G × G × C) → ∀ {A B : C}, (A ⟶ B) → ℕ → k
  /-- The terms. -/
  part : List (G × G × C) × List (G × G × C) → ∀ {A B : C}, (A ⟶ B) → ℕ → (A ⟶ B)
  sum_eq : ∀ (t : List (G × G × C) × List (G × G × C)) {A B : C} (f : A ⟶ B),
    f = ∑ i ∈ Finset.range (card t f), coeff t f i • part t f i

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {H : HQFT.{0} X x 2 k} (η : HomRule k G C)

/-- The labels along the inputs and along the outputs of a coupon. -/
def couponLabels (P : Filling S φ) (c : Fin P.graph.coupons) :
    List (G × G × C) × List (G × G × C) :=
  (rowLabels P.colouring.degree P.colouring.colour (P.colouring.inputs c),
    rowLabels P.colouring.degree P.colouring.colour (P.colouring.outputs c))

/-- The choices of a term at every coupon. -/
def termChoices (P : Filling S φ) : Finset (Fin P.graph.coupons → ℕ) :=
  Fintype.piFinset fun c => Finset.range (η.card (couponLabels P c) (P.colouring.hom c))

/-- The filling with the chosen term at every coupon. -/
def termFilling (P : Filling S φ) (l : Fin P.graph.coupons → ℕ) : Filling S φ :=
  recolour P P.colouring.colour P.colouring.colour_mem fun c =>
    η.part (couponLabels P c) (P.colouring.hom c) (l c)

/-- The vector of the filling with the chosen terms, in the space of the surface of the filling. -/
def termValue (w : ∀ P : Filling S φ, H.space P.surface) (P : Filling S φ)
    (l : Fin P.graph.coupons → ℕ) : H.space P.surface :=
  w (termFilling η P l)

/-- The weighted vector of the filling with the chosen terms. -/
def termVector (w : ∀ P : Filling S φ, H.space P.surface) (P : Filling S φ)
    (l : Fin P.graph.coupons → ℕ) : H.space P.surface :=
  (∏ c, η.coeff (couponLabels P c) (P.colouring.hom c) (l c)) • termValue η w P l

/-- The expansion of the vector of a filling in the morphisms of its coupons. -/
def couponExpansion (w : ∀ P : Filling S φ, H.space P.surface) (P : Filling S φ) :
    H.space P.surface :=
  ∑ l ∈ termChoices η P, termVector η w P l

variable {P P' Q : Filling S φ} {j : P.bare.W → Q.bare.W}

/-- An image has the labels of the coupon. -/
theorem couponLabels_index (F : P.GraphImage Q j) (c : Fin P.graph.coupons) :
    couponLabels Q (F.index c) = couponLabels P c := by
  rw [couponLabels, inputs_image F c, outputs_image F c,
    rowLabels_map (degree_image F) F.colour_eq, rowLabels_map (degree_image F) F.colour_eq]
  rfl

omit [MonoidalCategory C] [Group G] in
/-- The rule commutes with renamed ends. -/
theorem card_eqToHom (t : List (G × G × C) × List (G × G × C)) {A A' B B' : C} {f : A ⟶ B}
    {f' : A' ⟶ B'} (h : A' = A) (h' : B = B') (hf : f' = eqToHom h ≫ f ≫ eqToHom h') :
    η.card t f' = η.card t f ∧ ∀ i, η.coeff t f' i = η.coeff t f i ∧
      η.part t f' i = eqToHom h ≫ η.part t f i ≫ eqToHom h' := by
  subst h h'
  obtain rfl : f' = f := by simpa using hf
  simp

/-- An image has as many terms as the coupon. -/
theorem card_index (F : P.GraphImage Q j) (c : Fin P.graph.coupons) :
    η.card (couponLabels Q (F.index c)) (Q.colouring.hom (F.index c)) =
      η.card (couponLabels P c) (P.colouring.hom c) := by
  obtain ⟨h, h', hc⟩ := F.hom_eq c
  rw [couponLabels_index F c]
  exact (card_eqToHom η _ h h' hc).1

/-- An image has the coefficients of the coupon. -/
theorem coeff_index (F : P.GraphImage Q j) (c : Fin P.graph.coupons) (i : ℕ) :
    η.coeff (couponLabels Q (F.index c)) (Q.colouring.hom (F.index c)) i =
      η.coeff (couponLabels P c) (P.colouring.hom c) i := by
  obtain ⟨h, h', hc⟩ := F.hom_eq c
  rw [couponLabels_index F c]
  exact ((card_eqToHom η _ h h' hc).2 i).1

/-- The terms of an image are images of terms. -/
theorem exists_graphImage_term (F : P.GraphImage Q j) (l : Fin Q.graph.coupons → ℕ) :
    ∃ F' : (termFilling η P (l ∘ F.index)).GraphImage (termFilling η Q l) j,
      F'.index = F.index :=
  ⟨graphImageRecolour F F.colour_eq fun c => by
    obtain ⟨h, h', hc⟩ := F.hom_eq c
    refine ⟨h, h', ?_⟩
    rw [couponLabels_index F c]
    exact ((card_eqToHom η _ h h' hc).2 (l (F.index c))).2, rfl⟩

variable {w : ∀ P : Filling S φ, H.space P.surface}

/-- The expansion keeps gluing. -/
theorem keepsGluing_couponExpansion (hw : KeepsGluing H w) :
    KeepsGluing H (couponExpansion η w) := by
  intro P W Q f g e F he hb hmap
  unfold couponExpansion
  rw [map_sum, map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (sum_piFinset_comp hb
    (fun c => Finset.range (η.card (couponLabels Q c) (Q.colouring.hom c))) _
    (fun c => congrArg Finset.range (card_index η F c))
    fun l => H.act e (H.τ W (H.act f (termVector η w P l))))
  obtain ⟨F', hF'⟩ := exists_graphImage_term η F l
  have hp : ∏ c, η.coeff (couponLabels Q c) (Q.colouring.hom c) (l c) =
      ∏ c, η.coeff (couponLabels P c) (P.colouring.hom c) ((l ∘ F.index) c) := by
    rw [← (Equiv.ofBijective F.index hb).prod_comp]
    exact Finset.prod_congr rfl fun c _ => coeff_index η F c _
  have hb' : Bijective F'.index := by rw [hF']; exact hb
  simp only [termVector, map_smul, hp]
  exact congrArg _ (hw (termFilling η P (l ∘ F.index)) W (termFilling η Q l) f g e F' he hb' hmap)

/-- The expansion keeps disjoint unions. -/
theorem keepsUnion_couponExpansion (hw : KeepsUnion H w) :
    KeepsUnion H (couponExpansion η w) := by
  intro P P' Q D₀ D₁ F F' hi hj hcompl
  unfold couponExpansion
  rw [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  refine (map_sum (H.tensorIso D₁) _ _).trans (Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
    (sum_piFinset_sum (bijective_index F F' hcompl)
      (fun c => Finset.range (η.card (couponLabels Q c) (Q.colouring.hom c))) _ _
      (fun c => congrArg Finset.range (card_index η F c))
      (fun c => congrArg Finset.range (card_index η F' c))
      fun l₁ l₂ => termVector η w P l₁ ⊗ₜ[k] termVector η w P' l₂))
  obtain ⟨G₁, h₁⟩ := exists_graphImage_term η F l
  obtain ⟨G₂, h₂⟩ := exists_graphImage_term η F' l
  have hp : ∏ c, η.coeff (couponLabels Q c) (Q.colouring.hom c) (l c) =
      (∏ c, η.coeff (couponLabels P c) (P.colouring.hom c) ((l ∘ F.index) c)) *
        ∏ c, η.coeff (couponLabels P' c) (P'.colouring.hom c) ((l ∘ F'.index) c) := by
    rw [← (Equiv.ofBijective _ (bijective_index F F' hcompl)).prod_comp, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => coeff_index η F c _)
      (Finset.prod_congr rfl fun c _ => coeff_index η F' c _)
  have hc : IsCompl (range G₁.index) (range G₂.index) := by rw [h₁, h₂]; exact hcompl
  simp only [termVector, map_smul, hp, TensorProduct.smul_tmul_smul]
  exact congrArg _ (hw (termFilling η P (l ∘ F.index)) (termFilling η P' (l ∘ F'.index))
    (termFilling η Q l) D₀ D₁ G₁ G₂ hi hj hc)

variable [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : k} {v : ∀ P : Filling S φ, H.space P.surface}

/-- **The expansion has the closed values of the surgery vectors.** -/
theorem couponExpansion_closed (hunit : Bijective (algebraMap k (End (𝟙_ C))))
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
    H.unitIso P.surface h (couponExpansion η v P) = H.unitIso P.surface h (v P) := by
  obtain ⟨N, R, hR⟩ := hmod.1.exists_representativeSet
  refine closed_eq_of_connected v _ hunion (keepsUnion_couponExpansion η hunion)
    (fun P h hW => ?_) (fun P h hc => ?_) P h
  · have hc : IsEmpty (Fin P.graph.coupons) := ⟨fun c => hW.elim (P.graph.coupon c 0)⟩
    simp only [couponExpansion, map_sum, termChoices, termVector, map_smul,
      unitIso_vector_of_isEmpty H v hspan hunion P h hW]
    rw [Finset.sum_eq_single (fun c => (hc.false c).elim)
      (fun b _ hb => (hb (funext fun c => (hc.false c).elim)).elim)
      fun hn => (hn (Fintype.mem_piFinset.2 fun c => (hc.false c).elim)).elim]
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact unitIso_vector_of_isEmpty H v hspan hunion (termFilling η P _) h hW
  · obtain ⟨⟨Q⟩, hQ⟩ := hclosed P h hc
    rw [hQ Q N R fun a => hR.isRepresentativeSimples a]
    simp only [couponExpansion, map_sum, termVector, map_smul, smul_eq_mul]
    have hval : ∀ l, H.unitIso P.surface h (termValue η v P l) =
        D ^ (-(Q.components : ℤ) - 1) * ∑ i : ∀ c, Fin (N (Q.linkDegree c)),
          (∏ c, PivotalCategoryB.scalarDim k (R _ (i c))) *
            Q.drawnTrace P.colouring.colour_mem
              (fun c => (hR.isRepresentativeSimples _).mem (i c))
              fun c => η.part (couponLabels P c) (P.colouring.hom c) (l c) := fun l =>
      ((hclosed (termFilling η P l) h hc).2 (recolourPresentation Q _ _ _) N R
        fun a => hR.isRepresentativeSimples a).trans
          (value_recolourPresentation Q _ _ _ D N R fun a => (hR.isRepresentativeSimples a).mem)
    refine (Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (hval l)).trans ?_
    simp only [Q.value_eq_sum_drawnTrace]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [drawnTrace_eq_sum_hom hunit Q _ _
      (fun c => Finset.range (η.card (couponLabels P c) (P.colouring.hom c)))
      (fun c => η.coeff (couponLabels P c) (P.colouring.hom c))
      (fun c => η.part (couponLabels P c) (P.colouring.hom c)) _
      (fun c => η.sum_eq _ (P.colouring.hom c)), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

end ShortProofs.SurgeryHQFT

end
