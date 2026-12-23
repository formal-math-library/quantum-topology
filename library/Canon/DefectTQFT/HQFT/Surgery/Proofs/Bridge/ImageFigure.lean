/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Neutral
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Ribbons

/-!
# Figures of carried coloured graphs

If a map carries coupons, arcs and colours of a graph of thickened pieces to those of another, it
carries the coloured figure of the first to the part of the second figure over the image pieces.

## Main results

* `ShortProofs.SurgeryHQFT.figure_fillingColours_graphImage`: a graph image meeting every coupon.
* `ShortProofs.SurgeryHQFT.figure_fillingColours_union`: two graph images meeting every coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat FieldTheoryResults.SurgeryHQFT RibbonGraphB DGGPR
open DefectTQFT HQFT
open scoped Manifold ContDiff Topology

noncomputable section

universe w v' v u

namespace ShortProofs.SurgeryHQFT

variable {X X' : Type v'} [TopologicalSpace X] [TopologicalSpace X'] {x : X} {x' : X'}
  {V : XCobordism.{0} X x 2} {V' : XCobordism.{0} X' x' 2}
  {Γ : RibbonGraph V.toCobordism} {Γ' : RibbonGraph V'.toCobordism}
  {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The coloured points over the middle line of an arc. -/
private def arcPoints (γ : GraphColours Γ A) (a : Γ.Arc) :
    Set (Σ y : V.W, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × A) :=
  {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ ε : ℝ,
      z = ⟨midline Γ a s,
        α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        γ.colour a⟩}

private theorem mem_fst_figure {γ : GraphColours Γ A}
    {z : Σ y : V.W, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × A} :
    z ∈ γ.figure.1 ↔ ∃ a, z ∈ arcPoints γ a := by
  simp only [GraphColours.figure, arcPoints, Set.mem_ofPred_eq]

/-- The box is a set of unique differentiability. -/
theorem uniqueMDiffWithinAt_box {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) box p :=
  uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (((uniqueDiffOn_Icc_zero_one).prod ((uniqueDiffOn_Icc_zero_one).prod
      (uniqueDiffOn_Icc (by norm_num)))) p hp)

/-- Boxes that correspond on the box have corresponding differentials there. -/
theorem mfderiv_box_eq {W W' : HQFT.Cobordism.{0} 2} {e : ℝ × ℝ × ℝ → W.W}
    {e' : ℝ × ℝ × ℝ → W'.W} {j : W.W → W'.W} (he : IsBoxEmbedding W e)
    (he' : IsBoxEmbedding W' e') (h : ∀ p ∈ box, e' p = j (e p)) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (e p)) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (e p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e p v) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e' p v := by
  have hd := IsBoxEmbedding.mdifferentiableAt he hp
  have hd' := IsBoxEmbedding.mdifferentiableAt he' hp
  have hu := uniqueMDiffWithinAt_box hp
  have e₁ : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ e) p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ e) box p :=
    (mfderivWithin_eq_mfderiv hu (hj.comp p hd)).symm
  have e₂ : mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ e) box p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e' box p :=
    mfderivWithin_congr (fun q hq => (h q hq).symm) (h p hp).symm
  have e₃ : mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e' box p =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e' p := mfderivWithin_eq_mfderiv hu hd'
  have e₄ := mfderiv_comp p hj hd
  have e₅ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ e) p :
      (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e' p := (e₁.trans e₂).trans e₃
  exact (congrArg (fun L => L v) e₄).symm.trans (congrArg (fun L => L v) e₅)

/-- A map carrying the pieces and colours of a graph to pieces and colours of another carries the
figure to the part over the image pieces. -/
theorem figure_map_of_pieces (γ : GraphColours Γ A) (γ' : GraphColours Γ' A) {j : V.W → V'.W}
    (hj : ∀ w ∈ Γ.support, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)
    {κ : Fin Γ.coupons → Fin Γ'.coupons} {ι : Γ.Arc → Γ'.Arc}
    (hc : ∀ c, ∀ p ∈ box, Γ'.coupon (κ c) p = j (Γ.coupon c p))
    (ha : ∀ a, ∀ p ∈ box, Γ'.arc (ι a) p = j (Γ.arc a p))
    (hcol : ∀ a, γ'.colour (ι a) = γ.colour a)
    (hhom : ∀ c, Arrow.mk (γ'.hom (κ c)) = Arrow.mk (γ.hom c)) :
    γ.figure.map j = ({z | ∃ a, z ∈ arcPoints γ' (ι a)},
      {w | ∃ c, w.2 = Arrow.mk (γ'.hom (κ c)) ∧
        IsSameCoupon (unitSquare.domRestrict (square Γ' (κ c))) w.1}) := by
  have hmid : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (midline Γ a s) := fun a s hs =>
    hj _ (Or.inr (mem_iUnion.2 ⟨a, (1 / 2, s, 0), ⟨rfl, hs, rfl⟩, rfl⟩))
  have hsq : ∀ c, (j ∘ unitSquare.domRestrict (square Γ c)) =
      unitSquare.domRestrict (square Γ' (κ c)) := fun c =>
    funext fun q => (hc c _ (square_mem_box q.2)).symm
  have hkey : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β ε : ℝ,
      (⟨midline Γ' (ι a) s,
        α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc (ι a)) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc (ι a)) (1 / 2, s, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc (ι a)) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        γ'.colour (ι a)⟩ :
          Σ y : V'.W, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × A) =
      ⟨j (midline Γ a s),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (midline Γ a s)
          (α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ))),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (midline Γ a s)
          (β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
              ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
            ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
              ((0 : ℝ), (1 : ℝ), (0 : ℝ))),
        γ.colour a⟩ := by
    intro a s hs α β ε
    have hd := mfderiv_box_eq (Γ.isBoxEmbedding_arc a) (Γ'.isBoxEmbedding_arc (ι a)) (ha a)
      (midline_mem_box hs) (hmid a s hs)
    set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (midline Γ a s)
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
    have hd' : ∀ v, L (D v) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc (ι a)) (1 / 2, s, 0) v := hd
    rw [hcol]
    refine figurePoint_ext (ha a _ (midline_mem_box hs)) ?_ ?_ _
    · show _ = L (α • D _)
      rw [map_smul, hd']
      rfl
    · show _ = L (β • D _ + ε • D _)
      rw [map_add, map_smul, map_smul, hd', hd']
      rfl
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩ := mem_fst_figure.1 hz₀
      exact ⟨a, s, hs, α, hα, β, hβ, ε, (hkey a s hs α β ε).symm⟩
    · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
      exact ⟨_, mem_fst_figure.2 ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩, (hkey a s hs α β ε).symm⟩
  · constructor
    · rintro ⟨w₀, ⟨c, e, h⟩, rfl⟩
      exact ⟨c, e.trans (hhom c).symm, hsq c ▸ h.comp_left j⟩
    · rintro ⟨c, e, ρ, hρ, hb⟩
      refine ⟨(unitSquare.domRestrict (square Γ c) ∘ ρ, w.2),
        ⟨c, e.trans (hhom c), ρ, fun _ => rfl, hb⟩, Prod.ext (funext fun q => ?_) rfl⟩
      show j (unitSquare.domRestrict (square Γ c) (ρ q)) = w.1 q
      rw [hρ q, ← congrFun (hsq c) (ρ q)]
      rfl

variable {V'' : XCobordism.{0} X' x' 2} {Γ'' : RibbonGraph V''.toCobordism}

section Filling

variable {Y : Type v'} [TopologicalSpace Y] {y : Y} {k : Type w} [Field k] [Preadditive A]
  [Linear k A] [MonoidalPreadditive A] [BraidedCategory A]

omit [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] in
/-- The cons isomorphism with equal entries. -/
theorem tensorListCons_whisker_congr {a b : A} (ha : a = b) {L M : List A} (hL : L = M) {R R' : A}
    (hR : R = R') (f : tensorList L ⟶ R) (f' : tensorList M ⟶ R')
    (hf : f = eqToHom (congrArg tensorList hL) ≫ f' ≫ eqToHom hR.symm) :
    (tensorListCons a L).hom ≫ a ◁ f =
      eqToHom (by rw [ha, hL]) ≫ ((tensorListCons b M).hom ≫ b ◁ f') ≫
        eqToHom (by rw [ha, hR]) := by
  subst ha hL hR
  simp at hf
  subst hf
  simp

/-- Rows with the same colours have the same identification with the product of colours. -/
theorem rowIso_congr {ι ι' : Type} (col : ι → A) (col' : ι' → A) :
    ∀ (l : List (PUnit.{1} × ι)) (l' : List (PUnit.{1} × ι'))
      (h : (l.map fun p => col p.2) = l'.map fun p => col' p.2),
      ∃ h' : rowObj (BraidedGCrossed.overPUnit k A) col l =
          rowObj (BraidedGCrossed.overPUnit k A) col' l',
        (rowIso k col l).hom =
          eqToHom (congrArg tensorList h) ≫ (rowIso k col' l').hom ≫ eqToHom h'.symm
  | [], [], _ => ⟨rfl, ((Category.id_comp _).trans (Category.id_comp _)).symm⟩
  | a :: l, b :: l', h => by
    obtain ⟨hab, hl⟩ := List.cons.inj h
    obtain ⟨h', e⟩ := rowIso_congr col col' l l' hl
    exact ⟨congrArg₂ (fun p q : A => p ⊗ q) hab h',
      tensorListCons_whisker_congr hab hl h' _ _ e⟩

variable {φ : FundamentalGroup.Concat Y y ≃* PUnit.{1}}
  {P Q : Filling (BraidedGCrossed.overPUnit k A) φ} {j : P.bare.W → Q.bare.W}

omit [MonoidalCategory A] [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] in
/-- Morphisms conjugated by corresponding isomorphisms are the same arrow. -/
theorem arrow_mk_conj {T T' R R' U U' S S' a a' b b' : A} {e : T ≅ R} {e' : T' ≅ R'} {d : U ≅ S}
    {d' : U' ≅ S'} {f : R ⟶ S} {f' : R' ⟶ S'} (hT : T = T') (hR : R = R') (hU : U = U')
    (hS : S = S') (he : e.hom = eqToHom hT ≫ e'.hom ≫ eqToHom hR.symm)
    (hd : d.hom = eqToHom hU ≫ d'.hom ≫ eqToHom hS.symm)
    (hf : f = eqToHom hR ≫ f' ≫ eqToHom hS.symm) (p : a = T) (p' : a' = T') (q : U = b)
    (q' : U' = b') :
    Arrow.mk (eqToHom p ≫ e.hom ≫ f ≫ d.inv ≫ eqToHom q) =
      Arrow.mk (eqToHom p' ≫ e'.hom ≫ f' ≫ d'.inv ≫ eqToHom q') := by
  subst hT hR hU hS p p' q q'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he hd hf ⊢
  obtain rfl : e = e' := Iso.ext he
  obtain rfl : d = d' := Iso.ext hd
  rw [hf]

/-- The morphism of an image coupon is that of the coupon. -/
theorem arrow_hom_graphImage (F : P.GraphImage Q j) (c : Fin P.graph.coupons) :
    Arrow.mk ((fillingColours Q).hom (F.index c)) = Arrow.mk ((fillingColours P).hom c) := by
  have hperm : ∀ i, Q.graph.perm.symm ⟨F.index c, Fin.cast (F.size_eq c) i⟩ =
      ⟨F.index (P.graph.perm.symm ⟨c, i⟩).1,
        Fin.cast (F.size_eq _) (P.graph.perm.symm ⟨c, i⟩).2⟩ := fun i => by
    rw [Equiv.symm_apply_eq, F.perm_eq]
    have e := P.graph.perm.apply_symm_apply ⟨c, i⟩
    exact congrArg (fun a : P.graph.Arc =>
      (⟨F.index a.1, Fin.cast (F.size_eq a.1) a.2⟩ : Q.graph.Arc)) e.symm
  have hin : ((List.ofFn fun i => (Q.colouring.inElem (F.index c) i,
      (⟨F.index c, i⟩ : Q.graph.Arc))).map fun p => Q.colouring.colour p.2) =
      (List.ofFn fun i => (P.colouring.inElem c i, (⟨c, i⟩ : P.graph.Arc))).map
        fun p => P.colouring.colour p.2 := by
    simp only [List.map_ofFn]
    rw [List.ofFn_congr (F.size_eq c).symm]
    exact congrArg List.ofFn (funext fun i => F.colour_eq ⟨c, i⟩)
  have hout : ((List.ofFn fun i => (Q.colouring.outElem (F.index c) i,
      Q.graph.perm.symm ⟨F.index c, i⟩)).map fun p => Q.colouring.colour p.2) =
      (List.ofFn fun i => (P.colouring.outElem c i, P.graph.perm.symm ⟨c, i⟩)).map
        fun p => P.colouring.colour p.2 := by
    simp only [List.map_ofFn]
    rw [List.ofFn_congr (F.size_eq c).symm]
    exact congrArg List.ofFn (funext fun i =>
      (congrArg Q.colouring.colour (hperm i)).trans (F.colour_eq _))
  obtain ⟨h₁, e₁⟩ := rowIso_congr (k := k) _ _ _ _ hin
  obtain ⟨h₂, e₂⟩ := rowIso_congr (k := k) _ _ _ _ hout
  obtain ⟨g, g', hg⟩ := F.hom_eq c
  exact arrow_mk_conj (congrArg tensorList hin) h₁ (congrArg tensorList hout) h₂ e₁ e₂ hg _ _ _ _

/-- The figure under a graph image is the part of the figure over the image pieces. -/
theorem figure_map_fillingColours (F : P.GraphImage Q j)
    (hj : ∀ w ∈ P.graph.support, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w) :
    (fillingColours P).figure.map j =
      ({z | ∃ a : P.graph.Arc,
          z ∈ arcPoints (fillingColours Q) ⟨F.index a.1, Fin.cast (F.size_eq a.1) a.2⟩},
        {w | ∃ c, w.2 = Arrow.mk ((fillingColours Q).hom (F.index c)) ∧
          IsSameCoupon (unitSquare.domRestrict (square Q.graph (F.index c))) w.1}) :=
  figure_map_of_pieces (fillingColours P) (fillingColours Q) hj F.coupon_eq F.arc_eq F.colour_eq
    (arrow_hom_graphImage F)

/-- **The figure of an image**: a graph image meeting every coupon carries figure to figure. -/
theorem figure_fillingColours_graphImage (F : P.GraphImage Q j)
    (hF : Function.Surjective F.index)
    (hj : ∀ w ∈ P.graph.support, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w) :
    (fillingColours Q).figure = (fillingColours P).figure.map j := by
  rw [figure_map_fillingColours F hj]
  refine Prod.ext (Set.ext fun z => mem_fst_figure.trans ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨c', i⟩, hz⟩
    obtain ⟨c, rfl⟩ := hF c'
    exact ⟨⟨c, Fin.cast (F.size_eq c).symm i⟩, hz⟩
  · rintro ⟨a, hz⟩
    exact ⟨_, hz⟩
  · rintro ⟨c', hw⟩
    obtain ⟨c, rfl⟩ := hF c'
    exact ⟨c, hw⟩
  · rintro ⟨c, hw⟩
    exact ⟨_, hw⟩

variable {P' : Filling (BraidedGCrossed.overPUnit k A) φ} {j' : P'.bare.W → Q.bare.W}

/-- **The figure of a union**: two graph images that meet every coupon. -/
theorem figure_fillingColours_union (F : P.GraphImage Q j) (F' : P'.GraphImage Q j')
    (hF : Set.range F.index ∪ Set.range F'.index = univ)
    (hj : ∀ w ∈ P.graph.support, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)
    (hj' : ∀ w ∈ P'.graph.support, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j' w) :
    (fillingColours Q).figure = (((fillingColours P).figure.map j).1 ∪
        ((fillingColours P').figure.map j').1,
      ((fillingColours P).figure.map j).2 ∪ ((fillingColours P').figure.map j').2) := by
  rw [figure_map_fillingColours F hj, figure_map_fillingColours F' hj']
  refine Prod.ext (Set.ext fun z => mem_fst_figure.trans ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨c', i⟩, hz⟩
    rcases (Set.eq_univ_iff_forall.1 hF) c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨⟨c, Fin.cast (F.size_eq c).symm i⟩, hz⟩
    · exact Or.inr ⟨⟨c, Fin.cast (F'.size_eq c).symm i⟩, hz⟩
  · rintro (⟨a, hz⟩ | ⟨a, hz⟩) <;> exact ⟨_, hz⟩
  · rintro ⟨c', hw⟩
    rcases (Set.eq_univ_iff_forall.1 hF) c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨c, hw⟩
    · exact Or.inr ⟨c, hw⟩
  · rintro (⟨c, hw⟩ | ⟨c, hw⟩) <;> exact ⟨_, hw⟩

end Filling

end ShortProofs.SurgeryHQFT

end
