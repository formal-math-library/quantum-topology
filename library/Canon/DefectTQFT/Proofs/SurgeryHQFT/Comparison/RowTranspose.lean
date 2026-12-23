/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.StateSum.RowLetter
import Canon.Lemmas.TensorCat.GCentre.InductionColour
import Canon.Lemmas.TensorCat.GCentre.SegmentCrossing
import Canon.Lemmas.TensorCat.GCentre.SegmentDual

/-!
# The surgery rows and the rows of the state sum are dual

Colour a component `c` of degree `d c` by the induction of `S (lo c) ⊗ S' (hi c)`.  A strand
`(g, c)` of a surgery row is then `I_g⁻¹` of this product, and the induced object of the slit
`(g⁻¹, hi c, lo c)` is its dual.  So the rows of slits, in the reversed order, are dual to the
surgery rows, and the morphisms of letters are the mates of the crossings.

## Main definitions

* `DefectTQFT.SurgeryHQFT.dualRow`: the slits of a surgery row.
* `DefectTQFT.SurgeryHQFT.rowPairing`: the pairing of a surgery row with the row of its slits.

## Main results

* `DefectTQFT.SurgeryHQFT.rightMate_wordHom`: the mate of the morphism of a word.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] {γ : Grading G C}

section Square

variable {D₀ : Type*} [Category D₀] [MonoidalCategory D₀]

/-- A natural family followed by a morphism, between the transported objects. -/
theorem square_of_natural {A B P₀ P I K L : D₀} (f : A ⟶ I) (g : B ⟶ K) (p : P ⟶ L)
    (e : A ⊗ B ⟶ P₀ ⊗ A) (e' : I ⊗ B ⟶ P₀ ⊗ I) (κ : P₀ ⟶ P) (s : I ⊗ K ⟶ L ⊗ I)
    (hnat : f ▷ B ≫ e' = e ≫ P₀ ◁ f) (hs : e' ≫ (κ ≫ p) ▷ I = I ◁ g ≫ s) :
    (e ≫ κ ▷ A) ≫ (p ⊗ₘ f) = (f ⊗ₘ g) ≫ s := by
  rw [MonoidalCategory.tensorHom_def f g, Category.assoc (f ▷ B), ← hs, reassoc_of% hnat,
    whisker_exchange, comp_whiskerRight, Category.assoc, Category.assoc,
    MonoidalCategory.tensorHom_def]

/-- Morphisms that agree along isomorphisms whose mates are identities have equal mates. -/
theorem rightMate_of_square {A A' B B' P P' Q Q' I K L M : D₀} {_ : ExactPairing A A'}
    {_ : ExactPairing B B'} {_ : ExactPairing P P'} {_ : ExactPairing Q Q'} {_ : ExactPairing I A'}
    {_ : ExactPairing K B'} {_ : ExactPairing L P'} {_ : ExactPairing M Q'} {F : A ⊗ B ⟶ P ⊗ Q}
    {F' : I ⊗ K ⟶ L ⊗ M} (f : A ⟶ I) (g : B ⟶ K) (p : P ⟶ L) (q : Q ⟶ M)
    (hf : rightMate A A' I A' f = 𝟙 A') (hg : rightMate B B' K B' g = 𝟙 B')
    (hp : rightMate P P' L P' p = 𝟙 P') (hq : rightMate Q Q' M Q' q = 𝟙 Q')
    (h : F ≫ (p ⊗ₘ q) = (f ⊗ₘ g) ≫ F') :
    rightMate (A ⊗ B) (B' ⊗ A') (P ⊗ Q) (Q' ⊗ P') F =
      rightMate (I ⊗ K) (B' ⊗ A') (L ⊗ M) (Q' ⊗ P') F' := by
  have hm := congrArg (rightMate (A ⊗ B) (B' ⊗ A') (L ⊗ M) (Q' ⊗ P')) h
  rw [rightMate_comp (Y' := Q' ⊗ P') F, rightMate_comp (Y' := B' ⊗ A') (f ⊗ₘ g),
    MonoidalCategory.tensorHom_def p, MonoidalCategory.tensorHom_def f,
    rightMate_comp (Y' := Q' ⊗ P'), rightMate_comp (Y' := B' ⊗ A') (f ▷ B),
    rightMate_whiskerRight, rightMate_whiskerRight, rightMate_whiskerLeft, rightMate_whiskerLeft,
    hf, hg, hp, hq] at hm
  simpa using hm

/-- The mate of an inverse is the inverse of the mate. -/
theorem rightMate_inv_eq {X X' Y Y' : D₀} {_ : ExactPairing X X'} {_ : ExactPairing Y Y'}
    (e : X ≅ Y) (s : Y' ≅ X') (h : rightMate X X' Y Y' e.hom = s.hom) :
    rightMate Y Y' X X' e.inv = s.inv := by
  have := congrArg (rightMate Y Y' Y Y') e.inv_hom_id
  rw [rightMate_comp (Y' := X'), rightMate_id, h] at this
  rw [← Category.comp_id s.inv, ← this, Iso.inv_hom_id_assoc]

/-- The mate of a morphism of the first two of three factors. -/
theorem rightMate_firstTwo {A A' B B' P P' Q Q' Y Y' : D₀} {_ : ExactPairing A A'}
    {_ : ExactPairing B B'} {_ : ExactPairing P P'} {_ : ExactPairing Q Q'}
    {_ : ExactPairing Y Y'} (c : A ⊗ B ⟶ P ⊗ Q) :
    rightMate (A ⊗ (B ⊗ Y)) ((Y' ⊗ B') ⊗ A') (P ⊗ (Q ⊗ Y)) ((Y' ⊗ Q') ⊗ P')
        ((α_ A B Y).inv ≫ c ▷ Y ≫ (α_ P Q Y).hom) =
      (α_ Y' Q' P').hom ≫ Y' ◁ rightMate (A ⊗ B) (B' ⊗ A') (P ⊗ Q) (Q' ⊗ P') c ≫
        (α_ Y' B' A').inv := by
  rw [rightMate_comp (Y' := Y' ⊗ (B' ⊗ A')), rightMate_comp (Y' := Y' ⊗ (Q' ⊗ P')),
    rightMate_associator_hom, rightMate_associator_inv, rightMate_whiskerRight, Category.assoc]

end Square

section Rows

variable {J : Type*} {ι : Type} (hi lo : ι → J)

/-- The slit of a strand. -/
abbrev dualSlit (s : G × ι) : G × J × J :=
  (s.1⁻¹, hi s.2, lo s.2)

/-- The slits of a surgery row. -/
abbrev dualRow (r : List (G × ι)) : List (G × J × J) :=
  r.map (dualSlit hi lo)

variable {deg : J → G} {d : ι → G} (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ = (d c)⁻¹)

include hd in
/-- The degree of the slit of a strand is inverse to that of the strand. -/
theorem slotDegree_dualSlit (s : G × ι) :
    slotDegree deg (dualSlit hi lo s) = (strandDegree d s)⁻¹ := by
  rw [slotDegree, hd, strandDegree]
  group

include hd in
/-- A letter takes the slits above a crossing to those below it. -/
theorem letterRow_dualRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    letterRow deg i e (dualRow hi lo (crossRow d i e r)) = dualRow hi lo r
  | 0, true, a :: b :: r => by
    simp only [crossRow, dualRow, List.map_cons, letterRow, slotDegree_dualSlit hi lo hd]
    simp [dualSlit]
  | 0, false, a :: b :: r => by
    simp only [crossRow, dualRow, List.map_cons, letterRow, slotDegree_dualSlit hi lo hd]
    simp [dualSlit]
  | i + 1, e, a :: r =>
    congrArg (dualSlit hi lo a :: ·) (letterRow_dualRow i e r)
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | _ + 1, _, [] => by simp [crossRow, letterRow]

include hd in
/-- A word takes the slits at its top to those at its bottom. -/
theorem wordLetters_dualRow {m : ℕ} : ∀ (w : List (Fin (m - 1) × Bool)) (r : List (G × ι)),
    wordLetters deg w (dualRow hi lo (wordRow d w r)) = dualRow hi lo r
  | [], _ => rfl
  | a :: w, r => by
    rw [wordRow, wordLetters, letterRow_dualRow hi lo hd]
    exact wordLetters_dualRow w r

end Rows

variable [PivotalCategoryB C] [IsIdempotentComplete C] {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {J : Type*} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) {deg : J → G} (hS : ∀ j, γ.component (deg j) (S j))
  {ι : Type} {d : ι → G} (hi lo : ι → J)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable (S S') in
/-- The colour of a component. -/
abbrev slitColour (c : ι) : γ.GCentre :=
  induced (hR 1) (S (lo c) ⊗ S' (hi c))

variable {w : ∀ g, Fin (n g) → k}
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _) (hw0 : ∀ g i, w g i ≠ 0)

/-- The pairing of the product of two labels with the product of the two labels of a slit. -/
@[instance_reducible]
def colourPairing (c : ι) :
    ExactPairing (S (lo c) ⊗ S' (hi c)) (S (hi c) ⊗ S' (lo c)) :=
  letI := (D (lo c)).exactPairing
  letI := (D (hi c)).symm.exactPairing
  inferInstance

/-- The weighted pairing of an induced colour with the induced object of a slit. -/
@[instance_reducible]
def inducedPairing (g : G) (c : ι) :
    ExactPairing (indObj (R g) (duals (R g)) (S (lo c) ⊗ S' (hi c)))
      (cutObj S S' R (g, hi c, lo c)) :=
  letI := colourPairing D hi lo c
  biprodPairing (summand (R g) (duals (R g)) (S (lo c) ⊗ S' (hi c)))
    (summand (R g) (duals (R g)) (S (hi c) ⊗ S' (lo c))) (fun i => (w g i)⁻¹)
    (fun i => inv_ne_zero (hw0 g i))

/-- The pairing of a strand with the induced object of its slit. -/
@[instance_reducible]
def strandPairing (s : G × ι) :
    ExactPairing (cr s.1 (slitColour hR S S' hi lo s.2)).pt.1 (cutObj S S' R (dualSlit hi lo s)) :=
  letI := inducedPairing (R := R) D hi lo hw0 s.1⁻¹ s.2
  exactPairingCongrLeft (inducedCrossingIso hR an cr s.1 (S (lo s.2) ⊗ S' (hi s.2)))

/-- The pairing of a surgery row with the row of its slits. -/
@[instance_reducible]
def rowPairing : ∀ r : List (G × ι),
    ExactPairing (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1
      (slotsObj S S' R (dualRow hi lo r) (𝟙_ C))
  | [] => (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C))
  | s :: r =>
    letI := strandPairing hR an cr D hi lo hw0 s
    letI := rowPairing r
    (inferInstance : ExactPairing ((cr s.1 (slitColour hR S S' hi lo s.2)).pt.1 ⊗ _)
      (slotsObj S S' R (dualRow hi lo r) (𝟙_ C) ⊗ cutObj S S' R (dualSlit hi lo s)))

omit [IsIdempotentComplete C] in
/-- The isomorphism with an induced object is its own mate. -/
theorem rightMate_inducedCrossingIso (s : G × ι) :
    letI := inducedPairing (R := R) D hi lo hw0 s.1⁻¹ s.2
    letI := strandPairing hR an cr D hi lo hw0 s
    rightMate (cr s.1 (slitColour hR S S' hi lo s.2)).pt.1 (cutObj S S' R (dualSlit hi lo s))
        (indObj (R s.1⁻¹) (duals (R s.1⁻¹)) (S (lo s.2) ⊗ S' (hi s.2)))
        (cutObj S S' R (dualSlit hi lo s))
        (inducedCrossingIso hR an cr s.1 (S (lo s.2) ⊗ S' (hi s.2))).hom = 𝟙 _ := by
  let _ := inducedPairing (R := R) D hi lo hw0 s.1⁻¹ s.2
  let _ := strandPairing hR an cr D hi lo hw0 s
  symm
  apply eq_rightMate_of_evaluation
  rw [id_whiskerRight, Category.id_comp]
  rfl

variable (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ = (d c)⁻¹)
  (hV : ∀ c, (Crossing.structure' an cr).grading.component (d c) (slitColour hR S S' hi lo c))

include hV in
/-- A crossed colour has the degree of its strand. -/
theorem component_strand (s : G × ι) :
    γ.component (strandDegree d s) (cr s.1 (slitColour hR S S' hi lo s.2)).pt.1 :=
  (an s.1).component_of_iso (hV s.2) ((cr s.1 _).e (an s.1).V (an s.1).mem)

include hw hd hV in
/-- **The mate of a crossing of two strands** is the inverse push of the slits. -/
theorem rightMate_strandCrossing (x y : G × ι) (b : G) (hb : strandDegree d x * y.1 = b) :
    letI := strandPairing hR an cr D hi lo hw0 x
    letI := strandPairing hR an cr D hi lo hw0 y
    letI := strandPairing hR an cr D hi lo hw0 (b, y.2)
    rightMate
        ((cr x.1 (slitColour hR S S' hi lo x.2)).pt.1 ⊗ (cr y.1 (slitColour hR S S' hi lo y.2)).pt.1)
        (cutObj S S' R (dualSlit hi lo y) ⊗ cutObj S S' R (dualSlit hi lo x))
        ((cr b (slitColour hR S S' hi lo y.2)).pt.1 ⊗ (cr x.1 (slitColour hR S S' hi lo x.2)).pt.1)
        (cutObj S S' R (dualSlit hi lo x) ⊗ cutObj S S' R (dualSlit hi lo (b, y.2)))
        (((cr (strandDegree d x) (cr y.1 (slitColour hR S S' hi lo y.2)).pt).e
              (cr x.1 (slitColour hR S S' hi lo x.2)).pt.1
              (component_strand hR an cr hi lo hV x)).hom ≫
          ((Crossing.compObjIso an cr (strandDegree d x) y.1
              (slitColour hR S S' hi lo y.2)).hom ≫
            eqToHom (congrArg (fun m => (cr m (slitColour hR S S' hi lo y.2)).pt) hb)).f ▷ _) =
      segInv (hR y.1⁻¹) (hR b⁻¹) (S (hi y.2) ⊗ S' (lo y.2)) (cutObj S S' R (dualSlit hi lo x))
        (component_cutObj deg hR D hS (dualSlit hi lo x))
        (by rw [slotDegree_dualSlit hi lo hd, ← hb, mul_inv_rev]) := by
  subst hb
  let _ := inducedPairing (R := R) D hi lo hw0 x.1⁻¹ x.2
  let _ := inducedPairing (R := R) D hi lo hw0 y.1⁻¹ y.2
  let _ := inducedPairing (R := R) D hi lo hw0 (strandDegree d x * y.1)⁻¹ y.2
  let _ := strandPairing hR an cr D hi lo hw0 x
  let _ := strandPairing hR an cr D hi lo hw0 y
  let _ := strandPairing hR an cr D hi lo hw0 (strandDegree d x * y.1, y.2)
  let _ := colourPairing D hi lo y.2
  erw [eqToHom_refl, Category.comp_id]
  set α := strandDegree d x
  set pa := (cr x.1 (slitColour hR S S' hi lo x.2)).pt.1
  set Φx := inducedCrossingIso hR an cr x.1 (S (lo x.2) ⊗ S' (hi x.2)) with hΦx
  set Φy := inducedCrossingIso hR an cr y.1 (S (lo y.2) ⊗ S' (hi y.2)) with hΦy
  set Φb := inducedCrossingIso hR an cr (α * y.1) (S (lo y.2) ⊗ S' (hi y.2)) with hΦb
  have hx : γ.component α pa := component_strand hR an cr hi lo hV x
  have hI : γ.component α (indObj (R x.1⁻¹) (duals (R x.1⁻¹)) (S (lo x.2) ⊗ S' (hi x.2))) :=
    γ.of_iso Φx hx
  have he : (α * y.1)⁻¹ * α = y.1⁻¹ := by group
  have hnat := (cr α (cr y.1 (slitColour hR S S' hi lo y.2)).pt).natural hx hI Φx.hom
  have hseg := e_compObjIso_inducedCrossingIso hR an cr α y.1 (S (lo y.2) ⊗ S' (hi y.2)) _ hI he
  refine (rightMate_of_square Φx.hom Φy.hom Φb.hom Φx.hom
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 x)
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 y)
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 (α * y.1, y.2))
    (rightMate_inducedCrossingIso hR an cr D hi lo hw0 x)
    (square_of_natural Φx.hom Φy.hom Φb.hom _ _ _ _ hnat hseg)).trans ?_
  exact rightMate_segInv (hR (α * y.1)⁻¹) (hR y.1⁻¹) _ (S (hi y.2) ⊗ S' (lo y.2)) (hw _) (hw0 _)
    (hw _) (hw0 _) _ (cutObj S S' R (dualSlit hi lo x)) hI he
    (component_cutObj deg hR D hS (dualSlit hi lo x))
    (by rw [slotDegree_dualSlit hi lo hd, mul_inv_rev])

include hw hd hV in
/-- **The mate of an inverse crossing of two strands** is the push of the slits. -/
theorem rightMate_strandCrossingBack (x y : G × ι) (a : G) (ha : strandDegree d y * a = x.1) :
    letI := strandPairing hR an cr D hi lo hw0 x
    letI := strandPairing hR an cr D hi lo hw0 y
    letI := strandPairing hR an cr D hi lo hw0 (a, x.2)
    rightMate
        ((cr x.1 (slitColour hR S S' hi lo x.2)).pt.1 ⊗ (cr y.1 (slitColour hR S S' hi lo y.2)).pt.1)
        (cutObj S S' R (dualSlit hi lo y) ⊗ cutObj S S' R (dualSlit hi lo x))
        ((cr y.1 (slitColour hR S S' hi lo y.2)).pt.1 ⊗ (cr a (slitColour hR S S' hi lo x.2)).pt.1)
        (cutObj S S' R (dualSlit hi lo (a, x.2)) ⊗ cutObj S S' R (dualSlit hi lo y))
        ((eqToHom (congrArg (fun m => (cr m (slitColour hR S S' hi lo x.2)).pt) ha.symm) ≫
            (Crossing.compObjIso an cr (strandDegree d y) a
              (slitColour hR S S' hi lo x.2)).inv).f ▷ _ ≫
          ((cr (strandDegree d y) (cr a (slitColour hR S S' hi lo x.2)).pt).e
              (cr y.1 (slitColour hR S S' hi lo y.2)).pt.1
              (component_strand hR an cr hi lo hV y)).inv) =
      segHom (hR a⁻¹) (hR x.1⁻¹) (S (hi x.2) ⊗ S' (lo x.2)) (cutObj S S' R (dualSlit hi lo y))
        ((cutObj S S' R (dualSlit hi lo y))ᘁ : C)
        (component_cutObj deg hR D hS (dualSlit hi lo y))
        (by rw [slotDegree_dualSlit hi lo hd, ← ha, mul_inv_rev]) := by
  obtain ⟨x₁, x₂⟩ := x
  dsimp only at ha ⊢
  subst ha
  let _ := strandPairing hR an cr D hi lo hw0 (strandDegree d y * a, x₂)
  let _ := strandPairing hR an cr D hi lo hw0 y
  let _ := strandPairing hR an cr D hi lo hw0 (a, x₂)
  have h := rightMate_strandCrossing hR an cr D hS hi lo hw hw0 hd hV y (a, x₂) _ rfl
  erw [eqToHom_refl, Category.comp_id] at h
  erw [eqToHom_refl, Category.id_comp]
  set β := strandDegree d y
  set κ := Crossing.compObjIso an cr β a (slitColour hR S S' hi lo x₂)
  exact rightMate_inv_eq (((cr β (cr a (slitColour hR S S' hi lo x₂)).pt).e
      (cr y.1 (slitColour hR S S' hi lo y.2)).pt.1 (component_strand hR an cr hi lo hV y)) ≪≫
      whiskerRightIso (⟨κ.hom.f, κ.inv.f, iso_hom_inv_f κ, iso_inv_hom_f κ⟩ :
        (cr β (cr a (slitColour hR S S' hi lo x₂)).pt).pt.1 ≅
          (cr (β * a) (slitColour hR S S' hi lo x₂)).pt.1) _)
    (segIso (hR a⁻¹) (hR (β * a)⁻¹) (S (hi x₂) ⊗ S' (lo x₂)) (cutObj S S' R (dualSlit hi lo y))
      (component_cutObj deg hR D hS (dualSlit hi lo y))
      (by rw [slotDegree_dualSlit hi lo hd, mul_inv_rev])).symm h

omit [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- The morphism of a letter at the first position, for the inverse push. -/
theorem letterMap_zero_true (t₁ t₂ : G × J × J) (ts : List (G × J × J)) (X : C) (g : G)
    (hg : t₁.1 * (slotDegree deg t₂)⁻¹ = g)
    (h : letterRow deg 0 true (t₁ :: t₂ :: ts) = t₂ :: (g, t₁.2) :: ts) :
    letterMap deg hR D hS 0 true (t₁ :: t₂ :: ts) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l X) h) =
      (α_ (slotsObj S S' R ts X) (cutObj S S' R t₂) (cutObj S S' R t₁)).hom ≫
        slotsObj S S' R ts X ◁ segInv (hR g) (hR t₁.1) (S t₁.2.1 ⊗ S' t₁.2.2)
          (cutObj S S' R t₂) (component_cutObj deg hR D hS t₂)
          (by rw [← hg, inv_mul_cancel_right]) ≫
        (α_ (slotsObj S S' R ts X) (cutObj S S' R (g, t₁.2)) (cutObj S S' R t₂)).inv := by
  subst hg
  exact Category.comp_id _

omit [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- The morphism of a letter at the first position, for the push. -/
theorem letterMap_zero_false (t₁ t₂ : G × J × J) (ts : List (G × J × J)) (X : C) (g : G)
    (hg : t₂.1 * slotDegree deg t₁ = g)
    (h : letterRow deg 0 false (t₁ :: t₂ :: ts) = (g, t₂.2) :: t₁ :: ts) :
    letterMap deg hR D hS 0 false (t₁ :: t₂ :: ts) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l X) h) =
      (α_ (slotsObj S S' R ts X) (cutObj S S' R t₂) (cutObj S S' R t₁)).hom ≫
        slotsObj S S' R ts X ◁ segHom (hR t₂.1) (hR g) (S t₂.2.1 ⊗ S' t₂.2.2)
          (cutObj S S' R t₁) ((cutObj S S' R t₁)ᘁ : C) (component_cutObj deg hR D hS t₁) hg ≫
        (α_ (slotsObj S S' R ts X) (cutObj S S' R t₁) (cutObj S S' R (g, t₂.2))).inv := by
  subst hg
  exact Category.comp_id _

include hw in
/-- **The mate of a crossing** is the morphism of the letter on the slits. -/
theorem rightMate_crossHom : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    letI := rowPairing hR an cr D hi lo hw0 r
    letI := rowPairing hR an cr D hi lo hw0 (crossRow d i e r)
    rightMate (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1
        (slotsObj S S' R (dualRow hi lo r) (𝟙_ C))
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (crossRow d i e r)).1
        (slotsObj S S' R (dualRow hi lo (crossRow d i e r)) (𝟙_ C))
        (crossHom (Crossing.structure' an cr) d (slitColour hR S S' hi lo) hV i e r).f =
      letterMap deg hR D hS i e (dualRow hi lo (crossRow d i e r)) (𝟙_ C) ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (𝟙_ C))
          (letterRow_dualRow hi lo hd i e r))
  | 0, true, a :: b :: r => by
    let _ := strandPairing hR an cr D hi lo hw0 a
    let _ := strandPairing hR an cr D hi lo hw0 b
    let _ := strandPairing hR an cr D hi lo hw0 (strandDegree d a * b.1, b.2)
    let _ := rowPairing hR an cr D hi lo hw0 r
    have h := rightMate_strandCrossing hR an cr D hS hi lo hw hw0 hd hV a b _ rfl
    erw [eqToHom_refl, Category.comp_id] at h
    refine Eq.trans ?_ (letterMap_zero_true hR D hS
      (dualSlit hi lo (strandDegree d a * b.1, b.2)) (dualSlit hi lo a) (dualRow hi lo r) (𝟙_ C)
      b.1⁻¹ (by rw [slotDegree_dualSlit hi lo hd]; simp)
      (letterRow_dualRow hi lo hd 0 true (a :: b :: r))).symm
    exact (rightMate_firstTwo (Y := (rowObj (Crossing.structure' an cr)
      (slitColour hR S S' hi lo) r).1) _).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) h)
  | 0, false, a :: b :: r => by
    let _ := strandPairing hR an cr D hi lo hw0 a
    let _ := strandPairing hR an cr D hi lo hw0 b
    let _ := strandPairing hR an cr D hi lo hw0 ((strandDegree d b)⁻¹ * a.1, a.2)
    let _ := rowPairing hR an cr D hi lo hw0 r
    have h := rightMate_strandCrossingBack hR an cr D hS hi lo hw hw0 hd hV a b
      ((strandDegree d b)⁻¹ * a.1) (mul_inv_cancel_left _ _)
    refine Eq.trans ?_ (letterMap_zero_false hR D hS
      (dualSlit hi lo b) (dualSlit hi lo ((strandDegree d b)⁻¹ * a.1, a.2)) (dualRow hi lo r)
      (𝟙_ C) a.1⁻¹ (by rw [slotDegree_dualSlit hi lo hd]; simp)
      (letterRow_dualRow hi lo hd 0 false (a :: b :: r))).symm
    exact (rightMate_firstTwo (Y := (rowObj (Crossing.structure' an cr)
      (slitColour hR S S' hi lo) r).1) _).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) h)
  | i + 1, e, a :: r => by
    let _ := strandPairing hR an cr D hi lo hw0 a
    let _ := rowPairing hR an cr D hi lo hw0 r
    let _ := rowPairing hR an cr D hi lo hw0 (crossRow d i e r)
    have key : ∀ {X X' Y : C} (h : X = X') (f : Y ⟶ X),
        (f ≫ eqToHom h) ▷ cutObj S S' R (dualSlit hi lo a) =
          f ▷ cutObj S S' R (dualSlit hi lo a) ≫
            eqToHom (congrArg (· ⊗ cutObj S S' R (dualSlit hi lo a)) h) := by
      rintro X _ Y rfl f
      simp
    refine Eq.trans ?_ (key (congrArg (fun l => slotsObj S S' R l (𝟙_ C))
      (letterRow_dualRow hi lo hd i e r))
      (letterMap deg hR D hS i e (dualRow hi lo (crossRow d i e r)) (𝟙_ C)))
    exact (rightMate_whiskerLeft (cr a.1 (slitColour hR S S' hi lo a.2)).pt.1
        (cutObj S S' R (dualSlit hi lo a)) _).trans
      (congrArg (· ▷ cutObj S S' R (dualSlit hi lo a)) (rightMate_crossHom i e r))
  | 0, true, [] =>
    letI := rowPairing hR an cr D hi lo hw0 []
    (rightMate_id _ _).trans (Category.comp_id _).symm
  | 0, true, [a] =>
    letI := rowPairing hR an cr D hi lo hw0 [a]
    (rightMate_id _ _).trans (Category.comp_id _).symm
  | 0, false, [] =>
    letI := rowPairing hR an cr D hi lo hw0 []
    (rightMate_id _ _).trans (Category.comp_id _).symm
  | 0, false, [a] =>
    letI := rowPairing hR an cr D hi lo hw0 [a]
    (rightMate_id _ _).trans (Category.comp_id _).symm
  | _ + 1, _, [] =>
    letI := rowPairing hR an cr D hi lo hw0 []
    (rightMate_id _ _).trans (Category.comp_id _).symm

include hw in
/-- **The mate of the morphism of a word** is the morphism of the word on the slits. -/
theorem rightMate_wordHom {m : ℕ} : ∀ (l : List (Fin (m - 1) × Bool)) (r : List (G × ι)),
    letI := rowPairing hR an cr D hi lo hw0 r
    letI := rowPairing hR an cr D hi lo hw0 (wordRow d l r)
    rightMate (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1
        (slotsObj S S' R (dualRow hi lo r) (𝟙_ C))
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (wordRow d l r)).1
        (slotsObj S S' R (dualRow hi lo (wordRow d l r)) (𝟙_ C))
        (wordHom (Crossing.structure' an cr) d (slitColour hR S S' hi lo) hV l r).f =
      wordMap deg hR D hS l (dualRow hi lo (wordRow d l r)) (𝟙_ C) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q (𝟙_ C))
          (wordLetters_dualRow hi lo hd l r))
  | [], r =>
    letI := rowPairing hR an cr D hi lo hw0 r
    (rightMate_id _ _).trans (Category.id_comp _).symm
  | a :: l, r => by
    let _ := rowPairing hR an cr D hi lo hw0 r
    let _ := rowPairing hR an cr D hi lo hw0 (wordRow d l r)
    let _ := rowPairing hR an cr D hi lo hw0 (wordRow d (a :: l) r)
    have key : ∀ {A : C} (p q : List (G × J × J)) (h : p = q) (l' : List (G × J × J))
        (h' : wordLetters deg l q = l') (f : A ⟶ slotsObj S S' R p (𝟙_ C)),
        (f ≫ wordMap deg hR D hS l p (𝟙_ C)) ≫
            eqToHom (congrArg (fun t => slotsObj S S' R t (𝟙_ C)) (h ▸ h')) =
          (f ≫ eqToHom (congrArg (fun t => slotsObj S S' R t (𝟙_ C)) h)) ≫
            wordMap deg hR D hS l q (𝟙_ C) ≫
              eqToHom (congrArg (fun t => slotsObj S S' R t (𝟙_ C)) h') := by
      rintro A p _ rfl l' h' f
      simp
    refine Eq.trans ?_ (key _ _ (letterRow_dualRow hi lo hd a.1.val a.2 (wordRow d l r)) _
      (wordLetters_dualRow hi lo hd l r) _).symm
    exact (rightMate_comp (Y' := slotsObj S S' R (dualRow hi lo (wordRow d l r)) (𝟙_ C)) _ _).trans
      (congr (congrArg (· ≫ ·)
          (rightMate_crossHom hR an cr D hS hi lo hw hw0 hd hV a.1.val a.2 (wordRow d l r)))
        (rightMate_wordHom l r))

end DefectTQFT.SurgeryHQFT
