/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RowCentre
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushInvariance
import Canon.Lemmas.TensorCat.GCentre.Averaging
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.LayerSegments

/-!
# The average of a morphism of slits over the sides of degree one

A side of degree one passes the slits of a segment by their half-braidings in the `G`-centre.  So
the partial trace over such a side of a pushed morphism of the slits is the partial trace of its
conjugate, and the weighted sum over all these sides is the average, which commutes with the
half-braidings.

## Main definitions

* `FieldTheoryResults.CouponWeights.slotsAverage`: the average.

## Main results

* `FieldTheoryResults.CouponWeights.pushCuts_slotsBraiding`: pushes of degree one are half-braidings.
* `FieldTheoryResults.CouponWeights.rightPartialTrace_push_eq`: one side.
* `FieldTheoryResults.CouponWeights.slotsAverage_comm`: the average commutes with the half-braidings.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT Pivotal
  DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsIdempotentComplete C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} {S S' : J → C} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} (hS : ∀ j, γ.component (deg j) (S j))

variable (deg) in
omit [DecidableEq G] in
/-- Slits pushed by a side of degree one are unchanged. -/
theorem map_shiftSlit_of_deg_eq_one {z : J} (hz : deg z = 1) (ts : List (G × J × J)) :
    ts.map (shiftSlit deg z) = ts := by
  have h : shiftSlit deg z = id := funext fun t => by simp [shiftSlit, hz]
  rw [h, List.map_id]

variable {z : J} (hz : deg z = 1)

include hS hz in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] [IsIdempotentComplete C]
  [DecidableEq G] in
/-- A side of degree one has degree one. -/
theorem component_one_of_deg : γ.component 1 (S z) :=
  hz ▸ hS z

omit [IsIdempotentComplete C] [DecidableEq G] in
/-- A push through one slit by a side of degree one is the half-braiding of its induced object. -/
theorem pushCut_inducedAt (t : G × J × J) :
    pushCut S S' D hR hS t z ≫ S z ◁ eqToHom (congrArg (cutObj S S' R)
        (show shiftSlit deg z t = t by simp [shiftSlit, hz])) =
      ((inducedAt (hR t.1) (S t.2.1 ⊗ S' t.2.2)).2.β (S z) (component_one_of_deg hS hz)).hom := by
  let _ := (D z).exactPairing
  have key : ∀ (g b : G) (hg : g = 1) (hU : γ.component g (S z)) (hb : t.1 * g = b)
      (h : ((b, t.2) : G × J × J) = t),
      segHom (hR t.1) (hR b) (S t.2.1 ⊗ S' t.2.2) (S z) (S' z) hU hb ≫
          S z ◁ eqToHom (congrArg (cutObj S S' R) h) =
        segHom (hR t.1) (hR t.1) (S t.2.1 ⊗ S' t.2.2) (S z) ((S z)ᘁ : C) (hg ▸ hU)
          (mul_one t.1) := by
    intro g b hg hU hb h
    obtain rfl : b = t.1 := congrArg Prod.fst h
    subst hg
    rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact segHom_congr (hR t.1) (hR t.1) _ (S z) (S' z) ((S z)ᘁ : C) hU hb
  exact key (deg z) (t.1 * deg z) hz (hS z) rfl (by simp [hz])

omit [IsIdempotentComplete C] [DecidableEq G] in
/-- **The pushes by a side of degree one are the half-braidings of the slits.** -/
theorem pushCuts_slotsBraiding : ∀ (ts : List (G × J × J)) (X : C),
    pushCuts S S' D hR hS z ts X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
          (map_shiftSlit_of_deg_eq_one deg hz ts)) ≫ (slotsObjIso R S S' ts (X ⊗ S z)).hom =
      (slotsObjIso R S S' ts X).hom ▷ S z ≫ (α_ _ _ _).hom ≫
        X ◁ ((slotsCentre hR S S' ts).2.β (S z) (component_one_of_deg hS hz)).hom ≫
          (α_ _ _ _).inv
  | [], X => by
    change 𝟙 (X ⊗ S z) ≫ 𝟙 _ ≫ (ρ_ _).inv = (ρ_ X).inv ▷ S z ≫ (α_ X (𝟙_ C) (S z)).hom ≫
      X ◁ ((λ_ (S z)).hom ≫ (ρ_ (S z)).inv) ≫ (α_ X (S z) (𝟙_ C)).inv
    monoidal
  | t :: ts, X => by
    have ht : shiftSlit deg z t = t := by simp [shiftSlit, hz]
    have ih := pushCuts_slotsBraiding ts X
    have hc := pushCut_inducedAt hR D hS hz t
    have step : ∀ (ts' : List (G × J × J)) (t' : G × J × J) (h : ts' = ts) (h' : t' = t)
        (p : slotsObj S S' R ts X ⊗ S z ⟶ slotsObj S S' R ts' (X ⊗ S z))
        (q : cutObj S S' R t ⊗ S z ⟶ S z ⊗ cutObj S S' R t'),
        ((α_ _ _ _).hom ≫ slotsObj S S' R ts X ◁ q ≫ (α_ _ _ _).inv ≫ p ▷ cutObj S S' R t') ≫
            eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
              (congrArg₂ (· :: ·) h' h : t' :: ts' = t :: ts)) =
          (α_ _ _ _).hom ≫ slotsObj S S' R ts X ◁
              (q ≫ S z ◁ eqToHom (congrArg (cutObj S S' R) h')) ≫
            (α_ _ _ _).inv ≫
              (p ≫ eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) h)) ▷
                cutObj S S' R t := by
      rintro _ _ rfl rfl p q
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      exact Category.comp_id _
    rw [← Category.assoc]
    refine (congrArg (· ≫ (slotsObjIso R S S' (t :: ts) (X ⊗ S z)).hom)
      (step _ _ (map_shiftSlit_of_deg_eq_one deg hz ts) ht _ _)).trans ?_
    rw [hc]
    -- the half-braiding of a product
    have key : ∀ {O O₁ O' T Z : C} (i : O ⟶ X ⊗ O₁) (i' : O' ⟶ (X ⊗ Z) ⊗ O₁)
        (b : O₁ ⊗ Z ⟶ Z ⊗ O₁) (c : T ⊗ Z ⟶ Z ⊗ T) (p : O ⊗ Z ⟶ O'),
        p ≫ i' = i ▷ Z ≫ (α_ _ _ _).hom ≫ X ◁ b ≫ (α_ _ _ _).inv →
        ((α_ O T Z).hom ≫ O ◁ c ≫ (α_ O Z T).inv ≫ p ▷ T) ≫ i' ▷ T ≫ (α_ _ O₁ T).hom =
          (i ▷ T ≫ (α_ X O₁ T).hom) ▷ Z ≫ (α_ _ _ _).hom ≫
            X ◁ ((α_ O₁ T Z).hom ≫ O₁ ◁ c ≫ (α_ O₁ Z T).inv ≫ b ▷ T ≫ (α_ Z O₁ T).hom) ≫
              (α_ _ _ _).inv := by
      intro O O₁ O' T Z i i' b c p h
      simp only [Category.assoc, ← comp_whiskerRight_assoc, h]
      calc _ = 𝟙 _ ⊗≫ (O ◁ c ≫ i ▷ (Z ⊗ T)) ⊗≫ X ◁ b ▷ T ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    refine key (slotsObjIso R S S' ts X).hom (slotsObjIso R S S' ts (X ⊗ S z)).hom _ _ _ ?_
    rw [Category.assoc]
    exact ih

/-- A morphism of slits conjugated by the half-braidings at `U`. -/
abbrev slotsConj {ts us : List (G × J × J)}
    (Y : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (U : C)
    (hU : γ.component 1 U) :
    slotsObj S S' R ts (𝟙_ C) ⊗ U ⟶ slotsObj S S' R us (𝟙_ C) ⊗ U :=
  conj (slotsCentre hR S S' ts) (slotsCentre hR S S' us) Y U hU

omit [IsIdempotentComplete C] [DecidableEq G] in
/-- **One side**: the partial trace over a side of degree one of a morphism that the pushes carry
to a morphism of the slits is the partial trace of its conjugate. -/
theorem rightPartialTrace_push_eq {ts us : List (G × J × J)}
    (Y : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (X : C)
    (P : slotsObj S S' R ts X ⊗ S z ⟶ slotsObj S S' R us X ⊗ S z)
    (hP : pushCuts S S' D hR hS z ts X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
          (map_shiftSlit_of_deg_eq_one deg hz ts)) ≫ slotsHom R S S' Y (X ⊗ S z) =
      P ≫ pushCuts S S' D hR hS z us X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
          (map_shiftSlit_of_deg_eq_one deg hz us))) :
    letI := (D z).exactPairing
    letI := (D z).symm.exactPairing
    rightPartialTrace (S z) (S' z) P =
      slotsHom R S S' (rightPartialTrace (S z) (S' z)
        (slotsConj hR Y (S z) (component_one_of_deg hS hz))) X := by
  let _ := (D z).exactPairing
  let _ := (D z).symm.exactPairing
  set A := slotsCentre hR S S' ts
  set B := slotsCentre hR S S' us
  set i := slotsObjIso R S S' ts X
  set j := slotsObjIso R S S' us X
  set c := slotsConj hR Y (S z) (component_one_of_deg hS hz)
  have h₁ : P ≫ j.hom ▷ S z ≫ (α_ _ _ _).hom ≫
        X ◁ (B.2.β (S z) (component_one_of_deg hS hz)).hom ≫ (α_ _ _ _).inv =
      i.hom ▷ S z ≫ (α_ _ _ _).hom ≫ X ◁ (A.2.β (S z) (component_one_of_deg hS hz)).hom ≫
        (α_ _ _ _).inv ≫ (X ⊗ S z) ◁ Y := by
    have hh := congrArg (· ≫ (slotsObjIso R S S' us (X ⊗ S z)).hom) hP
    simp only [Category.assoc] at hh
    rw [pushCuts_slotsBraiding hR D hS hz us X] at hh
    rw [← hh]
    simp only [slotsHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% pushCuts_slotsBraiding hR D hS hz ts X]
  have h₂ : P = i.hom ▷ S z ≫ ((α_ _ _ _).hom ≫ X ◁ c ≫ (α_ _ _ _).inv) ≫ j.inv ▷ S z := by
    refine (cancel_mono (j.hom ▷ S z ≫ (α_ _ _ _).hom ≫
      X ◁ (B.2.β (S z) (component_one_of_deg hS hz)).hom ≫ (α_ _ _ _).inv)).1 ?_
    rw [h₁]
    simp only [c, conj, Category.assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc X (B.2.β _ _).inv, Iso.inv_hom_id]
    simp
    rfl
  rw [h₂, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
    rightPartialTrace_whiskerLeft]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsIdempotentComplete C] [DecidableEq G] in
/-- The trace against morphisms at the bottom of a morphism beside a side is that of its partial
trace. -/
theorem trace_whiskerRight_eq {v : C} {A A' : C} (f : v ⟶ A) (g : A' ⟶ v)
    (P : A ⊗ S z ⟶ A' ⊗ S z) :
    letI := (D z).exactPairing
    letI := (D z).symm.exactPairing
    tr (v ⊗ S z) (f ▷ S z ≫ P ≫ g ▷ S z) =
      tr v (f ≫ rightPartialTrace (S z) (S' z) P ≫ g) := by
  let _ := (D z).exactPairing
  let _ := (D z).symm.exactPairing
  rw [← rightPartialTrace_comp_right, ← rightPartialTrace_comp_left]
  exact ((D z).trace_right v _).symm

section Average

variable {m : ℕ} (e : Fin m → J) (he : γ.IsRepresentativeSimples k 1 fun i => S (e i))

/-- **The average of a morphism of slits** over the sides of degree one. -/
def slotsAverage {ts us : List (G × J × J)}
    (Y : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) :
    slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C) :=
  letI := fun i => (D (e i)).exactPairing
  letI := fun i => (D (e i)).symm.exactPairing
  average (fun i => S (e i)) (fun i => S' (e i)) he.mem (fun i => tr (S (e i)) (𝟙 (S (e i))))
    (slotsCentre hR S S' ts) (slotsCentre hR S S' us) Y

omit [IsIdempotentComplete C] [DecidableEq G] in
/-- The average is the weighted sum of the partial traces of the conjugates. -/
theorem slotsAverage_eq {ts us : List (G × J × J)}
    (Y : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) :
    letI := fun i => (D (e i)).exactPairing
    letI := fun i => (D (e i)).symm.exactPairing
    slotsAverage hR D e he Y = ∑ i, tr (S (e i)) (𝟙 (S (e i))) •
      rightPartialTrace (S (e i)) (S' (e i)) (slotsConj hR Y (S (e i)) (he.mem i)) :=
  rfl

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (htr : tr (𝟙_ C) (𝟙 _) = 1) (hone : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, c • 𝟙 (𝟙_ C) = f)

include hcyc htr hone in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsIdempotentComplete C] in
/-- The left trace of the identity of a side is its dimension. -/
theorem leftTrace_id_eq (j : J) :
    letI := (D j).exactPairing
    letI := (D j).symm.exactPairing
    leftTrace (S j) (S' j) (𝟙 _) = tr (S j) (𝟙 (S j)) • 𝟙 (𝟙_ C) := by
  let _ := (D j).exactPairing
  let _ := (D j).symm.exactPairing
  obtain ⟨c, hc⟩ := hone (leftTrace (S j) (S' j) (𝟙 _))
  have hr : tr (S j ⊗ 𝟙_ C) (𝟙 _) = tr (S j) (𝟙 (S j)) := by
    rw [← (ρ_ (S j)).hom_inv_id, hcyc, Iso.inv_hom_id]
  have h' : leftTrace (S j) (S' j) (𝟙 _) = (λ_ (𝟙_ C)).inv ≫ (D j).η' ▷ 𝟙_ C ≫
      (α_ (S' j) (S j) (𝟙_ C)).hom ≫ S' j ◁ 𝟙 (S j ⊗ 𝟙_ C) ≫
      (α_ (S' j) (S j) (𝟙_ C)).inv ≫ (D j).ε ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    change (D j).η' ≫ S' j ◁ 𝟙 (S j) ≫ (D j).ε = _
    monoidal
  have h := (D j).trace_left (𝟙_ C) (𝟙 (S j ⊗ 𝟙_ C))
  rw [← h', ← hc, map_smul, htr, smul_eq_mul, mul_one, hr] at h
  rw [← hc, h]

include hcyc htr hone in
omit [IsIdempotentComplete C] [DecidableEq G] in
/-- **The average commutes with the half-braidings of the slits.** -/
theorem slotsAverage_comm (hu : ∃ i, Nonempty (S (e i) ≅ 𝟙_ C)) {ts us : List (G × J × J)}
    (Y : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (U : C)
    (hU : γ.component 1 U) :
    slotsAverage hR D e he Y ▷ U ≫ ((slotsCentre hR S S' us).2.β U hU).hom =
      ((slotsCentre hR S S' ts).2.β U hU).hom ≫ U ◁ slotsAverage hR D e he Y :=
  letI := fun i => (D (e i)).exactPairing
  letI := fun i => (D (e i)).symm.exactPairing
  average_comm (fun i => S (e i)) (fun i => S' (e i)) _ he
    (fun i => leftTrace_id_eq D hcyc htr hone (e i)) hu (slotsCentre hR S S' ts)
    (slotsCentre hR S S' us) Y U hU

end Average

end FieldTheoryResults.CouponWeights

end
