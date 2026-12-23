import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.DisjointUnion

/-!
# The pairing of an adjunction

Let `L ⊣ F` be an adjunction in a bicategory and `ν : L F ⟶ 𝟙` a 2-morphism.  They define a pairing
`F L F L ⟶ F L ⟶ 𝟙`.  If it exhibits `F L` as its own dual, then `ν` is the counit of an adjunction
`F ⊣ L`.  A 1-morphism `I` with `F I ≅ 𝟙` has a component `𝟙 ≅ F I ⟶ F L`, and the pairing of two
such components is computed.

## Main definitions

* `ComplementaryLemmas.adjunctionPairing`: the pairing.

## Main results

* `ComplementaryLemmas.exists_adjunction_of_pairing`: a pairing that is a counit.
* `ComplementaryLemmas.pairing_components`: the pairing of two components.
* `ComplementaryLemmas.section_eq_summandIncl`: another description of the components.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {L : a ⟶ b} {F : b ⟶ a}

/-- The pairing `F L F L ⟶ F L ⟶ 𝟙` of an adjunction `L ⊣ F` and a 2-morphism `L F ⟶ 𝟙`. -/
def adjunctionPairing (A : L ⊣ F) (ν : L ≫ F ⟶ 𝟙 a) : (F ≫ L) ≫ F ≫ L ⟶ 𝟙 b :=
  (α_ _ _ _).hom ≫ F ◁ ((α_ _ _ _).inv ≫ ν ▷ L ≫ (λ_ L).hom) ≫ A.counit

variable (A : L ⊣ F)

/-- The pairing of two adjunctions `L ⊣ F` and `F ⊣ L` is the counit of their composite. -/
theorem comp_counit_eq_pairing (A' : F ⊣ L) :
    (A'.comp A).counit = adjunctionPairing A A'.counit := by
  dsimp only [adjunctionPairing, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
  bicategory

/-- 2-morphisms into the left adjoint are determined by their composites with the counit. -/
theorem eq_of_whiskerLeft_counit {g : a ⟶ b} {z z' : g ⟶ L}
    (h : F ◁ z ≫ A.counit = F ◁ z' ≫ A.counit) : z = z' := by
  have key (z : g ⟶ L) : z = 𝟙 _ ⊗≫ A.unit ▷ g ⊗≫ L ◁ (F ◁ z ≫ A.counit) ⊗≫ 𝟙 _ := by
    calc z = z ⊗≫ leftZigzag A.unit A.counit ⊗≫ 𝟙 _ := by rw [A.left_triangle]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 a ◁ z ≫ A.unit ▷ L) ⊗≫ L ◁ A.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [key z, key z', h]

/-- 2-morphisms into the right adjoint are determined by their composites with the counit. -/
theorem eq_of_whiskerRight_counit {g : b ⟶ a} {z z' : g ⟶ F}
    (h : z ▷ L ≫ A.counit = z' ▷ L ≫ A.counit) : z = z' := by
  have key (z : g ⟶ F) : z = 𝟙 _ ⊗≫ g ◁ A.unit ⊗≫ (z ▷ L ≫ A.counit) ▷ F ⊗≫ 𝟙 _ := by
    calc z = z ⊗≫ rightZigzag A.unit A.counit ⊗≫ 𝟙 _ := by rw [A.right_triangle]; bicategory
      _ = 𝟙 _ ⊗≫ (z ▷ 𝟙 a ≫ F ◁ A.unit) ⊗≫ A.counit ▷ F ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [key z, key z', h]

section SelfDual

variable {ν : L ≫ F ⟶ 𝟙 a} (E : (F ≫ L) ⊣ (F ≫ L)) (hE : E.counit = adjunctionPairing A ν)

include hE

/-- The first triangle identity. -/
theorem rightZigzag_of_pairing :
    𝟙 L ⊗≫ L ◁ (E.unit ≫ (F ≫ L) ◁ A.counit ≫ (ρ_ _).hom) ⊗≫ ν ▷ L ⊗≫ 𝟙 L = 𝟙 L := by
  refine eq_of_whiskerLeft_counit A ?_
  calc _ = 𝟙 _ ⊗≫ (F ≫ L) ◁ E.unit ⊗≫ ((F ≫ L) ≫ (F ≫ L)) ◁ A.counit ⊗≫
        adjunctionPairing A ν := by
        dsimp only [adjunctionPairing]; bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ L) ◁ E.unit ⊗≫ (((F ≫ L) ≫ (F ≫ L)) ◁ A.counit ≫ E.counit ▷ 𝟙 b) ⊗≫
        𝟙 _ := by rw [hE]; bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag E.unit E.counit ⊗≫ A.counit := by
        rw [whisker_exchange]; dsimp only [rightZigzag]; bicategory
    _ = _ := by rw [E.right_triangle]; bicategory

/-- The second triangle identity. -/
theorem leftZigzag_of_pairing :
    𝟙 F ⊗≫ (E.unit ≫ A.counit ▷ (F ≫ L) ≫ (λ_ _).hom) ▷ F ⊗≫ F ◁ ν ⊗≫ 𝟙 F = 𝟙 F := by
  refine eq_of_whiskerRight_counit A ?_
  calc _ = 𝟙 _ ⊗≫ E.unit ▷ (F ≫ L) ⊗≫ A.counit ▷ ((F ≫ L) ≫ (F ≫ L)) ⊗≫
        adjunctionPairing A ν := by
        dsimp only [adjunctionPairing]; bicategory
    _ = 𝟙 _ ⊗≫ E.unit ▷ (F ≫ L) ⊗≫ (A.counit ▷ ((F ≫ L) ≫ (F ≫ L)) ≫ 𝟙 b ◁ E.counit) ⊗≫
        𝟙 _ := by rw [hE]; bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag E.unit E.counit ⊗≫ A.counit := by
        rw [← whisker_exchange]; dsimp only [leftZigzag]; bicategory
    _ = _ := by rw [E.left_triangle]; bicategory

/-- If the pairing of `L ⊣ F` and `ν : L F ⟶ 𝟙` exhibits `F L` as its own dual, then `ν` is the
counit of an adjunction `F ⊣ L`. -/
theorem exists_adjunction_of_pairing : ∃ A' : F ⊣ L, A'.counit = ν := by
  have h₁ := rightZigzag_of_pairing A E hE
  have h₂ := leftZigzag_of_pairing A E hE
  set μ := E.unit ≫ (F ≫ L) ◁ A.counit ≫ (ρ_ _).hom with hμ
  set μ' := E.unit ≫ A.counit ▷ (F ≫ L) ≫ (λ_ _).hom with hμ'
  have h : μ' = μ := by
    calc μ' = μ' ⊗≫ F ◁ (𝟙 L ⊗≫ L ◁ μ ⊗≫ ν ▷ L ⊗≫ 𝟙 L) ⊗≫ 𝟙 _ := by rw [h₁]; bicategory
      _ = 𝟙 _ ⊗≫ (μ' ▷ 𝟙 b ≫ (F ≫ L) ◁ μ) ⊗≫ F ◁ ν ▷ L ⊗≫ 𝟙 _ := by bicategory
      _ = μ ⊗≫ (𝟙 F ⊗≫ μ' ▷ F ⊗≫ F ◁ ν ⊗≫ 𝟙 F) ▷ L ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = μ := by rw [h₂]; bicategory
  refine ⟨{ unit := μ, counit := ν, left_triangle := ?_, right_triangle := ?_ }, rfl⟩
  · rw [h] at h₂
    calc leftZigzag μ ν = 𝟙 _ ⊗≫ (𝟙 F ⊗≫ μ ▷ F ⊗≫ F ◁ ν ⊗≫ 𝟙 F) ⊗≫ 𝟙 _ := by
          dsimp only [leftZigzag]; bicategory
      _ = _ := by rw [h₂]; bicategory
  · calc rightZigzag μ ν = 𝟙 _ ⊗≫ (𝟙 L ⊗≫ L ◁ μ ⊗≫ ν ▷ L ⊗≫ 𝟙 L) ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]; bicategory
      _ = _ := by rw [h₁]; bicategory

end SelfDual

section Components

/-- The pairing of the components of two 1-morphisms `I` and `I'` with `F I ≅ 𝟙` and `F I' ≅ 𝟙`. -/
theorem pairing_components (ν : L ≫ F ⟶ 𝟙 a) {I I' : a ⟶ b} (k : F ≫ I ≅ 𝟙 b) (k' : F ≫ I' ≅ 𝟙 b) :
    (λ_ (𝟙 b)).inv ≫ (k.inv ≫ F ◁ summandIncl A k) ▷ 𝟙 b ≫
      (F ≫ L) ◁ (k'.inv ≫ F ◁ summandIncl A k') ≫ adjunctionPairing A ν =
        k.inv ≫ F ◁ (summandIncl A k ≫ summandProj ν k') ≫ k'.hom := by
  calc _ = k.inv ≫ F ◁ summandIncl A k ⊗≫ (F ≫ L) ◁ k'.inv ⊗≫
        F ◁ ((L ≫ F) ◁ summandIncl A k' ≫ ν ▷ L) ⊗≫ A.counit := by
        dsimp only [adjunctionPairing]; bicategory
    _ = k.inv ≫ F ◁ (summandIncl A k ≫ summandProj ν k') ⊗≫ (F ◁ summandIncl A k' ≫ A.counit) := by
        rw [whisker_exchange]; dsimp only [summandProj]; bicategory
    _ = _ := by rw [summandIncl_counit]; simp [bicategoricalComp]

/-- The pairing of a component with itself, if the unit followed by `ν` is the identity. -/
theorem pairing_component_self {ν : L ≫ F ⟶ 𝟙 a} (h : A.unit ≫ ν = 𝟙 _) {I : a ⟶ b}
    (k : F ≫ I ≅ 𝟙 b) {T : B} (c : T ⟶ b) :
    (ρ_ c).inv ≫ c ◁ ((λ_ (𝟙 b)).inv ≫ (k.inv ≫ F ◁ summandIncl A k) ▷ 𝟙 b ≫
      (F ≫ L) ◁ (k.inv ≫ F ◁ summandIncl A k) ≫ adjunctionPairing A ν) ≫ (ρ_ c).hom = 𝟙 c := by
  rw [pairing_components, summandIncl_proj A k h, whiskerLeft_id, Category.id_comp, k.inv_hom_id]
  simp

/-- The pairing of two disjoint components is zero on every 1-morphism `c`. -/
theorem pairing_components_eq_zero {T : B} [Preadditive (T ⟶ b)] (ν : L ≫ F ⟶ 𝟙 a) {I I' : a ⟶ b}
    {J : b ⟶ a} (A₂ : J ⊣ I) (k : F ≫ I ≅ 𝟙 b) (k' : F ≫ I' ≅ 𝟙 b) {c : T ⟶ b}
    (h : Limits.IsZero (((c ≫ F) ≫ I) ≫ J ≫ I')) :
    (ρ_ c).inv ≫ c ◁ ((λ_ (𝟙 b)).inv ≫ (k.inv ≫ F ◁ summandIncl A k) ▷ 𝟙 b ≫
      (F ≫ L) ◁ (k'.inv ≫ F ◁ summandIncl A k') ≫ adjunctionPairing A ν) ≫ (ρ_ c).hom = 0 := by
  rw [pairing_components, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
    comp_whiskerLeft_symm, whiskerLeft_eq_zero_of_isZero A₂ h]
  simp only [Limits.zero_comp, Limits.comp_zero]

variable {I : a ⟶ b} {P : b ⟶ a} {J Q : b ⟶ b} (A₂ : P ⊣ I) (AJ : Q ⊣ J)
  (c : J ≅ F ≫ I) (e : J ≅ 𝟙 b)

/-- The counit of a composite adjunction, through the conjugate of its right adjoint. -/
theorem comp_counit_eq : (A₂.comp A).counit = (c.inv ≫ e.hom) ▷ (P ≫ L) ⊗≫
    (((conjugateIsoEquiv AJ (A₂.comp A)).symm c).hom ≫
      ((conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm).hom) := by
  have h : ((conjugateIsoEquiv AJ (A₂.comp A)).symm c).hom ≫
      ((conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm).hom =
        (λ_ _).inv ≫ (e.inv ≫ c.hom) ▷ (P ≫ L) ≫ (A₂.comp A).counit := by
    refine (conjugateEquiv_symm_comp _ _ _ _ _).trans ?_
    rw [conjugateEquiv_symm_apply']
    dsimp only [Bicategory.Adjunction.id, Iso.symm_hom]
    bicategory
  rw [h]
  calc _ = ((c.inv ≫ (e.hom ≫ e.inv) ≫ c.hom) ▷ (P ≫ L)) ≫ (A₂.comp A).counit := by
        rw [e.hom_inv_id, Category.id_comp, c.inv_hom_id, id_whiskerRight, Category.id_comp]
    _ = _ := by bicategory

/-- The component `I ⟶ L` of `L ⊣ F` is also `I ≅ I P L ⟶ L`, by the counit of `P ⊣ I`. -/
theorem summandIncl_eq : summandIncl A (c.symm ≪≫ e) = 𝟙 _ ⊗≫ I ◁
    (((conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm).inv ≫
      ((conjugateIsoEquiv AJ (A₂.comp A)).symm c).inv) ⊗≫ A₂.counit ▷ L ⊗≫ 𝟙 _ := by
  refine eq_of_whiskerLeft_counit A ((summandIncl_counit A _).trans ?_)
  have h := comp_counit_eq A A₂ AJ c e
  set p := (conjugateIsoEquiv AJ (A₂.comp A)).symm c
  set u := (conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm
  symm
  calc _ = 𝟙 _ ⊗≫ (F ≫ I) ◁ (u.inv ≫ p.inv) ⊗≫ (A₂.comp A).counit := by
        dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
        bicategory
    _ = 𝟙 _ ⊗≫ ((F ≫ I) ◁ (u.inv ≫ p.inv) ≫ (c.inv ≫ e.hom) ▷ (P ≫ L)) ⊗≫ (p.hom ≫ u.hom) := by
        rw [h]; bicategory
    _ = (c.inv ≫ e.hom) ⊗≫ (u.inv ≫ (p.inv ≫ p.hom) ≫ u.hom) := by
        rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [p.inv_hom_id, Category.id_comp, u.inv_hom_id]
        simp [bicategoricalComp]

/-- The 2-morphism `𝟙 ≅ Q J ≅ F I P L ⟶ F L` is the component `𝟙 ≅ F I ⟶ F L`. -/
theorem section_eq_summandIncl :
    (whiskerRightIso e Q ≪≫ λ_ Q ≪≫
      (conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm).inv ≫
    (whiskerRightIso c Q ≪≫
      whiskerLeftIso (F ≫ I) ((conjugateIsoEquiv AJ (A₂.comp A)).symm c).symm ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso F (α_ _ _ _).symm).hom ≫
    F ◁ (A₂.counit ▷ L ≫ (λ_ L).hom) =
      (c.symm ≪≫ e).inv ≫ F ◁ summandIncl A (c.symm ≪≫ e) := by
  rw [summandIncl_eq A A₂ AJ c e]
  set p := (conjugateIsoEquiv AJ (A₂.comp A)).symm c
  set u := (conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (𝟙 b ◁ u.inv ≫ (e.inv ≫ c.hom) ▷ Q) ⊗≫ (F ≫ I) ◁ p.inv ⊗≫
        F ◁ A₂.counit ▷ L ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The composite `𝟙 ≅ Q J ≅ F I P L ⟶ F L ⟶ 𝟙` is the identity. -/
theorem section_comp_counit :
    (whiskerRightIso e Q ≪≫ λ_ Q ≪≫
      (conjugateIsoEquiv (Bicategory.Adjunction.id b) AJ).symm e.symm).inv ≫
    (whiskerRightIso c Q ≪≫
      whiskerLeftIso (F ≫ I) ((conjugateIsoEquiv AJ (A₂.comp A)).symm c).symm ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso F (α_ _ _ _).symm).hom ≫
    F ◁ (A₂.counit ▷ L ≫ (λ_ L).hom) ≫ A.counit = 𝟙 (𝟙 b) := by
  have h := congrArg (· ≫ A.counit) (section_eq_summandIncl A A₂ AJ c e)
  simp only [Category.assoc] at h
  rw [h, summandIncl_counit, Iso.inv_hom_id]

/-- The inverse of `𝟙 ≅ Q J ≅ F I P L` is `F I P L ≅ F I ≅ 𝟙`. -/
theorem section_iso_eq (p : P ≫ L ≅ Q) (u : Q ≅ 𝟙 b) :
    (whiskerRightIso c Q ≪≫ whiskerLeftIso (F ≫ I) p.symm ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso F (α_ _ _ _).symm).inv ≫ (whiskerRightIso e Q ≪≫ λ_ Q ≪≫ u).hom =
    F ◁ ((α_ _ _ _).hom ≫ I ◁ (p.hom ≫ u.hom) ≫ (ρ_ I).hom) ≫ (c.symm ≪≫ e).hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_inv,
    whiskerRightIso_hom, whiskerLeftIso_inv]
  calc _ = 𝟙 _ ⊗≫ (F ≫ I) ◁ p.hom ⊗≫ ((c.inv ≫ e.hom) ▷ Q ≫ 𝟙 b ◁ u.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The composite `𝟙 ≅ F K L ⟶ F L ⟶ F K L ≅ 𝟙` is the identity when `K ⟶ 𝟙 ⟶ K` is. -/
theorem section_comp_inverse {K : a ⟶ a} {M : b ⟶ b} {φ : K ⟶ 𝟙 a} {μ : 𝟙 a ⟶ K}
    (h : φ ≫ μ = 𝟙 K) (N : M ≅ F ≫ K ≫ L) (U : M ≅ 𝟙 b) {T : B} (x : T ⟶ b) :
    (ρ_ x).inv ≫ x ◁ (U.inv ≫ (N.hom ≫ F ◁ (φ ▷ L ≫ (λ_ L).hom)) ≫ F ◁ ((λ_ L).inv ≫ μ ▷ L) ≫
      N.inv ≫ U.hom) ≫ (ρ_ x).hom = 𝟙 x := by
  have key : F ◁ (φ ▷ L ≫ (λ_ L).hom) ≫ F ◁ ((λ_ L).inv ≫ μ ▷ L) = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h,
      id_whiskerRight, Bicategory.whiskerLeft_id]
  rw [Category.assoc, reassoc_of% key, N.hom_inv_id_assoc, U.inv_hom_id]
  simp

/-- The composite `F L ⟶ F L F L ⟶ F L` of the unit of `L ⊣ F` and of the trace
`F L ⟶ F K L ≅ 𝟙` is that trace followed by `𝟙 ≅ F K L ⟶ F L`. -/
theorem unit_comp_section {K : a ⟶ a} {M : b ⟶ b} {φ : K ⟶ 𝟙 a} (μ : 𝟙 a ⟶ K)
    (N : M ≅ F ≫ K ≫ L) (U : M ≅ 𝟙 b)
    (h : U.inv ≫ N.hom ≫ F ◁ (φ ▷ L ≫ (λ_ L).hom) ≫ A.counit = 𝟙 (𝟙 b)) :
    F ◁ ((λ_ L).inv ≫ A.unit ▷ L ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (F ≫ L) ◁ (F ◁ ((λ_ L).inv ≫ μ ▷ L) ≫ N.inv ≫ U.hom) ≫ (ρ_ _).hom =
    (F ◁ ((λ_ L).inv ≫ μ ▷ L) ≫ N.inv ≫ U.hom) ≫
      U.inv ≫ N.hom ≫ F ◁ (φ ▷ L ≫ (λ_ L).hom) := by
  have h' : N.inv ≫ U.hom = F ◁ (φ ▷ L ≫ (λ_ L).hom) ≫ A.counit := by
    rw [← cancel_epi N.hom, ← cancel_epi U.inv, Iso.hom_inv_id_assoc, Iso.inv_hom_id, h]
  have hr : (F ◁ ((λ_ L).inv ≫ μ ▷ L) ≫ N.inv ≫ U.hom) ≫
      U.inv ≫ N.hom ≫ F ◁ (φ ▷ L ≫ (λ_ L).hom) = 𝟙 _ ⊗≫ F ◁ (μ ≫ φ) ▷ L ⊗≫ 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    bicategory
  rw [hr, h']
  calc _ = 𝟙 _ ⊗≫ F ◁ (A.unit ▷ 𝟙 a ≫ (L ≫ F) ◁ (μ ≫ φ)) ▷ L ⊗≫ (F ≫ L) ◁ A.counit ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F ◁ (μ ≫ φ) ▷ L ⊗≫ F ◁ leftZigzag A.unit A.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        dsimp only [leftZigzag]
        bicategory
    _ = _ := by
        rw [A.left_triangle]
        bicategory

/-- The composite `𝟙 ≅ F I' ⟶ F L ⟶ F I P L ≅ 𝟙` of two disjoint components is zero on every
1-morphism `c`. -/
theorem component_comp_eq_zero {T : B} [Preadditive (T ⟶ b)] {I' : a ⟶ b} (μ : 𝟙 a ⟶ I ≫ P)
    (p : P ≫ L ≅ Q) (u : Q ≅ 𝟙 b) {J' : b ⟶ a} (A₂' : J' ⊣ I') (k' : F ≫ I' ≅ 𝟙 b) {x : T ⟶ b}
    (h : Limits.IsZero (((x ≫ F) ≫ I') ≫ J' ≫ I)) :
    (ρ_ x).inv ≫ x ◁ ((k'.inv ≫ F ◁ summandIncl A k') ≫ F ◁ ((λ_ L).inv ≫ μ ▷ L) ≫
      (whiskerRightIso c Q ≪≫ whiskerLeftIso (F ≫ I) p.symm ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso F (α_ _ _ _).symm).inv ≫ (whiskerRightIso e Q ≪≫ λ_ Q ≪≫ u).hom) ≫
          (ρ_ x).hom = 0 := by
  have key : (k'.inv ≫ F ◁ summandIncl A k') ≫ F ◁ ((λ_ L).inv ≫ μ ▷ L) ≫
      F ◁ ((α_ _ _ _).hom ≫ I ◁ (p.hom ≫ u.hom) ≫ (ρ_ I).hom) ≫ (c.symm ≪≫ e).hom =
        k'.inv ≫ F ◁ (summandIncl A k' ≫ ((λ_ L).inv ≫ μ ▷ L) ≫
          (α_ _ _ _).hom ≫ I ◁ (p.hom ≫ u.hom) ≫ (ρ_ I).hom) ≫ (c.symm ≪≫ e).hom := by
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [section_iso_eq, key, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp,
    comp_whiskerLeft_symm, whiskerLeft_eq_zero_of_isZero A₂' h]
  simp only [Limits.zero_comp, Limits.comp_zero]

end Components

end ComplementaryLemmas
