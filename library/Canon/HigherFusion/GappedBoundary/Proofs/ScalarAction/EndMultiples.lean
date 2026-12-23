/-
Whiskering in a category of endomorphisms keeps multiples.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopAction
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ChainMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.Lemmas.FurtherProofs.TVRT.Proofs.CircleMultifusion

/-!
# Whiskering keeps multiples

In a category of endomorphisms of a 1-morphism of the fully dualizable part, with a comparison to
a linear category that preserves scalar multiples and is an equivalence, tensoring with an object
on either side carries multiples to multiples.

* `HigherFusion.exists_comparison_whisker_smul`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
  {B : Type} [Category.{0} B] [MonoidalCategory B]
  {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M]

/-- A conjugate of a multiple is a multiple. -/
theorem map_conj_smul {A : Type*} [Category A] (F : A ⥤ M) {X X' Y Y' : A} (s : X' ⟶ X)
    (r : Y ⟶ Y') {m m' : X ⟶ Y} {z : ℂ} (h : F.map m' = z • F.map m) :
    F.map (s ≫ m' ≫ r) = z • F.map (s ≫ m ≫ r) := by
  simp [h, Linear.smul_comp, Linear.comp_smul]

/-- Where a linear comparison is faithful, multiples of the images are images of multiples. -/
theorem isScalarMultiple_of_map {x y : (E.part.obj (1 : ℕ)).Obj}
    {g g' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace g g') ⥤ M) [G.Faithful]
    (hG : E.PreservesScalarMultiples G)
    {p q : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace g g')} {η θ : p ⟶ q} {z : ℂ}
    (h : G.map θ = z • G.map η) : E.IsScalarMultiple z η θ := by
  obtain ⟨θ', hθ⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z η
  rwa [G.map_injective (h.trans (hG z η θ' hθ).symm)]

/-- A whiskering is a conjugate of a composite, read at a pair. -/
theorem whiskerLeft_eq_conj {A K : Type*} [Category A] [Category K] (R : A ⥤ B) {e₀ e₁ e₂ : K ⥤ A}
    (τ : (e₀ ⋙ R).prod' (e₂ ⋙ R) ⋙ tensor B ≅ e₁ ⋙ R) {T T' : K} (t : T ⟶ T') {p q x : A}
    (v : p ⟶ q) (i₂ : e₂.obj T ≅ p) (i₀ : e₀.obj T ≅ x) (j₂ : e₂.obj T' ≅ q) (j₀ : e₀.obj T' ≅ x)
    (h₂ : e₂.map t = i₂.hom ≫ v ≫ j₂.inv) (h₀ : e₀.map t = i₀.hom ≫ j₀.inv) :
    R.obj x ◁ R.map v = ((R.map i₀.inv ⊗ₘ R.map i₂.inv) ≫ τ.hom.app T) ≫ R.map (e₁.map t) ≫
      (τ.inv.app T' ≫ (R.map j₀.hom ⊗ₘ R.map j₂.hom)) := by
  have n : R.map (e₁.map t) = τ.inv.app T ≫ (R.map (e₀.map t) ⊗ₘ R.map (e₂.map t)) ≫
      τ.hom.app T' := (NatIso.naturality_1 τ t).symm
  simp [n, h₂, h₀, ← id_tensorHom]

/-- A whiskering on the other side is a conjugate of a composite, read at a pair. -/
theorem whiskerRight_eq_conj {A K : Type*} [Category A] [Category K] (R : A ⥤ B) {e₀ e₁ e₂ : K ⥤ A}
    (τ : (e₀ ⋙ R).prod' (e₂ ⋙ R) ⋙ tensor B ≅ e₁ ⋙ R) {T T' : K} (t : T ⟶ T') {p q x : A}
    (v : p ⟶ q) (i₂ : e₂.obj T ≅ x) (i₀ : e₀.obj T ≅ p) (j₂ : e₂.obj T' ≅ x) (j₀ : e₀.obj T' ≅ q)
    (h₂ : e₂.map t = i₂.hom ≫ j₂.inv) (h₀ : e₀.map t = i₀.hom ≫ v ≫ j₀.inv) :
    R.map v ▷ R.obj x = ((R.map i₀.inv ⊗ₘ R.map i₂.inv) ≫ τ.hom.app T) ≫ R.map (e₁.map t) ≫
      (τ.inv.app T' ≫ (R.map j₀.hom ⊗ₘ R.map j₂.hom)) := by
  have n : R.map (e₁.map t) = τ.inv.app T ≫ (R.map (e₀.map t) ⊗ₘ R.map (e₂.map t)) ≫
      τ.hom.app T' := (NatIso.naturality_1 τ t).symm
  simp [n, h₂, h₀, ← tensorHom_id]

/-- Tensoring a multiple with an endomorphism gives a multiple. -/
theorem map_realize_whisker_smul (c : EndComparisons ((E.part.obj (1 : ℕ)).homSpace a b) f B)
    (F : B ⥤ M) (hF : E.PreservesScalarMultiples (c.realize ⋙ F))
    (x : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f)) {p q} (u u' : p ⟶ q) {z : ℂ}
    (hm : E.IsScalarMultiple z u u') :
    F.map (c.realize.obj x ◁ c.realize.map u') = z • F.map (c.realize.obj x ◁ c.realize.map u) ∧
      F.map (c.realize.map u' ▷ c.realize.obj x) =
        z • F.map (c.realize.map u ▷ c.realize.obj x) := by
  obtain ⟨_, φ, hφ, hm⟩ := hm
  have hY := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) a b
  let R := c.realize
  let e₀ := hoCat.map (chainEdge f (SimplexCategory.δ (0 : Fin 3)))
  let e₁ := hoCat.map (chainEdge f (SimplexCategory.δ (1 : Fin 3)))
  let e₂ := hoCat.map (chainEdge f (SimplexCategory.δ (2 : Fin 3)))
  let P := e₂.prod' e₀
  have : P.IsEquivalence := (isPairSpan_chainEdges hY f).isEquivalence
  constructor
  · let i := P.objObjPreimageIso (p, x)
    let j := P.objObjPreimageIso (q, x)
    obtain ⟨t, ht⟩ := P.map_surjective (i.hom ≫ Prod.mkHom u (𝟙 x) ≫ j.inv)
    obtain ⟨t', ht'⟩ := P.map_surjective (i.hom ≫ Prod.mkHom u' (𝟙 x) ≫ j.inv)
    have h₂ : IsUnitMultiple φ (e₂.map t) (e₂.map t') := by
      rw [show e₂.map t = _ from congrArg Prod.fst ht,
        show e₂.map t' = _ from congrArg Prod.fst ht']
      exact hm.comp E.part_complete i.hom.1 j.inv.1
    have h₀ : e₀.map t = e₀.map t' := (congrArg Prod.snd ht).trans (congrArg Prod.snd ht').symm
    have hc := @isUnitMultiple_chainEdge E.part a b f E.part_complete _ _ t t' _ φ
    have h₁ : E.IsScalarMultiple z (e₁.map t) (e₁.map t') := ⟨_, φ, hφ, hc.1 h₀ h₂⟩
    have h₃ : F.map (R.map (e₁.map t')) = z • F.map (R.map (e₁.map t)) := hF z _ _ h₁
    let i₂ := (CategoryTheory.Prod.fst _ _).mapIso i
    let i₀ := (CategoryTheory.Prod.snd _ _).mapIso i
    let j₂ := (CategoryTheory.Prod.fst _ _).mapIso j
    let j₀ := (CategoryTheory.Prod.snd _ _).mapIso j
    have k₀ : ∀ {v : p ⟶ q} {t}, P.map t = i.hom ≫ Prod.mkHom v (𝟙 x) ≫ j.inv →
        e₀.map t = i₀.hom ≫ j₀.inv := fun ht =>
      (congrArg Prod.snd ht).trans (congrArg (i₀.hom ≫ ·) (Category.id_comp _))
    have w : R.obj x ◁ R.map u = _ := whiskerLeft_eq_conj R (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
      c.tensorIso t u i₂ i₀ j₂ j₀ (congrArg Prod.fst ht) (k₀ ht)
    have w' : R.obj x ◁ R.map u' = _ := whiskerLeft_eq_conj R (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
      c.tensorIso t' u' i₂ i₀ j₂ j₀ (congrArg Prod.fst ht') (k₀ ht')
    rw [w, w']
    exact map_conj_smul F _ _ h₃
  · let i := P.objObjPreimageIso (x, p)
    let j := P.objObjPreimageIso (x, q)
    obtain ⟨t, ht⟩ := P.map_surjective (i.hom ≫ Prod.mkHom (𝟙 x) u ≫ j.inv)
    obtain ⟨t', ht'⟩ := P.map_surjective (i.hom ≫ Prod.mkHom (𝟙 x) u' ≫ j.inv)
    have h₀ : IsUnitMultiple φ (e₀.map t) (e₀.map t') := by
      rw [show e₀.map t = _ from congrArg Prod.snd ht,
        show e₀.map t' = _ from congrArg Prod.snd ht']
      exact hm.comp E.part_complete i.hom.2 j.inv.2
    have h₂ : e₂.map t = e₂.map t' := (congrArg Prod.fst ht).trans (congrArg Prod.fst ht').symm
    have hc := @isUnitMultiple_chainEdge E.part a b f E.part_complete _ _ t t' _ φ
    have h₁ : E.IsScalarMultiple z (e₁.map t) (e₁.map t') := ⟨_, φ, hφ, hc.2 h₂ h₀⟩
    have h₃ : F.map (R.map (e₁.map t')) = z • F.map (R.map (e₁.map t)) := hF z _ _ h₁
    let i₂ := (CategoryTheory.Prod.fst _ _).mapIso i
    let i₀ := (CategoryTheory.Prod.snd _ _).mapIso i
    let j₂ := (CategoryTheory.Prod.fst _ _).mapIso j
    let j₀ := (CategoryTheory.Prod.snd _ _).mapIso j
    have k₂ : ∀ {v : p ⟶ q} {t}, P.map t = i.hom ≫ Prod.mkHom (𝟙 x) v ≫ j.inv →
        e₂.map t = i₂.hom ≫ j₂.inv := fun ht =>
      (congrArg Prod.fst ht).trans (congrArg (i₂.hom ≫ ·) (Category.id_comp _))
    have w : R.map u ▷ R.obj x = _ := whiskerRight_eq_conj R (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
      c.tensorIso t u i₂ i₀ j₂ j₀ (k₂ ht) (congrArg Prod.snd ht)
    have w' : R.map u' ▷ R.obj x = _ := whiskerRight_eq_conj R (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
      c.tensorIso t' u' i₂ i₀ j₂ j₀ (k₂ ht') (congrArg Prod.snd ht')
    rw [w, w']
    exact map_conj_smul F _ _ h₃

/-- Whiskering in the endomorphisms of a 1-morphism of the part keeps multiples. -/
theorem exists_comparison_whisker_smul
    (c : EndComparisons ((E.part.obj (1 : ℕ)).homSpace a b) f B)
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f) ⥤ M) [G.IsEquivalence]
    (hG : E.PreservesScalarMultiples G) :
    ∃ F : B ⥤ M, F.IsEquivalence ∧ Nonempty (c.realize ⋙ F ≅ G) ∧
      ∀ (X : B) {Y Y' : B} (η θ : Y ⟶ Y') (z : ℂ), F.map θ = z • F.map η →
        F.map (X ◁ θ) = z • F.map (X ◁ η) ∧ F.map (θ ▷ X) = z • F.map (η ▷ X) := by
  have := c.isEquivalence
  let R := c.realize
  let F := R.inv ⋙ G
  let e : R ⋙ F ≅ G := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight R.asEquivalence.unitIso.symm G ≪≫ Functor.leftUnitor G
  have hR : ∀ {p q} (u u' : p ⟶ q) (z : ℂ),
      (G.map u' = z • G.map u ↔ F.map (R.map u') = z • F.map (R.map u)) := by
    intro p q u u' z
    have n := fun m : p ⟶ q => (NatIso.naturality_2 e m).symm
    simp only [Functor.comp_map] at n
    rw [n u, n u', ← Linear.comp_smul, ← Linear.smul_comp, cancel_epi, cancel_mono]
  have hF : E.PreservesScalarMultiples (R ⋙ F) := fun z p q u u' hu => by
    exact (hR u u' z).1 (hG z u u' hu)
  refine ⟨F, inferInstance, ⟨e⟩, fun X {Y Y'} η θ z h => ?_⟩
  let iX := R.objObjPreimageIso X
  let iY := R.objObjPreimageIso Y
  let iY' := R.objObjPreimageIso Y'
  obtain ⟨u, hu⟩ := R.map_surjective (iY.hom ≫ η ≫ iY'.inv)
  obtain ⟨u', hu'⟩ := R.map_surjective (iY.hom ≫ θ ≫ iY'.inv)
  have hm := isScalarMultiple_of_map E G hG ((hR u u' z).2 (by
    rw [hu, hu']; exact map_conj_smul F _ _ h))
  obtain ⟨k₁, k₂⟩ := map_realize_whisker_smul E c F hF (R.objPreimage X) u u' hm
  constructor
  · have w : ∀ (v : Y ⟶ Y'), X ◁ v = (iX.inv ⊗ₘ iY.inv) ≫ (R.obj (R.objPreimage X) ◁
        (iY.hom ≫ v ≫ iY'.inv)) ≫ (iX.hom ⊗ₘ iY'.hom) := fun v => by
      simp [← id_tensorHom]
    rw [w θ, w η, ← hu, ← hu']
    exact map_conj_smul F _ _ k₁
  · have w : ∀ (v : Y ⟶ Y'), v ▷ X = (iY.inv ⊗ₘ iX.inv) ≫ ((iY.hom ≫ v ≫ iY'.inv) ▷
        R.obj (R.objPreimage X)) ≫ (iY'.hom ⊗ₘ iX.hom) := fun v => by
      simp [← tensorHom_id]
    rw [w θ, w η, ← hu, ← hu']
    exact map_conj_smul F _ _ k₂

end HigherFusion

end
