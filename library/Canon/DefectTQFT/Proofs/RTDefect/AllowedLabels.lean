/-
The wall labels that the witness of the theories with surface defects allows.
-/
import Canon.DefectTQFT.RTDefect.Data
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Central
import Canon.TensorCat.Modular
import Canon.TensorCat.RibbonEquivalence

/-!
# The allowed labels of walls

An algebra `A` of a category labels, as `A ⊠ 𝟙`, a wall between two regions of that category, and
the unit labels a wall between any two regions.  The label `A ⊠ 𝟙` determines `A` up to an
isomorphism of Frobenius objects.

## Main results

* `DefectTQFT.RTDefect.sideLabel`, `DefectTQFT.RTDefect.unitWall`: the two labels.
* `DefectTQFT.RTDefect.exists_iso_of_sideLabel_eq`: the first determines its algebra.
* `DefectTQFT.RTDefect.exists_iso_of_sideLabel_eq_unitWall`: only the unit gives the second.
* `DefectTQFT.RTDefect.IsAllowed`: the labels on which the witness is supported.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj ComonObj
open scoped TensorProduct CategoryTheory.Obj

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

attribute [local instance] PrTensor.sectLMonoidal FrobeniusObj.map Functor.obj.instComonObj
  FrobeniusObj.instTensorUnit

namespace FoldedProduct

variable {k : Type v} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (P : FoldedProduct k θ θ')

/-- The functor `X ↦ X ⊠ 𝟙` of the first side into a folded product. -/
abbrev leftInclusion : C ⥤ P.carrier :=
  Prod.sectL C (𝟙_ D) ⋙ P.pairing

instance leftInclusionBraided : P.leftInclusion.Braided where
  braided X Y :=
    @PrTensorLemmas.braided_sectL _ _ _ _ _ _ _ (reverseBraiding D) _ _ _ _ P.pairing _
      P.isProdBraided X Y

/-- The functor of the first side carries the twist to that of the product. -/
theorem leftInclusion_map_twist (h' : IsTwist θ') (X : C) :
    P.leftInclusion.map (θ.hom.app X) = P.twist.hom.app (P.leftInclusion.obj X) := by
  have e : θ'.inv.app (𝟙_ D) = 𝟙 (𝟙_ D) := by
    have := θ'.hom_inv_id_app (𝟙_ D)
    rw [h'.app_unit] at this
    exact (Category.id_comp _).symm.trans this
  refine Eq.trans ?_ (P.isProdTwist X (𝟙_ D)).symm
  exact congrArg (fun g => P.pairing.map (Prod.mkHom (θ.hom.app X) g)) e.symm

/-- When the unit of the second category has only scalar endomorphisms, the functor of the first
side is bijective on morphisms. -/
theorem bijective_leftInclusion_map
    (hu : Function.Bijective (algebraMap k (End (𝟙_ D)))) (X a : C) :
    Function.Bijective fun f : X ⟶ a => P.leftInclusion.map f := by
  obtain ⟨e, he⟩ := P.isDeligneProduct.exists_homEquiv X a (𝟙_ D) (𝟙_ D)
  let l : k ≃ₗ[k] (𝟙_ D ⟶ 𝟙_ D) :=
    LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ D))) hu
  let m : (X ⟶ a) ≃ₗ[k] (P.leftInclusion.obj X ⟶ P.leftInclusion.obj a) :=
    ((TensorProduct.rid k (X ⟶ a)).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl k _) l) ≪≫ₗ e
  have hm : ∀ f, m f = P.leftInclusion.map f := fun f => by
    have h1 : l 1 = 𝟙 (𝟙_ D) := map_one (algebraMap k (End (𝟙_ D)))
    change e (f ⊗ₜ[k] l 1) = _
    rw [h1, he]
    rfl
  exact (funext hm : (m : (X ⟶ a) → _) = _) ▸ m.bijective

/-- An isomorphism of Frobenius objects between the images of two algebras comes from one between
the algebras. -/
theorem exists_iso_of_image_iso (hu : Function.Bijective (algebraMap k (End (𝟙_ D)))) {A B : C}
    [FrobeniusObj A] [FrobeniusObj B] (φ : P.leftInclusion.obj A ≅ P.leftInclusion.obj B)
    [IsFrobeniusHom φ.hom] :
    ∃ e : A ≅ B, P.leftInclusion.map e.hom = φ.hom ∧ IsFrobeniusHom e.hom := by
  have hb := P.bijective_leftInclusion_map hu
  obtain ⟨f, hf⟩ := (hb A B).2 φ.hom
  obtain ⟨g, hg⟩ := (hb B A).2 φ.inv
  dsimp only at hf hg
  have h₁ : η[A] ≫ f = η[B] := (hb _ _).1 <| by
    have h := IsMonHom.one_hom φ.hom
    rw [← hf] at h
    simp only [Functor.obj.η_def, Category.assoc, cancel_epi, ← Functor.map_comp] at h
    exact h
  have h₂ : μ[A] ≫ f = (f ⊗ₘ f) ≫ μ[B] := (hb _ _).1 <| by
    have h := IsMonHom.mul_hom φ.hom
    rw [← hf] at h
    simp only [Functor.obj.μ_def, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
      cancel_epi, ← Functor.map_comp] at h
    exact h
  have h₃ : f ≫ ε[B] = ε[A] := (hb _ _).1 <| by
    have h := IsComonHom.hom_counit φ.hom
    rw [← hf] at h
    simp only [Functor.obj.ε_def, ← Category.assoc, cancel_mono, ← Functor.map_comp] at h
    exact h
  have h₄ : f ≫ Δ[B] = Δ[A] ≫ (f ⊗ₘ f) := (hb _ _).1 <| by
    have h := IsComonHom.hom_comul φ.hom
    rw [← hf] at h
    simp only [Functor.obj.Δ_def, Category.assoc, Functor.OplaxMonoidal.δ_natural,
      ← Functor.map_comp_assoc, cancel_mono] at h
    exact h
  refine ⟨⟨f, g, (hb _ _).1 ?_, (hb _ _).1 ?_⟩, hf,
    { one_hom := h₁, mul_hom := h₂, hom_counit := h₃, hom_comul := h₄ }⟩
  · simp only [Functor.map_comp, hf, hg, Iso.hom_inv_id]
    exact (P.leftInclusion.map_id A).symm
  · simp only [Functor.map_comp, hf, hg, Iso.inv_hom_id]
    exact (P.leftInclusion.map_id B).symm

end FoldedProduct

open Functor.LaxMonoidal in
/-- The comparison of units of a monoidal functor is an isomorphism of Frobenius objects. -/
theorem isFrobeniusHom_unitIso {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    IsFrobeniusHom (Functor.Monoidal.εIso F).hom where
  one_hom := by simp [Functor.obj.η_def]
  mul_hom := by
    simp only [Functor.Monoidal.εIso_hom, Functor.obj.μ_def, mul_def, tensorHom_def']
    simp
  hom_counit := by simp [Functor.obj.ε_def]
  hom_comul := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C))]
    simp only [Functor.Monoidal.εIso_hom, Functor.obj.Δ_def, tensorHom_def, Category.assoc]
    simp [unitors_inv_equal]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The label `A ⊠ 𝟙` of a wall between two regions of one category. -/
def sideLabel (i : ι) (h : IsTwist (θ i)) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric A) : SurfaceLabel (P i i) where
  obj := (P i i).leftInclusion.obj A
  isDeltaSeparableSymmetric := IsDeltaSeparableSymmetric.image h (P i i).isTwist
    (P i i).leftInclusion ((P i i).leftInclusion_map_twist h) hA

/-- The unit as the label of a wall between any two regions. -/
def unitWall (i j : ι) : SurfaceLabel (P i j) where
  obj := 𝟙_ _
  isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_tensorUnit (P i j).isTwist

omit [∀ i, RigidCategory (C i)] in
/-- Equal labels have isomorphic algebras. -/
theorem exists_iso_of_label_eq {i j : ι} {X Y : SurfaceLabel (P i j)} (h : X = Y) :
    ∃ φ : X.obj ≅ Y.obj, IsFrobeniusHom φ.hom := by
  subst h
  exact ⟨Iso.refl _, IsFrobeniusHom.id⟩

variable {P}

/-- The label `A ⊠ 𝟙` determines the algebra `A`. -/
theorem exists_iso_of_sideLabel_eq {i : ι} (hθ : IsModular k (θ i)) {A B : C i} [FrobeniusObj A]
    [FrobeniusObj B] {h : IsTwist (θ i)}
    {hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric A}
    {hB : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric B}
    (e : sideLabel P i h A hA = sideLabel P i h B hB) :
    ∃ φ : A ≅ B, IsFrobeniusHom φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_label_eq P e
  let φ' : (P i i).leftInclusion.obj A ≅ (P i i).leftInclusion.obj B := φ
  have : IsFrobeniusHom φ'.hom := hφ
  obtain ⟨ψ, -, hψ⟩ := (P i i).exists_iso_of_image_iso hθ.1.1.unit_end φ'
  exact ⟨ψ, hψ⟩

/-- If the label `A ⊠ 𝟙` is the unit, then `A` is the unit. -/
theorem exists_iso_of_sideLabel_eq_unitWall {i : ι} (hθ : IsModular k (θ i)) {A : C i}
    [FrobeniusObj A] {h : IsTwist (θ i)}
    {hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric A}
    (e : sideLabel P i h A hA = unitWall P i i) :
    ∃ φ : A ≅ 𝟙_ (C i), IsFrobeniusHom φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_label_eq P e
  let φ' : (P i i).leftInclusion.obj A ≅ 𝟙_ _ := φ
  have : IsFrobeniusHom φ'.hom := hφ
  have := isFrobeniusHom_unitIso (P i i).leftInclusion
  have : IsFrobeniusHom (φ' ≪≫ Functor.Monoidal.εIso (P i i).leftInclusion).hom :=
    IsFrobeniusHom.comp _ _
  obtain ⟨ψ, -, hψ⟩ := (P i i).exists_iso_of_image_iso hθ.1.1.unit_end
    (φ' ≪≫ Functor.Monoidal.εIso (P i i).leftInclusion)
  exact ⟨ψ, hψ⟩

variable (P)

/-- The wall label `W` is allowed: it is `A ⊠ 𝟙` between two regions of one category, or the
unit between ribbon equivalent ones. -/
def IsAllowedWall (W : WallLabel P) : Prop :=
  (∃ (i : ι) (h : IsTwist (θ i)) (A : C i) (_ : FrobeniusObj A)
    (hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric A),
      W = ⟨i, i, sideLabel P i h A hA⟩) ∨
  ∃ i j, IsRibbonEquivalent k (θ i) (θ j) ∧ W = ⟨i, j, unitWall P i j⟩

/-- The labels on which the witness is supported: all regions, the allowed walls, and no line or
point. -/
def IsAllowed : ∀ d : Fin 4, (rtDefectData P E).Label d → Prop
  | 0, _ => False
  | 1, _ => False
  | 2, W => IsAllowedWall P W
  | 3, _ => True

end DefectTQFT.RTDefect

end
