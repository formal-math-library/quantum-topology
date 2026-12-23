import Canon.DefectTQFT.RTDefect.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.PiRibbon
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.CategoryTheory.MatMonoidal.Rigid
import Canon.Lemmas.TensorCat.MatCompletion

/-!
# A product of the categories of regions exists

For finitely many ribbon categories in one universe the completion under direct sums of their
linear product, with the functors `X ↦ (…, 𝟙, X, 𝟙, …)`, is a product of the categories of regions
(`DefectTQFT.RTDefect.constructedRegionProduct`).
-/

open CategoryTheory MonoidalCategory TensorCat Limits

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section OrderedTensor

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- A monoidal functor commutes with ordered tensor products. -/
def orderedTensorMapIso {A' : Type u} [Category.{v} A'] [MonoidalCategory A'] (F : A ⥤ A')
    [F.Monoidal] : ∀ {n : ℕ} (Z : Fin n → A),
      orderedTensor (fun i => F.obj (Z i)) ≅ F.obj (orderedTensor Z)
  | 0, _ => Functor.Monoidal.εIso F
  | _ + 1, Z => whiskerLeftIso (F.obj (Z 0)) (orderedTensorMapIso F fun i => Z i.succ) ≪≫
      Functor.Monoidal.μIso F _ _

/-- The comparison with the image of an ordered tensor product is natural. -/
theorem orderedTensorMapIso_naturality {A' : Type u} [Category.{v} A'] [MonoidalCategory A']
    (F : A ⥤ A') [F.Monoidal] : ∀ {n : ℕ} {Z Z' : Fin n → A} (f : ∀ i, Z i ⟶ Z' i),
      orderedTensorHom (fun i => F.map (f i)) ≫ (orderedTensorMapIso F Z').hom =
        (orderedTensorMapIso F Z).hom ≫ F.map (orderedTensorHom f)
  | 0, Z, Z', f => by
    change 𝟙 (𝟙_ A') ≫ Functor.LaxMonoidal.ε F = Functor.LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ A))
    simp
  | n + 1, Z, Z', f => by
    change (F.map (f 0) ⊗ₘ orderedTensorHom fun i => F.map (f i.succ)) ≫
        F.obj (Z' 0) ◁ (orderedTensorMapIso F fun i => Z' i.succ).hom ≫
          Functor.LaxMonoidal.μ F _ _ =
      (F.obj (Z 0) ◁ (orderedTensorMapIso F fun i => Z i.succ).hom ≫
          Functor.LaxMonoidal.μ F _ _) ≫ F.map (f 0 ⊗ₘ orderedTensorHom fun i => f i.succ)
    rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural, ← id_tensorHom, ← id_tensorHom,
      ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, orderedTensorMapIso_naturality F fun i => f i.succ]

/-- An ordered tensor product of units is the unit. -/
def unitsIso : ∀ {n : ℕ} (Z : Fin n → A), (∀ a, Z a ≅ 𝟙_ A) → (orderedTensor Z ≅ 𝟙_ A)
  | 0, _, _ => Iso.refl _
  | _ + 1, Z, e => (e 0 ⊗ᵢ unitsIso (fun a => Z a.succ) fun a => e a.succ) ≪≫ λ_ _

/-- The collapse of units is natural. -/
theorem unitsIso_naturality : ∀ {n : ℕ} {Z Z' : Fin n → A} (e : ∀ a, Z a ≅ 𝟙_ A)
    (e' : ∀ a, Z' a ≅ 𝟙_ A) (f : ∀ a, Z a ⟶ Z' a) (_ : ∀ a, f a ≫ (e' a).hom = (e a).hom),
      orderedTensorHom f ≫ (unitsIso Z' e').hom = (unitsIso Z e).hom
  | 0, _, _, _, _, _, _ => Category.id_comp _
  | n + 1, Z, Z', e, e', f, h => by
    change (f 0 ⊗ₘ orderedTensorHom fun i => f i.succ) ≫
        ((e' 0).hom ⊗ₘ (unitsIso (fun a => Z' a.succ) fun a => e' a.succ).hom) ≫ (λ_ _).hom =
      ((e 0).hom ⊗ₘ (unitsIso (fun a => Z a.succ) fun a => e a.succ).hom) ≫ (λ_ _).hom
    rw [← Category.assoc, tensorHom_comp_tensorHom, h 0,
      unitsIso_naturality _ _ (fun a => f a.succ) fun a => h a.succ]

/-- An ordered tensor product in which all members but one are units is that member. -/
def collapseIso : ∀ {n : ℕ} (l : Fin n) (Z : Fin n → A) {X : A}, (Z l ≅ X) →
    (∀ a, a ≠ l → (Z a ≅ 𝟙_ A)) → (orderedTensor Z ≅ X)
  | 0, l, _, _, _, _ => l.elim0
  | _ + 1, ⟨0, _⟩, Z, _, e, eu =>
      (e ⊗ᵢ unitsIso (fun a => Z a.succ) fun a => eu a.succ (Fin.succ_ne_zero a)) ≪≫ ρ_ _
  | _ + 1, ⟨l + 1, hl⟩, Z, _, e, eu =>
      (eu 0 (fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero l).symm) ⊗ᵢ
        collapseIso ⟨l, Nat.lt_of_succ_lt_succ hl⟩ (fun a => Z a.succ) e
          fun a ha => eu a.succ fun h => ha (Fin.succ_injective _ h)) ≪≫ λ_ _

/-- The collapse onto one member is natural. -/
theorem collapseIso_naturality : ∀ {n : ℕ} (l : Fin n) {Z Z' : Fin n → A} {X X' : A}
    (e : Z l ≅ X) (e' : Z' l ≅ X') (eu : ∀ a, a ≠ l → (Z a ≅ 𝟙_ A))
    (eu' : ∀ a, a ≠ l → (Z' a ≅ 𝟙_ A)) (f : ∀ a, Z a ⟶ Z' a) (g : X ⟶ X')
    (_ : f l ≫ e'.hom = e.hom ≫ g) (_ : ∀ a ha, f a ≫ (eu' a ha).hom = (eu a ha).hom),
      orderedTensorHom f ≫ (collapseIso l Z' e' eu').hom = (collapseIso l Z e eu).hom ≫ g
  | 0, l, _, _, _, _, _, _, _, _, _, _, _, _ => l.elim0
  | n + 1, ⟨0, hl⟩, Z, Z', X, X', e, e', eu, eu', f, g, h, hu => by
    change (f ⟨0, hl⟩ ⊗ₘ orderedTensorHom fun i => f i.succ) ≫
        (e'.hom ⊗ₘ (unitsIso (fun a => Z' a.succ) fun a => eu' a.succ (Fin.succ_ne_zero a)).hom) ≫
          (ρ_ X').hom =
      ((e.hom ⊗ₘ (unitsIso (fun a => Z a.succ) fun a => eu a.succ (Fin.succ_ne_zero a)).hom) ≫
        (ρ_ X).hom) ≫ g
    rw [← Category.assoc, tensorHom_comp_tensorHom, h,
      unitsIso_naturality _ _ (fun a => f a.succ) fun a => hu a.succ (Fin.succ_ne_zero a),
      Category.assoc, ← rightUnitor_naturality, ← tensorHom_id, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.comp_id]
  | n + 1, ⟨l + 1, hl⟩, Z, Z', X, X', e, e', eu, eu', f, g, h, hu => by
    have hne : ∀ a : Fin n, a ≠ ⟨l, Nat.lt_of_succ_lt_succ hl⟩ → a.succ ≠ ⟨l + 1, hl⟩ :=
      fun a ha h => ha (Fin.succ_injective _ h)
    have hz : (0 : Fin (n + 1)) ≠ ⟨l + 1, hl⟩ :=
      fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero l).symm
    have ih := collapseIso_naturality ⟨l, Nat.lt_of_succ_lt_succ hl⟩
      (Z := fun a => Z a.succ) (Z' := fun a => Z' a.succ) e e' (fun a ha => eu a.succ (hne a ha))
      (fun a ha => eu' a.succ (hne a ha)) (fun a => f a.succ) g h
      fun a ha => hu a.succ (hne a ha)
    change (f 0 ⊗ₘ orderedTensorHom fun i => f i.succ) ≫
        ((eu' 0 hz).hom ⊗ₘ (collapseIso ⟨l, Nat.lt_of_succ_lt_succ hl⟩ (fun a => Z' a.succ) e'
          fun a ha => eu' a.succ (hne a ha)).hom) ≫ (λ_ X').hom =
      (((eu 0 hz).hom ⊗ₘ (collapseIso ⟨l, Nat.lt_of_succ_lt_succ hl⟩ (fun a => Z a.succ) e
          fun a ha => eu a.succ (hne a ha)).hom) ≫ (λ_ X).hom) ≫ g
    rw [← Category.assoc, tensorHom_comp_tensorHom, hu 0 hz, ih, Category.assoc,
      ← leftUnitor_naturality, ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.comp_id]

end OrderedTensor

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]

open PiLinearProduct hiding tensorHom_comp_tensorHom

/-- The members of an ordered tensor product of families are ordered tensor products. -/
def membersIso : ∀ {m : ℕ} (Z : Fin m → PiLinearProduct k C),
    orderedTensor Z ≅ (⟨fun l => orderedTensor fun a => (Z a).obj l⟩ : PiLinearProduct k C)
  | 0, _ => Iso.refl _
  | _ + 1, Z => whiskerLeftIso (Z 0) (membersIso fun a => Z a.succ)

/-- The comparison is natural for pure tensors. -/
theorem membersIso_naturality : ∀ {m : ℕ} {Z Z' : Fin m → PiLinearProduct k C}
    (g : ∀ a l, (Z a).obj l ⟶ (Z' a).obj l),
      orderedTensorHom (fun a => homMk (g a)) ≫ (membersIso Z').hom =
        (membersIso Z).hom ≫ homMk fun l => orderedTensorHom fun a => g a l
  | 0, Z, Z', g => by
    simp only [orderedTensorHom, membersIso, Iso.refl_hom]
    rfl
  | m + 1, Z, Z', g => by
    change (homMk (g 0) ⊗ₘ orderedTensorHom fun a => homMk (g a.succ)) ≫
        Z' 0 ◁ (membersIso fun a => Z' a.succ).hom =
      Z 0 ◁ (membersIso fun a => Z a.succ).hom ≫
        homMk fun l => g 0 l ⊗ₘ orderedTensorHom fun a => g a.succ l
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      membersIso_naturality fun a => g a.succ, ← id_tensorHom]
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (tensorHomₗ_homMk (p' := ⟨fun l => orderedTensor fun a => (Z a.succ).obj l⟩)
        (q' := ⟨fun l => orderedTensor fun a => (Z' a.succ).obj l⟩) (g 0)
        fun l => orderedTensorHom fun a => g a.succ l))
    refine Eq.trans ?_ (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
    rw [Category.id_comp]

/-- The ordered tensor product of the families concentrated in one place is the family. -/
def placesIso (X : ∀ i, C i) :
    orderedTensor (fun i => (place (k := k) i).obj (X i)) ≅ (⟨X⟩ : PiLinearProduct k C) :=
  membersIso _ ≪≫ isoMk fun l => collapseIso l _ ((slotSelfIso l).app (X l))
    fun a ha => (slotNeIso ha).app (X a)

/-- The comparison of families is natural. -/
theorem placesIso_naturality {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) :
    orderedTensorHom (fun i => (place (k := k) i).map (f i)) ≫ (placesIso Y).hom =
      (placesIso X).hom ≫ homMk (p := ⟨X⟩) (q := ⟨Y⟩) f := by
  simp only [placesIso, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc]
  erw [membersIso_naturality]
  rw [Category.assoc, isoMk_hom, isoMk_hom, homMk_comp_homMk, homMk_comp_homMk]
  refine congrArg (_ ≫ ·) (congrArg homMk (funext fun l => ?_))
  exact collapseIso_naturality l _ _ _ _ _ (f l) ((slotSelfIso l).hom.naturality (f l))
    fun a ha => ((slotNeIso ha).hom.naturality (f a)).trans (Category.comp_id _)

variable [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]

attribute [local instance] Mat_.embeddingFunctorMonoidal Mat_.embeddingBraided piRightRigid
  placeBraided TensorCat.matCompletionLinear

/-- The functor of the factor `i` into the completion. -/
abbrev completedPlace (i : Fin n) : C i ⥤ PiDeligne k C :=
  place (k := k) i ⋙ Mat_.embedding (PiLinearProduct k C)

/-- The comparison of the ordered product of the factors with the family. -/
def completedPlacesIso (X : ∀ i, C i) :
    orderedTensor (fun i => (completedPlace (k := k) i).obj (X i)) ≅
      (Mat_.embedding (PiLinearProduct k C)).obj ⟨X⟩ :=
  orderedTensorMapIso (Mat_.embedding (PiLinearProduct k C))
      (fun i => (place (k := k) i).obj (X i)) ≪≫
    (Mat_.embedding (PiLinearProduct k C)).mapIso (placesIso X)

omit [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] in
/-- The completed comparison is natural. -/
theorem completedPlacesIso_naturality {X Y : ∀ i, C i} (f : ∀ i, X i ⟶ Y i) :
    orderedTensorHom (fun i => (completedPlace (k := k) i).map (f i)) ≫
        (completedPlacesIso Y).hom =
      (completedPlacesIso X).hom ≫
        (Mat_.embedding (PiLinearProduct k C)).map (homMk (p := ⟨X⟩) (q := ⟨Y⟩) f) := by
  simp only [completedPlacesIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    Functor.comp_map]
  rw [← Category.assoc, orderedTensorMapIso_naturality, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, placesIso_naturality]

/-- **A product of the categories of regions exists** for semisimple categories with scalar
endomorphisms of simple objects: the completion of the linear product, with the duals and the
twists taken factor by factor. -/
def constructedRegionProduct {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (h : ∀ i, IsTwist (θ i))
    (hs : ∀ i, IsSplitSemisimple k (C i)) :
    RegionProduct k θ where
  isSplitSemisimple := hs
  carrier := PiDeligne k C
  monoidalLinear := Mat_.monoidalLinear_envelope k
  slot i := completedPlace i
  slotBraided i := inferInstance
  slotAdditive i := by
    have := place_additive (k := k) (C := C) i
    exact inferInstance
  slotLinear i := by
    have := place_linear (k := k) (C := C) i
    have := Mat_.embedding_linear (C := PiLinearProduct k C) k
    exact inferInstance
  twist := Mat_.twist (piTwist θ)
  isTwist := Mat_.isTwist_twist (isTwist_piTwist h)
  twist_slot i X := by
    rw [Mat_.twist_hom_app, Functor.comp_map, ← piTwist_place (k := k) h i X]
    ext ⟨⟩ ⟨⟩
    exact Mat_.mono_apply_self (M := (completedPlace (k := k) i).obj X)
      (N := (completedPlace (k := k) i).obj X) id _ PUnit.unit
  braiding_slot i j hij X Y := by
    let F := Mat_.embedding (PiLinearProduct k C)
    have hp := braiding_place (k := k) (C := C) hij X Y
    have h₁ : ∀ p q : PiLinearProduct k C, (β_ (F.obj p) (F.obj q)).hom =
        Functor.LaxMonoidal.μ F p q ≫ F.map (β_ p q).hom ≫
          Functor.OplaxMonoidal.δ F q p := fun p q => by
      rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id]
    change (β_ (F.obj _) (F.obj _)).hom ≫ (β_ (F.obj _) (F.obj _)).hom = 𝟙 _
    rw [h₁, h₁, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc,
      ← Functor.map_comp_assoc, hp, F.map_id, Category.id_comp, Functor.Monoidal.μ_δ]
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X Y :=
    ⟨(embeddingHomLinearEquiv k (PiLinearProduct k C) ⟨X⟩ ⟨Y⟩).trans
        (Linear.homCongr k (completedPlacesIso X).symm (completedPlacesIso Y).symm),
      fun f => by
        change ((completedPlacesIso (k := k) X).hom ≫
          (Mat_.embedding (PiLinearProduct k C)).map (homMk (p := ⟨X⟩) (q := ⟨Y⟩) f)) ≫
            (completedPlacesIso Y).inv = _
        rw [← completedPlacesIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  exists_biproduct Z := by
    obtain ⟨m, a, b, ⟨hb⟩, hZ⟩ := exists_bicone_embedding Z
    refine ⟨m, fun j => (a j).obj,
      { pt := b.pt
        π := fun j => b.π j ≫ (completedPlacesIso (a j).obj).inv
        ι := fun j => (completedPlacesIso (a j).obj).hom ≫ b.ι j
        ι_π := fun j j' => ?_ }, ⟨isBilimitOfTotal _ ?_⟩, hZ⟩
    · rw [Category.assoc, ← Category.assoc (b.ι j)]
      rcases eq_or_ne j j' with rfl | hjj
      · rw [b.ι_π, dif_pos rfl, dif_pos rfl]
        simp
      · rw [b.ι_π, dif_neg hjj, dif_neg hjj]
        simp
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (IsBilimit.total (b := b) hb)
      simp

end DefectTQFT.RTDefect

end
