/-
Two additive categories with a zero object among them and without direct sums.
-/
import Canon.Lemmas.Bicategory.DirectSum.AdditiveCategories
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# The full 2-category on the zero category and the category of vector spaces

In the full sub-2-category of additive categories on the zero category and the category of
finite-dimensional rational vector spaces the categories of 1-morphisms are additive and there
is a zero object, but the vector spaces have no direct sum with themselves, the identity functor
of the vector spaces having no non-trivial idempotents.

## Main results

* `Canon.AdditiveCategoryModel.ZeroAndVect.hasFiniteBiproducts_hom`,
  `ZeroAndVect.whiskerLeft_add`, `ZeroAndVect.add_whiskerRight`: the 2-category is locally
  additive.
* `Canon.AdditiveCategoryModel.ZeroAndVect.exists_isZero`: there is a zero object.
* `Canon.AdditiveCategoryModel.ZeroAndVect.false_of_vect_directSum`: there are no two retracts
  of an object isomorphic to the vector spaces whose idempotents add up to the identity.
-/

open CategoryTheory Limits Bicategory

namespace Canon.AdditiveCategoryModel

/-- The zero category at `false` and the vector spaces at `true`. -/
noncomputable abbrev zeroOrVect (b : Bool) : AddCat := cond b AddCat.vect AddCat.trivial

/-- The full sub-2-category on the zero category and the vector spaces. -/
abbrev ZeroAndVect := InducedBicategory AddCat zeroOrVect

namespace ZeroAndVect

/-- The 2-morphisms form abelian groups. -/
noncomputable instance instPreadditiveHom (X Y : ZeroAndVect) : Preadditive (X ⟶ Y) where
  homGroup f g := Equiv.addCommGroup
    (⟨fun α => α.hom, fun α => ⟨α⟩, fun _ => rfl, fun _ => rfl⟩ : (f ⟶ g) ≃ (f.hom ⟶ g.hom))
  add_comp _ _ _ _ _ _ := InducedBicategory.hom₂_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := InducedBicategory.hom₂_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- A 1-morphism is zero when its underlying additive functor is. -/
theorem isZero_of_isZero_hom {X Y : ZeroAndVect} {f : X ⟶ Y} (h : IsZero f.hom) : IsZero f :=
  (IsZero.iff_id_eq_zero f).2 (InducedBicategory.hom₂_ext (h.eq_of_src _ _))

/-- The underlying functor of a zero 1-morphism has zero values. -/
theorem isZero_obj_of_isZero {X Y : ZeroAndVect} {f : X ⟶ Y} (h : IsZero f)
    (A : (zeroOrVect X).carrier) : IsZero (f.hom.obj.obj A) :=
  AddCat.isZero_obj_of_isZero ((IsZero.iff_id_eq_zero f.hom).2
    (congrArg InducedBicategory.Hom₂.hom ((IsZero.iff_id_eq_zero f).1 h))) A

/-- The categories of 1-morphisms have finite biproducts. -/
theorem hasFiniteBiproducts_hom (X Y : ZeroAndVect) : HasFiniteBiproducts (X ⟶ Y) := by
  have := AddCat.hasFiniteBiproducts_hom (zeroOrVect X) (zeroOrVect Y)
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  let b : Bicone F :=
    { pt := InducedBicategory.mkHom (⨁ fun j => (F j).hom)
      π := fun j => ⟨biproduct.π (fun j => (F j).hom) j⟩
      ι := fun j => ⟨biproduct.ι (fun j => (F j).hom) j⟩
      ι_π := fun j j' => InducedBicategory.hom₂_ext (by
        by_cases h : j = j'
        · subst h
          rw [dif_pos rfl]
          exact biproduct.ι_π_self _ _
        · rw [dif_neg h]
          exact biproduct.ι_π_ne _ h) }
  refine HasBiproduct.mk ⟨b, isBilimitOfTotal b (InducedBicategory.hom₂_ext ?_)⟩
  exact (map_sum (AddMonoidHom.mk' (fun α : b.pt ⟶ b.pt => α.hom) fun _ _ => rfl)
    (fun j => b.π j ≫ b.ι j) Finset.univ).trans biproduct.total

/-- Whiskering on the left is additive. -/
theorem whiskerLeft_add {X Y Z : ZeroAndVect} (f : X ⟶ Y) {g h : Y ⟶ Z} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  InducedBicategory.hom₂_ext (AddCat.whiskerLeft_add f.hom η.hom θ.hom)

/-- Whiskering on the right is additive. -/
theorem add_whiskerRight {X Y Z : ZeroAndVect} {f g : X ⟶ Y} (η θ : f ⟶ g) (h : Y ⟶ Z) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  InducedBicategory.hom₂_ext (AddCat.add_whiskerRight η.hom θ.hom h.hom)

/-- The zero category is a zero object. -/
theorem exists_isZero : ∃ Z : ZeroAndVect, IsZero (𝟙 Z) :=
  ⟨false, isZero_of_isZero_hom (AddCat.isZero_of_trivial_left _)⟩

/-- The vector spaces as an object. -/
abbrev vectObject : ZeroAndVect := (true : Bool)

/-- The zero category as an object. -/
abbrev zeroCatObject : ZeroAndVect := (false : Bool)

/-- An idempotent transformation of the identity functor of the vector spaces is zero or the
identity. -/
theorem eq_zero_or_eq_id (e : (𝟙 AddCat.vect : AddCat.vect ⟶ AddCat.vect) ⟶ 𝟙 AddCat.vect)
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 (𝟙 AddCat.vect) := by
  let L := FGModuleCat.of ℚ ℚ
  obtain ⟨c, hc⟩ : ∃ c : ℚ, (e.hom.app L).hom.hom (1 : ℚ) = c := ⟨_, rfl⟩
  have key : ∀ (V : FGModuleCat.{0} ℚ) (v : V), (e.hom.app V).hom.hom v = c • v := fun V v => by
    let f : L ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v)
    have hn : f ≫ e.hom.app V = e.hom.app L ≫ f := e.hom.naturality f
    have h1 := congrArg (fun g : L ⟶ V => g.hom.hom (1 : ℚ)) hn
    change (e.hom.app V).hom.hom ((1 : ℚ) • v) =
      ((show ℚ from (e.hom.app L).hom.hom (1 : ℚ)) • v : V) at h1
    rw [one_smul] at h1
    rw [h1]
    exact congrArg (· • v) hc
  have hcc : c * c = c := by
    have h1 := congrArg (fun t : 𝟙 AddCat.vect ⟶ 𝟙 AddCat.vect => (t.hom.app L).hom.hom (1 : ℚ)) he
    change (e.hom.app L).hom.hom ((e.hom.app L).hom.hom (1 : ℚ)) =
      (e.hom.app L).hom.hom (1 : ℚ) at h1
    rwa [hc, key L c, smul_eq_mul] at h1
  rcases eq_or_ne c 1 with rfl | h1
  · right
    refine AddCat.hom₂_ext fun V => ?_
    ext v
    exact (key V v).trans (one_smul ℚ v)
  · obtain rfl : c = 0 := by
      by_contra h0
      exact h1 (mul_left_cancel₀ h0 (hcc.trans (mul_one c).symm))
    left
    refine AddCat.hom₂_ext fun V => ?_
    ext v
    exact (key V v).trans (zero_smul ℚ v)

/-- No object has two retracts isomorphic to the vector spaces such that the identity is the
biproduct of the two idempotents; so the vector spaces have no direct sum with themselves. -/
theorem false_of_vect_directSum {pt : ZeroAndVect} (ι₁ ι₂ : vectObject ⟶ pt)
    (π₁ π₂ : pt ⟶ vectObject) (e₁ : ι₁ ≫ π₁ ≅ 𝟙 _) (e₂ : ι₂ ≫ π₂ ≅ 𝟙 _)
    (b : BinaryBicone (π₁ ≫ ι₁) (π₂ ≫ ι₂)) (eb : b.pt ≅ 𝟙 pt) : False := by
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  have hne : ¬ IsZero L := fun h => one_ne_zero
    (congrArg (fun g : L ⟶ L => g.hom.hom (1 : ℚ)) ((IsZero.iff_id_eq_zero L).1 h))
  -- a summand of the identity that is zero makes the vector spaces zero
  have hz : ∀ (ι : vectObject ⟶ pt) (π : pt ⟶ vectObject) (_ : ι ≫ π ≅ 𝟙 _)
      (_ : ∀ A, IsZero (ι.hom.obj.obj (π.hom.obj.obj A))), False := fun ι π e h => by
    let F := e.hom.hom.hom
    let G := e.inv.hom.hom
    have hFG : ∀ V : FGModuleCat.{0} ℚ, IsZero (π.hom.obj.obj (ι.hom.obj.obj V)) → IsZero V :=
      fun V hV => (IsZero.iff_id_eq_zero V).2 (by
        have h' := congrArg (fun t : 𝟙 vectObject ⟶ 𝟙 vectObject => t.hom.hom.app V) e.inv_hom_id
        change G.app V ≫ F.app V = 𝟙 V at h'
        exact h'.symm.trans ((congrArg (· ≫ F.app V) (hV.eq_of_tgt (G.app V) 0)).trans zero_comp))
    exact hne (hFG L (hFG _ (π.hom.obj.map_isZero (h _))))
  obtain rfl | rfl : pt = zeroCatObject ∨ pt = vectObject := match pt with
    | false => Or.inl rfl
    | true => Or.inr rfl
  · exact hz ι₁ π₁ e₁ fun A => AddCat.isZero_trivial _
  · let p := eb.inv.hom ≫ b.fst.hom
    let i := b.inl.hom ≫ eb.hom.hom
    let q := eb.inv.hom ≫ b.snd.hom
    let j := b.inr.hom ≫ eb.hom.hom
    have hip : i ≫ p = 𝟙 (π₁.hom ≫ ι₁.hom) :=
      congrArg InducedBicategory.Hom₂.hom
        (show (b.inl ≫ eb.hom) ≫ eb.inv ≫ b.fst = 𝟙 _ by simp)
    have hjq : j ≫ q = 𝟙 (π₂.hom ≫ ι₂.hom) :=
      congrArg InducedBicategory.Hom₂.hom
        (show (b.inr ≫ eb.hom) ≫ eb.inv ≫ b.snd = 𝟙 _ by simp)
    have hiq : i ≫ q = 0 :=
      congrArg InducedBicategory.Hom₂.hom
        (show (b.inl ≫ eb.hom) ≫ eb.inv ≫ b.snd = 0 by simp)
    rcases eq_zero_or_eq_id (p ≫ i) ((Category.assoc _ _ _).trans
        (congrArg (p ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ i) hip).trans (Category.id_comp _))))) with h | h
    · refine hz ι₁ π₁ e₁ fun A => AddCat.isZero_obj_of_isZero (F := π₁.hom ≫ ι₁.hom)
        ((IsZero.iff_id_eq_zero _).2 ?_) A
      calc 𝟙 (π₁.hom ≫ ι₁.hom) = (i ≫ p) ≫ i ≫ p :=
          ((congrArg₂ (· ≫ ·) hip hip).trans (Category.id_comp _)).symm
        _ = i ≫ (p ≫ i) ≫ p := by simp only [Category.assoc]
        _ = 0 := by rw [h, zero_comp, comp_zero]
    · refine hz ι₂ π₂ e₂ fun A => AddCat.isZero_obj_of_isZero (F := π₂.hom ≫ ι₂.hom)
        ((IsZero.iff_id_eq_zero _).2 ?_) A
      have hq : q = 0 := by
        calc q = (p ≫ i) ≫ q := by rw [h]; exact (Category.id_comp q).symm
          _ = p ≫ i ≫ q := Category.assoc _ _ _
          _ = 0 := by rw [hiq, comp_zero]
      rw [← hjq, hq, comp_zero]

end ZeroAndVect

end Canon.AdditiveCategoryModel
