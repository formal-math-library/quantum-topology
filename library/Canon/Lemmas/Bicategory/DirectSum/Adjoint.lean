/-
Adjoints of 1-morphisms into direct sums.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.Bicategory.DirectSum.Family

/-!
# Adjoints of 1-morphisms into direct sums

A 1-morphism into a direct sum whose composites with the projections have adjoints has itself an
adjoint, the biproduct of those of the composites.

* `CategoryTheory.Bicategory.FamilyDirectSum.rightAdjunctionOfProjections`,
  `CategoryTheory.Bicategory.FamilyDirectSum.leftAdjunctionOfProjections`: the adjunctions.
* `CategoryTheory.Bicategory.FamilyDirectSum.exists_adjoint_of_projections`: when the composites
  with the projections are equivalences, the adjoint is an adjoint on both sides and the unit has
  a retraction.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B] {J : Type} [Fintype J]

/-- A component of a 2-morphism into a biproduct, whiskered. -/
theorem sum_comp_whiskerLeft_π {X Y Z : B} (r : X ⟶ Y) {h : J → (Y ⟶ Z)} {p : X ⟶ Z}
    (f : ∀ j, p ⟶ r ≫ h j) (i : J) :
    (∑ j, f j ≫ r ◁ biproduct.ι h j) ≫ r ◁ biproduct.π h i = f i := by
  classical
  rw [Preadditive.sum_comp, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [Category.assoc, ← whiskerLeft_comp, biproduct.ι_π_self, whiskerLeft_id, Category.comp_id]
  · rw [Category.assoc, ← whiskerLeft_comp, biproduct.ι_π_ne _ hj, whiskerLeft_zero', comp_zero]

/-- A component of a 2-morphism out of a biproduct, whiskered. -/
theorem whiskerLeft_ι_comp_sum {X Y Z : B} (r : X ⟶ Y) {h : J → (Y ⟶ Z)} {p : X ⟶ Z}
    (f : ∀ j, r ≫ h j ⟶ p) (i : J) :
    r ◁ biproduct.ι h i ≫ (∑ j, r ◁ biproduct.π h j ≫ f j) = f i := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [← whiskerLeft_comp_assoc, biproduct.ι_π_self, whiskerLeft_id, Category.id_comp]
  · rw [← whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hj.symm, whiskerLeft_zero', zero_comp]

namespace FamilyDirectSum

variable {x : J → B} (T : FamilyDirectSum x) {W : B}
  (r : W ⟶ T.pt) {g : ∀ j, x j ⟶ W}

/-- The counit of the right adjoint of a 1-morphism into a sum, seen by the projections. -/
theorem exists_counit_of_projections (a : ∀ j, (r ≫ T.π j) ⊣ g j) :
    ∃ c : (⨁ fun j => T.π j ≫ g j) ≫ r ⟶ 𝟙 T.pt, ∀ j, c ▷ T.π j =
      (α_ _ _ _).hom ≫ biproduct.π (fun j => T.π j ≫ g j) j ▷ (r ≫ T.π j) ≫ (α_ _ _ _).hom ≫
        T.π j ◁ (a j).counit ≫ (ρ_ _).hom ≫ (λ_ _).inv :=
  T.exists_whiskerRight _

/-- **The right adjoint of a 1-morphism into a sum**: the biproduct of the right adjoints of its
composites with the projections. -/
def rightAdjunctionOfProjections (a : ∀ j, (r ≫ T.π j) ⊣ g j) :
    r ⊣ ⨁ fun j => T.π j ≫ g j where
  unit := ∑ j, ((a j).unit ≫ (α_ _ _ _).hom) ≫ r ◁ biproduct.ι (fun j => T.π j ≫ g j) j
  counit := (T.exists_counit_of_projections r a).choose
  left_triangle := by
    classical
    refine T.eq_of_whiskerRight fun i => ?_
    have hu := sum_comp_whiskerLeft_π r (h := fun j => T.π j ≫ g j)
      (fun j => (a j).unit ≫ (α_ _ _ _).hom) i
    have hc := (T.exists_counit_of_projections r a).choose_spec i
    generalize (T.exists_counit_of_projections r a).choose = c at hc ⊢
    generalize (∑ j, ((a j).unit ≫ (α_ _ _ _).hom) ≫ r ◁ biproduct.ι (fun j => T.π j ≫ g j) j)
      = u at hu ⊢
    calc leftZigzag u c ▷ T.π i =
          𝟙 _ ⊗≫ u ▷ (r ≫ T.π i) ⊗≫ r ◁ (c ▷ T.π i) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (u ≫ r ◁ biproduct.π (fun j => T.π j ≫ g j) i) ▷ (r ≫ T.π i) ⊗≫
          (r ≫ T.π i) ◁ (a i).counit ⊗≫ 𝟙 _ := by rw [hc]; bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag (a i).unit (a i).counit ⊗≫ 𝟙 _ := by rw [hu]; bicategory
      _ = _ := by rw [(a i).left_triangle]; bicategory
  right_triangle := by
    classical
    rw [← cancel_mono (λ_ (⨁ fun j => T.π j ≫ g j)).hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    refine biproduct.hom_ext _ _ fun i => ?_
    have hu := sum_comp_whiskerLeft_π r (h := fun j => T.π j ≫ g j)
      (fun j => (a j).unit ≫ (α_ _ _ _).hom) i
    have hc := (T.exists_counit_of_projections r a).choose_spec i
    generalize (T.exists_counit_of_projections r a).choose = c at hc ⊢
    generalize (∑ j, ((a j).unit ≫ (α_ _ _ _).hom) ≫ r ◁ biproduct.ι (fun j => T.π j ≫ g j) j)
      = u at hu ⊢
    calc (rightZigzag u c ≫ (λ_ _).hom) ≫ biproduct.π (fun j => T.π j ≫ g j) i =
          𝟙 _ ⊗≫ (⨁ fun j => T.π j ≫ g j) ◁ u ⊗≫ (c ▷ (⨁ fun j => T.π j ≫ g j) ≫
            𝟙 T.pt ◁ biproduct.π (fun j => T.π j ≫ g j) i) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (⨁ fun j => T.π j ≫ g j) ◁ (u ≫ r ◁ biproduct.π (fun j => T.π j ≫ g j) i) ⊗≫
          (c ▷ T.π i) ▷ g i ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ((⨁ fun j => T.π j ≫ g j) ◁ (a i).unit ≫
            biproduct.π (fun j => T.π j ≫ g j) i ▷ ((r ≫ T.π i) ≫ g i)) ⊗≫
          T.π i ◁ (a i).counit ▷ g i ⊗≫ 𝟙 _ := by rw [hu, hc]; bicategory
      _ = 𝟙 _ ⊗≫ biproduct.π (fun j => T.π j ≫ g j) i ▷ 𝟙 W ⊗≫
          T.π i ◁ rightZigzag (a i).unit (a i).counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [(a i).right_triangle]; bicategory

/-- The unit of the left adjoint of a 1-morphism into a sum, seen by the projections. -/
theorem exists_unit_of_projections (a : ∀ j, g j ⊣ (r ≫ T.π j)) :
    ∃ u : 𝟙 T.pt ⟶ (⨁ fun j => T.π j ≫ g j) ≫ r, ∀ j, u ▷ T.π j =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ T.π j ◁ (a j).unit ≫ (α_ _ _ _).inv ≫
        biproduct.ι (fun j => T.π j ≫ g j) j ▷ (r ≫ T.π j) ≫ (α_ _ _ _).inv :=
  T.exists_whiskerRight _

/-- **The left adjoint of a 1-morphism into a sum**: the biproduct of the left adjoints of its
composites with the projections. -/
def leftAdjunctionOfProjections (a : ∀ j, g j ⊣ (r ≫ T.π j)) :
    (⨁ fun j => T.π j ≫ g j) ⊣ r where
  unit := (T.exists_unit_of_projections r a).choose
  counit := ∑ j, r ◁ biproduct.π (fun j => T.π j ≫ g j) j ≫ (α_ _ _ _).inv ≫ (a j).counit
  left_triangle := by
    classical
    rw [← cancel_epi (λ_ (⨁ fun j => T.π j ≫ g j)).inv, Iso.inv_hom_id_assoc]
    refine biproduct.hom_ext' _ _ fun i => ?_
    have hc := whiskerLeft_ι_comp_sum r (h := fun j => T.π j ≫ g j)
      (fun j => (α_ _ _ _).inv ≫ (a j).counit) i
    have hu := (T.exists_unit_of_projections r a).choose_spec i
    generalize (T.exists_unit_of_projections r a).choose = u at hu ⊢
    generalize (∑ j, r ◁ biproduct.π (fun j => T.π j ≫ g j) j ≫ (α_ _ _ _).inv ≫ (a j).counit)
      = c at hc ⊢
    calc biproduct.ι (fun j => T.π j ≫ g j) i ≫ (λ_ _).inv ≫ leftZigzag u c =
          𝟙 _ ⊗≫ (𝟙 T.pt ◁ biproduct.ι (fun j => T.π j ≫ g j) i ≫
            u ▷ (⨁ fun j => T.π j ≫ g j)) ⊗≫ (⨁ fun j => T.π j ≫ g j) ◁ c ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (u ▷ T.π i) ▷ g i ⊗≫ (⨁ fun j => T.π j ≫ g j) ◁
          (r ◁ biproduct.ι (fun j => T.π j ≫ g j) i ≫ c) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ T.π i ◁ (a i).unit ▷ g i ⊗≫
          (biproduct.ι (fun j => T.π j ≫ g j) i ▷ ((r ≫ T.π i) ≫ g i) ≫
            (⨁ fun j => T.π j ≫ g j) ◁ (a i).counit) ⊗≫ 𝟙 _ := by rw [hu, hc]; bicategory
      _ = 𝟙 _ ⊗≫ T.π i ◁ leftZigzag (a i).unit (a i).counit ⊗≫
          biproduct.ι (fun j => T.π j ≫ g j) i ▷ 𝟙 W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [(a i).left_triangle]; bicategory
  right_triangle := by
    classical
    refine T.eq_of_whiskerRight fun i => ?_
    have hc := whiskerLeft_ι_comp_sum r (h := fun j => T.π j ≫ g j)
      (fun j => (α_ _ _ _).inv ≫ (a j).counit) i
    have hu := (T.exists_unit_of_projections r a).choose_spec i
    generalize (T.exists_unit_of_projections r a).choose = u at hu ⊢
    generalize (∑ j, r ◁ biproduct.π (fun j => T.π j ≫ g j) j ≫ (α_ _ _ _).inv ≫ (a j).counit)
      = c at hc ⊢
    calc rightZigzag u c ▷ T.π i =
          𝟙 _ ⊗≫ r ◁ (u ▷ T.π i) ⊗≫ c ▷ (r ≫ T.π i) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (r ≫ T.π i) ◁ (a i).unit ⊗≫
          (r ◁ biproduct.ι (fun j => T.π j ≫ g j) i ≫ c) ▷ (r ≫ T.π i) ⊗≫ 𝟙 _ := by
        rw [hu]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag (a i).unit (a i).counit ⊗≫ 𝟙 _ := by rw [hc]; bicategory
      _ = _ := by rw [(a i).right_triangle]; bicategory

/-- An inclusion followed by such a biproduct is the member at it. -/
theorem nonempty_incl_comp_iso (g : ∀ j, x j ⟶ W) (i : J) :
    Nonempty (T.incl i ≫ (⨁ fun j => T.π j ≫ g j) ≅ g i) := by
  classical
  have : (precomp W (T.incl i)).Additive :=
    { map_add := fun {_ _ η θ} => IsLocallyAdditive.whiskerLeft_add (T.incl i) η θ }
  let F := fun j => (precomp W (T.incl i)).obj (T.π j ≫ g j)
  have h : ∀ j, j ≠ i → IsZero (F j) := fun j hj =>
    (isZero_comp_of_left (T.orth hj.symm) (g j)).of_iso (α_ _ _ _).symm
  have e : (⨁ F) ≅ F i :=
    { hom := biproduct.π F i
      inv := biproduct.ι F i
      hom_inv_id := biproduct.hom_ext' _ _ fun j => by
        by_cases hj : j = i
        · subst hj
          simp
        · exact (h j hj).eq_of_src _ _
      inv_hom_id := biproduct.ι_π_self F i }
  exact ⟨(precomp W (T.incl i)).mapBiproduct _ ≪≫ e ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (T.unit i) _ ≪≫ λ_ _⟩

/-- **A 1-morphism into a sum whose composites with the projections are equivalences** has an
adjoint on both sides, inverse to each composite on the summand, and the unit has a retraction
as soon as there is a summand. -/
theorem exists_adjoint_of_projections (hp : ∀ j, IsEquivalence (r ≫ T.π j)) :
    ∃ (r' : T.pt ⟶ W) (a : r ⊣ r'), Nonempty (r' ⊣ r) ∧
      (∀ j, Nonempty ((T.incl j ≫ r') ≫ (r ≫ T.π j) ≅ 𝟙 (x j))) ∧
      ∀ _ : J, ∃ ρ : r ≫ r' ⟶ 𝟙 W, a.unit ≫ ρ = 𝟙 _ := by
  classical
  choose g hg using hp
  let E (j : J) : W ≌ x j := Equivalence.mkOfAdjointifyCounit (hg j).1.some (hg j).2.some
  let a (j : J) : (r ≫ T.π j) ⊣ g j :=
    ⟨(E j).unit.hom, (E j).counit.hom, (E j).left_triangle_hom, (E j).right_triangle_hom⟩
  let a' (j : J) : g j ⊣ (r ≫ T.π j) :=
    ⟨(E j).counit.inv, (E j).unit.inv,
      ((rightZigzagIso_inv _ _).symm.trans (congrArg Iso.inv (E j).right_triangle)).trans rfl,
      ((leftZigzagIso_inv _ _).symm.trans (congrArg Iso.inv (E j).left_triangle)).trans rfl⟩
  refine ⟨_, T.rightAdjunctionOfProjections r a, ⟨T.leftAdjunctionOfProjections r a'⟩,
    fun j => ⟨whiskerRightIso (T.nonempty_incl_comp_iso g j).some _ ≪≫ (E j).counit⟩,
    fun i => ⟨r ◁ biproduct.π (fun j => T.π j ≫ g j) i ≫ (α_ _ _ _).inv ≫ (E i).unit.inv, ?_⟩⟩
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (sum_comp_whiskerLeft_π r _ i))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans (E i).unit.hom_inv_id))

end FamilyDirectSum

end CategoryTheory.Bicategory
