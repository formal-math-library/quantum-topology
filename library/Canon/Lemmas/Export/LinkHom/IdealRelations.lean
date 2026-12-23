/-
Relations generated as two-sided ideals, and their change of coefficients.
-/
import Canon.Lemmas.BarNatan.MultiLift
import Canon.Lemmas.BarNatan.MultiLiftLinear

/-!
# Ideals of formal combinations of morphisms under a change of coefficients

An integral combination of morphisms of a category `A` is read as a combination with coefficients
in a commutative ring `R` by `Free.lift ℤ (Free.embedding R A)`.  If relations over `R` contain
the images of the generators of relations over the integers, then they contain the images of all
integral relations, and a functor on a product of categories that kills the integral relations
kills the relations over `R` that these images generate.

## Main results

* `Export.congruence_idealRelLin`, `Export.idealRelLin_add`, `Export.idealRelLin_smul`: a relation
  generated as an ideal is a congruence compatible with the linear structure.
* `Export.idealRelLin_changeCoefficients`: the change of coefficients respects the relations.
* `Export.killsRelLin_comp_of_killsRel`: killing the integral generators is enough.
-/

open CategoryTheory BarNatan

namespace Export

universe w v v' u u'

section Ideal

variable (R : Type w) [CommRing R] {A : Type u} [Category.{v} A]
  (gen : ∀ X Y : Free R A, Set (X ⟶ Y))

/-- The relation generated as an ideal is a congruence. -/
theorem congruence_idealRelLin : Congruence (idealRelLin R gen) where
  equivalence :=
    { refl := fun f => by simp [idealRelLin, zero_mem]
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {X Y Z} f g g' h => by
    simp only [idealRelLin] at h ⊢
    rw [← Preadditive.comp_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => f ≫ y ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨O, O', a, x, b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨O, O', f ≫ a, x, b, hx, by rw [Category.assoc]⟩
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.comp_add]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.comp_neg]
      exact neg_mem hy
  comp_right := fun {X Y Z} f f' g h => by
    simp only [idealRelLin] at h ⊢
    rw [← Preadditive.sub_comp]
    refine AddSubgroup.closure_induction (p := fun y _ => y ≫ g ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨O, O', a, x, b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨O, O', a, x, b ≫ g, hx, by simp only [Category.assoc]⟩
    · rw [Limits.zero_comp]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.add_comp]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.neg_comp]
      exact neg_mem hy

/-- The relation generated as an ideal is compatible with sums. -/
theorem idealRelLin_add ⦃X Y : Free R A⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : idealRelLin R gen f₁ f₂) (hg : idealRelLin R gen g₁ g₂) :
    idealRelLin R gen (f₁ + g₁) (f₂ + g₂) := by
  have := add_mem hf hg
  rwa [sub_add_sub_comm] at this

/-- The relation generated as an ideal is compatible with multiples. -/
theorem idealRelLin_smul (a : R) ⦃X Y : Free R A⦄ (f₁ f₂ : X ⟶ Y)
    (h : idealRelLin R gen f₁ f₂) : idealRelLin R gen (a • f₁) (a • f₂) := by
  simp only [idealRelLin] at h ⊢
  rw [← smul_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => a • y ∈ AddSubgroup.closure _)
    ?_ ?_ ?_ ?_ h
  · rintro y ⟨O, O', c, x, b, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨O, O', a • c, x, b, hx, by rw [Linear.smul_comp]⟩
  · rw [smul_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [smul_add]
    exact add_mem hy hz
  · intro y _ hy
    rw [smul_neg]
    exact neg_mem hy

/-- A generator is related to zero. -/
theorem idealRelLin_of_mem {X Y : Free R A} {x : X ⟶ Y} (hx : x ∈ gen X Y) :
    idealRelLin R gen x 0 := by
  refine AddSubgroup.subset_closure ⟨X, Y, 𝟙 _, x, 𝟙 _, hx, ?_⟩
  rw [sub_zero, Category.comp_id, Category.id_comp]

/-- A change of coefficients that sends generators to generators respects the relations that
these generate. -/
theorem idealRelLin_changeCoefficients (R : Type v) [CommRing R]
    (gen : ∀ X Y : Free R A, Set (X ⟶ Y)) (gen₀ : ∀ X Y : Free ℤ A, Set (X ⟶ Y))
    (h : ∀ (X Y : Free ℤ A) (x : X ⟶ Y), x ∈ gen₀ X Y →
      (Free.lift ℤ (Free.embedding R A)).map x ∈ gen _ _)
    {X Y : Free ℤ A} {f g : X ⟶ Y} (hfg : idealRel gen₀ f g) :
    idealRelLin R gen ((Free.lift ℤ (Free.embedding R A)).map f)
      ((Free.lift ℤ (Free.embedding R A)).map g) := by
  let L := Free.lift ℤ (Free.embedding R A)
  have : L.Additive := Free.lift_additive ℤ (Free.embedding R A)
  change idealRelLin R gen (L.map f) (L.map g)
  simp only [idealRelLin, idealRel] at hfg ⊢
  rw [← L.map_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => L.map y ∈ AddSubgroup.closure _)
    ?_ ?_ ?_ ?_ hfg
  · rintro y ⟨X', Y', a, x, b, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨L.obj X', L.obj Y', L.map a, L.map x, L.map b, h _ _ x hx,
      by rw [L.map_comp, L.map_comp]⟩
  · rw [L.map_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [L.map_add]
    exact add_mem hy hz
  · intro y _ hy
    rw [L.map_neg]
    exact neg_mem hy

end Ideal

section Slots

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (R : Type v) [CommRing R]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)]

omit [Fintype ι] in
/-- At the image of an integral combination the extension over `R` has the value of the
extension over the integers. -/
theorem slotSumLin_changeCoefficients {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear R E]
    (G : (∀ i, C i) ⥤ E) (i₀ : ι) {X Y : ∀ i, C i} (c : ∀ i, X i ⟶ Y i)
    (x : (Free.embedding ℤ (C i₀)).obj (X i₀) ⟶ (Free.embedding ℤ (C i₀)).obj (Y i₀)) :
    slotSumLin R G i₀ c ((Free.lift ℤ (Free.embedding R (C i₀))).map x) = slotSum G i₀ c x := by
  have key : ∀ x : (X i₀ ⟶ Y i₀) →₀ ℤ,
      Finsupp.sum (Finsupp.sum x fun a n => n • (Finsupp.single a (1 : R) : (X i₀ ⟶ Y i₀) →₀ R))
          (fun a r => r • G.map (Function.update c i₀ a : X ⟶ Y)) =
        Finsupp.sum x fun a n => n • G.map (Function.update c i₀ a : X ⟶ Y) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]),
        Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]),
        Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), hx, hy]
    | single a n =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.smul_single, Finsupp.sum_single_index (by simp), zsmul_one,
        Int.cast_smul_eq_zsmul]
  exact key x

variable {E₀ : Type u'} [Category.{v'} E₀] [Preadditive E₀]

omit [Fintype ι] in
/-- An additive functor commutes with the integral extension. -/
theorem slotSum_comp {E : Type*} [Category E] [Preadditive E] (G : (∀ i, C i) ⥤ E₀)
    (Φ : E₀ ⥤ E) [Φ.Additive] (i₀ : ι) {X Y : ∀ i, C i} (c : ∀ i, X i ⟶ Y i)
    (x : (Free.embedding ℤ (C i₀)).obj (X i₀) ⟶ (Free.embedding ℤ (C i₀)).obj (Y i₀)) :
    slotSum (G ⋙ Φ) i₀ c x = Φ.map (slotSum G i₀ c x) := by
  unfold slotSum
  rw [Finsupp.sum, Finsupp.sum, Functor.map_sum]
  exact Finset.sum_congr rfl fun a _ => (Φ.map_zsmul).symm

/-- If a functor on a product kills integral relations, its composite with an additive functor
into an `R`-linear category kills the relations over `R` generated by the images of the integral
generators. -/
theorem killsRelLin_comp_of_killsRel {E : Type*} [Category E] [Preadditive E] [Linear R E]
    (r : ∀ i, HomRel (Free R (C i))) (gen : ∀ i, ∀ X Y : Free R (C i), Set (X ⟶ Y))
    (hr : ∀ i (X Y : Free R (C i)) (f g : X ⟶ Y), r i f g ↔ idealRelLin R (gen i) f g)
    (r₀ : ∀ i, HomRel (Free ℤ (C i))) (gen₀ : ∀ i, ∀ X Y : Free ℤ (C i), Set (X ⟶ Y))
    (hr₀ : ∀ i (X Y : Free ℤ (C i)) (f g : X ⟶ Y), r₀ i f g ↔ idealRel (gen₀ i) f g)
    (G : (∀ i, C i) ⥤ E₀) (hG : KillsRel r₀ G) (Φ : E₀ ⥤ E) [Φ.Additive]
    (hgen : ∀ i (X Y : C i) (x : (Free.embedding R (C i)).obj X ⟶ (Free.embedding R (C i)).obj Y),
      x ∈ gen i _ _ → ∃ y : (Free.embedding ℤ (C i)).obj X ⟶ (Free.embedding ℤ (C i)).obj Y,
        y ∈ gen₀ i _ _ ∧ x = (Free.lift ℤ (Free.embedding R (C i))).map y) :
    KillsRelLin R r (G ⋙ Φ) := by
  refine killsRelLin_of_gen R r gen hr _ fun i₀ X Y c x hx => ?_
  obtain ⟨y, hy, rfl⟩ := hgen i₀ _ _ x hx
  have h0 : r₀ i₀ y 0 := by
    rw [hr₀]
    refine AddSubgroup.subset_closure ⟨_, _, 𝟙 _, y, 𝟙 _, hy, ?_⟩
    rw [sub_zero, Category.comp_id, Category.id_comp]
  have h : slotSum (G ⋙ Φ) i₀ c y = 0 := by
    rw [slotSum_comp G Φ i₀ c y, hG i₀ X Y c y 0 h0]
    exact (congrArg Φ.map Finsupp.sum_zero_index).trans (Φ.map_zero _ _)
  exact (slotSumLin_changeCoefficients R (G ⋙ Φ) i₀ c y).trans h

end Slots

end Export
