/-
Tests of monoidal sets and categories with duals.
-/
import Canon.CategoryTheory.Dagger.Pivotal.Sanity
import Canon.Lemmas.FurtherTheorems.NormalTangle.FreeDiagrams
import Canon.Lemmas.FurtherTheorems.NormalTangle.Plane
import Canon.Lemmas.FurtherTheorems.NormalTangle.Retract
import Canon.FurtherTheorems.NormalTangle.Duals
import Canon.Lemmas.CategoryTheory.PivotalFunctor
import Canon.Lemmas.Pivotal.DaggerTortile

/-!
# Properties and examples of categories with duals

* The braided monoidal categories with duals are the dagger tortile categories.
* Every object is unitarily isomorphic to the dual of its dual, and in a symmetric category the
  balancing is an involution.
* Graded lines with a braiding of order four are a braided category that is not symmetric.  Super
  lines are symmetric, and their balancing is not trivial.
* Diagrams form free categories, and free categories are unique.  Graded lines are not free, and no
  category is free on its unit.
* The words in two letters are the free monoid with involution, and the pairs of natural numbers the
  free commutative one.
-/

namespace FurtherTheorems.CategoryWithDuals

open CategoryTheory MonoidalCategory PivotalCategory PivotalUnit Functor.LaxMonoidal
open DaggerPivotalSanity DaggerPivotalSanity.GL

universe v u

section Tortile

/-- A braided monoidal category with duals is a dagger tortile category. -/
theorem isDaggerTortile_braided (C : CategoryWithDuals.{v, u} 1) :
    let _ := C.braidedCategory one_pos
    IsDaggerTortile C :=
  C.isDaggerTortile one_pos

/-- Every dagger tortile category is a braided monoidal category with duals. -/
def ofIsDaggerTortile (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C] [IsDaggerTortile C] :
    CategoryWithDuals.{v, u} 1 where
  carrier := C
  isDaggerPivotal := inferInstance
  braidedCategory _ := inferInstance
  isUnitary_braiding _ := IsDaggerBraided.isUnitary_braiding
  isUnitary_balancing _ := IsDaggerTortile.isUnitary_braidedTwist
  symmetry hk := absurd hk (by norm_num)

/-- Every dagger pivotal category is a monoidal category with duals. -/
def ofIsDaggerPivotal (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
    [LeftRigidCategory C] [PivotalCategory C] [IsDaggerPivotal C] : CategoryWithDuals.{v, u} 0 where
  carrier := C
  isDaggerPivotal := inferInstance
  braidedCategory hk := absurd hk (lt_irrefl 0)
  isUnitary_braiding hk := absurd hk (lt_irrefl 0)
  isUnitary_balancing hk := absurd hk (lt_irrefl 0)
  symmetry hk := absurd hk (by norm_num)

end Tortile

section Duals

attribute [local instance] PivotalCategory.pairing rightDuals

variable {k : ℕ} (C : CategoryWithDuals.{v, u} k) (X : C)

/-- Adjoints respect the tensor product. -/
theorem dagger_tensorHom {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : (f ⊗ₘ g)† = f† ⊗ₘ g† :=
  IsDaggerMonoidal.dagger_tensorHom f g

/-- Every object is isomorphic to the dual of its dual, by a unitary isomorphism. -/
theorem isUnitary_pivot : IsUnitary (pivot X).hom := by
  have h1 := congrArg (·†) (dagger_evaluation X)
  have h2 : η_ X (ᘁX : C) = η_ (ᘁ(ᘁX) : C) (ᘁX : C) ≫ (pivot X).inv ▷ (ᘁX : C) := rfl
  simp only [DaggerCategory.dagger_dagger, h2, DaggerCategory.dagger_comp,
    IsDaggerMonoidal.dagger_whiskerRight, IsDaggerPivotal.dagger_coevaluation] at h1
  have h3 := pivot_whiskerRight_pe X
  rw [pivotUnit_and_unitScalar.2, Category.comp_id, h1] at h3
  have h4 := PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (ᘁX : C)) h3
  exact .of_hom_dagger_id (by rw [h4, DaggerCategory.dagger_dagger, ← h4, Iso.hom_inv_id])

/-- In a symmetric category the balancing is an involution: two full turns of a strand can be
undone. -/
theorem balancing_comp_balancing (C : CategoryWithDuals.{0, 0} k) (X : C) (hk : 1 < k) :
    let _ := C.braidedCategory (zero_lt_one.trans hk)
    braidedTwist X ≫ braidedTwist X = 𝟙 X := by
  intro _
  have := C.isDaggerTortile (zero_lt_one.trans hk)
  have hR := isRibbon_twistIso C
  have h1 : (twistIso C).hom.app (X ⊗ ᘁX) ≫ ε_ (ᘁX : C) X =
      ε_ (ᘁX : C) X ≫ (twistIso C).hom.app (𝟙_ C) :=
    ((twistIso C).hom.naturality (ε_ (ᘁX : C) X)).symm
  have h2 : (ᘁbraidedTwist X) = (twistIso C).hom.app (ᘁX : C) := by
    refine Eq.trans ?_ (hR.2 X)
    apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := X) (B' := (Xᘁ : C))
    exact (pe_dinat (braidedTwist X)).symm.trans
      (rightAdjointMate_comp_evaluation ((twistIso C).hom.app X)).symm
  rw [hR.1.app_unit, hR.1, ← Category.assoc (β_ _ _).hom, C.symmetry hk, Category.id_comp, ← h2,
    Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc] at h1
  have h3 : braidedTwist X ▷ (ᘁX : C) ≫ braidedTwist X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X =
      ε_ (ᘁX : C) X := (congrArg _ (leftAdjointMate_comp_evaluation _)).symm.trans h1
  refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (ᘁX : C)) ?_
  rw [comp_whiskerRight, Category.assoc, h3, id_whiskerRight, Category.id_comp]

end Duals

section Functors

variable {k : ℕ} {C D : CategoryWithDuals.{v, u} k}

/-- There are free categories with duals: the words of cups and caps in the plane, the diagrams of
crossings, cups and caps in space, and for `k > 1` these diagrams with crossings that are their own
inverses. -/
theorem exists_isFreeOn (k : ℕ) :
    ∃ (C : CategoryWithDuals.{0, 0} k) (P : C), C.IsFreeOn.{0, 0, v, u} P :=
  match k with
  | 0 => ⟨_, _, isFreeOn_plane⟩
  | 1 => ⟨_, _, isFreeOn_space⟩
  | _ + 2 => ⟨_, _, isFreeOn_high (by omega)⟩

/-- Free categories are unique: two of them are equivalent, and the equivalence carries one
generator to the other. -/
theorem IsFreeOn.exists_equivalence {P : C} {Q : D} (hC : C.IsFreeOn.{v, u, v, u} P)
    (hD : D.IsFreeOn.{v, u, v, u} Q) : ∃ (e : C ≌ D) (_ : e.functor.Monoidal),
      C.IsFunctor D e.functor ∧ ∃ i : e.functor.obj P ≅ Q, IsUnitary i.hom := by
  obtain ⟨F, mF, hF, i, hi⟩ := (hC D).1 Q
  obtain ⟨G, mG, hG, j, hj⟩ := (hD C).1 P
  obtain ⟨α, -⟩ := (hC C).2 (𝟭 C) (F ⋙ G) (.id C) (hF.comp hG) (j.symm ≪≫ (G.mapIso i).symm)
    (hj.inv.comp (IsUnitary.inv (e := G.mapIso i) (hG.isUnitary_map hi)))
  obtain ⟨β, -⟩ := (hD D).2 (G ⋙ F) (𝟭 D) (hG.comp hF) (.id D) (F.mapIso j ≪≫ i)
    ((hF.isUnitary_map hj).comp hi)
  exact ⟨.mk F G α β, mF, hF, i, hi⟩

end Functors

noncomputable section Lines

/-- Graded complex lines, with signs that depend on the parameter. -/
abbrev Line (p : Par) : Type := DaggerPivotalSanity.GL p

/-- Graded lines with the braiding `i ^ (a b)` are a braided monoidal category with duals that is
not symmetric. -/
theorem exists_braiding_ne : ∃ (C : CategoryWithDuals.{0, 0} 1) (X : C),
    let _ := C.braidedCategory one_pos
    (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 (X ⊗ X) := by
  have := isDaggerTortile_pI
  refine ⟨ofIsDaggerTortile (Line pI), (⟨1⟩ : Line pI), fun h => ?_⟩
  have h1 : Complex.I ^ ((1 : ℤ) * 1) * Complex.I ^ ((1 : ℤ) * 1) = 1 :=
    congrArg (v (p := pI)) h
  norm_num [Complex.ext_iff] at h1

/-- Super lines, where the braiding of two odd lines has a sign. -/
abbrev superLines (k : ℕ) : CategoryWithDuals.{0, 0} k where
  carrier := Line pSuper
  isDaggerPivotal := not_isDaggerCompactClosed_pSuper.1.toIsDaggerPivotal
  braidedCategory _ := inferInstance
  isUnitary_braiding _ := not_isDaggerCompactClosed_pSuper.1.isUnitary_braiding
  isUnitary_balancing _ := not_isDaggerCompactClosed_pSuper.1.isUnitary_braidedTwist
  symmetry _ X Y := hom_ext (by simp [mul_comm Y.as, ← mul_zpow])

/-- The balancing need not be trivial, even in a symmetric category: on super lines it is the
parity. -/
theorem exists_braidedTwist_ne {k : ℕ} (hk : 0 < k) : ∃ (C : CategoryWithDuals.{0, 0} k) (X : C),
    let _ := C.braidedCategory hk
    braidedTwist X ≠ 𝟙 X := by
  refine ⟨superLines k, (⟨1⟩ : Line pSuper), fun h => ?_⟩
  have h1 : (-1 : ℂ) = 1 := braiding_sq_and_v_braidedTwist_pSuper.2.symm.trans (congrArg v h)
  norm_num at h1

/-- In a symmetric category with duals the balancing need not be trivial: for graded lines with the
braiding `(-1) ^ (a b)` it is `-1` in odd degrees. -/
theorem exists_symmetric_braidedTwist_ne {k : ℕ} (hk : 1 < k) :
    ∃ (C : CategoryWithDuals.{0, 0} k) (X : C),
      let _ := C.braidedCategory (zero_lt_one.trans hk)
      braidedTwist X ≠ 𝟙 X := by
  have h := not_isDaggerCompactClosed_pSuper.1
  refine ⟨{ carrier := Line pSuper
            isDaggerPivotal := h.toIsDaggerPivotal
            braidedCategory := fun _ => inferInstance
            isUnitary_braiding := fun _ => h.isUnitary_braiding
            isUnitary_balancing := fun _ => h.isUnitary_braidedTwist
            symmetry := fun _ X Y => hom_ext ?_ }, (⟨1⟩ : Line pSuper), fun h' => ?_⟩
  · simp [mul_comm X.as, ← mul_zpow]
  · have h1 : (-1 : ℂ) = 1 :=
      braiding_sq_and_v_braidedTwist_pSuper.2.symm.trans (congrArg (v (p := pSuper)) h')
    norm_num at h1

/-- Graded lines, with trivial braiding. -/
abbrev lines (k : ℕ) : CategoryWithDuals.{0, 0} k where
  carrier := Line pOne
  isDaggerPivotal := isDaggerCompactClosed_pOne.toIsDaggerPivotal
  braidedCategory _ := inferInstance
  isUnitary_braiding _ := isDaggerCompactClosed_pOne.isUnitary_braiding
  isUnitary_balancing _ := isDaggerCompactClosed_pOne.isUnitary_braidedTwist
  symmetry _ _ _ := hom_ext (by simp)

variable {k : ℕ}

/-- In a free category the generator has no morphism from the unit. -/
theorem IsFreeOn.isEmpty_hom {C : CategoryWithDuals.{v, u} k} {P : C}
    (h : C.IsFreeOn.{v, u, 0, 0} P) : IsEmpty (𝟙_ C ⟶ P) := by
  obtain ⟨F, _, -, e, -⟩ := (h (lines k)).1 (⟨1⟩ : Line pOne)
  refine ⟨fun f => ?_⟩
  exact absurd (v_eq (p := pOne) (ε F ≫ F.map f ≫ e.hom)) (by decide : (0 : ℤ) ≠ 1)

/-- No category is free on its unit. -/
theorem not_isFreeOn_tensorUnit (C : CategoryWithDuals.{v, u} k) :
    ¬ C.IsFreeOn.{v, u, 0, 0} (𝟙_ C) :=
  fun h => h.isEmpty_hom.false (𝟙 _)

/-- Complex conjugation of graded lines. -/
def conj : Line pOne ⥤ Line pOne where
  obj X := X
  map f := mk' (v_eq f) (star (v f))
  map_id X := hom_ext (by simp)
  map_comp f g := hom_ext (by simp)

instance : conj.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => hom_ext (mul_comm (star (v f)) 1)
      μIso_hom_natural_right := fun _ f => hom_ext (mul_comm (star (v f)) 1)
      associativity := fun _ _ _ => hom_ext (show (1 : ℂ) * (1 * star 1) = 1 * (1 * 1) by simp)
      left_unitality := fun _ => hom_ext (show (1 : ℂ) = 1 * (1 * star 1) by simp)
      right_unitality := fun _ => hom_ext (show (1 : ℂ) = 1 * (1 * star 1) by simp) }

theorem isFunctor_conj (k : ℕ) : (lines k).IsFunctor (lines k) conj := by
  refine ⟨fun f => hom_ext rfl, .id _, fun _ _ => .id _, ?_, fun _ _ _ => hom_ext ?_⟩
  · refine (Functor.isPivotal_iff_evaluation conj).2 fun A => hom_ext ?_
    have h := congrArg v (Functor.whiskerLeft_mapLeftDualIso conj A)
    have h1 : v (ε_ (ᘁA) A) = 1 := by simp
    change v (conj.mapLeftDualIso A).hom * v (ε_ (ᘁA) A) = 1 * (star (v (ε_ (ᘁA) A)) * 1) at h
    rw [h1, mul_one, star_one, mul_one, mul_one] at h
    change v (conj.mapLeftDualIso A).hom * (v (pivot A).hom * v (ε_ (ᘁ(ᘁA)) (ᘁA))) =
      1 * (star (v (pivot A).hom * v (ε_ (ᘁ(ᘁA)) (ᘁA))) * 1)
    rw [h]
    simp
  · change (1 : ℂ) * star (1 ^ _) = 1 ^ _ * 1
    simp

/-- Graded lines are not free, because complex conjugation fixes the generator. -/
theorem not_isFreeOn_lines (k : ℕ) : ¬ (lines k).IsFreeOn.{0, 0, 0, 0} (⟨1⟩ : Line pOne) := by
  intro h
  obtain ⟨α, -⟩ := (h (lines k)).2 (𝟭 _) conj (.id _) (isFunctor_conj k) (Iso.refl _) (.id _)
  have h1 := congrArg v (α.hom.naturality (mk' rfl Complex.I : 𝟙_ (Line pOne) ⟶ 𝟙_ (Line pOne)))
  have h2 := congrArg v (α.hom_inv_id_app (𝟙_ (Line pOne)))
  change Complex.I * v (α.hom.app _) = v (α.hom.app _) * star Complex.I at h1
  change v (α.hom.app _) * v (α.inv.app _) = 1 at h2
  have h3 : v (α.hom.app (𝟙_ (Line pOne))) = 0 := by
    have h4 : star Complex.I = -Complex.I := Complex.conj_I
    rw [h4] at h1
    exact (mul_eq_zero.1 (show (2 * Complex.I) * _ = 0 by linear_combination h1)).resolve_left
      (by simp)
  exact one_ne_zero (h2.symm.trans (by rw [h3, zero_mul]))

end Lines

end FurtherTheorems.CategoryWithDuals

namespace FurtherTheorems.IsFreeStarMonoidOn

universe v

/-- The involution of the words in two letters that reverses a word and exchanges the letters. -/
@[reducible]
def wordStar : StarMul (FreeMonoid Bool) where
  star w := .ofList (w.toList.reverse.map not)
  star_involutive w := FreeMonoid.toList.injective (by simp [Function.comp_def])
  star_mul w w' := FreeMonoid.toList.injective (by simp)

theorem star_of (b : Bool) : wordStar.star (FreeMonoid.of b) = FreeMonoid.of !b := rfl

/-- The words in two letters are the free monoid with involution on one of the letters. -/
theorem words : let _ := wordStar; IsFreeStarMonoidOn.{v} 0 (FreeMonoid.of true) := by
  let _ := wordStar
  refine ⟨fun hk => absurd hk (lt_irrefl 0), fun N _ _ _ y => ?_⟩
  refine ⟨FreeMonoid.lift fun b => bif b then y else star y, ⟨by simp, fun w => ?_⟩, fun F hF =>
    FreeMonoid.hom_eq fun b => ?_⟩
  · induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul b w ih =>
      rw [star_mul, map_mul, ih, map_mul, star_mul, show star (FreeMonoid.of b) = _ from star_of b]
      cases b <;> simp
  · cases b
    · rw [show FreeMonoid.of false = star (FreeMonoid.of true) from rfl, hF.2, hF.1]
      simp [show star (FreeMonoid.of true) = _ from star_of true]
    · simp [hF.1]

/-- The exchange of two natural numbers as an involution. -/
@[reducible]
def pairStar : StarMul (Multiplicative ℕ × Multiplicative ℕ) where
  star := Prod.swap
  star_involutive := Prod.swap_swap
  star_mul a b := by
    rw [mul_comm a b]
    rfl

/-- The pairs of natural numbers are the free commutative monoid with involution. -/
theorem pairs {k : ℕ} (hk : 0 < k) : let _ := pairStar
    IsFreeStarMonoidOn.{v} k (Multiplicative.ofAdd 1, (1 : Multiplicative ℕ)) := by
  let _ := pairStar
  refine ⟨fun _ => mul_comm, fun N _ _ h y => ?_⟩
  let _ : CommMonoid N := { (inferInstance : Monoid N) with mul_comm := h hk }
  have hF : ∀ a b : ℕ, (powersHom N y).coprod (powersHom N (star y))
      (Multiplicative.ofAdd a, Multiplicative.ofAdd b) = y ^ a * star y ^ b := fun a b => by simp
  refine ⟨(powersHom N y).coprod (powersHom N (star y)), ⟨by simp, fun p => ?_⟩,
    fun G hG => ?_⟩
  · refine (hF p.2.toAdd p.1.toAdd).trans ((congrArg star (hF p.1.toAdd p.2.toAdd)).trans ?_).symm
    rw [star_mul, star_pow, star_pow, star_star]
  · have h1 := hG.2 (Multiplicative.ofAdd 1, 1)
    rw [hG.1] at h1
    rw [← G.coprod_unique]
    congr 1
    · exact MonoidHom.ext_mnat (by simp [hG.1])
    · exact MonoidHom.ext_mnat
        (by simpa using (show G (1, Multiplicative.ofAdd 1) = star y from h1))

/-- The natural numbers with the trivial involution are not free: in another monoid with involution
an element need not be fixed. -/
theorem not_nat (k : ℕ) : let _ : StarMul (Multiplicative ℕ) := starMulOfComm
    ¬ IsFreeStarMonoidOn.{0} k (Multiplicative.ofAdd 1 : Multiplicative ℕ) := by
  intro _ h
  let _ := pairStar
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := h.2 (Multiplicative ℕ × Multiplicative ℕ) (fun _ => mul_comm)
    (Multiplicative.ofAdd 1, 1)
  have h3 := h2 (Multiplicative.ofAdd 1)
  rw [show star (Multiplicative.ofAdd 1 : Multiplicative ℕ) = Multiplicative.ofAdd 1 from rfl,
    h1] at h3
  exact absurd h3 (by decide)

/-- Free monoids with involution are unique. -/
theorem exists_mulEquiv {k : ℕ} {M N : Type} [Monoid M] [StarMul M] [Monoid N] [StarMul N] {x : M}
    {y : N} (hx : IsFreeStarMonoidOn.{0} k x) (hy : IsFreeStarMonoidOn.{0} k y) :
    ∃ e : M ≃* N, e x = y ∧ ∀ a, e (star a) = star (e a) := by
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hx.2 N hy.1 y
  obtain ⟨G, ⟨hG, hG'⟩, -⟩ := hy.2 M hx.1 x
  have h1 := (hx.2 M hx.1 x).unique (y₁ := G.comp F) (y₂ := .id M)
    ⟨by simp [hF, hG], by simp [hF', hG']⟩
    ⟨rfl, fun _ => rfl⟩
  have h2 := (hy.2 N hy.1 y).unique (y₁ := F.comp G) (y₂ := .id N)
    ⟨by simp [hF, hG], by simp [hF', hG']⟩
    ⟨rfl, fun _ => rfl⟩
  exact ⟨F.toMulEquiv G h1 h2, hF, hF'⟩

end FurtherTheorems.IsFreeStarMonoidOn
