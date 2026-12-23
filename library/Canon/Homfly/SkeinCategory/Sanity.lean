/-
Tests for the framed HOMFLY-PT skein category.
-/
import Canon.Homfly.SkeinCategory
import Canon.Tangle.FramedRibbon.Sanity
import Canon.TensorCat.QuotientBraided.Sanity
import Canon.Lemmas.FurtherTheory.HomflySkein.BaseChange
import Canon.Lemmas.FurtherTheory.HomflySkein.PointEquivalence
import Canon.Lemmas.FurtherTheory.HomflySkein.Symmetriser
import Canon.Lemmas.Hecke.SkeinSymmetrizer
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Homfly.SkeinCategory.HeckeSurjective
import Canon.Lemmas.Homfly.SkeinCategory.Injective
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Tangle.Ribbon.WritheWeight

/-!
# Tests: the framed HOMFLY-PT skein category

* The skein, framing and circle relations hold between classes of tangles, and their consequences:
  the quadratic relation of a normalised crossing, the value of the negative kink.
* An instance in which nothing collapses: when `v = x`, `z = x⁻¹ - x` and `δ = 1` every tangle
  may be given the value `1`, so no class of a tangle is zero.
* A relation that is not imposed: for those parameters the crossing is not a multiple by another
  scalar of the identity, and different words are different objects.
* Closing one strand of the crossing relation gives `z δ = v⁻¹ - v` on a strand, so with
  Blanchet's parameters the value of the circle is the one of the source, and the parameters of
  Andersen and Ueno give their crossing relation and kink.
* The objects: juxtaposition of words is the tensor product, and the dual of every word is the
  reversed word of opposite signs.
* The braiding, the duals and the twist together: the quantum dimension of a point is `δ`, as is
  `b` of a point followed by `d` of the opposite one, the curl closed by the braiding alone is
  `x⁻¹ v δ`, the coevaluation of no points is the empty tangle, and at the `sl_N` parameters the
  braiding makes the endomorphisms of `n` points the Hecke algebra.
* At Blanchet's parameters the same holds over every field, and `n` points have, for `[n]! ≠ 0`,
  exactly one symmetriser and one antisymmetriser.
* The handedness: for `x = 2`, `v = 1`, `z = 0` the writhe gives a weight under which a kink
  differs from its inverse and a crossing from its inverse.
* The value of a circle is no free choice: for `z = s - s⁻¹` not zero, every value other than
  Blanchet's makes all non-empty rows of points zero objects, and his makes none of them one.
* The source's objects and coefficients: the category is equivalent to the one of all framed point
  sets with the relations applied in embedded cubes, which is defined over every commutative ring,
  and its morphisms are those over a ring with the coefficients extended to the field.
-/

noncomputable section

namespace Homfly.SkeinCategory.Test

open CategoryTheory MonoidalCategory TangleB

universe w

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- The class of the positive crossing of two upward strands. -/
def posX : obj x v z δ [false, false] ⟶ obj x v z δ [false, false] :=
  mk x v z δ (u := [false, false]) (w := [false, false]) (β_ (FT.of [false]) (FT.of [false])).hom

/-- The class of the negative crossing of two upward strands. -/
def negX : obj x v z δ [false, false] ⟶ obj x v z δ [false, false] :=
  mk x v z δ (u := [false, false]) (w := [false, false]) (β_ (FT.of [false]) (FT.of [false])).inv

/-- The two crossings are inverse to each other. -/
theorem posX_negX : posX x v z δ ≫ negX x v z δ = 𝟙 (obj x v z δ [false, false]) :=
  ((skeinTensorIdeal k x v z δ).quotientFunctor.map_comp _ _).symm.trans
    (congrArg _ ((FreeLinear.single_comp_single (k := k) _ _).trans
      (congrArg FreeLinear.single (Iso.hom_inv_id _))))

theorem map_relator_eq_zero {X Y : FreeLinear k FT} {f : X ⟶ Y} (h : SkeinRelator x v z δ f) :
    (skeinTensorIdeal k x v z δ).quotientFunctor.map f = 0 :=
  ((skeinTensorIdeal k x v z δ).quotientFunctor_map_eq_zero_iff f).2 (TensorIdeal.subset_generate _ X Y h)

/-- The crossing relation between the classes of the two crossings of upward strands. -/
theorem mk_crossing :
    (↑x⁻¹ : k) • posX x v z δ - (x : k) • negX x v z δ = z • 𝟙 (obj x v z δ [false, false]) := by
  have h := map_relator_eq_zero x v z δ SkeinRelator.crossing
  rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
    CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

/-- A positive kink is `x v⁻¹` times the strand. -/
theorem twist_strand :
    (twist x v z δ).hom.app (obj x v z δ [false]) =
      ((x : k) * (↑v⁻¹ : k)) • 𝟙 (obj x v z δ [false]) := by
  have h := map_relator_eq_zero x v z δ SkeinRelator.kink
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg (((x : k) * (↑v⁻¹ : k)) • ·)
    ((skeinTensorIdeal k x v z δ).quotientFunctor.map_id (wordObj k [false])))

/-- A negative kink is `x⁻¹ v` times the strand. -/
theorem twist_inv_strand :
    (twist x v z δ).inv.app (obj x v z δ [false]) =
      ((↑x⁻¹ : k) * (v : k)) • 𝟙 (obj x v z δ [false]) := by
  have h : ((x : k) * (↑v⁻¹ : k)) • (twist x v z δ).inv.app (obj x v z δ [false]) =
      𝟙 (obj x v z δ [false]) := by
    have h₁ := (twist x v z δ).inv_hom_id_app (obj x v z δ [false])
    rw [twist_strand] at h₁
    refine Eq.trans ?_ h₁
    erw [Linear.comp_smul, Category.comp_id]
  have e : ((↑x⁻¹ : k) * (v : k)) * ((x : k) * (↑v⁻¹ : k)) = 1 := by
    rw [mul_mul_mul_comm, Units.inv_mul, Units.mul_inv, one_mul]
  have h₂ := congrArg (((↑x⁻¹ : k) * (v : k)) • ·) h
  exact (one_smul k _).symm.trans ((congrArg (· • _) e.symm).trans
    ((smul_smul _ _ _).symm.trans h₂))

/-- A split trivial circle has the value `δ`. -/
theorem mk_circle : mk x v z δ Homfly.circle = δ • 𝟙 (obj x v z δ []) := by
  have h := map_relator_eq_zero x v z δ SkeinRelator.circle
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

/-- The normalised crossing satisfies the Hecke relation `g² = z g + 1`. -/
theorem crossing_quadratic :
    ((↑x⁻¹ : k) • posX x v z δ) ≫ ((↑x⁻¹ : k) • posX x v z δ) =
      z • ((↑x⁻¹ : k) • posX x v z δ) + 𝟙 (obj x v z δ [false, false]) := by
  have h : (↑x⁻¹ : k) • posX x v z δ =
      z • 𝟙 (obj x v z δ [false, false]) + (x : k) • negX x v z δ :=
    eq_add_of_sub_eq (mk_crossing x v z δ)
  calc ((↑x⁻¹ : k) • posX x v z δ) ≫ ((↑x⁻¹ : k) • posX x v z δ)
      = ((↑x⁻¹ : k) • posX x v z δ) ≫
          (z • 𝟙 (obj x v z δ [false, false]) + (x : k) • negX x v z δ) := congrArg _ h
    _ = _ := by
        rw [Preadditive.comp_add, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
          Linear.comp_smul, smul_smul (↑x⁻¹ : k), Units.inv_mul, one_smul, posX_negX]

/-- The twist is a ribbon structure, so downward strands have the same kinks. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist x v z δ) :=
  TensorIdeal.Quotient.isRibbon_natIsoId _ _
    (FreeLinear.isRibbon_twist TangleB.FramedRibbonSanity.isRibbon_twist)

/-- The objects are the sign words. -/
theorem obj_injective : Function.Injective (obj x v z δ : List Bool → _) :=
  fun _ _ h => congrArg (fun X => (CategoryTheory.Quotient.as X).obj) h

/-- The sum of the coefficients of a combination of tangles. -/
def total (X Y : FreeLinear k FT) : (X ⟶ Y) →ₗ[k] k :=
  Finsupp.linearCombination k fun _ => (1 : k)

theorem total_single {X Y : FreeLinear k FT} (f : X.obj ⟶ Y.obj) :
    total X Y (FreeLinear.single f) = 1 :=
  (Finsupp.linearCombination_single k 1 f).trans (mul_one 1)

theorem total_comp {X Y Z : FreeLinear k FT} (f : X ⟶ Y) (g : Y ⟶ Z) :
    total X Z (f ≫ g) = total X Y f * total Y Z g := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | hsingle g => simp [total_single]
    | _ => simp_all [mul_add, mul_left_comm]
  | _ => simp_all [add_mul, mul_assoc]

theorem total_whiskerRight {X Y : FreeLinear k FT} (f : X ⟶ Y) (Z : FreeLinear k FT) :
    total (X ⊗ Z) (Y ⊗ Z) (f ▷ Z) = total X Y f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f => rw [FreeLinear.single_whiskerRight, total_single, total_single]
  | _ => simp_all

theorem total_whiskerLeft (Z : FreeLinear k FT) {X Y : FreeLinear k FT} (f : X ⟶ Y) :
    total (Z ⊗ X) (Z ⊗ Y) (Z ◁ f) = total X Y f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f => rw [FreeLinear.whiskerLeft_single, total_single, total_single]
  | _ => simp_all

/-- The combinations of total zero form a tensor ideal. -/
def totalIdeal : TensorIdeal k (FreeLinear k FT) where
  hom X Y := LinearMap.ker (total X Y)
  comp_mem {X Y Z α} hα β γ := by
    simp only [LinearMap.mem_ker] at hα ⊢
    simp [total_comp, hα]
  tensor_mem {X Y Z T α} hα β := by
    simp only [LinearMap.mem_ker] at hα ⊢
    simp [MonoidalCategory.tensorHom_def, total_comp, total_whiskerLeft, total_whiskerRight, hα]

/-- For `v = x`, `z = x⁻¹ - x`, `δ = 1` all relators have total zero. -/
theorem relator_total {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (h : SkeinRelator x x ((↑x⁻¹ : k) - x) 1 f) : total X Y f = 0 := by
  cases h <;>
    simp [total_single, ← FreeLinear.single_id]

/-- For those parameters the class of a combination of non-zero total is not zero. -/
theorem map_ne_zero {X Y : FreeLinear k FT} (f : X ⟶ Y) (h : total X Y f ≠ 0) :
    (skeinTensorIdeal k x x ((↑x⁻¹ : k) - x) 1).quotientFunctor.map f ≠ 0 := fun e =>
  h (TensorIdeal.generate_le (I := totalIdeal) (fun _ _ _ hg => relator_total x hg) X Y
    (((skeinTensorIdeal k x x ((↑x⁻¹ : k) - x) 1).quotientFunctor_map_eq_zero_iff f).1 e))

/-- For those parameters no class of a tangle is zero: the category does not collapse. -/
theorem mk_ne_zero {u w : List Bool} (T : FT.of u ⟶ FT.of w) :
    mk x x ((↑x⁻¹ : k) - x) 1 T ≠ 0 :=
  map_ne_zero x _ (by rw [total_single]; exact one_ne_zero)

/-- The crossing is not imposed to be `2` times the identity. -/
theorem crossing_ne_two_smul :
    posX (1 : ℚˣ) 1 ((↑(1 : ℚˣ)⁻¹ : ℚ) - (1 : ℚˣ)) 1 ≠
      (2 : ℚ) • 𝟙 (obj (1 : ℚˣ) 1 ((↑(1 : ℚˣ)⁻¹ : ℚ) - (1 : ℚˣ)) 1 [false, false]) := by
  intro e
  refine map_ne_zero (1 : ℚˣ)
    ((FreeLinear.single (X := wordObj ℚ [false, false]) (Y := wordObj ℚ [false, false])
        (β_ (FT.of [false]) (FT.of [false])).hom) -
      (2 : ℚ) • 𝟙 (wordObj ℚ [false, false])) ?_ ?_
  · rw [map_sub, map_smul, ← FreeLinear.single_id, total_single, total_single]
    norm_num
  · rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
    exact sub_eq_zero.2 e

/-- With `x = v = 2` and `z = -3 / 2` the circle has the value `1`, which is not `-1`. -/
theorem circle_ne_neg_one :
    mk (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 2 two_ne_zero)
        ((↑(Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚ) - (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ)) 1
        Homfly.circle ≠
      (-1 : ℚ) • 𝟙 (obj (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 2 two_ne_zero)
        ((↑(Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚ) - (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ)) 1
        []) := by
  intro e
  refine map_ne_zero (Units.mk0 (2 : ℚ) two_ne_zero)
    ((FreeLinear.single (X := wordObj ℚ []) (Y := wordObj ℚ []) Homfly.circle) -
      (-1 : ℚ) • 𝟙 (wordObj ℚ [])) ?_ ?_
  · rw [map_sub, map_smul, ← FreeLinear.single_id, total_single, total_single]
    norm_num
  · rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id]
    exact sub_eq_zero.2 e

/-- The braiding of two words is the class of their braiding as framed tangles. -/
theorem braiding_mk (u w : List Bool) :
    (β_ (obj x v z δ u) (obj x v z δ w)).hom =
        mk x v z δ (u := u ++ w) (w := w ++ u) (β_ (FT.of u) (FT.of w)).hom ∧
      (β_ (obj x v z δ [false]) (obj x v z δ [false])).hom = posX x v z δ :=
  ⟨rfl, rfl⟩

/-- The dual of one point is the point of the opposite sign, and the duality maps are the classes
of the cup and of the cap of framed tangles. -/
theorem dual_strand :
    ((obj x v z δ [false])ᘁ : SkeinCategory k x v z δ) = obj x v z δ [true] ∧
      (η_ (obj x v z δ [false]) ((obj x v z δ [false])ᘁ)) =
        (skeinTensorIdeal k x v z δ).quotientFunctor.map
          (η_ (wordObj k [false]) ((wordObj k [false])ᘁ)) ∧
      η_ (wordObj k [false]) ((wordObj k [false])ᘁ) =
        FreeLinear.single (η_ (FT.of [false]) ((FT.of [false])ᘁ)) :=
  ⟨rfl, rfl, rfl⟩

/-- The dual of a word reverses it and flips the signs. -/
theorem dual_word :
    ((obj x v z δ [false, true, true])ᘁ : SkeinCategory k x v z δ) =
      obj x v z δ [false, false, true] :=
  rfl

/-- The inverse twist of an upward strand is the negative curl on its right. -/
theorem twist_inv_eq_rightPartialTrace :
    FT.twist.inv.app (FT.of [false]) =
      @Pivotal.rightPartialTrace FT _ _ (FT.of [false]) (FT.of [true]) (FT.strandPairing false)
        (FT.strandPairing' false) _ _ (β_ (FT.of [false]) (FT.of [false])).inv := by
  have hb : FT.classFunctor.map (β_ (RibbonCat.ofList [false]) (RibbonCat.ofList [false])).inv =
      (β_ (FT.of [false]) (FT.of [false])).inv := by
    refine (IsIso.eq_inv_of_hom_inv_id (f := (β_ (FT.of [false]) (FT.of [false])).hom) ?_).trans
      (IsIso.Iso.inv_hom _)
    exact (congrArg (· ≫ _) (FT.classFunctor_map_braiding_hom [false] [false]).symm).trans
      ((FT.classFunctor.map_comp _ _).symm.trans
        ((congrArg FT.classFunctor.map (Iso.hom_inv_id _)).trans (FT.classFunctor.map_id _)))
  have h : FT.twist.inv.app (FT.of [false]) =
      FT.classFunctor.map (RibbonCat.twistPt false).inv := by
    have e : FT.twist.hom.app (FT.of [false]) =
        FT.classFunctor.map (RibbonCat.twistPt false).hom :=
      (FT.twistHom_singleton false).trans (FT.classFunctor_map_twistPt false).symm
    refine (IsIso.eq_inv_of_hom_inv_id (f := FT.twist.hom.app (FT.of [false]))
      (g := FT.twist.inv.app (FT.of [false])) (FT.twist.hom_inv_id_app _)).trans
      (IsIso.eq_inv_of_hom_inv_id ?_).symm
    exact (congrArg (· ≫ _) e).trans ((FT.classFunctor.map_comp _ _).symm.trans
      ((congrArg FT.classFunctor.map (Iso.hom_inv_id _)).trans (FT.classFunctor.map_id _)))
  rw [h, show (RibbonCat.twistPt false).inv = RibbonCat.curlR false false from rfl,
    RibbonCat.curlR_false]
  let _ := RibbonCat.pairing false
  let _ := RibbonCat.pairing' false
  unfold Pivotal.rightPartialTrace
  simp only [Functor.map_comp]
  erw [FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_whiskerRight,
    FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_cup, FT.classFunctor_map_cap', hb]
  rfl

/-- Closing the second strand of the crossing relation: on a strand `z δ` is `v⁻¹ - v`, as the
source notes for the value of the circle beside a non-empty link. -/
theorem closed_crossing :
    (z * δ) • 𝟙 (obj x v z δ [false]) = ((↑v⁻¹ : k) - v) • 𝟙 (obj x v z δ [false]) := by
  let F := tangleFunctor x v z δ
  let q1 : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  let q2 : ExactPairing (FT.of [true]) (FT.of [false]) := FT.strandPairing' false
  let p1 : ExactPairing (F.obj (FT.of [false])) (F.obj (FT.of [true])) :=
    Functor.Monoidal.mapExactPairing F (FT.of [false]) (FT.of [true])
  let p2 : ExactPairing (F.obj (FT.of [true])) (F.obj (FT.of [false])) :=
    Functor.Monoidal.mapExactPairing F (FT.of [true]) (FT.of [false])
  have T : ∀ h : FT.of [false] ⊗ FT.of [false] ⟶ FT.of [false] ⊗ FT.of [false],
      Pivotal.rightPartialTrace (F.obj (FT.of [false])) (F.obj (FT.of [true]))
        (Functor.LaxMonoidal.μ F _ _ ≫ F.map h ≫ Functor.OplaxMonoidal.δ F _ _) =
      F.map (Pivotal.rightPartialTrace (FT.of [false]) (FT.of [true]) h) :=
    fun h => (Functor.Monoidal.map_rightPartialTrace F (FT.of [false]) (FT.of [true]) h).symm
  have hp := T (β_ (FT.of [false]) (FT.of [false])).hom
  have hn := T (β_ (FT.of [false]) (FT.of [false])).inv
  rw [← twist_eq_rightPartialTrace] at hp
  rw [← twist_inv_eq_rightPartialTrace] at hn
  have hi := T (𝟙 _)
  rw [Pivotal.rightPartialTrace_id] at hi
  have key := congrArg (fun g => Pivotal.rightPartialTrace (F.obj (FT.of [false]))
    (F.obj (FT.of [true])) (Functor.LaxMonoidal.μ F _ _ ≫ g ≫ Functor.OplaxMonoidal.δ F _ _))
    (map_crossing x v z δ)
  simp only [sub_eq_add_neg, ← neg_smul, Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_smul, Linear.smul_comp, Pivotal.rightPartialTrace_add,
    Pivotal.rightPartialTrace_smul, ← CategoryTheory.Functor.map_id] at key
  rw [hp, hn, hi] at key
  have hk : F.map (FT.twist.hom.app (FT.of [false])) = ((x : k) * (↑v⁻¹ : k)) • 𝟙 _ :=
    map_kink x v z δ
  have hk' : F.map (FT.twist.inv.app (FT.of [false])) = ((↑x⁻¹ : k) * (v : k)) • 𝟙 _ :=
    twist_inv_strand x v z δ
  have hc : F.map (Pivotal.rightTrace (FT.of [false]) (FT.of [true]) (𝟙 (FT.of [false]))) =
      δ • 𝟙 (F.obj (𝟙_ FT)) := by
    refine Eq.trans (congrArg F.map ?_) (map_circle x v z δ)
    unfold Pivotal.rightTrace
    rw [id_whiskerRight, Category.id_comp]
    rfl
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerLeft, hc, hk, hk'] at key
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Linear.smul_comp, Category.id_comp, Functor.Monoidal.δ_μ, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, smul_smul, ← add_smul] at key
  have e : (↑x⁻¹ : k) * ((x : k) * (↑v⁻¹ : k)) + -(x : k) * ((↑x⁻¹ : k) * (v : k)) =
      (↑v⁻¹ : k) - v := by
    rw [← mul_assoc, Units.inv_mul, one_mul, neg_mul, ← mul_assoc, Units.mul_inv, one_mul,
      sub_eq_add_neg]
  rw [e] at key
  exact key.symm

/-- Blanchet's parameters `a`, `v`, `s`: the three relations, with `(v⁻¹ - v)/(s - s⁻¹)` for the
circle, which is then the value that closing a crossing forces. -/
theorem blanchet_parameters (a v s : kˣ) (hs : (s : k) - (↑s⁻¹ : k) ≠ 0) :
    let z : k := (s : k) - (↑s⁻¹ : k)
    let δ : k := ((↑v⁻¹ : k) - v) / z
    (↑a⁻¹ : k) • posX a v z δ - (a : k) • negX a v z δ = z • 𝟙 (obj a v z δ [false, false]) ∧
      (twist a v z δ).hom.app (obj a v z δ [false]) =
        ((a : k) * (↑v⁻¹ : k)) • 𝟙 (obj a v z δ [false]) ∧
      (twist a v z δ).inv.app (obj a v z δ [false]) =
        ((↑a⁻¹ : k) * (v : k)) • 𝟙 (obj a v z δ [false]) ∧
      mk a v z δ Homfly.circle = (((↑v⁻¹ : k) - v) / z) • 𝟙 (obj a v z δ []) ∧
      z * δ = (↑v⁻¹ : k) - v :=
  ⟨mk_crossing _ _ _ _, twist_strand _ _ _ _, twist_inv_strand _ _ _ _, mk_circle _ _ _ _,
    mul_div_cancel₀ _ hs⟩

/-- The parameters of Andersen and Ueno, `q^{1/2N} = t` and `q^{1/2} = t^N`, for `N ≥ 1`: the
crossing relation `t L₊ - t⁻¹ L₋` and the kink `t^{N²-1}`. -/
theorem andersenUeno_parameters (N : ℕ) (t : kˣ) (δ : k) :
    let s : kˣ := t ^ N
    let z : k := (s : k) - (↑s⁻¹ : k)
    (t : k) • posX t⁻¹ (s ^ N)⁻¹ z δ - (↑t⁻¹ : k) • negX t⁻¹ (s ^ N)⁻¹ z δ =
        z • 𝟙 (obj t⁻¹ (s ^ N)⁻¹ z δ [false, false]) ∧
      (twist t⁻¹ (s ^ N)⁻¹ z δ).hom.app (obj t⁻¹ (s ^ N)⁻¹ z δ [false]) =
        ((t ^ ((N : ℤ) ^ 2 - 1) : kˣ) : k) • 𝟙 (obj t⁻¹ (s ^ N)⁻¹ z δ [false]) := by
  intro s z
  refine ⟨?_, ?_⟩
  · simpa using mk_crossing t⁻¹ (s ^ N)⁻¹ z δ
  · refine (twist_strand _ _ _ _).trans (congrArg (· • 𝟙 _) ?_)
    rw [inv_inv, ← Units.val_mul]
    refine congrArg Units.val ?_
    change t⁻¹ * (t ^ N) ^ N = _
    rw [← pow_mul, ← zpow_neg_one, ← zpow_natCast, ← zpow_add]
    congr 1
    push_cast
    ring

/-- The empty word is the unit and juxtaposition of words is the tensor product. -/
theorem obj_append (u w : List Bool) :
    obj x v z δ [] = 𝟙_ (SkeinCategory k x v z δ) ∧
      obj x v z δ (u ++ w) = obj x v z δ u ⊗ obj x v z δ w :=
  ⟨rfl, rfl⟩

/-- The dual of every word is the reversed word of opposite signs, and negating the signs alone
gives a different object. -/
theorem dual_reverse (u : List Bool) :
    ((obj x v z δ u)ᘁ : SkeinCategory k x v z δ) = obj x v z δ (u.reverse.map not) ∧
      ((obj x v z δ [false, true, true])ᘁ : SkeinCategory k x v z δ) ≠
        obj x v z δ ([false, true, true].map not) :=
  ⟨congrArg (fun a : FT => (skeinTensorIdeal k x v z δ).quotientFunctor.obj ⟨a⟩)
    (FramedRibbonSanity.rightDual_eq u), fun h => absurd ((dual_word x v z δ).symm.trans h)
    fun e => absurd (obj_injective x v z δ e) (by decide)⟩

/-- For `x = 2`, `v = 1`, `z = 0` and a suitable value of the circle the kink is not the identity
and the two crossings differ: the category tells the positive turns from the negative ones. -/
theorem exists_handed :
    ∃ δ : ℚ, (twist (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 δ).hom.app
        (obj (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 δ [false]) ≠
          (twist (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 δ).inv.app
            (obj (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 δ [false]) ∧
      posX (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 δ ≠ negX (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 δ := by
  obtain ⟨ψ, hid, hcomp, hR, hL, htw, hbr⟩ := FT.exists_writheWeight
  have hinv : ∀ {a b : FT} (e : a ≅ b), ψ e.hom = 2 → ψ e.inv = 1 / 2 := by
    intro a b e he
    have h := hcomp e.hom e.inv
    rw [Iso.hom_inv_id, hid, he] at h
    linarith
  let W (X Y : FreeLinear ℚ FT) : (X ⟶ Y) →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ fun f : X.obj ⟶ Y.obj => ψ f
  have hW : ∀ {X Y : FreeLinear ℚ FT} (f : X.obj ⟶ Y.obj), W X Y (FreeLinear.single f) = ψ f :=
    fun f => (Finsupp.linearCombination_single ℚ 1 f).trans (one_mul _)
  have hWcomp : ∀ {X Y Z : FreeLinear ℚ FT} (f : X ⟶ Y) (g : Y ⟶ Z),
      W X Z (f ≫ g) = W X Y f * W Y Z g := by
    intro X Y Z f g
    induction f using FreeLinear.hom_induction with
    | hsingle f =>
      induction g using FreeLinear.hom_induction with
      | hsingle g => simp [hW, hcomp]
      | _ => simp_all [mul_add, mul_left_comm]
    | _ => simp_all [add_mul, mul_assoc]
  have hWR : ∀ {X Y : FreeLinear ℚ FT} (f : X ⟶ Y) (Z : FreeLinear ℚ FT),
      W X Y f = 0 → W (X ⊗ Z) (Y ⊗ Z) (f ▷ Z) = 0 := by
    intro X Y f Z hf
    obtain ⟨s, hs⟩ := hR X.obj Y.obj Z.obj
    have h : W (X ⊗ Z) (Y ⊗ Z) (f ▷ Z) = s * W X Y f := by
      clear hf
      induction f using FreeLinear.hom_induction with
      | hsingle f => rw [FreeLinear.single_whiskerRight, hW, hW]; exact hs f
      | _ => simp_all [mul_add, mul_left_comm]
    rw [h, hf, mul_zero]
  have hWL : ∀ (Z : FreeLinear ℚ FT) {X Y : FreeLinear ℚ FT} (f : X ⟶ Y),
      W X Y f = 0 → W (Z ⊗ X) (Z ⊗ Y) (Z ◁ f) = 0 := by
    intro Z X Y f hf
    obtain ⟨s, hs⟩ := hL Z.obj X.obj Y.obj
    have h : W (Z ⊗ X) (Z ⊗ Y) (Z ◁ f) = s * W X Y f := by
      clear hf
      induction f using FreeLinear.hom_induction with
      | hsingle f => rw [FreeLinear.whiskerLeft_single, hW, hW]; exact hs f
      | _ => simp_all [mul_add, mul_left_comm]
    rw [h, hf, mul_zero]
  let J : TensorIdeal ℚ (FreeLinear ℚ FT) :=
    { hom := fun X Y => LinearMap.ker (W X Y)
      comp_mem := fun {X Y Z α} hα β γ => by
        simp only [LinearMap.mem_ker] at hα ⊢
        simp [hWcomp, hα]
      tensor_mem := fun {X Y Z T α} hα β => by
        simp only [LinearMap.mem_ker] at hα ⊢
        simp [MonoidalCategory.tensorHom_def, hWcomp, hWR α _ hα, hWL _ α hα] }
  refine ⟨ψ Homfly.circle, ?_⟩
  have hrel : ∀ (A B : FreeLinear ℚ FT) (g : A ⟶ B),
      SkeinRelator (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 (ψ Homfly.circle) g → W A B g = 0 := by
    intro A B g hg
    cases hg
    · simp [hW, hbr, hinv _ hbr, ← FreeLinear.single_id]
    · simp [hW, htw, ← FreeLinear.single_id, hid]
    · simp [hW, ← FreeLinear.single_id, hid]
  have hne : ∀ {X Y : FreeLinear ℚ FT} (f g : X ⟶ Y), W X Y f ≠ W X Y g →
      (skeinTensorIdeal ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
          (ψ Homfly.circle)).quotientFunctor.map f ≠
        (skeinTensorIdeal ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
          (ψ Homfly.circle)).quotientFunctor.map g := by
    intro X Y f g h e
    have e' : (skeinTensorIdeal ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
        (ψ Homfly.circle)).quotientFunctor.map (f - g) = 0 := by
      rw [Functor.map_sub, e, sub_self]
    have h0 : W X Y (f - g) = 0 :=
      TensorIdeal.generate_le (I := J) (fun A B g hg => hrel A B g hg) X Y
        (((skeinTensorIdeal ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
          (ψ Homfly.circle)).quotientFunctor_map_eq_zero_iff _).1 e')
    rw [map_sub, sub_eq_zero] at h0
    exact h h0
  refine ⟨hne (FreeLinear.single (X := wordObj ℚ [false]) (Y := wordObj ℚ [false])
      (FT.twist.hom.app (FT.of [false])))
    (FreeLinear.single (FT.twist.inv.app (FT.of [false]))) ?_,
    hne (FreeLinear.single (X := wordObj ℚ [false, false]) (Y := wordObj ℚ [false, false])
      (β_ (FT.of [false]) (FT.of [false])).hom)
    (FreeLinear.single (β_ (FT.of [false]) (FT.of [false])).inv) ?_⟩
  · rw [hW, hW, htw, show ψ (FT.twist.inv.app (FT.of [false])) = 1 / 2 from
      hinv (FT.twist.app (FT.of [false])) htw]
    norm_num
  · rw [hW, hW, hbr, hinv _ hbr]
    norm_num

/-- Property. The crossing relation holds for the braiding of a point with itself and its inverse,
both taken from the braided structure. -/
theorem braiding_crossing :
    (↑x⁻¹ : k) • (β_ (obj x v z δ [false]) (obj x v z δ [false])).hom -
        (x : k) • (β_ (obj x v z δ [false]) (obj x v z δ [false])).inv =
      z • 𝟙 (obj x v z δ [false] ⊗ obj x v z δ [false]) :=
  crossing_point x v z δ

/-- The class of tangles preserves twists. -/
theorem preservesTwist_tangleFunctor :
    TensorCat.PreservesTwist (tangleFunctor x v z δ) FT.twist (twist x v z δ) :=
  fun _ => rfl

/-- The quantum dimension of a point is the value of a circle. -/
theorem ribbonDim_strand :
    TensorCat.ribbonDim (twist x v z δ) (obj x v z δ [false]) =
      δ • 𝟙 (𝟙_ (SkeinCategory k x v z δ)) := by
  refine (TensorCat.ribbonDim_map (tangleFunctor x v z δ)
    (preservesTwist_tangleFunctor x v z δ) (FT.of [false])).trans ?_
  rw [← circle_eq_ribbonDim, map_circle]
  erw [Category.comp_id, Category.id_comp]
  rfl

/-- `b` of a point followed by `d` of the opposite point is the circle. -/
theorem closure_strand :
    ((η_ (obj x v z δ [false]) ((obj x v z δ [false])ᘁ)) :
        𝟙_ (SkeinCategory k x v z δ) ⟶ obj x v z δ [false] ⊗ obj x v z δ [true]) ≫
      ((ε_ (obj x v z δ [true]) ((obj x v z δ [true])ᘁ)) :
        obj x v z δ [false] ⊗ obj x v z δ [true] ⟶ 𝟙_ (SkeinCategory k x v z δ)) =
      δ • 𝟙 (𝟙_ (SkeinCategory k x v z δ)) := by
  have h1 : η_ (FT.of [false]) ((FT.of [false])ᘁ) =
      ((FT.strandPairing false).coevaluation' : 𝟙_ FT ⟶ FT.of [false] ⊗ FT.of [true]) :=
    FramedRibbonSanity.coevaluation_singleton false
  have h2 : ε_ (FT.of [true]) ((FT.of [true])ᘁ) =
      ((FT.strandPairing' false).evaluation' : FT.of [false] ⊗ FT.of [true] ⟶ 𝟙_ FT) :=
    FramedRibbonSanity.evaluation_singleton true
  refine Eq.trans ?_ (map_circle x v z δ)
  change (tangleFunctor x v z δ).map (η_ (FT.of [false]) ((FT.of [false])ᘁ)) ≫
    (tangleFunctor x v z δ).map (ε_ (FT.of [true]) ((FT.of [true])ᘁ)) = _
  rw [h1, h2]
  exact ((tangleFunctor x v z δ).map_comp _ _).symm

/-- Value. A strand closed through its crossing with the dual strand, with no turn of the framing,
is `x⁻¹ v` times a circle: the braiding crosses positively with respect to the twist. -/
theorem braiding_closure_strand :
    η_ (obj x v z δ [false]) ((obj x v z δ [false])ᘁ) ≫
        (β_ (obj x v z δ [false]) ((obj x v z δ [false])ᘁ)).hom ≫
          ε_ (obj x v z δ [false]) ((obj x v z δ [false])ᘁ) =
      ((↑x⁻¹ : k) * (v : k) * δ) • 𝟙 (𝟙_ (SkeinCategory k x v z δ)) := by
  have h := ribbonDim_strand x v z δ
  rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_of_exactPairing _ _ ((obj x v z δ [false])ᘁ),
    Category.id_comp, twist_strand] at h
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul] at h
  have h' := congrArg (((↑x⁻¹ : k) * (v : k)) • ·) h
  simp only [smul_smul] at h'
  rw [show (↑x⁻¹ : k) * (v : k) * ((x : k) * (↑v⁻¹ : k)) = 1 by
    rw [mul_mul_mul_comm, Units.inv_mul, Units.mul_inv, one_mul]] at h'
  simpa [mul_assoc] using h'

/-- Property. At the `sl_N` parameters the endomorphisms of `n` points are the Hecke algebra, the
generator `T i` being `t` times the braiding of the neighbours. -/
theorem heckeAlgebra_equiv (N : ℕ) (hN : N ≠ 0) (t : ℂˣ) (n : ℕ) :
    let s : ℂˣ := t ^ N
    let z : ℂ := (s : ℂ) - (↑s⁻¹ : ℂ)
    let δ : ℂ := ∑ i ∈ Finset.range N, ((s ^ ((N : ℤ) - 1 - 2 * i) : ℂˣ) : ℂ)
    ∃ φ : HeckeAlgebraB ℂ z 1 n ≃ₐ[ℂ]
        End (BraidRep.tensorPow (obj t⁻¹ (s ^ N)⁻¹ z δ [false]) n),
      ∀ i : Fin (n - 1), φ (HeckeAlgebraB.T z 1 i) =
        (t : ℂ) • End.of (BraidRep.rep (obj t⁻¹ (s ^ N)⁻¹ z δ [false]) n
          (Braid.BraidGroup.σ i)).hom := by
  intro s z δ
  refine ⟨AlgEquiv.ofBijective _ ⟨heckeEnd_injective hN t (z := z) (δ := δ) rfl rfl n,
    heckeEnd_surjective _ _ _ _ n⟩, fun i => ?_⟩
  refine (heckeEnd_T t⁻¹ z _ _ n i).trans ?_
  rw [inv_inv]

/-- Property. At the source's parameters the endomorphisms of `n` points are the Hecke algebra,
over every field: the generator `T i` is `a⁻¹` times the braiding of the neighbours. -/
theorem heckeAlgebra_equiv_blanchet {F : Type} [Field F] (a v s : Fˣ) (z δ : F)
    (hz : z = (s : F) - (↑s⁻¹ : F)) (hz0 : z ≠ 0) (hδ : δ = ((↑v⁻¹ : F) - v) / z) (n : ℕ) :
    ∃ φ : HeckeAlgebraB F z 1 n ≃ₐ[F] End (BraidRep.tensorPow (obj a v z δ [false]) n),
      ∀ i : Fin (n - 1), φ (HeckeAlgebraB.T z 1 i) =
        (↑a⁻¹ : F) • End.of (BraidRep.rep (obj a v z δ [false]) n (Braid.BraidGroup.σ i)).hom :=
  have h : z * δ = (↑v⁻¹ : F) - v := by rw [hδ, mul_div_cancel₀ _ hz0]
  ⟨FurtherTheory.HomflySkein.heckeEquiv a v s hz hz0 h n,
    FurtherTheory.HomflySkein.heckeEquiv_T a v s hz hz0 h n⟩

open Garside.Perm in
/-- Property. At the source's parameters, for `[n]! ≠ 0`, there is exactly one non-zero idempotent
endomorphism `f` of `n` points on which every crossing is `a s` from either side. The number
`-s⁻¹` gives the same skein relation, so the same holds with `-a s⁻¹`. -/
theorem existsUnique_symmetriser {F : Type} [Field F] (a v s : Fˣ) (z δ : F)
    (hz : z = (s : F) - (↑s⁻¹ : F)) (hz0 : z ≠ 0) (hδ : δ = ((↑v⁻¹ : F) - v) / z) (m : ℕ)
    (hn : QuantumGroup.qFactorial s (m + 1) ≠ 0) :
    let σ : Fin m → End (BraidRep.tensorPow (obj a v z δ [false]) (m + 1)) := fun i =>
      End.of (BraidRep.rep (obj a v z δ [false]) (m + 1) (Braid.BraidGroup.σ i)).hom
    ∃! f : End (BraidRep.tensorPow (obj a v z δ [false]) (m + 1)), f ≠ 0 ∧ f * f = f ∧
      ∀ i, σ i * f = ((a : F) * s) • f ∧ f * σ i = ((a : F) * s) • f := by
  intro σ
  obtain ⟨φ, hφ⟩ := heckeAlgebra_equiv_blanchet a v s z δ hz hz0 hδ (m + 1)
  let T : Fin m → HeckeAlgebraB F z 1 (m + 1) := HeckeAlgebraB.T (n := m + 1) z 1
  have hT : BraidRel T := ⟨fun i j h => HeckeAlgebraB.T_comm (n := m + 1) z 1 i j h,
    fun i j h => HeckeAlgebraB.T_braid (n := m + 1) z 1 i j h.symm⟩
  have hσ : ∀ i, σ i = φ ((a : F) • T i) := fun i => by
    rw [map_smul, show φ (T i) = _ from hφ i, smul_smul, Units.mul_inv, one_smul]
  have hq : ∀ i, T i * T i = z • T i + 1 := fun i => by
    simpa using HeckeAlgebraB.T_mul_self (n := m + 1) z 1 i
  have hc : (s : F) * s = z * s + 1 := by
    rw [hz, sub_mul, Units.inv_mul, sub_add_cancel]
  set N := ∑ π : Equiv.Perm (Fin (m + 1)), ((s : F) * s) ^ invCount π with hNdef
  have hN : N ≠ 0 := by
    rw [hNdef, sum_pow_invCount, ← pow_two, QuantumGroup.prod_sum_sq_pow]
    exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hn
  set P := permSum T (s : F) with hP
  have hPP : P * P = N • P := permSum_mul_permSum hT hq (s : F) hc
  -- the character with the value `s` on every generator
  let χ : HeckeAlgebraB F z 1 (m + 1) →ₐ[F] F :=
    HeckeAlgebraB.lift z 1 (fun _ => (s : F)) (fun _ => by simpa using hc) (fun _ _ _ => rfl)
      fun _ _ _ => rfl
  have hχT : ∀ i, χ (T i) = s := fun i =>
    HeckeAlgebraB.lift_T (n := m + 1) _ _ _ _ _ _ i
  have hmul : ∀ e, (∀ i, T i * e = (s : F) • e) → ∀ h, h * e = χ h • e := by
    intro e he h
    induction h using HeckeAlgebraB.induction_on with
    | scalar r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; rfl
    | gen i => exact (he i).trans (congrArg (· • e) (hχT i).symm)
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | mul x y hx hy => rw [mul_assoc, hy, mul_smul_comm, hx, map_mul, smul_smul, mul_comm]
  have hmul' : ∀ h, P * h = χ h • P := by
    intro h
    induction h using HeckeAlgebraB.induction_on with
    | scalar r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; rfl
    | gen i => exact (permSum_mul_gen hT hq hc i).trans (congrArg (· • P) (hχT i).symm)
    | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
    | mul x y hx hy => rw [← mul_assoc, hx, smul_mul_assoc, hy, map_mul, smul_smul]
  have hχP : χ P = N := by
    rw [hP, permSum, map_sum, hNdef]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h := (map_permBraid hT (χ : HeckeAlgebraB F z 1 (m + 1) →* F) π).trans
      (congrFun (congrArg permBraid (funext hχT)) π)
    rw [map_smul, smul_eq_mul, mul_pow]
    exact congrArg _ (h.trans (permBraid_const (s : F) π))
  have hP0 : P ≠ 0 := fun h => hN (by rw [← hχP, h, map_zero])
  refine ⟨φ (N⁻¹ • P), ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · exact (map_ne_zero_iff φ φ.injective).2 (smul_ne_zero (inv_ne_zero hN) hP0)
  · rw [← map_mul, smul_mul_smul_comm, hPP, smul_smul, mul_assoc, inv_mul_cancel₀ hN, mul_one]
  · rw [hσ, ← map_mul, smul_mul_smul_comm, gen_mul_permSum hT hq hc, ← map_smul, smul_smul,
      smul_smul]
    congr 2
    ring
  · rw [hσ, ← map_mul, smul_mul_smul_comm, permSum_mul_gen hT hq hc, ← map_smul, smul_smul,
      smul_smul]
    congr 2
    ring
  · rintro e' ⟨he0, hee, he⟩
    obtain ⟨e, rfl⟩ := φ.surjective e'
    rw [← map_mul] at hee
    have hee' := φ.injective hee
    have he0' : e ≠ 0 := fun h => he0 (by rw [h, map_zero])
    have heT : ∀ i, T i * e = (s : F) • e := fun i => by
      have h := (he i).1
      rw [hσ, ← map_mul, ← map_smul] at h
      have h' := congrArg (fun g => (↑a⁻¹ : F) • g) (φ.injective h)
      simpa [smul_smul, ← mul_assoc] using h'
    have h1 : χ e = 1 := by
      have h := hmul e heT e
      rw [hee'] at h
      have h' : (χ e - 1) • e = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right he0')
    have h2 : N • e = P := by rw [← hχP, ← hmul e heT P, hmul', h1, one_smul]
    rw [← h2, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Value. The coevaluation of the empty row of points is the empty tangle. -/
theorem coevaluation_unit :
    (η_ (obj x v z δ []) ((obj x v z δ [])ᘁ) :
        𝟙_ (SkeinCategory k x v z δ) ⟶ 𝟙_ _ ⊗ 𝟙_ _) = (ρ_ (𝟙_ (SkeinCategory k x v z δ))).inv :=
  rfl

section ZeroObject

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- A product with a zero object is a zero object. -/
theorem isZero_tensor {A : C} (h : Limits.IsZero A) (B : C) : Limits.IsZero (A ⊗ B) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight, (Limits.IsZero.iff_id_eq_zero A).1 h,
    MonoidalPreadditive.zero_whiskerRight]

/-- If a product with the dual `X'` as a factor is a zero object, so is the one with `X`. -/
theorem isZero_of_dual [BraidedCategory C] (A B X X' : C) [ExactPairing X X']
    (h : Limits.IsZero ((A ⊗ X') ⊗ B)) : Limits.IsZero ((A ⊗ X) ⊗ B) := by
  have h0 : Limits.IsZero ((A ⊗ ((X ⊗ X') ⊗ X)) ⊗ B) := (isZero_tensor h (X ⊗ X)).of_iso <|
    whiskerRightIso (whiskerLeftIso A (whiskerRightIso (β_ X X') X ≪≫ α_ X' X X) ≪≫
      (α_ A X' (X ⊗ X)).symm) B ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ (X ⊗ X) B) ≪≫
        (α_ _ _ _).symm
  have hz : ((λ_ X).inv ≫ η_ X X' ▷ X) ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X' ≫ (ρ_ X).hom = 𝟙 X := by
    simp [ExactPairing.evaluation_coevaluation_assoc]
  rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight, ← MonoidalCategory.whiskerLeft_id, ← hz,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  exact (congrArg (· ≫ _) (h0.eq_zero_of_tgt _)).trans Limits.zero_comp

end ZeroObject

/-- A value of the circle that closing a crossing does not allow makes every non-empty row of points
a zero object. -/
theorem isZero_obj (h : z * δ ≠ (↑v⁻¹ : k) - v) (u : List Bool) (hu : u ≠ []) :
    Limits.IsZero (obj x v z δ u) := by
  have h0 : Limits.IsZero (obj x v z δ [false]) := by
    have e := closed_crossing x v z δ
    rw [← sub_eq_zero, ← sub_smul] at e
    exact (Limits.IsZero.iff_id_eq_zero _).2 ((smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h))
  obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  refine isZero_tensor (A := obj x v z δ [b]) ?_ (obj x v z δ u)
  cases b
  · exact h0
  · let _ : ExactPairing (obj x v z δ [true]) (obj x v z δ [false]) :=
      HasRightDual.exact (X := obj x v z δ [true])
    exact (isZero_of_dual (𝟙_ _) (𝟙_ _) (obj x v z δ [true]) (obj x v z δ [false])
      (h0.of_iso (ρ_ _ ≪≫ λ_ _))).of_iso (ρ_ _ ≪≫ λ_ _).symm

/-- If a row of points is a zero object, so is the row of as many upward points. -/
theorem isZero_tensorPow (u : List Bool) : ∀ A : SkeinCategory k x v z δ,
    Limits.IsZero (A ⊗ obj x v z δ u) →
      Limits.IsZero (A ⊗ BraidRep.tensorPow (obj x v z δ [false]) u.length) := by
  induction u with
  | nil => exact fun A h => h
  | cons b u ih =>
    intro A h
    have h' := ih (A ⊗ obj x v z δ [b]) (Limits.IsZero.of_iso
      (Y := A ⊗ (obj x v z δ [b] ⊗ obj x v z δ u)) h (α_ _ _ _))
    refine Limits.IsZero.of_iso ?_ (α_ A (obj x v z δ [false])
      (BraidRep.tensorPow (obj x v z δ [false]) u.length)).symm
    cases b
    · exact h'
    · let _ : ExactPairing (obj x v z δ [false]) (obj x v z δ [true]) :=
        HasRightDual.exact (X := obj x v z δ [false])
      exact isZero_of_dual _ _ _ _ h'

/-- **The value of a circle is no free choice at the source's parameters.** For `z = s - s⁻¹` not
zero a non-empty row of points is a zero object exactly when `δ` is not the source's value
`(v⁻¹ - v)/(s - s⁻¹)`. -/
theorem isZero_obj_iff {F : Type} [Field F] (a v s : Fˣ) (z δ : F)
    (hz : z = (s : F) - (↑s⁻¹ : F)) (hz0 : z ≠ 0) (u : List Bool) (hu : u ≠ []) :
    Limits.IsZero (obj a v z δ u) ↔ δ ≠ ((↑v⁻¹ : F) - v) / z := by
  refine ⟨fun h hδ => ?_, fun hδ => isZero_obj a v z δ
    (fun h => hδ (by rw [eq_div_iff hz0, mul_comm, h])) u hu⟩
  have h1 := (Limits.IsZero.iff_id_eq_zero _).1
    ((isZero_tensorPow a v z δ u (𝟙_ _) (h.of_iso (λ_ _))).of_iso (λ_ _).symm)
  obtain ⟨φ, -⟩ := heckeAlgebra_equiv_blanchet a v s z δ hz hz0 hδ u.length
  have h2 : (1 : HeckeAlgebraB F z 1 u.length) = 0 :=
    φ.injective ((map_one φ).trans (h1.trans (map_zero φ).symm))
  have hs : (s : F) * s = z * s + 1 := by rw [hz, sub_mul, Units.inv_mul, sub_add_cancel]
  have h3 := congrArg (FurtherTheory.HomflySkein.character hs u.length) h2
  rw [map_one, map_zero] at h3
  exact one_ne_zero h3

open FurtherTheory.HomflySkein in
/-- **The source's objects and local relations.** The category is equivalent to the one whose
objects are all framed point sets of the open square and whose morphisms are the combinations of
isotopy classes of framed tangles modulo the three relations, applied inside embedded cubes.  The
classes of a framed tangle correspond. -/
theorem isEquivalence_pointFunctor :
    (pointFunctor x v z δ).IsEquivalence ∧ ∀ {u w : List Bool} (T : FT.of u ⟶ FT.of w),
      (pointFunctor x v z δ).map (mk x v z δ T) = (pointClass k x v z δ).map (draw T) :=
  ⟨inferInstance, pointFunctor_map_mk x v z δ⟩

open FurtherTheory.HomflySkein TensorProduct in
/-- **The source's coefficients.** Let the parameters lie in a commutative ring `R`, such as
Blanchet's integral domain, with a map to the field `k`.  The morphisms of the skein category over
`k` are those of the source's category over `R` with the coefficients extended to `k`. -/
theorem exists_baseChange {R : Type*} [CommRing R] [Algebra R k] (a v : Rˣ) (z δ : R)
    (u w : List Bool) :
    ∃ e : k ⊗[R] ((pointClass R a v z δ).obj (row u) ⟶ (pointClass R a v z δ).obj (row w)) ≃ₗ[k]
        (obj (toUnit k a) (toUnit k v) (algebraMap R k z) (algebraMap R k δ) u ⟶
          obj (toUnit k a) (toUnit k v) (algebraMap R k z) (algebraMap R k δ) w),
      ∀ T : FT.of u ⟶ FT.of w, e (1 ⊗ₜ (pointClass R a v z δ).map (draw T)) = mk _ _ _ _ T := by
  obtain ⟨e, he⟩ := FurtherTheory.HomflySkein.exists_baseChange k a v z δ (row u) (row w)
  let F := pointFunctor (toUnit k a) (toUnit k v) (algebraMap R k z) (algebraMap R k δ)
  let f := LinearEquiv.ofBijective (F.mapLinearMap k (X := obj _ _ _ _ u) (Y := obj _ _ _ _ w))
    ⟨F.map_injective, F.map_surjective⟩
  refine ⟨e.trans f.symm, fun T => (LinearEquiv.symm_apply_eq f).2 ?_⟩
  exact (he _).trans (pointFunctor_map_mk _ _ _ _ T).symm

end Homfly.SkeinCategory.Test

end
