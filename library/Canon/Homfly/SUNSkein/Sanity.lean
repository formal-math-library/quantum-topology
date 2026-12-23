/-
Tests for Blanchet's category `H^{N,K}`.
-/
import Canon.Homfly.SUNSkein
import Canon.Homfly.CouponSkein.Sanity
import Canon.Lemmas.Homfly.SUNSkein.DimensionValues
import Canon.Lemmas.Homfly.SUNSkein.EndUnit
import Canon.Lemmas.Homfly.SUNSkein.LabelledBox
import Canon.Lemmas.Homfly.SUNSkein.LevelOne
import Canon.Lemmas.Homfly.SUNSkein.PointValues
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.TwistValues
import Canon.Lemmas.Homfly.SUNSkein.WordRetract
import Canon.Lemmas.Homfly.SUNSkein.YoungEnd
import Canon.Lemmas.Homfly.SUNSkein.YoungHom
import Canon.Lemmas.Homfly.SUNSkein.YoungImage
import Canon.Lemmas.Homfly.SUNSkein.YoungObjects
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.VerlindeSL.RotatedComplementInvolution
import Canon.Skein.Hecke.RibbonCategory
import Canon.SkeinStructure.NegligibleSkein
import Canon.TensorCat.NegligibleIdeal.Sanity
import Canon.TensorCat.QuotientBraided.Sanity

/-!
# Tests: the category `H^{N,K}`

* The twist is a ribbon structure, so the negligible morphisms form the ideal divided out: a
  morphism of the completion dies exactly when all its quantum traces vanish.
* The braiding and the twist are the classes of those of tangles; the box is the point itself.
* At the parameters of the sources, and at `N = 3`, `K = 1` (`s ^ 4 = -1`, `x = -s`), the unit
  object is not zero.
* The Hopf link coloured by the empty diagram and the box or the row of two boxes: `[2]` and
  `[3]` at `N = 2`, `K = 4`.
* The Hopf link coloured twice by the box: `x² ([N]² + (s - s⁻¹) sᴺ [N])`, so `-1` at `N = 2`,
  `K = 1`, where the product of the two dimensions is `1`.
* At `N = 2`, `K = 1` the row of two cells is killed by the purification; the crossing relation
  holds for the braiding; the diagrams of the sources are cut out by their Young idempotents.
* The duality closes a point up to the circle of value `[N]`.
* The twist of the point and of the box is `x sᴺ`, of framing `a v⁻¹`; the framing values and the
  dimensions of the two diagrams of two boxes.
* At the parameters of the sources the objects of the diagrams of `Γ_{N,K}` are simple, with no
  morphisms between different ones, dominate, and the dual of `λ` is `λ†`; for `N = 3` the box is not the dual of the point.
* Values of `μ†`, an involution of the diagrams of the sources.
* At the parameters of the sources the labels are the diagrams with `μ₁ + μ₁^∨ ≤ N + K`, among
  them those of `Γ_{N,K}`; every object is a row of signed labelled points, and every object of
  the completion by all idempotents is a retract of one.
* The category is ribbon, the quasi-idempotents square to `[hl]` times themselves, the column
  `1^N` is trivial, and at `N = 2`, `K = 1` the matrix of the Hopf link is unitary up to `⟨Ω⟩`.
* The morphisms between the objects of diagrams are those of Blanchet's completed category up to
  the negligible ones.  At the diagrams of `Γ_{N,K}` no endomorphism but zero is negligible.
-/

noncomputable section

namespace Homfly.SUNSkeinCategory.Test

open CategoryTheory MonoidalCategory

open TangleB

universe w

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The twist of the skein category with coupons is a ribbon structure. -/
theorem isRibbon_couponTwist :
    TensorCat.IsRibbon (CouponSkeinCategory.twist (k := k) (N := N) x s) :=
  CouponSkeinCategory.isRibbon_twist x s

/-- A morphism of the completion dies in `H^{N,K}` exactly when its composites with all
morphisms in the opposite direction have quantum trace zero. -/
theorem map_eq_zero_iff {P Q : completedCouponSkein k N x s} (f : P ⟶ Q) :
    (sunNegligibleIdeal k N x s).quotientFunctor.map f = 0 ↔
      ∀ g : Q ⟶ P,
        letI := TensorCat.twistPivotal _ (isTwist_karoubiTwist k N x s)
        PivotalCategoryB.leftTrace (f ≫ g) = 0 := by
  rw [TensorIdeal.quotientFunctor_map_eq_zero_iff]
  exact Iff.rfl

/-- An object of the completion depends on the idempotent alone. -/
theorem mk_congr {C : LinearMonoidalCat.{w, w, 0} k} {X : C} {p q : X ⟶ X} (e : p = q)
    (hp : p ≫ p = p) (hq : q ≫ q = q) :
    TensorCat.idempotentCompletion.mk X p hp = TensorCat.idempotentCompletion.mk X q hq := by
  subst e; rfl

/-- A crossing relation passes to the completion. -/
theorem crossing_completion {C : LinearMonoidalCat.{w, w, w} k} [BraidedCategory C] (a b z : k)
    {X : C} (h : a • (β_ X X).hom - b • (β_ X X).inv = z • 𝟙 (X ⊗ X)) :
    let Q : TensorCat.idempotentCompletion C :=
      TensorCat.idempotentCompletion.mk X (𝟙 X) (Category.id_comp _)
    a • (β_ Q Q).hom - b • (β_ Q Q).inv = z • 𝟙 (Q ⊗ Q) := by
  intro Q
  refine Idempotents.Karoubi.Hom.ext ?_
  have hh : Idempotents.Karoubi.Hom.f (β_ Q Q).hom = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).hom := rfl
  have hi : Idempotents.Karoubi.Hom.f (β_ Q Q).inv = (𝟙 X ⊗ₘ 𝟙 X) ≫ (β_ X X).inv := rfl
  have h1 : Idempotents.Karoubi.Hom.f (𝟙 (Q ⊗ Q)) = (𝟙 X ⊗ₘ 𝟙 X) := rfl
  refine Eq.trans (congrArg₂ (fun u v => u + -v) (congrArg (a • ·) hh) (congrArg (b • ·) hi)) (Eq.trans ?_ (congrArg (z • ·) h1.symm))
  simp only [id_tensorHom_id, Category.id_comp]
  exact (sub_eq_add_neg _ _).symm.trans h

/-- The upward point with its identity is a labelled object: the row of one box. -/
theorem isLabelled_point :
    isLabelled k N x s ((sunNegligibleIdeal k N x s).quotientFunctor.obj
      (TensorCat.idempotentCompletion.mk (CouponSkeinCategory.obj x s [false]) (𝟙 _)
        (Category.id_comp _))) := by
  obtain ⟨e⟩ := nonempty_boxImage_iso (k := k) (N := N) x s (sunNegligibleIdeal k N x s)
    (μ := (boxLabel s).1)
    (show (YoungDiagram.ofRowLens [1] (by decide)).cells.card = 1 by decide)
    (youngMorphism_comp_self_of_mem x s _
      (CouponSkeinCategory.map_crossing x s) (boxLabel s).2)
  exact ⟨[(boxLabel s, false)], ⟨e.symm ≪≫ (ρ_ _).symm⟩⟩

/-- The upward point. -/
def point : SUNSkeinCategory k N x s :=
  (⟨_, isLabelled_point x s⟩ : (isLabelled k N x s).FullSubcategory)

/-- The box is the point: one upward point with its identity. -/
theorem young_box :
    (young (k := k) (N := N) x s (YoungDiagram.ofRowLens [1] (by decide))).obj =
      (sunNegligibleIdeal k N x s).quotientFunctor.obj
        (TensorCat.idempotentCompletion.mk
          (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) 1) (𝟙 _)
          (Category.id_comp _)) := by
  have e := (Homfly.YoungIdempotentTest.youngMorphism_small (k := k) x s
    (CouponSkeinCategory.obj (N := N) x s [false] : CouponSkeinCategory k N x s)).2
  have hy : (show BraidRep.tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false])
      (YoungDiagram.ofRowLens [1] (by decide)).cells.card ⟶ _ from
        youngMorphism x s _ _) ≫ youngMorphism x s _ _ = youngMorphism x s _ _ := by
    rw [e]; exact Category.id_comp _
  exact (young_obj x s (mem_completionLabels_of_card_le_one (by decide)) hy).trans
    (congrArg (sunNegligibleIdeal k N x s).quotientFunctor.obj (mk_congr e _ _))

/-- The braiding and the dual of the objects of diagrams are the classes of those of the completion. -/
theorem young_braiding_dual (μ ν : YoungDiagram) :
    (β_ (young (k := k) (N := N) x s μ) (young x s ν)).hom.hom =
        (sunNegligibleIdeal k N x s).quotientFunctor.map
          (β_ (young (k := k) (N := N) x s μ).obj.as (young (k := k) (N := N) x s ν).obj.as).hom ∧
      ((young (k := k) (N := N) x s μ)ᘁ : SUNSkeinCategory k N x s).obj =
        (sunNegligibleIdeal k N x s).quotientFunctor.obj
          ((young (k := k) (N := N) x s μ).obj.asᘁ : completedCouponSkein k N x s) :=
  ⟨rfl, rfl⟩

/-- The braiding and the twist are the classes of those of the completion. -/
theorem structure_eq (X Y : SUNSkeinCategory k N x s) :
    (β_ X Y).hom.hom =
        (sunNegligibleIdeal k N x s).quotientFunctor.map (β_ X.obj.as Y.obj.as).hom ∧
      ((twist x s).hom.app X).hom =
        (sunNegligibleIdeal k N x s).quotientFunctor.map
          ((TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)).hom.app X.obj.as) :=
  ⟨rfl, rfl⟩

/-- At `N = 3`, `K = 1` the category is not the zero category. -/
theorem id_unit_ne_zero (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1) :
    𝟙 (𝟙_ (SUNSkeinCategory k 3 (-s) s)) ≠ 0 := by
  let _ := TensorCat.twistPivotal _ (isTwist_karoubiTwist k 3 (-s) s)
  intro e
  have hm : 𝟙 (𝟙_ (completedCouponSkein k 3 (-s) s)) ∈
      (sunNegligibleIdeal k 3 (-s) s).hom _ _ :=
    (TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).1
      (((sunNegligibleIdeal k 3 (-s) s).quotientFunctor.map_id _).trans
        (congrArg (toPurified _ _ _ _).map e))
  have h0 := congrArg Idempotents.Karoubi.Hom.f
    (haveI := isSpherical_completedCouponSkein k 3 (-s) s
    (TensorIdeal.id_tensorUnit_mem_negligible_iff k _).1
      ((TensorIdeal.mem_negligible_iff_of_isSpherical k _ _).2 hm))
  refine CouponSkeinCategory.Test.single_ne_zero s htwo h
    (X := withCouponObj (wordObj k [])) (Y := withCouponObj (wordObj k [])) (𝟙 _) ?_
  exact h0

/-- The empty diagram gives the unit object. -/
theorem young_bot : young (k := k) (N := N) x s ⊥ = 𝟙_ (SUNSkeinCategory k N x s) := by
  have e := (Homfly.YoungIdempotentTest.youngMorphism_small (k := k) x s
    (CouponSkeinCategory.obj (N := N) x s [false] : CouponSkeinCategory k N x s)).1
  have hy : (show BraidRep.tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false])
      (⊥ : YoungDiagram).cells.card ⟶ _ from
        youngMorphism x s _ _) ≫ youngMorphism x s _ _ = youngMorphism x s _ _ := by
    rw [e]; exact Category.id_comp _
  refine ObjectProperty.FullSubcategory.ext
    ((young_obj x s (mem_completionLabels_of_card_le_one (by simp)) hy).trans ?_)
  exact congrArg (sunNegligibleIdeal k N x s).quotientFunctor.obj
    (mk_congr e _ (Category.id_comp _))

/-- The empty diagram gives the unit object, and at `N = 3`, `K = 1` the Hopf link coloured twice by
it has the invariant `1`. -/
theorem hopfInvariant_bot (htwo : (2 : k) ≠ 0) (h : (s : k) ^ 4 = -1) :
    young (k := k) (N := 3) (-s) s ⊥ = 𝟙_ (SUNSkeinCategory k 3 (-s) s) ∧
      hopfInvariant (k := k) (N := 3) (-s) s ⊥ ⊥ = 1 := by
  have hu := young_bot (k := k) (N := 3) (-s) s
  refine ⟨hu, ?_⟩
  have ht : TensorCat.IsTwist (twist (k := k) (N := 3) (-s) s) := (isRibbon_twist (-s) s).1
  rw [hopfInvariant, hu, TensorCat.sPairing_unit_left,
    TensorCat.ribbonDim_unit _ ht.app_unit]
  exact TensorCat.endScalar_id k (id_unit_ne_zero s htwo h)

/-- At the parameters of the sources the category is not the zero category. -/
theorem id_unit_ne_zero_source {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ}
    (hxs : x ^ N = s⁻¹) (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    𝟙 (𝟙_ (SUNSkeinCategory ℂ N x s)) ≠ 0 := by
  let _ := TensorCat.twistPivotal _ (isTwist_karoubiTwist ℂ N x s)
  intro e
  have hm : 𝟙 (𝟙_ (completedCouponSkein ℂ N x s)) ∈ (sunNegligibleIdeal ℂ N x s).hom _ _ :=
    (TensorIdeal.quotientFunctor_map_eq_zero_iff _ _).1
      (((sunNegligibleIdeal ℂ N x s).quotientFunctor.map_id _).trans
        (congrArg (toPurified _ _ _ _).map e))
  exact CouponSkeinCategory.id_unit_ne_zero hN hK hxs hx
    (congrArg Idempotents.Karoubi.Hom.f
      (haveI := isSpherical_completedCouponSkein ℂ N x s
      (TensorIdeal.id_tensorUnit_mem_negligible_iff ℂ _).1
        ((TensorIdeal.mem_negligible_iff_of_isSpherical ℂ _ _).2 hm)))

/-- The object of the box is isomorphic to the point. -/
def youngBoxIso :
    young (k := k) (N := N) x s (YoungDiagram.ofRowLens [1] (by decide)) ≅ point x s :=
  (isLabelled k N x s).isoMk
    (eqToIso (young_box x s) ≪≫ (sunNegligibleIdeal k N x s).quotientFunctor.mapIso
      ((Idempotents.toKaroubi (CouponSkeinCategory k N x s)).mapIso
        (ρ_ (CouponSkeinCategory.obj (k := k) (N := N) x s [false]))))

/-- The unit of the purified completion is not zero when that of `H^{N,K}` is not. -/
theorem id_purified_ne_zero (h : 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) ≠ 0) :
    𝟙 (𝟙_ (purifiedCouponSkein k N x s)) ≠ 0 :=
  fun e => h (ObjectProperty.hom_ext _ e)

/-- At the parameters of the sources the unit object has only scalar endomorphisms and is not
zero, so the invariant is the one scalar of the pairing of the two objects. -/
theorem hopfInvariant_spec {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ} (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) (μ ν : YoungDiagram) :
    hopfInvariant (k := ℂ) (N := N) x s μ ν • 𝟙 (𝟙_ (SUNSkeinCategory ℂ N x s)) =
        TensorCat.sPairing (twist (k := ℂ) (N := N) x s) (young x s μ) (young x s ν) ∧
      ∀ a : ℂ, a • 𝟙 (𝟙_ (SUNSkeinCategory ℂ N x s)) =
          TensorCat.sPairing (twist (k := ℂ) (N := N) x s) (young x s μ) (young x s ν) →
        a = hopfInvariant (k := ℂ) (N := N) x s μ ν := by
  have h := id_unit_ne_zero_source hN hK hxs hx
  have he : ∀ f : 𝟙_ (SUNSkeinCategory ℂ N x s) ⟶ 𝟙_ (SUNSkeinCategory ℂ N x s),
      ∃ c : ℂ, c • 𝟙 _ = f := by
    intro f
    obtain ⟨g, hf⟩ := (sunNegligibleIdeal ℂ N x s).quotientFunctor_map_surjective
      (𝟙_ (completedCouponSkein ℂ N x s)) (𝟙_ (completedCouponSkein ℂ N x s)) f.hom
    obtain ⟨c, hc⟩ := CouponSkeinCategory.exists_smul_id_unit x s (by omega)
      (Idempotents.Karoubi.Hom.f g)
    have hg : g = c • 𝟙 _ := Idempotents.Karoubi.Hom.ext hc
    refine ⟨c, ObjectProperty.hom_ext _ (Eq.trans ?_ hf)⟩
    rw [hg, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨TensorCat.endScalar_smul_self ℂ (he _), fun a ha => ?_⟩
  rw [hopfInvariant, ← ha]
  exact (TensorCat.endScalar_smul_id ℂ h a).symm

/-- The invariant of the Hopf link coloured twice by the box. -/
theorem hopfInvariant_box (h : 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) ≠ 0) :
    hopfInvariant (k := k) (N := N) x s (YoungDiagram.ofRowLens [1] (by decide))
        (YoungDiagram.ofRowLens [1] (by decide)) =
      (x : k) ^ 2 * (QuantumGroup.qInt s N ^ 2 +
        ((s : k) - ((s⁻¹ : kˣ) : k)) * ((s : k) ^ N * QuantumGroup.qInt s N)) := by
  let b := (toPurified k N x s).mapIso (youngBoxIso (k := k) (N := N) x s)
  rw [hopfInvariant_eq]
  refine (congrArg (TensorCat.endScalar (C := purifiedCouponSkein k N x s) k)
    ((TensorCat.sPairing_congr (purifiedTwist x s) b b).trans
      (TensorCat.sPairing_quotientCompletion (CouponSkeinCategory.twist x s)
        (sunNegligibleIdeal k N x s) _ _ _ (CouponSkeinCategory.sPairing_point x s)))).trans ?_
  exact TensorCat.endScalar_smul_id (C := purifiedCouponSkein k N x s) k
    (id_purified_ne_zero x s h) _

/-- At `N = 2`, `K = 1` the Hopf link coloured twice by the box has the invariant `-1`. -/
theorem hopfInvariant_box_two :
    ∀ x s : ℂˣ, x ^ 2 = s⁻¹ → IsPrimitiveRoot x 12 →
      hopfInvariant (k := ℂ) (N := 2) x s (YoungDiagram.ofRowLens [1] (by decide))
        (YoungDiagram.ofRowLens [1] (by decide)) = -1 := by
  intro x s hxs hx
  rw [hopfInvariant_box x s
    (id_unit_ne_zero_source (N := 2) (K := 1) le_rfl le_rfl hxs hx)]
  have hx6 : (x : ℂ) ^ 6 = -1 := by
    have h := (hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective).pow
      (by norm_num) (show 12 = 6 * 2 by norm_num)
    exact h.eq_neg_one_of_two_right
  have hsx : (s : ℂ) * (x : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.mul_inv]
  have hs : (s : ℂ) = -(x : ℂ) ^ 4 := by linear_combination (-(x : ℂ) ^ 4) * hsx + (s : ℂ) * hx6
  have hi : ((s⁻¹ : ℂˣ) : ℂ) = (x : ℂ) ^ 2 := by rw [← hxs, Units.val_pow_eq_pow_val]
  have hx2 : (x : ℂ) ^ 2 + 1 ≠ 0 := fun h0 => by
    have h4 : ((x : ℂ)) ^ 4 = 1 := by linear_combination ((x : ℂ) ^ 2 - 1) * h0
    exact (hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective).pow_ne_one_of_pos_of_lt
      (by norm_num) (by norm_num) h4
  have h12 : (x : ℂ) ^ 4 - (x : ℂ) ^ 2 + 1 = 0 := by
    apply mul_left_cancel₀ hx2
    linear_combination hx6
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, QuantumGroup.qInt_two, hi, hs]
  grind

/-- With the empty diagram on one side the invariant is the dimension: the trace of the Young
idempotent. -/
theorem hopfInvariant_bot_left (h : 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) ≠ 0) (μ : YoungDiagram)
    (hμ : μ ∈ completionLabels s) (a : k)
    (ha : TensorCat.ribbonTrace (CouponSkeinCategory.twist (k := k) (N := N) x s)
      (youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ) =
        a • 𝟙 (𝟙_ (CouponSkeinCategory k N x s))) :
    hopfInvariant (k := k) (N := N) x s ⊥ μ = a := by
  have hy := youngMorphism_comp_self_of_mem x s (CouponSkeinCategory.obj (k := k) (N := N) x s
    [false]) (CouponSkeinCategory.map_crossing x s) hμ
  rw [hopfInvariant_eq, young_bot, young_obj x s hμ hy]
  refine (congrArg (TensorCat.endScalar (C := purifiedCouponSkein k N x s) k)
    ((TensorCat.sPairing_unit_left (purifiedTwist x s) _).trans
      (TensorCat.ribbonDim_quotientCompletion_idem (CouponSkeinCategory.twist x s)
        (sunNegligibleIdeal k N x s) _ _ hy a ha))).trans ?_
  exact TensorCat.endScalar_smul_id (C := purifiedCouponSkein k N x s) k
    (id_purified_ne_zero x s h) _

/-- With the empty diagram on one side and the box on the other the invariant is `[N]`. -/
theorem hopfInvariant_bot_box (h : 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) ≠ 0) :
    hopfInvariant (k := k) (N := N) x s ⊥ (YoungDiagram.ofRowLens [1] (by decide)) =
      QuantumGroup.qInt s N := by
  rw [hopfInvariant_eq, young_bot]
  refine (congrArg (TensorCat.endScalar (C := purifiedCouponSkein k N x s) k)
    (((TensorCat.sPairing_unit_left (purifiedTwist x s) _).trans
      (TensorCat.ribbonDim_eq_of_iso _ ((toPurified k N x s).mapIso (youngBoxIso x s)))).trans
      (TensorCat.ribbonDim_quotientCompletion (CouponSkeinCategory.twist x s)
        (sunNegligibleIdeal k N x s) _ _ (CouponSkeinCategory.ribbonDim_point x s)))).trans ?_
  exact TensorCat.endScalar_smul_id (C := purifiedCouponSkein k N x s) k
    (id_purified_ne_zero x s h) _

/-- At `N = 2`, `K = 4` the Hopf link coloured by the empty diagram and the box has the invariant
`[2]`, a square root of `3`, and by the empty diagram and the row of two boxes `[3] = 2`: the row
is symmetrised, the column of two boxes would give `1`. -/
theorem hopfInvariant_bot_two :
    ∀ x s : ℂˣ, x ^ 2 = s⁻¹ → IsPrimitiveRoot x 24 →
      hopfInvariant (k := ℂ) (N := 2) x s ⊥ (YoungDiagram.ofRowLens [1] (by decide)) =
          QuantumGroup.qInt s (2 : ℕ) ∧
        hopfInvariant (k := ℂ) (N := 2) x s ⊥ (YoungDiagram.ofRowLens [2] (by decide)) = 2 := by
  intro x s hxs hx
  have h := id_unit_ne_zero_source (N := 2) (K := 4) le_rfl (by norm_num) hxs hx
  refine ⟨?_, ?_⟩
  · exact hopfInvariant_bot_box x s h
  have hz := hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hx12 : (x : ℂ) ^ 12 = -1 :=
    (hz.pow (by norm_num) (show 24 = 12 * 2 by norm_num)).eq_neg_one_of_two_right
  have hi : ((s⁻¹ : ℂˣ) : ℂ) = (x : ℂ) ^ 2 := by rw [← hxs, Units.val_pow_eq_pow_val]
  have hsx : (s : ℂ) * (x : ℂ) ^ 2 = 1 := by rw [← hi, Units.mul_inv]
  have h4 : (x : ℂ) ^ 4 + 1 ≠ 0 := fun h0 => by
    refine hz.pow_ne_one_of_pos_of_lt (by norm_num) (show 8 < 24 by norm_num) ?_
    change (x : ℂ) ^ 8 = 1
    linear_combination ((x : ℂ) ^ 4 - 1) * h0
  have h84 : (x : ℂ) ^ 8 - (x : ℂ) ^ 4 + 1 = 0 := by
    apply mul_left_cancel₀ h4
    linear_combination hx12
  have hs : (s : ℂ) + ((s⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun h0 => h4 (by
    rw [hi] at h0
    linear_combination (x : ℂ) ^ 2 * h0 - hsx)
  have hq : QuantumGroup.qInt s (2 : ℕ) = (s : ℂ) + ((s⁻¹ : ℂˣ) : ℂ) := by
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, QuantumGroup.qInt_two, add_comm]
  refine hopfInvariant_bot_left x s h _ (mem_completionLabels_of_card_le_two hs (by decide)) _ ?_
  refine (congrArg (TensorCat.ribbonTrace _) (Homfly.YoungIdempotentTest.youngMorphism_row_two x s
    (CouponSkeinCategory.obj (k := ℂ) (N := 2) x s [false]))).trans ?_
  rw [smul_add, smul_smul]
  refine (CouponSkeinCategory.ribbonTrace_two_strands (N := 2) x s _ _).trans ?_
  congr 1
  rw [hq, Units.val_mul, Units.val_inv_eq_inv_val x, hi]
  rw [hi] at hs
  have hx0 := x.ne_zero
  field_simp
  grind

/-- `μ†` is the rotated complement of the rectangle. -/
theorem sunDual_eq_rotatedComplement (N : ℕ) (μ : YoungDiagram) :
    YoungDiagram.sunDual N μ = YoungDiagram.rotatedComplement N μ :=
  rfl

/-- The braiding of the upward point with itself satisfies the crossing relation, with `x` and
`s - s⁻¹` on the sides of the tangles. -/
theorem crossing_point :
    ∀ x s : ℂˣ, x ^ 2 = s⁻¹ → IsPrimitiveRoot x 12 →
      let P : SUNSkeinCategory ℂ 2 x s := point x s
      (↑x⁻¹ : ℂ) • (β_ P P).hom - (x : ℂ) • (β_ P P).inv =
        ((s : ℂ) - ((s⁻¹ : ℂˣ) : ℂ)) • 𝟙 (P ⊗ P) := by
  intro x s _ _ P
  let Q : completedCouponSkein ℂ 2 x s :=
    TensorCat.idempotentCompletion.mk (CouponSkeinCategory.obj x s [false]) (𝟙 _)
      (Category.id_comp _)
  have h : (↑x⁻¹ : ℂ) • (β_ Q Q).hom - (x : ℂ) • (β_ Q Q).inv =
      ((s : ℂ) - ((s⁻¹ : ℂˣ) : ℂ)) • 𝟙 (Q ⊗ Q) :=
    crossing_completion _ _ _ (CouponSkeinCategory.crossing_point (k := ℂ) (N := 2) x s)
  have h1 := congrArg (sunNegligibleIdeal ℂ 2 x s).quotientFunctor.map h
  simp only [Functor.map_sub, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id] at h1
  exact ObjectProperty.hom_ext _ h1

/-- For a diagram with fewer than `N` rows and at most `l - N` columns, `l` the order of `s ^ 2`,
the Young morphism is idempotent and cuts out the object of the diagram: the fallback is not
reached. -/
theorem young_admissible {l : ℕ} (hl : orderOf (s ^ 2) = l) (μ : YoungDiagram)
    (h₁ : μ.colLen 0 < N) (h₂ : μ.rowLen 0 ≤ l - N) :
    μ ∈ completionLabels s ∧
    ∃ h : (show BraidRep.tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false])
          μ.cells.card ⟶ _ from youngMorphism x s _ μ) ≫ youngMorphism x s _ μ =
        youngMorphism x s _ μ,
      (young (k := k) (N := N) x s μ).obj = (sunNegligibleIdeal k N x s).quotientFunctor.obj
        (TensorCat.idempotentCompletion.mk _ _ h) :=
  have hμ := mem_completionLabels_of_reduced hl h₁ h₂
  have h := CouponSkeinCategory.youngMorphism_comp_self x s hl h₁ h₂
  ⟨hμ, h, young_obj x s hμ h⟩

/-- At `N = 2`, `K = 1` the object of the row of two cells is zero: its idempotent is negligible
and is killed by the purification. -/
theorem young_row_two_eq_zero :
    ∀ x s : ℂˣ, x ^ 2 = s⁻¹ → IsPrimitiveRoot x 12 →
      𝟙 (young (k := ℂ) (N := 2) x s (YoungDiagram.ofRowLens [2] (by decide))) = 0 :=
  fun _ _ hxs hx => id_young_row_two_eq_zero hxs hx

/-- For `μ` with fewer than `N` rows and at most `K` columns `μ†` is again one, and `μ†† = μ`. -/
theorem sunDual_admissible {N K : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 < N)
    (hK : μ.rowLen 0 ≤ K) :
    (YoungDiagram.sunDual N μ).colLen 0 < N ∧ (YoungDiagram.sunDual N μ).rowLen 0 ≤ K ∧
      YoungDiagram.sunDual N (YoungDiagram.sunDual N μ) = μ :=
  YoungDiagram.sunDual_admissible hμ hK

/-- For `N = 3` the dual of the box is a column of two boxes, that of `(2)` is `(2, 2)`, the hook
`(2, 1)` is its own dual and so is the empty diagram. -/
theorem sunDual_three :
    YoungDiagram.sunDual 3 (YoungDiagram.ofRowLens [1] (by decide)) =
        YoungDiagram.ofRowLens [1, 1] (by decide) ∧
      YoungDiagram.sunDual 3 (YoungDiagram.ofRowLens [2] (by decide)) =
        YoungDiagram.ofRowLens [2, 2] (by decide) ∧
      YoungDiagram.sunDual 3 (YoungDiagram.ofRowLens [2, 1] (by decide)) =
        YoungDiagram.ofRowLens [2, 1] (by decide) ∧
      YoungDiagram.sunDual 3 ⊥ = ⊥ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext1
  · simp only [YoungDiagram.sunDual,
      Homfly.YoungIdempotentTest.rowLen_eq_of (μ := YoungDiagram.ofRowLens [1] (by decide)) (i := 0)
        (a := 1) (by decide) (by decide)]
    decide
  · simp only [YoungDiagram.sunDual,
      Homfly.YoungIdempotentTest.rowLen_eq_of (μ := YoungDiagram.ofRowLens [2] (by decide)) (i := 0)
        (a := 2) (by decide) (by decide)]
    decide
  · simp only [YoungDiagram.sunDual,
      Homfly.YoungIdempotentTest.rowLen_eq_of (μ := YoungDiagram.ofRowLens [2, 1] (by decide)) (i := 0)
        (a := 2) (by decide) (by decide)]
    decide
  · simp [YoungDiagram.sunDual,
      Homfly.YoungIdempotentTest.rowLen_eq_of (μ := ⊥) (i := 0) (a := 0) (by simp) (by simp)]

/-- The twist of an upward point is the positive kink `x sᴺ`, the framing value `a v⁻¹`. -/
theorem twist_point :
    let P : SUNSkeinCategory k N x s := point x s
    (twist x s).hom.app P = ((x : k) * (s : k) ^ N) • 𝟙 P := by
  intro P
  let Q : completedCouponSkein k N x s :=
    TensorCat.idempotentCompletion.mk (CouponSkeinCategory.obj x s [false]) (𝟙 _)
      (Category.id_comp _)
  have h : (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)).hom.app Q =
      ((x : k) * (s : k) ^ N) • 𝟙 Q := Idempotents.Karoubi.Hom.ext
    (((Category.id_comp _).trans (CouponSkeinCategory.twist_point x s)) : _)
  have h1 := congrArg (sunNegligibleIdeal k N x s).quotientFunctor.map h
  rw [CategoryTheory.Functor.map_smul] at h1
  exact ObjectProperty.hom_ext _
    (h1.trans (congrArg (_ • ·) ((sunNegligibleIdeal k N x s).quotientFunctor.map_id Q)))

/-- A natural automorphism of the identity has the same scalar on isomorphic objects. -/
theorem app_eq_of_iso {D : Type*} [Category D] [Preadditive D] [Linear k D] (θ : 𝟭 D ≅ 𝟭 D) {Y P : D}
    (e : Y ≅ P) {c : k} (h : θ.hom.app P = c • 𝟙 P) : θ.hom.app Y = c • 𝟙 Y := by
  have h' : θ.hom.app Y ≫ e.hom = (c • 𝟙 Y) ≫ e.hom := by
    rw [show θ.hom.app Y ≫ e.hom = e.hom ≫ θ.hom.app P from (θ.hom.naturality e.hom).symm, h]
    simp
  exact (cancel_mono e.hom).1 h'

/-- The twist of the object of the box is `x sᴺ`. -/
theorem twist_box :
    (twist x s).hom.app (young (k := k) (N := N) x s (YoungDiagram.ofRowLens [1] (by decide))) =
      ((x : k) * (s : k) ^ N) •
        𝟙 (young (k := k) (N := N) x s (YoungDiagram.ofRowLens [1] (by decide))) :=
  app_eq_of_iso (twist x s) (youngBoxIso x s) (twist_point x s)

/-- At the parameters of the sources the object of a diagram of `Γ_{N,K}` is not zero and has only
scalar endomorphisms, every morphism to that of another diagram is zero, and its dual is the object
of `μ†`. -/
theorem young_source {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ ν : YoungDiagram}
    (hμ : μ ∈ YoungDiagram.admissible N K) (hν : ν ∈ YoungDiagram.admissible N K) :
    (𝟙 (young (k := ℂ) (N := N) x s μ) ≠ 0 ∧
        ∀ f : young (k := ℂ) (N := N) x s μ ⟶ young (k := ℂ) (N := N) x s μ,
          ∃ c : ℂ, f = c • 𝟙 (young (k := ℂ) (N := N) x s μ)) ∧
      (μ ≠ ν → ∀ f : young (k := ℂ) (N := N) x s μ ⟶ young (k := ℂ) (N := N) x s ν, f = 0) ∧
      Nonempty (((young (k := ℂ) (N := N) x s μ)ᘁ : SUNSkeinCategory ℂ N x s) ≅
        young x s (YoungDiagram.sunDual N μ)) :=
  ⟨exists_smul_id_young hN hK hxs hx hμ, fun h f => young_hom_eq_zero hN hK hxs hx hμ hν h f,
    nonempty_dual_young_iso hN hK hxs hx hμ⟩

/-- At the parameters of the sources every object is dominated by those of the diagrams of
`Γ_{N,K}`: the category with points labelled by `Γ_{N,K}` alone has the same completion. -/
theorem young_dominates {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    TensorCat.Dominates ℂ fun μ : YoungDiagram.admissible N K =>
      young (k := ℂ) (N := N) x s μ :=
  dominates_young hN hK hxs hx

/-- At the parameters of the sources every object is a direct summand of a finite direct sum of
objects of diagrams of `Γ_{N,K}`: the identity is a finite sum of composites through such objects.
So the labels outside `Γ_{N,K}` add nothing but summands of sums. -/
theorem young_summand {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) (X : SUNSkeinCategory ℂ N x s) :
    ∃ (n : ℕ) (μ : Fin n → YoungDiagram) (a : ∀ i, X ⟶ young (k := ℂ) (N := N) x s (μ i))
      (b : ∀ i, young (k := ℂ) (N := N) x s (μ i) ⟶ X),
      (∀ i, μ i ∈ YoungDiagram.admissible N K) ∧ ∑ i, a i ≫ b i = 𝟙 X := by
  obtain ⟨n, c, g, h⟩ :=
    (Submodule.mem_span_set'.1 (young_dominates hN hK x s hxs hx X X (𝟙 X)))
  choose j a b e using fun i => (g i).2
  refine ⟨n, fun i => (j i).1, fun i => c i • a i, b, fun i => (j i).2, ?_⟩
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [Linear.smul_comp, e i]

/-- Between two objects every morphism is the class of a combination of tangles with coupons cut
down by the idempotents of their rows, and such a combination gives zero exactly when it is
negligible: the morphism spaces of the sources. -/
theorem hom_eq_negligible_quotient (X Y : SUNSkeinCategory k N x s) :
    (∀ f : X ⟶ Y, ∃ g : X.obj.as ⟶ Y.obj.as,
        (sunNegligibleIdeal k N x s).quotientFunctor.map g = f.hom) ∧
      (∀ g : X.obj.as ⟶ Y.obj.as, ∃ f : X ⟶ Y,
        f.hom = (sunNegligibleIdeal k N x s).quotientFunctor.map g) ∧
      ∀ g : X.obj.as ⟶ Y.obj.as, ((sunNegligibleIdeal k N x s).quotientFunctor.map g = 0 ↔
        g ∈ (sunNegligibleIdeal k N x s).hom X.obj.as Y.obj.as) :=
  ⟨fun f => Quot.inductionOn f.hom fun g => ⟨g, rfl⟩, fun _ => ⟨ObjectProperty.homMk _, rfl⟩,
    fun g => TensorIdeal.quotientFunctor_map_eq_zero_iff _ g⟩

/-- Every object is isomorphic to a row of signed points labelled by the diagrams of `C_{N,K}`,
and every such row is an object. -/
theorem exists_iso_row (X : SUNSkeinCategory k N x s) :
    ∃ l : List (completionLabels s × Bool), Nonempty
      (X ≅ signedRow (fun μ : completionLabels s => young (k := k) (N := N) x s μ.1) l) := by
  obtain ⟨l, ⟨e⟩⟩ := X.property
  have key : ∀ m : List (completionLabels s × Bool), Nonempty
      ((signedRow (fun μ : completionLabels s => young (k := k) (N := N) x s μ.1) m).obj ≅
        signedRow (labelledPoint k N x s) m) := by
    intro m
    induction m with
    | nil => exact ⟨Iso.refl _⟩
    | cons p m ih =>
      obtain ⟨f⟩ := ih
      have g : (young (k := k) (N := N) x s p.1.1).obj ≅ labelledPoint k N x s p.1 :=
        eqToIso (congrArg ObjectProperty.FullSubcategory.obj (dif_pos p.1.2))
      obtain ⟨μ, b⟩ := p
      cases b
      · exact ⟨g ⊗ᵢ f⟩
      · let _ : ExactPairing (labelledPoint k N x s μ) (signedPoint (labelledPoint k N x s) (μ, true)) :=
          HasRightDual.exact (X := labelledPoint k N x s μ)
        exact ⟨rightDualIso (HasRightDual.exact (X := (young (k := k) (N := N) x s μ.1).obj))
          (exactPairingCongrLeft g) ⊗ᵢ f⟩
  obtain ⟨f⟩ := key l
  exact ⟨l, ⟨(isLabelled k N x s).isoMk (e ≪≫ f.symm)⟩⟩

/-- Every object of the completion by all idempotents is a retract of an object: the labelled
rows lose nothing but retracts. -/
theorem completion_retract (P : completedCouponSkein k N x s) :
    ∃ X : SUNSkeinCategory k N x s,
      Nonempty (Retract ((sunNegligibleIdeal k N x s).quotientFunctor.obj P) X.obj) :=
  exists_retract x s _

/-- At the parameters of the sources the labels are the diagrams with `μ₁ + μ₁^∨ ≤ N + K`, the
set `C_{N,K}`. -/
theorem completionLabels_eq_levelDiagrams {N K : ℕ} (hN : 2 ≤ N) (x s : kˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    completionLabels s = SkeinStructure.levelDiagrams N K := by
  have hs : IsPrimitiveRoot s (2 * (N + K)) := by
    rw [← inv_inv s, ← hxs]
    exact (hx.pow (by positivity) (by ring)).inv
  have hl : orderOf (s ^ 2) = N + K := ((hs.pow (by positivity) rfl).eq_orderOf).symm
  refine Set.ext fun μ => ⟨fun h => ?_, fun h => mem_completionLabels_of_le_orderOf
    (le_of_le_of_eq h hl.symm)⟩
  by_contra hlt
  have hlt : N + K < μ.rowLen 0 + μ.colLen 0 := not_le.1 hlt
  refine h (N + K) (by omega) hlt ?_
  have hp : ((s : k) ^ 2) ^ (N + K) = 1 := by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, hs.pow_eq_one, Units.val_one]
  have hne : (s : k) ^ 2 ≠ 1 := fun e => by
    have h2 := hs.eq_orderOf ▸ orderOf_le_of_pow_eq_one (n := 2) two_pos
      (show s ^ 2 = 1 from Units.ext (by simpa using e))
    omega
  have h := qnum_sq_eq s (N + K)
  rw [HeckeAlgebraB.ContentRep.qnum_natCast] at h
  have h1 := geom_sum_mul ((s * s : kˣ) : k) (N + K)
  rw [Units.val_mul, ← pow_two, hp, sub_self] at h1
  rw [Units.val_mul, ← pow_two,
    (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hne)] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (Units.ne_zero _)

/-- The framing values of the row and of the column of two boxes, `x⁴ s^(2N+2)` and `x⁴ s^(2N-2)`,
and their quantum dimensions `[N][N+1]/[2]` and `[N][N-1]/[2]`. -/
theorem young_two_values (hN : 0 < N) (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) :
    let row := young (k := k) (N := N) x s (YoungDiagram.ofRowLens [2] (by decide))
    let col := young (k := k) (N := N) x s (YoungDiagram.ofRowLens [1, 1] (by decide))
    (twist x s).hom.app row = ((x : k) ^ 4 * (s : k) ^ (2 * N + 2)) • 𝟙 _ ∧
      (twist x s).hom.app col =
        ((x : k) ^ 4 * ((s : k) ^ (2 * N) * ((s⁻¹ : kˣ) : k) ^ 2)) • 𝟙 _ ∧
      TensorCat.ribbonDim (twist (k := k) (N := N) x s) row =
        (QuantumGroup.qInt s N * QuantumGroup.qInt s ((N : ℤ) + 1) /
          ((s : k) + ((s⁻¹ : kˣ) : k))) • 𝟙 _ ∧
      TensorCat.ribbonDim (twist (k := k) (N := N) x s) col =
        (QuantumGroup.qInt s N * QuantumGroup.qInt s ((N : ℤ) - 1) /
          ((s : k) + ((s⁻¹ : kˣ) : k))) • 𝟙 _ :=
  ⟨twist_young_row_two x s h2, twist_young_column_two x s h2, ribbonDim_young_row_two x s hN h2,
    ribbonDim_young_column_two x s hN h2⟩

/-- Isomorphic objects have isomorphic right duals. -/
def rightDualIsoOfIso {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {Y P : C} (f : Y ≅ P) : (Pᘁ : C) ≅ Yᘁ where
  hom := rightAdjointMate f.hom
  inv := rightAdjointMate f.inv
  hom_inv_id := comp_rightAdjointMate.symm.trans
    ((congrArg rightAdjointMate f.inv_hom_id).trans rightAdjointMate_id)
  inv_hom_id := comp_rightAdjointMate.symm.trans
    ((congrArg rightAdjointMate f.hom_inv_id).trans rightAdjointMate_id)

/-- At `N = 3`, `K = 1` the box is not the dual of the upward point: its cell points upward. -/
theorem young_box_not_dual :
    ∀ x s : ℂˣ, x ^ 3 = s⁻¹ → IsPrimitiveRoot x 24 →
      let P : SUNSkeinCategory ℂ 3 x s := point x s
      IsEmpty (young (k := ℂ) (N := 3) x s (YoungDiagram.ofRowLens [1] (by decide)) ≅ (Pᘁ)) := by
  intro x s hxs hx P
  refine ⟨fun e => ?_⟩
  let box : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
  let col : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
  have hb : box ∈ YoungDiagram.admissible 3 1 :=
    ⟨by rw [Homfly.YoungIdempotentTest.rowLen_eq_of (μ := box) (i := 0) (a := 1) (by decide)
        (by decide)],
      by rw [Homfly.YoungIdempotentTest.colLen_eq_of (μ := box) (j := 0) (a := 1) (by decide)
        (by decide)]; norm_num⟩
  have hc : col ∈ YoungDiagram.admissible 3 1 :=
    ⟨by rw [Homfly.YoungIdempotentTest.rowLen_eq_of (μ := col) (i := 0) (a := 1) (by decide)
        (by decide)],
      by rw [Homfly.YoungIdempotentTest.colLen_eq_of (μ := col) (j := 0) (a := 2) (by decide)
        (by decide)]; norm_num⟩
  obtain ⟨⟨hne, -⟩, hzero, ⟨d⟩⟩ :=
    young_source (N := 3) (K := 1) (by norm_num) le_rfl x s hxs hx hb hc
  have hbc : YoungDiagram.sunDual 3 box = col := sunDual_three.1
  rw [hbc] at d
  let g := rightDualIsoOfIso (C := SUNSkeinCategory ℂ 3 x s) (youngBoxIso (k := ℂ) (N := 3) x s)
  have h0 := hzero (fun h => absurd (congrArg YoungDiagram.cells h) (by decide))
    (e ≪≫ g ≪≫ d).hom
  exact hne ((e ≪≫ g ≪≫ d).hom_inv_id.symm.trans (by rw [h0]; exact Limits.zero_comp))

/-- An object that is its double dual gives an object of the completion that is its double dual. -/
theorem karoubi_eq_bidual {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) (h : X = ((Xᘁ)ᘁ : C)) :
    (⟨X, 𝟙 X, Category.id_comp _⟩ : Idempotents.Karoubi C) =
      Idempotents.Karoubi.rightDualObj
        (Idempotents.Karoubi.rightDualObj ⟨X, 𝟙 X, Category.id_comp _⟩) :=
  Idempotents.Karoubi.ext h (by
    change 𝟙 X ≫ eqToHom h = eqToHom h ≫ rightAdjointMate (rightAdjointMate (𝟙 X))
    rw [rightAdjointMate_id, rightAdjointMate_id, Category.id_comp, Category.comp_id])

/-- The circle of an object of the completion is that of the object itself. -/
theorem karoubi_circle {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) (h : X = ((Xᘁ)ᘁ : C)) :
    let Q : Idempotents.Karoubi C := ⟨X, 𝟙 X, Category.id_comp _⟩
    Idempotents.Karoubi.Hom.f (η_ Q (Qᘁ) ≫
        ((show Q ⟶ ((Qᘁ)ᘁ : Idempotents.Karoubi C) from eqToHom (karoubi_eq_bidual X h)) ⊗ₘ
          𝟙 (Qᘁ)) ≫ ε_ (Qᘁ) ((Qᘁ)ᘁ)) =
      η_ X (Xᘁ) ≫ (eqToHom h ⊗ₘ 𝟙 (Xᘁ)) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  intro Q
  change (η_ X (Xᘁ) ≫ (𝟙 X ⊗ₘ rightAdjointMate (𝟙 X))) ≫
      (Idempotents.Karoubi.Hom.f (eqToHom (karoubi_eq_bidual X h)) ⊗ₘ rightAdjointMate (𝟙 X)) ≫
        (rightAdjointMate (rightAdjointMate (𝟙 X)) ⊗ₘ rightAdjointMate (𝟙 X)) ≫
          ε_ (Xᘁ) ((Xᘁ)ᘁ) = _
  rw [show Idempotents.Karoubi.Hom.f (eqToHom (karoubi_eq_bidual X h)) = 𝟙 X ≫ eqToHom h from
    Idempotents.Karoubi.eqToHom_f _]
  simp only [rightAdjointMate_id, id_tensorHom_id, Category.id_comp, Category.comp_id]
  exact congrArg (η_ X (Xᘁ) ≫ ·) (congrArg (_ ≫ ·) ((congrArg (fun g => (g ⊗ₘ 𝟙 (Xᘁ)) ≫
    ε_ (Xᘁ) ((Xᘁ)ᘁ)) (rightAdjointMate_id (X := (Xᘁ : C)))).trans
      ((congrArg (· ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)) (id_tensorHom_id _ _)).trans (Category.id_comp _))))

/-- The upward point is its double dual on the nose. -/
theorem point_eq_bidual :
    let P : SUNSkeinCategory k N x s := point x s
    P = ((Pᘁ)ᘁ : SUNSkeinCategory k N x s) :=
  ObjectProperty.FullSubcategory.ext (congrArg (sunNegligibleIdeal k N x s).quotientFunctor.obj
    (karoubi_eq_bidual (C := CouponSkeinCategory k N x s) (CouponSkeinCategory.obj x s [false])
      rfl))

/-- The coevaluation of the upward point followed by the evaluation of its dual closes up to a
circle, whose value is the quantum dimension `[N]`, with a plus sign. -/
theorem circle_value :
    let P : SUNSkeinCategory k N x s := point x s
    η_ P (Pᘁ) ≫ (eqToHom (point_eq_bidual x s) ⊗ₘ 𝟙 (Pᘁ)) ≫ ε_ (Pᘁ) ((Pᘁ)ᘁ) =
      QuantumGroup.qInt s N • 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) := by
  intro P
  let W : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let Q : completedCouponSkein k N x s :=
    TensorCat.idempotentCompletion.mk W (𝟙 W) (Category.id_comp _)
  have hQ : Q = ((Qᘁ)ᘁ : completedCouponSkein k N x s) :=
    karoubi_eq_bidual (C := CouponSkeinCategory k N x s) W rfl
  have key : η_ Q (Qᘁ) ≫ (eqToHom hQ ⊗ₘ 𝟙 (Qᘁ)) ≫ ε_ (Qᘁ) ((Qᘁ)ᘁ) =
      QuantumGroup.qInt s N • 𝟙 (𝟙_ (completedCouponSkein k N x s)) :=
    Idempotents.Karoubi.Hom.ext ((karoubi_circle (C := CouponSkeinCategory k N x s) W rfl).trans
      (Eq.trans (congrArg (η_ W (Wᘁ) ≫ ·) ((congrArg (· ≫ ε_ (Wᘁ) ((Wᘁ)ᘁ))
        (id_tensorHom_id W (Wᘁ))).trans (Category.id_comp _)))
        (CouponSkeinCategory.Test.circle_value (k := k) (N := N) x s)))
  have h := congrArg (sunNegligibleIdeal k N x s).quotientFunctor.map key
  rw [Functor.map_smul, Functor.map_comp, Functor.map_comp,
    TensorIdeal.quotientFunctor_map_tensorHom, eqToHom_map, CategoryTheory.Functor.map_id] at h
  refine ObjectProperty.hom_ext _ (Eq.trans ?_
    (h.trans (congrArg (_ • ·) ((sunNegligibleIdeal k N x s).quotientFunctor.map_id _))))
  have he : ∀ {A B : SUNSkeinCategory k N x s} (h : A = B),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    rintro A B rfl; rfl
  show _ ≫ ((eqToHom (point_eq_bidual x s)).hom ⊗ₘ _) ≫ _ = _
  rw [he]
  rfl

/-- The ribbon property: the twist is balanced with the braiding and compatible with the duals. -/
theorem twist_isRibbon : TensorCat.IsRibbon (twist (k := k) (N := N) x s) :=
  isRibbon_twist x s

/-- The quasi-idempotent `ỹ_μ = [hl(μ)] y_μ` squares to `[hl(μ)] ỹ_μ` in `H^{N,K}`. -/
theorem quasiIdempotent_sq (μ : YoungDiagram) (hμ : hookProduct s μ ≠ 0) :
    let W : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
    let Q : completedCouponSkein k N x s :=
      TensorCat.idempotentCompletion.mk (BraidRep.tensorPow W μ.cells.card) (𝟙 _)
        (Category.id_comp _)
    let t : Q ⟶ Q := hookProduct s μ •
      ⟨youngMorphism x s W μ, (Category.id_comp _).trans (Category.comp_id _)⟩
    (sunNegligibleIdeal k N x s).quotientFunctor.map t ≫
        (sunNegligibleIdeal k N x s).quotientFunctor.map t =
      hookProduct s μ • (sunNegligibleIdeal k N x s).quotientFunctor.map t := by
  intro W Q t
  have h : t ≫ t = hookProduct s μ • t := by
    refine Idempotents.Karoubi.Hom.ext ?_
    show (hookProduct s μ • youngMorphism x s W μ) ≫ (hookProduct s μ • youngMorphism x s W μ) =
      hookProduct s μ • (hookProduct s μ • youngMorphism x s W μ)
    rw [Linear.smul_comp, Linear.comp_smul, Homfly.youngMorphism_comp_self x s _ _
      (CouponSkeinCategory.crossing_point (k := k) (N := N) x s) rfl μ hμ]
  rw [← Functor.map_comp, h, CategoryTheory.Functor.map_smul]

/-- Blanchet's column corollary.  At the parameters of the sources the column `1^N` gives the unit
object: a band coloured by it may be twisted or moved across any other band, and a loop coloured
by it may be removed. -/
theorem column_trivial {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram} (h₁ : μ.colLen 1 = 0)
    (h₂ : μ.colLen 0 = N) :
    let V := young (k := ℂ) (N := N) x s μ
    Nonempty (V ≅ 𝟙_ (SUNSkeinCategory ℂ N x s)) ∧ (twist x s).hom.app V = 𝟙 V ∧
      (∀ X : SUNSkeinCategory ℂ N x s, (β_ X V).hom ≫ (β_ V X).hom = 𝟙 (X ⊗ V)) ∧
      TensorCat.ribbonDim (twist x s) V = 𝟙 (𝟙_ (SUNSkeinCategory ℂ N x s)) := by
  intro V
  obtain ⟨e⟩ := nonempty_young_column_iso_unit hN hK hxs hx h₁ h₂
  have hu := (twist_isRibbon (k := ℂ) (N := N) x s).1.app_unit
  refine ⟨⟨e⟩, ?_, fun X =>
      Pivotal.monodromy_eq_id_of_iso_right X e (Pivotal.monodromy_unit_right X),
    (TensorCat.ribbonDim_eq_of_iso _ e).trans (TensorCat.ribbonDim_unit _ hu)⟩
  rw [app_eq_of_iso (k := ℂ) (twist x s) e (c := 1) (by rw [hu, one_smul]), one_smul]

/-- The matrix of the Hopf link at `N = 2`, `K = 1`, on `∅` and the box, is `[[1, 1], [1, -1]]`:
it satisfies Blanchet's `S S̄ = ⟨Ω⟩ I` with `⟨Ω⟩ = 1 + [2]² = 2`, the closed formula
`-6 / (s - s⁻¹)²`. -/
theorem hopfInvariant_unitary_two :
    ∀ x s : ℂˣ, x ^ 2 = s⁻¹ → IsPrimitiveRoot x 12 →
      let S := hopfInvariant (k := ℂ) (N := 2) x s
      let B := YoungDiagram.ofRowLens [1] (by decide)
      S ⊥ ⊥ = 1 ∧ S ⊥ B = 1 ∧ S B ⊥ = 1 ∧ S B B = -1 ∧
        S ⊥ ⊥ * S ⊥ B + S ⊥ B * S B B = 0 ∧ S B ⊥ * S B ⊥ + S B B * S B B = 2 ∧
        ((s : ℂ) - ((s⁻¹ : ℂˣ) : ℂ)) ^ 2 * (1 + S ⊥ B ^ 2) = -6 := by
  intro x s hxs hx
  have h := id_unit_ne_zero_source (N := 2) (K := 1) le_rfl le_rfl hxs hx
  have hu := (twist_isRibbon (k := ℂ) (N := 2) x s).1.app_unit
  have h00 : hopfInvariant (k := ℂ) (N := 2) x s ⊥ ⊥ = 1 := by
    rw [hopfInvariant, young_bot, TensorCat.sPairing_unit_left, TensorCat.ribbonDim_unit _ hu]
    exact TensorCat.endScalar_id ℂ h
  have hz := hx.map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hx6 : (x : ℂ) ^ 6 = -1 :=
    (hz.pow (by norm_num) (show 12 = 6 * 2 by norm_num)).eq_neg_one_of_two_right
  have hi : ((s⁻¹ : ℂˣ) : ℂ) = (x : ℂ) ^ 2 := by rw [← hxs, Units.val_pow_eq_pow_val]
  have hsx : (s : ℂ) * (x : ℂ) ^ 2 = 1 := by rw [← hi, Units.mul_inv]
  have h12 : (x : ℂ) ^ 4 - (x : ℂ) ^ 2 + 1 = 0 := by
    have hx2 : (x : ℂ) ^ 2 + 1 ≠ 0 := fun h0 => by
      refine hz.pow_ne_one_of_pos_of_lt (by norm_num) (show 4 < 12 by norm_num) ?_
      change (x : ℂ) ^ 4 = 1
      linear_combination ((x : ℂ) ^ 2 - 1) * h0
    apply mul_left_cancel₀ hx2
    linear_combination hx6
  have hq : QuantumGroup.qInt s (2 : ℕ) = 1 := by
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, QuantumGroup.qInt_two, hi]
    grind
  have h0b : hopfInvariant (k := ℂ) (N := 2) x s ⊥ (YoungDiagram.ofRowLens [1] (by decide)) = 1 := by
    rw [hopfInvariant_bot_box x s h, hq]
  have hb0 : hopfInvariant (k := ℂ) (N := 2) x s (YoungDiagram.ofRowLens [1] (by decide)) ⊥ = 1 := by
    rw [hopfInvariant, TensorCat.sPairing_symm]
    exact h0b
  have hbb := hopfInvariant_box_two x s hxs hx
  refine ⟨h00, h0b, hb0, hbb, ?_, ?_, ?_⟩
  · rw [h00, h0b, hbb]; norm_num
  · rw [hb0, hbb]; norm_num
  · rw [h0b, hi]
    grind

end Homfly.SUNSkeinCategory.Test

namespace Supplements.SUNSkeinTest

open CategoryTheory Homfly Homfly.SUNSkeinCategory TangleB

universe w

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The objects of diagrams in `H^{N,K}` are those of Blanchet's completed category.  There the
morphisms from `μ` to `ν` are the `y_μ f y_ν`, for `f` from the row of points `□_μ` to the row
`□_ν`.  Such an `f` gives a morphism `T f` of `H^{N,K}`; all arise so, composites are those of the
completed category, and `T f = 0` exactly when `y_μ f y_ν` is negligible. -/
theorem young_hom :
    let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
    let E := fun μ : completionLabels s => BraidRep.tensorPow X μ.1.cells.card
    let y := fun μ : completionLabels s => (youngMorphism x s X μ.1 : E μ ⟶ E μ)
    ∃ T : ∀ μ ν : completionLabels s, (E μ ⟶ E ν) →ₗ[k]
        (young (k := k) (N := N) x s μ.1 ⟶ young (k := k) (N := N) x s ν.1),
      (∀ μ ν, Function.Surjective (T μ ν)) ∧
      (∀ μ ν (f : E μ ⟶ E ν), T μ ν f = 0 ↔ ∀ g : E ν ⟶ E μ,
        TensorCat.ribbonTrace (CouponSkeinCategory.twist x s) (y μ ≫ f ≫ y ν ≫ g) = 0) ∧
      (∀ μ, T μ μ (𝟙 _) = 𝟙 _) ∧
      ∀ μ ν ρ (f : E μ ⟶ E ν) (g : E ν ⟶ E ρ), T μ ν f ≫ T ν ρ g = T μ ρ (f ≫ y ν ≫ g) :=
  exists_hom_young x s

/-- **Endomorphisms.**  At the parameters of the sources the endomorphisms `y_μ f y_μ` of `μ` in
Blanchet's completed category are the multiples of `y_μ`, for `μ` in `Γ_{N,K}`, and only zero is
negligible among them.  So the quotient does not change them. -/
theorem young_end {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (x s : ℂˣ) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram}
    (hμ : μ ∈ YoungDiagram.admissible N K) :
    let X : CouponSkeinCategory ℂ N x s := CouponSkeinCategory.obj x s [false]
    let E := BraidRep.tensorPow X μ.cells.card
    let y : E ⟶ E := youngMorphism x s X μ
    ∀ f : E ⟶ E, (∃ c : ℂ, y ≫ f ≫ y = c • y) ∧
      ((∀ g : E ⟶ E,
        TensorCat.ribbonTrace (CouponSkeinCategory.twist x s) (y ≫ f ≫ y ≫ g) = 0) →
          y ≫ f ≫ y = 0) := by
  intro X E y f
  have hl : μ ∈ completionLabels s := by
    rw [Test.completionLabels_eq_levelDiagrams hN x s hxs hx]
    have h1 := hμ.1
    have h2 := hμ.2
    show μ.rowLen 0 + μ.colLen 0 ≤ N + K
    omega
  obtain ⟨a, rfl⟩ := exists_braidSumEnd_eq (CouponSkeinCategory.inclusion x s) (FT.of [false]) _ f
    (CouponSkeinCategory.Test.braids_span (two_pos.trans_le hN) _ _)
  have hc := YoungIdempotentTest.youngMorphism_primitive x s X
    (CouponSkeinCategory.map_crossing x s) μ a
  exact ⟨hc, youngMorphism_comp_comp_eq_zero x s hl
    (Test.young_source hN hK x s hxs hx hμ hμ).1.1 hc⟩

end Supplements.SUNSkeinTest

end
