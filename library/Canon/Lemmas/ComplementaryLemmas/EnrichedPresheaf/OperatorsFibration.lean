import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Generalized
import Canon.Lemmas.FoundationalLemmas.Cofinal.RightFibrationBaseChange
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.NerveHornUnique
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.NotSifted
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point

/-!
# The category of operators of a space is a left fibration

A map to the relative exponential of `q : V ⟶ B` and a space `S` is a map to `B` and a map to `S`
from the fibre product with `V`. So the relative exponential is a left fibration over `B` if `q` is
a right fibration, as left anodyne maps are stable under base change along right fibrations. The
category of operators of a space is of this kind.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.12.

## Main results

* `ComplementaryLemmas.RelativeExponential.leftFibrations_relativeExponential`
* `ComplementaryLemmas.leftFibrations_operatorsOnSpace`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

attribute [local instance] uliftCategory

noncomputable section

namespace ComplementaryLemmas

namespace RelativeExponential

variable {B K L V : SSet.{u}} (b : K ⟶ B) (q : V ⟶ B) {S : SSet.{u}}

/-- The fibre product of two maps, inside the product. -/
def fibreProduct : (K ⊗ V).Subcomplex where
  obj m := {x | b.app m x.1 = q.app m x.2}
  map f := fun x hx => by
    change b.app _ (K.map f x.1) = q.app _ (V.map f x.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg _ hx

/-- The fibre product is a pullback. -/
theorem isPullback_fibreProduct :
    IsPullback ((fibreProduct b q).ι ≫ fst _ _) ((fibreProduct b q).ι ≫ snd _ _) b q :=
  IsPullback.of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun x => x.2,
      fun _ _ h => Subtype.ext (Prod.ext h.1 h.2), fun x y h => ⟨⟨(x, y), h⟩, rfl, rfl⟩⟩

variable {b q}

open scoped Classical in
/-- The value of a map on the fibre product, where the pair belongs to it. -/
def partialValue (g : (fibreProduct b q : SSet.{u}) ⟶ S) {m : SimplexCategoryᵒᵖ} (a : K.obj m)
    (v : V.obj m) : Option (S.obj m) :=
  if h : b.app m a = q.app m v then some (g.app m ⟨(a, v), h⟩) else none

/-- The value at a pair of the fibre product. -/
theorem partialValue_of_eq (g : (fibreProduct b q : SSet.{u}) ⟶ S) {m : SimplexCategoryᵒᵖ}
    {a : K.obj m} {v : V.obj m} (h : b.app m a = q.app m v) :
    partialValue g a v = some (g.app m ⟨(a, v), h⟩) :=
  dif_pos h

/-- There is no value at other pairs. -/
theorem partialValue_of_ne (g : (fibreProduct b q : SSet.{u}) ⟶ S) {m : SimplexCategoryᵒᵖ}
    {a : K.obj m} {v : V.obj m} (h : b.app m a ≠ q.app m v) : partialValue g a v = none :=
  dif_neg h

/-- Simplices of the relative exponential with equal values are equal. -/
theorem exponential_ext {k : SimplexCategoryᵒᵖ} {x y : (relativeExponential q S).obj k}
    (h : x.1.1 = y.1.1) (h' : ∀ m f v, x.1.2 m f v = y.1.2 m f v) : x = y :=
  Subtype.ext (Prod.ext h (funext fun m => funext fun f => funext fun v => h' m f v))

/-- The map to the relative exponential that a map on the fibre product gives. -/
def exponentialLift (g : (fibreProduct b q : SSet.{u}) ⟶ S) : K ⟶ relativeExponential q S where
  app k := ↾fun a => ⟨(b.app k a, fun m f v => partialValue g (K.map f.op a) v),
    fun m f v => by
      have e : b.app m (K.map f.op a) = B.map f.op (b.app k a) := NatTrans.naturality_apply b _ _
      by_cases h : b.app m (K.map f.op a) = q.app m v
      · exact iff_of_true ((congrArg Option.isSome (partialValue_of_eq g h)).trans rfl)
          (e.symm.trans h)
      · exact iff_of_false (fun h' => Bool.false_ne_true
          ((congrArg Option.isSome (partialValue_of_ne g h)).symm.trans h'))
          fun h' => h (e.trans h'),
    fun m m' θ f v s h => by
      have e : K.map (θ.unop ≫ f).op a = K.map θ (K.map f.op a) :=
        Functor.map_comp_apply K f.op θ a
      by_cases h₁ : b.app m (K.map f.op a) = q.app m v
      · have h₂ : b.app m' (K.map θ (K.map f.op a)) = q.app m' (V.map θ v) :=
          (NatTrans.naturality_apply b θ _).trans ((congrArg (B.map θ) h₁).trans
            (NatTrans.naturality_apply q θ v).symm)
        have hs : g.app m ⟨(K.map f.op a, v), h₁⟩ = s :=
          Option.some.inj ((partialValue_of_eq g h₁).symm.trans h)
        exact (congrArg (partialValue g · (V.map θ v)) e).trans ((partialValue_of_eq g h₂).trans
          (congrArg some ((NatTrans.naturality_apply g θ _).trans (congrArg (S.map θ) hs))))
      · exact absurd ((partialValue_of_ne g h₁).symm.trans h) (by simp)⟩
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun a => exponential_ext
    (NatTrans.naturality_apply b θ a) fun m f v =>
      congrArg (partialValue g · v) (Functor.map_comp_apply K θ f.op a).symm

/-- The value of a map to the relative exponential exists exactly on the fibre product. -/
theorem isSome_value (σ : K ⟶ relativeExponential q S) (hσ : ∀ m (a : K.obj m),
    (σ.app m a).1.1 = b.app m a) {m : SimplexCategoryᵒᵖ} (a : K.obj m) (v : V.obj m) :
    ((σ.app m a).1.2 m (𝟙 m.unop) v).isSome ↔ b.app m a = q.app m v := by
  refine ((σ.app m a).2.1 m (𝟙 m.unop) v).trans (iff_of_eq (congrArg (· = q.app m v) ?_))
  exact (Functor.map_id_apply B _ _).trans (hσ m a)

/-- The values of a map to the relative exponential at an operator. -/
theorem value_map (σ : K ⟶ relativeExponential q S) {k m : SimplexCategoryᵒᵖ} (a : K.obj k)
    (f : m.unop ⟶ k.unop) (v : V.obj m) :
    (σ.app m (K.map f.op a)).1.2 m (𝟙 m.unop) v = (σ.app k a).1.2 m f v :=
  (congrArg (fun z : (relativeExponential q S).obj m => z.1.2 m (𝟙 m.unop) v)
    (NatTrans.naturality_apply σ f.op a)).trans
      (congrArg (fun g => (σ.app k a).1.2 m g v) (Category.id_comp f))

/-- The map on the fibre product that a map to the relative exponential gives. -/
def exponentialTranspose (σ : K ⟶ relativeExponential q S) (hσ : ∀ m (a : K.obj m),
    (σ.app m a).1.1 = b.app m a) : (fibreProduct b q : SSet.{u}) ⟶ S where
  app m := ↾fun x => ((σ.app m x.1.1).1.2 m (𝟙 m.unop) x.1.2).get
    ((isSome_value σ hσ _ _).2 x.2)
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun x => by
    refine Option.some.inj ((Option.some_get _).trans ?_)
    refine (value_map σ x.1.1 θ.unop _).trans ?_
    refine (congrArg (fun g => (σ.app m x.1.1).1.2 m' g (V.map θ x.1.2))
      (Category.comp_id θ.unop).symm).trans ?_
    exact (σ.app m x.1.1).2.2 m m' θ (𝟙 _) x.1.2 _ (Option.some_get _).symm

/-- A map to the relative exponential comes from its transpose. -/
theorem exponentialLift_transpose (σ : K ⟶ relativeExponential q S) (hσ : ∀ m (a : K.obj m),
    (σ.app m a).1.1 = b.app m a) : exponentialLift (exponentialTranspose σ hσ) = σ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
    exponential_ext (hσ k a).symm fun m f v => ?_)
  change partialValue _ (K.map f.op a) v = _
  refine Eq.trans ?_ (value_map σ a f v)
  by_cases h : b.app m (K.map f.op a) = q.app m v
  · exact (partialValue_of_eq _ h).trans (Option.some_get _)
  · exact (partialValue_of_ne _ h).trans (Option.not_isSome_iff_eq_none.1
      fun h' => h ((isSome_value σ hσ _ _).1 h')).symm

/-- The restriction of a fibre product along a map. -/
def fibreProductMap (j : L ⟶ K) (b : K ⟶ B) (q : V ⟶ B) :
    (fibreProduct (j ≫ b) q : SSet.{u}) ⟶ fibreProduct b q where
  app m := ↾fun x => ⟨(j.app m x.1.1, x.1.2), x.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (congrArg (fun a => (a, V.map θ x.1.2)) (NatTrans.naturality_apply j θ x.1.1))

/-- The restriction of a fibre product is a base change. -/
theorem isPullback_fibreProductMap (j : L ⟶ K) (b : K ⟶ B) (q : V ⟶ B) :
    IsPullback (fibreProductMap j b q) ((fibreProduct (j ≫ b) q).ι ≫ fst _ _)
      ((fibreProduct b q).ι ≫ fst _ _) j :=
  .of_right (h₁₁ := fibreProductMap j b q) (v₁₁ := (fibreProduct (j ≫ b) q).ι ≫ fst _ _)
    (isPullback_fibreProduct (j ≫ b) q).flip rfl (isPullback_fibreProduct b q).flip

/-- The restriction of a map to the relative exponential. -/
theorem comp_exponentialLift (j : L ⟶ K) (g : (fibreProduct b q : SSet.{u}) ⟶ S) :
    j ≫ exponentialLift g = exponentialLift (fibreProductMap j b q ≫ g) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
    exponential_ext (q := q) (S := S) ?_ fun m f v => ?_)
  · rfl
  · exact congrArg (partialValue g · v) (NatTrans.naturality_apply j f.op a).symm

/-- **The relative exponential of a right fibration and a space is a left fibration.** -/
theorem leftFibrations_relativeExponential (hq : InfinityCat.IsRightFibration q) [KanComplex S]
    {r : relativeExponential q S ⟶ B} (hr : ∀ k x, r.app k x = x.1.1) : leftFibrations r := by
  rintro _ _ _ ⟨i, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  have hσ (m) (a) : (σ.app m a).1.1 = (Subcomplex.ι _ ≫ τ).app m a :=
    (hr m _).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) a)
  have hj := FoundationalLemmas.Cofinal.leftAnodyne_of_isPullback_horn hn
    (FoundationalLemmas.Cofinal.isRightFibration_of_isPullback (isPullback_fibreProduct τ q).flip hq)
    (isPullback_fibreProductMap _ τ q)
  have := hj _ (InfinityFoundations.leftFibrations_toPoint S)
  have sq' : CommSq (exponentialTranspose σ hσ) (fibreProductMap _ τ q)
    (stdSimplex.isTerminalObj₀.from S) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨⟨⟨exponentialLift sq'.lift, ?_, ?_⟩⟩⟩
  · rw [comp_exponentialLift, sq'.fac_left, exponentialLift_transpose]
  · exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => hr k _)

/-- The positions in the objects of `Δᵒᵖ` are a right fibration over `Δᵒᵖ`. -/
theorem isRightFibration_positions : InfinityCat.IsRightFibration
    (uliftFunctor.{u}.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)) := by
  let P : ULift.{u} (forget SimplexCategory).Elementsᵒᵖ ⥤ ULift.{u} SimplexCategoryᵒᵖ :=
    ULift.downFunctor ⋙ (CategoryOfElements.π (forget SimplexCategory)).op ⋙ ULift.upFunctor
  have hP : InfinityCat.IsRightFibration (nerveMap P) := by
    refine FoundationalLemmas.SiftedCategory.isRightFibration_nerveMap_of_existsUnique P
      (fun a S f => ?_) fun {a b} φ c g w hw => ?_
    · let φ : a.down.unop ⟶
        (⟨S.down.unop, f.unop a.down.unop.2⟩ : (forget SimplexCategory).Elements) := ⟨f.unop, rfl⟩
      exact ⟨⟨op _⟩, φ.op, Functor.IsHomLift.map (p := P) (b := a) φ.op⟩
    · have hw' : φ.unop.1 ≫ w.unop = g.unop.1 := congrArg Quiver.Hom.unop hw
      let χ : b.down.unop ⟶ c.down.unop := ⟨w.unop,
        (congrArg ((forget SimplexCategory).map w.unop) φ.unop.2).symm.trans
          ((congrArg (fun f => (forget SimplexCategory).map f a.down.unop.2) hw').trans g.unop.2)⟩
      refine ⟨χ.op, ⟨rfl, Quiver.Hom.unop_inj (Subtype.ext hw')⟩, fun χ' h => ?_⟩
      exact Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.unop h.1))
  refine (InfinityCat.isRightFibration_iff_rlp _).2
    ((MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk
      ⟨nerveULiftInv _, nerveULiftHom _, nerveULiftInv_hom _, rfl⟩
      ⟨nerveULiftInv _, nerveULiftHom _, nerveULiftInv_hom _, rfl⟩
      (nerveULiftInv_nerveMap _))).2 ((InfinityCat.isRightFibration_iff_rlp _).1 hP))

end RelativeExponential

/-- **The category of operators of a space is a left fibration over `Δᵒᵖ`.** -/
theorem leftFibrations_operatorsOnSpace (S : SSet.{u}) [KanComplex S] :
    leftFibrations (operatorsOnSpace S) :=
  RelativeExponential.leftFibrations_relativeExponential
    RelativeExponential.isRightFibration_positions fun _ _ => rfl

/-- The category of operators of a small space is small. -/
theorem small_operatorsOnSpace {S : SSet.{u}} (hS : ∀ n, Small.{w} (S.obj n))
    (n : SimplexCategoryᵒᵖ) : Small.{w} ((relativeExponential (uliftFunctor.{u}.map (nerveMap
      (CategoryOfElements.π (forget SimplexCategory)).op)) S).obj n) := by
  have (m : SimplexCategoryᵒᵖ) : Small.{w} (Option (S.obj m)) :=
    have := hS m
    small_map (Equiv.optionEquivSumPUnit (S.obj m))
  have h₁ : Small.{w} (deltaOpNerve.{u}.obj n) := small_ulift _
  have h₂ (m : SimplexCategoryᵒᵖ) : Small.{w} ((uliftFunctor.{u}.obj
    (nerve (forget SimplexCategory).Elementsᵒᵖ)).obj m) := small_ulift _
  exact small_of_injective (β := deltaOpNerve.{u}.obj n × ((m : SimplexCategoryᵒᵖ) →
    (m.unop ⟶ n.unop) → (uliftFunctor.{u}.obj (nerve (forget SimplexCategory).Elementsᵒᵖ)).obj m →
      Option (S.obj m))) Subtype.val_injective

end ComplementaryLemmas

end
