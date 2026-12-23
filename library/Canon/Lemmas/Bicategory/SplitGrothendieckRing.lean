/-
The split Grothendieck ring of a bicategory through its split Grothendieck category.
-/
import Canon.CategoryTheory.Bicategory.GradedSplitGrothendieckRing
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.SharedLemmasB.GradedSplitK0

/-!
# The split Grothendieck ring and the split Grothendieck category

Let `B` be a bicategory whose categories of 1-morphisms have finite direct sums and images of
idempotents.  Completing them changes nothing, so the groups of morphisms of
`SplitGrothendieck B` are the split Grothendieck groups of the categories of 1-morphisms.  If these
categories have grading shifts that commute with composition, the groups are the summands of
`GradedSplitGrothendieckRing B`, and the product of the ring is the composition of the category.

## Main results

* `CategoryTheory.Bicategory.SplitGrothendieck.exists_splitK0_equiv`: the groups of morphisms.
* `CategoryTheory.Bicategory.SplitGrothendieck.exists_gradedSplitGrothendieckRing_equiv`: the
  product of the split Grothendieck ring is composition in the split Grothendieck category.
-/

open CategoryTheory.Idempotents CategoryTheory.Limits KTheory

universe w v u

namespace CategoryTheory.Bicategory.SplitGrothendieck

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
  [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

/-- If the category of 1-morphisms from `a` to `b` has finite direct sums and images of
idempotents, its split Grothendieck group is the group of morphisms from `a` to `b` of the split
Grothendieck category; the class of a 1-morphism corresponds to its class. -/
theorem exists_splitK0_equiv (a b : B) :
    ∃ φ : SplitK0 (a ⟶ b) ≃+ ((mk a : SplitGrothendieck B) ⟶ mk b),
      ∀ f : a ⟶ b, φ (SplitK0.of f) = classOf f := by
  have : (Mat_.embedding (a ⟶ b)).EssSurj := ⟨fun M =>
    ⟨⨁ M.X, ⟨(Mat_.embedding (a ⟶ b)).mapBiproduct M.X ≪≫ M.isoBiproductEmbedding.symm⟩⟩⟩
  have : (Mat_.embedding (a ⟶ b)).IsEquivalence := { }
  have : IsIdempotentComplete (Mat_ (a ⟶ b)) :=
    Equivalence.isIdempotentComplete (Mat_.embedding (a ⟶ b)).asEquivalence inferInstance
  let e : (a ⟶ b) ≌ Karoubi (Mat_ (a ⟶ b)) :=
    (Mat_.embedding (a ⟶ b) ⋙ toKaroubi (Mat_ (a ⟶ b))).asEquivalence
  have : e.functor.Additive := by
    change (Mat_.embedding (a ⟶ b) ⋙ toKaroubi (Mat_ (a ⟶ b))).Additive
    infer_instance
  have h₁ : (SplitK0.map e.inverse).comp (SplitK0.map e.functor) = AddMonoidHom.id _ := by
    rw [← SplitK0.map_comp, SplitK0.map_congr e.unitIso.symm, SplitK0.map_id]
  have h₂ : (SplitK0.map e.functor).comp (SplitK0.map e.inverse) = AddMonoidHom.id _ := by
    rw [← SplitK0.map_comp, SplitK0.map_congr e.counitIso, SplitK0.map_id]
  refine ⟨AddMonoidHom.toAddEquiv _ _ h₁ h₂, fun f => ?_⟩
  change SplitK0.map e.functor (SplitK0.of f) = _
  rw [SplitK0.map_of, classOf, classOfIdem]
  exact congrArg SplitK0.of (Karoubi.ext rfl (by change 𝟙 _ ≫ _ = _; simp))

variable [∀ a b : B, HasShift (a ⟶ b) ℤ] [∀ (a b : B) (n : ℤ), (shiftFunctor (a ⟶ b) n).Additive]
  [Fact (CompCommShift B)]

open GradedSplitGrothendieckRing in
/-- The split Grothendieck ring is the direct sum of the groups of morphisms of the split
Grothendieck category, and the product of two classes of the ring is their composite in the
category, the second factor applied first. -/
theorem exists_gradedSplitGrothendieckRing_equiv :
    ∃ φ : ∀ a b : B, GradedSplitGrothendieckGroup (a ⟶ b) ≃+
        ((mk a : SplitGrothendieck B) ⟶ mk b),
      (∀ (a b : B) (f : a ⟶ b), φ a b (GradedSplitGrothendieckGroup.of f) = classOf f) ∧
      ∀ (a b c : B) (x : GradedSplitGrothendieckGroup (a ⟶ b))
        (y : GradedSplitGrothendieckGroup (b ⟶ c)),
        ι b c y * ι a b x = ι a c ((φ a c).symm (φ a b x ≫ φ b c y)) := by
  choose ψ hψ using exists_splitK0_equiv (B := B)
  let φ (a b : B) := (SharedLemmasB.GradedSplitK0.equiv (a ⟶ b)).toAddEquiv.trans (ψ a b)
  have hφ (a b : B) (f : a ⟶ b) : φ a b (GradedSplitGrothendieckGroup.of f) = classOf f :=
    (congrArg (ψ a b) (SharedLemmasB.GradedSplitK0.equiv_of f)).trans (hψ a b f)
  refine ⟨φ, hφ, fun a b c x y => ?_⟩
  have h : φ a c (comp a b c x y) = φ a b x ≫ φ b c y := by
    have key {a b : B} {p : GradedSplitGrothendieckGroup (a ⟶ b) → Prop}
        (of : ∀ f : a ⟶ b, p (GradedSplitGrothendieckGroup.of f)) (zero : p 0)
        (add : ∀ x y, p x → p y → p (x + y)) (neg : ∀ x, p x → p (-x))
        (x : GradedSplitGrothendieckGroup (a ⟶ b)) : p x :=
      AddSubgroup.closure_induction (p := fun x _ => p x) (by rintro _ ⟨f, rfl⟩; exact of f) zero
        (fun x y _ _ => add x y) (fun x _ => neg x)
        (GradedSplitGrothendieckGroup.closure_range_of.ge (AddSubgroup.mem_top x))
    induction x using key with
    | of f =>
      induction y using key with
      | of g => rw [comp_of_of, hφ, hφ, hφ, classOf_comp]
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | neg y hy => simp [hy]
    | zero => simp
    | add x z hx hz => simp [hx, hz]
    | neg x hx => simp [hx]
  rw [← h, AddEquiv.symm_apply_apply]
  exact (mulHom_ι_ι y x).trans (mulComponent_self y x)

end CategoryTheory.Bicategory.SplitGrothendieck
