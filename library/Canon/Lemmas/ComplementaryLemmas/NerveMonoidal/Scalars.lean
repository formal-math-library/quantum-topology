/-
Associators and unitors given by scalars, on the nerve of a one-object category.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Laws
import Canon.Lemmas.TensorCat.SingleObjAction

/-!
# Associators and unitors given by scalars

A commutative group `A` is the group of endomorphisms of the only object of a monoidal category.  On
the nerve of this category each element of `A` gives a homotopy of associativity and homotopies of
unitality for the tensor product, all of them invertible.  The laws of a tensor product and of an
action determine them: the associator has to be the identity.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.scalarAssociator`, `scalarLeftUnitor`, `scalarRightUnitor`: the
  homotopies.
* `ComplementaryLemmas.NerveMonoidal.actionLaws_scalar_iff`: when they satisfy the laws.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat

namespace ComplementaryLemmas.NerveMonoidal

attribute [local instance] SingleObj.commMonoidalCategory

variable {A : Type u} [CommGroup A]

/-- An element of a commutative group as an automorphism of the identity functor of its one-object
category. -/
def scalar (a : A) : 𝟭 (SingleObj A) ≅ 𝟭 (SingleObj A) :=
  NatIso.ofComponents (fun _ => (Groupoid.isoEquivHom _ _).symm a) fun f => mul_comm a f

/-- The homotopy of associativity with a given component. -/
noncomputable def scalarAssociator (a : A) : Homotopy
    ((α_ (nerve (SingleObj A)) (nerve (SingleObj A)) (nerve (SingleObj A))).inv ≫
      nerveTensor (SingleObj A) ▷ nerve (SingleObj A) ≫ nerveTensor (SingleObj A))
    (nerve (SingleObj A) ◁ nerveTensor (SingleObj A) ≫ nerveTensor (SingleObj A)) :=
  natHomotopy (tripleMap _ _ _) (associatorNatIso (SingleObj A) ≪≫
    Functor.isoWhiskerLeft (rightAssocTensor _) (scalar a)).hom rfl rfl

/-- The homotopy of left unitality with a given component. -/
noncomputable def scalarLeftUnitor (a : A) :
    Homotopy (lift (const (nerveUnit (SingleObj A))) (𝟙 _) ≫ nerveTensor (SingleObj A))
      (𝟙 (nerve (SingleObj A))) :=
  natHomotopy (𝟙 _) (leftUnitorNatIso (SingleObj A) ≪≫ scalar a).hom
    (nerveMap_tensorUnitLeft _) rfl

/-- The homotopy of right unitality with a given component. -/
noncomputable def scalarRightUnitor (a : A) :
    Homotopy (lift (𝟙 _) (const (nerveUnit (SingleObj A))) ≫ nerveTensor (SingleObj A))
      (𝟙 (nerve (SingleObj A))) :=
  natHomotopy (𝟙 _) (rightUnitorNatIso (SingleObj A) ≪≫ scalar a).hom
    (nerveMap_tensorUnitRight _) rfl

section Components

variable {K : SSet.{u}} {k : K _⦋0⦌}

/-- The element of the group that belongs to an edge of the nerve. -/
def edgeValue (x : (nerve (SingleObj A)) _⦋1⦌) : A :=
  ComposableArrows.hom x

theorem eq_mk₁ (x : (nerve (SingleObj A)) _⦋1⦌) :
    x = ComposableArrows.mk₁ (X₀ := SingleObj.star A) (X₁ := SingleObj.star A) (edgeValue x) :=
  ComposableArrows.ext₁ rfl rfl ((mul_one _).trans (one_mul _)).symm

theorem edgeValue_tensor (s t : K ⊗ Δ[1] ⟶ nerve (SingleObj A)) :
    edgeValue (componentAt (lift s t ≫ nerveTensor (SingleObj A)) k) =
      edgeValue (componentAt s k) * edgeValue (componentAt t k) :=
  rfl

theorem edgeValue_fst (a : K ⟶ nerve (SingleObj A)) :
    edgeValue (componentAt (fst K Δ[1] ≫ a) k) = 1 := by
  refine (congrArg edgeValue (σ_naturality_apply a 0 k)).trans ?_
  exact (a.app _ k).map_id _

theorem edgeValue_scalarAssociator (a : A)
    (p : K ⟶ nerve (SingleObj A) ⊗ nerve (SingleObj A) ⊗ nerve (SingleObj A)) :
    edgeValue (componentAt (p ▷ Δ[1] ≫ (scalarAssociator a).h) k) = a :=
  (congrArg edgeValue ((componentAt_whisker _ p rfl).trans
    (natHomotopy_component ..))).trans (mul_one a)

theorem edgeValue_scalarLeftUnitor (a : A) (p : K ⟶ nerve (SingleObj A)) :
    edgeValue (componentAt (p ▷ Δ[1] ≫ (scalarLeftUnitor a).h) k) = a :=
  (congrArg edgeValue ((componentAt_whisker _ p rfl).trans
    (natHomotopy_component ..))).trans (mul_one a)

theorem edgeValue_scalarRightUnitor (a : A) (p : K ⟶ nerve (SingleObj A)) :
    edgeValue (componentAt (p ▷ Δ[1] ≫ (scalarRightUnitor a).h) k) = a :=
  (congrArg edgeValue ((componentAt_whisker _ p rfl).trans
    (natHomotopy_component ..))).trans (mul_one a)

/-- The element of a composite is the product. -/
theorem edgeValue_of_isComposite {r s t : K ⊗ Δ[1] ⟶ nerve (SingleObj A)}
    (h : IsCompositeTransformation r s t) : edgeValue (componentAt t k) =
      edgeValue (componentAt r k) * edgeValue (componentAt s k) :=
  (congrArg edgeValue (componentAt_of_isComposite h (eq_mk₁ _) (eq_mk₁ _))).trans (mul_comm _ _)

theorem isComposite_of_edgeValue {r s t : K ⊗ Δ[1] ⟶ nerve (SingleObj A)} (h : ι₁ ≫ r = ι₀ ≫ s)
    (h₀ : ι₀ ≫ t = ι₀ ≫ r) (h₁ : ι₁ ≫ t = ι₁ ≫ s) (hc : ∀ k : K _⦋0⦌, edgeValue (componentAt t k) =
      edgeValue (componentAt r k) * edgeValue (componentAt s k)) :
    IsCompositeTransformation r s t :=
  isComposite_of_components h h₀ h₁ fun k => ⟨_, _, _, _, _, eq_mk₁ _, eq_mk₁ _,
    (eq_mk₁ _).trans (congrArg ComposableArrows.mk₁ ((hc k).trans (mul_comm _ _)))⟩

end Components

/-- **The laws determine the scalars.**  By the pentagon `a` is the identity, and the triangle gives
the right unitor. -/
theorem actionLaws_scalar_iff (a r b l : A) :
    ActionLaws (scalarAssociator a) (scalarRightUnitor r) (scalarAssociator b)
      (scalarLeftUnitor l) ↔ a = 1 ∧ r = b * l := by
  constructor
  · intro h
    obtain ⟨p, q, s, hp, hp', hq, hq', hs, hs', e⟩ := h.pentagon (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
    obtain ⟨t, ht, ht', e'⟩ := h.triangle (𝟙 _) (𝟙 _)
    have h₁ := edgeValue_of_isComposite (k := nerveUnit (SingleObj A)) ⟨p, hp, hp', rfl⟩
    have h₂ := edgeValue_of_isComposite (k := nerveUnit (SingleObj A)) ⟨q, hq, hq', rfl⟩
    have h₃ := edgeValue_of_isComposite (k := nerveUnit (SingleObj A)) ⟨s, hs, hs', e⟩
    have h₄ := edgeValue_of_isComposite (k := nerveUnit (SingleObj A)) ⟨t, ht, ht', e'⟩
    simp only [edgeValue_tensor, edgeValue_fst, edgeValue_scalarAssociator,
      edgeValue_scalarLeftUnitor, edgeValue_scalarRightUnitor, mul_one, one_mul] at h₁ h₂ h₃ h₄
    rw [h₁, h₃, mul_assoc, eq_comm, mul_eq_right] at h₂
    exact ⟨h₂, h₄⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro K a₁ a₂ a₃ m
      obtain ⟨u, ⟨p, hp, hp', rfl⟩, u₀, u₁⟩ := exists_isComposite
        (r := lift (lift a₁ (lift a₂ a₃) ▷ Δ[1] ≫ (scalarAssociator (1 : A)).h)
          (fst K Δ[1] ≫ m) ≫ nerveTensor _)
        (s := lift a₁ (lift (lift a₂ a₃ ≫ nerveTensor _) m) ▷ Δ[1] ≫ (scalarAssociator b).h)
        (by simp [comp_lift_assoc])
      obtain ⟨v, ⟨q, hq, hq', rfl⟩, v₀, v₁⟩ := exists_isComposite (r := K ◁ stdSimplex.δ 1 ≫ p)
        (s := lift (fst K Δ[1] ≫ a₁) (lift a₂ (lift a₃ m) ▷ Δ[1] ≫ (scalarAssociator b).h) ≫
          nerveTensor _) (by rw [u₁]; simp [comp_lift_assoc])
      obtain ⟨s, hs, hs', h⟩ := isComposite_of_edgeValue
        (r := lift (lift a₁ a₂ ≫ nerveTensor _) (lift a₃ m) ▷ Δ[1] ≫ (scalarAssociator b).h)
        (s := lift a₁ (lift a₂ (lift a₃ m ≫ nerveTensor _)) ▷ Δ[1] ≫ (scalarAssociator b).h)
        (t := K ◁ stdSimplex.δ 1 ≫ q)
        (by simp) (by rw [v₀, u₀]; simp [comp_lift_assoc]) (by rw [v₁]; simp [comp_lift_assoc])
        fun k => by
          rw [edgeValue_of_isComposite ⟨q, hq, hq', rfl⟩,
            edgeValue_of_isComposite ⟨p, hp, hp', rfl⟩]
          simp [edgeValue_tensor, edgeValue_fst, edgeValue_scalarAssociator]
      exact ⟨p, q, s, hp, hp', hq, hq', hs, hs', h⟩
    · intro K a₁ m
      exact isComposite_of_edgeValue
        (r := lift a₁ (lift (const (nerveUnit _)) m) ▷ Δ[1] ≫ (scalarAssociator b).h)
        (s := lift (fst K Δ[1] ≫ a₁) (m ▷ Δ[1] ≫ (scalarLeftUnitor l).h) ≫ nerveTensor _)
        (t := lift (a₁ ▷ Δ[1] ≫ (scalarRightUnitor (b * l)).h) (fst K Δ[1] ≫ m) ≫ nerveTensor _)
        (by simp [comp_lift_assoc]) (by simp [comp_lift_assoc]) (by simp [comp_lift_assoc])
        fun k => by
          simp [edgeValue_tensor, edgeValue_fst, edgeValue_scalarAssociator,
            edgeValue_scalarLeftUnitor, edgeValue_scalarRightUnitor]

end ComplementaryLemmas.NerveMonoidal
