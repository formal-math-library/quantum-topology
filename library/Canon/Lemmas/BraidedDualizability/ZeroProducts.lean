/-
Deligne–Kelly products and products of bimodule categories with a factor that has only zero
objects.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.PrTensor.ZeroTensor
import Canon.PrTensor.ExternalProduct

/-!
# Products with a zero factor

* `BraidedDualizability.isDeligneKellyProduct_of_isZero`: a functor of two variables into a
  category with only zero objects is a Deligne–Kelly product when one of the two factors has
  only zero objects.
* `BraidedDualizability.zeroProductLeft`, `BraidedDualizability.zeroProductRight`: the zero
  tensor category as a product of itself with any tensor category.
* `BraidedDualizability.externalProductOfIsZero`: a bimodule category with only zero objects as
  a product of bimodule categories one of which has only zero objects.
* `BraidedDualizability.isAssociatedProduct_of_isZero`,
  `BraidedDualizability.isRightUnitProduct_of_isZero`,
  `BraidedDualizability.isLeftUnitProduct_of_isZero`: the relations between presentations hold
  on categories with only zero objects.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

section Product

variable {M N P : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [Category.{u} N] [Preadditive N] [Linear k N] [Category.{u} P] [Preadditive P] [Linear k P]
  [IsLocallyPresentable.{u} P]

/-- A functor of two variables into a category with only zero objects exhibits it as a
Deligne–Kelly product when one of the factors has only zero objects. -/
theorem isDeligneKellyProduct_of_isZero (T : M ⥤ N ⥤ P) (hP : ∀ p : P, IsZero p)
    (h : (∀ m : M, IsZero m) ∨ ∀ n : N, IsZero n) : IsDeligneKellyProduct k T where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := PrTensorLemmas.isCocontinuousBilinear_of_subsingleton_hom
    (fun x _ => ⟨fun f g => (hP x).eq_of_src f g⟩) T
  isEquivalence L _ _ _ _ := by
    have hz : ∀ F : (cocontinuousBilinear k M N L).FullSubcategory, ∀ m n,
        IsZero ((F.obj.obj m).obj n) := fun F m n => by
      rcases h with h | h
      · have := (F.property.2 n).1
        exact (F.obj.flip.obj n).map_isZero (h m)
      · have := (F.property.1 m).1
        exact (F.obj.obj m).map_isZero (h n)
    exact
      { faithful := ⟨fun {G G'} α β _ => by
          refine InducedCategory.hom_ext ?_
          ext p
          have := G.property.1
          exact (G.obj.map_isZero (hP p)).eq_of_src _ _⟩
        full := ⟨fun {G G'} θ => ⟨ObjectProperty.homMk 0, InducedCategory.hom_ext (by
          ext m n
          exact (hz _ m n).eq_of_src _ _)⟩⟩
        essSurj := ⟨fun F => by
          obtain ⟨κ, hκ, hL⟩ := ‹IsLocallyPresentable.{u} L›
          have : HasColimitsOfSize.{u, u} L := hL.toHasColimitsOfSize
          have : HasInitial L := inferInstance
          have hi : IsZero (⊥_ L) :=
            (IsZero.iff_id_eq_zero _).2 (initialIsInitial.hom_ext _ _)
          let G : P ⥤ L := (Functor.const P).obj (⊥_ L)
          have hG : IsCocontinuousLinear k G :=
            ⟨⟨fun {_ _ _ _} => hi.eq_of_src _ _⟩, ⟨fun {_ _} _ _ => hi.eq_of_src _ _⟩,
              PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj G fun _ => hi⟩
          exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _
            (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => hi.iso (hz F m n))
              (fun _ => hi.eq_of_src _ _)) (fun _ => by ext; exact hi.eq_of_src _ _))⟩⟩⟩ }

end Product

/-- Every object of the zero tensor category is a zero object. -/
theorem isZero_zeroTensCat (x : (PrTensorLemmas.zeroTensCat k).carrier) : IsZero x :=
  isZero_moduleCat_punit x

/-- Parallel morphisms of the zero tensor category are equal. -/
theorem subsingleton_hom_zeroTensCat (x y : (PrTensorLemmas.zeroTensCat k).carrier) :
    Subsingleton (x ⟶ y) :=
  ⟨fun f g => (isZero_zeroTensCat x).eq_of_src f g⟩

/-- The constant functor from pairs of objects to the zero tensor category is monoidal. -/
@[instance_reducible]
noncomputable def monoidalConstZero (C D : TensCat k) :
    ((Functor.const (C.carrier × D.carrier)).obj
      (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)).Monoidal :=
  PrTensorLemmas.monoidalOfSubsingletonHom subsingleton_hom_zeroTensCat _ (Iso.refl _)
    fun _ _ => (isZero_zeroTensCat _).iso (isZero_zeroTensCat _)

/-- The zero tensor category as its product with any tensor category, the zero one on the
left. -/
noncomputable def zeroProductLeft (D : TensCat k) :
    TensCat.Product (PrTensorLemmas.zeroTensCat k) D (PrTensorLemmas.zeroTensCat k) :=
  let _ := monoidalConstZero (PrTensorLemmas.zeroTensCat k) D
  have _ := (PrTensorLemmas.zeroTensCat k).isPrTensor.locallyPresentable
  { functor := (Functor.const _).obj (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)
    isDeligneKellyProduct :=
      isDeligneKellyProduct_of_isZero _ isZero_zeroTensCat (Or.inl isZero_zeroTensCat) }

/-- The zero tensor category as the product of any tensor category with itself, the zero one
on the right. -/
noncomputable def zeroProductRight (C : TensCat k) :
    TensCat.Product C (PrTensorLemmas.zeroTensCat k) (PrTensorLemmas.zeroTensCat k) :=
  let _ := monoidalConstZero C (PrTensorLemmas.zeroTensCat k)
  have _ := (PrTensorLemmas.zeroTensCat k).isPrTensor.locallyPresentable
  { functor := (Functor.const _).obj (𝟙_ (PrTensorLemmas.zeroTensCat k).carrier)
    isDeligneKellyProduct :=
      isDeligneKellyProduct_of_isZero _ isZero_zeroTensCat (Or.inr isZero_zeroTensCat) }

section External

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂}

/-- A bimodule category with only zero objects is a product of two bimodule categories as
soon as one of them has only zero objects. -/
noncomputable def externalProductOfIsZero (TA : TensCat.Product A₁ A₂ A)
    (TB : TensCat.Product B₁ B₂ B) {P : BimodCatB A B} (z : P.carrier)
    (hP : ∀ p : P.carrier, IsZero p)
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n) :
    BimodCatB.ExternalProduct M N TA TB P :=
  have _ := P.isLocallyPresentable
  { functor := (Functor.const _).obj ((Functor.const _).obj z)
    isDeligneKellyProduct := isDeligneKellyProduct_of_isZero _ hP h
    leftIso := fun _ _ _ _ => (hP _).iso (hP _)
    rightIso := fun _ _ _ _ => (hP _).iso (hP _)
    leftIso_naturality := fun _ _ _ _ => (hP _).eq_of_src _ _
    rightIso_naturality := fun _ _ _ _ => (hP _).eq_of_src _ _
    leftIso_associativity := fun _ _ _ _ _ _ => (hP _).eq_of_src _ _
    leftIso_unitality := fun _ _ => (hP _).eq_of_src _ _
    rightIso_associativity := fun _ _ _ _ _ _ => (hP _).eq_of_src _ _
    rightIso_unitality := fun _ _ => (hP _).eq_of_src _ _
    middle := fun _ _ _ _ _ _ => (hP _).eq_of_src _ _ }

end External

section Relations

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : Type*} [Category C₁] [Category C₂] [Category C₃] [Category E₁₂]
  [Category E₂₃] [Category W] [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃]
  [MonoidalCategory E₁₂] [MonoidalCategory E₂₃] [MonoidalCategory W]

/-- Any two presentations with values in a category with only zero objects are
associated. -/
theorem isAssociatedProduct_of_isZero (T₁₂ : C₁ × C₂ ⥤ E₁₂) (T₂₃ : C₂ × C₃ ⥤ E₂₃)
    (T : C₁ × E₂₃ ⥤ W) (T' : E₁₂ × C₃ ⥤ W) [T₁₂.Monoidal] [T₂₃.Monoidal] [T.Monoidal]
    [T'.Monoidal] (h : ∀ w : W, IsZero w) : IsAssociatedProduct T₁₂ T₂₃ T T' :=
  ⟨fun _ _ _ => (h _).iso (h _), fun _ _ _ => (h _).eq_of_src _ _,
    fun _ _ _ _ _ _ => (h _).eq_of_src _ _, (h _).eq_of_src _ _⟩

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- Every presentation of a category with only zero objects as a product with the unit on the
right is a right unit constraint. -/
theorem isRightUnitProduct_of_isZero (U : W × V ⥤ W) [U.Monoidal] (h : ∀ w : W, IsZero w) :
    IsRightUnitProduct U :=
  ⟨fun _ => (h _).iso (h _), fun _ => (h _).eq_of_src _ _, fun _ _ => (h _).eq_of_src _ _,
    (h _).eq_of_src _ _⟩

/-- Every presentation of a category with only zero objects as a product with the unit on the
left is a left unit constraint. -/
theorem isLeftUnitProduct_of_isZero (U : V × W ⥤ W) [U.Monoidal] (h : ∀ w : W, IsZero w) :
    IsLeftUnitProduct U :=
  ⟨fun _ => (h _).iso (h _), fun _ => (h _).eq_of_src _ _, fun _ _ => (h _).eq_of_src _ _,
    (h _).eq_of_src _ _⟩

end Relations

end BraidedDualizability
