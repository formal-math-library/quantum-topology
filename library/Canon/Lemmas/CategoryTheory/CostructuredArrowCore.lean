/-
The comma category of a functor between the cores of two categories, over an object, and its
comparison with the comma category of the functor.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Comma categories of the core of a functor

For a functor `F : C ⥤ D` and an object `Q` of `D`, the comma category of `F.core` over `Q` has
as objects the pairs of an object `P` of `C` and an isomorphism `θ : F P ≅ Q`, and as morphisms
the isomorphisms `φ : P ≅ P'` with `F φ ≫ θ' = θ`.  It is a groupoid, and it maps to the comma
category of `F` over `Q`, in which `θ` and `φ` are any morphisms.  When `C` and `D` are
groupoids this comparison is an equivalence.

## Main definitions

* `CategoryTheory.CostructuredArrow.ofCore F Q`: the comparison functor.
* `CategoryTheory.CostructuredArrow.mkCore F θ`, `CategoryTheory.CostructuredArrow.homMkCore`:
  objects and morphisms of the comma category of the cores.
* `CategoryTheory.CostructuredArrow.autMulEquivOfCore`,
  `CategoryTheory.CostructuredArrow.homEquivOfCore`: over a groupoid `C` the comparison is
  bijective on automorphisms, as groups, and on morphisms.

## Main statements

* `CategoryTheory.CostructuredArrow.isEquivalence_ofCore`: the comparison is an equivalence of
  categories when `C` and `D` are groupoids.
* `CategoryTheory.CostructuredArrow.exists_isoClass_equiv_ofCore`: it is then bijective on the
  isomorphism classes.
* `CategoryTheory.CostructuredArrow.finsum_isoClass_ofCore`: a sum over the isomorphism classes
  of the one, computed on representatives, is the sum over the classes of the other.
-/

namespace CategoryTheory

namespace CostructuredArrow

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (Q : D)

/-- The comparison functor from the comma category of `F.core` over `Q` to the comma category
of `F` over `Q`: it sends a pair of an object `P` and an isomorphism `θ : F P ≅ Q` to the pair
of `P` and the morphism `θ`, and an isomorphism `φ` to the morphism `φ`. -/
def ofCore : CostructuredArrow F.core (Core.mk Q) ⥤ CostructuredArrow F Q where
  obj a := mk (Y := a.left.of) a.hom.iso.hom
  map {a b} φ := homMk φ.left.iso.hom
    (congrArg (fun t : F.core.obj a.left ⟶ Core.mk Q => t.iso.hom) (w φ))

/-- The comparison functor `ofCore F Q` keeps the underlying object of `C`: the object underlying
the image of `a` is `a.left.of`. -/
@[simp]
theorem ofCore_obj_left (a : CostructuredArrow F.core (Core.mk Q)) :
    ((ofCore F Q).obj a).left = a.left.of :=
  rfl

/-- The structure morphism of the image of `a` under `ofCore F Q` is the morphism of the structure
isomorphism of `a`. -/
@[simp]
theorem ofCore_obj_hom (a : CostructuredArrow F.core (Core.mk Q)) :
    ((ofCore F Q).obj a).hom = a.hom.iso.hom :=
  rfl

/-- The morphism of `C` underlying the image of `φ` under `ofCore F Q` is the morphism of the
isomorphism underlying `φ`. -/
@[simp]
theorem ofCore_map_left {a b : CostructuredArrow F.core (Core.mk Q)} (φ : a ⟶ b) :
    ((ofCore F Q).map φ).left = φ.left.iso.hom :=
  rfl

variable {Q}

/-- The object of the comma category of `F.core` over `Q` that an object `P` with an
isomorphism `θ : F P ≅ Q` gives. -/
def mkCore {P : C} (θ : F.obj P ≅ Q) : CostructuredArrow F.core (Core.mk Q) :=
  mk (Y := Core.mk P) (CoreHom.mk θ)

/-- The object of `C` underlying `mkCore F θ` is `P`. -/
@[simp]
theorem mkCore_left_of {P : C} (θ : F.obj P ≅ Q) : (mkCore F θ).left.of = P :=
  rfl

/-- The structure isomorphism of `mkCore F θ` is `θ`. -/
@[simp]
theorem mkCore_hom_iso {P : C} (θ : F.obj P ≅ Q) : (mkCore F θ).hom.iso = θ :=
  rfl

variable {F}

/-- The morphism of the comma category of `F.core` over `Q` that an isomorphism `φ` with
`F φ ≫ θ' = θ` gives. -/
def homMkCore {a b : CostructuredArrow F.core (Core.mk Q)} (φ : a.left.of ≅ b.left.of)
    (h : F.map φ.hom ≫ b.hom.iso.hom = a.hom.iso.hom) : a ⟶ b :=
  homMk (CoreHom.mk φ) (Core.hom_ext h)

/-- The isomorphism underlying the morphism `homMkCore φ h` is `φ`. -/
@[simp]
theorem homMkCore_left_iso {a b : CostructuredArrow F.core (Core.mk Q)}
    (φ : a.left.of ≅ b.left.of) (h : F.map φ.hom ≫ b.hom.iso.hom = a.hom.iso.hom) :
    (homMkCore φ h).left.iso = φ :=
  rfl

/-- The law of a morphism of the comma category of the cores, on the underlying morphisms. -/
theorem w_core {a b : CostructuredArrow F.core (Core.mk Q)} (φ : a ⟶ b) :
    F.map φ.left.iso.hom ≫ b.hom.iso.hom = a.hom.iso.hom :=
  congrArg (fun t : F.core.obj a.left ⟶ Core.mk Q => t.iso.hom) (w φ)

/-- A morphism of the comma category of the cores is determined by its underlying morphism. -/
theorem hom_ext_core {a b : CostructuredArrow F.core (Core.mk Q)} (φ ψ : a ⟶ b)
    (h : φ.left.iso.hom = ψ.left.iso.hom) : φ = ψ :=
  hom_ext _ _ (Core.hom_ext h)

variable (F Q)

/-- The comma category of the cores is a groupoid. -/
theorem isGroupoid_core : IsGroupoid (CostructuredArrow F.core (Core.mk Q)) :=
  ⟨fun f => isIso_of_reflects_iso f (proj F.core (Core.mk Q))⟩

/-- The comparison functor `ofCore F Q` is faithful. -/
instance faithful_ofCore : (ofCore F Q).Faithful where
  map_injective {_ _} _ _ h := hom_ext_core _ _ (congrArg CommaMorphism.left h)

/-- The comparison functor `ofCore F Q` is full when `C` is a groupoid. -/
instance full_ofCore [IsGroupoid C] : (ofCore F Q).Full where
  map_surjective {a b} ψ :=
    let ψ' : a.left.of ⟶ b.left.of := ψ.left
    have : IsIso ψ' := IsGroupoid.all_isIso ψ'
    ⟨homMkCore (asIso ψ') (w ψ), hom_ext _ _ rfl⟩

/-- The comparison functor `ofCore F Q` is essentially surjective when `D` is a groupoid. -/
instance essSurj_ofCore [IsGroupoid D] : (ofCore F Q).EssSurj where
  mem_essImage b :=
    let θ : F.obj b.left ⟶ Q := b.hom
    have : IsIso θ := IsGroupoid.all_isIso θ
    ⟨mkCore F (asIso θ), ⟨Iso.refl _⟩⟩

/-- The comparison of the comma category of the cores with the comma category is an
equivalence when the two categories are groupoids. -/
instance isEquivalence_ofCore [IsGroupoid C] [IsGroupoid D] : (ofCore F Q).IsEquivalence where

/-- The automorphisms of an object of the comma category of the cores are those of its image
in the comma category, when the source category is a groupoid. -/
noncomputable def autMulEquivOfCore [IsGroupoid C] (a : CostructuredArrow F.core (Core.mk Q)) :
    Aut a ≃* Aut ((ofCore F Q).obj a) :=
  (Functor.FullyFaithful.ofFullyFaithful (ofCore F Q)).autMulEquivOfFullyFaithful a

/-- The morphism of `C` underlying the image of an automorphism `α` under `autMulEquivOfCore F Q a`
is the morphism of the isomorphism underlying `α`. -/
@[simp]
theorem autMulEquivOfCore_apply_hom_left [IsGroupoid C]
    (a : CostructuredArrow F.core (Core.mk Q)) (α : Aut a) :
    (autMulEquivOfCore F Q a α).hom.left = α.hom.left.iso.hom :=
  rfl

/-- The morphisms between two objects of the comma category of the cores are those between
their images in the comma category, when the source category is a groupoid. -/
noncomputable def homEquivOfCore [IsGroupoid C] (a b : CostructuredArrow F.core (Core.mk Q)) :
    (a ⟶ b) ≃ ((ofCore F Q).obj a ⟶ (ofCore F Q).obj b) :=
  (Functor.FullyFaithful.ofFullyFaithful (ofCore F Q)).homEquiv

/-- The morphism of `C` underlying the image of `f` under `homEquivOfCore F Q a b` is the morphism
of the isomorphism underlying `f`. -/
@[simp]
theorem homEquivOfCore_apply_left [IsGroupoid C] (a b : CostructuredArrow F.core (Core.mk Q))
    (f : a ⟶ b) : (homEquivOfCore F Q a b f).left = f.left.iso.hom :=
  rfl

/-- A morphism of the underlying objects underlies a morphism of the comma category of the
cores exactly when it underlies a morphism of the comma category. -/
theorem exists_left_iso_hom_eq_iff [IsGroupoid C] (a b : CostructuredArrow F.core (Core.mk Q))
    (φ : a.left.of ⟶ b.left.of) :
    (∃ f : a ⟶ b, f.left.iso.hom = φ) ↔
      ∃ g : (ofCore F Q).obj a ⟶ (ofCore F Q).obj b, g.left = φ :=
  ⟨fun ⟨f, hf⟩ => ⟨(ofCore F Q).map f, hf⟩,
    fun ⟨g, hg⟩ => ⟨(homEquivOfCore F Q a b).symm g,
      (homEquivOfCore_apply_left F Q a b _).symm.trans
        ((congrArg CommaMorphism.left ((homEquivOfCore F Q a b).apply_symm_apply g)).trans hg)⟩⟩

/-- There is exactly one morphism between two objects of the comma category of the cores
exactly when there is exactly one between their images in the comma category. -/
theorem nonempty_unique_hom_ofCore_iff [IsGroupoid C]
    (a b : CostructuredArrow F.core (Core.mk Q)) :
    Nonempty (Unique (a ⟶ b)) ↔ Nonempty (Unique ((ofCore F Q).obj a ⟶ (ofCore F Q).obj b)) :=
  ⟨fun ⟨_⟩ => ⟨(homEquivOfCore F Q a b).symm.unique⟩,
    fun ⟨_⟩ => ⟨(homEquivOfCore F Q a b).unique⟩⟩

/-- Two objects of the comma category of the cores are isomorphic exactly when their images in
the comma category are. -/
theorem isIsomorphic_ofCore_iff [IsGroupoid C] (a b : CostructuredArrow F.core (Core.mk Q)) :
    IsIsomorphic ((ofCore F Q).obj a) ((ofCore F Q).obj b) ↔ IsIsomorphic a b :=
  ⟨fun ⟨e⟩ => ⟨(ofCore F Q).preimageIso e⟩, fun ⟨e⟩ => ⟨(ofCore F Q).mapIso e⟩⟩

/-- Every object of the comma category is the image of an object of the comma category of the
cores, when the target category is a groupoid. -/
theorem exists_ofCore_obj_eq [IsGroupoid D] (b : CostructuredArrow F Q) :
    ∃ a : CostructuredArrow F.core (Core.mk Q), (ofCore F Q).obj a = b :=
  let θ : F.obj b.left ⟶ Q := b.hom
  have : IsIso θ := IsGroupoid.all_isIso θ
  ⟨mkCore F (asIso θ), rfl⟩

/-- The comma category of the cores has an object exactly when the comma category has one,
when the target category is a groupoid. -/
theorem nonempty_core_iff [IsGroupoid D] :
    Nonempty (CostructuredArrow F.core (Core.mk Q)) ↔ Nonempty (CostructuredArrow F Q) :=
  ⟨fun ⟨a⟩ => ⟨(ofCore F Q).obj a⟩, fun ⟨b⟩ => ⟨(exists_ofCore_obj_eq F Q b).choose⟩⟩

/-- The automorphism group of an object of the comma category of the cores is finite when that
of its image in the comma category is. -/
theorem finite_aut_core [IsGroupoid C] (a : CostructuredArrow F.core (Core.mk Q))
    [Finite (Aut ((ofCore F Q).obj a))] : Finite (Aut a) :=
  Finite.of_equiv _ (autMulEquivOfCore F Q a).symm.toEquiv

/-- The comparison is bijective on the isomorphism classes when the two categories are
groupoids. -/
theorem exists_isoClass_equiv_ofCore [IsGroupoid C] [IsGroupoid D] :
    ∃ e : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q))) ≃
        Quotient (isIsomorphicSetoid (CostructuredArrow F Q)),
      ∀ a, e (Quotient.mk _ a) = Quotient.mk _ ((ofCore F Q).obj a) := by
  refine ⟨Equiv.ofBijective (Quotient.map (ofCore F Q).obj fun a b h => h.map
    fun e => (ofCore F Q).mapIso e) ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro c c' h
    induction c using Quotient.inductionOn with | h a =>
    induction c' using Quotient.inductionOn with | h b =>
    obtain ⟨e⟩ : IsIsomorphic ((ofCore F Q).obj a) ((ofCore F Q).obj b) := Quotient.exact h
    exact Quotient.sound ⟨(ofCore F Q).preimageIso e⟩
  · intro d
    induction d using Quotient.inductionOn with | h b =>
    exact ⟨Quotient.mk _ ((ofCore F Q).objPreimage b),
      Quotient.sound ⟨(ofCore F Q).objObjPreimageIso b⟩⟩

/-- The comma category of the cores has finitely many isomorphism classes when the comma
category has, the two categories being groupoids. -/
theorem finite_isoClass_core [IsGroupoid C] [IsGroupoid D]
    [Finite (Quotient (isIsomorphicSetoid (CostructuredArrow F Q)))] :
    Finite (Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q)))) := by
  obtain ⟨e, -⟩ := exists_isoClass_equiv_ofCore F Q
  exact Finite.of_equiv _ e.symm

/-- **Sums over the classes.**  For a function `G` of the objects of the comma category of `F`
over `Q` that takes the same value on isomorphic objects, the sum over the isomorphism classes
of the comma category of the cores, of the values of `G` at the images of representatives, is
the sum of `G` over representatives of the isomorphism classes of the comma category. -/
theorem finsum_isoClass_ofCore [IsGroupoid C] [IsGroupoid D] {M : Type*} [AddCommMonoid M]
    (G : CostructuredArrow F Q → M) (hG : ∀ a b, IsIsomorphic a b → G a = G b) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q))),
        G ((ofCore F Q).obj c.out) =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (CostructuredArrow F Q)), G c.out := by
  obtain ⟨e, he⟩ := exists_isoClass_equiv_ofCore F Q
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun c => hG _ _ ?_
  have h : Quotient.mk _ ((ofCore F Q).obj c.out) = e c := by
    rw [← he, Quotient.out_eq]
  exact Quotient.exact (h.trans (Quotient.out_eq (e c)).symm)

end CostructuredArrow

end CategoryTheory
