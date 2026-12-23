/-
The isomorphism classes of the objects of a comma category of cores over a given object: the
cosets of the image of its automorphisms, and their count.
-/
import Canon.Lemmas.CategoryTheory.CostructuredArrowCore
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Conj
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The fibre of a comma category of cores over an object

For a functor `F : C ⥤ D` and an object `Q` of `D`, the objects of the comma category of
`F.core` over `Q` are the pairs `⟨P, θ⟩` of an object `P` of `C` and an isomorphism
`θ : F P ≅ Q`.  The automorphisms of `Q` act on the pairs over a fixed `P`, by
`φ · ⟨P, θ⟩ = ⟨P, φ ∘ θ⟩`; the action is transitive on the isomorphism classes of the objects
over `P`, and the stabiliser of the class of `⟨P, θ⟩` is the image of the automorphisms of `P`
under `α ↦ θ ∘ F α ∘ θ⁻¹`.  So these classes are the cosets of that image, and counting gives

`#Aut P * #{classes over P} = #Aut ⟨P, θ⟩ * #Aut Q`.

## Main definitions

* `CategoryTheory.CostructuredArrow.autMapOfIso F θ`: the homomorphism `α ↦ θ ∘ F α ∘ θ⁻¹`.
* `CategoryTheory.CostructuredArrow.mkCoreTrans F θ φ`: the object `⟨P, φ ∘ θ⟩`.

## Main statements

* `CategoryTheory.CostructuredArrow.isIsomorphic_mkCoreTrans_iff`: the stabiliser.
* `CategoryTheory.CostructuredArrow.exists_isIsomorphic_mkCoreTrans`: transitivity.
* `CategoryTheory.CostructuredArrow.exists_equiv_quotient_range_autMapOfIso`: the classes over
  `P` are the cosets of the image.
* `CategoryTheory.CostructuredArrow.card_aut_mul_card_fibre`: the count.
* `CategoryTheory.CostructuredArrow.inv_card_aut_eq_finsum_mul`: the count as an equation of
  measures, `1 / #Aut P = (∑ 1 / #Aut ⟨P, θ'⟩) * (1 / #Aut Q)`, the sum over the classes over
  `P`.
-/

namespace CategoryTheory

namespace CostructuredArrow

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {Q : D}

/-- The homomorphism from the automorphisms of `P` to those of `Q` that an isomorphism
`θ : F P ≅ Q` determines: `α ↦ θ ∘ F α ∘ θ⁻¹`. -/
def autMapOfIso {P : C} (θ : F.obj P ≅ Q) : Aut P →* Aut Q :=
  θ.conjAut.toMonoidHom.comp (F.mapAut P)

/-- The value of the homomorphism: `α ↦ θ ∘ F α ∘ θ⁻¹`. -/
theorem autMapOfIso_apply_hom {P : C} (θ : F.obj P ≅ Q) (α : Aut P) :
    (autMapOfIso F θ α).hom = θ.inv ≫ F.map α.hom ≫ θ.hom :=
  rfl

/-- The object `⟨P, φ ∘ θ⟩` that an automorphism `φ` of `Q` makes of `⟨P, θ⟩`. -/
def mkCoreTrans {P : C} (θ : F.obj P ≅ Q) (φ : Aut Q) : CostructuredArrow F.core (Core.mk Q) :=
  mkCore F (θ.trans φ)

/-- A morphism `f` of `P` carries the identification `φ' ∘ θ` to `φ ∘ θ` exactly when
`θ ∘ F f ∘ θ⁻¹ = φ'⁻¹ ∘ φ`. -/
theorem map_comp_trans_eq_iff {P : C} (θ : F.obj P ≅ Q) (φ φ' : Q ≅ Q) (f : P ⟶ P) :
    F.map f ≫ θ.hom ≫ φ'.hom = θ.hom ≫ φ.hom ↔ θ.inv ≫ F.map f ≫ θ.hom = φ.hom ≫ φ'.inv := by
  constructor
  · intro h
    rw [← cancel_epi θ.hom, ← cancel_mono φ'.hom]
    simpa using h
  · intro h
    have h' := congrArg (fun t => θ.hom ≫ t ≫ φ'.hom) h
    simpa using h'

/-- Two translates `⟨P, φ ∘ θ⟩` and `⟨P, φ' ∘ θ⟩` of an object by automorphisms of `Q` are
isomorphic exactly when `φ` and `φ'` differ by the image of an automorphism of `P`. -/
theorem isIsomorphic_mkCoreTrans_iff {P : C} (θ : F.obj P ≅ Q) (φ φ' : Aut Q) :
    IsIsomorphic (mkCoreTrans F θ φ) (mkCoreTrans F θ φ') ↔
      φ'⁻¹ * φ ∈ (autMapOfIso F θ).range := by
  have := isGroupoid_core F Q
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.left.iso, Iso.ext ((map_comp_trans_eq_iff F θ φ φ' _).1 (w_core e.hom))⟩
  · rintro ⟨α, hα⟩
    exact ⟨asIso (homMkCore (a := mkCoreTrans F θ φ) (b := mkCoreTrans F θ φ') α
      ((map_comp_trans_eq_iff F θ φ φ' _).2 (congrArg Iso.hom hα)))⟩

/-- An isomorphism `e : B ≅ P` carries an identification `t` of `F B` to the translate of `θ`
by `t ∘ F e⁻¹ ∘ θ⁻¹`. -/
theorem map_hom_comp_trans_symm_eq {P B : C} (θ : F.obj P ≅ Q) (e : B ≅ P)
    (t : F.obj B ⟶ Q) : F.map e.hom ≫ θ.hom ≫ θ.inv ≫ F.map e.inv ≫ t = t := by
  rw [Iso.hom_inv_id_assoc, ← F.map_comp_assoc, e.hom_inv_id, F.map_id, Category.id_comp]

/-- Every object whose underlying object is isomorphic to `P` is isomorphic to a translate
`⟨P, φ ∘ θ⟩` of `⟨P, θ⟩` by an automorphism of `Q`. -/
theorem exists_isIsomorphic_mkCoreTrans {P : C} (θ : F.obj P ≅ Q)
    (b : CostructuredArrow F.core (Core.mk Q)) (e : b.left.of ≅ P) :
    ∃ φ : Aut Q, IsIsomorphic b (mkCoreTrans F θ φ) := by
  have := isGroupoid_core F Q
  refine ⟨θ.symm ≪≫ F.mapIso e.symm ≪≫ b.hom.iso, ⟨asIso (homMkCore (a := b)
    (b := mkCoreTrans F θ (θ.symm ≪≫ F.mapIso e.symm ≪≫ b.hom.iso)) e ?_)⟩⟩
  exact map_hom_comp_trans_symm_eq F θ e b.hom.iso.hom

/-- The isomorphism classes of the objects over `P`, the fibre of the map that forgets the
identification, are the cosets of the image of the automorphisms of `P` in those of `Q`. -/
theorem exists_equiv_quotient_range_autMapOfIso {P : C} (θ : F.obj P ≅ Q) :
    ∃ e : (Aut Q ⧸ (autMapOfIso F θ).range) ≃
        {c : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q))) //
          Nonempty (c.out.left.of ≅ P)},
      ∀ φ : Aut Q, (e φ : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q)))) =
        Quotient.mk _ (mkCoreTrans F θ φ) := by
  classical
  have hout : ∀ φ : Aut Q, Nonempty ((Quotient.mk
      (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q)))
      (mkCoreTrans F θ φ)).out.left.of ≅ P) := fun φ => by
    obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q)))
      (mkCoreTrans F θ φ)
    exact ⟨(Core.inclusion C).mapIso ((proj F.core (Core.mk Q)).mapIso i)⟩
  let g : Aut Q ⧸ (autMapOfIso F θ).range →
      {c : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q))) //
        Nonempty (c.out.left.of ≅ P)} :=
    Quotient.lift (fun φ : Aut Q => ⟨Quotient.mk _ (mkCoreTrans F θ φ), hout φ⟩) (by
      intro φ φ' h
      refine Subtype.ext (Quotient.sound ?_)
      refine (isIsomorphic_mkCoreTrans_iff F θ φ φ').2 ?_
      have h' : φ⁻¹ * φ' ∈ (autMapOfIso F θ).range := QuotientGroup.leftRel_apply.1 h
      have := inv_mem h'
      rwa [mul_inv_rev, inv_inv] at this)
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, fun φ => rfl⟩
  · intro x y
    induction x using QuotientGroup.induction_on with | _ φ => ?_
    induction y using QuotientGroup.induction_on with | _ φ' => ?_
    intro h
    have h1 : IsIsomorphic (mkCoreTrans F θ φ) (mkCoreTrans F θ φ') :=
      Quotient.exact (congrArg Subtype.val h)
    have h2 := (isIsomorphic_mkCoreTrans_iff F θ φ φ').1 h1
    have h3 := inv_mem h2
    rw [mul_inv_rev, inv_inv] at h3
    exact QuotientGroup.eq.2 h3
  · rintro ⟨c, ⟨e⟩⟩
    obtain ⟨φ, hφ⟩ := exists_isIsomorphic_mkCoreTrans F θ c.out e
    refine ⟨(φ : Aut Q ⧸ (autMapOfIso F θ).range), Subtype.ext ?_⟩
    change Quotient.mk _ (mkCoreTrans F θ φ) = c
    rw [← Quotient.out_eq c]
    exact (Quotient.sound hφ).symm

/-- A morphism `f` of `P` respects the identification `θ` exactly when `θ ∘ F f ∘ θ⁻¹` is the
identity of `Q`. -/
theorem map_comp_hom_eq_iff {P : C} (θ : F.obj P ≅ Q) (f : P ⟶ P) :
    F.map f ≫ θ.hom = θ.hom ↔ θ.inv ≫ F.map f ≫ θ.hom = 𝟙 Q := by
  constructor
  · intro h
    rw [h, Iso.inv_hom_id]
  · intro h
    have h' := congrArg (fun t => θ.hom ≫ t) h
    simpa using h'

/-- The automorphisms of `⟨P, θ⟩` are as many as the automorphisms of `P` that `F` and `θ`
send to the identity of `Q`. -/
theorem card_aut_mkCore {P : C} (θ : F.obj P ≅ Q) :
    Nat.card (Aut (mkCore F θ)) = Nat.card (autMapOfIso F θ).ker := by
  have := isGroupoid_core F Q
  refine Nat.card_congr (Equiv.ofBijective
    (fun x : Aut (mkCore F θ) => (⟨x.hom.left.iso, Iso.ext
      ((map_comp_hom_eq_iff F θ _).1 (w_core x.hom))⟩ : (autMapOfIso F θ).ker)) ⟨?_, ?_⟩)
  · intro x y h
    exact Iso.ext (hom_ext_core _ _
      (congrArg (fun α : (autMapOfIso F θ).ker => (α : Aut P).hom) h))
  · rintro ⟨α, hα⟩
    exact ⟨asIso (homMkCore (a := mkCore F θ) (b := mkCore F θ) α
      ((map_comp_hom_eq_iff F θ _).2 (congrArg Iso.hom hα))), rfl⟩

/-- **The count of the fibre.**  For an object `⟨P, θ⟩`, the order of the automorphism group
of `P`, times the number of the isomorphism classes of the objects over `P`, is the order of
the automorphism group of `⟨P, θ⟩` times that of the automorphism group of `Q`. -/
theorem card_aut_mul_card_fibre {P : C} (θ : F.obj P ≅ Q) :
    Nat.card (Aut P) *
        Nat.card {c : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q))) //
          Nonempty (c.out.left.of ≅ P)} =
      Nat.card (Aut (mkCore F θ)) * Nat.card (Aut Q) := by
  obtain ⟨e, -⟩ := exists_equiv_quotient_range_autMapOfIso F θ
  rw [← Nat.card_congr e, card_aut_mkCore,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (autMapOfIso F θ).range,
    Subgroup.card_eq_card_quotient_mul_card_subgroup (autMapOfIso F θ).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (autMapOfIso F θ)).toEquiv]
  ring

/-- The kernel of the homomorphism does not depend on the identification: it is the kernel of
the homomorphism that `F` induces on the automorphisms of `P`. -/
theorem ker_autMapOfIso {P : C} (θ : F.obj P ≅ Q) :
    (autMapOfIso F θ).ker = (F.mapAut P).ker :=
  MonoidHom.ker_comp_of_injective (F.mapAut P) θ.conjAut.toMonoidHom θ.conjAut.injective

/-- The objects over `P` all have automorphism groups of the same order. -/
theorem card_aut_eq_card_aut_mkCore {P : C} (θ : F.obj P ≅ Q)
    (b : CostructuredArrow F.core (Core.mk Q)) (e : b.left.of ≅ P) :
    Nat.card (Aut b) = Nat.card (Aut (mkCore F θ)) := by
  obtain ⟨φ, ⟨i⟩⟩ := exists_isIsomorphic_mkCoreTrans F θ b e
  rw [Nat.card_congr i.conjAut.toEquiv]
  change Nat.card (Aut (mkCore F (θ.trans φ))) = _
  rw [card_aut_mkCore, card_aut_mkCore, ker_autMapOfIso, ker_autMapOfIso]

/-- **The measure of the fibre.**  When the automorphism groups of `P` and of `Q` are finite,
the inverse of the order of the automorphism group of `P` is the sum, over the isomorphism
classes of the objects over `P`, of the inverses of the orders of their automorphism groups,
times the inverse of the order of the automorphism group of `Q`. -/
theorem inv_card_aut_eq_finsum_mul {P : C} (θ : F.obj P ≅ Q) [Finite (Aut P)]
    [Finite (Aut Q)] :
    (Nat.card (Aut P) : ℚ)⁻¹ =
      (∑ᶠ c : {c : Quotient (isIsomorphicSetoid (CostructuredArrow F.core (Core.mk Q))) //
          Nonempty (c.out.left.of ≅ P)}, (Nat.card (Aut c.1.out) : ℚ)⁻¹) *
        (Nat.card (Aut Q) : ℚ)⁻¹ := by
  classical
  have hterm : ∀ c : {c : Quotient (isIsomorphicSetoid
      (CostructuredArrow F.core (Core.mk Q))) // Nonempty (c.out.left.of ≅ P)},
      (Nat.card (Aut c.1.out) : ℚ)⁻¹ = (Nat.card (Aut (mkCore F θ)) : ℚ)⁻¹ := fun c => by
    obtain ⟨e⟩ := c.2
    rw [card_aut_eq_card_aut_mkCore F θ c.1.out e]
  obtain ⟨e, -⟩ := exists_equiv_quotient_range_autMapOfIso F θ
  have hfin : Finite {c : Quotient (isIsomorphicSetoid
      (CostructuredArrow F.core (Core.mk Q))) // Nonempty (c.out.left.of ≅ P)} :=
    Finite.of_equiv _ e
  have := Fintype.ofFinite {c : Quotient (isIsomorphicSetoid
      (CostructuredArrow F.core (Core.mk Q))) // Nonempty (c.out.left.of ≅ P)}
  have hcount := card_aut_mul_card_fibre F θ
  have hP : (Nat.card (Aut P) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hQ : (Nat.card (Aut Q) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have ha : (Nat.card (Aut (mkCore F θ)) : ℚ) ≠ 0 := by
    rw [card_aut_mkCore]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [finsum_congr hterm, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hcount' : (Nat.card (Aut P) : ℚ) * (Nat.card {c : Quotient (isIsomorphicSetoid
      (CostructuredArrow F.core (Core.mk Q))) // Nonempty (c.out.left.of ≅ P)} : ℚ) =
      (Nat.card (Aut (mkCore F θ)) : ℚ) * (Nat.card (Aut Q) : ℚ) := by
    exact_mod_cast hcount
  calc (Nat.card (Aut P) : ℚ)⁻¹
      = (Nat.card (Aut P) : ℚ)⁻¹ *
          ((Nat.card (Aut (mkCore F θ)) : ℚ) * (Nat.card (Aut Q) : ℚ)) *
          ((Nat.card (Aut (mkCore F θ)) : ℚ)⁻¹ * (Nat.card (Aut Q) : ℚ)⁻¹) := by
        rw [mul_assoc, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero ha hQ), mul_one]
    _ = _ := by
        rw [← hcount', inv_mul_cancel_left₀ hP, mul_assoc]

end CostructuredArrow

end CategoryTheory
