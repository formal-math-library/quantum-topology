/-
The Tannakian part of the representations of a finite supergroup.
-/
import Canon.Lemmas.Checks.RepNilpotent.Inflation
import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# The Tannakian part of the representations of a finite supergroup

In the category `Rep(G, u)` of the representations of a finite group with the signs of a central
element `u` of square one, the representations on which `u` acts as the identity form the category
of representations of `G ⧸ ⟨u⟩`, without signs.

## Main results

* `Checks.TannakianPart.exists_isTannakian`: a fusion category `Rep(G, u)` of Frobenius-Perron
  dimension greater than two contains a Tannakian category with a simple object different from the
  unit.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Checks.TannakianPart

section Restriction

/-- Restriction of actions along a homomorphism respects the braidings. -/
@[instance_reducible]
def resBraided (V : Type*) [Category V] [MonoidalCategory V] [BraidedCategory V] {G H : Type*}
    [Monoid G] [Monoid H] (f : G →* H) : (Action.res V f).Braided where
  toMonoidal := Checks.RepNilpotent.resMonoidal V f
  braided X Y := by
    refine Action.Hom.ext ?_
    change 𝟙 _ ≫ (β_ X.V Y.V).hom = (β_ X.V Y.V).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

variable {k : Type w} [Field k] [NeZero (2 : k)] {G : Type w} [Group G] {u : G}

/-- The signs of `u` do not matter for a representation on which `u` acts as the identity. -/
theorem superBraiding_eq (hu : u ∈ Subgroup.center G) (X Y : FDRep k G)
    (hX : Action.ρ X u = 𝟙 X.V) : FDRep.superBraiding u hu X Y = (β_ X Y).hom := by
  have h1 : FDRep.parity u hu X = 𝟙 X := Action.Hom.ext hX
  rw [FDRep.superBraiding, h1]
  simp only [id_whiskerRight, Category.id_comp, add_sub_cancel_right, Preadditive.add_comp]
  rw [← two_smul k (β_ X Y).hom, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable [hu : Fact (u ∈ Subgroup.center G)] [hu2 : Fact (u ^ 2 = 1)] (N : Subgroup G) [N.Normal]

/-- The representations of a quotient of `G` as objects of the category `Rep(G, u)`. -/
abbrev inflation (u : G) : FDRep k (G ⧸ N) ⥤ FDRep.Super k G u :=
  Action.res (FGModuleCat k) (QuotientGroup.mk' N)

/-- Restriction from a quotient in which `u` is trivial respects the braidings. -/
@[instance_reducible]
def braidedInflation (hN : u ∈ N) : (inflation (k := k) N u).Braided where
  toMonoidal := Checks.RepNilpotent.resMonoidal (FGModuleCat k) (QuotientGroup.mk' N)
  braided X Y :=
    ((resBraided (FGModuleCat k) (QuotientGroup.mk' N)).braided X Y).trans (congrArg (· ≫ _)
      (superBraiding_eq hu.out _ _
        ((congrArg (Action.ρ X) ((QuotientGroup.eq_one_iff u).2 hN)).trans (map_one _))).symm)

end Restriction

section Subcategory

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D]

/-- The objects isomorphic to values of a monoidal functor are closed under tensor products. -/
theorem isMonoidal_essImage (F : D ⥤ C) [F.Monoidal] :
    (F.essImage : ObjectProperty C).IsMonoidal where
  prop_unit := ⟨𝟙_ D, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
  prop_tensor := by
    rintro X Y ⟨X', ⟨e⟩⟩ ⟨Y', ⟨e'⟩⟩
    exact ⟨X' ⊗ Y', ⟨(Functor.Monoidal.μIso F X' Y').symm ≪≫ (e ⊗ᵢ e')⟩⟩

/-- The lift of a braided functor to a full monoidal subcategory is braided. -/
@[instance_reducible]
def braidedLift [BraidedCategory C] [BraidedCategory D] (P : ObjectProperty C) [P.IsMonoidal]
    (F : D ⥤ C) [F.Braided] (hF : ∀ X, P (F.obj X)) : (P.lift F hF).Braided where
  toMonoidal := TensorCat.SubcategoryLift.monoidal P F hF
  braided X Y := by
    ext
    exact Functor.LaxBraided.braided X Y

end Subcategory

section Representations

open Module

variable (k : Type w) [Field k] [IsAlgClosed k] (G : Type w) [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

/-- The Frobenius-Perron dimension of the category of representations of a finite group is the
order of the group. -/
theorem FPdimCat_fdRep [TensorCat.IsFusion k (FDRep k G)] :
    TensorCat.FPdimCat k (FDRep k G) = Nat.card G := by
  have : Finite (TensorCat.SimpleClass (FDRep k G)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (TensorCat.SimpleClass (FDRep k G))
  rw [TensorCat.FPdimCat, finsum_eq_sum_of_fintype, ← TensorCat.fdRep_sum_sq_finrank k G]
  simp [TensorCat.FrobeniusPerron.FPdim_fdRep]

/-- A finite group with more than one element has a simple representation that is not the trivial
one. -/
theorem exists_simple_isEmpty_iso_unit (hG : 1 < Nat.card G) :
    ∃ X : FDRep k G, Simple X ∧ IsEmpty (X ≅ 𝟙_ (FDRep k G)) := by
  by_contra! hcon
  have := TensorCat.fdRep_isFusion k G
  have : Finite (TensorCat.SimpleClass (FDRep k G)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian k _
  have := Fintype.ofFinite (TensorCat.SimpleClass (FDRep k G))
  have hsub : Subsingleton (TensorCat.SimpleClass (FDRep k G)) := ⟨fun a b => by
    obtain ⟨e⟩ := hcon a.out inferInstance
    obtain ⟨e'⟩ := hcon b.out inferInstance
    exact Quotient.out_equiv_out.1 ⟨e ≪≫ e'.symm⟩⟩
  have hone : ∀ a : TensorCat.SimpleClass (FDRep k G), finrank k a.out = 1 := fun a => by
    obtain ⟨e⟩ := hcon a.out inferInstance
    exact (FDRep.isoToLinearEquiv e).finrank_eq.trans (finrank_self k)
  have hsum := TensorCat.fdRep_sum_sq_finrank k G
  simp only [hone, one_pow, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
  have := Fintype.card_le_one_iff_subsingleton.2 hsub
  omega

end Representations

/-- **The representations of a finite supergroup contain a Tannakian category.**  If they are a
fusion category of Frobenius-Perron dimension greater than two over an algebraically closed field of
characteristic zero, they have a full monoidal subcategory that is Tannakian and has a simple object
which is not the unit: the representations on which the parity element acts as the identity. -/
theorem exists_isTannakian {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [TensorCat.IsFusion k C] (h : FurtherTheory.IsSupergroupRep k C)
    (hC : 2 < TensorCat.FPdimCat k C) :
    ∃ (P : ObjectProperty C) (_ : P.IsMonoidal), IsTannakian k P.FullSubcategory ∧
      ∃ X : C, P X ∧ Simple X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  obtain ⟨G, _, _, u, hu, hu2, e, _, _, hβ⟩ := h
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨hu2⟩
  let N := Subgroup.zpowers u
  have hN : N.Normal := ⟨fun n hn g => by
    have hn' : n ∈ Subgroup.center G := (Subgroup.zpowers_le.2 hu) hn
    rwa [Subgroup.mem_center_iff.1 hn' g, mul_inv_cancel_right]⟩
  let E : C ≌ FDRep.Super k G u := e
  let _ : E.functor.Braided :=
    { toMonoidal := (inferInstance : e.functor.Monoidal)
      braided := hβ }
  let _ := TensorCat.inverseBraided E
  let _ := braidedInflation (k := k) N (Subgroup.mem_zpowers u)
  let F : FDRep k (G ⧸ N) ⥤ C := inflation N u ⋙ E.inverse
  have := isMonoidal_essImage F
  have hF : ∀ X, F.essImage (F.obj X) := fun X => ⟨X, ⟨Iso.refl _⟩⟩
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : e.symm.functor.Additive := (inferInstance : e.inverse.Additive)
  have : e.functor.Additive := (inferInstance : e.symm.inverse.Additive)
  have : E.functor.Additive := this
  have : E.functor.Linear k := (inferInstance : e.functor.Linear k)
  have : (inflation (k := k) N u).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (inflation (k := k) N u).Linear k := ⟨fun _ _ => rfl⟩
  have : (inflation (k := k) N u).Full := Action.full_res _ _ (QuotientGroup.mk'_surjective N)
  have : (inflation (k := k) N u).Faithful :=
    (inferInstance : (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).Faithful)
  have := TensorCat.SubcategoryLift.additive F.essImage F hF
  have := TensorCat.SubcategoryLift.linear (k := k) F.essImage F hF
  have : (F.essImage.lift F hF).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨i⟩⟩ := Y.property
    exact ⟨X, ⟨F.essImage.isoMk i⟩⟩⟩
  have : (F.essImage.lift F hF).IsEquivalence := { }
  let L := (F.essImage.lift F hF).asEquivalence
  let _ : L.functor.Braided := braidedLift F.essImage F hF
  have : L.functor.Additive := TensorCat.SubcategoryLift.additive F.essImage F hF
  have : L.functor.Linear k := TensorCat.SubcategoryLift.linear (k := k) F.essImage F hF
  refine ⟨F.essImage, inferInstance, ⟨G ⧸ N, inferInstance, inferInstance, L.symm,
    TensorCat.inverseBraided L, (inferInstance : L.inverse.Linear k)⟩, ?_⟩
  -- the quotient has more than one element, hence a simple representation besides the unit
  have hG : TensorCat.FPdimCat k C = Nat.card G := by
    have := TensorCat.fdRep_isFusion k G
    rw [← FPdimCat_fdRep k G]
    exact TensorCat.FPdimCat_eq_of_isTensorEquivalent k
      ⟨e.functor, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  have hQ : 1 < Nat.card (G ⧸ N) := by
    rw [hG] at hC
    have h1 : 2 < Nat.card G := by exact_mod_cast hC
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have h3 : Nat.card N ≤ 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one two_pos hu2
    by_contra hle
    have := Nat.mul_le_mul (not_lt.1 hle) h3
    omega
  obtain ⟨X, hX, hX1⟩ := exists_simple_isEmpty_iso_unit k (G ⧸ N) hQ
  refine ⟨F.obj X, hF X, ?_, ⟨fun i => hX1.false (F.preimageIso
    (i ≪≫ Functor.Monoidal.εIso F))⟩⟩
  refine TensorCat.simple_of_finrank_end_eq_one k _ ?_
  rw [← finrank_endomorphism_simple_eq_one k X]
  exact (LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := X))
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

end Checks.TannakianPart
