import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Inherit
import Canon.Lemmas.CategoryTheory.GrpObjOfEpi
import Canon.Lemmas.ClassicalLanglands.Mukai.AffineTranslate
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The quotient of an abelian variety by a finite group of rational points

A finite group of rational points acts freely on a commutative group scheme by translations. If
the scheme is proper and irreducible over an algebraically closed field the quotient exists; it is
again a commutative group scheme, the quotient map is a homomorphism, and the quotient of an
abelian variety is an abelian variety.

## Main results

* `AlgebraicGeometry.translationAction` and `AlgebraicGeometry.isFreeAction_translationAction`.
* `AlgebraicGeometry.existsUnique_whiskerRight_comp_eq`: maps out of a product with the quotient.
* `AlgebraicGeometry.exists_quotientAbelianVariety`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A]
  {G : Type*} [Group G]

omit [IsCommMonObj A] in
theorem mulRight_hom_eq (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) :
    (GrpObj.mulRight b).hom = 𝟙 A * (toUnit A ≫ b) :=
  rfl

/-- A translation is carried through the multiplication from the first factor. -/
theorem mulRight_whiskerRight_mul (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) :
    (GrpObj.mulRight b).hom ▷ A ≫ μ = μ ≫ (GrpObj.mulRight b).hom := by
  have hμ : μ[A] = fst A A * snd A A := by simp [Hom.mul_def]
  rw [mulRight_hom_eq, MonObj.comp_mul μ, Category.comp_id, comp_toUnit_assoc, hμ, MonObj.comp_mul,
    whiskerRight_fst, whiskerRight_snd, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc,
    mul_right_comm]

/-- A translation is carried through the multiplication from the second factor. -/
theorem whiskerLeft_mulRight_mul (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) :
    A ◁ (GrpObj.mulRight b).hom ≫ μ = μ ≫ (GrpObj.mulRight b).hom := by
  rw [← IsCommMonObj.mul_comm A, BraidedCategory.braiding_naturality_right_assoc,
    mulRight_whiskerRight_mul, ← Category.assoc, IsCommMonObj.mul_comm]

/-- A group of rational points acts by translations. -/
def translationAction (a : G →* (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A)) : G →* Aut A.left :=
  MonoidHom.mk' (fun g => (Over.forget _).mapIso (GrpObj.mulRight (a g))) fun g h => by
    ext1
    change (GrpObj.mulRight (a (g * h))).hom.left =
      (GrpObj.mulRight (a h)).hom.left ≫ (GrpObj.mulRight (a g)).hom.left
    rw [← Over.comp_left]
    congr 1
    simp only [mulRight_hom_eq, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, map_mul]
    rw [mul_comm (toUnit A ≫ a g)]
    exact (mul_assoc _ _ _).symm

variable (a : G →* (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A))

theorem translationAction_hom (g : G) :
    (translationAction a g).hom = (GrpObj.mulRight (a g)).hom.left :=
  rfl

theorem translationAction_comp_hom (g : G) : (translationAction a g).hom ≫ A.hom = A.hom :=
  Over.w (GrpObj.mulRight (a g)).hom

/-- Translations by distinct rational points have no common fixed point. -/
theorem isFreeAction_translationAction (ha : Function.Injective a) :
    Scheme.IsFreeAction (translationAction a) := fun g hg K _ p hp => by
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (p ≫ A.hom)
  let p' : P ⟶ A := Over.homMk p
  have h : p' * (toUnit P ≫ a g) = p' := by
    refine Eq.trans ?_ (Over.OverMorphism.ext (f := p' ≫ (GrpObj.mulRight (a g)).hom) hp)
    rw [mulRight_hom_eq, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc]
  have h' := mul_eq_left.1 h
  rw [Hom.one_def] at h'
  have : Surjective (p ≫ A.hom) :=
    ⟨Function.surjective_to_subsingleton (α := Spec (CommRingCat.of K))
      (β := Spec (CommRingCat.of k)) _⟩
  have : Flat (p ≫ A.hom) := inferInstance
  have := Flat.epi_of_flat_of_surjective (p ≫ A.hom)
  refine hg (ha ((Over.OverMorphism.ext ?_).trans ((map_one a).trans Hom.one_def).symm))
  rw [show toUnit (𝟙_ (Over (Spec (CommRingCat.of k)))) = 𝟙 _ from toUnit_unique _ _,
    Category.id_comp]
  exact (cancel_epi (p ≫ A.hom)).1 (congrArg (fun f : P ⟶ A => f.left) h')

variable [Finite G] {B : Over (Spec (CommRingCat.of k))} {q : A ⟶ B}

/-- A morphism out of a product with `A` which is invariant under the translations factors
uniquely through the product with the quotient. -/
theorem existsUnique_whiskerRight_comp_eq
    (hq : Scheme.IsInvariantQuotient (translationAction a) q.left)
    {T Z : Over (Spec (CommRingCat.of k))} {h : A ⊗ T ⟶ Z}
    (hh : ∀ g, (GrpObj.mulRight (a g)).hom ▷ T ≫ h = h) :
    ∃! h' : B ⊗ T ⟶ Z, q ▷ T ≫ h' = h := by
  have hQ := hq.pullbackMap B.hom T.hom (Over.w q)
  obtain ⟨d, hd, huniq⟩ := hQ.existsUnique_comp_eq (h := h.left) fun g => by
    refine Eq.trans ?_ (congrArg (fun f : A ⊗ T ⟶ Z => f.left) (hh g))
    rw [Over.comp_left]
    congr 1
  have : Epi (q ▷ T).left := by
    rw [Over.whiskerRight_left]
    exact hQ.epi
  have hw : d ≫ Z.hom = (B ⊗ T).hom := by
    rw [← cancel_epi (q ▷ T).left, Over.w (q ▷ T)]
    rw [← Over.w h, ← Category.assoc]
    exact congrArg (· ≫ Z.hom) hd
  refine ⟨Over.homMk d hw, Over.OverMorphism.ext hd, fun h' hh' => Over.OverMorphism.ext ?_⟩
  exact huniq h'.left (congrArg (fun f : A ⊗ T ⟶ Z => f.left) hh')

theorem epi_whiskerRight (hq : Scheme.IsInvariantQuotient (translationAction a) q.left)
    (T : Over (Spec (CommRingCat.of k))) : Epi (q ▷ T) := by
  have : Epi (q ▷ T).left := by
    rw [Over.whiskerRight_left]
    exact (hq.pullbackMap B.hom T.hom (Over.w q)).epi
  exact (Over.forget _).epi_of_epi_map this

/-- The group law passes to the quotient by translations. -/
theorem exists_grpObj_quotient (hq : Scheme.IsInvariantQuotient (translationAction a) q.left) :
    ∃ (_ : GrpObj B) (_ : IsCommMonObj B), IsMonHom q := by
  have hqg (g : G) : (GrpObj.mulRight (a g)).hom ≫ q = q :=
    Over.OverMorphism.ext (hq.comp_eq g)
  obtain ⟨m₁, hm₁, -⟩ := existsUnique_whiskerRight_comp_eq a hq (h := μ[A] ≫ q) fun g => by
    rw [reassoc_of% (mulRight_whiskerRight_mul (a g)), hqg]
  obtain ⟨m₂, hm₂, -⟩ := existsUnique_whiskerRight_comp_eq a hq (h := (β_ A B).hom ≫ m₁) fun g => by
    rw [BraidedCategory.braiding_naturality_left_assoc]
    congr 1
    have := epi_whiskerRight a hq A
    rw [← cancel_epi (q ▷ A), ← whisker_exchange_assoc, hm₁,
      reassoc_of% (whiskerLeft_mulRight_mul (a g)), hqg]
  obtain ⟨i, hi, -⟩ := hq.existsUnique_comp_eq (h := (ι[A] ≫ q).left) fun g => by
    rw [translationAction_hom, ← Over.comp_left]
    congr 1
    have : (GrpObj.mulRight (a g)).hom ≫ ι[A] = ι[A] ≫ (GrpObj.mulRight (a g⁻¹)).hom := by
      simp only [mulRight_hom_eq]
      rw [← Hom.inv_def, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, mul_inv, map_inv,
        GrpObj.comp_inv]
      simp [Hom.inv_def]
    rw [reassoc_of% this, hqg]
  have := hq.epi
  have hiw : i ≫ B.hom = B.hom := by
    rw [← cancel_epi q.left, reassoc_of% hi, Over.w, Over.w]
  refine GrpObj.exists_grpObj_of_epi (epi_whiskerRight a hq) ((β_ B B).hom ≫ m₂) (Over.homMk i hiw)
    ?_ (Over.OverMorphism.ext hi)
  rw [BraidedCategory.braiding_naturality_assoc, tensorHom_def', Category.assoc, hm₂,
    BraidedCategory.braiding_naturality_right_assoc, hm₁, SymmetricCategory.symmetry_assoc]

/-- **The quotient of an abelian variety by a finite group of rational points** is an abelian
variety and the quotient map a homomorphism. -/
theorem exists_quotientAbelianVariety [IsAlgClosed k] [IsAbelianVariety A]
    [IrreducibleSpace A.left] :
    ∃ (B : Over (Spec (CommRingCat.of k))) (q : A ⟶ B) (_ : GrpObj B) (_ : IsCommMonObj B),
      Scheme.IsInvariantQuotient (translationAction a) q.left ∧ IsMonHom q ∧
        IsAbelianVariety B := by
  have : A.left.IsSeparated := ⟨by rw [← terminal.comp_from A.hom]; infer_instance⟩
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  obtain ⟨Y, q₀, hq⟩ := Scheme.exists_isInvariantQuotient (σ := translationAction a) fun x => by
    obtain ⟨c, hcx, hc⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set A.left))
      ⟨x, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
    let p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A :=
      Over.homMk (pointOfClosedPoint A.hom c hc) (pointOfClosedPoint_comp _ _ _)
    obtain ⟨U, hU, hmem⟩ := exists_isAffineOpen_forall_mem A
      (fun g : G => p ≫ (GrpObj.mulRight (a g)).hom)
    obtain ⟨V, hV, hVa, hcV⟩ := Scheme.exists_isStableOpen_isAffineOpen
      (σ := translationAction a) hU (x := c) fun g => by
        have := hmem g
        rwa [Over.comp_left, Scheme.Hom.comp_apply,
          show p.left (IsLocalRing.closedPoint k) = c from
            pointOfClosedPoint_apply A.hom c hc _] at this
    exact ⟨V, hV, hVa, (specializes_iff_mem_closure.2 hcx).mem_open V.isOpen hcV⟩
  obtain ⟨d, hd, -⟩ := hq.existsUnique_comp_eq (translationAction_comp_hom a)
  let q : A ⟶ Over.mk d := Over.homMk q₀ hd
  obtain ⟨grp, comm, hmon⟩ := exists_grpObj_quotient a (q := q) hq
  have : IsProper (q₀ ≫ d) := by rw [hd]; infer_instance
  have : GeometricallyReduced (q₀ ≫ d) := by rw [hd]; infer_instance
  have := hq.isProper d
  have := hq.geometricallyReduced d
  have : IsProper (Over.mk d).hom := ‹IsProper d›
  have : GeometricallyReduced (Over.mk d).hom := ‹GeometricallyReduced d›
  have := IsAbelianVariety.connectedSpace (A := A)
  exact ⟨Over.mk d, q, grp, comm, hq, hmon,
    { toIsAlgebraicVariety := { }
      connectedSpace := hq.connectedSpace }⟩

end AlgebraicGeometry
