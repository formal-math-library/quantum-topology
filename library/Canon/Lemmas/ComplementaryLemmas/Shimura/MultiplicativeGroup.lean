/-
The model of the Shimura variety of the multiplicative group.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.CyclotomicDensity
import Canon.Lemmas.ComplementaryLemmas.Shimura.LineUnits
import Canon.Lemmas.ComplementaryLemmas.Shimura.TorusModel

/-!
# The Shimura variety of the multiplicative group

The Shimura variety of the multiplicative group `GL(ℚ)` has finitely many points at each level `K`,
the ideles modulo `ℚ` and `K`. The automorphisms of the complex numbers act on the roots of unity
through ideles.

* `ComplementaryLemmas.MultiplicativeShimura.reflexField_eq`: the reflex field.
* `ComplementaryLemmas.MultiplicativeShimura.finite_points`: there are finitely many points at each level.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct ShimuraDatum
open LinearMap.GeneralLinearGroup ComplementaryLemmas.EquivariantFunctions ComplementaryLemmas.AlgebraicSubgroup
open ComplementaryLemmas.TorusTower ComplementaryLemmas.LineUnits ComplementaryLemmas.CyclotomicIdele IsDedekindDomain
open LinearMap (GeneralLinearGroup)
open scoped IsDedekindDomain.FiniteAdeleRing

namespace ComplementaryLemmas.MultiplicativeShimura

variable {G : AlgebraicSubgroup ℚ ℚ}

/-- The points of a subgroup of the general linear group of a line commute. -/
instance isMulCommutative (A : Type) [CommRing A] [Algebra ℚ A] :
    IsMulCommutative (G.points A) :=
  ⟨⟨fun a b => Subtype.ext (injective_det (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_comm]))⟩⟩

variable (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] ℚ)),
  g ∈ G.points A)

/-- The points of the multiplicative group that belong to the units. -/
def ofUnits (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ →* G.points A :=
  (unitsEquiv A).symm.toMonoidHom.codRestrict (G.points A) fun _ => hG A _

/-- Maps of algebras act on the points of the multiplicative group. -/
theorem pointsMap_ofUnits {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (c : Aˣ) :
    pointsMap G f (ofUnits hG A c) = ofUnits hG B (Units.map (f : A →* B) c) :=
  Subtype.ext (glMap_unitsEquiv_symm f c)

/-- The action of the automorphisms of the complex numbers on the roots of unity, with values in the
multiplicative group. -/
def character : (ℂ ≃ₐ[ℚ] ℂ) →* G.points 𝔸ᶠ[ℤ, ℚ] :=
  (ofUnits hG 𝔸ᶠ[ℤ, ℚ]).comp ((cyclotomicIdele ℂ).comp (MulSemiringAction.toRingAut _ ℂ))

/-- The ideles that belong to the rational points of a level form an open subgroup. -/
theorem isOpen_comap_ratLevel (K : levels G) :
    IsOpen ((ratLevel G K).comap (ofUnits hG 𝔸ᶠ[ℤ, ℚ]) : Set 𝔸ᶠ[ℤ, ℚ]ˣ) :=
  IsOpen.preimage ((continuous_unitsEquiv_symm _).subtype_mk _)
    (Subgroup.isOpen_mono le_sup_right K.2.2.2 : IsOpen (ratLevel G K : Set (G.points 𝔸ᶠ[ℤ, ℚ])))

/-- The ideles that belong to the rational points of a level contain the rational numbers. -/
theorem unitEmbedding_mem_comap_ratLevel (K : levels G) (x : ℚˣ) :
    FiniteAdeleRing.unitEmbedding ℤ ℚ x ∈ (ratLevel G K).comap (ofUnits hG 𝔸ᶠ[ℤ, ℚ]) :=
  Subgroup.mem_sup_left ⟨_, pointsMap_ofUnits hG (Algebra.ofId ℚ 𝔸ᶠ[ℤ, ℚ]) x⟩

/-- The automorphisms of the complex numbers permute the points of each level through their action
on the roots of unity of some order. -/
theorem isCyclotomic_character (K : levels G) : IsCyclotomic (character hG) (ratLevel G K) := by
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_inv_mul_cyclotomicIdele_mem (isOpen_comap_ratLevel hG K)
      (unitEmbedding_mem_comap_ratLevel hG K) (unitsEquiv 𝔸ᶠ[ℤ, ℚ] t)
    have ht : ofUnits hG 𝔸ᶠ[ℤ, ℚ] (unitsEquiv 𝔸ᶠ[ℤ, ℚ] t) = t :=
      Subtype.ext ((unitsEquiv 𝔸ᶠ[ℤ, ℚ]).symm_apply_apply t.1)
    rw [Subgroup.mem_comap, map_mul, map_inv, ht] at hσ
    exact ⟨.ofRingEquiv (f := σ) fun q => map_ratCast σ q, hσ⟩
  · obtain ⟨N, hN, h⟩ := exists_forall_cyclotomicIdele_mem (L := ℂ) (isOpen_comap_ratLevel hG K)
    exact ⟨N, hN, fun σ hσ => h _ hσ⟩

omit hG in
/-- Conjugation by an element of `GL(ℂ ⊗ ℚ)` is trivial. -/
theorem conjHodge_eq (h : HodgeStructure ℚ ℚ) (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ)) :
    conjHodge h g = h.hodgeActionC :=
  MonoidHom.ext fun z => injective_det <| by
    change det ℂ (g * h.hodgeActionC z * g⁻¹) = det ℂ (h.hodgeActionC z)
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

omit hG in
/-- The domain of the multiplicative group is a point. -/
instance subsingleton_shimuraDomain (h : HodgeStructure ℚ ℚ) : Subsingleton (shimuraDomain G h) :=
  ⟨fun ⟨_, g, hg⟩ ⟨_, g', hg'⟩ => Subtype.ext <| hg.symm.trans <| (conjHodge_eq h g).trans <|
    (conjHodge_eq h g').symm.trans hg'⟩

omit hG in
/-- The reflex field of the multiplicative group is the field of the numbers that are fixed by all
automorphisms of the complex numbers. -/
theorem reflexField_eq {μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ)}
    (hμ : ∀ z x, (μ z : Module.End ℂ (ℂ ⊗[ℚ] ℚ)) x = (z : ℂ) • x) : reflexField G μ = base := by
  have h1 (z : ℂˣ) : det ℂ (μ z) = z := det_eq (hμ z)
  have h2 : {σ | IsReflexConjugate G μ σ} = Set.univ := Set.eq_univ_of_forall fun σ =>
    ⟨1, one_mem _, fun z => injective_det (by
      rw [det_glMap, one_mul, inv_one, mul_one, h1, h1]
      rfl)⟩
  ext x
  refine (IntermediateField.mem_fixedField_iff _ x).trans ?_
  rw [h2, Subgroup.closure_univ]
  exact ⟨fun h σ => h σ trivial, fun h σ _ => h σ⟩

include hG in
/-- The Shimura variety of the multiplicative group has finitely many points at each level. -/
theorem finite_points (h : HodgeStructure ℚ ℚ) (K : levels G) : Finite (ShimuraPoints G h K.1) :=
  finite_shimuraPoints (isCyclotomic_character hG) (fun g _ => conjHodge_eq h g) K

end ComplementaryLemmas.MultiplicativeShimura
