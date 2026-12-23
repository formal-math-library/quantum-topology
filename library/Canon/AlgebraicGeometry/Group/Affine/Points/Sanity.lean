import Canon.AlgebraicGeometry.Group.Affine.Points
import Canon.AlgebraicGeometry.Group.Reductive.Simple
import Canon.Lemmas.AffineGroupScheme.Examples
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace AlgebraicGeometry.AffineGroupScheme.PointsGroupSanity

universe u

open CategoryTheory Polynomial PointsExample

section General

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The group homomorphism `G(φ) : G(R) → G(S)` that functoriality gives for a `k`-algebra map
`φ : R → S`. -/
def pointsGroupMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) : pointsGroup G R →* pointsGroup G S :=
  (G.map (CommAlgCat.ofHom φ)).hom

/-- `G` of the identity is the identity on points. -/
theorem pointsGroupMap_id (R : Type u) [CommRing R] [Algebra k R] :
    pointsGroupMap G (AlgHom.id k R) = MonoidHom.id (pointsGroup G R) :=
  congrArg GrpCat.Hom.hom (G.map_id (CommAlgCat.of k R))

/-- `G` of a composite is the composite on points. -/
theorem pointsGroupMap_comp {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra k T] (ψ : S →ₐ[k] T) (φ : R →ₐ[k] S) :
    pointsGroupMap G (ψ.comp φ) = (pointsGroupMap G ψ).comp (pointsGroupMap G φ) :=
  congrArg GrpCat.Hom.hom (G.map_comp (CommAlgCat.ofHom φ) (CommAlgCat.ofHom ψ))

/-- The underlying set of `G(R)`: the `k`-algebra maps `O(G) → R`, the morphisms of
`CommAlgCat k` out of the `k`-algebra `O(G)` that corepresents `G`. -/
noncomputable def homEquivPointsGroup (R : Type u) [CommRing R] [Algebra k R] :
    ((G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of k R) ≃ pointsGroup G R :=
  (G ⋙ forget GrpCat).corepresentableBy.homEquiv

/-- On underlying sets `G(φ)` is post-composition with `φ`: the point `x : O(G) → R` goes to
`φ ∘ x : O(G) → S`. -/
theorem homEquivPointsGroup_comp {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (x : (G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of k R) :
    homEquivPointsGroup G S (x ≫ CommAlgCat.ofHom φ) =
      pointsGroupMap G φ (homEquivPointsGroup G R x) :=
  (G ⋙ forget GrpCat).corepresentableBy.homEquiv_comp (CommAlgCat.ofHom φ) x

/-- A point over a product of algebras is a pair of points: `G(R × S) → G(R) × G(S)`, given by
the two projections, is bijective. -/
theorem bijective_pointsGroupMap_fst_snd (R S : Type u) [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] :
    Function.Bijective fun x : pointsGroup G (R × S) =>
      (pointsGroupMap G (AlgHom.fst k R S) x, pointsGroupMap G (AlgHom.snd k R S) x) := by
  let e : ((G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of k (R × S)) ≃
      ((G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of k R) ×
        ((G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of k S) :=
    { toFun f := (f ≫ CommAlgCat.ofHom (AlgHom.fst k R S), f ≫ CommAlgCat.ofHom (AlgHom.snd k R S))
      invFun p := CommAlgCat.ofHom (p.1.hom.prod p.2.hom)
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : (fun x : pointsGroup G (R × S) =>
      (pointsGroupMap G (AlgHom.fst k R S) x, pointsGroupMap G (AlgHom.snd k R S) x)) =
      ((homEquivPointsGroup G (R × S)).symm.trans
        (e.trans ((homEquivPointsGroup G R).prodCongr (homEquivPointsGroup G S)))) := by
    funext x
    obtain ⟨y, rfl⟩ := (homEquivPointsGroup G (R × S)).surjective x
    rw [← homEquivPointsGroup_comp, ← homEquivPointsGroup_comp]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [h]
  exact Equiv.bijective _

/-- The number of points over a product is the product of the numbers of points. -/
theorem card_pointsGroup_prod (R S : Type u) [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] :
    Nat.card (pointsGroup G (R × S)) = Nat.card (pointsGroup G R) * Nat.card (pointsGroup G S) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective_pointsGroupMap_fst_snd G R S)),
    Nat.card_prod]

/-- Over the zero ring an affine group scheme has only the identity point. -/
theorem subsingleton_pointsGroup (R : Type u) [CommRing R] [Algebra k R] [Subsingleton R] :
    Subsingleton (pointsGroup G R) :=
  haveI : Subsingleton ((G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of k R) :=
    ⟨fun f g => CommAlgCat.hom_ext (AlgHom.ext fun a =>
      Subsingleton.elim (α := R) (f.hom a) (g.hom a))⟩
  (homEquivPointsGroup G R).symm.subsingleton

/-- A morphism `f : H → G` of affine group schemes is a family of group homomorphisms
`H(R) → G(R)` on points, compatible with `H(φ)` and `G(φ)`. -/
theorem app_pointsGroupMap {H : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] (f : H ⟶ G) {R S : Type u} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (x : pointsGroup H R) :
    (f.app (CommAlgCat.of k S)).hom (pointsGroupMap H φ x) =
      pointsGroupMap G φ ((f.app (CommAlgCat.of k R)).hom x) :=
  congrArg (fun g => g.hom x) (f.naturality (CommAlgCat.ofHom φ))

/-- The carrier of `pointsGroup G R` is the group of values `valueGroup G R` of the library of
linear algebraic groups. -/
theorem coe_pointsGroup (R : Type u) [CommRing R] [Algebra k R] :
    (pointsGroup G R : Type u) = valueGroup G R :=
  rfl

end General

/-- No affine group scheme over `ℤ` has exactly two points over every ring: a constant group
functor of order two is not affine. -/
theorem not_forall_card_pointsGroup_eq_two (G : CommAlgCat.{0} ℤ ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] :
    ¬ ∀ (R : Type) [CommRing R] [Algebra ℤ R], Nat.card (pointsGroup G R) = 2 := by
  intro h
  have h1 : Nat.card (pointsGroup G PUnit) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨subsingleton_pointsGroup G PUnit, ⟨1⟩⟩
  have h2 := h PUnit
  omega

section Additive

variable (k : Type u) [CommRing k]

/-- The `R`-points of the additive group: `𝔾_a(R) = (R, +)`. -/
def pointsGroupAdditiveEquiv (R : Type u) [CommRing R] [Algebra k R] :
    pointsGroup (additiveGroup k) R ≃* Multiplicative R :=
  MulEquiv.refl _

/-- On the points of the additive group, `𝔾_a(φ)` is `φ` itself. -/
theorem pointsGroupAdditiveEquiv_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (x : pointsGroup (additiveGroup k) R) :
    pointsGroupAdditiveEquiv k S (pointsGroupMap (additiveGroup k) φ x) =
      Multiplicative.ofAdd (φ (pointsGroupAdditiveEquiv k R x).toAdd) :=
  rfl

/-- A point `a` of `𝔾_a(R)` is one `k`-algebra map `k[X] → R`, the one with `X ↦ a`. -/
theorem existsUnique_algHom_pointsGroup_additiveGroup {R : Type u} [CommRing R] [Algebra k R]
    (a : pointsGroup (additiveGroup k) R) :
    ∃! x : k[X] →ₐ[k] R, x X = (pointsGroupAdditiveEquiv k R a).toAdd :=
  ⟨aeval (pointsGroupAdditiveEquiv k R a).toAdd, aeval_X _,
    fun _ hy => Polynomial.algHom_ext (hy.trans (aeval_X _).symm)⟩

/-- `𝔾_a(ℤ/6)` has six elements. -/
theorem card_pointsGroup_additiveGroup_zmod_six :
    Nat.card (pointsGroup (additiveGroup ℤ) (ZMod 6)) = 6 := by
  rw [Nat.card_congr (pointsGroupAdditiveEquiv ℤ (ZMod 6)).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `𝔾_a(ℤ/2 × ℤ/2)` is the four-group, with the additive law of the ring and not a cyclic
one. -/
theorem not_isCyclic_pointsGroup_additiveGroup :
    ¬ IsCyclic (pointsGroup (additiveGroup ℤ) (ZMod 2 × ZMod 2)) := by
  intro h
  have hexp : Monoid.exponent (pointsGroup (additiveGroup ℤ) (ZMod 2 × ZMod 2)) ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by
      change Multiplicative.ofAdd (2 • (pointsGroupAdditiveEquiv ℤ (ZMod 2 × ZMod 2) x).toAdd) = 1
      rw [show 2 • (pointsGroupAdditiveEquiv ℤ (ZMod 2 × ZMod 2) x).toAdd = 0 by
        generalize (pointsGroupAdditiveEquiv ℤ (ZMod 2 × ZMod 2) x).toAdd = y
        revert y
        decide]
      rfl
  have hcard : Nat.card (pointsGroup (additiveGroup ℤ) (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_congr (pointsGroupAdditiveEquiv ℤ (ZMod 2 × ZMod 2)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  rw [IsCyclic.exponent_eq_card, hcard] at hexp
  omega

end Additive

section Units

variable (k : Type u) [CommRing k]

/-- The `R`-points of the multiplicative group: `𝔾_m(R) = Rˣ`. -/
def pointsGroupUnitsEquiv (R : Type u) [CommRing R] [Algebra k R] :
    pointsGroup (unitsGroup k) R ≃* Rˣ :=
  MulEquiv.refl _

/-- On the points of the multiplicative group, `𝔾_m(φ)` is `φ` on units. -/
theorem pointsGroupUnitsEquiv_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (x : pointsGroup (unitsGroup k) R) :
    (pointsGroupUnitsEquiv k S (pointsGroupMap (unitsGroup k) φ x) : S) =
      φ (pointsGroupUnitsEquiv k R x) :=
  rfl

/-- `𝔾_m(ℤ) = {1, -1}`. -/
theorem card_pointsGroup_unitsGroup_int : Nat.card (pointsGroup (unitsGroup ℤ) ℤ) = 2 := by
  rw [Nat.card_congr (pointsGroupUnitsEquiv ℤ ℤ).toEquiv, Nat.card_eq_fintype_card]
  rfl

/-- `𝔾_m(ℤ/5)` has four elements: the points depend on the algebra `R`, and are not the points
over the base ring. -/
theorem card_pointsGroup_unitsGroup_zmod_five :
    Nat.card (pointsGroup (unitsGroup ℤ) (ZMod 5)) = 4 := by
  rw [Nat.card_congr (pointsGroupUnitsEquiv ℤ (ZMod 5)).toEquiv, Nat.card_eq_fintype_card]
  rfl

/-- `𝔾_m(ℚ)` is infinite. -/
theorem infinite_pointsGroup_unitsGroup_rat : Infinite (pointsGroup (unitsGroup ℤ) ℚ) :=
  (pointsGroupUnitsEquiv ℤ ℚ).toEquiv.infinite_iff.mpr <|
    Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℚ) + 1) (by positivity)) fun m n h => by
      simpa using congrArg Units.val h

end Units

end AlgebraicGeometry.AffineGroupScheme.PointsGroupSanity
