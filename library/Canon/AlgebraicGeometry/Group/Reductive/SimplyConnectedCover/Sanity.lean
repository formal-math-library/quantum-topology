import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity

universe u

open CategoryTheory MonoidalCategory
open AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.SimplyConnectedCoverExample

variable (K : Type u) [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

/-- The morphism `G → 1`. -/
def toTrivial (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : G ⟶ trivialGroup K where
  app R := GrpCat.ofHom 1
  naturality _ _ _ := by ext; rfl

/-- The identity of any group is a central isogeny (trivial kernel).
Catalogue: rt-con-simply-connected-cover. -/
theorem isCentralIsogeny_id (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) : IsCentralIsogeny (𝟙 G) := by
  refine ⟨fun y => ⟨y, rfl⟩, ?_, fun R x hx => ?_⟩
  · have : Subsingleton ((𝟙 G : G ⟶ G).app K̄).hom.ker := ⟨fun a b => Subtype.ext <|
      (MonoidHom.mem_ker.mp a.2).trans (MonoidHom.mem_ker.mp b.2).symm⟩
    exact Finite.of_subsingleton
  · have h1 : x = 1 := MonoidHom.mem_ker.mp hx
    rw [h1]
    exact Subgroup.one_mem _

/-- Non-instance: the unit map `1 → 𝔾_a` is not a central isogeny (it misses `1 ∈ K̄ = 𝔾_a(K̄)`),
although its kernel is trivial.
Catalogue: rt-con-simply-connected-cover. -/
theorem not_isCentralIsogeny_unitHom_additiveGroup :
    ¬ IsCentralIsogeny (unitHom K (additiveGroup K)) := by
  rintro ⟨hs, -, -⟩
  obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd (α := AlgebraicClosure K) 1)
  have h := congrArg (Multiplicative.toAdd (α := AlgebraicClosure K)) hx
  exact one_ne_zero h.symm

/-- The kernel of a central isogeny commutes with every point: `ker φ(R) ⊆ Z(G'(R))`.
Catalogue: rt-con-simply-connected-cover. -/
theorem IsCentralIsogeny.commute_of_mem_ker {G' G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {φ : G' ⟶ G}
    (hφ : IsCentralIsogeny φ) (R : CommAlgCat.{u} K) {g : G'.obj R} (hg : g ∈ (φ.app R).hom.ker)
    (h : G'.obj R) : Commute g h := by
  simpa only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply] using
    (hφ.2.2 R hg).2 R (𝟙 R) h trivial

/-- A ring map out of a field kills only `0`. -/
theorem eq_zero_of_map_eq_zero_of_isField {R S F : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    [FunLike F R S] [RingHomClass F R S] (hR : IsField R) (g : F) {y : R} (h : g y = 0) :
    y = 0 := by
  by_contra hy
  obtain ⟨z, hz⟩ := hR.mul_inv_cancel hy
  have := congrArg g hz
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

/-- A reduced finite-type `K`-algebra with connected spectrum, finitely many `K̄`-points and a
`K`-point `e` is `K` itself: every `a` equals `e a`. -/
theorem eq_algebraMap_of_finite_algHom {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [_root_.IsReduced A] [PreconnectedSpace (PrimeSpectrum A)]
    [Finite (A →ₐ[K] AlgebraicClosure K)] (e : A →ₐ[K] K) (a : A) :
    a = algebraMap K A (e a) := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  let f : ↥(closedPoints (PrimeSpectrum A)) → (A →ₐ[K] AlgebraicClosure K) := fun p =>
    haveI : p.1.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2
    haveI : Module.Finite K (A ⧸ p.1.asIdeal) := by
      let := Ideal.Quotient.field p.1.asIdeal
      have : Algebra.FiniteType K (A ⧸ p.1.asIdeal) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p.1.asIdeal)
          Ideal.Quotient.mk_surjective
      exact finite_of_finite_type_of_isJacobsonRing K (A ⧸ p.1.asIdeal)
    (IsAlgClosed.lift (R := K) (S := A ⧸ p.1.asIdeal)).comp (Ideal.Quotient.mkₐ K _)
  have hf : ∀ p x, f p x = 0 ↔ x ∈ p.1.asIdeal := fun p x => by
    have : p.1.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2
    simp only [f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hF := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p.1.asIdeal).mp inferInstance
    exact ⟨fun h => eq_zero_of_map_eq_zero_of_isField hF _ h, fun h => by rw [h, map_zero]⟩
  have hinj : Function.Injective f := fun p q h => Subtype.ext <| PrimeSpectrum.ext <|
    Ideal.ext fun x => by rw [← hf, ← hf, h]
  have := Finite.of_injective f hinj
  have := JacobsonSpace.discreteTopology (Set.toFinite (closedPoints (PrimeSpectrum A)))
  have hP : ∀ J : Ideal A, J.IsPrime → RingHom.ker e ≤ J := fun J hJ => by
    have : (⟨J, hJ⟩ : PrimeSpectrum A) = ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ :=
      isPreconnected_univ.subsingleton trivial trivial
    rw [show J = RingHom.ker e from congrArg PrimeSpectrum.asIdeal this]
  have hb : IsNilpotent (a - algebraMap K A (e a)) := nilpotent_iff_mem_prime.mpr fun J hJ =>
    hP J hJ (by simp only [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self])
  exact sub_eq_zero.mp (IsReduced.eq_zero _ hb)

section SplitTorus

variable (K₀ : Type) [Field K₀] (n : ℕ)

/-- The split torus `𝔾_mⁿ` over `K₀`, `A ↦ (Aˣ)ⁿ`.
Catalogue: rt-con-simply-connected-cover. -/
def gmTorus : CommAlgCat.{0} K₀ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Fin n → Aˣ)
  map f := GrpCat.ofHom ((Units.map (f.hom : _ →* _)).compLeft (Fin n))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate ring `K₀[ℤⁿ] = K₀[T₁^±, …, Tₙ^±]` of `𝔾_mⁿ`. -/
abbrev gmTorusRing : Type := MonoidAlgebra K₀ (Fin n → Multiplicative ℤ)

/-- The character `χ ↦ ∏ tᵢ^{χᵢ}` of `ℤⁿ` attached to `t ∈ (Aˣ)ⁿ`. -/
def gmTorusChar {A : Type} [CommRing A] (t : Fin n → Aˣ) : (Fin n → Multiplicative ℤ) →* Aˣ where
  toFun χ := ∏ i, t i ^ (Multiplicative.toAdd (χ i))
  map_one' := by
    simp only [Pi.one_apply, toAdd_one, zpow_ofNat, pow_zero, Finset.prod_const_one]
  map_mul' χ ψ := by
    simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib]

theorem gmTorusChar_mulSingle {A : Type} [CommRing A] (t : Fin n → Aˣ) (i : Fin n) :
    gmTorusChar n t (Pi.mulSingle i (Multiplicative.ofAdd 1)) = t i := by
  simp only [gmTorusChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp only [Pi.mulSingle_eq_same, toAdd_ofAdd, zpow_ofNat, pow_one]
  · intro j _ hj
    simp only [Pi.mulSingle_eq_of_ne hj, toAdd_one, zpow_ofNat, pow_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, Pi.mulSingle_eq_same, toAdd_ofAdd, zpow_ofNat,
      pow_one, IsEmpty.forall_iff]

/-- A character of `ℤⁿ` is determined by its values on the basis. -/
theorem gmTorusChar_ext {A : Type} [CommMonoid A] {f g : (Fin n → Multiplicative ℤ) →* A}
    (h : ∀ i, f (Pi.mulSingle i (Multiplicative.ofAdd 1)) =
      g (Pi.mulSingle i (Multiplicative.ofAdd 1))) : f = g := by
  refine MonoidHom.functions_ext _ _ _ fun i x => ?_
  have := MonoidHom.ext_mint (f := f.comp (MonoidHom.mulSingle (fun _ : Fin n => _) i))
    (g := g.comp (MonoidHom.mulSingle (fun _ : Fin n => _) i)) (h i)
  exact DFunLike.congr_fun this x

/-- `K₀[ℤⁿ]` corepresents `𝔾_mⁿ`, so `𝔾_mⁿ` is an affine group scheme. -/
def gmTorusCorep :
    (gmTorus K₀ n ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K₀ (gmTorusRing K₀ n)) where
  homEquiv {Y} :=
    { toFun := fun f => fun i =>
        ((MonoidAlgebra.lift K₀ Y (Fin n → Multiplicative ℤ)).symm f.hom).toHomUnits
          (Pi.mulSingle i (Multiplicative.ofAdd 1))
      invFun := fun t => CommAlgCat.ofHom (MonoidAlgebra.lift K₀ Y (Fin n → Multiplicative ℤ)
        ((Units.coeHom Y).comp (gmTorusChar n (t : Fin n → (Y : Type)ˣ))))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs =>
          rw [← (MonoidAlgebra.lift K₀ Y (Fin n → Multiplicative ℤ)).apply_symm_apply f.hom]
        congr 1
        refine gmTorusChar_ext n fun i => ?_
        rw [MonoidHom.comp_apply, gmTorusChar_mulSingle]
        rfl
      right_inv := fun t => by
        funext i
        apply Units.ext
        let t' : Fin n → (Y : Type)ˣ := t
        change (MonoidAlgebra.lift K₀ Y (Fin n → Multiplicative ℤ)
          ((Units.coeHom Y).comp (gmTorusChar n t'))) (MonoidAlgebra.single _ 1) = (t' i : Y)
        rw [MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, gmTorusChar_mulSingle]
        rfl }
  homEquiv_comp g f := by
    funext i
    apply Units.ext
    rfl

instance : (gmTorus K₀ n ⋙ forget GrpCat).IsCorepresentable :=
  (gmTorusCorep K₀ n).isCorepresentable

/-- The points `(Aˣ)ⁿ` of `𝔾_mⁿ` commute, so the commutator subgroup of `𝔾_mⁿ(A)` is trivial. -/
theorem commutator_gmTorus_eq_bot (A : CommAlgCat.{0} K₀) :
    commutator ((gmTorus K₀ n).obj A) = ⊥ := by
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x _
  exact Subgroup.mem_centralizer_iff.mpr fun y _ => mul_comm (G := Fin n → (A : Type)ˣ) y x

variable [PerfectField K₀]

end SplitTorus

end AlgebraicGeometry.AffineGroupScheme.SimplyConnectedCoverExample

