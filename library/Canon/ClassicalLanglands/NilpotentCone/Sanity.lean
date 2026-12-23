/-
Tests for the nilpotent cone and the Weyl group of a torus.
-/
import Canon.ClassicalLanglands.AdjointRepresentation.Sanity
import Canon.ClassicalLanglands.NilpotentCone
import Canon.ClassicalLanglands.Representation.Weight.Sanity
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdditiveSubgroup
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.DiagonalTorus
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylRootDatum
import Canon.RepresentationTheory.PolynomialInvariants
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tests for the nilpotent cone and the Weyl group of a torus

* An element is in the cone if and only if its left-invariant derivation acts locally nilpotently on
  the functions on the group. In characteristic zero these are the tangent vectors of homomorphisms
  from the additive group.
* For a closed subgroup of `GL_n` the cone consists of the nilpotent matrices. For `SL_n` these are
  the zeros of the coefficients of the characteristic polynomial. The cone of the multiplicative
  group is zero.
* The Weyl group of a closed torus is the quotient of the normaliser by the centraliser. It is
  finite, it is trivial for a torus of central points, and it contains the Weyl group of the torus
  in a closed subgroup.
* For a maximal torus of a connected reductive group it is the Weyl group of the root datum, and the
  quotient of the normaliser by the torus.
* For the diagonal torus of `GL_n` it is the symmetric group. For that of `SL₂` it consists of `1`
  and `-1`, and its invariant functions are the even ones.
-/

noncomputable section

namespace HopfAlgebra.NilpotentConeSanity

open Matrix WithConv PointDerivationSanity AdjointRepresentationSanity

universe u v

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- Zero is in the cone. -/
theorem zero_mem_nilpotentCone : (0 : PointDerivation k H) ∈ nilpotentCone k H := fun M => by
  rw [map_zero]
  exact IsNilpotent.zero

/-- The cone is stable under scalars. -/
theorem smul_mem_nilpotentCone (c : k) {ξ : PointDerivation k H} (hξ : ξ ∈ nilpotentCone k H) :
    c • ξ ∈ nilpotentCone k H := fun M => by
  rw [show PointDerivation.differential M (c • ξ) = c • PointDerivation.differential M ξ from
    map_smul (PointDerivation.differential M).toLinearMap c ξ]
  exact (hξ M).smul c

/-- An element is in the cone if and only if a power of its left-invariant derivation kills each
function on the group. -/
theorem mem_nilpotentCone_iff_functions (ξ : PointDerivation k H) :
    ξ ∈ nilpotentCone k H ↔ ∀ f : H, ∃ n : ℕ, (invariantDerivation k H ξ)^[n] f = 0 :=
  NilpotentTangent.mem_nilpotentCone_iff_functions

open Module.GeneralLinearBasis GeneralLinearQuotient in
/-- For a closed subgroup of `GL_n` the cone consists of the elements with a nilpotent matrix. -/
theorem mem_nilpotentCone_iff_of_surjective {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {n : ℕ} {φ : CoordRing k n →ₐc[k] H} (hφ : Function.Surjective φ) (ξ : PointDerivation k H) :
    ξ ∈ nilpotentCone k H ↔
      IsNilpotent (Matrix.of fun i j => PointDerivation.toForm k H ξ (φ (entry k n i j))) :=
  NilpotentTangent.mem_nilpotentCone_iff_of_surjective hφ

/-- A homomorphism of affine groups takes the cone to the cone. -/
theorem map_mem_nilpotentCone {H' : Type v} [CommRing H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    {ξ : PointDerivation k H} (hξ : ξ ∈ nilpotentCone k H) :
    PointDerivation.map φ ξ ∈ nilpotentCone k H' :=
  NilpotentTangent.map_mem_nilpotentCone φ hξ

open Polynomial in
attribute [local instance] HopfPoint.AdditiveGroup.bialgebra in
/-- In characteristic zero the cone consists of the tangent vectors of homomorphisms from the
additive group. -/
theorem mem_nilpotentCone_iff_exists_bialgHom {k H : Type} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] (ξ : PointDerivation k H) :
    ξ ∈ nilpotentCone k H ↔ ∃ ψ : H →ₐc[k] k[X],
      ∀ f, PointDerivation.toForm k H ξ f = (ψ f).coeff 1 :=
  NilpotentTangent.mem_nilpotentCone_iff_exists_bialgHom

/-- The elements of the Weyl group are those that come from a point that normalises the torus. -/
private theorem mem_torusWeylGroup_iff [IsAlgClosed k] [CharZero k] {X : Type*} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
    (hφ : Function.Surjective φ)
    {σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k]
      PointDerivation k (AddMonoidAlgebra k X)} :
    σ ∈ torusWeylGroup φ ↔ ∃ g ∈ Subgroup.normalizer (Set.range (torusPointHom φ)),
      ∀ x, PointDerivation.map φ (σ x) =
        lieAdjointRepresentation k H g (PointDerivation.map φ x) := by
  have e : torusWeylGroup φ = (torusWeylAction hφ).range := by
    first
    | rfl
    | exact dif_pos hφ
    | exact iSup_pos hφ
    | exact iInf_pos hφ
    | (unfold torusWeylGroup; rfl)
  rw [e]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g.1, g.2, fun x => map_torusAdjoint hφ g x⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨QuotientGroup.mk ⟨g, hg⟩, LinearEquiv.ext fun x => map_injective_of_surjective hφ
      ((map_torusAdjoint hφ ⟨g, hg⟩ x).trans (h x).symm)⟩

end General

section Weyl

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- The points of a torus separate its functions. -/
private theorem eq_zero_of_forall_point {u : AddMonoidAlgebra k X}
    (h : ∀ s : AddMonoidAlgebra k X →ₐ[k] k, s u = 0) : u = 0 := by
  let χ : X → (Multiplicative X →* k) →* k := fun x =>
    { toFun := fun s => s (Multiplicative.ofAdd x), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hχ : Function.Injective χ := fun a b hab =>
    BorelTorus.eq_of_forall_character fun s => DFunLike.congr_fun hab s
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  by_cases hx : x ∈ u.coeff.support
  · refine linearIndependent_iff'.1 ((linearIndependent_monoidHom (Multiplicative X →* k) k).comp
      χ hχ) u.coeff.support (fun y => u.coeff y) (funext fun s => ?_) x hx
    have hs := h (AddMonoidAlgebra.lift k k X s)
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum] at hs
    simpa [χ, Finset.sum_apply] using hs
  · simpa using hx

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- A point that commutes with the points of a torus fixes the Lie algebra of the torus. -/
private theorem adjoint_map_eq_self {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ s, torusPointHom φ s * g = g * torusPointHom φ s)
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    lieAdjointRepresentation k H g (PointDerivation.map φ x) = PointDerivation.map φ x := by
  have h (a : H) : φ (pointConjugation g.ofConv a) = φ a :=
    sub_eq_zero.1 <| eq_zero_of_forall_point fun s => by
      rw [map_sub, sub_eq_zero]
      change (torusPointHom φ (toConv s)).ofConv (pointConjugation g.ofConv a) =
        (torusPointHom φ (toConv s)).ofConv a
      rw [← apply_conj, ← hg, mul_inv_cancel_right]
  exact PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ x) (h a)

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- A point that normalises a closed torus acts on the Lie algebra of the torus. -/
private theorem exists_linearMap_of_mem_normalizer (hφ : Function.Surjective φ)
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ Subgroup.normalizer (Set.range (torusPointHom φ))) :
    ∃ f : PointDerivation k (AddMonoidAlgebra k X) →ₗ[k] PointDerivation k (AddMonoidAlgebra k X),
      ∀ x, PointDerivation.map φ (f x) =
        lieAdjointRepresentation k H g (PointDerivation.map φ x) := by
  have hker : RingHom.ker ((φ : H →ₐ[k] AddMonoidAlgebra k X) :
      H →+* AddMonoidAlgebra k X) ≤
      RingHom.ker (((φ : H →ₐ[k] AddMonoidAlgebra k X).comp (pointConjugation g.ofConv)) :
        H →+* AddMonoidAlgebra k X) := fun a ha =>
    eq_zero_of_forall_point fun s => by
      obtain ⟨t, ht⟩ := (Subgroup.mem_normalizer_iff_conj_image_eq.1 hg).subset
        (Set.mem_image_of_mem _ ⟨toConv s, rfl⟩)
      change s (φ (pointConjugation g.ofConv a)) = 0
      rw [show s (φ (pointConjugation g.ofConv a)) =
        (torusPointHom φ (toConv s)).ofConv (pointConjugation g.ofConv a) from rfl, ← apply_conj,
        show g * torusPointHom φ (toConv s) * g⁻¹ = torusPointHom φ t from ht.symm]
      change t.ofConv (φ a) = 0
      rw [show φ a = 0 from ha, map_zero]
  let c := AlgHom.liftOfSurjective (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ
    ((φ : H →ₐ[k] AddMonoidAlgebra k X).comp (pointConjugation g.ofConv)) hker
  have hc : ∀ a, c (φ a) = φ (pointConjugation g.ofConv a) := fun a =>
    AlgHom.liftOfSurjective_apply _ hφ _ hker a
  have hε : ∀ b, Coalgebra.counit (R := k) (c b) = Coalgebra.counit (R := k) b := fun b => by
    obtain ⟨a, rfl⟩ := hφ b
    rw [hc, CoalgHomClass.counit_comp_apply, counit_pointConjugation]
    exact (CoalgHomClass.counit_comp_apply φ a).symm
  let f : PointDerivation k (AddMonoidAlgebra k X) →ₗ[k]
      PointDerivation k (AddMonoidAlgebra k X) :=
    { toFun := fun x => PointDerivation.mk (PointDerivation.toForm k _ x ∘ₗ c.toLinearMap)
        fun a b => by
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
            PointDerivation.toForm_mul, hε]
      map_add' := fun x y => PointDerivation.ext fun a => by
        simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, PointDerivation.toForm_mk]
        rfl
      map_smul' := fun r x => PointDerivation.ext fun a => by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
          PointDerivation.toForm_mk, RingHom.id_apply]
        rfl }
  exact ⟨f, fun x => PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ x) (hc a)⟩

/-- A point that normalises a closed torus induces an element of the Weyl group. -/
private theorem exists_mem_torusWeylGroup (hφ : Function.Surjective φ)
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ Subgroup.normalizer (Set.range (torusPointHom φ))) :
    ∃ σ ∈ torusWeylGroup φ, ∀ x, PointDerivation.map φ (σ x) =
      lieAdjointRepresentation k H g (PointDerivation.map φ x) := by
  obtain ⟨f, hf⟩ := exists_linearMap_of_mem_normalizer hφ hg
  obtain ⟨f', hf'⟩ := exists_linearMap_of_mem_normalizer hφ (inv_mem hg)
  have h (a b : WithConv (H →ₐ[k] k)) (hab : a * b = 1) (y : PointDerivation k H) :
      lieAdjointRepresentation k H a (lieAdjointRepresentation k H b y) = y :=
    (LinearMap.congr_fun (map_mul (lieAdjointRepresentation k H) a b) y).symm.trans
      ((congrArg (fun c => lieAdjointRepresentation k H c y) hab).trans
        (LinearMap.congr_fun (map_one (lieAdjointRepresentation k H)) y))
  have h₁ : f ∘ₗ f' = LinearMap.id := LinearMap.ext fun x => map_injective_of_surjective hφ
    ((hf (f' x)).trans ((congrArg (lieAdjointRepresentation k H g) (hf' x)).trans
      (h _ _ (mul_inv_cancel g) _)))
  have h₂ : f' ∘ₗ f = LinearMap.id := LinearMap.ext fun x => map_injective_of_surjective hφ
    ((hf' (f x)).trans ((congrArg (lieAdjointRepresentation k H g⁻¹) (hf x)).trans
      (h _ _ (inv_mul_cancel g) _)))
  exact ⟨LinearEquiv.ofLinear f f' h₁ h₂, (mem_torusWeylGroup_iff hφ).2 ⟨g, hg, hf⟩, hf⟩

/-- The Weyl group of a closed torus is the quotient of the normaliser by the centraliser, and the
class of a point acts on the Lie algebra of the torus by the adjoint action of the point. -/
theorem exists_mulEquiv_quotient (hφ : Function.Surjective φ) :
    ∃ e : Subgroup.normalizer (Set.range (torusPointHom φ)) ⧸
        (Subgroup.centralizer (Set.range (torusPointHom φ))).subgroupOf
          (Subgroup.normalizer (Set.range (torusPointHom φ))) ≃* torusWeylGroup φ,
      ∀ (g : Subgroup.normalizer (Set.range (torusPointHom φ))) x,
        PointDerivation.map φ ((e g : _ ≃ₗ[k] _) x) =
          lieAdjointRepresentation k H g (PointDerivation.map φ x) := by
  have hinj := map_injective_of_surjective hφ
  choose σ hσ hx using fun g : Subgroup.normalizer (Set.range (torusPointHom φ)) =>
    exists_mem_torusWeylGroup hφ g.2
  have hmul (g h) : σ (g * h) = σ g * σ h := LinearEquiv.ext fun x => hinj <|
    (hx (g * h) x).trans <|
      (LinearMap.congr_fun (map_mul (lieAdjointRepresentation k H) g.1 h.1) _).trans <|
        (congrArg (lieAdjointRepresentation k H g.1) (hx h x)).symm.trans (hx g (σ h x)).symm
  let a : Subgroup.normalizer (Set.range (torusPointHom φ)) →* torusWeylGroup φ :=
    MonoidHom.mk' (fun g => ⟨σ g, hσ g⟩) fun g h => Subtype.ext (hmul g h)
  have hsurj : Function.Surjective a := fun ⟨τ, hτ⟩ => by
    obtain ⟨g, hg, h⟩ := (mem_torusWeylGroup_iff hφ).1 hτ
    exact ⟨⟨g, hg⟩, Subtype.ext (LinearEquiv.ext fun x =>
      hinj ((hx ⟨g, hg⟩ x).trans (h x).symm))⟩
  have hker : (Subgroup.centralizer (Set.range (torusPointHom φ))).subgroupOf
      (Subgroup.normalizer (Set.range (torusPointHom φ))) = a.ker := by
    refine Subgroup.ext fun g => ⟨fun h => MonoidHom.mem_ker.2 (Subtype.ext
      (LinearEquiv.ext fun x => hinj ((hx g x).trans (adjoint_map_eq_self (fun s =>
        Subgroup.mem_centralizer_iff.1 (Subgroup.mem_subgroupOf.1 h) _ ⟨s, rfl⟩) x)))),
      fun h => Subgroup.mem_subgroupOf.2 (Subgroup.mem_centralizer_iff.2 ?_)⟩
    rintro _ ⟨t, rfl⟩
    refine (FurtherTheory.mul_torusPointHom_comm (fun x => ?_) t).symm
    exact (hx g x).symm.trans (congrArg (PointDerivation.map φ)
      (LinearEquiv.congr_fun (congrArg Subtype.val (MonoidHom.mem_ker.1 h)) x))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective a hsurj), fun g x => hx g x⟩

/-- The Weyl group of a closed torus in a linear algebraic group is finite. -/
theorem finite_torusWeylGroup [Algebra.FiniteType k H] (hφ : Function.Surjective φ) :
    Finite (torusWeylGroup φ) :=
  HopfAlgebra.finite_torusWeylGroup hφ

/-- The Weyl group of a closed torus of central points is trivial, however large the group is. -/
theorem torusWeylGroup_eq_bot (hφ : Function.Surjective φ)
    (h : ∀ s g, torusPointHom φ s * g = g * torusPointHom φ s) :
    torusWeylGroup φ = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => Subgroup.mem_bot.2 (LinearEquiv.ext fun x => ?_)
  obtain ⟨g, -, hg⟩ := (mem_torusWeylGroup_iff hφ).1 hσ
  exact map_injective_of_surjective hφ
    ((hg x).trans (adjoint_map_eq_self (fun s => h s g) x))

/-- The Weyl group of a torus in itself is trivial. -/
theorem torusWeylGroup_id : torusWeylGroup (BialgHom.id k (AddMonoidAlgebra k X)) = ⊥ :=
  torusWeylGroup_eq_bot (fun x => ⟨x, rfl⟩) fun _ _ => mul_comm _ _

/-- The Weyl group of a torus in a closed subgroup lies in that of the torus in the whole group. -/
theorem torusWeylGroup_le_comp {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] {ψ : H' →ₐc[k] H} (hψ : Function.Surjective ψ)
    (hφ : Function.Surjective φ) : torusWeylGroup φ ≤ torusWeylGroup (φ.comp ψ) := fun σ hσ => by
  obtain ⟨g, hgN, hg⟩ := (mem_torusWeylGroup_iff hφ).1 hσ
  have h (x) : PointDerivation.map (φ.comp ψ) (σ x) = lieAdjointRepresentation k H'
      (toConv (g.ofConv.comp (ψ : H' →ₐ[k] H))) (PointDerivation.map (φ.comp ψ) x) :=
    (congrArg (PointDerivation.map ψ) (hg x)).trans (map_adjointRepresentation ψ g _)
  have hm (a b : WithConv (H →ₐ[k] k)) : toConv ((a * b).ofConv.comp (ψ : H' →ₐ[k] H)) =
      toConv (a.ofConv.comp (ψ : H' →ₐ[k] H)) * toConv (b.ofConv.comp (ψ : H' →ₐ[k] H)) := by
    refine ofConv_injective (AlgHom.ext fun x => ?_)
    change (a * b).ofConv (ψ x) = _
    rw [AlgHom.convMul_apply, AlgHom.convMul_apply, ← CoalgHomClass.map_comp_comul_apply ψ x]
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => simp
    | add y z hy hz => simp only [map_add, hy, hz]
  let π : WithConv (H →ₐ[k] k) →* WithConv (H' →ₐ[k] k) :=
    MonoidHom.mk' (fun a => toConv (a.ofConv.comp (ψ : H' →ₐ[k] H))) hm
  have hN : ∀ y, y ∈ Set.range (torusPointHom φ) ↔
    g * y * g⁻¹ ∈ Set.range (torusPointHom φ) := hgN
  refine (mem_torusWeylGroup_iff (φ := φ.comp ψ) (hφ.comp hψ)).2 ⟨π g, fun y => ⟨?_, ?_⟩, h⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := (hN _).1 ⟨s, rfl⟩
    have h1 : π (torusPointHom φ t) = π g * π (torusPointHom φ s) * (π g)⁻¹ := by
      rw [ht, map_mul, map_mul, map_inv]
    exact ⟨t, h1⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := (hN (g⁻¹ * torusPointHom φ s * g)).2 ⟨s, by group⟩
    have hs' : π (torusPointHom φ s) = π g * y * (π g)⁻¹ := hs
    have h1 : π (torusPointHom φ t) = y := by
      rw [ht, map_mul, map_mul, map_inv, hs']
      group
    exact ⟨t, h1⟩

open Module.GeneralLinearBasis GeneralLinearQuotient in
variable (k) in
/-- The Weyl group of the diagonal torus of `GL_n` is the symmetric group, which permutes the
diagonal entries. -/
theorem exists_diagonalTorus_mulEquiv_perm (n : ℕ) :
    ∃ φ : CoordRing k n →ₐc[k] AddMonoidAlgebra k (Fin n → ℤ), Function.Surjective φ ∧
      (∀ i j, φ (entry k n i j) = if i = j then .single (Pi.single i 1) 1 else 0) ∧
      ∃ e : Equiv.Perm (Fin n) ≃* torusWeylGroup φ, ∀ π i ξ,
        PointDerivation.toForm k _ ((e π).1 ξ) (.single (Pi.single (π i) 1) 1) =
          PointDerivation.toForm k _ ξ (.single (Pi.single i 1) 1) :=
  ⟨TorusWeyl.diagonalTorus k n, TorusWeyl.diagonalTorus_surjective k n,
    TorusWeyl.diagonalTorus_entry k n, TorusWeyl.exists_mulEquiv_perm k n⟩

variable [ConnectedSpace (PrimeSpectrum H)] (P : BorelTorus k H X)

/-- For a maximal torus of a connected reductive group the Weyl group is the Weyl group of the root
datum: its elements are the automorphisms of the Lie algebra of the torus for which the
differentials of `x` and `v • x` correspond, for all characters `x` and some `v` in the latter
group. -/
theorem mem_torusWeylGroup_iff_exists_weylGroup (hH : IsReductive k H) {ι : Type*} {Y : Type u}
    [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} (hR : P.HasBasedRootDatum R b)
    (σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] PointDerivation k (AddMonoidAlgebra k X)) :
    σ ∈ torusWeylGroup P.torus ↔ ∃ v : R.weylGroup, ∀ x ξ,
      PointDerivation.toForm k _ (σ ξ) (AddMonoidAlgebra.single (v • x) 1) =
        PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single x 1) :=
  TorusWeyl.mem_torusWeylGroup_iff_exists_weylGroup hH hR

/-- For a maximal torus of a connected reductive group only the points of the torus act trivially on
its Lie algebra, so that the Weyl group is the quotient of the normaliser by the torus. -/
theorem adjoint_eq_self_iff (hH : IsReductive k H) (g : WithConv (H →ₐ[k] k)) :
    (∀ ξ, lieAdjointRepresentation k H g (PointDerivation.map P.torus ξ) =
      PointDerivation.map P.torus ξ) ↔ g ∈ Set.range (torusPointHom P.torus) :=
  TorusWeyl.adjoint_eq_self_iff P hH g

end Weyl

section MultiplicativeGroup

variable {k : Type} [Field k]

/-- The value of a point derivation of `𝔾ₘ` at `T⁻¹` is minus that at `T`. -/
theorem toForm_single_neg_one (ξ : PointDerivation k (AddMonoidAlgebra k ℤ)) :
    PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single (-1) 1) =
      -PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single 1 1) := by
  have h := PointDerivation.toForm_mul ξ (AddMonoidAlgebra.single (1 : ℤ) 1)
    (AddMonoidAlgebra.single (-1) 1)
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def,
    PointDerivation.toForm_one] at h
  simp only [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, one_mul, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A point derivation of `𝔾ₘ` is determined by its value at `T`. -/
theorem eq_zero_of_toForm_single_one {ξ : PointDerivation k (AddMonoidAlgebra k ℤ)}
    (h : PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single 1 1) = 0) : ξ = 0 := by
  refine PointDerivation.ext fun f => ?_
  rw [map_zero, LinearMap.zero_apply]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | single n c =>
    rw [← mul_one c, ← AddMonoidAlgebra.smul_single', map_smul, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    induction n with
    | zero => rw [← AddMonoidAlgebra.one_def, PointDerivation.toForm_one]
    | succ n ih =>
      rw [← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, PointDerivation.toForm_mul,
        ih, h]
      simp
    | pred n ih =>
      rw [sub_eq_add_neg, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single,
        PointDerivation.toForm_mul, ih, toForm_single_neg_one, h]
      simp

/-- The nilpotent cone of the multiplicative group is zero. -/
theorem nilpotentCone_multiplicative : nilpotentCone k (AddMonoidAlgebra k ℤ) = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨zero_mem_nilpotentCone, fun ξ hξ => ?_⟩
  obtain ⟨n, hn⟩ := hξ (WeightSpaceTests.charRep k (1 : ℤ))
  have hact : PointDerivation.differential (WeightSpaceTests.charRep k (1 : ℤ)) ξ =
      PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single 1 1) • LinearMap.id :=
    LinearMap.ext fun v => WeightSpaceTests.differential_charRep k 1 ξ v
  rw [hact, ← Module.End.one_eq_id, smul_pow, one_pow] at hn
  refine eq_zero_of_toForm_single_one (eq_zero_of_pow_eq_zero (n := n) ?_)
  exact (smul_eq_zero.1 hn).resolve_right one_ne_zero

/-- Over the rationals the nilpotent cone of the multiplicative group is zero, although every
element of its Lie algebra has nilpotent adjoint action. -/
theorem nilpotentCone_multiplicative_rat : nilpotentCone ℚ (AddMonoidAlgebra ℚ ℤ) = {0} :=
  nilpotentCone_multiplicative

end MultiplicativeGroup

section SpecialLinear

variable {k : Type} [Field k]

/-- The nilpotent cone of `SL_n` is the set of nilpotent matrices of trace zero. -/
theorem mem_nilpotentCone_iff {n : ℕ} (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    ξ ∈ nilpotentCone k (SpecialLinearFunctions k n) ↔ IsNilpotent (toMatrix ξ) :=
  NilpotentTangent.mem_nilpotentCone_specialLinear_iff

/-- For `SL_n` the cone is where the invariant polynomials vanish that are the coefficients of the
characteristic polynomial. -/
theorem mem_nilpotentCone_iff_charpoly {n : ℕ}
    (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    ξ ∈ nilpotentCone k (SpecialLinearFunctions k n) ↔
      (toMatrix ξ).charpoly = Polynomial.X ^ n := by
  rw [mem_nilpotentCone_iff]
  refine ⟨fun h => ?_, fun h => ⟨n, ?_⟩⟩
  · simpa [sub_eq_zero] using (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  · simpa [h] using Matrix.aeval_self_charpoly (toMatrix ξ)

/-- A nilpotent matrix has determinant zero. -/
theorem det_eq_zero_of_isNilpotent {A : Matrix (Fin 2) (Fin 2) k} (h : IsNilpotent A) :
    A.det = 0 := by
  obtain ⟨n, hn⟩ := h
  refine eq_zero_of_pow_eq_zero (n := n) ?_
  rw [← Matrix.det_pow, hn]
  exact Matrix.det_zero

/-- The nilpotent cone of `SL₂` is neither zero nor everything. -/
theorem nilpotentCone_proper :
    (∃ ξ ∈ nilpotentCone k (SpecialLinearFunctions k 2), ξ ≠ 0) ∧
      ∃ ξ, ξ ∉ nilpotentCone k (SpecialLinearFunctions k 2) := by
  obtain ⟨e, he⟩ := exists_toMatrix_eq (k := k) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  obtain ⟨h, hh⟩ := exists_toMatrix_eq (k := k) !![1, 0; 0, -1] (by simp [Matrix.trace_fin_two])
  refine ⟨⟨e, (mem_nilpotentCone_iff e).2 ⟨2, ?_⟩, fun h0 => ?_⟩, h, fun hmem => ?_⟩
  · rw [he, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have := congrFun (congrFun (congrArg toMatrix h0) 0) 1
    rw [he] at this
    simp [toMatrix] at this
  · have := det_eq_zero_of_isNilpotent ((mem_nilpotentCone_iff h).1 hmem)
    rw [hh] at this
    simp [Matrix.det_fin_two] at this

end SpecialLinear

section SpecialLinearWeyl

variable {k : Type} [Field k]

/-- The matrix of a point in the diagonal torus. -/
theorem pointMatrix_torusPointHom (s : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k)) :
    pointMatrix (torusPointHom (diagTorus k) s).ofConv = Matrix.diagonal
      ![s.ofConv (AddMonoidAlgebra.single 1 1), s.ofConv (AddMonoidAlgebra.single (-1) 1)] := by
  ext i j
  change s.ofConv (diagTorus k (SpecialLinearFunctions.entry k 2 i j)) = _
  rw [diagTorus_entry]
  fin_cases i <;> fin_cases j <;> simp [diagMatrix]

/-- The points of the diagonal torus are the diagonal matrices of determinant one. -/
theorem mem_range_torusPointHom (g : WithConv (SpecialLinearFunctions k 2 →ₐ[k] k)) :
    g ∈ Set.range (torusPointHom (diagTorus k)) ↔
      pointMatrix g.ofConv 0 1 = 0 ∧ pointMatrix g.ofConv 1 0 = 0 := by
  refine ⟨?_, fun ⟨h01, h10⟩ => ?_⟩
  · rintro ⟨s, rfl⟩
    rw [pointMatrix_torusPointHom]
    simp
  · have hdet : (pointMatrix g.ofConv).det = 1 := by
      rw [show pointMatrix g.ofConv = g.ofConv.mapMatrix (SpecialLinearFunctions.generic k 2) from
        rfl, ← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one]
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
    let z : kˣ := ⟨pointMatrix g.ofConv 0 0, pointMatrix g.ofConv 1 1, hdet,
      (mul_comm _ _).trans hdet⟩
    refine ⟨toConv (AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ z))),
      ?_⟩
    refine ofConv_injective (SpecialLinearFunctions.algHom_ext fun i j => ?_)
    change (AddMonoidAlgebra.lift k k ℤ _) (diagTorus k (SpecialLinearFunctions.entry k 2 i j)) =
      pointMatrix g.ofConv i j
    rw [diagTorus_entry]
    fin_cases i <;> fin_cases j <;>
      simp [diagMatrix, z, h01, h10, AddMonoidAlgebra.lift_single,
        -LaurentPolynomial.single_eq_C_mul_T]

/-- Conjugation by a point, on matrices. -/
theorem pointMatrix_conj (g h : WithConv (SpecialLinearFunctions k 2 →ₐ[k] k)) :
    pointMatrix (g * h * g⁻¹).ofConv =
      pointMatrix g.ofConv * pointMatrix h.ofConv * adjugate (pointMatrix g.ofConv) := by
  have hm : ∀ a b : WithConv (SpecialLinearFunctions k 2 →ₐ[k] k),
      pointMatrix (a * b).ofConv = pointMatrix a.ofConv * pointMatrix b.ofConv := fun a b => by
    ext i j
    simp only [pointMatrix, Matrix.of_apply, AlgHom.convMul_apply,
      PointDerivationSanity.comul_entry, Matrix.mul_apply]
    simp
  rw [hm, hm]
  congr 1
  ext i j
  change g.ofConv (antipodeAlgHom k _ (SpecialLinearFunctions.entry k 2 i j)) = _
  rw [show antipodeAlgHom k _ (SpecialLinearFunctions.entry k 2 i j) =
    adjugate (SpecialLinearFunctions.generic k 2) i j from
      SpecialLinearFunctions.antipodeAlg_entry k 2 i j]
  exact congrFun (congrFun (AlgHom.map_adjugate g.ofConv (SpecialLinearFunctions.generic k 2)) i) j

/-- The value of the inverse of a point of the multiplicative group at a character. -/
theorem apply_inv (s : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k)) (n : ℤ) :
    s⁻¹.ofConv (AddMonoidAlgebra.single n 1) = s.ofConv (AddMonoidAlgebra.single (-n) 1) := by
  change s.ofConv (antipodeAlgHom k _ _) = _
  simp

/-- Some point of `SL₂` conjugates each point of the diagonal torus to its inverse, and acts on the
Lie algebra of the torus by a change of sign. -/
theorem exists_conj_eq_inv (k : Type) [Field k] :
    ∃ g : WithConv (SpecialLinearFunctions k 2 →ₐ[k] k),
      (∀ s, g * torusPointHom (diagTorus k) s * g⁻¹ = torusPointHom (diagTorus k) s⁻¹) ∧
      ∀ ξ, PointDerivation.map (diagTorus k) (-ξ) =
        lieAdjointRepresentation k _ g (PointDerivation.map (diagTorus k) ξ) := by
  have hdet : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k).det = 1 := by simp [Matrix.det_fin_two]
  have hg : pointMatrix (SpecialLinearFunctions.lift _ hdet) = !![0, 1; -1, 0] :=
    Matrix.ext (SpecialLinearFunctions.lift_entry _ hdet)
  refine ⟨toConv (SpecialLinearFunctions.lift _ hdet), fun s =>
    ofConv_injective (SpecialLinearFunctions.algHom_ext fun i j => ?_), fun ξ =>
    toMatrix_injective ?_⟩
  · have h := pointMatrix_conj (toConv (SpecialLinearFunctions.lift _ hdet))
      (torusPointHom (diagTorus k) s)
    refine (congrFun (congrFun h i) j).trans
      (Eq.trans ?_ (congrFun (congrFun (pointMatrix_torusPointHom s⁻¹) i) j).symm)
    rw [pointMatrix_torusPointHom, ofConv_toConv, hg, apply_inv, apply_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [toMatrix_adjointRepresentation, ofConv_toConv, hg, toMatrix_map_diagTorus,
      toMatrix_map_diagTorus]
    simp only [map_neg, LinearMap.neg_apply, toForm_single_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

variable [IsAlgClosed k] [CharZero k]

/-- The Weyl group of the diagonal torus of `SL₂` consists of `1` and `-1`. -/
theorem mem_torusWeylGroup_diagTorus
    (σ : PointDerivation k (AddMonoidAlgebra k ℤ) ≃ₗ[k] PointDerivation k (AddMonoidAlgebra k ℤ)) :
    σ ∈ torusWeylGroup (diagTorus k) ↔ σ = 1 ∨ σ = LinearEquiv.neg k := by
  constructor
  · intro hσ
    obtain ⟨g, -, hg⟩ := (mem_torusWeylGroup_iff (φ := diagTorus k) diagTorus_surjective).1 hσ
    let v : PointDerivation k (AddMonoidAlgebra k ℤ) →ₗ[k] k :=
      (PointDerivation.toForm k _).flip (AddMonoidAlgebra.single 1 1)
    have hv {ξ η} (h : v ξ = v η) : ξ = η := sub_eq_zero.1 <| eq_zero_of_toForm_single_one <|
      (map_sub v ξ η).trans (sub_eq_zero.2 h)
    have hdet : (pointMatrix g.ofConv).det = 1 := by
      rw [show pointMatrix g.ofConv = g.ofConv.mapMatrix (SpecialLinearFunctions.generic k 2) from
        rfl, ← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one]
    have hsq (ξ) : v (σ ξ) = v ξ ∨ v (σ ξ) = -v ξ := mul_self_eq_mul_self_iff.1 <| by
      have h := congrArg (fun m => (toMatrix m).det) (hg ξ)
      simp only [toMatrix_map_diagTorus, toMatrix_adjointRepresentation, Matrix.det_mul,
        Matrix.det_adjugate, hdet, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, toForm_single_neg_one, one_pow, one_mul,
        mul_one] at h
      exact neg_injective (by simpa using! h)
    by_cases h1 : ∀ ξ, v (σ ξ) = v ξ
    · exact Or.inl (LinearEquiv.ext fun ξ => hv (h1 ξ))
    push Not at h1
    obtain ⟨η, hη⟩ := h1
    have hη0 : v η ≠ 0 := fun h0 => hη (by simpa [h0] using hsq η)
    refine Or.inr (LinearEquiv.ext fun ξ => hv ?_)
    rw [show ξ = (v ξ / v η) • η from hv (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hη0]),
      map_smul, map_smul, (hsq η).resolve_left hη, LinearEquiv.neg_apply, map_neg, map_smul,
      smul_neg]
  · rintro (rfl | rfl)
    · exact one_mem _
    · obtain ⟨g, hconj, hg⟩ := exists_conj_eq_inv k
      refine (mem_torusWeylGroup_iff (φ := diagTorus k) diagTorus_surjective).2
        ⟨g, fun h => ⟨?_, ?_⟩, hg⟩
      · rintro ⟨s, rfl⟩
        exact ⟨s⁻¹, (hconj s).symm⟩
      · rintro ⟨s, hs⟩
        exact ⟨s⁻¹, mul_left_cancel (mul_right_cancel ((hconj s⁻¹).trans (by rw [inv_inv, hs])))⟩

/-- The invariant polynomial functions of the Weyl group of `SL₂` are the even ones. -/
theorem mem_polynomialInvariantFunctions_iff (f : PointDerivation k (AddMonoidAlgebra k ℤ) → k) :
    f ∈ Representation.polynomialInvariantFunctions
        ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp
          (torusWeylGroup (diagTorus k)).subtype) ↔
      f ∈ Module.polynomialFunctions k _ ∧ ∀ ξ, f (-ξ) = f ξ := by
  refine and_congr_right fun _ => ⟨fun h ξ => ?_, ?_⟩
  · exact h ⟨_, (mem_torusWeylGroup_diagTorus _).2 (Or.inr rfl)⟩ ξ
  · rintro h ⟨σ, hσ⟩ ξ
    obtain rfl | rfl := (mem_torusWeylGroup_diagTorus σ).1 hσ
    exacts [rfl, h ξ]

end SpecialLinearWeyl

section AlgebraicNumbers

/-- Some element of `Lie SL₂` over the rationals is outside the cone. -/
theorem exists_not_mem_nilpotentCone :
    ∃ ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2),
      ξ ∉ nilpotentCone ℚ (SpecialLinearFunctions ℚ 2) :=
  nilpotentCone_proper.2

/-- Over the algebraic numbers a change of sign lies in the Weyl group of a torus in `SL₂`. -/
theorem exists_neg_mem_torusWeylGroup :
    ∃ φ : SpecialLinearFunctions (AlgebraicClosure ℚ) 2 →ₐc[AlgebraicClosure ℚ]
        AddMonoidAlgebra (AlgebraicClosure ℚ) ℤ,
      LinearEquiv.neg (AlgebraicClosure ℚ) ∈ torusWeylGroup φ :=
  ⟨diagTorus _, (mem_torusWeylGroup_diagTorus _).2 (Or.inr rfl)⟩

/-- The constant homomorphism from the multiplicative group to itself is not a closed torus, and
its Weyl group is trivial by convention. -/
theorem torusWeylGroup_constant :
    torusWeylGroup (AddMonoidAlgebra.mapDomainBialgHom (AlgebraicClosure ℚ) (0 : ℤ →+ ℤ)) = ⊥ := by
  have hs (F : Multiplicative ℤ →* AlgebraicClosure ℚ)
      (a : AddMonoidAlgebra (AlgebraicClosure ℚ) ℤ) :
      AddMonoidAlgebra.lift (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) ℤ F
        (AddMonoidAlgebra.mapDomainBialgHom (AlgebraicClosure ℚ) (0 : ℤ →+ ℤ) a) =
      AddMonoidAlgebra.lift (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) ℤ
        (1 : Multiplicative ℤ →* AlgebraicClosure ℚ)
        (AddMonoidAlgebra.mapDomainBialgHom (AlgebraicClosure ℚ) (0 : ℤ →+ ℤ) a) := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single n c =>
      change AddMonoidAlgebra.lift (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) ℤ F
          (AddMonoidAlgebra.mapDomain (0 : ℤ →+ ℤ) (AddMonoidAlgebra.single n c)) =
        AddMonoidAlgebra.lift (AlgebraicClosure ℚ) (AlgebraicClosure ℚ) ℤ
          (1 : Multiplicative ℤ →* AlgebraicClosure ℚ)
          (AddMonoidAlgebra.mapDomain (0 : ℤ →+ ℤ) (AddMonoidAlgebra.single n c))
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidHom.zero_apply]
      simp only [AddMonoidAlgebra.lift_single, ofAdd_zero, map_one]
  have hn : ¬ Function.Surjective
      (AddMonoidAlgebra.mapDomainBialgHom (AlgebraicClosure ℚ) (0 : ℤ →+ ℤ)) := fun h => by
    obtain ⟨a, ha⟩ := h (AddMonoidAlgebra.single 1 1)
    have h2 := hs ((Units.coeHom (AlgebraicClosure ℚ)).comp
      (zpowersHom (AlgebraicClosure ℚ)ˣ (Units.mk0 2 two_ne_zero))) a
    rw [ha, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single] at h2
    norm_num at h2
  first
  | exact dif_neg hn
  | exact iSup_neg hn
  | (unfold torusWeylGroup; rfl)

/-- The Weyl group of the multiplicative group in itself is trivial, although inversion is an
automorphism. -/
theorem torusWeylGroup_multiplicative :
    torusWeylGroup (BialgHom.id (AlgebraicClosure ℚ) (AddMonoidAlgebra (AlgebraicClosure ℚ) ℤ)) =
      ⊥ :=
  torusWeylGroup_id

end AlgebraicNumbers

end HopfAlgebra.NilpotentConeSanity

end
