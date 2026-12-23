/-
Automorphisms of nilpotent quotients of a surface group with a given Johnson homomorphism.
-/
import Canon.Lemmas.HomologyCylinder.BoundaryPowers
import Canon.Lemmas.HomologyCylinder.JohnsonKernel
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# Johnson homomorphisms and the boundary of a surface

Let `F` be the fundamental group of a surface with one boundary circle.  An automorphism of
`F / F_{k+2}` that is trivial on `F / F_{k+1}` is `a ↦ a ψ(a)`, and `ψ` is its Johnson homomorphism.
For `k ≥ 1` every homomorphism `ψ` occurs, for exactly one automorphism.  The automorphism fixes the
boundary modulo `F_{k+3}` if and only if the bracket of `ψ` vanishes.

## Main definition

* `Checks.JohnsonAutomorphisms.FixesBoundary`: the group `A₀(F / F_n)`.

## Main results

* `Checks.JohnsonAutomorphisms.isJohnsonHom_iff_mul`: the form `a ↦ a ψ(a)`.
* `Checks.JohnsonAutomorphisms.fixesBoundary_iff_forall`: the choice of a lift does not matter.
* `Checks.JohnsonAutomorphisms.existsUnique_isJohnsonHom`: automorphisms with a given Johnson
  homomorphism.
* `Checks.JohnsonAutomorphisms.exists_fixesBoundary_iff`: those that fix the boundary.
-/

open AlgebraicTopology Surface Surface.OneBoundary
open scoped commutatorElement

noncomputable section

namespace Checks.JohnsonAutomorphisms

variable {g : ℕ} (S : OneBoundary g) {k : ℕ}

/-- The class in the fundamental group of the surface of a loop in the boundary circle. -/
def boundaryClass : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩ →*
    FundamentalGroup S.carrier S.basepoint :=
  FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _

/-- An automorphism of the nilpotent quotient `F / F_n` belongs to `A₀(F / F_n)`: some lift to an
endomorphism of `F` fixes the boundary modulo the next term of the lower central series. -/
def FixesBoundary {n : ℕ} (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
    (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries n)) : Prop :=
  ∃ f : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint,
    (∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk (f x)) ∧
    ∀ y, (QuotientGroup.mk (f (boundaryClass S y)) : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n + 1)) =
        QuotientGroup.mk (boundaryClass S y)

variable {S}
  {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
    (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
  {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
    Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}

/-- The Johnson homomorphism `ψ` of an automorphism is given by `σ(a) = a ψ(a)`. -/
theorem isJohnsonHom_iff_mul : S.IsJohnsonHom k σ τ ↔
    ∀ a, σ (QuotientGroup.mk a) = QuotientGroup.mk a * (τ (S.homologyClass a)).toMul.1 :=
  forall_congr' fun a => by
    rw [Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k
      (τ (S.homologyClass a)).toMul.2) (QuotientGroup.mk a)]

/-- Elements of the second term of the lower central series are null-homologous. -/
theorem homologyClass_eq_zero (hk : 1 ≤ k) {w : FundamentalGroup S.carrier S.basepoint}
    (hw : w ∈ (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k) :
    S.homologyClass w = 0 := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  refine ((Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint w 1).2 ?_).trans (map_zero _)
  rw [map_one]
  refine (QuotientGroup.eq_one_iff w).2 ?_
  rw [← Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.lowerCentralSeries_antitone _ hk hw

/-- The endomorphism `x ↦ τ([x]) x` of a nilpotent quotient. -/
def johnsonEnd (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
    Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) :
    (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)) →*
    FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1) :=
  QuotientGroup.lift _ (MonoidHom.mk' (fun x => (τ (S.homologyClass x)).toMul.1 *
      QuotientGroup.mk x) fun x y => by
    have h := Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k
      (τ (S.homologyClass y)).toMul.2) (QuotientGroup.mk x)
    rw [homologyClass_mul, map_add, toMul_add, Subgroup.coe_mul, QuotientGroup.mk_mul, mul_assoc,
      mul_assoc, ← mul_assoc _ (QuotientGroup.mk x), ← h, mul_assoc]) fun x hx => by
    show (τ (S.homologyClass x)).toMul.1 * QuotientGroup.mk x = 1
    rw [homologyClass_eq_zero (Nat.succ_pos k) hx, map_zero, toMul_zero, OneMemClass.coe_one,
      one_mul]
    exact (QuotientGroup.eq_one_iff x).2 hx

/-- The endomorphism maps the class of a loop `x` to the class of `τ([x]) x`. -/
theorem johnsonEnd_mk (x : FundamentalGroup S.carrier S.basepoint) :
    johnsonEnd τ (QuotientGroup.mk x) = (τ (S.homologyClass x)).toMul.1 * QuotientGroup.mk x :=
  rfl

/-- **For `k ≥ 1` every homomorphism is the Johnson homomorphism of exactly one automorphism.** -/
theorem existsUnique_isJohnsonHom (hk : 1 ≤ k)
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) :
    ∃! σ, S.IsJohnsonHom k σ τ := by
  have h1 (τ τ' : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
      (h : ∀ c, τ' c = -τ c) : (johnsonEnd τ).comp (johnsonEnd τ') = MonoidHom.id _ := by
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)
    show johnsonEnd τ ((τ' (S.homologyClass x)).toMul.1 * QuotientGroup.mk x) = QuotientGroup.mk x
    obtain ⟨w, hw, e⟩ := (τ' (S.homologyClass x)).toMul.2
    have h2 : johnsonEnd τ (τ' (S.homologyClass x)).toMul.1 = (τ' (S.homologyClass x)).toMul.1 := by
      rw [← e]
      exact (johnsonEnd_mk w).trans (by
        rw [homologyClass_eq_zero hk hw, map_zero, toMul_zero, OneMemClass.coe_one, one_mul]
        rfl)
    rw [map_mul, h2, johnsonEnd_mk, h, toMul_neg, Subgroup.coe_inv, inv_mul_cancel_left]
  refine ⟨MonoidHom.toMulEquiv (johnsonEnd τ) (johnsonEnd (τ.comp (-AddMonoidHom.id _)))
    (h1 _ _ fun c => ?_) (h1 _ _ fun c => map_neg τ c), fun x => rfl, fun σ hσ => ?_⟩
  · exact (neg_eq_iff_eq_neg.1 (map_neg τ c).symm)
  · refine MulEquiv.ext fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact hσ x

variable (S) in
/-- The fundamental group is free on generators `xᵢ`, `yᵢ`, and the classes of the loops in the
boundary circle are the powers of the product of the commutators `[xᵢ, yᵢ]`. -/
theorem exists_basis_boundaryClass :
    ∃ b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint),
      (boundaryClass S).range =
        Subgroup.zpowers ((List.finRange g).map fun i => ⁅b (.inl i), b (.inr i)⁆).prod := by
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  have hω : ((List.finRange g).map fun i => ⁅FreeGroupBasis.ofRepr e (.inl i),
      FreeGroupBasis.ofRepr e (.inr i)⁆).prod =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm)) := by
    refine e.injective ?_
    rw [he, surfaceRelator, List.ofFn_eq_map]
    refine (Subgroup.map_list_prod_commutator e.toMonoidHom _ _ _).trans
      (congrArg List.prod (List.map_congr_left fun i _ => ?_))
    exact congrArg₂ (⁅·, ·⁆) ((FreeGroupBasis.ofRepr e).repr_apply_coe (.inl i))
      ((FreeGroupBasis.ofRepr e).repr_apply_coe (.inr i))
  refine ⟨FreeGroupBasis.ofRepr e, le_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [hω]
    exact S.map_boundary_mem_zpowers hinj hrange hx y
  · rw [Subgroup.zpowers_le, hω]
    let δ : Path (⟨S.basepoint, S.basepoint_mem⟩ : S.boundary) ⟨S.basepoint, S.basepoint_mem⟩ :=
      { toFun := fun t => ⟨(FundamentalGroup.circleLoop γ).cast hx.symm hx.symm t,
          hrange ▸ Set.mem_range_self _⟩
        continuous_toFun :=
          ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm).continuous.subtype_mk _
        source' := Subtype.ext (Path.source _)
        target' := Subtype.ext (Path.target _) }
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),
      congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))⟩

/-- Two lifts of an automorphism of a nilpotent quotient agree on the boundary modulo the next
term. -/
theorem mk_boundaryClass_eq {f f' : FundamentalGroup S.carrier S.basepoint →*
      FundamentalGroup S.carrier S.basepoint}
    (h : ∀ x, (QuotientGroup.mk (f x) : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk (f' x)) (y : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩) :
    (QuotientGroup.mk (f (boundaryClass S y)) : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2)) =
        QuotientGroup.mk (f' (boundaryClass S y)) := by
  obtain ⟨b, hb⟩ := exists_basis_boundaryClass S
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hb.le (MonoidHom.mem_range.2 ⟨y, rfl⟩))
  rw [← hn, map_zpow, map_zpow, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow,
    Subgroup.map_list_prod_commutator, Subgroup.map_list_prod_commutator]
  exact congrArg (· ^ n) (Subgroup.mk_prod_commutator_eq _ (fun i => h _) fun i => h _)

/-- The condition on the boundary does not depend on the lift. -/
theorem fixesBoundary_iff_forall : FixesBoundary S σ ↔
    ∀ f : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint,
      (∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk (f x)) →
      ∀ y, (QuotientGroup.mk (f (boundaryClass S y)) : FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2)) =
          QuotientGroup.mk (boundaryClass S y) := by
  constructor
  · rintro ⟨f, hf, h⟩ f' hf' y
    rw [← h y]
    exact mk_boundaryClass_eq (fun x => (hf' x).symm.trans (hf x)) y
  · intro h
    obtain ⟨b, -⟩ := exists_basis_boundaryClass S
    choose v hv using fun j => QuotientGroup.mk_surjective (σ (QuotientGroup.mk (b j)))
    have h1 : σ.toMonoidHom.comp (QuotientGroup.mk' _) = (QuotientGroup.mk' _).comp (b.lift v) :=
      b.ext_hom _ _ fun j => (hv j).symm.trans (congrArg _ (by simp))
    exact ⟨b.lift v, DFunLike.congr_fun h1, h _ (DFunLike.congr_fun h1)⟩

variable (S) in
/-- **The Johnson homomorphisms of the automorphisms that fix the boundary.**  In suitable free
generators `xᵢ`, `yᵢ` the boundary is the product of the commutators `[xᵢ, yᵢ]`.  An automorphism
`σ(a) = a ψ(a)` fixes the boundary if and only if the product of the elements
`[xᵢ, ψ(yᵢ)] [ψ(xᵢ), yᵢ]`, which represents the bracket of `ψ`, is trivial modulo `F_{k+3}`. -/
theorem exists_fixesBoundary_iff :
    ∃ b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint),
      (boundaryClass S).range =
        Subgroup.zpowers ((List.finRange g).map fun i => ⁅b (.inl i), b (.inr i)⁆).prod ∧
      ∀ k, 1 ≤ k → ∀ σ τ, S.IsJohnsonHom k σ τ → ∀ ψ : Fin g ⊕ Fin g →
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k,
        (∀ j, (τ (S.homologyClass (b j))).toMul.1 = QuotientGroup.mk (ψ j).1) →
        (FixesBoundary S σ ↔ ((List.finRange g).map fun i =>
          ⁅b (.inl i), (ψ (.inr i)).1⁆ * ⁅(ψ (.inl i)).1, b (.inr i)⁆).prod ∈
            (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries
              (k + 2)) := by
  obtain ⟨b, hb⟩ := exists_basis_boundaryClass S
  refine ⟨b, hb, fun k hk σ τ hτ ψ hψ => ?_⟩
  have h0 (j : Fin g ⊕ Fin g) : b.lift (fun j => (ψ j).1 * b j) (b j) = (ψ j).1 * b j := by
    rw [b.lift_apply_apply, b.repr_apply_coe, FreeGroup.lift_apply_of]
  have h1 : σ.toMonoidHom.comp (QuotientGroup.mk' _) =
      (QuotientGroup.mk' _).comp (b.lift fun j => (ψ j).1 * b j) :=
    b.ext_hom _ _ fun j => (hτ (b j)).trans (by
      rw [hψ, MonoidHom.comp_apply, h0]
      rfl)
  rw [← Subgroup.prod_commutator_mul_mem_lowerCentralSeries_iff hk (fun i => (ψ (.inl i)).2)
    (fun i => (ψ (.inr i)).2), ← QuotientGroup.eq]
  have h2 : ((List.finRange g).map fun i => ⁅(ψ (.inl i)).1 * b (.inl i),
      (ψ (.inr i)).1 * b (.inr i)⁆).prod = b.lift (fun j => (ψ j).1 * b j)
        ((List.finRange g).map fun i => ⁅b (.inl i), b (.inr i)⁆).prod := by
    rw [Subgroup.map_list_prod_commutator]
    simp only [h0]
  rw [h2]
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ((List.finRange g).map fun i => ⁅b (.inl i), b (.inr i)⁆).prod ∈
        (boundaryClass S).range := hb ▸ Subgroup.mem_zpowers _
    rw [← hy]
    exact (fixesBoundary_iff_forall.1 h _ (DFunLike.congr_fun h1) y).symm
  · intro h
    refine ⟨_, DFunLike.congr_fun h1, fun y => ?_⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hb.le (MonoidHom.mem_range.2 ⟨y, rfl⟩))
    rw [← hn, map_zpow, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]
    exact congrArg (· ^ n) h.symm

end Checks.JohnsonAutomorphisms

end
