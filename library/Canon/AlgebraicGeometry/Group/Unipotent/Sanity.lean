import Canon.AlgebraicGeometry.Group.Unipotent
import Canon.AlgebraicGeometry.Group.Algebraic.Structure.Sanity
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped TensorProduct MonObj

noncomputable section

namespace AlgebraicGeometry.UnipotentSanity

/-- The identity of any ring is unipotent. -/
theorem one_isUnipotent {A : Type*} [Ring A] : IsUnipotent (1 : A) :=
  ⟨1, by simp⟩

/-- The transvection `[[1, 1], [0, 1]] ∈ GL_2(ℚ)`. -/
def transvection : GL (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The transvection `[[1, 1], [0, 1]]` is unipotent (and is not the identity). -/
theorem transvection_isUnipotent : IsUnipotent (transvection : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨2, ?_⟩
  change (!![(1 : ℚ), 1; 0, 1] - 1) ^ 2 = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- `diag(2, 1/2) ∈ GL_2(ℚ)`: determinant `1`, eigenvalues `2, 1/2`. -/
def diagTwoHalf : GL (Fin 2) ℚ :=
  ⟨!![2, 0; 0, 1 / 2], !![1 / 2, 0; 0, 2], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- `diag(2, 1/2)` has determinant `1` but is not unipotent. -/
theorem diagTwoHalf_not_isUnipotent : ¬ IsUnipotent (diagTwoHalf : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨m, hm⟩
  have h : ((diagTwoHalf : Matrix (Fin 2) (Fin 2) ℚ) - 1) = Matrix.diagonal ![1, -1 / 2] := by
    change !![(2 : ℚ), 0; 0, 1 / 2] - 1 = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  rw [h, Matrix.diagonal_pow] at hm
  have := congrFun (congrFun hm 0) 0
  simp at this

/-- The identity point of any group functor is unipotent. -/
theorem isUnipotentPoint_one {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    AffineGroupScheme.IsUnipotentPoint G 1 := fun n ρ => by
  have h1 : Units.val (α := Module.End (CommAlgCat.of K K) (CommAlgCat.of K K ⊗[K] (Fin n → K)))
      ((ρ.app (CommAlgCat.of K K)).hom 1) = 1 :=
    congrArg (Units.val (α := Module.End (CommAlgCat.of K K) (CommAlgCat.of K K ⊗[K] (Fin n → K))))
      (map_one (ρ.app (CommAlgCat.of K K)).hom)
  exact ⟨1, (pow_one _).trans (sub_eq_zero.mpr h1)⟩

/-- `-1 ∈ GL_1(ℚ)` is not unipotent: its image under the identity representation is `-1`, and
`-1 - 1 = -2` is a unit, so not nilpotent. -/
theorem neg_one_not_isUnipotentPoint :
    ¬ AffineGroupScheme.IsUnipotentPoint (Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ))
      (show (Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ)).obj (.of ℚ ℚ) from
        (-1 : LinearMap.GeneralLinearGroup ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ)))) := fun h => by
  have h1 := h 1 (𝟙 _)
  change IsNilpotent ((-1 : Module.End ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ))) - 1) at h1
  rw [show (-1 : Module.End ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ))) - 1 = -2 by norm_num] at h1
  have : Nontrivial (ℚ ⊗[ℚ] (Fin 1 → ℚ)) := (TensorProduct.lid ℚ (Fin 1 → ℚ)).toEquiv.nontrivial
  have h2 : IsUnit (2 : Module.End ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ))) := by
    rw [← map_ofNat (algebraMap ℚ (Module.End ℚ (ℚ ⊗[ℚ] (Fin 1 → ℚ)))) 2]
    exact (isUnit_iff_ne_zero.mpr two_ne_zero).map _
  exact (isNilpotent_neg_iff.mp h1).not_isUnit h2

/-- Poonen's bullet `(u - 1)^n = 0`: on `K ⊗ K^n`, an endomorphism `a` is unipotent iff
`(a - 1)^n = 0` (Cayley–Hamilton: a nilpotent endomorphism has characteristic polynomial `X^n`). -/
theorem isUnipotent_iff_sub_one_pow_eq_zero {K : Type u} [Field K] (n : ℕ)
    (a : Module.End K (K ⊗[K] (Fin n → K))) : IsUnipotent a ↔ (a - 1) ^ n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨n, h⟩⟩
  have hn : Module.finrank K (K ⊗[K] (Fin n → K)) = n := by
    rw [Module.finrank_baseChange, Module.finrank_fin_fun]
  have hc := LinearMap.aeval_self_charpoly (a - 1)
  rw [(LinearMap.isNilpotent_iff_charpoly (a - 1)).mp h, hn, Polynomial.aeval_X_pow] at hc
  exact hc

/-- An endomorphism of `K ⊗ K^1` acting as a scalar `ω ≠ 1`: no power of `g - 1` vanishes. -/
theorem scalar_sub_one_pow_ne_zero {K : Type u} [Field K]
    (g : Module.End (CommAlgCat.of K K) (CommAlgCat.of K K ⊗[K] (Fin 1 → K))) (ω : K)
    (hg : ∀ x, g x = ω • x) (hω : ω ≠ 1) (m : ℕ) : (g - 1) ^ m ≠ 0 := by
  intro hm
  have hpow : ∀ (j : ℕ) (x : CommAlgCat.of K K ⊗[K] (Fin 1 → K)),
      ((g - 1) ^ j) x = (ω - 1) ^ j • x := by
    intro j x
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.map_smul_of_tower, LinearMap.sub_apply,
        hg, Module.End.one_apply, pow_succ, mul_smul, sub_smul, one_smul]
  have hv : ((1 : K) ⊗ₜ[K] (fun _ => (1 : K)) : CommAlgCat.of K K ⊗[K] (Fin 1 → K)) ≠ 0 := by
    intro h0
    have h1 := congrArg (TensorProduct.lid K (Fin 1 → K)) h0
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at h1
    exact one_ne_zero (congrFun h1 0)
  have h2 := hpow m ((1 : K) ⊗ₜ[K] (fun _ => (1 : K)))
  rw [hm, LinearMap.zero_apply] at h2
  rcases smul_eq_zero.mp h2.symm with h3 | h3
  · exact hω (sub_eq_zero.mp (pow_eq_zero_iff'.mp h3).1)
  · exact hv h3

/-- A point of `GL_1` over a field acting as the scalar `ω ≠ 1` is not unipotent. -/
theorem not_isUnipotentPoint_of_scalar {K : Type u} [Field K]
    (g : (Module.generalLinearGroupFunctor K (Fin 1 → K)).obj (.of K K)) (ω : K)
    (hg : ∀ x, Units.val (α := Module.End (CommAlgCat.of K K)
      (CommAlgCat.of K K ⊗[K] (Fin 1 → K))) g x = ω • x) (hω : ω ≠ 1) :
    ¬ AffineGroupScheme.IsUnipotentPoint (Module.generalLinearGroupFunctor K (Fin 1 → K)) g :=
  fun h => by
  obtain ⟨m, hm⟩ := h 1 (𝟙 _)
  change (Units.val (α := Module.End (CommAlgCat.of K K)
      (CommAlgCat.of K K ⊗[K] (Fin 1 → K))) g - 1) ^ m = 0 at hm
  exact AlgebraicGeometry.UnipotentSanity.scalar_sub_one_pow_ne_zero _ ω hg hω m hm

/-- Inside the printed domain (a `K̄`-point, `K̄ = F̄_2`): there is a primitive cube root of unity
`ω ∈ F̄_2` whose point of `GL_1` over `F̄_2` is not unipotent. -/
theorem exists_not_isUnipotentPoint_algebraicClosure_zmod_two :
    ∃ (ω : AlgebraicClosure (ZMod 2))
      (g : (Module.generalLinearGroupFunctor (AlgebraicClosure (ZMod 2))
        (Fin 1 → AlgebraicClosure (ZMod 2))).obj (.of _ (AlgebraicClosure (ZMod 2)))),
      ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧
      (∀ x, Units.val (α := Module.End (CommAlgCat.of _ (AlgebraicClosure (ZMod 2)))
        (CommAlgCat.of _ (AlgebraicClosure (ZMod 2)) ⊗[AlgebraicClosure (ZMod 2)]
          (Fin 1 → AlgebraicClosure (ZMod 2)))) g x = ω • x) ∧
      ¬ AffineGroupScheme.IsUnipotentPoint (Module.generalLinearGroupFunctor
        (AlgebraicClosure (ZMod 2)) (Fin 1 → AlgebraicClosure (ZMod 2))) g := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (AlgebraicClosure (ZMod 2)))
    (by
      have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 :
          Polynomial (AlgebraicClosure (ZMod 2))).degree = 2 := by
        compute_degree!
      rw [hd]
      exact two_ne_zero)
  have hω' : ω ^ 2 + ω + 1 = 0 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hω
    exact hω
  have h3 : (1 : AlgebraicClosure (ZMod 2)) + 1 + 1 = 1 := by
    have h : ((1 + 1 + 1 : ZMod 2) : ZMod 2) = 1 := by decide
    have h' := congrArg (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) h
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_one] at h'
    exact h'
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, zero_add, zero_add] at hω'
    exact one_ne_zero hω'
  have hω1 : ω ≠ 1 := by
    rintro rfl
    rw [one_pow, h3] at hω'
    exact one_ne_zero hω'
  let g : (Module.generalLinearGroupFunctor (AlgebraicClosure (ZMod 2))
      (Fin 1 → AlgebraicClosure (ZMod 2))).obj (.of _ (AlgebraicClosure (ZMod 2))) :=
    Units.map (algebraMap (AlgebraicClosure (ZMod 2)) (Module.End (AlgebraicClosure (ZMod 2))
      (AlgebraicClosure (ZMod 2) ⊗[AlgebraicClosure (ZMod 2)]
        (Fin 1 → AlgebraicClosure (ZMod 2))))).toMonoidHom (Units.mk0 ω hω0)
  have hg : ∀ x, Units.val (α := Module.End (CommAlgCat.of _ (AlgebraicClosure (ZMod 2)))
      (CommAlgCat.of _ (AlgebraicClosure (ZMod 2)) ⊗[AlgebraicClosure (ZMod 2)]
        (Fin 1 → AlgebraicClosure (ZMod 2)))) g x = ω • x :=
    fun x => Module.algebraMap_end_apply _ _ _ ω x
  refine ⟨ω, g, hω', hω1, hg, fun h => ?_⟩
  obtain ⟨m, hm⟩ := h 1 (𝟙 _)
  change (Units.val (α := Module.End (CommAlgCat.of _ (AlgebraicClosure (ZMod 2)))
      (CommAlgCat.of _ (AlgebraicClosure (ZMod 2)) ⊗[AlgebraicClosure (ZMod 2)]
        (Fin 1 → AlgebraicClosure (ZMod 2)))) g - 1) ^ m = 0 at hm
  exact AlgebraicGeometry.UnipotentSanity.scalar_sub_one_pow_ne_zero _ ω hg hω1 m hm

/-- At the edge (the `K`-points of a field `K` that is not algebraically closed): every
`F_2`-point of `GL_1` over `F_2` is unipotent, `GL_1(F_2)` being trivial. -/
theorem forall_isUnipotentPoint_zmod_two
    (g : (Module.generalLinearGroupFunctor (ZMod 2) (Fin 1 → ZMod 2)).obj (.of _ (ZMod 2))) :
    AffineGroupScheme.IsUnipotentPoint
      (Module.generalLinearGroupFunctor (ZMod 2) (Fin 1 → ZMod 2)) g := by
  let e : (ZMod 2 ⊗[ZMod 2] (Fin 1 → ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 :=
    (TensorProduct.lid _ _).trans (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2))
  let v : (Module.End (ZMod 2) (ZMod 2 ⊗[ZMod 2] (Fin 1 → ZMod 2)))ˣ := g
  have hne : e (v.val (e.symm 1)) ≠ 0 := by
    intro h0
    have h1 : v.val (e.symm 1) = 0 := e.injective (h0.trans e.map_zero.symm)
    have h2 : e.symm 1 = 0 := by
      have := congrArg (v⁻¹).val h1
      rwa [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_zero] at this
    exact one_ne_zero (e.symm.injective (h2.trans e.symm.map_zero.symm))
  have hc : e (v.val (e.symm 1)) = 1 := by
    generalize e (v.val (e.symm 1)) = c at hne ⊢
    revert c
    decide
  have hv : v = 1 := by
    refine Units.ext (LinearMap.ext fun x => ?_)
    have hx : x = e x • e.symm 1 := by
      rw [← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    rw [Units.val_one, Module.End.one_apply, hx, map_smul, ← e.symm_apply_apply (v.val (e.symm 1)),
      hc]
  have hg : g = 1 := hv
  rw [hg]
  exact isUnipotentPoint_one _

/-- `G_a^n` is a vector group, for every `n`. -/
theorem vectorGroup_isVectorGroup (S : Scheme.{u}) (n : ℕ) :
    GroupScheme.IsVectorGroup (GroupScheme.vectorGroup S n) :=
  ⟨n, Iso.refl _, by dsimp; infer_instance⟩

/-- The trivial group over `S` is a vector group: it is `G_a^0`. -/
theorem tensorUnit_isVectorGroup (S : Scheme.{u}) :
    GroupScheme.IsVectorGroup (𝟙_ (Over S)) := by
  refine ⟨0, ⟨toUnit _, MonObj.one, ?_, toUnit_unique _ _⟩, ?_⟩
  · exact (GroupScheme.vectorGroupRepresentableBy _ S).homEquiv.injective
      (funext fun i => i.down.elim0)
  · dsimp
    infer_instance

/-- The group law of `G_a^ι` on `T`-points, read through the `GrpObj` instance: the product
`f * g` has coordinates `f^*(x_i) + g^*(x_i)`. -/
theorem vectorGroup_mul_coord {I : Type u} {S : Scheme.{u}} {T : Over S}
    (f g : T ⟶ 𝔸(I; S).asOver S) (i : I) :
    (f * g).left.appTop (AffineSpace.coord S i) =
      f.left.appTop (AffineSpace.coord S i) + g.left.appTop (AffineSpace.coord S i) :=
  congrFun (congrArg Multiplicative.toAdd
    (map_mul ((yonedaMonObjIsoOfRepresentableBy _ _
      (GroupScheme.vectorGroupRepresentableBy I S)).hom.app (op T)).hom f g)) i

/-- The unit of `G_a^ι` on `T`-points, read through the `GrpObj` instance: the unit `1 : T ⟶ G_a^ι`
has all coordinates `0`. -/
theorem vectorGroup_one_coord {I : Type u} {S : Scheme.{u}} {T : Over S} (i : I) :
    (1 : T ⟶ 𝔸(I; S).asOver S).left.appTop (AffineSpace.coord S i) = 0 := by
  have h := map_one ((yonedaMonObjIsoOfRepresentableBy _
    (GroupScheme.vectorGroupFunctor I S ⋙ forget₂ GrpCat MonCat)
    (GroupScheme.vectorGroupRepresentableBy I S)).hom.app (op T)).hom
  exact congrFun (congrArg Multiplicative.toAdd h) i

/-- The trivial group over a field is unipotent (the length-`0` composition series). -/
theorem tensorUnit_isUnipotent (k : Type u) [Field k] :
    GroupScheme.IsUnipotent (𝟙_ (Over (Spec (.of k)))) := by
  set Gb := GroupScheme.algebraicClosureBaseChange (𝟙_ (Over (Spec (.of k))))
  have hiso : IsIso Gb.X.hom := by
    change IsIso (pullback.snd (𝟙 _) _)
    infer_instance
  have hsub : ∀ T, Subsingleton (T ⟶ Gb.X) := fun T =>
    ⟨fun f g => Over.OverMorphism.ext ((cancel_mono Gb.X.hom).1 ((Over.w f).trans (Over.w g).symm))⟩
  let H : GroupScheme.ClosedSubgroup Gb.X :=
    { X := Gb.X, incl := 𝟙 _, isClosedImmersion := by
        change IsClosedImmersion (𝟙 _)
        infer_instance }
  refine ⟨⟨RelSeries.singleton _ H, fun T => ?_, fun T => ?_⟩, fun i => i.elim0⟩
  · have := hsub T
    exact (Subgroup.eq_bot_iff_forall _).2 fun x _ => Subsingleton.elim _ _
  · have := hsub T
    exact (Subgroup.eq_top_iff' _).2 fun x => Subsingleton.elim 1 x ▸ Subgroup.one_mem _

open GroupScheme in
/-- Closed subgroups of `G_a` are unipotent: a group scheme over `k` whose base change embeds as
a closed subgroup of `G_a,k̄` is unipotent (series `1 ◁ G_k̄`, quotient `G_k̄` itself). -/
theorem isUnipotent_of_closedImmersion {k : Type u} [Field k] (G : Over (Spec (.of k)))
    [GrpObj G] [IsSeparated (algebraicClosureBaseChange G).X.hom]
    (i : (algebraicClosureBaseChange G).X ⟶
      vectorGroup (Spec (.of (AlgebraicClosure k))) 1)
    [IsMonHom i] (hi : IsClosedImmersion i.left) : IsUnipotent G :=
  ⟨CompositionSeries.unitWhole _, fun j => by
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    exact ⟨⟨(algebraicClosureBaseChange G).X, i, hi⟩, 𝟙 (algebraicClosureBaseChange G).X,
      inferInstanceAs (IsMonHom (𝟙 (algebraicClosureBaseChange G).X)),
      isSuccessiveQuotient_unitWhole _⟩⟩

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The radical is unique: two radicals of `G` have the same points. -/
theorem isSolvableRadical_unique {N N' : AffineGroupScheme.SmoothConnectedNormalSubgroup G}
    (h : N.IsSolvableRadical) (h' : N'.IsSolvableRadical) (R : CommAlgCat.{u} K) :
    (N.ι.app R).hom.range = (N'.ι.app R).hom.range :=
  le_antisymm (h'.2 N h.1 R) (h.2 N' h'.1 R)

/-- A solvable smooth connected group is its own radical: if `G` itself (as a smooth connected
normal subgroup `N₀` with all points) is solvable, the radical has all points of `G`. -/
theorem isSolvableRadical_eq_top {N N₀ : AffineGroupScheme.SmoothConnectedNormalSubgroup G}
    (h : N.IsSolvableRadical) (h₀ : AffineGroupScheme.IsSolvable N₀.group)
    (htop : ∀ R, (N₀.ι.app R).hom.range = ⊤) (R : CommAlgCat.{u} K) :
    (N.ι.app R).hom.range = ⊤ :=
  top_unique ((htop R).symm.le.trans (h.2 N₀ h₀ R))

section Examples

open AffineGroupScheme ReductiveExample AffineGroupScheme.Example

/-- `G_a` is its own radical. -/
theorem selfSubgroup_additiveGroup_isSolvableRadical (K : Type u) [Field K] :
    (selfSubgroup K (additiveGroup K) (isSmooth_additiveGroup K)
      (isConnected_additiveGroup K)).IsSolvableRadical :=
  ⟨isSolvable_additiveGroup K, fun N' _ R => by
    have : ((𝟙 (additiveGroup K) : additiveGroup K ⟶ additiveGroup K).app R).hom.range
        = ⊤ := MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
    exact this ▸ le_top⟩

/-- Degenerate case: the trivial group is its own radical. -/
theorem selfSubgroup_trivialGroup_isSolvableRadical (K : Type u) [Field K] :
    (selfSubgroup K (trivialGroup K) (isSmooth_trivialGroup K)
      (isConnected_trivialGroup K)).IsSolvableRadical :=
  ⟨isSolvable_trivialGroup K, fun N' _ R => by
    have : ((𝟙 (trivialGroup K) : trivialGroup K ⟶ trivialGroup K).app R).hom.range
        = ⊤ := MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
    exact this ▸ le_top⟩

end Examples

end AlgebraicGeometry.UnipotentSanity
