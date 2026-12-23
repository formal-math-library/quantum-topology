import Canon.Lemmas.ComplementaryLemmas.SatakeTower.MultiplicativeGroup

/-!
# The Tannaka dual group of the multiplicative group

The Tannaka dual group of the tower of Satake categories of the split torus `𝔾_m` over a finite
field is `𝔾_m` over `Ẑ^p`, with the trivial action of the Weil group.

* `ComplementaryLemmas.SatakeTower.gmTannakaDual`: the dual group.
-/

noncomputable section

open CategoryTheory HopfAlgebra LaurentPolynomial Limits MonoidalCategory
  AlgebraicGeometry.Perfectoid.PerfdData
open scoped TensorProduct

namespace ComplementaryLemmas.SatakeTower

variable {p : ℕ}

/-- `Ẑ^p` has no `n`-torsion for `n` prime to `p`. -/
theorem hatZ_torsionFree (n : ZMod.PrimeToPIndex p) (y : HatZ p) (hy : n.1 • y = 0) : y = 0 := by
  refine Subtype.ext (funext fun k => ?_)
  let nk : ZMod.PrimeToPIndex p :=
    ⟨n.1 * k.1, Nat.mul_pos n.2.1 k.2.1, Nat.coprime_mul_iff_left.mpr ⟨n.2.2, k.2.2⟩⟩
  have hk : k.1 ∣ nk.1 := dvd_mul_left k.1 n.1
  have e1 : (n.1 : ZMod nk.1) * y.1 nk = 0 := by
    have := congrFun (congrArg Subtype.val hy) nk
    simpa [nsmul_eq_mul] using this
  have : NeZero nk.1 := ⟨nk.2.1.ne'⟩
  have e2 : nk.1 ∣ n.1 * (y.1 nk).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact e1
  have e3 : k.1 ∣ (y.1 nk).val := Nat.dvd_of_mul_dvd_mul_left n.2.1 e2
  rw [← y.2 k nk hk, ← ZMod.natCast_zmod_val (y.1 nk), map_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr e3]
  rfl

/-- The `k`-th coefficient `Ẑ^p[T, T⁻¹] → Ẑ^p`. -/
def coeffK (k : ℤ) : LHat p →ₗ[HatZ p] HatZ p :=
  Finsupp.lapply k ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv (HatZ p)).toLinearMap

/-- The character `t ↦ t ^ k` of `𝔾_m` on `ℤ/n` as an object of `Sat_{𝔾_m}(ℤ/n)`. -/
def chiGm (n : ZMod.PrimeToPIndex p) (k : ℤ) : SatGm p n :=
  ⟨character (isGroupLikeElem_basisGm n) k (𝟙_ _),
    (Rep.continuousObjects (ZMod n.1) WeilFq).prop_unit⟩

/-- The Tannaka dual group of `Ŝat_{𝔾_m}(Ẑ^p)` for the split torus `G = 𝔾_m`: `Ǧ = 𝔾_m`,
`H_G = Ẑ^p[T, T⁻¹]` (trivial `W`-action), with `Sat_{𝔾_m}(ℤ/n) = Rep(𝔾_{m, ℤ/n})` at every
level, `ℤ/n ⊗ H_G` spanned by the matrix coefficients `T ^ k` of the characters. -/
def gmTannakaDual (p : ℕ) : SatakeTower.TannakaDualGroup (gmSatakeTower p) where
  H := LHat p
  act := 1
  comul_act _ := by
    change _ ∘ₗ LinearMap.id = TensorProduct.map LinearMap.id LinearMap.id ∘ₗ _
    rw [TensorProduct.map_id]
    rfl
  continuous_act := by
    let _ := moduleTopology (HatZ p) (LHat p)
    exact continuous_snd
  actMod _ := 1
  actMod_tmul _ _ _ := rfl
  equivalence _ := CategoryTheory.Equivalence.refl
  iso _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  tensorIso _ _ _ := Iso.refl _
  tensorIso_hom _ _ _ := by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  unitIso _ := Iso.refl _
  unitIso_hom _ := by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  torsionFree n x hx := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    refine hatZ_torsionFree n _ ?_
    have := congrArg (coeffK k) hx
    rwa [map_nsmul, map_zero] at this
  separated x hx := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    refine Subtype.ext (funext fun n => ?_)
    have := congrArg (TensorProduct.rid (HatZ p) (ZMod n.1) ∘
      (coeffK (p := p) k).lTensor (ZMod n.1)) (hx n)
    simp only [Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero,
      Algebra.smul_def, mul_one] at this
    exact this
  span_matrixElement n := by
    refine top_unique ((basisGm n).span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    refine ⟨chiGm n k, LinearMap.id, (1 : ZMod n.1), ?_⟩
    change _ = TensorProduct.lid _ _ (LinearMap.rTensor _ LinearMap.id
      ((1 : ZMod n.1) ⊗ₜ[ZMod n.1] basisGm n k))
    rw [LinearMap.rTensor_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul]
  equivalence_red h A := by
    refine ⟨redTensor h A.obj.V, fun v r a => ?_, fun v => rfl⟩
    exact (redTensor_tmul h A.obj.V v _).trans (congrArg _ (redHom_tmul h r a))

end ComplementaryLemmas.SatakeTower
