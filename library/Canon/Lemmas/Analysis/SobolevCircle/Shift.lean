/-
Finite-dimensional factors of the Sobolev spaces on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Valued
import Mathlib.Analysis.InnerProductSpace.OfNorm

/-!
# Sobolev spaces absorb finite dimensions

An infinite-dimensional Hilbert space is isomorphic to its product with the line.  Hence a nonzero
space of Sobolev functions on the circle is isomorphic to its product with every finite-dimensional
space, and so to the kernel of every continuous surjection of such a product onto a
finite-dimensional space.

## Main results

* `HilbertBasis.nonempty_prod_equiv`: the shift in a Hilbert space.
* `SobolevCircle.Vec.nonempty_prod_equiv`: finite-dimensional factors are absorbed.
* `ContinuousLinearMap.nonempty_ker_equiv`: the kernels.
-/

open Function Module
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

/-- An infinite-dimensional Hilbert space is isomorphic to its product with the line. -/
theorem HilbertBasis.nonempty_prod_equiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) : Nonempty ((ℝ × H) ≃L[ℝ] H) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Infinite w := by
    refine not_finite_iff_infinite.1 fun _ => hH ?_
    have := Fintype.ofFinite w
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨i₀⟩ := (inferInstance : Nonempty w)
  obtain ⟨σ⟩ : Nonempty (w ≃ {i : w // i ≠ i₀}) :=
    Cardinal.eq.1 (Cardinal.mk_compl_finset_of_infinite {i₀}).symm |>.map fun e =>
      e.trans (Equiv.subtypeEquivRight fun i => by simp)
  set e := b i₀ with he
  let K : Submodule ℝ H := (ℝ ∙ e)ᗮ
  have hb := orthonormal_iff_ite.1 b.orthonormal
  let v : w → K := fun i => ⟨b (σ i).1, Submodule.mem_orthogonal_singleton_iff_inner_right.2
    (by rw [he, hb, if_neg (Ne.symm (σ i).2)])⟩
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.2 fun i j => by
    rw [Submodule.coe_inner, hb]
    simp [Subtype.ext_iff.symm, σ.injective.eq_iff]
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
    have h0 : ∀ j, ⟪b j, (x : H)⟫ = 0 := fun j => by
      by_cases hj : j = i₀
      · exact hj ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2
      · have := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self (σ.symm ⟨j, hj⟩))) hx
        simpa [v, Submodule.coe_inner] using this
    refine b.repr.injective ((lp.ext (funext fun j => ?_)).trans b.repr.map_zero.symm)
    rw [b.repr_apply_apply, h0]
    rfl
  let I : H ≃ₗᵢ[ℝ] K := b.repr.trans (HilbertBasis.mkOfOrthogonalEqBot hv hsp).repr.symm
  let f : ℝ × H →L[ℝ] H :=
    (ContinuousLinearMap.toSpanSingleton ℝ e).comp (ContinuousLinearMap.fst ℝ ℝ H) +
      (K.subtypeL.comp (I.toContinuousLinearEquiv : H →L[ℝ] K)).comp
        (ContinuousLinearMap.snd ℝ ℝ H)
  have hee : ⟪e, e⟫ = 1 := by rw [he, hb, if_pos rfl]
  have hf : ∀ p, f p = p.1 • e + (I p.2 : H) := fun p => rfl
  refine ⟨ContinuousLinearEquiv.ofBijective f ?_ ?_⟩
  · refine LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero f).2 fun p hp => ?_)
    rw [hf] at hp
    have h1 := congrArg (⟪e, ·⟫) hp
    simp only [inner_add_right, inner_smul_right, hee, mul_one, inner_zero_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (I p.2).2, add_zero] at h1
    rw [h1, zero_smul, zero_add] at hp
    exact Prod.ext h1 (I.injective ((Subtype.ext hp).trans I.map_zero.symm))
  · refine LinearMap.range_eq_top.2 fun y => ?_
    have hy : y - ⟪e, y⟫ • e ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [inner_sub_right, inner_smul_right, hee, mul_one, sub_self])
    refine ⟨(⟪e, y⟫, I.symm ⟨_, hy⟩), (hf _).trans ?_⟩
    simp

/-- A finite-dimensional factor is absorbed by a space that absorbs the line. -/
theorem ContinuousLinearEquiv.nonempty_prod_of_real {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (h : Nonempty ((ℝ × A) ≃L[ℝ] A)) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Nonempty ((V × A) ≃L[ℝ] A) := by
  obtain ⟨e⟩ := h
  have hn : ∀ n, Nonempty (((Fin n → ℝ) × A) ≃L[ℝ] A) := fun n => by
    induction n with
    | zero => exact ⟨ContinuousLinearEquiv.uniqueProd ℝ A (Fin 0 → ℝ)⟩
    | succ n ih =>
      obtain ⟨i⟩ := ih
      exact ⟨(((Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ A)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
          (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr i).trans e)⟩
  obtain ⟨i⟩ := hn (finrank ℝ V)
  exact ⟨((finBasis ℝ V).equivFun.toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ A)).trans i⟩

/-- The kernel of a continuous surjection `E × A → E` with `E` finite-dimensional is `A`. -/
theorem ContinuousLinearMap.nonempty_ker_equiv {E A : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : E × A →L[ℝ] E) (hL : Surjective L) :
    Nonempty ((LinearMap.ker L.toLinearMap : Submodule ℝ (E × A)) ≃L[ℝ] A) := by
  let P : E →ₗ[ℝ] E := L.toLinearMap ∘ₗ LinearMap.inl ℝ E A
  let T : A →ₗ[ℝ] E := L.toLinearMap ∘ₗ LinearMap.inr ℝ E A
  have hsum : ∀ x a, L (x, a) = P x + T a := fun x a => by
    show L (x, a) = L (x, 0) + L (0, a)
    rw [← map_add]; simp
  have hq : Surjective ((LinearMap.range P).mkQ ∘ₗ T) := fun z => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨⟨x, a⟩, rfl⟩ := hL y
    refine ⟨a, (Submodule.Quotient.eq _).2 ⟨-x, ?_⟩⟩
    rw [hsum, map_neg]; abel
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hq)
  obtain ⟨φ⟩ : Nonempty (LinearMap.ker P ≃ₗ[ℝ] (E ⧸ LinearMap.range P)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by
      have h1 := P.finrank_range_add_finrank_ker
      have h2 := (LinearMap.range P).finrank_quotient_add_finrank
      omega)⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker P)
  let S : E →ₗ[ℝ] A := (g ∘ₗ φ.toLinearMap) ∘ₗ (LinearMap.ker P).projectionOnto C hC
  let P' : E →ₗ[ℝ] E := P + T ∘ₗ S
  have hP' : Injective P' := (injective_iff_map_eq_zero P').2 fun x hx => by
    have h1 := congrArg (LinearMap.range P).mkQ hx
    simp only [P', LinearMap.add_apply, map_add, LinearMap.comp_apply, map_zero] at h1
    rw [show (LinearMap.range P).mkQ (P x) = 0 from (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩,
      zero_add] at h1
    have h2 := LinearMap.congr_fun hg (φ ((LinearMap.ker P).projectionOnto C hC x))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    have h3 : φ ((LinearMap.ker P).projectionOnto C hC x) = 0 := h2.symm.trans h1
    have h4 : (LinearMap.ker P).projectionOnto C hC x = 0 := φ.map_eq_zero_iff.1 h3
    have hS : S x = 0 := by simp [S, h4]
    have hPx : P x = 0 := by simpa [P', hS] using hx
    have h5 := (LinearMap.ker P).projectionOnto_apply_left hC ⟨x, hPx⟩
    rw [h4] at h5
    exact (congrArg Subtype.val h5).symm
  let R : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective P' ⟨hP', LinearMap.injective_iff_surjective.1 hP'⟩
  let x : A →L[ℝ] E := -(R.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
    (L.comp (ContinuousLinearMap.inr ℝ E A))
  let S' : E →L[ℝ] A := LinearMap.toContinuousLinearMap S
  let fwd : A →L[ℝ] (LinearMap.ker L.toLinearMap : Submodule ℝ (E × A)) :=
    (x.prod (ContinuousLinearMap.id ℝ A + S'.comp x)).codRestrict _ fun a => by
      show L (x a, a + S (x a)) = 0
      have h : P' (x a) = -T a :=
        (map_neg R (R.symm (T a))).trans (congrArg Neg.neg (R.apply_symm_apply _))
      rw [hsum, map_add, show P (x a) + (T a + T (S (x a))) = P' (x a) + T a by
        simp [P']; abel, h, neg_add_cancel]
  let bwd : (LinearMap.ker L.toLinearMap : Submodule ℝ (E × A)) →L[ℝ] A :=
    (ContinuousLinearMap.snd ℝ E A - S'.comp (ContinuousLinearMap.fst ℝ E A)).comp
      (LinearMap.ker L.toLinearMap).subtypeL
  refine ⟨(ContinuousLinearEquiv.equivOfInverse fwd bwd (fun a => ?_) fun p => ?_).symm⟩
  · show (a + S' (x a)) - S' (x a) = a
    abel
  · have hp : L p.1 = 0 := p.2
    have hx : x (bwd p) = p.1.1 := by
      show -R.symm (T (bwd p)) = p.1.1
      rw [← map_neg]
      refine R.symm_apply_eq.2 ?_
      show -T (p.1.2 - S p.1.1) = P p.1.1 + T (S p.1.1)
      rw [show p.1 = (p.1.1, p.1.2) from rfl, hsum] at hp
      rw [map_sub, eq_neg_of_add_eq_zero_left hp]; abel
    refine Subtype.ext (Prod.ext hx ?_)
    show bwd p + S' (x (bwd p)) = p.1.2
    rw [hx]
    exact sub_add_cancel _ _

namespace SobolevCircle

/-- A space of real Sobolev functions is isomorphic to its product with the line. -/
theorem Space.nonempty_prod_equiv (t : ℝ) : Nonempty ((ℝ × Space t) ≃L[ℝ] Space t) := by
  classical
  let : InnerProductSpace ℝ realFamilies := InnerProductSpace.ofNorm ℝ fun x y =>
    parallelogram_law_with_norm_mul ℂ (x : lp (fun _ : ℤ => ℂ) 2) y
  let W : Space t ≃L[ℝ] realFamilies :=
    (LinearIsometryEquiv.mk (weighted (s := t)) norm_weighted).toContinuousLinearEquiv
  have : CompleteSpace realFamilies :=
    (completeSpace_congr (e := W.toEquiv) W.isUniformEmbedding).1 inferInstance
  refine (HilbertBasis.nonempty_prod_equiv (H := realFamilies) fun _ => ?_).map fun e =>
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr W).trans (e.trans W.symm)
  let N := finrank ℝ realFamilies + 1
  let f : realFamilies →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun a i => ((a : lp (fun _ : ℤ => ℂ) 2) (i + 1 : ℤ)).re
      map_add' := fun a b => funext fun i => by simp
      map_smul' := fun c a => funext fun i => by simp }
  have hf : Surjective f := fun x => by
    let δ : Fin N → realFamilies := fun i =>
      ⟨lp.single 2 (i + 1 : ℤ) 1 + lp.single 2 (-(i + 1) : ℤ) 1, fun n => by
        simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, map_add]
        rw [add_comm]
        congr 1 <;> simp [Pi.single_apply, apply_ite, neg_eq_iff_eq_neg]⟩
    refine ⟨∑ i, x i • δ i, funext fun j => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [f, δ, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, lp.coeFn_smul,
        lp.coeFn_add, Pi.smul_apply, Pi.add_apply, lp.coeFn_single, Pi.single_apply]
      rw [if_pos trivial, if_neg (by omega)]
      simp
    · intro i _ hij
      have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [f, δ, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, lp.coeFn_smul,
        lp.coeFn_add, Pi.smul_apply, Pi.add_apply, lp.coeFn_single, Pi.single_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
    · simp
  exact absurd ((LinearMap.finrank_le_finrank_of_surjective hf).trans_lt (Nat.lt_succ_self _))
    (by simp [N])

/-- A nonzero space of vector-valued Sobolev functions absorbs finite-dimensional factors. -/
theorem Vec.nonempty_prod_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : 0 < finrank ℝ V) (t : ℝ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Nonempty ((W × Vec V t) ≃L[ℝ] Vec V t) := by
  refine ContinuousLinearEquiv.nonempty_prod_of_real ?_ W
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ V = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hV).symm⟩
  obtain ⟨e⟩ := Space.nonempty_prod_equiv t
  show Nonempty ((ℝ × (Fin (finrank ℝ V) → Space t)) ≃L[ℝ] (Fin (finrank ℝ V) → Space t))
  rw [hn]
  let c := Fin.consEquivL ℝ fun _ : Fin (n + 1) => Space t
  exact ⟨(((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr c.symm).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
      (e.prodCongr (ContinuousLinearEquiv.refl ℝ _)))).trans c⟩

end SobolevCircle

end
