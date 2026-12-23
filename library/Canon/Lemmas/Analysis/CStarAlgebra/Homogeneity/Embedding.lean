/-
Finite-dimensional covariant subrepresentations embed in every covariant representation.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Chain
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Equivariant embeddings

Let `ρ₀` and `ρ₁` be covariant representations with one cocycle, `ρ₀` injective, over an
equivariant matrix chain.  Every finite-dimensional subspace of the second space that is invariant
under a member of the chain and the unitaries embeds in the first space, intertwining both, with
image orthogonal to a given finite-dimensional subspace.

The embedding is the average over the group of an intertwiner of the member with values under a
projection almost orthogonal to its translates, made isometric by its polar decomposition.

## Main results

* `CStarAlgebra.IsEquivariantMatrixChain.exists_equivariant_isometry`.
-/

open scoped InnerProductSpace

namespace CStarAlgebra

/-- A subspace of bounded finite dimension misses some unit vectors of an orthonormal family's
span: a space of dimension `k` maps isometrically into the span, orthogonally to the subspace. -/
theorem exists_isometry_orthogonal {S K : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (F : Submodule ℂ K)
    [FiniteDimensional ℂ F]
    (ξ : Fin (Module.finrank ℂ S + Module.finrank ℂ F) → K) (hξ : Orthonormal ℂ ξ) :
    ∃ T : S →ₗᵢ[ℂ] K, (∀ s, T s ∈ Submodule.span ℂ (Set.range ξ)) ∧
      ∀ z ∈ F, ∀ s, ⟪z, T s⟫_ℂ = 0 := by
  set E := Submodule.span ℂ (Set.range ξ) with hE
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range ξ)
  let q : E →ₗ[ℂ] F := F.orthogonalProjectionOnto.toLinearMap.comp E.subtype
  have hdim : Module.finrank ℂ S ≤ Module.finrank ℂ (LinearMap.ker q) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker q
    have h2 : Module.finrank ℂ E = Module.finrank ℂ S + Module.finrank ℂ F := by
      rw [hE, finrank_span_eq_card hξ.linearIndependent, Fintype.card_fin]
    have h3 := Submodule.finrank_le (LinearMap.range q)
    omega
  let bS := stdOrthonormalBasis ℂ S
  let bq := stdOrthonormalBasis ℂ (LinearMap.ker q)
  have hv : Orthonormal ℂ fun i : Fin (Module.finrank ℂ S) =>
      ((bq (Fin.castLE hdim i) : E) : K) :=
    (bq.orthonormal.comp _ (Fin.castLE_injective hdim)).comp_linearIsometry
      (E.subtypeₗᵢ.comp (LinearMap.ker q).subtypeₗᵢ)
  let T₀ : S →ₗ[ℂ] K := bS.toBasis.constr ℂ fun i => ((bq (Fin.castLE hdim i) : E) : K)
  have hT₀ : ∀ i, T₀ (bS i) = ((bq (Fin.castLE hdim i) : E) : K) := fun i => by
    rw [← bS.coe_toBasis, Module.Basis.constr_basis]
  refine ⟨T₀.isometryOfOrthonormal (v := bS.toBasis) (by simp)
    (by rw [bS.coe_toBasis]; simpa only [Function.comp_def, hT₀] using hv), fun s => ?_,
    fun z hz s => ?_⟩
  · change T₀ s ∈ E
    rw [← bS.sum_repr s, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hT₀]
    exact Submodule.smul_mem _ _ (bq _ : E).2
  · change ⟪z, T₀ s⟫_ℂ = 0
    rw [← bS.sum_repr s, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hT₀, inner_smul_right]
    have h : q (bq (Fin.castLE hdim i) : E) = 0 := (bq _).2
    have h' : ((bq (Fin.castLE hdim i) : E) : K) ∈ Fᗮ :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := F)
        (v := ((bq (Fin.castLE hdim i) : E) : K))).1 h
    rw [Submodule.inner_right_of_mem_orthogonal hz h', mul_zero]

variable {B : Type*} [CStarAlgebra B] {G : Type*} [Group G] [Finite G]
  {β : G → B ≃⋆ₐ[ℂ] B} {C : ℕ → StarSubalgebra ℂ B} {c : G → G → ℂ}
  {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
  {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  {ρ₀ : B →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)} {u₀ : G → unitary (K₀ →L[ℂ] K₀)}
  {ρ₁ : B →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {u₁ : G → unitary (K₁ →L[ℂ] K₁)}

omit [Finite G] in
/-- An intertwiner of a member of the chain into the range of a projection that commutes with the
member, orthogonal to given vectors. -/
theorem IsEquivariantMatrixChain.exists_intertwiner (hC : IsEquivariantMatrixChain β C)
    (hinj : Function.Injective ρ₀) (m : ℕ) (S : Submodule ℂ K₁) [FiniteDimensional ℂ S]
    (hS : ∀ b ∈ C m, ∀ s ∈ S, ρ₁ b s ∈ S) (F : Submodule ℂ K₀) [FiniteDimensional ℂ F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : B) (T : S →ₗ[ℂ] K₀), IsStarProjection p ∧ (∀ g, g ≠ 1 → ‖p * β g p‖ ≤ ε) ∧
      (∀ s, ρ₀ p (T s) = T s) ∧ (∀ s t, ⟪T s, T t⟫_ℂ = ⟪(s : K₁), t⟫_ℂ) ∧
      (∀ b (hb : b ∈ C m) (s : S), T ⟨ρ₁ b s, hS b hb s s.2⟩ = ρ₀ b (T s)) ∧
      ∀ z ∈ F, ∀ s, ⟪z, T s⟫_ℂ = 0 := by
  classical
  obtain ⟨N, e, hmul, hstar, hsum, he0, hmem, hspan⟩ := hC.units m
  let F' : Submodule ℂ K₀ := ⨆ i, F.map ((ρ₀ (e 0 i) : K₀ →L[ℂ] K₀) : K₀ →ₗ[ℂ] K₀)
  obtain ⟨p, r, hcomm, hp, hpg, hr, hrr, hrne⟩ :=
    hC.tail m ε hε (Module.finrank ℂ S + Module.finrank ℂ F')
  -- unit vectors under the subprojections and the first diagonal unit
  have hne : ∀ i, ρ₀ (r i * e 0 0) ≠ 0 := fun i h =>
    hrne i _ (hmem 0 0) he0 (hinj (by rw [h, map_zero]))
  have hvec : ∀ i, ∃ v : K₀, ‖v‖ = 1 ∧ ρ₀ (r i * e 0 0) v = v := by
    intro i
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (hne i)
    refine ⟨(‖ρ₀ (r i * e 0 0) w‖ : ℂ)⁻¹ • ρ₀ (r i * e 0 0) w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀]
      exact norm_ne_zero_iff.2 hw
    · have hidem : (r i * e 0 0) * (r i * e 0 0) = r i * e 0 0 := by
        have hc := ((hcomm _ (hmem 0 0)).2 i).eq
        rw [mul_assoc, ← mul_assoc (e 0 0), hc, mul_assoc (r i) (e 0 0), hmul, if_pos rfl,
          ← mul_assoc, (hr i).1.isIdempotentElem.eq]
      rw [map_smul, ← mul_apply_eq_comp, ← map_mul, hidem]
  choose ξ hξn hξ using hvec
  have hξo : Orthonormal ℂ ξ := by
    refine ⟨hξn, fun i j hij => ?_⟩
    change ⟪ξ i, ξ j⟫_ℂ = 0
    rw [← hξ i, ← hξ j, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
      star_mul, (hr i).1.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (r i) (r j), hrr hij,
      zero_mul, mul_zero, map_zero, zero_apply, inner_zero_right]
  obtain ⟨T₀, hT₀span, hT₀F⟩ := exists_isometry_orthogonal (S := S) F' ξ hξo
  have hfix : ∀ s, ρ₀ p (T₀ s) = T₀ s ∧ ρ₀ (e 0 0) (T₀ s) = T₀ s := by
    intro s
    suffices H : ∀ v ∈ Submodule.span ℂ (Set.range ξ), ρ₀ p v = v ∧ ρ₀ (e 0 0) v = v from
      H _ (hT₀span s)
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      constructor
      · conv_lhs => rw [← hξ i, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, (hr i).2]
        exact hξ i
      · conv_lhs => rw [← hξ i, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc,
          ((hcomm _ (hmem 0 0)).2 i).eq, mul_assoc, hmul, if_pos rfl]
        exact hξ i
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
    | smul a x _ hx => simp [hx.1, hx.2]
  let down : Fin (N + 1) → S →ₗ[ℂ] S := fun i =>
    ((ρ₁ (e 0 i) : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁).restrict fun s hs => hS _ (hmem 0 i) s hs
  let T : S →ₗ[ℂ] K₀ := ∑ i, (((ρ₀ (e i 0) : K₀ →L[ℂ] K₀) : K₀ →ₗ[ℂ] K₀) ∘ₗ
    T₀.toLinearMap ∘ₗ down i)
  have hTs : ∀ s, T s = ∑ i, ρ₀ (e i 0) (T₀ (down i s)) := fun s => by
    simp [T, LinearMap.sum_apply]
  have hdown : ∀ i s, ((down i s : S) : K₁) = ρ₁ (e 0 i) s := fun i s => rfl
  have hadj : ∀ (b : B) (x y : K₀), ⟪ρ₀ b x, y⟫_ℂ = ⟪x, ρ₀ (star b) y⟫_ℂ := fun b x y => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hadj₁ : ∀ (b : B) (x y : K₁), ⟪ρ₁ b x, y⟫_ℂ = ⟪x, ρ₁ (star b) y⟫_ℂ := fun b x y => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨p, T, hp, hpg, fun s => ?_, fun s t => ?_, fun b hb s => ?_, fun z hz s => ?_⟩
  · rw [hTs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_apply_eq_comp, ← map_mul, ← ((hcomm _ (hmem i 0)).1).eq, map_mul, mul_apply_eq_comp,
      (hfix _).1]
  · rw [hTs, hTs, sum_inner]
    simp only [hadj, hstar, map_sum, inner_sum]
    calc ∑ i, ∑ j, ⟪T₀ (down i s), ρ₀ (e 0 i) (ρ₀ (e j 0) (T₀ (down j t)))⟫_ℂ
        = ∑ i, ⟪T₀ (down i s), T₀ (down i t)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
          · rw [← mul_apply_eq_comp, ← map_mul, hmul, if_pos rfl, (hfix _).2]
          · rw [← mul_apply_eq_comp, ← map_mul, hmul, if_neg (Ne.symm hj), map_zero, zero_apply,
              inner_zero_right]
      _ = ∑ i, ⟪(s : K₁), ρ₁ (e i i) t⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [T₀.inner_map_map, Submodule.coe_inner, hdown, hdown, hadj₁, hstar,
            ← mul_apply_eq_comp, ← map_mul, hmul, if_pos rfl]
      _ = _ := by
          rw [← inner_sum, ← sum_apply, ← map_sum, hsum, map_one, one_apply_eq_self]
  · suffices H : ∀ b' ∈ Submodule.span ℂ (Set.range (Function.uncurry e)),
        ∀ h' : ρ₁ b' s ∈ S, T ⟨ρ₁ b' s, h'⟩ = ρ₀ b' (T s) from H b (hspan b hb) _
    intro b' hb'
    induction hb' using Submodule.span_induction with
    | mem b' hb' =>
      obtain ⟨⟨k, l⟩, rfl⟩ := hb'
      intro h'
      simp only [Function.uncurry_apply_pair] at h' ⊢
      rw [hTs, hTs, map_sum, Finset.sum_eq_single k, Finset.sum_eq_single l]
      · rw [← mul_apply_eq_comp (ρ₀ (e k l)), ← map_mul, hmul, if_pos rfl]
        congr 2
        refine Subtype.ext ?_
        rw [hdown, hdown, ← mul_apply_eq_comp, ← map_mul, hmul, if_pos rfl]
      · intro i _ hi
        rw [← mul_apply_eq_comp, ← map_mul, hmul, if_neg (Ne.symm hi), map_zero, zero_apply]
      · simp
      · intro i _ hi
        have : down i ⟨ρ₁ (e k l) s, h'⟩ = 0 := by
          refine Subtype.ext ?_
          rw [hdown, ← mul_apply_eq_comp, ← map_mul, hmul, if_neg hi, map_zero, zero_apply,
            Submodule.coe_zero]
        rw [this, map_zero, map_zero]
      · simp
    | zero =>
      intro h'
      have : (⟨ρ₁ (0 : B) s, h'⟩ : S) = 0 := Subtype.ext (by simp)
      rw [this]
      simp
    | add x y hx hy ihx ihy =>
      intro h'
      have hx' : ρ₁ x s ∈ S := by
        have hxm : x ∈ C m := (Submodule.span_le (p := (C m).toSubalgebra.toSubmodule)).2
          (by rintro _ ⟨⟨k, l⟩, rfl⟩; exact hmem k l) hx
        exact hS x hxm s s.2
      have hy' : ρ₁ y s ∈ S := by
        have hym : y ∈ C m := (Submodule.span_le (p := (C m).toSubalgebra.toSubmodule)).2
          (by rintro _ ⟨⟨k, l⟩, rfl⟩; exact hmem k l) hy
        exact hS y hym s s.2
      have : (⟨ρ₁ (x + y) s, h'⟩ : S) = ⟨ρ₁ x s, hx'⟩ + ⟨ρ₁ y s, hy'⟩ := Subtype.ext (by simp)
      rw [this, map_add, ihx hx', ihy hy', map_add, add_apply]
    | smul a x hx ihx =>
      intro h'
      have hx' : ρ₁ x s ∈ S := by
        have hxm : x ∈ C m := (Submodule.span_le (p := (C m).toSubalgebra.toSubmodule)).2
          (by rintro _ ⟨⟨k, l⟩, rfl⟩; exact hmem k l) hx
        exact hS x hxm s s.2
      have : (⟨ρ₁ (a • x) s, h'⟩ : S) = a • ⟨ρ₁ x s, hx'⟩ := Subtype.ext (by simp)
      rw [this, map_smul, ihx hx', map_smul, smul_apply]
  · rw [hTs, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hstar 0 i, ← hadj]
    exact hT₀F _ (Submodule.mem_iSup_of_mem i ⟨z, hz, rfl⟩) _

/-- A finite-dimensional invariant subspace of a covariant representation embeds in any injective
covariant representation with the same cocycle, intertwining the member of the chain and the
unitaries, orthogonally to given vectors. -/
theorem IsEquivariantMatrixChain.exists_equivariant_isometry (hC : IsEquivariantMatrixChain β C)
    (h₀ : IsCovariantPair β c ρ₀ u₀) (h₁ : IsCovariantPair β c ρ₁ u₁)
    (hinj : Function.Injective ρ₀) (m : ℕ) (S : Submodule ℂ K₁) [FiniteDimensional ℂ S]
    (hS : ∀ b ∈ C m, ∀ s ∈ S, ρ₁ b s ∈ S) (hSu : ∀ g, ∀ s ∈ S, (u₁ g : K₁ →L[ℂ] K₁) s ∈ S)
    (F : Submodule ℂ K₀) [FiniteDimensional ℂ F] :
    ∃ J : S →ₗ[ℂ] K₀, (∀ s t, ⟪J s, J t⟫_ℂ = ⟪(s : K₁), t⟫_ℂ) ∧
      (∀ b (hb : b ∈ C m) (s : S), J ⟨ρ₁ b s, hS b hb s s.2⟩ = ρ₀ b (J s)) ∧
      (∀ g (s : S), J ⟨(u₁ g : K₁ →L[ℂ] K₁) s, hSu g s s.2⟩ = (u₀ g : K₀ →L[ℂ] K₀) (J s)) ∧
      ∀ z ∈ F, ∀ s, ⟪z, J s⟫_ℂ = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let F' : Submodule ℂ K₀ :=
    ⨆ g : G, F.map ((star (u₀ g : K₀ →L[ℂ] K₀) : K₀ →L[ℂ] K₀) : K₀ →ₗ[ℂ] K₀)
  obtain ⟨p, T, hp, hpg, hTp, hTi, hTb, hTF⟩ := hC.exists_intertwiner hinj m S hS F'
    (show (0 : ℝ) < 1 / (2 * Fintype.card G) by positivity)
  -- the adjoints of the unitaries preserve the subspace
  have hSu' : ∀ g, ∀ s ∈ S, star (u₁ g : K₁ →L[ℂ] K₁) s ∈ S := by
    intro g s hs
    let R : S →ₗ[ℂ] S := ((u₁ g : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁).restrict fun s hs => hSu g s hs
    have hR : Function.Injective R := fun a b hab => Subtype.ext (by
      have h' : (u₁ g : K₁ →L[ℂ] K₁) a = (u₁ g : K₁ →L[ℂ] K₁) b := congrArg Subtype.val hab
      have := congrArg (⇑(star (u₁ g : K₁ →L[ℂ] K₁))) h'
      rwa [IsCovariantPair.star_apply_apply, IsCovariantPair.star_apply_apply] at this)
    obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.1 hR ⟨s, hs⟩
    have ht' : (u₁ g : K₁ →L[ℂ] K₁) t = s := congrArg Subtype.val ht
    rw [← ht', IsCovariantPair.star_apply_apply]
    exact t.2
  let back : G → S →ₗ[ℂ] S := fun g =>
    ((star (u₁ g : K₁ →L[ℂ] K₁) : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁).restrict fun s hs => hSu' g s hs
  let J₀ : S →ₗ[ℂ] K₀ :=
    ∑ g, ((u₀ g : K₀ →L[ℂ] K₀) : K₀ →ₗ[ℂ] K₀) ∘ₗ T ∘ₗ back g
  have hJ₀ : ∀ s, J₀ s = ∑ g, (u₀ g : K₀ →L[ℂ] K₀) (T (back g s)) := fun s => by
    simp [J₀, LinearMap.sum_apply]
  have hJu : ∀ g (s : S), J₀ ⟨(u₁ g : K₁ →L[ℂ] K₁) s, hSu g s s.2⟩ =
      (u₀ g : K₀ →L[ℂ] K₀) (J₀ s) := by
    intro g s
    rw [hJ₀, hJ₀, map_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Equiv.coe_mulLeft, h₀.apply_apply]
    have : back (g * k) ⟨(u₁ g : K₁ →L[ℂ] K₁) s, hSu g s s.2⟩ = c g k • back k s := by
      refine Subtype.ext ?_
      change star (u₁ (g * k) : K₁ →L[ℂ] K₁) ((u₁ g : K₁ →L[ℂ] K₁) s) =
        c g k • star (u₁ k : K₁ →L[ℂ] K₁) s
      conv_lhs => rw [← IsCovariantPair.apply_star_apply (u := u₁) k (s : K₁), h₁.apply_apply,
        map_smul, IsCovariantPair.star_apply_apply]
    rw [this, map_smul, map_smul]
  have hJb : ∀ b (hb : b ∈ C m) (s : S), J₀ ⟨ρ₁ b s, hS b hb s s.2⟩ = ρ₀ b (J₀ s) := by
    intro b hb s
    rw [hJ₀, hJ₀, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hb' := hC.invariant g⁻¹ m b hb
    have : back g ⟨ρ₁ b s, hS b hb s s.2⟩ = ⟨ρ₁ (β g⁻¹ b) (back g s), hS _ hb' _ (back g s).2⟩ := by
      refine Subtype.ext ?_
      change star (u₁ g : K₁ →L[ℂ] K₁) (ρ₁ b s) = ρ₁ (β g⁻¹ b) (star (u₁ g : K₁ →L[ℂ] K₁) s)
      conv_lhs => rw [← hC.action_inv g b, h₁.implements, mul_apply_eq_comp, mul_apply_eq_comp,
        IsCovariantPair.star_apply_apply]
    rw [this, hTb _ hb', h₀.apply_rep, hC.action_inv]
  have hback : ∀ g s, ‖back g s‖ = ‖s‖ := by
    intro g s
    have : ‖star (u₁ g : K₁ →L[ℂ] K₁) (s : K₁)‖ = ‖(s : K₁)‖ :=
      ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem (u₁ g).2) _
    exact this
  have hTn : ∀ s, ‖T s‖ = ‖s‖ := fun s => by
    have h := hTi s s
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)
  have hun : ∀ g (x : K₀), ‖(u₀ g : K₀ →L[ℂ] K₀) x‖ = ‖x‖ := fun g x =>
    ContinuousLinearMap.norm_map_of_mem_unitary (u₀ g).2 x
  have hlow : ∀ s, (Fintype.card G : ℝ) / 2 * ‖s‖ ^ 2 ≤ ‖J₀ s‖ ^ 2 := by
    intro s
    let x : G → K₀ := fun g => (u₀ g : K₀ →L[ℂ] K₀) (T (back g s))
    have hx : ∀ g, ‖x g‖ = ‖s‖ := fun g => by simp only [x]; rw [hun, hTn, hback]
    have hxp : ∀ g, ρ₀ (β g p) (x g) = x g := fun g => by
      simp only [x]
      rw [← h₀.apply_rep, hTp]
    have hoff : ∀ g k, g ≠ k →
        ‖⟪x g, x k⟫_ℂ‖ ≤ 1 / (2 * Fintype.card G) * ‖s‖ ^ 2 := by
      intro g k hgk
      conv_lhs => rw [← hxp g, ← hxp k, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_star, hp.isSelfAdjoint.star_eq,
        ← mul_apply_eq_comp, ← map_mul]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc, hx, mul_comm ‖s‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine ((ρ₀ (β g p * β k p)).le_opNorm _).trans ?_
      rw [hx]
      refine mul_le_mul_of_nonneg_right ((NonUnitalStarAlgHom.norm_apply_le ρ₀ _).trans ?_)
        (norm_nonneg _)
      have he : β g p * β k p = β g (p * β (g⁻¹ * k) p) := by
        rw [map_mul, ← hC.action_mul, mul_inv_cancel_left]
      rw [he]
      exact (NonUnitalStarAlgHom.norm_apply_le (β g : B →⋆ₐ[ℂ] B) _).trans
        (hpg _ (fun h => hgk (inv_mul_eq_one.1 h)))
    have hexp : ‖J₀ s‖ ^ 2 = ∑ g, ∑ k, (⟪x g, x k⟫_ℂ).re := by
      rw [← RCLike.re_to_complex.symm.trans (inner_self_eq_norm_sq (J₀ s)), hJ₀, sum_inner]
      simp [inner_sum, x]
    rw [hexp]
    refine le_trans ?_ (Finset.sum_le_sum fun g _ =>
      (show ‖s‖ ^ 2 / 2 ≤ ∑ k, (⟪x g, x k⟫_ℂ).re from ?_))
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
      show (⟪x g, x g⟫_ℂ).re = ‖s‖ ^ 2 by
        rw [← hx g]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _]
    have hsum : |∑ k ∈ Finset.univ.erase g, (⟪x g, x k⟫_ℂ).re| ≤ ‖s‖ ^ 2 / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ => 1 / (2 * Fintype.card G) * ‖s‖ ^ 2) fun k hk => ?_).trans ?_)
      · exact (Complex.abs_re_le_norm _).trans (hoff g k (Finset.ne_of_mem_erase hk).symm)
      · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ => by positivity).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact le_of_eq (by field_simp)
    linarith [(abs_le.1 hsum).1]
  -- make the average isometric
  have : CompleteSpace S := FiniteDimensional.complete ℂ S
  let : CStarAlgebra (S →L[ℂ] S) := inferInstance
  let Jc : S →L[ℂ] K₀ := LinearMap.toContinuousLinearMap J₀
  let A : S →L[ℂ] S := (ContinuousLinearMap.adjoint Jc).comp Jc
  have hA : ∀ s t, ⟪A s, t⟫_ℂ = ⟪J₀ s, J₀ t⟫_ℂ := fun s t =>
    ContinuousLinearMap.adjoint_inner_left Jc t (Jc s)
  have hAsa : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro s t
    change ⟪A s, t⟫_ℂ = ⟪s, A t⟫_ℂ
    rw [hA, ← inner_conj_symm s (A t), hA, inner_conj_symm]
  have hspec : ∀ r ∈ spectrum ℝ A, 0 < r := by
    intro r hr
    by_contra hle
    push Not at hle
    have hu : IsUnit (algebraMap ℝ (S →L[ℂ] S) r - A) := by
      rw [ContinuousLinearMap.isUnit_iff_bijective]
      set L : S →L[ℂ] S := algebraMap ℝ (S →L[ℂ] S) r - A with hL
      have hLinj : Function.Injective L := by
        refine (injective_iff_map_eq_zero L).2 fun s hs => ?_
        by_contra hs0
        have h := congrArg (fun v => (⟪v, s⟫_ℂ).re) hs
        simp only [hL, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, inner_sub_left, ← Complex.coe_smul, inner_smul_left,
          Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hA, inner_zero_left,
          Complex.zero_re] at h
        have e1 : (⟪J₀ s, J₀ s⟫_ℂ).re = ‖J₀ s‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
        have e2 : (⟪s, s⟫_ℂ).re = ‖s‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
        rw [e1, e2] at h
        have hpos : 0 < ‖s‖ ^ 2 := by positivity
        have hG : (0 : ℝ) < Fintype.card G := by positivity
        nlinarith [hlow s]
      exact ⟨hLinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLinj⟩
    exact hr hu
  let f : ℝ → ℝ := fun r => (√r)⁻¹
  have hfc : ContinuousOn f (spectrum ℝ A) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun r hr => (Real.sqrt_pos.2 (hspec r hr)).ne'
  let R := cfc f A
  have hR : R * A * R = 1 := by
    have h : cfc (fun r => f r * r * f r) A = 1 := by
      refine (cfc_congr fun r hr => ?_).trans (cfc_const_one ℝ A)
      simp only [f]
      have := Real.sq_sqrt (hspec r hr).le
      have hne := (Real.sqrt_pos.2 (hspec r hr)).ne'
      field_simp
      linarith
    rwa [cfc_mul (fun r => f r * r) f A (hfc.mul continuousOn_id) hfc,
      cfc_mul f (fun r => r) A hfc continuousOn_id, cfc_id' ℝ A] at h
  have hRsa : IsSelfAdjoint R := cfc_predicate _ _
  have hcomm : ∀ L : S →L[ℂ] S, Commute A L → ∀ s, R (L s) = L (R s) := fun L hL s =>
    DFunLike.congr_fun (hL.cfc_real f).eq s
  refine ⟨J₀ ∘ₗ R.toLinearMap, fun s t => ?_, fun b hb s => ?_, fun g s => ?_, fun z hz s => ?_⟩
  all_goals simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
  · rw [← hA, ← ContinuousLinearMap.adjoint_inner_left R, ← ContinuousLinearMap.star_eq_adjoint,
      hRsa.star_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hR]
    rfl
  · let L : S →L[ℂ] S := LinearMap.toContinuousLinearMap
      (((ρ₁ b : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁).restrict fun s hs => hS b hb s hs)
    have hL : Commute A L := by
      refine ContinuousLinearMap.ext fun s => ext_inner_right ℂ fun t => ?_
      change ⟪A (L s), t⟫_ℂ = ⟪L (A s), t⟫_ℂ
      have hLs : J₀ (L s) = ρ₀ b (J₀ s) := hJb b hb s
      have hLt : ⟪L (A s), t⟫_ℂ =
          ⟪A s, (⟨ρ₁ (star b) t, hS _ (star_mem hb) t t.2⟩ : S)⟫_ℂ := by
        rw [Submodule.coe_inner, Submodule.coe_inner]
        change ⟪ρ₁ b (A s : K₁), (t : K₁)⟫_ℂ = ⟪(A s : K₁), ρ₁ (star b) t⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hA, hLs, hLt, hA, hJb _ (star_mem hb), map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    exact (congrArg J₀ (hcomm L hL s)).trans (hJb b hb _)
  · let L : S →L[ℂ] S := LinearMap.toContinuousLinearMap
      (((u₁ g : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁).restrict fun s hs => hSu g s hs)
    have hL : Commute A L := by
      refine ContinuousLinearMap.ext fun s => ext_inner_right ℂ fun t => ?_
      change ⟪A (L s), t⟫_ℂ = ⟪L (A s), t⟫_ℂ
      have hLs : J₀ (L s) = (u₀ g : K₀ →L[ℂ] K₀) (J₀ s) := hJu g s
      let t' : S := ⟨star (u₁ g : K₁ →L[ℂ] K₁) t, hSu' g t t.2⟩
      have hLt : ⟪L (A s), t⟫_ℂ = ⟪A s, t'⟫_ℂ := by
        rw [Submodule.coe_inner, Submodule.coe_inner]
        change ⟪(u₁ g : K₁ →L[ℂ] K₁) (A s : K₁), (t : K₁)⟫_ℂ =
          ⟪(A s : K₁), star (u₁ g : K₁ →L[ℂ] K₁) t⟫_ℂ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      have ht : J₀ t = (u₀ g : K₀ →L[ℂ] K₀) (J₀ t') := by
        rw [← hJu]
        congr 1
        exact Subtype.ext (IsCovariantPair.apply_star_apply (u := u₁) g (t : K₁)).symm
      rw [hA, hLs, hLt, hA, ht, ContinuousLinearMap.inner_map_map_of_mem_unitary (u₀ g).2]
    exact (congrArg J₀ (hcomm L hL s)).trans (hJu g _)
  · rw [hJ₀, inner_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    have := hTF _ (Submodule.mem_iSup_of_mem g ⟨z, hz, rfl⟩) (back g (R s))
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left] at this
    exact this

end CStarAlgebra
