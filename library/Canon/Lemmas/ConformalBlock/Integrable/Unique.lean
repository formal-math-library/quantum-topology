/-
The irreducible highest weight module of affine `sl_N` of a given weight and level is unique.
-/
import Canon.Lemmas.ConformalBlock.Integrable.SpecialLinear
import Canon.Lemmas.ConformalBlock.Integrable.Weights
import Canon.Lemmas.ConformalBlock.Sugawara.Loops
import Canon.Lemmas.ConformalBlock.Sugawara.SpecialLinear

/-!
# Uniqueness of irreducible highest weight modules of affine `sl_N`

Two irreducible modules with highest weight vectors of the same character are isomorphic by a map
taking one vector to the other, provided some operators on them separate the weight from the
lower ones.  For affine `sl_N` away from the critical level the energy of Sugawara and the
coroot `ρ^∨` give these operators.

## Main results

* `LieAlgebra.exists_linearEquiv_of_separated`: uniqueness from separating operators.
* `LieAlgebra.AffineLaurent.isSmoothModule_of_irreducible`: irreducible highest weight modules
  are smooth.
* `LieAlgebra.AffineLaurent.exists_linearEquiv_highestWeight_sl`: uniqueness for affine `sl_N`.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

section Separated

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  (ρ : L →ₗ⁅k⁆ Module.End k M) (ρ' : L →ₗ⁅k⁆ Module.End k M')

/-- Two irreducible modules with non-zero vectors `v`, `v'` on which the Lie algebra acts by the
same scalars modulo the span of `S` are isomorphic by a map taking `v` to `v'`, when there are
operators which have `v` and `v'` as eigenvectors of one eigenvalue and which every element of `S`
lowers by one and the same positive integer on both modules. -/
theorem exists_linearEquiv_of_separated {v : M} {v' : M'} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hirr : ∀ W : Submodule k M, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr' : ∀ W : Submodule k M', (∀ x, ∀ w ∈ W, ρ' x w ∈ W) → W = ⊥ ∨ W = ⊤)
    {S : Set L} (htop : ∀ x, ∃ a ∈ Submodule.span k S, ∃ c : k,
      ρ (x - a) v = c • v ∧ ρ' (x - a) v' = c • v')
    {D : Module.End k M} {D' : Module.End k M'} {d : k} (hD : D v = d • v) (hD' : D' v' = d • v')
    (hlow : ∀ a ∈ S, ∃ p : ℕ, (∀ w, D (ρ a w) = ρ a (D w) - ((p : k) + 1) • ρ a w) ∧
      ∀ w, D' (ρ' a w) = ρ' a (D' w) - ((p : k) + 1) • ρ' a w) :
    ∃ e : M ≃ₗ[k] M', (∀ x w, e (ρ x w) = ρ' x (e w)) ∧ e v = v' := by
  let R : L →ₗ[k] Module.End k (M × M') :=
    { toFun := fun x => (ρ x).prodMap (ρ' x)
      map_add' := fun x y => LinearMap.ext fun w => by simp
      map_smul' := fun c x => LinearMap.ext fun w => by simp }
  have hR : ∀ x (w : M × M'), R x w = (ρ x w.1, ρ' x w.2) := fun x w => rfl
  let E : Module.End k (M × M') := D.prodMap D'
  let v₀ : M × M' := (v, v')
  let T : Submodule k (M × M') := sInf {W | v₀ ∈ W ∧ ∀ a ∈ S, ∀ w ∈ W, R a w ∈ W}
  have hvT : v₀ ∈ T := Submodule.mem_sInf.2 fun W hW => hW.1
  have hST : ∀ a ∈ S, ∀ w ∈ T, R a w ∈ T := fun a ha w hw =>
    Submodule.mem_sInf.2 fun W hW => hW.2 a ha w (Submodule.mem_sInf.1 hw W hW)
  have hspanT : ∀ a ∈ Submodule.span k S, ∀ w ∈ T, R a w ∈ T := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => exact hST a ha
    | zero => exact fun w _ => by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add a b _ _ iha ihb =>
      exact fun w hw => by rw [map_add, LinearMap.add_apply]; exact add_mem (iha w hw) (ihb w hw)
    | smul c a _ iha =>
      exact fun w hw => by rw [map_smul, LinearMap.smul_apply]; exact T.smul_mem c (iha w hw)
  -- the smallest subspace stable under `S` is stable under everything
  have hinv : ∀ x, ∀ w ∈ T, R x w ∈ T := by
    suffices hle : T ≤ T ⊓ ⨅ x, T.comap (R x) from
      fun x w hw => (Submodule.mem_iInf _).1 (hle hw).2 x
    refine sInf_le ⟨⟨hvT, (Submodule.mem_iInf _).2 fun x => ?_⟩,
      fun a ha w hw => ⟨hST a ha w hw.1, (Submodule.mem_iInf _).2 fun x => ?_⟩⟩
    · obtain ⟨a, ha, c, hc, hc'⟩ := htop x
      have h : R x v₀ = R a v₀ + c • v₀ := by
        have hxa : R (x - a) v₀ = c • v₀ := Prod.ext hc hc'
        rw [map_sub, LinearMap.sub_apply, sub_eq_iff_eq_add'] at hxa
        exact hxa
      rw [Submodule.mem_comap, h]
      exact add_mem (hspanT a ha v₀ hvT) (T.smul_mem c hvT)
    · have hwx : ∀ y, R y w ∈ T := fun y => (Submodule.mem_iInf _).1 hw.2 y
      have h : R x (R a w) = R a (R x w) + R ⁅x, a⁆ w := by simp [hR]
      rw [Submodule.mem_comap, h]
      exact add_mem (hST a ha _ (hwx x)) (hwx _)
  -- it lies in the eigenvector plus the lower eigenspaces
  let Low := ⨆ j : ℕ, E.eigenspace (d - ((j : k) + 1))
  have hlowStable : ∀ a ∈ S, ∀ (μ : k) (w : M × M'), w ∈ E.eigenspace μ →
      ∃ p : ℕ, R a w ∈ E.eigenspace (μ - ((p : k) + 1)) := fun a ha μ w hw => by
    obtain ⟨p, hp, hp'⟩ := hlow a ha
    rw [Module.End.mem_eigenspace_iff] at hw
    refine ⟨p, Module.End.mem_eigenspace_iff.2 ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    simp only [E, LinearMap.prodMap_apply, hR, Prod.smul_mk] at h1 h2 ⊢
    rw [hp, hp', h1, h2]
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, sub_smul]
  have hv₀ : v₀ ∈ E.eigenspace d := Module.End.mem_eigenspace_iff.2 (by simp [E, v₀, hD, hD'])
  have hTle : T ≤ Submodule.span k {v₀} ⊔ Low := by
    refine sInf_le ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self _),
      fun a ha w hw => Submodule.mem_sup_right ?_⟩
    suffices Submodule.span k {v₀} ⊔ Low ≤ Low.comap (R a) from this hw
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) (iSup_le fun j w hw => ?_)
    · obtain ⟨p, hp⟩ := hlowStable a ha d v₀ hv₀
      exact Submodule.mem_iSup_of_mem p hp
    · obtain ⟨p, hp⟩ := hlowStable a ha _ w hw
      refine Submodule.mem_iSup_of_mem (j + p + 1) ?_
      rwa [show d - (((j + p + 1 : ℕ) : k) + 1) = d - ((j : k) + 1) - ((p : k) + 1) by
        push_cast; ring]
  have hdisj : Disjoint (E.eigenspace d) Low :=
    (E.eigenspaces_iSupIndep d).mono_right (iSup_le fun j =>
      le_iSup₂_of_le (d - ((j : k) + 1)) (fun h => by
        have h' : ((j : k) + 1) = 0 := by linear_combination -h
        exact Nat.cast_add_one_ne_zero j h') le_rfl)
  -- so it meets each factor in a proper invariant subspace
  have hsep : ∀ u ∈ E.eigenspace d, u ∈ T → ∃ c : k, u = c • v₀ := fun u hu huT => by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hTle huT)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨c, ?_⟩
    have hz0 : z = 0 := Submodule.disjoint_def.1 hdisj z
      (by rw [show z = u - c • v₀ by rw [← hyz]; abel]
          exact sub_mem hu (Submodule.smul_mem _ c hv₀)) hz
    rw [← hyz, hz0, add_zero]
  have hfst : ∀ w : M', (0, w) ∈ T → w = 0 := fun w hw => by
    refine ((hirr' (T.comap (LinearMap.inr k M M')) fun x u hu => ?_).resolve_right fun h => ?_).le
      (show w ∈ T.comap (LinearMap.inr k M M') from hw)
    · simpa [hR] using hinv x _ hu
    · obtain ⟨c, hc⟩ := hsep (0, v') (Module.End.mem_eigenspace_iff.2 (by simp [E, hD']))
        (h.ge (Submodule.mem_top (x := v')))
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc
      have hc0 : c = 0 := by simpa [v₀, hv] using h1.symm
      exact hv' (by simpa [v₀, hc0] using h2)
  have hsnd : ∀ w : M, (w, 0) ∈ T → w = 0 := fun w hw => by
    refine ((hirr (T.comap (LinearMap.inl k M M')) fun x u hu => ?_).resolve_right fun h => ?_).le
      (show w ∈ T.comap (LinearMap.inl k M M') from hw)
    · simpa [hR] using hinv x _ hu
    · obtain ⟨c, hc⟩ := hsep (v, 0) (Module.End.mem_eigenspace_iff.2 (by simp [E, hD]))
        (h.ge (Submodule.mem_top (x := v)))
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc
      have hc0 : c = 0 := by simpa [v₀, hv'] using h2.symm
      exact hv (by simpa [v₀, hc0] using h1)
  let π := (LinearMap.fst k M M').comp T.subtype
  let π' := (LinearMap.snd k M M').comp T.subtype
  have hπ : Function.Bijective π := by
    refine ⟨(injective_iff_map_eq_zero π).2 ?_,
      LinearMap.range_eq_top.1 ((hirr _ ?_).resolve_left fun h => hv ?_)⟩
    · rintro ⟨⟨w, w'⟩, hw⟩ h
      obtain rfl : w = 0 := h
      exact Subtype.ext (Prod.ext rfl (hfst w' hw))
    · rintro x _ ⟨w, rfl⟩
      exact ⟨⟨_, hinv x _ w.2⟩, rfl⟩
    · exact (Submodule.mem_bot k).1 (h ▸ ⟨⟨v₀, hvT⟩, rfl⟩)
  have hπ' : Function.Bijective π' := by
    refine ⟨(injective_iff_map_eq_zero π').2 ?_,
      LinearMap.range_eq_top.1 ((hirr' _ ?_).resolve_left fun h => hv' ?_)⟩
    · rintro ⟨⟨w, w'⟩, hw⟩ h
      obtain rfl : w' = 0 := h
      exact Subtype.ext (Prod.ext (hsnd w hw) rfl)
    · rintro x _ ⟨w, rfl⟩
      exact ⟨⟨_, hinv x _ w.2⟩, rfl⟩
    · exact (Submodule.mem_bot k).1 (h ▸ ⟨⟨v₀, hvT⟩, rfl⟩)
  let f := LinearEquiv.ofBijective π hπ
  let f' := LinearEquiv.ofBijective π' hπ'
  refine ⟨f.symm.trans f', fun x w => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := f.surjective w
    rw [show ρ x (f u) = f ⟨R x u.1, hinv x _ u.2⟩ from rfl, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  · rw [show v = f ⟨v₀, hvT⟩ from rfl, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl

end Separated

namespace AffineLaurent

open SpecialLinear LaurentSeries

section Smooth

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : LevelModule hκ hκs ℓ M)

/-- An irreducible module with a non-zero vector killed by the positive loops is smooth. -/
theorem isSmoothModule_of_irreducible {v : M} (hv : v ≠ 0)
    (hpos : ∀ (f : LaurentSeries ℂ) (x : g), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hirr : ∀ W : Submodule ℂ M, (∀ u, ∀ w ∈ W, ρ.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤) :
    IsSmoothModule ρ :=
  isSmoothModule_of_cyclic hpos fun W hW hst =>
    (hirr W hst).resolve_left fun h => hv ((Submodule.mem_bot ℂ).1 (h ▸ hW))

end Smooth

section Grading

variable {N : ℕ} [NeZero N]

/-- The traceless part of `- ∑ i • E i i`, which has eigenvalue `j - i` on `E i j`. -/
def weightCoroot (N : ℕ) [NeZero N] : sl (Fin N) ℂ :=
  slProjection (Matrix.diagonal fun i : Fin N => -((i : ℕ) : ℂ))

/-- A matrix supported in the degree `p` is an eigenvector of the coroot. -/
theorem weightCoroot_lie {X : sl (Fin N) ℂ} {p : ℤ}
    (hX : ∀ i j : Fin N, (j : ℤ) - i ≠ p → X.1 i j = 0) :
    ⁅weightCoroot N, X⁆ = (p : ℂ) • X := by
  ext i j
  simp only [weightCoroot, slProjection, LinearMap.coe_mk, AddHom.coe_mk,
    LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, SetLike.val_smul, smul_eq_mul]
  by_cases h : (j : ℤ) - i = p
  · rw [← h]; push_cast; ring
  · rw [hX i j h]; ring

/-- The coroot is diagonal. -/
theorem weightCoroot_mem_diagonalPart : weightCoroot N ∈ diagonalPart N := fun i j h => by
  simp [weightCoroot, slProjection, h]

variable {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)} {hκ : κ.lieInvariant (sl (Fin N) ℂ)}
  {hκs : κ.IsSymm}

variable (hκ hκs) in
/-- The loops of the monomials of negative degree, `t` being of degree `N`. -/
def negativeLoops : Set (AffineLaurent κ hκ hκs) :=
  {u | ∃ (m p : ℤ) (X : sl (Fin N) ℂ), (∀ i j : Fin N, (j : ℤ) - i ≠ p → X.1 i j = 0) ∧
    p + N * m < 0 ∧ u = loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)}

/-- The loops in negative powers of `t` and the lower triangular matrices are spanned by those of
negative degree. -/
theorem part_le_span_negativeLoops :
    part (hκ := hκ) (hκs := hκs) (lowerPart N) (Set.Iio 0) ≤
      Submodule.span ℂ (negativeLoops hκ hκs) := by
  have hsingle : ∀ (m : ℤ) (p : {p : Fin N × Fin N // p.1 ≠ p.2}), m < 0 ∨ m = 0 ∧ p.1.2 < p.1.1 →
      loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ single p.1.1 p.1.2 p.2 (1 : ℂ)) ∈
        negativeLoops hκ hκs := fun m p hm => by
    refine ⟨m, (p.1.2 : ℤ) - p.1.1, _, fun i j hij => ?_, ?_, rfl⟩
    · rw [val_single, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
    · have := p.1.2.isLt
      rcases hm with hm | ⟨rfl, hm⟩
      · have : (N : ℤ) * m ≤ -(N : ℤ) := by nlinarith
        omega
      · have := Fin.lt_def.1 hm
        simp only [mul_zero, add_zero]
        omega
  refine Submodule.span_le.2 ?_
  rintro _ (⟨f, x, hf, rfl⟩ | ⟨x, hx, rfl⟩)
  · have hmono : ∀ m, m < 0 →
        loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ x) ∈ Submodule.span ℂ (negativeLoops hκ hκs) := by
      intro m hm
      refine mem_of_single_mem (W := (Submodule.span ℂ (negativeLoops hκ hκs)).comap
        ((loop hκ hκs).comp (TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin N) ℂ)
          (HahnSeries.single m (1 : ℂ))))) (X := x)
        (Submodule.subset_span ⟨m, 0, diagonalOf x, fun i j hij => ?_, ?_, rfl⟩)
        fun i j hij _ => Submodule.subset_span (hsingle m ⟨(i, j), hij⟩ (Or.inl hm))
      · exact diagonalOf_mem_diagonalPart x i j fun h => hij (by rw [h, sub_self])
      · have : 0 < (N : ℤ) := by exact_mod_cast NeZero.pos N
        nlinarith
    rw [show f = ∑ k ∈ Finset.Ico f.order 0, f.coeff k • HahnSeries.single k (1 : ℂ) from ?_]
    · simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul]
      exact sum_mem fun k hk => Submodule.smul_mem _ _ (hmono k (Finset.mem_Ico.1 hk).2)
    refine HahnSeries.ext (funext fun n => ?_)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Ico]
    split
    · rfl
    · next h =>
      by_contra hne
      exact h ⟨HahnSeries.order_le_of_coeff_ne_zero hne, hf n hne⟩
  · refine mem_of_single_mem (W := (Submodule.span ℂ (negativeLoops hκ hκs)).comap
      ((loop hκ hκs).comp (TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin N) ℂ) 1))) (X := x)
      ?_ fun i j hij h => ?_
    · rw [show diagonalOf x = 0 from Subtype.ext (Matrix.ext fun i j => by
        rcases eq_or_ne i j with rfl | h
        · simp [diagonalOf, hx i i le_rfl]
        · simp [diagonalOf, h])]
      exact zero_mem _
    · have hgt : j < i := not_le.1 fun hle => h (hx i j hle)
      refine Submodule.subset_span ?_
      rw [LinearMap.comp_apply, TensorProduct.mk_apply, ← HahnSeries.single_zero_one]
      exact hsingle 0 ⟨(i, j), hij⟩ (Or.inr ⟨rfl, hgt⟩)

end Grading

section Energy

variable {N : ℕ} [NeZero N] {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The value of `ρ^∨ - N L 0` on a highest weight vector of weight `lam`. -/
def weightDegree (ℓ : ℂ) (lam : sl (Fin N) ℂ → ℂ) : ℂ :=
  lam (weightCoroot N) - N * ((2 * (ℓ + N))⁻¹ *
    ∑ i, (lam (slProjection (Matrix.single i i 1)) ^ 2 + ∑ j ∈ Finset.univ.filter (i < ·),
      (lam (slProjection (Matrix.single i i 1)) - lam (slProjection (Matrix.single j j 1)))))

/-- **The grading operator.**  On an irreducible highest weight module away from the critical
level the operator `ρ^∨ - N L 0` has the highest weight vector as an eigenvector and lowers the
monomials of negative degree by that degree. -/
theorem exists_gradingOperator (ρ : LevelModule hκ hκs ℓ M)
    (htr : ∀ X Y : sl (Fin N) ℂ, κ X Y = (X.1 * Y.1).trace) (hℓ : ℓ + N ≠ 0) {v : M} (hv : v ≠ 0)
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hupper : ∀ (i j : Fin N) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (lam : sl (Fin N) ℂ → ℂ)
    (hH : ∀ x ∈ diagonalPart N, ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = lam x • v)
    (hirr : ∀ W : Submodule ℂ M, (∀ u, ∀ w ∈ W, ρ.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ D : Module.End ℂ M, D v = weightDegree ℓ lam • v ∧
      ∀ (m p : ℤ) (X : sl (Fin N) ℂ), (∀ i j : Fin N, (j : ℤ) - i ≠ p → X.1 i j = 0) → ∀ w,
        D (ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w) =
          ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) (D w) +
            ((p + N * m : ℤ) : ℂ) • ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w := by
  obtain rfl : κ = (sl (Fin N) ℂ).matrixTraceForm :=
    LinearMap.ext fun X => LinearMap.ext fun Y =>
      (htr X Y).trans (LieSubalgebra.matrixTraceForm_apply ..).symm
  have hρ := isSmoothModule_of_irreducible ρ hv hpos hirr
  let b := Module.Free.chooseBasis ℂ (sl (Fin N) ℂ)
  classical
  set J := currents ρ hρ
  set L := J.sugawara traceForm_nondegenerate b hκs (N : ℂ) 0
  refine ⟨ρ.toLieHom (loop hκ hκs (1 ⊗ₜ weightCoroot N)) - (N : ℂ) • L, ?_, fun m p X hX w => ?_⟩
  · have hpos' : ∀ k, 0 < k → ∀ x, J.mode k x v = 0 := fun k hk x =>
      hpos _ x fun j hj => HahnSeries.coeff_single_of_ne (by omega)
    have hcas := sum_apply_highestWeight (J.mode 0) (fun x y => by simpa using J.commutator 0 0 x y)
      (v := v) (l := fun i => lam (slProjection (Matrix.single i i 1)))
      (fun i j hij => by
        have h : slProjection (Matrix.single i j (1 : ℂ)) = single i j hij.ne (1 : ℂ) :=
          Subtype.ext (by simp [slProjection, Matrix.trace_single_eq_of_ne _ _ _ hij.ne])
        change ρ.toLieHom (loop hκ hκs (HahnSeries.single (0 : ℤ) (1 : ℂ) ⊗ₜ _)) v = 0
        rw [h, HahnSeries.single_zero_one]
        exact hupper i j hij.ne hij)
      (fun i => by
        change ρ.toLieHom (loop hκ hκs (HahnSeries.single (0 : ℤ) (1 : ℂ) ⊗ₜ _)) v = _
        rw [HahnSeries.single_zero_one]
        exact hH _ fun a c hac => by simp [slProjection, Matrix.single_apply, hac]; grind) b
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hH _ weightCoroot_mem_diagonalPart,
      J.sugawara_zero_apply traceForm_nondegenerate b hκs hpos', hcas, smul_smul, smul_smul,
      ← sub_smul, weightDegree, mul_assoc]
  · have h1 := rep_lie_apply ρ.toLieHom (loop hκ hκs (1 ⊗ₜ weightCoroot N))
      (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w
    rw [loop_one_lie_loop, weightCoroot_lie hX, TensorProduct.tmul_smul, map_smul, map_smul,
      LinearMap.smul_apply, eq_sub_iff_add_eq] at h1
    have h2 := LinearMap.congr_fun (J.sugawara_commutator traceForm_nondegenerate b hκs hκ
      (sum_lie_lie_dualBasis_trace b) hℓ 0 m X) w
    rw [zero_add, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.smul_apply, sub_eq_iff_eq_add] at h2
    change L (ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w) = _ at h2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h2, ← h1]
    change _ + _ - (N : ℂ) • (_ • ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w +
      ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) (L w)) = _
    push_cast
    module

end Energy

section Common

variable {N : ℕ} [NeZero N] {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {M' : Type*} [AddCommGroup M'] [Module ℂ M']
  (ρ : LevelModule hκ hκs ℓ M) (ρ' : LevelModule hκ hκs ℓ M')

/-- Every element acts on two highest weight vectors of one weight by one scalar, up to the span
of the monomials of negative degree. -/
theorem exists_sub_apply_eq_smul {v : M} {v' : M'}
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hpos' : ∀ (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ'.toLieHom (loop hκ hκs (f ⊗ₜ x)) v' = 0)
    (hupper : ∀ (i j : Fin N) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (hupper' : ∀ (i j : Fin N) (h : i ≠ j), i < j →
      ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v' = 0)
    (lam : sl (Fin N) ℂ → ℂ)
    (hH : ∀ x ∈ diagonalPart N, ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = lam x • v ∧
      ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v' = lam x • v')
    (u : AffineLaurent κ hκ hκs) :
    ∃ a ∈ Submodule.span ℂ (negativeLoops hκ hκs), ∃ c : ℂ,
      ρ.toLieHom (u - a) v = c • v ∧ ρ'.toLieHom (u - a) v' = c • v' := by
  let C : Submodule ℂ (AffineLaurent κ hκ hκs) :=
    { carrier := {u | ∃ c : ℂ, ρ.toLieHom u v = c • v ∧ ρ'.toLieHom u v' = c • v'}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := fun {x y} ⟨c, hc, hc'⟩ ⟨e, he, he'⟩ =>
        ⟨c + e, by simp [hc, he, add_smul], by simp [hc', he', add_smul]⟩
      smul_mem' := fun r x ⟨c, hc, hc'⟩ =>
        ⟨r * c, by simp [hc, smul_smul], by simp [hc', smul_smul]⟩ }
  let const := (loop hκ hκs).comp (TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin N) ℂ) 1)
  have hdiag : diagonalPart N ≤ C.comap const := fun x hx => ⟨lam x, hH x hx⟩
  have hmf : matrixFiltration N (-1) ≤ C.comap const := fun x hx =>
    mem_of_single_mem (hdiag (diagonalOf_mem_diagonalPart x)) fun i j hij h => by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨0, (hupper i j hij hlt).trans (zero_smul ℂ v).symm,
          (hupper' i j hij hlt).trans (zero_smul ℂ v').symm⟩
      · exact absurd (hx i j (by have := Fin.lt_def.1 hgt; omega)) h
  have htop := part_sup_constPart_sup_part (hκ := hκ) (hκs := hκs) (nm := lowerPart N)
    (hh := diagonalPart N) (G := matrixFiltration N) lowerPart_sup_diagonalPart_sup_eq_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := u)))
  refine ⟨x, part_le_span_negativeLoops hx, ?_⟩
  rw [add_sub_cancel_left]
  refine (?_ : constPart (diagonalPart N) ⊔ part (matrixFiltration N (-1)) (Set.Ioi 0) ≤ C) hy
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨ℓ, by simp [ρ.map_center], by simp [ρ'.map_center]⟩
    · exact hdiag hx
  · rintro _ (⟨f, x, hf, rfl⟩ | ⟨x, hx, rfl⟩)
    · have h0 : ∀ k ≤ 0, f.coeff k = 0 := fun k hk =>
        not_ne_iff.1 fun h => absurd (Set.mem_Ioi.1 (hf k h)) (not_lt.2 hk)
      exact ⟨0, (hpos f x h0).trans (zero_smul ℂ v).symm,
        (hpos' f x h0).trans (zero_smul ℂ v').symm⟩
    · exact hmf hx

omit [NeZero N] in
/-- A grading operator lowers the monomials of negative degree by that degree. -/
theorem exists_negativeLoops_lower {D : Module.End ℂ M} {D' : Module.End ℂ M'}
    (hD : ∀ (m p : ℤ) (X : sl (Fin N) ℂ), (∀ i j : Fin N, (j : ℤ) - i ≠ p → X.1 i j = 0) → ∀ w,
      D (ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w) =
        ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) (D w) +
          ((p + N * m : ℤ) : ℂ) • ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w)
    (hD' : ∀ (m p : ℤ) (X : sl (Fin N) ℂ), (∀ i j : Fin N, (j : ℤ) - i ≠ p → X.1 i j = 0) → ∀ w,
      D' (ρ'.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w) =
        ρ'.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) (D' w) +
          ((p + N * m : ℤ) : ℂ) • ρ'.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ X)) w)
    {a : AffineLaurent κ hκ hκs} (ha : a ∈ negativeLoops hκ hκs) :
    ∃ q : ℕ, (∀ w, D (ρ.toLieHom a w) = ρ.toLieHom a (D w) - ((q : ℂ) + 1) • ρ.toLieHom a w) ∧
      ∀ w, D' (ρ'.toLieHom a w) = ρ'.toLieHom a (D' w) - ((q : ℂ) + 1) • ρ'.toLieHom a w := by
  obtain ⟨m, p, X, hX, hneg, rfl⟩ := ha
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p + (N : ℤ) * m = -((q : ℤ) + 1) :=
    ⟨(-(p + (N : ℤ) * m) - 1).toNat, by omega⟩
  have hq' : ((p + (N : ℤ) * m : ℤ) : ℂ) = -((q : ℂ) + 1) := by rw [hq]; push_cast; rfl
  refine ⟨q, fun w => ?_, fun w => ?_⟩
  · rw [hD m p X hX w, hq', neg_smul, sub_eq_add_neg]
  · rw [hD' m p X hX w, hq', neg_smul, sub_eq_add_neg]

end Common

/-- **The irreducible highest weight module is unique.**  Away from the critical level two
irreducible modules with non-zero vectors killed by the positive loops and the upper triangular
matrices, on which the simple coroots take the same values, are isomorphic by a map taking one
vector to the other. -/
theorem exists_linearEquiv_highestWeight_sl {n : ℕ}
    {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
    {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    (ρ : LevelModule hκ hκs ℓ M) (ρ' : LevelModule hκ hκs ℓ M')
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hℓ : ℓ + (n + 2 : ℕ) ≠ 0)
    (a : Fin (n + 1) → ℂ) {v : M} {v' : M'} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hpos' : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ'.toLieHom (loop hκ hκs (f ⊗ₜ x)) v' = 0)
    (hupper : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (hupper' : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v' = 0)
    (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = a i • v)
    (hwt' : ∀ i : Fin (n + 1), ρ'.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v' = a i • v')
    (hirr : ∀ W : Submodule ℂ M, (∀ u, ∀ w ∈ W, ρ.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr' : ∀ W : Submodule ℂ M', (∀ u, ∀ w ∈ W, ρ'.toLieHom u w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ e : M ≃ₗ[ℂ] M', (∀ u w, e (ρ.toLieHom u w) = ρ'.toLieHom u (e w)) ∧ e v = v' := by
  let C : Submodule ℂ (AffineLaurent κ hκ hκs) :=
    { carrier := {u | ∃ c : ℂ, ρ.toLieHom u v = c • v ∧ ρ'.toLieHom u v' = c • v'}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := fun {x y} ⟨c, hc, hc'⟩ ⟨e, he, he'⟩ =>
        ⟨c + e, by simp [hc, he, add_smul], by simp [hc', he', add_smul]⟩
      smul_mem' := fun r x ⟨c, hc, hc'⟩ =>
        ⟨r * c, by simp [hc, smul_smul], by simp [hc', smul_smul]⟩ }
  let const := (loop hκ hκs).comp
    (TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin (n + 2)) ℂ) 1)
  have hdiag : diagonalPart (n + 2) ≤ C.comap const :=
    diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨a i, hwt i, hwt' i⟩))
  have hex : ∀ x, ∃ c : ℂ, x ∈ diagonalPart (n + 2) →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = c • v ∧
        ρ'.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v' = c • v' := fun x => by
    by_cases hx : x ∈ diagonalPart (n + 2)
    · obtain ⟨c, hc⟩ := hdiag hx
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose lam hlam using hex
  obtain ⟨D, hD, hDlow⟩ := exists_gradingOperator ρ htr hℓ hv hpos hupper lam
    (fun x hx => (hlam x hx).1) hirr
  obtain ⟨D', hD', hDlow'⟩ := exists_gradingOperator ρ' htr hℓ hv' hpos' hupper' lam
    (fun x hx => (hlam x hx).2) hirr'
  exact exists_linearEquiv_of_separated ρ.toLieHom ρ'.toLieHom hv hv' hirr hirr'
    (S := negativeLoops hκ hκs)
    (exists_sub_apply_eq_smul ρ ρ' hpos hpos' hupper hupper' lam hlam) hD hD'
    fun _ ha => exists_negativeLoops_lower ρ ρ' hDlow hDlow' ha

end AffineLaurent

end LieAlgebra
