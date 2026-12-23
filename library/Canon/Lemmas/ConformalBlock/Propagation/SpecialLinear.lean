/-
Propagation of vacua and one point in genus zero for affine `sl_N`.
-/
import Canon.Lemmas.ConformalBlock.GenusZero.OnePoint
import Canon.Lemmas.ConformalBlock.Integrable.VacuumUniversal

/-!
# Propagation of vacua for affine `sl_N`

For integrable highest weight modules of affine `sl_N` the hypotheses of the propagation of vacua
and of the computation at one point of a surface without holomorphic forms hold: a highest weight
vector killed by the loops without poles makes its module the vacuum module.

## Main results

* `CFT.exists_conformalBlocks_equiv_forgetNone_sl`: propagation of vacua.
* `CFT.exists_conformalBlocks_equiv_of_unique_sl`: one point, trivial weight.
* `CFT.conformalBlocks_eq_bot_of_unique_sl`: one point, non-trivial weight.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open LaurentSeries

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A commuting summand which kills a vector drops out of the powers applied to it. -/
theorem add_pow_apply_of_apply_eq_zero {A B : Module.End ℂ M} (h : Commute A B) {w : M}
    (hA : A w = 0) (j : ℕ) : ((A + B) ^ j) w = (B ^ j) w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih, LinearMap.add_apply,
      ← Module.End.mul_apply A, (h.pow_right j).eq, Module.End.mul_apply, hA, map_zero, zero_add]
    rfl

/-- Every loop of an isotropic element is locally nilpotent when its monomial loops are and the
module is smooth. -/
theorem exists_pow_loop_apply_eq_zero (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ) {x : g}
    (hx : κ x x = 0) (hnil : ∀ (m : ℤ) (w : M),
      ∃ k, (ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ x)) ^ k) w = 0)
    (f : LaurentSeries ℂ) (w : M) :
    ∃ k, (ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) ^ k) w = 0 := by
  have hcomm : ∀ f h : LaurentSeries ℂ, ⁅loop hκ hκs (f ⊗ₜ x), loop hκ hκs (h ⊗ₜ x)⁆ = 0 :=
    fun f h => by
      rw [loop_lie_loop, lie_self, TensorProduct.tmul_zero, map_zero, zero_add, hx, mul_zero,
        zero_smul]
  have hsum : ∀ (s : Finset ℤ) (c : ℤ → ℂ) (w : M), ∃ k, (ρ.toLieHom
      (loop hκ hκs ((∑ j ∈ s, c j • HahnSeries.single j (1 : ℂ)) ⊗ₜ x)) ^ k) w = 0 := by
    intro s c
    induction s using Finset.induction_on with
    | empty => exact fun w => ⟨1, by simp⟩
    | @insert j s hj ih =>
      intro w
      rw [Finset.sum_insert hj, TensorProduct.add_tmul, map_add]
      refine exists_pow_apply_eq_zero_add ρ.toLieHom (hcomm _ _) ?_ ih w
      rw [← TensorProduct.smul_tmul', map_smul]
      exact exists_pow_apply_eq_zero_smul ρ.toLieHom _ (hnil j)
  obtain ⟨N, hN⟩ := hρ w
  set s := ∑ j ∈ Finset.Icc f.order N, f.coeff j • HahnSeries.single j (1 : ℂ)
  have hs : ∀ j, s.coeff j = if j ∈ Finset.Icc f.order N then f.coeff j else 0 := fun j => by
    simp [s, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  have htail : ρ.toLieHom (loop hκ hκs ((f - s) ⊗ₜ x)) w = 0 := hN _ x fun j hj => by
    rw [HahnSeries.coeff_sub, hs]
    split_ifs with hmem
    · exact sub_self _
    · rw [sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by simp only [Finset.mem_Icc] at hmem; omega)
  obtain ⟨k, hk⟩ := hsum (Finset.Icc f.order N) (fun j => f.coeff j) w
  refine ⟨k, ?_⟩
  have hcm : Commute (ρ.toLieHom (loop hκ hκs ((f - s) ⊗ₜ x)))
      (ρ.toLieHom (loop hκ hκs (s ⊗ₜ x))) := by
    have h := ρ.toLieHom.map_lie (loop hκ hκs ((f - s) ⊗ₜ x)) (loop hκ hκs (s ⊗ₜ x))
    rw [hcomm, map_zero, LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at h
    exact h
  have hsplit : ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) =
      ρ.toLieHom (loop hκ hκs ((f - s) ⊗ₜ x)) + ρ.toLieHom (loop hκ hκs (s ⊗ₜ x)) := by
    rw [TensorProduct.sub_tmul, map_sub, map_sub]
    exact (sub_add_cancel _ _).symm
  rw [hsplit, add_pow_apply_of_apply_eq_zero hcm htail, hk]

/-- The highest root matrix of `sl_N` is isotropic. -/
theorem trace_highestRoot_mul_self {n : ℕ} :
    ((SpecialLinear.single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)).1 *
      (SpecialLinear.single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)).1).trace
      = 0 := by
  rw [SpecialLinear.val_single, Matrix.single_mul_single_of_ne (h := Fin.last_pos.ne'),
    Matrix.trace_zero]

end LieAlgebra.AffineLaurent

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Propagation

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subspace stable under all loops of a smooth cyclic module is everything once it contains
the generator. -/
theorem eq_top_of_op_mem {M : Type*} [AddCommGroup M] [Module ℂ M] {ℓ : ℂ}
    (ρ : LevelModule hκ hκs ℓ M) {v : M}
    (hgen : ∀ S : Submodule ℂ M, v ∈ S → (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊤)
    (S : Submodule ℂ M) (hv : v ∈ S) (hS : ∀ f x, ∀ m ∈ S, op ρ f x m ∈ S) : S = ⊤ :=
  hgen S hv fun u _ hw => apply_mem_of_loop_apply_mem ρ hS u hw

section Propagation

variable {H : Option ι → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]

/-- **Propagation of vacua for affine `sl_N`.**  If a vector killed by the loops without poles
generates the module at `none`, evaluation at it identifies the blocks of integrable highest
weight modules at all points with those at the others. -/
theorem exists_conformalBlocks_equiv_forgetNone_sl [Nonempty ι] (P : InsertionData X (Option ι))
    (ρ : ∀ j, LevelModule hκ hκs (K : ℂ) (H j))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) (v : ∀ j, H j)
    (hpos : ∀ j (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      (ρ j).toLieHom (loop hκ hκs (f ⊗ₜ x)) (v j) = 0)
    (hupper : ∀ j (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      (ρ j).toLieHom (loop hκ hκs (1 ⊗ₜ single a b h (1 : ℂ))) (v j) = 0)
    (hweight : ∀ j (a : Fin (n + 1)), ∃ c : ℂ, (ρ j).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle a.castSucc a.succ (1 : ℂ))) (v j) = c • v j)
    (hgen : ∀ j (S : Submodule ℂ (H j)), v j ∈ S →
      (∀ u, ∀ w ∈ S, (ρ j).toLieHom u w ∈ S) → S = ⊤)
    (hnil : ∀ j (a b : Fin (n + 2)) (h : a ≠ b) (m : ℤ) (w : H j),
      ∃ k, ((ρ j).toLieHom (rootLoop hκ hκs a b h m) ^ k) w = 0)
    (hv₀ : v none ≠ 0) (hvac : ∀ f, VanishesBelow 0 f → ∀ x, op (ρ none) f x (v none) = 0) :
    ∃ e : conformalBlocks P ρ ≃ₗ[ℂ] conformalBlocks P.forgetNone (fun i => ρ (some i)),
      ∀ ψ t, (e ψ).1 t = ψ.1 (insertNone (v none) t) := by
  set E := single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)
  have hEE : κ E E = 0 := (htr _ _).trans trace_highestRoot_mul_self
  have hEF : κ E (single (Fin.last (n + 1)) 0 Fin.last_pos.ne' (1 : ℂ)) ≠ 0 := by
    rw [form_single_symm htr Fin.last_pos.ne]; exact one_ne_zero
  have hV : ∀ i : ι, ∃ V : Submodule ℂ (H (some i)), V.FG ∧ v (some i) ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ w ∈ V,
        op (ρ (some i)) c x w ∈ V := fun i =>
    exists_fg_stable_sl (ρ (some i)) (hpos _) (hupper _) (hweight _) (hnil _)
  choose V hfg hvV hstab using hV
  refine exists_conformalBlocks_equiv_forgetNone P (highestRoot_lie_lie htr) hEE hEF
    (fun i => exists_pow_loop_apply_eq_zero _ (isSmoothModule_of_cyclic (hpos _) (hgen _)) hEE
      fun m => hnil _ _ _ _ m) hfg hstab
    (fun i S hS hop => eq_top_of_op_mem _ (hgen _) S (hS (hvV i)) hop)
    span_single_union_mixedMatrix_eq_top (fun i x hx k w => ?_) hvac
    (eq_top_of_op_mem _ (hgen none))
    fun _ _ _ π _ hw hs => exists_hom_of_vacuum htr hv₀ hvac (hgen none) (hnil none) π hw hs
  rcases hx with ⟨a, c, h, rfl⟩ | ⟨a, c, h, rfl⟩
  · exact hnil _ a c h _ w
  · exact exists_pow_mixedMatrix_apply_eq_zero (ρ (some i)) htr (hnil _) a c h _ w

end Propagation

section OnePoint

variable [Unique ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (hX : RiemannSurface.holomorphicOneForms X = ⊥) (P : InsertionData X ι)
  {v : H default}

include hX in
/-- **One point in genus zero, trivial weight.**  Evaluation at the vacuum vector identifies the
blocks of the integrable vacuum module with `ℂ`. -/
theorem exists_conformalBlocks_equiv_of_unique_sl (ρ : ∀ i, LevelModule hκ hκs (K : ℂ) (H i))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) (hv₀ : v ≠ 0)
    (hvac : ∀ f, VanishesBelow 0 f → ∀ x, op (ρ default) f x v = 0)
    (hgen : ∀ S : Submodule ℂ (H default), v ∈ S →
      (∀ u, ∀ w ∈ S, (ρ default).toLieHom u w ∈ S) → S = ⊤)
    (hnil : ∀ (a b : Fin (n + 2)) (h : a ≠ b) (m : ℤ) (w : H default),
      ∃ k, ((ρ default).toLieHom (rootLoop hκ hκs a b h m) ^ k) w = 0) :
    ∃ e : conformalBlocks P ρ ≃ₗ[ℂ] ℂ,
      ∀ ψ, e ψ = ψ.1 (PiTensorProduct.tprod ℂ (uniqueElim v)) :=
  exists_conformalBlocks_equiv_of_unique hX P (highestRoot_lie_lie htr)
    ((htr _ _).trans trace_highestRoot_mul_self) hvac (eq_top_of_op_mem _ hgen)
    fun _ _ _ π _ hw hs => exists_hom_of_vacuum htr hv₀ hvac hgen hnil π hw hs

include hX in
/-- **One point in genus zero, non-trivial weight.**  A highest weight module with a coroot of
non-zero value has no block. -/
theorem conformalBlocks_eq_bot_of_unique_sl {ℓ : ℂ} (ρ : ∀ i, LevelModule hκ hκs ℓ (H i))
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      (ρ default).toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    {a : Fin (n + 1)} {c : ℂ} (hc : c ≠ 0)
    (hweight : (ρ default).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle a.castSucc a.succ (1 : ℂ))) v = c • v)
    (hgen : ∀ S : Submodule ℂ (H default), v ∈ S →
      (∀ u, ∀ w ∈ S, (ρ default).toLieHom u w ∈ S) → S = ⊤) :
    conformalBlocks P ρ = ⊥ :=
  conformalBlocks_eq_bot_of_unique hX P (v := v)
    (fun r hr x => hpos r x fun k hk => hr k (by omega)) hc
    (by rw [HahnSeries.single_zero_one]; exact hweight) (eq_top_of_op_mem _ hgen)

end OnePoint

end CFT
