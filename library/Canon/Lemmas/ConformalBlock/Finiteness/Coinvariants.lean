/-
Finite-dimensionality of conformal blocks of modules with locally nilpotent polar loops.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.ConformalBlock.Finiteness.OrderedMonomials
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Finite-dimensionality of conformal blocks

Suppose that each module is generated under the loops by a finite-dimensional subspace stable
under the loops without poles, and that for elements `x` spanning `g` the loops `x ⊗ s⁻ⁿ⁻¹` act
locally nilpotently, as on integrable highest-weight modules. Then for any space `E` of tuples of
Laurent series of finite codimension modulo the power series, the tensor product of the modules is
a finite-dimensional subspace plus the span of the images of `E ⊗ g`. For the expansions of the
functions holomorphic off the points this is the finite-dimensionality of conformal blocks
(Tsuchiya, Ueno and Yamada).

## Main definitions

* `CFT.tupleAction`: the action of a tuple of loops on the tensor product.
* `CFT.tupleRelations`: the span of its images on a space of tuples.

## Main results

* `CFT.exists_fg_sup_tupleRelations_eq_top`.
* `CFT.finiteDimensional_conformalBlocks`.
-/

open scoped TensorProduct Manifold ContDiff
open Function LieAlgebra Submodule

noncomputable section

namespace CFT

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type*} [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))

attribute [local instance] LieRing.ofAssociativeRing

variable (H) in
/-- An endomorphism of one factor, acting on the tensor product. -/
def factorMap (i : ι) : Module.End ℂ (H i) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, H i) :=
  (PiTensorProduct.mapMultilinear ℂ H H).toLinearMap (fun _ => LinearMap.id) i

theorem factorMap_tprod (i : ι) (a : Module.End ℂ (H i)) (v : ∀ i, H i) :
    factorMap H i a (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (update v i (a (v i))) := by
  change PiTensorProduct.map (update (fun _ => LinearMap.id) i a) _ = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [update_of_ne h]

theorem factorMap_one (i : ι) : factorMap H i 1 = 1 := by
  change PiTensorProduct.map (update (fun _ => LinearMap.id) i (1 : Module.End ℂ (H i))) = 1
  rw [Module.End.one_eq_id, update_eq_self_iff.2 rfl]
  exact PiTensorProduct.map_id

theorem factorMap_mul (i : ι) (a b : Module.End ℂ (H i)) :
    factorMap H i a * factorMap H i b = factorMap H i (a * b) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp [Module.End.mul_apply, factorMap_tprod]

theorem factorMap_commute {i j : ι} (h : i ≠ j) (a : Module.End ℂ (H i)) (b : Module.End ℂ (H j)) :
    factorMap H i a * factorMap H j b = factorMap H j b * factorMap H i a := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp [Module.End.mul_apply, factorMap_tprod, update_of_ne h, update_of_ne h.symm,
    update_comm h]

theorem factorMap_pow (i : ι) (a : Module.End ℂ (H i)) :
    ∀ n : ℕ, factorMap H i a ^ n = factorMap H i (a ^ n)
  | 0 => by rw [pow_zero, pow_zero, factorMap_one]
  | n + 1 => by rw [pow_succ, pow_succ, factorMap_pow i a n, factorMap_mul]

/-- A locally nilpotent endomorphism of one factor is locally nilpotent on the tensor product. -/
theorem exists_factorMap_pow_eq_zero {i : ι} {a : Module.End ℂ (H i)}
    (ha : ∀ v, ∃ n, (a ^ n) v = 0) (w : ⨂[ℂ] i, H i) : ∃ n, (factorMap H i a ^ n) w = 0 := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    obtain ⟨n, hn⟩ := ha (v i)
    refine ⟨n, ?_⟩
    rw [map_smul, factorMap_pow, factorMap_tprod, hn,
      (PiTensorProduct.tprod ℂ).map_coord_zero i (update_self ..), smul_zero]
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨max m n, ?_⟩
    have h : ∀ {k : ℕ} {z}, k ≤ max m n → (factorMap H i a ^ k) z = 0 →
        (factorMap H i a ^ max m n) z = 0 := fun {k z} hk hz => by
      rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, hz, map_zero]
    rw [map_add, h (le_max_left m n) hm, h (le_max_right m n) hn, add_zero]

/-- The loop `c ⊗ x` at one point, acting on the tensor product. -/
def loopMap (i : ι) : LaurentSeries ℂ →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, H i) :=
  (TensorProduct.mk ℂ (LaurentSeries ℂ) g).compr₂
    ((factorMap H i).comp ((ρ i).toLieHom.toLinearMap.comp (AffineLaurent.loop hκ hκs)))

theorem loopMap_apply (i : ι) (c : LaurentSeries ℂ) (x : g) :
    loopMap ρ i c x =
      factorMap H i ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x))) := rfl

/-- The span of the identity and of all loops at all points. -/
def loopSpan : Submodule ℂ (Module.End ℂ (⨂[ℂ] i, H i)) :=
  span ℂ (insert 1 (Set.range fun p : ι × LaurentSeries ℂ × g => loopMap ρ p.1 p.2.1 p.2.2))

theorem loopMap_mem_loopSpan (i : ι) (c : LaurentSeries ℂ) (x : g) :
    loopMap ρ i c x ∈ loopSpan ρ :=
  subset_span (Or.inr ⟨(i, c, x), rfl⟩)

theorem one_mem_loopSpan : (1 : Module.End ℂ (⨂[ℂ] i, H i)) ∈ loopSpan ρ :=
  subset_span (Or.inl rfl)

theorem factorMap_mem_loopSpan (i : ι) (z : AffineLaurent κ hκ hκs) :
    factorMap H i ((ρ i).toLieHom z) ∈ loopSpan ρ := by
  obtain ⟨u, r, rfl⟩ : ∃ (u : LaurentSeries ℂ ⊗[ℂ] g) (r : ℂ),
      z = AffineLaurent.loop hκ hκs u + r • AffineLaurent.center hκ hκs := by
    obtain ⟨⟨u, s⟩, rfl⟩ := (LieAlgebra.ofProd _).surjective z
    refine ⟨u, (TrivialLieModule.equiv ℂ _ ℂ) s, ?_⟩
    change _ = LieAlgebra.ofProd _ (u, 0) + _
    rw [AffineLaurent.center, ← of_smul, ← of_add]
    congr 1
    refine Prod.ext (by simp) ((TrivialLieModule.equiv ℂ _ ℂ).injective ?_)
    simp
  rw [map_add, map_smul, (ρ i).map_center, map_add, map_smul, map_smul, factorMap_one]
  refine add_mem ?_ (smul_mem _ _ (smul_mem _ _ (one_mem_loopSpan ρ)))
  induction u with
  | zero => simp
  | tmul c x => exact loopMap_mem_loopSpan ρ i c x
  | add a b ha hb => simpa only [map_add] using add_mem ha hb

theorem loopSpan_commutator {a b : Module.End ℂ (⨂[ℂ] i, H i)} (ha : a ∈ loopSpan ρ)
    (hb : b ∈ loopSpan ρ) : a * b - b * a ∈ loopSpan ρ := by
  refine span_induction₂ (p := fun a b _ _ => a * b - b * a ∈ loopSpan ρ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ (rfl | ⟨⟨i, c, x⟩, rfl⟩) hy
    · simp
    · rcases hy with rfl | ⟨⟨j, d, y⟩, rfl⟩
      · simp
      rcases eq_or_ne i j with rfl | hij
      · simp only [loopMap_apply, factorMap_mul, ← map_sub]
        rw [show (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) *
              (ρ i).toLieHom (AffineLaurent.loop hκ hκs (d ⊗ₜ y)) -
            (ρ i).toLieHom (AffineLaurent.loop hκ hκs (d ⊗ₜ y)) *
              (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) =
            (ρ i).toLieHom ⁅AffineLaurent.loop hκ hκs (c ⊗ₜ x),
              AffineLaurent.loop hκ hκs (d ⊗ₜ y)⁆ from (LieHom.map_lie _ _ _).symm]
        exact factorMap_mem_loopSpan ρ i _
      · simp [loopMap_apply, factorMap_commute hij]
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ hxz hyz
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hxz hyz
  · intro x y z _ _ _ hxy hxz
    rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem hxy hxz
  · intro r x y _ _ h
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact smul_mem _ r h
  · intro r x y _ _ h
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact smul_mem _ r h

variable [Fintype ι]

/-- A tuple of loops, acting on the tensor product by the sum over the factors. -/
def tupleAction : (ι → LaurentSeries ℂ) →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, H i) :=
  ∑ i, (loopMap ρ i).comp (LinearMap.proj i)

theorem tupleAction_apply (c : ι → LaurentSeries ℂ) (x : g) :
    tupleAction ρ c x = ∑ i, loopMap ρ i (c i) x := by
  simp [tupleAction]

theorem tupleAction_single (i : ι) (c : LaurentSeries ℂ) (x : g) :
    tupleAction ρ (Pi.single i c) x = loopMap ρ i c x := by
  rw [tupleAction_apply, Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h])
    (by simp), Pi.single_eq_same]

theorem tupleAction_mem_loopSpan (c : ι → LaurentSeries ℂ) (x : g) :
    tupleAction ρ c x ∈ loopSpan ρ := by
  rw [tupleAction_apply]
  exact sum_mem fun i _ => loopMap_mem_loopSpan ρ i _ x

/-- The span of the images of the tuples in `E`, tensored with `g`. -/
def tupleRelations (E : Submodule ℂ (ι → LaurentSeries ℂ)) : Submodule ℂ (⨂[ℂ] i, H i) :=
  span ℂ {w | ∃ c ∈ E, ∃ x v, w = tupleAction ρ c x v}

/-- **Coinvariants are finite-dimensional** for a space of tuples of finite codimension modulo the
power series. -/
theorem exists_fg_sup_tupleRelations_eq_top [Module.Finite ℂ g]
    {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    [Module.Finite ℂ ((ι → LaurentSeries ℂ) ⧸ (E ⊔ InsertionData.powerTuples ι))]
    {V : ∀ i, Submodule ℂ (H i)} (hV : ∀ i, (V i).FG)
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ v ∈ V i,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ V i)
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    (hnil : ∀ i, ∀ x ∈ Nil, ∀ (n : ℕ) (v : H i), ∃ k,
      ((ρ i).toLieHom (AffineLaurent.loop hκ hκs
        (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ k) v = 0) :
    ∃ U : Submodule ℂ (⨂[ℂ] i, H i), U.FG ∧ tupleRelations ρ E ⊔ U = ⊤ := by
  classical
  obtain ⟨F₀, hF₀, hF₀m, hF₀top⟩ := InsertionData.exists_fg_le_monomialTuples
    (G := E ⊔ InsertionData.powerTuples ι) le_sup_right
  set act := tupleAction ρ
  set B := map₂ act (InsertionData.powerTuples ι) ⊤ ⊔
    span ℂ {(1 : Module.End ℂ (⨂[ℂ] i, H i))}
  set W : Submodule ℂ (⨂[ℂ] i, H i) :=
    span ℂ {t | ∃ v : ∀ i, H i, (∀ i, v i ∈ V i) ∧ t = PiTensorProduct.tprod ℂ v}
  have hA : map₂ act E ⊤ ≤ loopSpan ρ :=
    map₂_le.2 fun c _ x _ => tupleAction_mem_loopSpan ρ c x
  have hB : B ≤ loopSpan ρ := sup_le (map₂_le.2 fun c _ x _ => tupleAction_mem_loopSpan ρ c x)
    (span_le.2 (by simpa using one_mem_loopSpan ρ))
  have hdec : loopSpan ρ ≤ map₂ act E ⊤ ⊔ B ⊔ map₂ act F₀ ⊤ := by
    refine span_le.2 ?_
    rintro _ (rfl | ⟨⟨i, c, x⟩, rfl⟩)
    · exact mem_sup_left (mem_sup_right (mem_sup_right (subset_span rfl)))
    · have h : loopMap ρ i c x ∈ map₂ act (E ⊔ InsertionData.powerTuples ι ⊔ F₀) ⊤ := by
        rw [← tupleAction_single]
        exact apply_mem_map₂ _ (hF₀top ▸ mem_top) mem_top
      rw [map₂_sup_left, map₂_sup_left] at h
      exact sup_le_sup_right (sup_le_sup_left (b := B) le_sup_left _) _ h
  have hWfg : W.FG := by
    choose s hs using fun i => hV i
    refine ⟨(Fintype.piFinset s).image (PiTensorProduct.tprod ℂ), le_antisymm ?_ ?_⟩
    · refine span_le.2 ?_
      simp only [Finset.coe_image, Set.image_subset_iff]
      exact fun r hr => subset_span ⟨r, fun i => hs i ▸ subset_span (Fintype.mem_piFinset.1 hr i), rfl⟩
    · refine span_le.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      have := fun i => mem_span_finset.1 (show v i ∈ span ℂ (s i : Set (H i)) from (hs i).symm ▸ hv i)
      choose f _ hf using this
      rw [show v = fun i => ∑ a ∈ s i, f i a • a from funext fun i => (hf i).symm,
        MultilinearMap.map_sum_finset]
      refine sum_mem fun r hr => ?_
      rw [MultilinearMap.map_smul_univ]
      exact smul_mem _ _ (subset_span (Finset.mem_image_of_mem _ hr))
  have hBW : ∀ b ∈ B, ∀ w ∈ W, b w ∈ W := by
    intro b hb w hw
    suffices B ≤ (compatibleMaps W W : Submodule ℂ (Module.End ℂ (⨂[ℂ] i, H i))) from this hb hw
    refine sup_le (map₂_le.2 fun c hc x _ => ?_) (span_le.2 ?_)
    · refine span_le.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_comap, tupleAction_apply, LinearMap.sum_apply]
      refine sum_mem fun i _ => ?_
      rw [loopMap_apply, factorMap_tprod]
      refine subset_span ⟨_, fun j => ?_, rfl⟩
      rcases eq_or_ne j i with rfl | h
      · rw [update_self]; exact hstab j _ (hc j) x _ (hv j)
      · rw [update_of_ne h]; exact hv j
    · rintro _ rfl; intro y hy; simpa using hy
  have hgenW : ∀ N : Submodule ℂ (⨂[ℂ] i, H i), W ≤ N →
      (∀ a ∈ loopSpan ρ, ∀ w ∈ N, a w ∈ N) → N = ⊤ := by
    intro N hWN hN
    rw [← top_le_iff, ← PiTensorProduct.span_tprod_eq_top, span_le]
    rintro _ ⟨v, rfl⟩
    suffices ∀ (s : Finset ι) (v : ∀ i, H i), (∀ i ∉ s, v i ∈ V i) →
        PiTensorProduct.tprod ℂ v ∈ N from this Finset.univ v fun i hi => (hi (Finset.mem_univ i)).elim
    intro s
    induction s using Finset.induction with
    | empty => exact fun v hv => hWN (subset_span ⟨v, fun i => hv i (by simp), rfl⟩)
    | insert a s ha ih =>
      intro v hv
      have htop := hgen a (N.comap ((PiTensorProduct.tprod ℂ).toLinearMap v a)) (fun y hy => ?_)
        fun c x y hy => ?_
      · have h : v a ∈ N.comap ((PiTensorProduct.tprod ℂ).toLinearMap v a) := htop ▸ mem_top
        simpa using h
      · refine ih _ fun i hi => ?_
        rcases eq_or_ne i a with rfl | h
        · simpa using hy
        · simpa [update_of_ne h] using hv i (by simp [h, hi])
      · have h := hN _ (loopMap_mem_loopSpan ρ a c x) _ hy
        simpa [loopMap_apply, factorMap_tprod] using h
  obtain ⟨U, hU, hUtop⟩ := Module.End.exists_fg_sup_map₂_eq_top (A := map₂ act E ⊤) (B := B)
    (S := Set.range fun p : ι × ℕ × Nil =>
      loopMap ρ p.1 (HahnSeries.single (-(p.2.1 + 1 : ℤ)) (1 : ℂ)) p.2.2)
    (fun a ha b hb => loopSpan_commutator ρ ha hb) hA hB
    (Set.range_subset_iff.2 fun p => loopMap_mem_loopSpan ρ _ _ _)
    (by
      rintro _ ⟨⟨i, n, x, hx⟩, rfl⟩ w
      exact exists_factorMap_pow_eq_zero (hnil i x hx n) w)
    (hF₀.map₂ act (Module.finite_def.1 inferInstance))
    (by
      refine (map₂_le_map₂ hF₀m hspan.ge).trans ?_
      rw [InsertionData.monomialTuples, map₂_span_span]
      refine span_le.2 ?_
      rintro _ ⟨_, ⟨⟨i, n⟩, rfl⟩, x, hx, rfl⟩
      exact subset_span ⟨(i, n, ⟨x, hx⟩), (tupleAction_single ρ _ _ _).symm⟩)
    hdec hWfg hBW hgenW
  refine ⟨U, hU, top_unique (hUtop.ge.trans (sup_le_sup_right (map₂_le.2 ?_) _))⟩
  intro a ha w _
  suffices map₂ act E ⊤ ≤ (compatibleMaps ⊤ (tupleRelations ρ E) :
      Submodule ℂ (Module.End ℂ (⨂[ℂ] i, H i))) from this ha (mem_top (x := w))
  exact map₂_le.2 fun c hc x _ v _ => subset_span ⟨c, hc, x, v, rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty ι]

/-- **Conformal blocks are finite-dimensional** (Tsuchiya, Ueno and Yamada), for modules generated
by finite-dimensional subspaces stable under the loops without poles on which the polar loops of
spanning elements act locally nilpotently. -/
theorem finiteDimensional_conformalBlocks [Module.Finite ℂ g] (P : InsertionData X ι)
    {V : ∀ i, Submodule ℂ (H i)} (hV : ∀ i, (V i).FG)
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ v ∈ V i,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ V i)
    (hgen : ∀ i, ∀ N : Submodule ℂ (H i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    (hnil : ∀ i, ∀ x ∈ Nil, ∀ (n : ℕ) (v : H i), ∃ k,
      ((ρ i).toLieHom (AffineLaurent.loop hκ hκs
        (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ k) v = 0) :
    FiniteDimensional ℂ (conformalBlocks P ρ) := by
  have := P.finite_quotient_expansions_sup_powerTuples
  obtain ⟨U, hU, hUtop⟩ :=
    exists_fg_sup_tupleRelations_eq_top ρ (E := P.expansions) hV hstab hgen hspan hnil
  have hle : tupleRelations ρ P.expansions ≤ conformalRelations P ρ := by
    refine span_le.2 ?_
    rintro _ ⟨c, ⟨f, hf, hc⟩, x, v, rfl⟩
    rw [SetLike.mem_coe, tupleAction_apply, LinearMap.sum_apply]
    exact subset_span ⟨x, f, c, v, hf, hc, rfl⟩
  have htop : conformalRelations P ρ ⊔ U = ⊤ :=
    top_unique (hUtop.ge.trans (sup_le_sup_right hle _))
  have : Module.Finite ℂ U := Module.Finite.iff_fg.2 hU
  have : Module.Finite ℂ ((⨂[ℂ] i, H i) ⧸ conformalRelations P ρ) :=
    Module.Finite.of_surjective ((conformalRelations P ρ).mkQ.comp U.subtype) <| by
      rw [← LinearMap.range_eq_top, LinearMap.range_comp, range_subtype]
      have h := congrArg (Submodule.map (conformalRelations P ρ).mkQ) htop
      rwa [Submodule.map_sup, mkQ_map_self, bot_sup_eq, Submodule.map_top, range_mkQ] at h
  exact Module.Finite.equiv (conformalRelations P ρ).dualQuotEquivDualAnnihilator

end CFT
