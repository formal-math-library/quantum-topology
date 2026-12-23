import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Comp
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Finite

/-!
# The trace of an étale algebra

An étale algebra `B` over a Noetherian ring `A` need not be finite, but near zero it has a trace
`τ : B → A` (`exists_isTrace`). Multiplying it by the elements of `B` identifies `B ⊗ M` with the
exceptional inverse image of `M` (`etaleEquiv`).
-/

namespace ComplementaryLemmas.UpperShriek

open Filter TensorProduct

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

variable (A) in
/-- The tensor `∑ pᵢ ⊗ qᵢ` has the same product with `b ⊗ 1` and with `1 ⊗ b`. -/
def IsCentral {ι : Type*} [Fintype ι] (p q : ι → B) : Prop :=
  ∀ b : B, ∑ i, (b * p i) ⊗ₜ[A] q i = ∑ i, p i ⊗ₜ[A] (b * q i)

theorem IsCentral.mul {ι : Type*} [Fintype ι] {p q : ι → B} (h : IsCentral A p q) (c : B) :
    IsCentral A (fun i => c * p i) q := fun b => by
  have key : ∀ z w : B ⊗[A] B, z = w → (c ⊗ₜ[A] (1 : B)) * z = (c ⊗ₜ[A] (1 : B)) * w :=
    fun _ _ h => h ▸ rfl
  have := key _ _ (h b)
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem IsCentral.symm {ι : Type*} [Fintype ι] {p q : ι → B} (h : IsCentral A p q) :
    IsCentral A q p := fun b => by
  have := congrArg (TensorProduct.comm A B B) (h b)
  simp only [map_sum, TensorProduct.comm_tmul] at this
  exact this.symm

/-- An unramified algebra has central tensors with product `1` and small second factors. -/
theorem exists_isCentral [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]
    [Algebra.FormallyUnramified A B] {P : B → Prop} (hP : ∀ᶠ b in nhdZero A B, P b) :
    ∃ (ι : Type) (_ : Fintype ι) (p q : ι → B), IsCentral A p q ∧ ∑ i, p i * q i = 1 ∧
      ∀ i, P (q i) := by
  classical
  obtain ⟨n, u, v, huv⟩ := TensorProduct.exists_sum_tmul_eq (Algebra.FormallyUnramified.elem A B)
  have hcomm (b : B) : (b ⊗ₜ[A] (1 : B)) * Algebra.FormallyUnramified.elem A B =
      ((1 : B) ⊗ₜ[A] b) * Algebra.FormallyUnramified.elem A B :=
    (Algebra.FormallyUnramified.one_tmul_mul_elem b).symm
  have hmul := Algebra.FormallyUnramified.lmul_elem (R := A) (S := B)
  obtain ⟨J, hJ, hJP⟩ := eventually_all.2 fun i => (tendsto_mul_nhdZero (v i)).eventually hP
  have h1 : (1 : B) ∈ Ideal.span (J : Set B) := by rw [hJ.span_eq_top]; exact Submodule.mem_top
  obtain ⟨m, c, l, h1⟩ := Submodule.mem_span_set'.1 h1
  have he : ∑ x : Fin m × Fin n, (c x.1 * u x.2) ⊗ₜ[A] (v x.2 * (l x.1 : B)) =
      Algebra.FormallyUnramified.elem A B := by
    have h2 : Algebra.FormallyUnramified.elem A B =
        ∑ j, ((1 : B) ⊗ₜ[A] ((l j : B) * c j)) * Algebra.FormallyUnramified.elem A B := by
      have h1' : ∑ j, (l j : B) * c j = 1 := by simpa only [smul_eq_mul, mul_comm] using h1
      rw [← Finset.sum_mul, ← TensorProduct.tmul_sum, h1', ← Algebra.TensorProduct.one_def, one_mul]
    rw [Fintype.sum_prod_type, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : ((1 : B) ⊗ₜ[A] ((l j : B) * c j)) * Algebra.FormallyUnramified.elem A B =
        ((1 : B) ⊗ₜ[A] (l j : B)) *
          ((c j ⊗ₜ[A] (1 : B)) * Algebra.FormallyUnramified.elem A B) := by
      rw [hcomm, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h3, huv, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        one_mul, mul_comm (v i)]
  refine ⟨Fin m × Fin n, inferInstance, fun x => c x.1 * u x.2, fun x => v x.2 * (l x.1 : B),
    fun b => ?_, ?_, fun x => hJP (l x.1).2 x.2⟩
  · have h := hcomm b
    rw [← he, Finset.mul_sum, Finset.mul_sum] at h
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using h
  · rw [← he, map_sum] at hmul
    simpa only [Algebra.TensorProduct.lmul'_apply_tmul] using hmul

/-- A trace of `B` over `A` on the conductor `J`: an `A`-linear map `τ : J → A` such that
`∑ τ(pᵢ) qᵢ = ∑ pᵢ qᵢ` for central tensors `∑ pᵢ ⊗ qᵢ` with `pᵢ ∈ J`. -/
structure IsTrace (J : Submodule A B) (τ : B → A) : Prop where
  isConductor : IsConductor A B J
  linearOn : LinearOn J τ
  sum_smul {ι : Type} [Fintype ι] {p q : ι → B} (h : IsCentral A p q) (hp : ∀ i, p i ∈ J) :
    ∑ i, τ (p i) • q i = ∑ i, p i * q i

theorem IsTrace.mono {J J' : Submodule A B} {τ : B → A} (h : IsTrace J τ)
    (hJ' : IsConductor A B J') (hle : J' ≤ J) : IsTrace J' τ :=
  ⟨hJ', h.linearOn.mono hle, fun hpq hp => h.sum_smul hpq fun i => hle (hp i)⟩

/-- A linear map on a submodule of a flat algebra can be applied to the first factors of a relation
in the tensor product. -/
theorem sum_smul_eq_of_flat [Module.Flat A B] {J : Submodule A B} (f : J →ₗ[A] A) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (p : ι → J) (q : ι → B) (p' : κ → J) (q' : κ → B)
    (h : ∑ i, (p i : B) ⊗ₜ[A] q i = ∑ i, (p' i : B) ⊗ₜ[A] q' i) :
    ∑ i, f (p i) • q i = ∑ i, f (p' i) • q' i := by
  have h' : ∑ i, p i ⊗ₜ[A] q i = ∑ i, p' i ⊗ₜ[A] q' i := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := B) J.subtype
      Subtype.val_injective ?_
    simpa only [map_sum, LinearMap.rTensor_tmul, Submodule.subtype_apply] using h
  have := congrArg (TensorProduct.lid A B ∘ LinearMap.rTensor B f) h'
  simpa only [Function.comp_apply, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    using this

/-- An étale algebra over a Noetherian ring has a trace near zero. -/
theorem exists_isTrace [IsNoetherianRing A] [Algebra.QuasiFinite A B] [Algebra.Etale A B] :
    ∃ (J : Submodule A B) (τ : B → A), IsTrace J τ := by
  classical
  obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
  have : Module.Finite A J := .of_fg hJ.fg
  have : Module.FinitePresentation A J := Module.finitePresentation_of_finite A J
  obtain ⟨k, g, g', hg⟩ := Module.Flat.exists_factorization_of_finitePresentation J.subtype
  -- the inclusion of `J` is `x ↦ ∑ l i x • β i`
  let β : Fin k → B := fun i => g' (Finsupp.single i 1)
  let l : Fin k → J →ₗ[A] A := fun i => Finsupp.lapply i ∘ₗ g
  have hβ (x : J) : ∑ i, l i x • β i = x := by
    have := LinearMap.congr_fun hg x
    rw [Submodule.subtype_apply, LinearMap.comp_apply] at this
    conv_rhs => rw [this, ← Finsupp.univ_sum_single (g x), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  let l' : Fin k → B → A := fun i x => if h : x ∈ J then l i ⟨x, h⟩ else 0
  have hl' (i : Fin k) (x : J) : l' i x = l i x := dif_pos x.2
  obtain ⟨J', hJ', hβJ⟩ := hJ.eventually_mem.and
    (eventually_all.2 fun i => (tendsto_mul_nhdZero (β i)).eventually hJ.eventually_mem)
  refine ⟨J', fun x => ∑ i, l' i (β i * x), hJ', ⟨fun x hx y hy => ?_, fun a x hx => ?_⟩, ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add]
    have hx' := (hβJ hx).2 i
    have hy' := (hβJ hy).2 i
    rw [hl' i ⟨_, hx'⟩, hl' i ⟨_, hy'⟩, ← map_add]
    exact hl' i (⟨_, hx'⟩ + ⟨_, hy'⟩)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm]
    have hx' := (hβJ hx).2 i
    rw [hl' i ⟨_, hx'⟩, ← map_smul]
    exact hl' i (a • ⟨_, hx'⟩)
  · intro ι _ p q hpq hp
    have hpJ (i : ι) : p i ∈ J := (hβJ (hp i)).1
    have hpβ (i : ι) (j : Fin k) : β j * p i ∈ J := (hβJ (hp i)).2 j
    have h1 (j : Fin k) : ∑ i, l' j (β j * p i) • q i = ∑ i, l' j (p i) • (β j * q i) := by
      have := sum_smul_eq_of_flat (l j) (fun i => ⟨_, hpβ i j⟩) q (fun i => ⟨_, hpJ i⟩)
        (fun i => β j * q i) (hpq (β j))
      rw [Finset.sum_congr rfl fun i _ => by rw [hl' j ⟨_, hpβ i j⟩], this]
      exact Finset.sum_congr rfl fun i _ => by rw [hl' j ⟨_, hpJ i⟩]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (congrArg (· * q i) (hβ ⟨p i, hpJ i⟩))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hl' j ⟨_, hpJ i⟩, smul_mul_assoc]

variable [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]

theorem IsTrace.smul_mem_nearlyLinear {J : Submodule A B} {τ : B → A} (h : IsTrace J τ) (b : B)
    (m : M) : (fun x => τ (b * x) • m) ∈ nearlyLinear A B M :=
  comp_mem_nearlyLinear (LinearMap.toSpanSingleton A M m)
    (comp_mul_mem_nearlyLinear ⟨J, h.isConductor, h.linearOn⟩ b)

/-- The map `B ⊗ M → Shriek A B M`, `b ⊗ m ↦ (x ↦ τ(b x) m)`, as an additive map. -/
noncomputable def IsTrace.tensorMapHom {J : Submodule A B} {τ : B → A} (h : IsTrace J τ)
    (M : Type*) [AddCommGroup M] [Module A M] : B ⊗[A] M →+ Shriek A B M :=
  TensorProduct.liftAddHom
    { toFun := fun b =>
        { toFun := fun m => germ A fun x => τ (b * x) • m
          map_zero' := by simp only [smul_zero]; exact germ_zero
          map_add' := fun m m' => by
            rw [← germ_add (h.smul_mem_nearlyLinear b m) (h.smul_mem_nearlyLinear b m')]
            exact congrArg (germ A) (funext fun x => smul_add _ _ _) }
      map_zero' := AddMonoidHom.ext fun m => by
        refine (congrArg (germ A) (funext fun x => ?_)).trans germ_zero
        rw [zero_mul, h.linearOn.map_zero, zero_smul]; rfl
      map_add' := fun b b' => AddMonoidHom.ext fun m => by
        change (germ A fun x => τ ((b + b') * x) • m) =
          (germ A fun x => τ (b * x) • m) + germ A fun x => τ (b' * x) • m
        rw [← germ_add (h.smul_mem_nearlyLinear b m) (h.smul_mem_nearlyLinear b' m)]
        refine germ_congr ?_
        filter_upwards [(tendsto_mul_nhdZero b).eventually h.isConductor.eventually_mem,
          (tendsto_mul_nhdZero b').eventually h.isConductor.eventually_mem] with x hx hx'
        rw [add_mul, h.linearOn.map_add _ hx _ hx', add_smul, Pi.add_apply] }
    fun a b m => by
      refine germ_congr ?_
      filter_upwards [(tendsto_mul_nhdZero b).eventually h.isConductor.eventually_mem] with x hx
      rw [smul_mul_assoc, h.linearOn.map_smul a _ hx, smul_assoc, smul_comm]

theorem IsTrace.tensorMapHom_tmul {J : Submodule A B} {τ : B → A} (h : IsTrace J τ) (b : B)
    (m : M) : h.tensorMapHom M (b ⊗ₜ m) = germ A fun x => τ (b * x) • m := rfl

/-- The map `B ⊗ M → Shriek A B M`, `b ⊗ m ↦ (x ↦ τ(b x) m)`. -/
noncomputable def IsTrace.tensorMap {J : Submodule A B} {τ : B → A} (h : IsTrace J τ) (M : Type*)
    [AddCommGroup M] [Module A M] : B ⊗[A] M →ₗ[B] Shriek A B M where
  toFun := h.tensorMapHom M
  map_add' := map_add _
  map_smul' b t := by
    induction t with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add t t' ht ht' => rw [smul_add, map_add, ht, ht', map_add, smul_add]
    | tmul b' m =>
      rw [TensorProduct.smul_tmul', h.tensorMapHom_tmul, h.tensorMapHom_tmul, RingHom.id_apply,
        smul_germ b (h.smul_mem_nearlyLinear b' m)]
      exact congrArg (germ A) (funext fun x => by rw [smul_eq_mul, mul_left_comm, mul_assoc])

theorem IsTrace.tensorMap_tmul {J : Submodule A B} {τ : B → A} (h : IsTrace J τ) (b : B) (m : M) :
    h.tensorMap M (b ⊗ₜ m) = germ A fun x => τ (b * x) • m := rfl

theorem IsTrace.tensorMap_sum {J : Submodule A B} {τ : B → A} (h : IsTrace J τ) {ι : Type*}
    (s : Finset ι) (b : ι → B) (m : ι → M) :
    h.tensorMap M (∑ i ∈ s, b i ⊗ₜ m i) = germ A fun x => ∑ i ∈ s, τ (b i * x) • m i := by
  have hm (i : ι) : (fun x => τ x • m i) ∈ nearlyLinear A B M := by
    simpa only [one_mul] using h.smul_mem_nearlyLinear 1 (m i)
  rw [map_sum, ← sum_smul_germ s b hm]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_germ _ (hm i), h.tensorMap_tmul]

theorem IsTrace.tensorMap_bijective [Algebra.FormallyUnramified A B] {J : Submodule A B}
    {τ : B → A} (h : IsTrace J τ) : Function.Bijective (h.tensorMap M) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    obtain ⟨n, b, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
    have hmem : (fun x => ∑ j, τ (b j * x) • m j) ∈ nearlyLinear A B M :=
      sum_mul_mem_nearlyLinear (θ := fun j x => τ x • m j) _ b fun j => by
        simpa only [one_mul] using h.smul_mem_nearlyLinear 1 (m j)
    rw [h.tensorMap_sum, germ_eq_zero_iff hmem] at ht
    obtain ⟨ι, _, p, q, hpq, h1, hq⟩ := exists_isCentral (A := A) (ht.and (eventually_all.2 fun j =>
      (tendsto_mul_nhdZero (b j)).eventually h.isConductor.eventually_mem))
    have hb (j : Fin n) : b j = ∑ i, τ (b j * q i) • p i := by
      rw [h.sum_smul (hpq.symm.mul (b j)) fun i => (hq i).2 j]
      conv_lhs => rw [← mul_one (b j), ← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hj (j : Fin n) : b j ⊗ₜ[A] m j = ∑ i, p i ⊗ₜ[A] (τ (b j * q i) • m j) := by
      conv_lhs => rw [hb j, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← TensorProduct.tmul_sum, (hq i).1, TensorProduct.tmul_zero]
  · intro γ
    obtain ⟨φ, ⟨K, hK, hφ⟩, rfl⟩ := exists_germ γ
    obtain ⟨ι, _, p, q, hpq, h1, hq⟩ := exists_isCentral (A := A) hK.eventually_mem
    refine ⟨∑ i, p i ⊗ₜ φ (q i), ?_⟩
    rw [h.tensorMap_sum]
    refine germ_congr ?_
    filter_upwards [eventually_all.2 fun i => (tendsto_mul_nhdZero (p i)).eventually
      h.isConductor.eventually_mem] with x hx
    have hx' := h.sum_smul (hpq.mul x) fun i => by rw [mul_comm]; exact hx i
    have hx'' : ∑ i, x * p i * q i = x := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, h1, mul_one]
    rw [hx''] at hx'
    conv_rhs => rw [← hx', hφ.map_sum _ _ fun i _ => K.smul_mem _ (hq i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ.map_smul _ _ (hq i), mul_comm]

end ComplementaryLemmas.UpperShriek
