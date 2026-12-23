/-
Lagrangian subspaces of quadratic spaces of any dimension: dual systems and the vacuum.
-/
import Canon.LinearAlgebra.TateVectorSpace.LagrangianTriple
import Canon.Lemmas.SatakeTheory.Existence.Spinor.FockModule
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# The vacuum of a Lagrangian subspace

Let `L` be a Lagrangian subspace of a quadratic space `V` over a field, of any dimension and any
characteristic: the form vanishes on `L`, and `L` is its own orthogonal.  Every finite family of
vectors that is independent modulo `L` has a dual family in `L`.  It follows that the vacuum of the
Fock module of `L` is not zero and that its multiples are the only vectors killed by `L`.

## Main results

* `ComplementaryLemmas.exists_dual_family`: dual families in a Lagrangian subspace.
* `ComplementaryLemmas.mem_span_vacuum`: the vectors killed by `L` are the multiples of the vacuum.
* `ComplementaryLemmas.vacuum_ne_zero`: the vacuum is not zero.
-/

open Module CliffordAlgebra QuadraticMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {Q : QuadraticForm k V} {L : Submodule k V}

namespace ComplementaryLemmas

/-- Two vectors of a Lagrangian subspace are orthogonal. -/
theorem polar_eq_zero_of_isLagrangian (hL : Q.IsLagrangian L) {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    polar Q x y = 0 := by
  rw [polar, hL.1 _ (add_mem hx hy), hL.1 _ hx, hL.1 _ hy, sub_zero, sub_zero]

/-- A vector orthogonal to a Lagrangian subspace lies in it. -/
theorem mem_of_forall_polar_eq_zero (hL : Q.IsLagrangian L) {x : V}
    (hx : ∀ y ∈ L, polar Q y x = 0) : x ∈ L := by
  rw [← hL.2]
  exact LinearMap.BilinForm.mem_orthogonal_iff.2 hx

/-- **Dual families.**  A finite family of vectors that is independent modulo a Lagrangian subspace
has a dual family in the subspace. -/
theorem exists_dual_family (hL : Q.IsLagrangian L) {n : ℕ} {w : Fin n → V}
    (hw : LinearIndependent k (L.mkQ ∘ w)) :
    ∃ e : Fin n → V, (∀ i, e i ∈ L) ∧ ∀ i j, polar Q (e i) (w j) = if i = j then 1 else 0 := by
  let p : L →ₗ[k] Fin n → k := LinearMap.pi fun j => (polarBilin Q).flip (w j) ∘ₗ L.subtype
  have hp : LinearMap.range p = ⊤ := by
    by_contra h
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    let c : Fin n → k := fun i => f fun j => if i = j then 1 else 0
    have h0 : ∑ j, c j • w j ∈ L := mem_of_forall_polar_eq_zero hL fun y hy => by
      have h1 : f (p ⟨y, hy⟩) = 0 := hf' ⟨_, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ f] at h1
      rw [← polarBilin_apply_apply, map_sum, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    have h2 := Fintype.linearIndependent_iff.1 hw c (by
      rw [← L.ker_mkQ, LinearMap.mem_ker, map_sum] at h0
      simpa using h0)
    refine hf (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ f]
    exact Finset.sum_eq_zero fun i _ => (congrArg (x i • ·) (h2 i)).trans (smul_zero _)
  choose e he using fun i => LinearMap.range_eq_top.1 hp (Pi.single i 1)
  refine ⟨fun i => e i, fun i => (e i).2, fun i j => ?_⟩
  have := congrFun (he i) j
  rw [Pi.single_apply] at this
  simpa [p, eq_comm] using this

/-- A Lagrangian subspace has dual systems that reach, together with it, any finite number of
vectors. -/
theorem isLagrangian_satakeAims (hL : Q.IsLagrangian L) : SatakeTheory.IsLagrangian Q L where
  isotropic := hL.1
  exists_isCompl := Submodule.exists_isCompl L
  exists_isDualSystem F := by
    classical
    let W := Submodule.span k (L.mkQ '' F)
    have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (F.finite_toSet.image _)
    let b := Module.finBasis k W
    choose w hw using fun i => L.mkQ_surjective (b i)
    have hb : L.mkQ ∘ w = W.subtype ∘ b := funext hw
    obtain ⟨e, he, hew⟩ := exists_dual_family hL (w := w) (by
      rw [hb]
      exact b.linearIndependent.map' _ W.ker_subtype)
    let c (i j : Fin (finrank k W)) : k :=
      if i = j then Q (w i) else if i < j then polar Q (w i) (w j) else 0
    let s (i : Fin (finrank k W)) : V := ∑ j, c i j • e j
    have hs (i) : s i ∈ L := sum_mem fun j _ => L.smul_mem _ (he j)
    have hws (i j) : polar Q (w i) (s j) = c j i := by
      rw [← polarBilin_apply_apply, map_sum, Finset.sum_eq_single i]
      · rw [map_smul, polarBilin_apply_apply, polar_comm, hew, if_pos rfl, smul_eq_mul, mul_one]
      · intro l _ hl
        rw [map_smul, polarBilin_apply_apply, polar_comm, hew, if_neg hl, smul_zero]
      · simp
    have hss (i j) : polar Q (s i) (s j) = 0 := polar_eq_zero_of_isLagrangian hL (hs i) (hs j)
    have hQ (i) : Q (w i - s i) = 0 := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, hL.1 _ (hs i),
        polar_neg_right, hws]
      simp [c]
    refine ⟨_, e, fun i => w i - s i, ⟨he, hQ, fun i j => ?_, fun i j => ?_⟩, fun x hx => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · rw [polar_self, hQ, smul_zero]
      · rw [polar_sub_left, polar_sub_right, polar_sub_right, hws, hss, polar_comm Q (s i), hws]
        rcases lt_or_gt_of_ne hij with h | h
        · simp [c, hij, hij.symm, h, h.not_gt]
        · simp [c, hij, hij.symm, h, h.not_gt, polar_comm Q (w j)]
    · rw [polar_sub_right, hew, polar_eq_zero_of_isLagrangian hL (he i) (hs j), sub_zero]
    · have hle : Submodule.span k (Set.range w) ≤
          L ⊔ Submodule.span k (Set.range fun i => w i - s i) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [← add_sub_cancel (s i) (w i)]
        exact add_mem (Submodule.mem_sup_left (hs i))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
      have hx' : L.mkQ x ∈ (Submodule.span k (Set.range w)).map L.mkQ := by
        rw [Submodule.map_span, ← Set.range_comp, hb, Set.range_comp, ← Submodule.map_span,
          b.span_eq, Submodule.map_top, Submodule.range_subtype]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      have hc := Submodule.comap_map_eq L.mkQ (Submodule.span k (Set.range w))
      rw [L.ker_mkQ] at hc
      exact sup_le hle le_sup_left (hc.le hx')

/-- **The vectors killed by a Lagrangian subspace are the multiples of the vacuum.** -/
theorem mem_span_vacuum (hL : Q.IsLagrangian L) (m : FockModule Q L)
    (hm : ∀ x ∈ L, ι Q x • m = 0) : ∃ c : k, m = c • (Submodule.Quotient.mk 1 : FockModule Q L) :=
  (isLagrangian_satakeAims hL).exists_eq_smul_vacuum (s := m) hm

/-- **The vacuum is not zero**, for a subspace on which the form vanishes. -/
theorem vacuum_ne_zero (hL : ∀ x ∈ L, Q x = 0) :
    (Submodule.Quotient.mk 1 : FockModule Q L) ≠ 0 := by
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl L
  obtain ⟨B₀, hB₀⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  let p : V →ₗ[k] V := L.projection M hM
  let q : V →ₗ[k] V := LinearMap.id - p
  have hq {l : V} (hl : l ∈ L) : q l = 0 := by
    simp [q, p, Submodule.projection_apply, Submodule.projectionOnto_apply_of_mem_left hM hl]
  -- a bilinear form of the quadratic form `-Q` that vanishes on `L` on the right
  let B : LinearMap.BilinForm k V := -((polarBilin Q).compl₁₂ p q + B₀.compl₁₂ q q)
  have hB : B.toQuadraticMap = (0 : QuadraticForm k V) - Q := by
    ext v
    have h : Q (p v + q v) = Q v := by simp [q]
    have hp : Q (p v) = 0 := hL _ (L.projectionOnto M hM v).2
    have h2 : B₀ (q v) (q v) = Q (q v) := DFunLike.congr_fun hB₀ (q v)
    rw [QuadraticMap.map_add Q, hp, zero_add] at h
    simp [B, h2, ← h, add_comm]
  have hBl (v : V) {l : V} (hl : l ∈ L) : B v l = 0 := by simp [B, hq hl]
  have hc (y : CliffordAlgebra Q) {l : V} (hl : l ∈ L) :
      changeForm hB (y * ι Q l) = changeForm hB y * ι (0 : QuadraticForm k V) l := by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [← Algebra.smul_def, map_smul, changeForm_ι, changeForm_algebraMap, Algebra.smul_def]
    | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
    | ι_mul x w hx =>
      rw [mul_assoc, changeForm_ι_mul, changeForm_ι_mul, hx,
        SatakeTheory.contractLeft_mul_ι (hBl w hl), sub_mul, mul_assoc]
  let ε : CliffordAlgebra (0 : QuadraticForm k V) →ₐ[k] k :=
    CliffordAlgebra.lift _ ⟨0, fun v => by simp⟩
  have key : ∀ y ∈ Submodule.span (CliffordAlgebra Q) (ι Q '' L), ∀ x,
      ε (changeForm hB (x * y)) = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      intro x
      simp [hc x hl, ε]
    | zero => simp
    | add y z _ _ hy hz => intro x; rw [mul_add, map_add, map_add, hy, hz, add_zero]
    | smul a y _ hy => intro x; rw [smul_eq_mul, ← mul_assoc, hy]
  intro h
  have := key 1 ((Submodule.Quotient.mk_eq_zero _).1 h) 1
  rw [mul_one, changeForm_one, map_one] at this
  exact one_ne_zero this

end ComplementaryLemmas
