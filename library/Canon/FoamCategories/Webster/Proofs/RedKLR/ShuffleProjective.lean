import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleMove
import Mathlib.Algebra.Module.Projective

/-!
# Modules of diagrams below two parts are projective

Let `u` be an idempotent of the diagrams of a right part, `Y` a two-sided ideal of them and `A` a
ring onto which the corner of `u` maps by `π` with kernel that of `Y`, and let a right ideal be
killed in a left part. A module over `A` whose elements are the diagrams from a colour sequence up
to the two parts juxtaposed with `u` above the right one, modulo what is killed in one of them,
`A` acting above the right part, is projective: on the words of the shuffles it is a sum of copies
of the modules `A π(e)`.

## Main results

* `FloerLinks.Webster.RedKLR.projective_of_shuffle`
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ} {A M : Type*} [Ring A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- **Diagrams below two parts, one of them acting, form a projective module.** -/
theorem projective_of_shuffle (X : Submodule k (KLRAlgebra P ν)) (hX : ∀ x ∈ X, ∀ a, x * a ∈ X)
    (Y : Submodule k (KLRAlgebra P ν')) (hY : ∀ y ∈ Y, ∀ a b, a * y * b ∈ Y)
    (u : KLRAlgebra P ν') (huu : u * u = u) (π : KLRAlgebra P ν' →ₗ[k] A)
    (hπ : Function.Surjective π) (hmul : ∀ a b, π (a * u * b) = π a * π b)
    (hzero : ∀ r, π r = 0 ↔ u * r * u ∈ Y) (s : Seq (ν + ν'))
    (hu : ∀ f : Shuffle ν ν' s, u * e P f.rightSeq = e P f.rightSeq ∧
      e P f.rightSeq * u = e P f.rightSeq)
    (Θ : KLRAlgebra P (ν + ν') →ₗ[k] M)
    (hsurj : ∀ m, ∃ r, Θ (juxtapose P ν ν' (1 ⊗ₜ u) * r * e P s) = m)
    (hker : ∀ r, Θ (juxtapose P ν ν' (1 ⊗ₜ u) * r * e P s) = 0 ↔
      juxtapose P ν ν' (1 ⊗ₜ u) * r * e P s ∈ juxtaposeKilled X Y)
    (hlin : ∀ b r, Θ (juxtapose P ν ν' (1 ⊗ₜ (u * b * u)) *
        (juxtapose P ν ν' (1 ⊗ₜ u) * r * e P s)) =
      π b • Θ (juxtapose P ν ν' (1 ⊗ₜ u) * r * e P s)) :
    Module.Projective A M := by
  set U := juxtapose P ν ν' (1 ⊗ₜ u) with hU
  have hYπ : Y ≤ LinearMap.ker π := fun y hy => LinearMap.mem_ker.2 ((hzero y).2 (hY y hy u u))
  have hY' : ∀ y ∈ Y, ∀ b, y * b ∈ Y := fun y hy b => by simpa using hY y hy 1 b
  have huπ : ∀ y, π (u * y) = π y := fun y => by
    rw [← sub_eq_zero, ← map_sub, hzero, mul_sub, ← mul_assoc u u y, huu, sub_self, zero_mul]
    exact zero_mem _
  -- the bases of the left parts
  let B := Module.Basis.ofVectorSpace k (KLRAlgebra P ν ⧸ X)
  let J := Module.Basis.ofVectorSpaceIndex k (KLRAlgebra P ν ⧸ X)
  have hv : ∀ i : J, ∃ a, X.mkQ a = B i := fun i => X.mkQ_surjective _
  choose v hv using hv
  let wd : Shuffle ν ν' s → KLRAlgebra P (ν + ν') := fun f =>
    crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s
  let g : (Shuffle ν ν' s × J →₀ A) →ₗ[A] M := Finsupp.linearCombination A fun q =>
    Θ (juxtapose P ν ν' ((v q.2 * e P q.1.leftSeq) ⊗ₜ e P q.1.rightSeq) * wd q.1)
  let q : Shuffle ν ν' s → (KLRAlgebra P ν ⧸ X) ⊗[k] (KLRAlgebra P ν' ⧸ Y) →ₗ[k]
      (Shuffle ν ν' s × J →₀ A) := fun f => TensorProduct.lift
    (LinearMap.mk₂ k
      (fun x y => (B.repr x).sum fun i c =>
        Finsupp.single (f, i) (c • Y.liftQ π hYπ y))
      (fun x x' y => by
        rw [map_add]
        exact Finsupp.sum_add_index' (fun i => by simp) fun i c c' => by
          rw [add_smul, Finsupp.single_add])
      (fun c x y => by
        rw [map_smul, Finsupp.sum_smul_index' (fun i => by simp), Finsupp.smul_sum]
        exact Finsupp.sum_congr fun i _ => by rw [smul_eq_mul, mul_smul, Finsupp.smul_single])
      (fun x y y' => by simp only [map_add, smul_add, Finsupp.single_add, Finsupp.sum_add])
      (fun c x y => by
        simp only [map_smul, Finsupp.smul_sum, Finsupp.smul_single]
        exact Finsupp.sum_congr fun i _ => by rw [smul_comm]))
  let Q : (Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') →
      (Shuffle ν ν' s × J →₀ A) := fun c => ∑ f,
    q f (TensorProduct.map X.mkQ Y.mkQ (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq))
  let W : (Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') → KLRAlgebra P (ν + ν') :=
    fun c => ∑ f, juxtapose P ν ν' (c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) * wd f
  have hUfix : ∀ (m : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') (f : Shuffle ν ν' s),
      U * (juxtapose P ν ν' m * wd f) * e P s = juxtapose P ν ν' ((1 ⊗ₜ u) * m) * wd f := by
    intro m f
    rw [hU, ← mul_assoc, ← map_mul, mul_assoc]
    simp only [wd, mul_assoc, e_mul_self]
  let V : (Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') → KLRAlgebra P (ν + ν') :=
    fun c => U * W c * e P s
  have hV : ∀ c, V c = W fun f => (1 ⊗ₜ u) * c f := fun c => by
    simp only [V, W, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by rw [hUfix, ← mul_assoc ((1 : KLRAlgebra P ν) ⊗ₜ[k] u)]
  have hVr : ∀ r, ∃ c, V c = U * r * e P s := fun r => by
    obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) s r
    refine ⟨c, ?_⟩
    show U * W c * e P s = _
    rw [show W c = concatUnit P ν ν' * r * e P s from hc.symm, hU, ← mul_assoc, ← mul_assoc,
      juxtapose_mul_concatUnit]
    simp only [mul_assoc, e_mul_self]
  have hWsub : ∀ c c', W (c - c') = W c - W c' := fun c c' => by
    simp only [W, Pi.sub_apply, sub_mul, map_sub, Finset.sum_sub_distrib]
  -- well defined
  have hqu : ∀ (f : Shuffle ν ν' s) (m : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'),
      q f (TensorProduct.map X.mkQ Y.mkQ ((1 ⊗ₜ u) * m)) =
        q f (TensorProduct.map X.mkQ Y.mkQ m) := fun f m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' hm hm' => simp only [mul_add, map_add, hm, hm']
    | tmul x y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.map_tmul, q,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        huπ]
  have hQ : ∀ c c', Θ (V c) = Θ (V c') → Q c = Q c' := by
    intro c c' h
    have h0 : Θ (V (c - c')) = 0 := by
      simp only [V, hWsub, mul_sub, sub_mul, map_sub]
      exact sub_eq_zero.2 h
    have hk : V (c - c') ∈ juxtaposeKilled X Y := (hker _).1 h0
    rw [hV] at hk
    refine Finset.sum_congr rfl fun f _ => ?_
    have h' := congrArg (q f) (map_mkQ_eq_zero_of_mem s hX hY' _ hk f)
    rw [mul_assoc, hqu, map_zero, Pi.sub_apply, sub_mul, map_sub, map_sub, sub_eq_zero] at h'
    exact h'
  have hcoord : ∀ m, ∃ c, Θ (V c) = m := fun m => by
    obtain ⟨r, hr⟩ := hsurj m
    obtain ⟨c, hc⟩ := hVr r
    exact ⟨c, by rw [hc, hr]⟩
  choose co hco using hcoord
  have hQadd : ∀ c c', Q (c + c') = Q c + Q c' := fun c c' => by
    simp only [Q, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
  have hVadd : ∀ c c', V (c + c') = V c + V c' := fun c c' => by
    simp only [V, W, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib, mul_add]
  -- the action above
  have hVmul : ∀ b c, Θ (V fun f => (1 ⊗ₜ (u * b * u)) * c f) = π b • Θ (V c) := fun b c => by
    rw [← hlin]
    refine congrArg Θ ?_
    show _ = juxtapose P ν ν' (1 ⊗ₜ (u * b * u)) * V c
    simp only [hV, W, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_assoc (juxtapose P ν ν' (1 ⊗ₜ[k] (u * b * u))), ← map_mul]
    simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, huu, mul_assoc (u * b)
      u u]
  have hqmul : ∀ (f : Shuffle ν ν' s) b (m : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'),
      q f (TensorProduct.map X.mkQ Y.mkQ ((1 ⊗ₜ (u * b * u)) * m)) =
        π b • q f (TensorProduct.map X.mkQ Y.mkQ m) := fun f b m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' hm hm' => simp only [mul_add, map_add, smul_add, hm, hm']
    | tmul x y =>
      have hπb : π (u * b * u * y) = π b * π y := by rw [mul_assoc u b, mul_assoc u, huπ, hmul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.map_tmul, q,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        Finsupp.smul_sum, Finsupp.smul_single, smul_eq_mul, hπb,
        mul_smul_comm]
  let h : M →ₗ[A] (Shuffle ν ν' s × J →₀ A) :=
    { toFun := fun m => Q (co m)
      map_add' := fun m m' => by
        rw [← hQadd]
        exact hQ _ _ (by rw [hco, hVadd, map_add, hco, hco])
      map_smul' := fun a m => by
        obtain ⟨b, rfl⟩ := hπ a
        rw [hQ (co (π b • m)) (fun f => (1 ⊗ₜ (u * b * u)) * co m f) (by rw [hco, hVmul, hco])]
        simp only [Q, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun f _ => by rw [mul_assoc, hqmul] }
  refine Module.Projective.of_split h g (LinearMap.ext fun m => ?_)
  -- the combination of the coordinates
  have hgterm : ∀ (f : Shuffle ν ν' s) (m : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'),
      g (q f (TensorProduct.map X.mkQ Y.mkQ (m * e P f.leftSeq ⊗ₜ e P f.rightSeq))) =
        Θ (juxtapose P ν ν' ((1 ⊗ₜ u) * m * e P f.leftSeq ⊗ₜ e P f.rightSeq) * wd f) := fun f m
          => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' hm hm' => simp only [mul_add, add_mul, map_add, hm, hm']
    | tmul x y =>
      rw [← hqu, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      set x' := x * e P f.leftSeq
      set y' := u * y * e P f.rightSeq with hy'
      have huy : u * y' = y' := by rw [hy', ← mul_assoc, ← mul_assoc, huu]
      have hyu : y' * u = y' := by rw [hy', mul_assoc, (hu f).2]
      have hxe : x' * e P f.leftSeq = x' := by rw [mul_assoc, e_mul_self]
      have hye : y' * e P f.rightSeq = y' := by rw [mul_assoc, e_mul_self]
      set T := ((B.repr (X.mkQ x')).sum fun i c => c • (v i * e P f.leftSeq))
      have hmod : x' - ((B.repr (X.mkQ x')).sum fun i c => c • v i) ∈ X := by
        refine (Submodule.Quotient.eq X).1 ?_
        show X.mkQ x' = X.mkQ _
        simp only [Finsupp.sum, map_sum, map_smul, hv]
        exact (B.linearCombination_repr _).symm
      have hT : x' - T ∈ X := by
        have := hX _ hmod (e P f.leftSeq)
        simpa only [sub_mul, hxe, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, T] using this
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      have hzero : Θ (juxtapose P ν ν' ((x' - T) ⊗ₜ y') * wd f) = 0 := by
        have h' := hUfix ((x' - T) ⊗ₜ y') f
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, huy] at h'
        rw [← h', hker, h']
        refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
        rw [TensorProduct.map_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).2 hT,
          TensorProduct.zero_tmul]
      rw [TensorProduct.sub_tmul, map_sub, sub_mul, map_sub, sub_eq_zero] at hzero
      rw [hzero]
      simp only [q, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply, g,
        Finsupp.linearCombination_single, T, Finsupp.sum, TensorProduct.sum_tmul, map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul', map_smul, smul_mul_assoc, map_smul, smul_assoc]
      congr 1
      have hfx := hUfix ((v i * e P f.leftSeq) ⊗ₜ e P f.rightSeq) f
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, (hu f).1] at hfx
      have := hlin y' (juxtapose P ν ν' ((v i * e P f.leftSeq) ⊗ₜ e P f.rightSeq) * wd f)
      rw [hfx, ← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, huy, hyu,
        hye] at this
      rw [this]
  show g (Q (co m)) = m
  simp only [Q, map_sum, hgterm]
  rw [← map_sum]
  refine Eq.trans (congrArg Θ ?_) (hco m)
  rw [hV]

end FloerLinks.Webster.RedKLR
