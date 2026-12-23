/-
The planes of the adjoint action of a maximal torus.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Elliptic
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The planes of a maximal torus

Let `t` be a maximal abelian subspace of the Lie algebra of a compact Lie group with an invariant
inner product.  The minimal subspaces that are invariant under the bracket with `t` and meet `t`
trivially are planes rotated by `t`.  A rotation of the plane determines it: otherwise the
bracket with a vector of the plane would have negative squared norm.  So two planes are equal
or orthogonal, there are finitely many of them, and an invariant subspace outside `t` contains
one of them.

## Main results

* `Goldman.CompactErgodicity.IsRootPlane`: a plane of `t`.
* `Goldman.CompactErgodicity.mem_span_pair_of_rotation`: a rotation determines its plane.
* `Goldman.CompactErgodicity.finite_setOf_isRootPlane`: there are finitely many planes.
* `Goldman.CompactErgodicity.sup_eq_top_of_forall_isRootPlane`: an invariant subspace to which
  no plane is orthogonal, together with `t`, is everything.
-/

open LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **plane of `t`** for a bracket `β`: a non-zero subspace meeting `t` trivially that is
minimal among the subspaces invariant under the bracket with `t`. -/
structure IsRootPlane (β : E →L[ℝ] E →L[ℝ] E) (t P : Submodule ℝ E) : Prop where
  ne_bot : P ≠ ⊥
  disjoint : Disjoint P t
  invariant : ∀ x ∈ t, ∀ u ∈ P, β x u ∈ P
  minimal : ∀ N : Submodule ℝ E, N ≠ ⊥ → N ≤ P → (∀ x ∈ t, ∀ u ∈ N, β x u ∈ N) → N = P

variable [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
include hB hsym in
/-- A rotated pair is orthogonal, of equal norms, and orthogonal to an abelian subspace that
contains the rotating vector. -/
theorem rotation_pair_orthogonal {v w : E} {x₀ : E} {c : ℝ} (hc : c ≠ 0)
    (hv : structureForm 𝓘(ℝ, E) G x₀ v = c • w) (hw : structureForm 𝓘(ℝ, E) G x₀ w = -(c • v)) :
    Bc v w = 0 ∧ Bc w w = Bc v v ∧
      ∀ x, structureForm 𝓘(ℝ, E) G x₀ x = 0 → Bc v x = 0 ∧ Bc w x = 0 := by
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have h1 := hinv x₀ v v
  have h2 := hinv x₀ v w
  rw [hv] at h1 h2
  rw [hw] at h2
  simp only [map_smul, map_neg, smul_apply, smul_eq_mul, hsym w v] at h1 h2
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · exact mul_left_cancel₀ hc (by rw [mul_zero]; linarith)
  · exact mul_left_cancel₀ hc (by linarith)
  · have h3 := hinv x₀ v x
    have h4 := hinv x₀ w x
    rw [hv, hx, map_zero, add_zero] at h3
    rw [hw, hx, map_zero, add_zero] at h4
    simp only [map_smul, map_neg, smul_apply, neg_apply, smul_eq_mul, neg_eq_zero] at h3 h4
    exact ⟨(mul_eq_zero.1 h4).resolve_left hc, (mul_eq_zero.1 h3).resolve_left hc⟩

include hB hsym hpos hmax in
/-- **Multiplicity one.** Two pairs rotated alike by `t` span the same plane. -/
theorem mem_span_pair_of_rotation {φ : E → ℝ} {v w v' w' x₀ : E} (hx₀ : x₀ ∈ t)
    (hφ : φ x₀ ≠ 0) (hv0 : v ≠ 0)
    (hv : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x v = φ x • w)
    (hw : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x w = -(φ x • v))
    (hv' : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x v' = φ x • w')
    (hw' : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x w' = -(φ x • v')) :
    v' ∈ Submodule.span ℝ {v, w} := by
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have hswap := structureForm_swap 𝓘(ℝ, E) G
  obtain ⟨hvw, hww, -⟩ := rotation_pair_orthogonal Bc hB hsym hφ (hv x₀ hx₀) (hw x₀ hx₀)
  have hvv := hpos v hv0
  -- what is left after the projection to the plane
  obtain ⟨a, ha⟩ : ∃ a, a = Bc v' v / Bc v v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Bc v' w / Bc v v := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = v' - a • v - b • w := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = w' - a • w + b • v := ⟨_, rfl⟩
  have hru : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x u = φ x • u' := fun x hx => by
    rw [hu, hu', map_sub, map_sub, map_smul, map_smul, hv x hx, hw x hx, hv' x hx]
    module
  have hru' : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x u' = -(φ x • u) := fun x hx => by
    rw [hu, hu', map_add, map_sub, map_smul, map_smul, hv x hx, hw x hx, hw' x hx]
    module
  have huv : Bc u v = 0 := by
    rw [hu]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsym w v, hvw]
    rw [ha]
    field_simp
    ring
  have huw : Bc u w = 0 := by
    rw [hu]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hww, hvw]
    rw [hb]
    field_simp
    ring
  have hu'v : Bc u' v = 0 := by
    have h := hinv x₀ u v
    rw [hru x₀ hx₀, hv x₀ hx₀] at h
    simp only [map_smul, smul_apply, smul_eq_mul, huw, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hφ
  have hu'w : Bc u' w = 0 := by
    have h := hinv x₀ u w
    rw [hru x₀ hx₀, hw x₀ hx₀] at h
    simp only [map_smul, map_neg, smul_apply, smul_eq_mul, huv, mul_zero, neg_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hφ
  -- both combinations of brackets commute with `t` and are orthogonal to it
  have hzero : ∀ e : E, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x e = 0) →
      (∀ x ∈ t, Bc e x = 0) → e = 0 := fun e h1 h2 =>
    by_contra fun hne => (hpos e hne).ne' (h2 e (hmax e h1))
  have hbr : ∀ p q : E, ∀ x, Bc (structureForm 𝓘(ℝ, E) G p q) x =
      Bc q (structureForm 𝓘(ℝ, E) G x p) := fun p q x => by
    have h := hinv p q x
    rw [hswap x p, map_neg]
    linarith
  have hP : structureForm 𝓘(ℝ, E) G v u + structureForm 𝓘(ℝ, E) G w u' = 0 := hzero _
    (fun x hx => by
      rw [map_add, structureForm_derivation x v u, structureForm_derivation x w u', hv x hx,
        hw x hx, hru x hx, hru' x hx]
      simp only [map_smul, map_neg, smul_apply, neg_apply]
      abel)
    (fun x hx => by
      rw [map_add, add_apply, hbr, hbr, hv x hx, hw x hx]
      simp [huw, hu'v])
  have hQ : structureForm 𝓘(ℝ, E) G w u - structureForm 𝓘(ℝ, E) G v u' = 0 := hzero _
    (fun x hx => by
      rw [map_sub, structureForm_derivation x w u, structureForm_derivation x v u', hv x hx,
        hw x hx, hru x hx, hru' x hx]
      simp only [map_smul, map_neg, smul_apply, neg_apply]
      abel)
    (fun x hx => by
      rw [map_sub, sub_apply, hbr, hbr, hv x hx, hw x hx]
      simp [huv, hu'w])
  -- the coroot is positive on the plane
  have hht : structureForm 𝓘(ℝ, E) G v w ∈ t := hmax _ fun x hx => by
    rw [structureForm_derivation x v w, hv x hx, hw x hx]
    simp [structureForm_self]
  have hform : ∀ x ∈ t, Bc (structureForm 𝓘(ℝ, E) G v w) x = φ x * Bc v v := fun x hx => by
    rw [hbr, hv x hx, map_smul, smul_eq_mul, hww]
  have hne : structureForm 𝓘(ℝ, E) G v w ≠ 0 := fun h0 => by
    have h := hform x₀ hx₀
    rw [h0, map_zero, zero_apply] at h
    exact (mul_ne_zero hφ hvv.ne') h.symm
  have hpositive : 0 < φ (structureForm 𝓘(ℝ, E) G v w) :=
    pos_of_mul_pos_left (by rw [← hform _ hht]; exact hpos _ hne) hvv.le
  -- the sign
  have hjac : structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G w u') =
      structureForm 𝓘(ℝ, E) G (structureForm 𝓘(ℝ, E) G v w) u' +
        structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G v u') :=
    structureForm_derivation v w u'
  have h1 := hinv v u (structureForm 𝓘(ℝ, E) G w u')
  have h2 := hinv w u (structureForm 𝓘(ℝ, E) G v u')
  rw [hjac, map_add, hru' _ hht, map_neg, map_smul, smul_eq_mul,
    eq_neg_of_add_eq_zero_right hP, map_neg] at h1
  rw [← sub_eq_zero.1 hQ] at h2
  rw [← sub_eq_zero.1 hQ] at h1
  have hnn : ∀ p : E, 0 ≤ Bc p p := fun p => by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact (hpos p hp).le
  have h3 := hnn (structureForm 𝓘(ℝ, E) G w u)
  have h4 := hnn (structureForm 𝓘(ℝ, E) G v u)
  have hu0 : u = 0 := by
    by_contra hne'
    nlinarith [hpos u hne']
  rw [hu, sub_sub, sub_eq_zero] at hu0
  rw [hu0]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

include hB hpos habel in
/-- A joint eigenvector of the squares of the brackets with `t` starts a pair rotated by `t`. -/
theorem exists_rotation_of_eigenvector {z : E}
    (hz : ∀ x ∈ t, ∀ y ∈ t, ∃ c : ℝ,
      structureForm 𝓘(ℝ, E) G x (structureForm 𝓘(ℝ, E) G y z) = c • z)
    {x₀ : E} (hx₀ : x₀ ∈ t) (hne : structureForm 𝓘(ℝ, E) G x₀ z ≠ 0) :
    ∃ (φ : E → ℝ) (k : ℝ), φ x₀ ≠ 0 ∧
      (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x z = φ x • k • structureForm 𝓘(ℝ, E) G x₀ z) ∧
      ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x (k • structureForm 𝓘(ℝ, E) G x₀ z) = -(φ x • z) := by
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  obtain ⟨c₀, hc₀⟩ := hz x₀ hx₀ x₀ hx₀
  have hzz : 0 < Bc z z := hpos z fun h => hne (by rw [h, map_zero])
  have hneg : c₀ < 0 := by
    have h1 := hinv x₀ (structureForm 𝓘(ℝ, E) G x₀ z) z
    rw [hc₀, map_smul, smul_apply, smul_eq_mul] at h1
    nlinarith [hpos _ hne]
  choose c hc using fun x (hx : x ∈ t) => hz x hx x₀ hx₀
  have hr : √(-c₀) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hneg)).ne'
  classical
  refine ⟨fun x => if hx : x ∈ t then -(c x hx) / √(-c₀) else 0, (√(-c₀))⁻¹, ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hself : c x₀ hx₀ = c₀ := smul_left_injective ℝ (m := z)
      (fun h => hne (by rw [h, map_zero])) ((hc x₀ hx₀).symm.trans hc₀)
    simp [hx₀, hself, hr]
  · simp only [hx, dite_true]
    refine smul_right_injective E hneg.ne ?_
    change c₀ • _ = c₀ • _
    rw [smul_smul, smul_smul, ← map_smul, ← hc₀,
      structureForm_derivation x x₀ (structureForm 𝓘(ℝ, E) G x₀ z), habel x hx x₀ hx₀, hc x hx]
    simp only [map_zero, zero_apply, zero_add, map_smul]
    congr 1
    field_simp
    rw [Real.sq_sqrt (neg_nonneg.2 hneg.le)]
    ring
  · simp only [hx, dite_true]
    rw [map_smul, hc x hx, smul_smul, ← neg_smul]
    congr 1
    field_simp

include hB hsym hpos habel hmax in
/-- An invariant subspace outside `t` contains a pair rotated by `t`. -/
theorem exists_rotation_le {N : Submodule ℝ E}
    (hN : ∀ x ∈ t, ∀ u ∈ N, structureForm 𝓘(ℝ, E) G x u ∈ N)
    (hle : ¬ N ≤ t) :
    ∃ φ : E → ℝ, ∃ v ∈ N, ∃ w ∈ N, v ≠ 0 ∧ (∃ x₀ ∈ t, φ x₀ ≠ 0) ∧
      (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x v = φ x • w) ∧
      ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x w = -(φ x • v) := by
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have hcomm : ∀ x ∈ t, ∀ y ∈ t, ∀ e, structureForm 𝓘(ℝ, E) G x
      (structureForm 𝓘(ℝ, E) G y e) = structureForm 𝓘(ℝ, E) G y
        (structureForm 𝓘(ℝ, E) G x e) := fun x hx y hy e => by
    rw [structureForm_derivation x y e, habel x hx y hy]
    simp
  let T : t × t → E →ₗ[ℝ] E := fun i =>
    (structureForm 𝓘(ℝ, E) G (i.1 : E) ∘L structureForm 𝓘(ℝ, E) G (i.2 : E)).toLinearMap
  have hTapply : ∀ i e, T i e = structureForm 𝓘(ℝ, E) G (i.1 : E)
      (structureForm 𝓘(ℝ, E) G (i.2 : E) e) := fun i e => rfl
  have hTN : ∀ i, ∀ u ∈ N, T i u ∈ N := fun i u hu => hN _ i.1.2 _ (hN _ i.2.2 u hu)
  let T' : t × t → N →ₗ[ℝ] N := fun i => (T i).restrict (hTN i)
  have hspan := span_jointEigenvectors_eq_top
    ((Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ).compl₁₂ N.subtype N.subtype)
    (fun x y => hsym x y) (fun x hx => hpos x fun h => hx (Subtype.ext h)) T'
    (fun i u v => by
      change Bc (T i u) v = Bc (u : E) (T i v)
      rw [hTapply, hTapply, hcomm _ i.1.2 _ i.2.2 v]
      linarith [hinv i.1.1 (structureForm 𝓘(ℝ, E) G (i.2 : E) u) v,
        hinv i.2.1 u (structureForm 𝓘(ℝ, E) G (i.1 : E) v)])
    (fun i j => LinearMap.ext fun e => Subtype.ext <| by
      change T i (T j e) = T j (T i e)
      rw [hTapply, hTapply, hTapply, hTapply]
      rw [hcomm _ i.2.2 _ j.1.2, hcomm _ i.2.2 _ j.2.2, hcomm _ i.1.2 _ j.1.2,
        hcomm _ i.1.2 _ j.2.2])
  obtain ⟨z, hz, hzt⟩ : ∃ z : N, (∀ i, ∃ c : ℝ, T' i z = c • z) ∧ (z : E) ∉ t := by
    by_contra h
    push Not at h
    refine hle fun u hu => ?_
    have : (⟨u, hu⟩ : N) ∈ Submodule.span ℝ {z : N | ∀ i, ∃ c : ℝ, T' i z = c • z} :=
      hspan ▸ Submodule.mem_top
    exact (Submodule.span_le.2 (show _ ⊆ ((t.comap N.subtype : Submodule ℝ N) : Set N) from
      fun z hz => h z hz) this : _)
  obtain ⟨x₀, hx₀, hne⟩ : ∃ x₀ ∈ t, structureForm 𝓘(ℝ, E) G x₀ (z : E) ≠ 0 := by
    by_contra h
    push Not at h
    exact hzt (hmax _ h)
  obtain ⟨φ, k, hφ, hv, hw⟩ := exists_rotation_of_eigenvector Bc hB hpos habel
    (fun x hx y hy => (hz (⟨x, hx⟩, ⟨y, hy⟩)).imp fun c hc => congrArg Subtype.val hc) hx₀ hne
  exact ⟨φ, z, z.2, _, N.smul_mem k (hN x₀ hx₀ _ z.2), fun h => hzt (h ▸ t.zero_mem),
    ⟨x₀, hx₀, hφ⟩, hv, hw⟩

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The plane of a rotated pair is invariant. -/
theorem span_pair_invariant {φ : E → ℝ} {v w : E}
    (hv : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x v = φ x • w)
    (hw : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x w = -(φ x • v)) :
    ∀ x ∈ t, ∀ u ∈ Submodule.span ℝ {v, w},
      structureForm 𝓘(ℝ, E) G x u ∈ Submodule.span ℝ {v, w} := by
  intro x hx u hu
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
  exact Submodule.mem_span_pair.2 ⟨-(b * φ x), a * φ x, by
    rw [map_add, map_smul, map_smul, hv x hx, hw x hx]
    module⟩

include hB hsym hpos habel hmax in
/-- **A plane of `t` is rotated by `t`** about any of its non-zero vectors. -/
theorem IsRootPlane.exists_rotation {P : Submodule ℝ E}
    (hP : IsRootPlane (structureForm 𝓘(ℝ, E) G) t P) {u : E} (hu : u ∈ P) (hu0 : u ≠ 0) :
    ∃ φ : E → ℝ, ∃ u' ∈ P, (∃ x₀ ∈ t, φ x₀ ≠ 0) ∧ P = Submodule.span ℝ {u, u'} ∧
      (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x u = φ x • u') ∧
      ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x u' = -(φ x • u) := by
  obtain ⟨φ, v, hvP, w, hwP, hv0, hx₀, hv, hw⟩ :=
    exists_rotation_le Bc hB hsym hpos habel hmax hP.invariant
      fun hle => hP.ne_bot (disjoint_self.1 (hP.disjoint.mono_right hle))
  have hspan : Submodule.span ℝ {v, w} = P :=
    hP.minimal _ (fun h => hv0 ((Submodule.mem_bot ℝ).1 (h ▸ Submodule.subset_span (by simp))))
      (Submodule.span_le.2 (Set.insert_subset hvP (Set.singleton_subset_iff.2 hwP)))
      (span_pair_invariant hv hw)
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hspan ▸ hu)
  have hu' : a • w - b • v ∈ P := P.sub_mem (P.smul_mem _ hwP) (P.smul_mem _ hvP)
  have h1 : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x (a • v + b • w) =
      φ x • (a • w - b • v) := fun x hx => by
    rw [map_add, map_smul, map_smul, hv x hx, hw x hx]
    module
  have h2 : ∀ x ∈ t, structureForm 𝓘(ℝ, E) G x (a • w - b • v) =
      -(φ x • (a • v + b • w)) := fun x hx => by
    rw [map_sub, map_smul, map_smul, hv x hx, hw x hx]
    module
  exact ⟨φ, _, hu', hx₀, (hP.minimal _
    (fun h => hu0 ((Submodule.mem_bot ℝ).1 (h ▸ Submodule.subset_span (by simp))))
    (Submodule.span_le.2 (Set.insert_subset hu (Set.singleton_subset_iff.2 hu')))
    (span_pair_invariant h1 h2)).symm, h1, h2⟩

include hB hsym hpos habel hmax in
/-- An invariant subspace outside `t` contains a plane of `t`. -/
theorem exists_isRootPlane_le {N : Submodule ℝ E}
    (hN : ∀ x ∈ t, ∀ u ∈ N, structureForm 𝓘(ℝ, E) G x u ∈ N)
    (hle : ¬ N ≤ t) : ∃ P ≤ N, IsRootPlane (structureForm 𝓘(ℝ, E) G) t P := by
  obtain ⟨φ, v, hvN, w, hwN, hv0, ⟨x₀, hx₀, hφ⟩, hv, hw⟩ :=
    exists_rotation_le Bc hB hsym hpos habel hmax hN hle
  obtain ⟨-, -, horth⟩ := rotation_pair_orthogonal Bc hB hsym hφ (hv x₀ hx₀) (hw x₀ hx₀)
  have hdisj : Disjoint (Submodule.span ℝ {v, w}) t := Submodule.disjoint_def.2 fun e he het => by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 he
    by_contra hne
    obtain ⟨h1, h2⟩ := horth _ (habel x₀ hx₀ _ het)
    refine (hpos _ hne).ne' ?_
    rw [show Bc (a • v + b • w) = a • Bc v + b • Bc w by simp, add_apply, smul_apply,
      smul_apply, h1, h2]
    simp
  refine ⟨_, Submodule.span_le.2 (Set.insert_subset hvN (Set.singleton_subset_iff.2 hwN)),
    ⟨fun h => hv0 ((Submodule.mem_bot ℝ).1 (h ▸ Submodule.subset_span (by simp))), hdisj,
      span_pair_invariant hv hw, fun N' hN0 hN' hinv' => le_antisymm hN' ?_⟩⟩
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hN' he)
  have hd : a • w - b • v ∈ N' := by
    have h := hinv' x₀ hx₀ _ he
    rwa [map_add, map_smul, map_smul, hv x₀ hx₀, hw x₀ hx₀,
      show a • φ x₀ • w + b • -(φ x₀ • v) = φ x₀ • (a • w - b • v) by module,
      Submodule.smul_mem_iff _ hφ] at h
  have hab : a ^ 2 + b ^ 2 ≠ 0 := fun h => he0 (by
    rw [show a = 0 by nlinarith, show b = 0 by nlinarith]; simp)
  refine Submodule.span_le.2 (Set.insert_subset ?_ (Set.singleton_subset_iff.2 ?_))
  · refine (Submodule.smul_mem_iff _ hab).1 ?_
    rw [show (a ^ 2 + b ^ 2) • v = a • (a • v + b • w) - b • (a • w - b • v) by module]
    exact N'.sub_mem (N'.smul_mem _ he) (N'.smul_mem _ hd)
  · refine (Submodule.smul_mem_iff _ hab).1 ?_
    rw [show (a ^ 2 + b ^ 2) • w = b • (a • v + b • w) + a • (a • w - b • v) by module]
    exact N'.add_mem (N'.smul_mem _ he) (N'.smul_mem _ hd)

include hB hsym hpos habel hmax in
/-- **Two planes of `t` are equal or orthogonal.** -/
theorem IsRootPlane.eq_or_orthogonal {P Q : Submodule ℝ E}
    (hP : IsRootPlane (structureForm 𝓘(ℝ, E) G) t P)
    (hQ : IsRootPlane (structureForm 𝓘(ℝ, E) G) t Q) : P = Q ∨ ∀ u ∈ P, ∀ v ∈ Q, Bc u v = 0 := by
  refine or_iff_not_imp_right.2 fun hne => ?_
  push Not at hne
  obtain ⟨u, hu, v, hv, huv⟩ := hne
  have hu0 : u ≠ 0 := fun h => huv (by simp [h])
  have hv0 : v ≠ 0 := fun h => huv (by simp [h])
  obtain ⟨φ, u', -, ⟨x₀, hx₀, hφ⟩, hPs, hu1, hu2⟩ :=
    hP.exists_rotation Bc hB hsym hpos habel hmax hu hu0
  obtain ⟨ψ, v', hv', -, hQs, hv1, hv2⟩ :=
    hQ.exists_rotation Bc hB hsym hpos habel hmax hv hv0
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have hsq : ∀ x ∈ t, ∀ y ∈ t, φ x * φ y = ψ x * ψ y := fun x hx y hy => by
    have e1 := hinv x (structureForm 𝓘(ℝ, E) G y u) v
    have e2 := hinv y u (structureForm 𝓘(ℝ, E) G x v)
    rw [hu1 y hy, hv1 x hx] at e1 e2
    simp only [map_smul, hu2 x hx] at e1
    simp only [map_smul, hv2 y hy] at e2
    simp only [map_smul, map_neg, smul_apply, neg_apply, smul_eq_mul] at e1 e2
    exact mul_right_cancel₀ huv (by linarith)
  have hψ : ψ x₀ ≠ 0 := fun h => hφ (by simpa [h] using hsq x₀ hx₀ x₀ hx₀)
  set c := φ x₀ / ψ x₀ with hc
  have hψφ : ∀ x ∈ t, ψ x = c * φ x := fun x hx => by
    rw [hc, div_mul_eq_mul_div, eq_div_iff hψ, mul_comm (φ x₀)]
    exact (hsq x hx x₀ hx₀).symm
  have hcc : c * c = 1 := by
    rw [hc, div_mul_div_comm, hsq x₀ hx₀ x₀ hx₀, div_self (mul_ne_zero hψ hψ)]
  have hvP : v ∈ P := hPs ▸ mem_span_pair_of_rotation Bc hB hsym hpos hmax
    (w' := c • v') hx₀ hφ hu0 hu1 hu2
    (fun x hx => by rw [hv1 x hx, hψφ x hx, smul_smul, mul_comm c])
    (fun x hx => by
      rw [map_smul, hv2 x hx, hψφ x hx, smul_neg, smul_smul, ← mul_assoc, hcc, one_mul])
  have hinf : P ⊓ Q ≠ ⊥ := fun h => hv0 ((Submodule.mem_bot ℝ).1 (h ▸ ⟨hvP, hv⟩))
  have hPQ : ∀ x ∈ t, ∀ e ∈ P ⊓ Q, structureForm 𝓘(ℝ, E) G x e ∈ P ⊓ Q := fun x hx e he =>
    ⟨hP.invariant x hx e he.1, hQ.invariant x hx e he.2⟩
  exact (hP.minimal _ hinf inf_le_left hPQ).symm.trans (hQ.minimal _ hinf inf_le_right hPQ)

include hB hsym hpos habel hmax in
/-- **There are finitely many planes of `t`.** -/
theorem finite_setOf_isRootPlane :
    {P : Submodule ℝ E | IsRootPlane (structureForm 𝓘(ℝ, E) G) t P}.Finite := by
  choose u hu hu0 using fun P : {P : Submodule ℝ E | IsRootPlane (structureForm 𝓘(ℝ, E) G) t P} =>
    Submodule.exists_mem_ne_zero_of_ne_bot P.2.ne_bot
  have hli : LinearIndependent ℝ u :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho
      (B := (Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ))
      (LinearMap.BilinForm.iIsOrtho_def.2 fun i j hij =>
        (IsRootPlane.eq_or_orthogonal Bc hB hsym hpos habel hmax i.2 j.2).resolve_left
          (fun h => hij (Subtype.ext h)) _ (hu i) _ (hu j))
      fun i => (hpos _ (hu0 i)).ne'
  exact Set.finite_coe_iff.1 hli.finite

include hB hsym hpos habel hmax in
/-- **An invariant subspace to which no plane of `t` is orthogonal** spans everything with `t`. -/
theorem sup_eq_top_of_forall_isRootPlane {M : Submodule ℝ E}
    (hM : ∀ x ∈ t, ∀ u ∈ M, structureForm 𝓘(ℝ, E) G x u ∈ M)
    (h : ∀ P, IsRootPlane (structureForm 𝓘(ℝ, E) G) t P → ∃ u ∈ P, ∃ m ∈ M, Bc u m ≠ 0) :
    t ⊔ M = ⊤ := by
  let b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := Bc.toLinearMap₁₂
  let N : Submodule ℝ E := LinearMap.BilinForm.orthogonal b (t ⊔ M)
  have hinv := structureForm_invariant 𝓘(ℝ, E) (G := G) Bc hB
  have hmem : ∀ e, e ∈ N ↔ ∀ m ∈ t ⊔ M, Bc m e = 0 := fun e => Iff.rfl
  have hM' : ∀ x ∈ t, ∀ m ∈ t ⊔ M, structureForm 𝓘(ℝ, E) G x m ∈ t ⊔ M := fun x hx m hm => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hm
    rw [map_add, habel x hx y hy, zero_add]
    exact Submodule.mem_sup_right (hM x hx z hz)
  have hN : N ≤ t := by
    by_contra hle
    obtain ⟨P, hPN, hP⟩ := exists_isRootPlane_le Bc hB hsym hpos habel hmax
      (N := N) (fun x hx e he => (hmem _).2 fun m hm => by
        linarith [hinv x m e, (hmem e).1 he _ (hM' x hx m hm)]) hle
    obtain ⟨e, he, m, hm, hne⟩ := h P hP
    exact hne (by rw [hsym]; exact (hmem e).1 (hPN he) m (Submodule.mem_sup_right hm))
  have hbot : N = ⊥ := (Submodule.eq_bot_iff _).2 fun e he => by_contra fun hne =>
    (hpos e hne).ne' ((hmem e).1 he e (Submodule.mem_sup_left (hN he)))
  have hnd : LinearMap.BilinForm.Nondegenerate b :=
    ⟨fun e he => by_contra fun hne => (hpos e hne).ne' (he e),
      fun e he => by_contra fun hne => (hpos e hne).ne' (he e)⟩
  have hrefl : LinearMap.BilinForm.IsRefl b := fun x y hxy => (hsym y x).trans hxy
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl (t ⊔ M),
    show LinearMap.BilinForm.orthogonal b (t ⊔ M) = ⊥ from hbot]
  exact LinearMap.BilinForm.orthogonal_bot

end Goldman.CompactErgodicity
