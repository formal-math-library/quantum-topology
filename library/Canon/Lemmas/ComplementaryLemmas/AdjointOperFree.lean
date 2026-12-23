/-
The Borel subgroup acts freely on opers.
-/
import Canon.Lemmas.ComplementaryLemmas.AdjointOper
import Canon.Lemmas.ComplementaryLemmas.PrincipalGrading
import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpUniversal

/-!
# Opers have no automorphisms

Let `𝔤` be a semisimple Lie algebra and `B` the Borel subgroup of the group of adjoint type, as in a
`BorelGaugeDatum`.

* `eq_one_of_gauge`: an element of `B(R⟦t⟧)` that fixes a connection
  `t ∂_t + ∑ t ^ d_i φ_i(t) f_i + q(t)`, where the `φ_i(0)` are units and `q` has values in the
  Borel subalgebra, is the identity.  The same holds for every algebra `S` with a derivation in
  place of `R⟦t⟧` and `t ∂_t` (`eq_one_of_derivation`).
* `existsUnique_act`: so the structure group acts simply transitively on the frames of an oper, the
  fibres of `BorelGaugeDatum.OperFrame.proj`.

The proof compares the element with the identity along the filtration of `𝔤` by the heights of the
roots (`Canon.Lemmas.ComplementaryLemmas.PrincipalGrading`).
-/

noncomputable section

open PowerSeries TensorProduct

namespace ComplementaryLemmas.AdjointOper

open PrincipalFiltration

variable {ι k 𝔤 : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {H : LieSubalgebra k 𝔤} (D : BorelGaugeDatum ι H) {S : Type*} [CommRing S] [Algebra k S]

/-- The Borel subalgebra lies in the degrees at least zero. -/
theorem borel_le_above {x : S ⊗[k] 𝔤} (hx : x ∈ D.borel.toSubmodule.baseChange S) :
    x ∈ above D.toBasis S 0 := by
  have h1 (m : 𝔤) (hm : m ∈ D.borel) : (1 : S) ⊗ₜ[k] m ∈ above D.toBasis S 0 := by
    induction hm using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx
      · exact deg_le_fil le_rfl (tmul_h_mem 1 i)
      · exact deg_le_fil zero_le_one (tmul_e_mem 1 i)
    | zero => rw [tmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [tmul_smul]; exact Submodule.smul_mem _ _ hx
    | lie x y _ _ hx hy =>
      have h3 := lie_mem_fil hx hy
      rwa [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, add_zero] at h3
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact h1 m hm
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul s x _ hx => exact smul_mem_above s hx

/-- The element that gives the grading lies in the Borel subalgebra. -/
theorem height_mem_borel : (1 : S) ⊗ₜ[k] height D.toBasis ∈ D.borel.toSubmodule.baseChange S :=
  Submodule.tmul_mem_baseChange_of_mem _ (sum_mem fun i _ =>
    LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))

/-- Elements of the Borel subgroup that commute with a connection are trivial on the graded Lie
algebra. -/
theorem sub_mem_above [FiniteDimensional k 𝔤] [LieAlgebra.HasTrivialRadical k 𝔤] {u : ι → S}
    (hu : ∀ i s, u i * s = 0 → s = 0) {g : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)}
    (hg : g ∈ D.arcBorel S) {T : S ⊗[k] 𝔤 →ₗ[k] S ⊗[k] 𝔤}
    (hTp : ∀ m, ∀ x ∈ above D.toBasis S m, T x - ⁅∑ i, u i ⊗ₜ[k] D.f i, x⁆ ∈ above D.toBasis S m)
    (hgT : ∀ x, g.1 (T x) = T (g.1 x)) (m : ℤ) (x : S ⊗[k] 𝔤) (hx : x ∈ above D.toBasis S m) :
    g.1 x - x ∈ above D.toBasis S (m + 1) := by
  obtain ⟨h1, h2, h3⟩ := hg
  choose c hc using h3
  obtain ⟨f, hf⟩ : ∃ f : ι → S ⊗[k] 𝔤, ∀ i, f i = 1 ⊗ₜ[k] D.f i := ⟨_, fun _ => rfl⟩
  have hsf (i : ι) (s : S) : s ⊗ₜ[k] D.f i = s • f i := by
    rw [hf, smul_tmul', smul_eq_mul, mul_one]
  have hf1 (i : ι) : f i ∈ degree D.toBasis S (-1) := hf i ▸ tmul_f_mem 1 i
  replace hc (i : ι) : g.1 (f i) - (c i : S) • f i ∈ above D.toBasis S 0 := by
    have h4 := borel_le_above D (hc i)
    rwa [← hf, hsf] at h4
  set ρ : S ⊗[k] 𝔤 := 1 ⊗ₜ[k] height D.toBasis with hρ
  have hρ0 : ρ ∈ above D.toBasis S 0 := borel_le_above D (height_mem_borel D)
  have hgρ : g.1 ρ ∈ above D.toBasis S 0 := borel_le_above D ((h2 _).2 (height_mem_borel D))
  have hρf (i : ι) : ⁅ρ, f i⁆ = - f i := by
    have := mem_deg.1 (hf1 i)
    rwa [Int.cast_neg, Int.cast_one, neg_one_smul] at this
  -- `g` fixes `ρ` up to positive degrees
  have hξ : g.1 ρ - ρ ∈ above D.toBasis S 1 := by
    refine mem_above_succ (n := 0) le_rfl (sub_mem hgρ hρ0) fun i => ?_
    have h4 := h1 ρ (f i)
    rw [hρf, map_neg] at h4
    have h5 : (c i : S) • ⁅g.1 ρ - ρ, f i⁆ = -(g.1 (f i) - (c i : S) • f i) -
          ⁅g.1 ρ, g.1 (f i) - (c i : S) • f i⁆ := by
      rw [lie_sub, ← h4, sub_lie, hρf, lie_smul, smul_sub, smul_neg]
      abel
    have h6 := lie_mem_fil hgρ (hc i)
    rw [add_zero] at h6
    replace h6 := smul_mem_above (↑(c i)⁻¹ : S) (sub_mem (neg_mem (hc i)) h6)
    rwa [← h5, smul_smul, Units.inv_mul, one_smul, hf] at h6
  -- `g` preserves the filtration
  have hgF (m : ℤ) (x : S ⊗[k] 𝔤) (hx : x ∈ above D.toBasis S m) :
      g.1 x ∈ above D.toBasis S m := by
    refine fil_induction (fun x => g.1 x ∈ above D.toBasis S m) hx (fun n hn x hx => ?_)
      (by rw [map_zero]; exact zero_mem _) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    refine fil_anti hn ?_
    have h4 := h1 ρ x
    have h4' : g.1 ((n : k) • x) = (n : k) • g.1 x := (g.1.restrictScalars k).map_smul _ _
    rw [mem_deg.1 hx, h4'] at h4
    have up (j : ℕ) : g.1 x ∈ above D.toBasis S (n - j) → g.1 x ∈ above D.toBasis S n := by
      induction j with
      | zero => exact fun h => by simpa using h
      | succ j ih =>
        intro h
        refine ih ?_
        have h5 := add_mem (fil_anti (by push_cast; omega) (lie_sub_smul_mem h))
          (fil_anti (m := n - j) (by push_cast; omega) (lie_mem_fil hξ h))
        have h6 : (1 + j : k) ≠ 0 := by
          rw [add_comm]
          exact Nat.cast_add_one_ne_zero j
        have h7 : ⁅ρ, g.1 x⁆ - ((n - (j + 1 : ℕ) : ℤ) : k) • g.1 x + ⁅g.1 ρ - ρ, g.1 x⁆ =
            (1 + j : k) • g.1 x := by
          rw [sub_lie, ← h4]
          push_cast
          module
        rwa [h7, Submodule.smul_mem_iff _ h6] at h5
    obtain ⟨n0, h5⟩ := exists_mem_above D.toBasis (g.1 x)
    exact up (n - n0).toNat (fil_anti (by omega) h5)
  -- `g` fixes the `f i` up to degrees at least zero
  have hgf (i : ι) : g.1 (f i) - f i ∈ above D.toBasis S 0 := by
    set p : S ⊗[k] 𝔤 := ∑ i, u i ⊗ₜ[k] D.f i with hp
    have hp1 : p ∈ degree D.toBasis S (-1) := sum_mem fun i _ => tmul_f_mem _ i
    have hpρ : ⁅p, ρ⁆ = p := by
      rw [← lie_skew, mem_deg.1 hp1, Int.cast_neg, Int.cast_one, neg_one_smul, neg_neg]
    have hw := hTp 0 ρ hρ0
    rw [hpρ] at hw
    have hTξ := add_mem (fil_anti zero_le_one (hTp 1 _ hξ))
      (fil_anti (m := 0) (by omega) (lie_mem_fil (deg_le_fil le_rfl hp1) hξ))
    rw [sub_add_cancel] at hTξ
    have h4 : g.1 p - p ∈ above D.toBasis S 0 := by
      have h5 : g.1 p - p = T (g.1 ρ - ρ) - (g.1 (T ρ - p) - (T ρ - p)) := by
        rw [map_sub, map_sub, hgT]
        abel
      rw [h5]
      exact sub_mem hTξ (sub_mem (hgF 0 _ hw) hw)
    have h5 : ∑ i, (u i * (c i - 1)) ⊗ₜ[k] D.f i = 0 := by
      refine eq_zero_of_mem (sum_mem fun i _ => tmul_f_mem _ i) ?_
      have h6 : ∑ i, (u i * (c i - 1)) ⊗ₜ[k] D.f i =
          g.1 p - p - ∑ i, u i • (g.1 (f i) - (c i : S) • f i) := by
        simp only [hp, hsf, map_sum, map_smul, mul_sub, sub_smul, mul_one, smul_sub, smul_smul,
          Finset.sum_sub_distrib]
        abel
      rw [h6]
      exact sub_mem h4 (sum_mem fun i _ => smul_mem_above _ (hc i))
    have h6 : (c i : S) = 1 := sub_eq_zero.1 (hu i _ (eq_zero_of_sum_tmul D.toBasis h5 i))
    have h7 := hc i
    rwa [h6, one_smul] at h7
  -- the same for the `h i` and the `e i`
  have hN (x y : S ⊗[k] 𝔤) :
      ⁅g.1 x - x, y⁆ = g.1 ⁅x, y⁆ - ⁅x, y⁆ - ⁅g.1 x, g.1 y - y⁆ := by
    rw [h1, sub_lie, lie_sub]
    abel
  have hgh (i : ι) : g.1 (1 ⊗ₜ[k] D.h i) - 1 ⊗ₜ[k] D.h i ∈ above D.toBasis S 1 := by
    have h4 := hgF 0 _ (deg_le_fil le_rfl (tmul_h_mem 1 i))
    refine mem_above_succ (n := 0) le_rfl (sub_mem h4 (deg_le_fil le_rfl (tmul_h_mem 1 i)))
      fun j => ?_
    have h5 : ⁅(1 : S) ⊗ₜ[k] D.h i, f j⁆ = (-D.A j i) • f j := by
      rw [hf, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, D.lie_h_f]
      exact map_zsmul (TensorProduct.mk k S 𝔤 1) _ _
    rw [← hf, hN, h5, map_zsmul, ← smul_sub]
    exact sub_mem (zsmul_mem (hgf j) _) (by simpa only [add_zero] using lie_mem_fil h4 (hgf j))
  have hge (i : ι) : g.1 (1 ⊗ₜ[k] D.e i) - 1 ⊗ₜ[k] D.e i ∈ above D.toBasis S (1 + 1) := by
    have h4 := hgF 1 _ (deg_le_fil le_rfl (tmul_e_mem 1 i))
    refine mem_above_succ zero_le_one (sub_mem h4 (deg_le_fil le_rfl (tmul_e_mem 1 i)))
      fun j => ?_
    rw [← hf, hN, hf]
    refine sub_mem ?_ (by simpa only [add_zero, hf] using lie_mem_fil h4 (hgf j))
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    obtain rfl | hij := eq_or_ne i j
    · rw [(D.sl2 i).lie_e_f]
      exact hgh i
    · rw [D.lie_e_f_ne _ _ hij, tmul_zero, map_zero, sub_zero]
      exact zero_mem _
  let G (m : ℤ) : Submodule k (S ⊗[k] 𝔤) :=
    { carrier := {x | x ∈ degree D.toBasis S m ∧ g.1 x - x ∈ above D.toBasis S (m + 1)}
      zero_mem' := ⟨zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by
        rw [map_add, add_sub_add_comm]
        exact add_mem hx.2 hy.2⟩
      smul_mem' := fun a x hx => ⟨Submodule.smul_mem _ _ hx.1, by
        have h4 : g.1 (a • x) = a • g.1 x := (g.1.restrictScalars k).map_smul _ _
        rw [h4, ← smul_sub]
        exact Submodule.smul_mem _ _ hx.2⟩ }
  have hG : ⨆ m, G m = ⊤ := by
    refine iSup_eq_top (b := D.toBasis) (fun {m n x y} hx hy => ⟨lie_mem_deg hx.1 hy.1, ?_⟩)
      (fun m s x hx => ⟨smul_mem_degree s hx.1, ?_⟩) (fun i => ⟨tmul_e_mem 1 i, hge i⟩)
      fun i => ⟨tmul_f_mem 1 i, ?_⟩
    · have h4 : g.1 ⁅x, y⁆ - ⁅x, y⁆ = ⁅g.1 x - x, y⁆ + ⁅g.1 x, g.1 y - y⁆ := by
        rw [hN, sub_add_cancel]
      rw [h4]
      exact add_mem (fil_anti (by omega) (lie_mem_fil hx.2 (deg_le_fil le_rfl hy.1)))
        (fil_anti (by omega) (lie_mem_fil (hgF m x (deg_le_fil le_rfl hx.1)) hy.2))
    · rw [map_smul, ← smul_sub]
      exact smul_mem_above s hx.2
    · rw [← hf]
      exact hgf i
  have hGm : G = degree D.toBasis S :=
    (((LieAlgebra.ad k (S ⊗[k] 𝔤) ρ).eigenspaces_iSupIndep.comp
      (Int.cast_injective (α := k))).le_iff_eq_of_iSup_eq_top hG).1 fun m x hx => hx.1
  refine fil_induction (fun x => g.1 x - x ∈ above D.toBasis S (m + 1)) hx (fun n hn x hx => ?_) ?_
    fun x y hx hy => ?_
  · have hx' : x ∈ G n := by rwa [hGm]
    exact fil_anti (by omega) hx'.2
  · rw [map_zero, sub_zero]
    exact zero_mem _
  · rw [map_add, add_sub_add_comm]
    exact add_mem hx hy

/-- **An element of the Borel subgroup that commutes with a connection is the identity.** -/
theorem eq_one_of_commute [FiniteDimensional k 𝔤] [LieAlgebra.HasTrivialRadical k 𝔤] {u : ι → S}
    (hu : ∀ i s, u i * s = 0 → s = 0) {g : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)}
    (hg : g ∈ D.arcBorel S) {T : S ⊗[k] 𝔤 →ₗ[k] S ⊗[k] 𝔤}
    (hT : ∀ x y, T ⁅x, y⁆ = ⁅T x, y⁆ + ⁅x, T y⁆)
    (hTp : ∀ m, ∀ x ∈ above D.toBasis S m, T x - ⁅∑ i, u i ⊗ₜ[k] D.f i, x⁆ ∈ above D.toBasis S m)
    (hgT : ∀ x, g.1 (T x) = T (g.1 x)) : g = 1 := by
  obtain ⟨M, hM⟩ := exists_bound (S := S) D.toBasis
  have key := sub_mem_fil (k := k) (f := fun i => (1 : S) ⊗ₜ[k] D.f i)
    (tmul_f_mem (b := D.toBasis) 1)
    (sum_mem fun i _ => tmul_f_mem (u i) i) (fun n hn x hx => eq_zero_of_lie_f D.toBasis hn hx)
    (fun n hn x hx => eq_zero_of_sum_lie D.toBasis hu hn hx) (g := g.1.restrictScalars k) hg.1 hT
    hTp hgT (sub_mem_above D hu hg hTp hgT)
  refine Units.ext (LinearMap.ext fun x => sub_eq_zero.1 ?_)
  obtain ⟨m, hm⟩ := exists_mem_above D.toBasis x
  refine fil_induction (fun x => x = 0) (key (M + 1 - m).toNat m x hm)
    (fun n hn x hx => hM n ?_ x hx) rfl fun x y hx hy => ?_
  · omega
  · rw [hx, hy, add_zero]

section Gauge

variable {R : Type*} [CommRing R] [Algebra k R] {d : ι → ℕ}

omit [Fintype ι] [CharZero k] in
/-- A derivation of `S` acts on the Lie algebra `S ⊗ 𝔤` by a derivation. -/
theorem rTensor_lie {δ : S →ₗ[k] S} (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (x y : S ⊗[k] 𝔤) :
    δ.rTensor 𝔤 ⁅x, y⁆ = ⁅δ.rTensor 𝔤 x, y⁆ + ⁅x, δ.rTensor 𝔤 y⁆ := by
  induction x with
  | zero => simp only [zero_lie, map_zero, add_zero]
  | add x x' hx hx' =>
    rw [add_lie, map_add, hx, hx', map_add, add_lie, add_lie]
    abel
  | tmul s a =>
    induction y with
    | zero => simp only [lie_zero, map_zero, add_zero]
    | add y y' hy hy' =>
      rw [lie_add, map_add, hy, hy', map_add, lie_add, lie_add]
      abel
    | tmul s' a' =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul, hδ, add_tmul]
      rw [add_comm, mul_comm s']

/-- A derivation of `S` respects the degrees of `S ⊗ 𝔤`. -/
theorem rTensor_mem_above (b : LieAlgebra.Basis ι H) {δ : S →ₗ[k] S}
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) {m : ℤ} {x : S ⊗[k] 𝔤} (hx : x ∈ above b S m) :
    δ.rTensor 𝔤 x ∈ above b S m := by
  have h1 : δ 1 = 0 := by simpa using hδ 1 1
  refine fil_induction (fun x => δ.rTensor 𝔤 x ∈ above b S m) hx (fun n hn x hx => ?_)
    (by rw [map_zero]; exact zero_mem _) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  refine deg_le_fil hn (mem_deg.2 ?_)
  have h2 := rTensor_lie hδ (1 ⊗ₜ[k] height b) x
  rwa [mem_deg.1 hx, map_smul, LinearMap.rTensor_tmul, h1, zero_tmul, zero_lie, zero_add,
    eq_comm] at h2

/-- An element of `B(S)` that fixes a connection `δ + ∑ u_i f_i + q` is the identity, where `δ` is a
derivation of `S` and the `u_i` are not zero divisors. -/
theorem eq_one_of_derivation {δ : S →ₗ[k] S} (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) {u : ι → S}
    (hu : ∀ i s, u i * s = 0 → s = 0) {q : S ⊗[k] 𝔤} (hq : q ∈ D.borel.toSubmodule.baseChange S)
    {g : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)} (hg : g ∈ D.arcBorel S)
    (h : ∀ x, g.1 (δ.rTensor 𝔤 x + ⁅∑ i, u i ⊗ₜ[k] D.f i + q, x⁆) =
      δ.rTensor 𝔤 (g.1 x) + ⁅∑ i, u i ⊗ₜ[k] D.f i + q, g.1 x⁆) : g = 1 := by
  have := D.finiteDimensional
  have := D.isKilling
  refine eq_one_of_commute D hu hg
    (T := δ.rTensor 𝔤 + LieAlgebra.ad k (S ⊗[k] 𝔤) (∑ i, u i ⊗ₜ[k] D.f i + q)) (fun x y => ?_)
    (fun m x hx => ?_) h
  · simp only [LinearMap.add_apply, LieAlgebra.ad_apply]
    rw [rTensor_lie hδ, leibniz_lie, add_lie (δ.rTensor 𝔤 x), lie_add x]
    abel
  · rw [LinearMap.add_apply, LieAlgebra.ad_apply, add_lie, add_sub_assoc, add_sub_cancel_left]
    exact add_mem (rTensor_mem_above D.toBasis hδ hx) (by
      simpa only [zero_add] using lie_mem_fil (borel_le_above D hq) hx)

/-- **Opers have no automorphisms.** An element of `B(R⟦t⟧)` that fixes a connection is the
identity. -/
theorem eq_one_of_gauge (F : OperForm D R d)
    {g : LinearMap.GeneralLinearGroup R⟦X⟧ (R⟦X⟧ ⊗[k] 𝔤)} (hg : g ∈ D.arcBorel R⟦X⟧)
    (h : ∀ x, g.1 (eulerConnection (BorelGaugeDatum.operMatrix F) x) =
      eulerConnection (BorelGaugeDatum.operMatrix F) (g.1 x)) : g = 1 := by
  refine eq_one_of_derivation D
    (δ := ((X : R⟦X⟧) • d⁄dX R : Derivation R R⟦X⟧ R⟦X⟧).toLinearMap.restrictScalars k)
    ((X : R⟦X⟧) • d⁄dX R).leibniz (u := fun i => X ^ d i * F.φ i) (fun i s hs => ?_) F.q_mem hg h
  obtain ⟨a, ha⟩ := isUnit_iff_constantCoeff.2 (F.isUnit_φ i)
  rw [← ha, mul_assoc] at hs
  exact a.mul_right_eq_zero.1 (X_pow_mul_cancel (hs.trans (mul_zero _).symm))

end Gauge

section Frames

open BorelGaugeDatum

variable {R : Type*} [CommRing R] [Algebra k R] {d : ι → ℕ} {D} {F : Type*} {A : F → OperForm D R d}
  {K : Type*} [Group K] {ev : D.arcBorel R⟦X⟧ →* K}

/-- Two pairs of an oper form and an element of the structure group give the same frame exactly if a
gauge transformation carries one to the other. -/
theorem exists_gauge_of_mk_eq {p p' : F × K} (h : (Quot.mk _ p : D.OperFrame A ev) = Quot.mk _ p') :
    ∃ h : D.arcBorel R⟦X⟧, (∀ x, h.1.1 (eulerConnection (operMatrix (A p.1)) x) =
      eulerConnection (operMatrix (A p'.1)) (h.1.1 x)) ∧ p'.2 = ev h * p.2 := by
  refine (Equivalence.eqvGen_iff ⟨fun p => ⟨1, fun _ => rfl, by rw [map_one, one_mul]⟩, ?_, ?_⟩).1
    (Quot.eqvGen_exact h)
  · rintro p p' ⟨g, h1, h2⟩
    refine ⟨g⁻¹, fun x => ?_, by rw [h2, map_inv, inv_mul_cancel_left]⟩
    have hi (x) : g.1.1 (g⁻¹.1.1 x) = x := LinearMap.congr_fun g.1.mul_inv x
    have hi' (x) : g⁻¹.1.1 (g.1.1 x) = x := LinearMap.congr_fun g.1.inv_mul x
    rw [← hi' (eulerConnection _ (g⁻¹.1.1 x)), h1, hi]
  · rintro p p' p'' ⟨g, h1, h2⟩ ⟨g', h3, h4⟩
    refine ⟨g' * g, fun x => ?_, by rw [h4, h2, map_mul, mul_assoc]⟩
    exact (congr_arg g'.1.1 (h1 x)).trans (h3 _)

/-- **The frames of an oper are a torsor.** The structure group acts simply transitively on the
frames over a point of the space of opers. -/
theorem existsUnique_act (p p' : D.OperFrame A ev) (h : OperFrame.proj p = OperFrame.proj p') :
    ∃! c, OperFrame.act c p = p' := by
  obtain ⟨a, g⟩ := p
  obtain ⟨a', g'⟩ := p'
  obtain ⟨b, hb, h1⟩ := (((equivalence_gaugeRel D).comap fun a => operMatrix (A a)).eqvGen_iff).1
    (Quot.eqvGen_exact h)
  refine ⟨(ev ⟨b, hb⟩ * g)⁻¹ * g', Quot.sound ⟨⟨b, hb⟩, h1, ?_⟩, fun c hc => ?_⟩
  · simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  · obtain ⟨g1, h2, h3⟩ := exists_gauge_of_mk_eq hc
    have hi (x) : b.1 (b⁻¹.1 x) = x := LinearMap.congr_fun b.mul_inv x
    have hi' (x) : b⁻¹.1 (b.1 x) = x := LinearMap.congr_fun b.inv_mul x
    have h4 : b⁻¹ * g1.1 = 1 := eq_one_of_gauge D (A a) (mul_mem (inv_mem hb) g1.2) fun x => by
      have h5 := h1 (b⁻¹.1 (g1.1.1 x))
      rw [hi] at h5
      exact (congr_arg b⁻¹.1 ((h2 x).trans h5.symm)).trans (hi' _)
    have h5 : g1 = ⟨b, hb⟩ := Subtype.ext (inv_mul_eq_one.1 h4).symm
    rw [← h5, eq_inv_mul_iff_mul_eq, mul_assoc]
    exact h3.symm

end Frames

end ComplementaryLemmas.AdjointOper
