/-
The fixed and moving signatures of the translates of a piece kept by a subgroup.
-/
import Canon.Lemmas.CassonGordon.Signature.FixedPart
import Mathlib.GroupTheory.Coset.Card

/-!
# An induced piece

Let a subspace `A₀` be kept by a subgroup `K` of a finite commutative group `G` and be orthogonal
to its translates by the elements off `K`, as the classes of a piece of a manifold which is moved
off itself by `G ∖ K`.  On the sum of all translates the signatures of the fixed and moving parts
of `K` are the index times those on `A₀`, and the classes fixed by `G` see the fixed part of
`A₀` once.

## Main results

* `LinearMap.BilinForm.signatureOn_iSup_translates_inf_movingPart`.
* `LinearMap.BilinForm.signatureOn_iSup_translates_inf_fixedPart_top`.
-/

open Module MonoidAlgebra

noncomputable section

namespace LinearMap.BilinForm

section Scale

variable {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]

/-- Orthogonal subspaces have additive signatures. -/
theorem signatureOn_iSup_of_orthogonal {B : LinearMap.BilinForm ℚ H} (hB : B.IsSymm) {ι : Type*}
    [Fintype ι] {A : ι → Submodule ℚ H}
    (horth : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, B x y = 0) :
    B.signatureOn (⨆ i, A i) = ∑ i, B.signatureOn (A i) := by
  classical
  suffices h : ∀ s : Finset ι, B.signatureOn (⨆ i ∈ s, A i) = ∑ i ∈ s, B.signatureOn (A i) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [signatureOn_bot]
  | insert a s ha ih =>
    have ho : ∀ x ∈ A a, ∀ y ∈ ⨆ i ∈ s, A i, B x y = 0 := fun x hx y hy => by
      have : (⨆ i ∈ s, A i) ≤ LinearMap.ker (B x) :=
        iSup₂_le fun i hi z hz => horth a i (fun e => ha (e ▸ hi)) x hx z hz
      exact this hy
    rw [Finset.iSup_insert, signatureOn_sup hB ho, Finset.sum_insert ha, ih]

end Scale

variable {G : Type*} [CommGroup G] [Fintype G] (K : Subgroup G) [Fintype K] {H : Type*}
  [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H] {B : LinearMap.BilinForm ℚ H}
  {ρ : Representation ℚ G H} {A₀ : Submodule ℚ H}

omit [Fintype G] [Fintype K] [FiniteDimensional ℚ H] in
/-- The sum of the translates is that over representatives of the cosets. -/
theorem iSup_translates_eq (hA : ∀ h ∈ K, ∀ x ∈ A₀, ρ h x ∈ A₀) :
    (⨆ g, A₀.map (ρ g)) = ⨆ q : G ⧸ K, A₀.map (ρ q.out) := by
  refine le_antisymm (iSup_le fun g => ?_)
    (iSup_le fun q => le_iSup (fun g => A₀.map (ρ g)) q.out)
  refine le_iSup_of_le (g : G ⧸ K) ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨ρ (h : G)⁻¹ x, hA _ (K.inv_mem h.2) x hx, ?_⟩
  rw [hh, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]

omit [Fintype G] [Fintype K] [FiniteDimensional ℚ H] in
/-- A part cut out by an operator of the group algebra which keeps `A₀` is induced, too. -/
theorem iSup_translates_inf_eq (hA : ∀ h ∈ K, ∀ x ∈ A₀, ρ h x ∈ A₀) (P : Submodule ℚ H)
    (w : ℚ[G]) (hP : ∀ x, x ∈ P → ρ.asAlgebraHom w x = x) (hw : ∀ x, ρ.asAlgebraHom w x ∈ P)
    (hA₀ : ∀ x ∈ A₀, ρ.asAlgebraHom w x ∈ A₀) (hinv : ∀ g, ∀ x ∈ P, ρ g x ∈ P) :
    (⨆ g, A₀.map (ρ g)) ⊓ P = ⨆ q : G ⧸ K, (A₀ ⊓ P).map (ρ q.out) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun q => ?_)
  · obtain ⟨hxA, hxP⟩ := hx
    rw [SetLike.mem_coe, iSup_translates_eq K hA] at hxA
    obtain ⟨μ, hμ, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hxA
    rw [← hP _ hxP, map_finsuppSum]
    refine Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem q ?_
    obtain ⟨y, hy, hyq⟩ := hμ q
    refine ⟨ρ.asAlgebraHom w y, ⟨hA₀ y hy, hw y⟩, ?_⟩
    show ρ q.out (ρ.asAlgebraHom w y) = ρ.asAlgebraHom w (μ q)
    rw [← hyq, ← ρ.asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul, mul_comm,
      map_mul, Module.End.mul_apply]
  · rintro _ ⟨y, ⟨hy, hyP⟩, rfl⟩
    exact ⟨Submodule.mem_iSup_of_mem q.out (Submodule.mem_map_of_mem hy), hinv _ y hyP⟩

omit [Fintype K] in
/-- The translates of two cosets of a part of `A₀` are orthogonal and isometric to it. -/
theorem signatureOn_iSup_cosets (hB : B.IsSymm) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (horth : ∀ g ∉ K, ∀ x ∈ A₀, ∀ y ∈ A₀, B x (ρ g y) = 0) {A : Submodule ℚ H} (hA : A ≤ A₀) :
    B.signatureOn (⨆ q : G ⧸ K, A.map (ρ q.out)) = K.index * B.signatureOn A := by
  classical
  rw [signatureOn_iSup_of_orthogonal hB, Finset.sum_congr rfl fun q _ =>
    (signatureOn_eq_of_pullback B B (p := (ρ q.out).comp A.subtype) (p' := A.subtype)
      (by rw [LinearMap.range_comp, A.range_subtype]) A.range_subtype fun x => hρ _ _ _),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]
  rintro q q' hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← hρ q.out⁻¹, ρ.inv_self_apply, ← Module.End.mul_apply, ← map_mul]
  refine horth _ (fun h => hne ?_) x (hA hx) y (hA hy)
  rw [← q.out_eq, ← q'.out_eq]
  exact QuotientGroup.eq.2 h

/-- **The moving part of `K` on the translates.** -/
theorem signatureOn_iSup_translates_inf_movingPart (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hA : ∀ h ∈ K, ∀ x ∈ A₀, ρ h x ∈ A₀)
    (horth : ∀ g ∉ K, ∀ x ∈ A₀, ∀ y ∈ A₀, B x (ρ g y) = 0) :
    B.signatureOn ((⨆ g, A₀.map (ρ g)) ⊓ movingPart K ρ) =
      K.index * B.signatureOn (A₀ ⊓ movingPart K ρ) := by
  have hsub : ∀ x, ρ.asAlgebraHom (1 - subgroupAverage K) x =
      x - ρ.asAlgebraHom (subgroupAverage K) x := fun x => by simp
  rw [iSup_translates_inf_eq K hA _ (1 - subgroupAverage K) (fun x hx => ?_) (fun x => ?_)
    (fun x hx => ?_) fun g x hx => ?_]
  · exact signatureOn_iSup_cosets K hB hρ horth inf_le_left
  · rw [hsub, show ρ.asAlgebraHom (subgroupAverage K) x = 0 from hx, sub_zero]
  · show ρ.asAlgebraHom (subgroupAverage K) _ = 0
    rw [hsub, map_sub, asAlgebraHom_average_of_mem K (asAlgebraHom_average_mem K x), sub_self]
  · rw [hsub]
    refine A₀.sub_mem hx ?_
    simp only [subgroupAverage, map_smul, map_sum, ρ.asAlgebraHom_single_one,
      LinearMap.smul_apply, LinearMap.sum_apply]
    exact A₀.smul_mem _ (A₀.sum_mem fun h _ => hA _ h.2 x hx)
  · show ρ.asAlgebraHom (subgroupAverage K) (ρ g x) = 0
    rw [← ρ.asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul,
      Module.End.mul_apply, show ρ.asAlgebraHom (subgroupAverage K) x = 0 from hx, map_zero]

/-- **The classes fixed by the group on the translates.** -/
theorem signatureOn_iSup_translates_inf_fixedPart_top
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hA : ∀ h ∈ K, ∀ x ∈ A₀, ρ h x ∈ A₀)
    (horth : ∀ g ∉ K, ∀ x ∈ A₀, ∀ y ∈ A₀, B x (ρ g y) = 0) :
    B.signatureOn ((⨆ g, A₀.map (ρ g)) ⊓ fixedPart ⊤ ρ) =
      B.signatureOn (A₀ ⊓ fixedPart K ρ) := by
  classical
  let S : H →ₗ[ℚ] H := ∑ q : G ⧸ K, ρ q.out
  have hS : ∀ x ∈ fixedPart K ρ, ∀ g, ρ g (S x) = S x := fun x hx g => by
    simp only [S, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ K)) _ _ fun q => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (g * q.out)
    have : ((g : G ⧸ K) * q) = ((g * q.out : G) : G ⧸ K) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    show ρ g (ρ q.out x) = ρ ((g : G ⧸ K) * q).out x
    rw [this, hh, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
    exact congrArg _ (congrArg _ (hx h).symm)
  have hval : ∀ x ∈ A₀, ∀ y ∈ A₀, B (S x) (S y) = (K.index : ℚ) * B x y := fun x hx y hy => by
    simp only [S, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_eq_single q (fun q' _ hne => ?_)
      (fun h => absurd (Finset.mem_univ q) h)]
    · rw [Finset.sum_congr rfl fun q _ => hρ _ x y, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    · rw [← hρ q'.out⁻¹, ρ.inv_self_apply, ← Module.End.mul_apply, ← map_mul]
      refine horth _ (fun h => hne ?_) x hx y hy
      rw [← q'.out_eq, ← q.out_eq]
      exact QuotientGroup.eq.2 h
  have hrange : LinearMap.range (S.comp (A₀ ⊓ fixedPart K ρ).subtype) =
      (⨆ g, A₀.map (ρ g)) ⊓ fixedPart ⊤ ρ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨?_, fun g => hS _ x.2.2 g⟩
      simp only [S, LinearMap.comp_apply, LinearMap.sum_apply, SetLike.mem_coe]
      exact Submodule.sum_mem _ fun q _ =>
        Submodule.mem_iSup_of_mem q.out (Submodule.mem_map_of_mem x.2.1)
    · have hK : x ∈ (⨆ g, A₀.map (ρ g)) ⊓ fixedPart K ρ := ⟨hx.1, fun h => hx.2 ⟨h, trivial⟩⟩
      rw [iSup_translates_inf_eq K hA _ (subgroupAverage K)
        (fun x => asAlgebraHom_average_of_mem K) (asAlgebraHom_average_mem K) (fun x hx => by
          simp only [subgroupAverage, map_smul, map_sum, ρ.asAlgebraHom_single_one,
            LinearMap.smul_apply, LinearMap.sum_apply]
          exact A₀.smul_mem _ (A₀.sum_mem fun h _ => hA _ h.2 x hx))
        fun g x hx h => by
          show ρ (h : G) (ρ g x) = ρ g x
          rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
          exact congrArg (ρ g) (hx h),
        Submodule.mem_iSup_iff_exists_finsupp] at hK
      obtain ⟨μ, hμ, hμx⟩ := hK
      choose y hy hyq using hμ
      have hne : (K.index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
      refine ⟨(K.index : ℚ)⁻¹ • ∑ q, (⟨y q, hy q⟩ : ↥(A₀ ⊓ fixedPart K ρ)), ?_⟩
      have hfix : ∀ g, ρ g x = x := fun g => hx.2 ⟨g, trivial⟩
      have hSx : S x = (K.index : ℚ) • x := by
        simp only [S, LinearMap.sum_apply, hfix, Finset.sum_const, Finset.card_univ,
          Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
      have hSy : ∀ q, S (μ q) = S (y q) := fun q => by
        have hc : S (ρ q.out (y q)) = ρ q.out (S (y q)) := by
          simp only [S, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
        rw [← hyq q, hc, hS _ (hy q).2]
      rw [map_smul, map_sum]
      show _ • ∑ q, S (y q) = x
      rw [Finset.sum_congr rfl fun q _ => (hSy q).symm, ← map_sum,
        ← Finsupp.sum_fintype μ (fun _ m => m) fun _ => rfl, hμx, hSx, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
  rw [← signatureOn_smul_of_pos B (A₀ ⊓ fixedPart K ρ)
    (c := (K.index : ℚ)) (by exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)]
  exact signatureOn_eq_of_pullback _ _ hrange (Submodule.range_subtype _)
    fun x => hval _ x.2.1 _ x.2.1

end LinearMap.BilinForm
