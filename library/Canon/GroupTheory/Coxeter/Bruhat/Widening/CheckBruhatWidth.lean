import Canon.GroupTheory.Coxeter.Bruhat

namespace BruhatWidth

open RootPairing

section Ring

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- On a root datum (`R = ℤ`), `x ≤ y` in the coweight order of the base `b` if and only if
`y - x = Σ_j d_j α_j^∨` is a non-negative integral combination of the simple coroots. -/
theorem coweightLE_iff_exists_nat (P : RootPairing ι ℤ M N) (b : P.Base) (x y : N) :
    b.CoweightLE x y ↔ ∃ d : ι → ℕ, y - x = ∑ j ∈ b.support, d j • P.coroot j := by
  classical
  unfold Base.CoweightLE
  generalize y - x = v
  constructor
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem w hw =>
      obtain ⟨j, hj, rfl⟩ := hw
      refine ⟨Pi.single j 1, ?_⟩
      rw [Finset.sum_eq_single_of_mem j hj (fun k _ hk ↦ by simp [hk])]
      simp
    | zero => exact ⟨0, by simp⟩
    | add u w _ _ hu hw =>
      obtain ⟨f, hf⟩ := hu
      obtain ⟨g, hg⟩ := hw
      exact ⟨f + g, by simp [hf, hg, add_smul, Finset.sum_add_distrib]⟩
  · rintro ⟨d, rfl⟩
    exact AddSubmonoid.sum_mem _ fun j hj ↦
      AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) _

/-- Over `ℚ`, where the coweights need not form a lattice, the coweight order takes no half step:
for a simple coroot `α^∨` and any `x`, the point `x + ½ α^∨` is not above `x`. -/
theorem not_coweightLE_add_half_coroot [Module ℚ M] [Module ℚ N] (P : RootPairing ι ℚ M N)
    (b : P.Base) (x : N) {i : ι} (hi : i ∈ b.support) :
    ¬ b.CoweightLE x (x + (1 / 2 : ℚ) • P.coroot i) := fun h ↦ by
  classical
  unfold Base.CoweightLE at h
  rw [add_sub_cancel_left] at h
  have key : ∀ v, v ∈ AddSubmonoid.closure (P.coroot '' b.support) →
      ∃ d : ι → ℕ, v = ∑ j ∈ b.support, d j • P.coroot j := by
    intro v hv
    induction hv using AddSubmonoid.closure_induction with
    | mem w hw =>
      obtain ⟨j, hj, rfl⟩ := hw
      refine ⟨Pi.single j 1, ?_⟩
      rw [Finset.sum_eq_single_of_mem j hj (fun k _ hk ↦ by simp [hk])]
      simp
    | zero => exact ⟨0, by simp⟩
    | add u w _ _ hu hw =>
      obtain ⟨f, hf⟩ := hu
      obtain ⟨g, hg⟩ := hw
      exact ⟨f + g, by simp [hf, hg, add_smul, Finset.sum_add_distrib]⟩
  obtain ⟨d, hd⟩ := key _ h
  have hsum : ∑ j ∈ b.support, (d j : ℚ) • P.coroot j =
      ∑ j ∈ b.support, (Pi.single i (1 / 2 : ℚ) : ι → ℚ) j • P.coroot j := by
    conv_rhs => rw [Finset.sum_eq_single_of_mem i hi (fun k _ hk ↦ by simp [hk])]
    simp only [Nat.cast_smul_eq_nsmul, Pi.single_eq_same]
    exact hd.symm
  have hdi := linearIndepOn_finset_iffₛ.mp b.linearIndepOn_coroot _ _ hsum i hi
  simp only [Pi.single_eq_same] at hdi
  have h2 : (2 : ℚ) * d i = 1 := by rw [hdi]; norm_num
  have h3 : (2 * d i : ℕ) = 1 := by exact_mod_cast h2
  omega

end Ring

section Datum

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]

open Classical in
/-- On `W̃`, at a translation: `t_λ` lies in `W̃`, and its length for the base `b` is
`Σ_{α > 0} |⟨α, λ⟩|`. -/
theorem iwahoriLength_constVAdd (P : RootPairing ι ℤ M N) (b : P.Base) (l : N) :
    AffineEquiv.constVAdd ℤ N l ∈ P.iwahoriWeylGroup ∧
      P.iwahoriLength b (AffineEquiv.constVAdd ℤ N l) =
        ∑ i ∈ Finset.univ.filter b.IsPos, (P.root' i l).natAbs := by
  refine ⟨Subgroup.subset_closure (Or.inl ⟨l, rfl⟩), ?_⟩
  unfold iwahoriLength
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [if_pos ⟨i, (Finset.mem_filter.mp hi).2, fun v ↦ rfl⟩]
  simp

/-- Off `W̃`: for a root pairing on `N = ℤ` with no roots, `-id` does not lie in `W̃`, and yet the
length of the base `b` gives it the value `0`. -/
theorem neg_notMem_iwahoriWeylGroup_and_iwahoriLength_neg [IsEmpty ι]
    (P : RootPairing ι ℤ M ℤ) (b : P.Base) :
    (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv ∉ P.iwahoriWeylGroup ∧
      P.iwahoriLength b (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : P.iwahoriWeylGroup ≤ (⊥ : Subgroup (ℤ ≃ₗ[ℤ] ℤ)).comap AffineEquiv.linearHom := by
      rw [iwahoriWeylGroup, Subgroup.closure_le]
      rintro _ (⟨v, rfl⟩ | ⟨i, rfl⟩)
      · exact (one_mem _ : (1 : ℤ ≃ₗ[ℤ] ℤ) ∈ (⊥ : Subgroup (ℤ ≃ₗ[ℤ] ℤ)))
      · exact isEmptyElim i
    have h1 := Subgroup.mem_bot.mp (hle h)
    have h2 := congrArg (fun e : ℤ ≃ₗ[ℤ] ℤ ↦ e 1) h1
    change -(1 : ℤ) = 1 at h2
    omega
  · unfold iwahoriLength
    simp

/-- The Bruhat order of the base `b` never joins `W̃` to its complement: if `x ≤ y`, then `x` lies
in `W̃` exactly when `y` does, since each step multiplies by an affine reflection `s_{α,m} ∈ W̃`. -/
theorem mem_iwahoriWeylGroup_iff_of_iwahoriBruhatLE (P : RootPairing ι ℤ M N) (b : P.Base)
    {x y : N ≃ᵃ[ℤ] N} (h : P.IwahoriBruhatLE b x y) :
    x ∈ P.iwahoriWeylGroup ↔ y ∈ P.iwahoriWeylGroup := by
  have hs : ∀ i (m : ℤ), P.flip.affineReflection i m ∈ P.iwahoriWeylGroup := fun i m ↦ by
    have : P.flip.affineReflection i m =
        AffineEquiv.constVAdd ℤ N (m • P.coroot i) * (P.coreflection i).toAffineEquiv := rfl
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨_, rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih =>
    obtain ⟨i, m, rfl, _⟩ := hbc
    exact ih.trans (Subgroup.mul_mem_cancel_right _ (hs i m)).symm

/-- On `W̃` the Bruhat order of the base `b` is the one built inside `W̃`: for `x, y ∈ W̃`, `x ≤ y`
if and only if a chain of steps `u < u s_{α,m}` that raise the length, through elements `u` of
`W̃`, leads from `x` to `y`. -/
theorem iwahoriBruhatLE_iff_reflTransGen_subgroup (P : RootPairing ι ℤ M N) (b : P.Base)
    (x y : P.iwahoriWeylGroup) :
    P.IwahoriBruhatLE b x y ↔ Relation.ReflTransGen (fun u v : P.iwahoriWeylGroup ↦ ∃ i m,
      (v : N ≃ᵃ[ℤ] N) = u * P.flip.affineReflection i m ∧
        P.iwahoriLength b u < P.iwahoriLength b v) x y := by
  constructor
  · intro h
    have key : ∀ z : N ≃ᵃ[ℤ] N, P.IwahoriBruhatLE b x z → ∃ hz : z ∈ P.iwahoriWeylGroup,
        Relation.ReflTransGen (fun u v : P.iwahoriWeylGroup ↦ ∃ i m,
          (v : N ≃ᵃ[ℤ] N) = u * P.flip.affineReflection i m ∧
            P.iwahoriLength b u < P.iwahoriLength b v) x ⟨z, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact ⟨x.2, Relation.ReflTransGen.refl⟩
      | @tail c d hxc hcd ih =>
        obtain ⟨hc, ihc⟩ := ih
        have hd : d ∈ P.iwahoriWeylGroup :=
          (mem_iwahoriWeylGroup_iff_of_iwahoriBruhatLE P b (Relation.ReflTransGen.single hcd)).mp
            hc
        obtain ⟨i, m, hdm, hlt⟩ := hcd
        exact ⟨hd, Relation.ReflTransGen.tail ihc ⟨i, m, hdm, hlt⟩⟩
    obtain ⟨_, hy⟩ := key _ h
    exact hy
  · intro h
    exact Relation.ReflTransGen.lift Subtype.val (fun _ _ hab ↦ hab) _ _ h

/-- Off `W̃`: for a root pairing on `N = ℤ` with no roots, the Bruhat order of the base `b` holds
at `-id ∉ W̃` (it is reflexive there), and `1 ≰ -id`. -/
theorem iwahoriBruhatLE_neg_self_and_not_one_neg [IsEmpty ι] (P : RootPairing ι ℤ M ℤ)
    (b : P.Base) :
    (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv ∉ P.iwahoriWeylGroup ∧
      P.IwahoriBruhatLE b (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv
        (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv ∧
      ¬ P.IwahoriBruhatLE b 1 (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv := by
  have hneg := (neg_notMem_iwahoriWeylGroup_and_iwahoriLength_neg P b).1
  refine ⟨hneg, Relation.ReflTransGen.refl, fun h ↦ hneg ?_⟩
  exact (mem_iwahoriWeylGroup_iff_of_iwahoriBruhatLE P b h).mp (one_mem _)

end Datum

/-- The two probes off `W̃` are not empty: there is a root pairing over `ℤ` with no roots, on the
coweights `N = ℤ`, with a base `b`; for it `-id ∉ W̃`, its length is `0`, it is below itself and
not above `1` in the Bruhat order of `b`. -/
theorem exists_rootPairing_empty_probe :
    ∃ (P : RootPairing Empty ℤ (Module.Dual ℤ ℤ) ℤ) (b : P.Base),
      (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv ∉ P.iwahoriWeylGroup ∧
      P.iwahoriLength b (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv = 0 ∧
      P.IwahoriBruhatLE b (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv
        (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv ∧
      ¬ P.IwahoriBruhatLE b 1 (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).toAffineEquiv := by
  let P₀ : RootPairing Empty ℤ ℤ (Module.Dual ℤ ℤ) :=
    { toLinearMap := Module.Dual.eval ℤ ℤ
      root := ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
      coroot := ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩
      root_coroot_two := fun i ↦ isEmptyElim i
      reflectionPerm := fun i ↦ isEmptyElim i
      reflectionPerm_root := fun i ↦ isEmptyElim i
      reflectionPerm_coroot := fun i ↦ isEmptyElim i }
  let b : P₀.flip.Base :=
    { support := ∅
      linearIndepOn_root := by simp
      linearIndepOn_coroot := by simp
      root_mem_or_neg_mem := fun i ↦ isEmptyElim i
      coroot_mem_or_neg_mem := fun i ↦ isEmptyElim i }
  obtain ⟨h1, h2⟩ := neg_notMem_iwahoriWeylGroup_and_iwahoriLength_neg P₀.flip b
  obtain ⟨-, h3, h4⟩ := iwahoriBruhatLE_neg_self_and_not_one_neg P₀.flip b
  exact ⟨P₀.flip, b, h1, h2, h3, h4⟩

end BruhatWidth
