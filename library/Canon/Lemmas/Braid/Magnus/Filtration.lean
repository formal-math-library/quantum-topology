import Canon.Lemmas.Braid.Magnus.Combing
import Canon.Lemmas.Braid.VassilievAugmentation
import Canon.Lemmas.GroupAlgebra.BaseChange
import Canon.Lemmas.GroupTheory.MagnusExpansion

/-!
# The Magnus expansion of pure braids respects the filtrations

The linear extension `Braid.magnusLin R m` of the Magnus expansion of pure braids to the group
ring of the pure braid group maps the `n`-th power of the augmentation ideal into the series of
chord diagrams without terms of degree less than `n` (`Braid.magnusLin_mem_degreeGE`).  The proof
is by induction on the number of strands: by combing the pure braid group on `m + 1` strands is
an almost direct product of a free group and the pure braid group on `m` strands, the power of
the augmentation ideal is spanned by products of powers for the two factors, and on such a
product the Magnus expansion is the product of the expansions of the factors.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion

namespace Braid

variable (R : Type*) [CommRing R]

/-- The linear extension of the Magnus expansion of pure braids to the group ring. -/
noncomputable def magnusLin (m : ℕ) :
    MonoidAlgebra R ↥(PureBraidGroup m) →ₗ[R]
      GradedCompletion (HorizontalAlgebra.gradedPart R m) :=
  lin R (magnus R m)

/-- The linear extension of the Magnus expansion in terms of coefficients. -/
lemma magnusLin_apply (m : ℕ) (x : MonoidAlgebra R ↥(PureBraidGroup m)) :
    magnusLin R m x = Finsupp.linearCombination R (magnus R m) x.coeff :=
  rfl

/-- The linear extension of the Magnus expansion on a pure braid. -/
@[simp]
lemma magnusLin_single (m : ℕ) (β : ↥(PureBraidGroup m)) (a : R) :
    magnusLin R m (single β a) = a • magnus R m β :=
  lin_single R _ β a

variable {R}

/-- The map of completions induced by a strand of free generators preserves the filtration by
degree. -/
lemma strandFreeCompletion_mem_degreeGE {m : ℕ} (j : Fin m) {n : ℕ}
    {x : GradedCompletion (FreeAlgebra.gradedPart R (Fin j))}
    (hx : x ∈ degreeGE (FreeAlgebra.gradedPart R (Fin j)) n) :
    HorizontalAlgebra.strandFreeCompletion R j x ∈
      degreeGE (HorizontalAlgebra.gradedPart R m) n := by
  rw [mem_degreeGE] at hx ⊢
  intro d hd
  rw [HorizontalAlgebra.strandFreeCompletion, component_map, hx d hd, map_zero]

/-- The map of completions that adds a bare strand preserves the filtration by degree. -/
lemma inclSuccCompletion_mem_degreeGE {m n : ℕ}
    {x : GradedCompletion (HorizontalAlgebra.gradedPart R m)}
    (hx : x ∈ degreeGE (HorizontalAlgebra.gradedPart R m) n) :
    HorizontalAlgebra.inclSuccCompletion R m x ∈
      degreeGE (HorizontalAlgebra.gradedPart R (m + 1)) n := by
  rw [mem_degreeGE] at hx ⊢
  intro d hd
  rw [HorizontalAlgebra.component_inclSuccCompletion, hx d hd, map_zero]

/-- On a product of an element of the group ring of the free factor and an element of the group
ring of the pure braid group on `m` strands, the Magnus expansion on `m + 1` strands, read
through combing, is the product of the expansions of the factors. -/
lemma lin_magnus_combing_symm_mul (m : ℕ) (a : MonoidAlgebra R (FreeGroup (Fin m)))
    (b : MonoidAlgebra R ↥(PureBraidGroup m)) :
    lin R (fun g => magnus R (m + 1) ((combing m).symm g))
        (inlAlg (pureArtin m) a * inrAlg (pureArtin m) b) =
      HorizontalAlgebra.strandFreeCompletion R (Fin.last m) (FreeGroup.magnusAlg R (Fin m) a) *
        HorizontalAlgebra.inclSuccCompletion R m (magnusLin R m b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | single f c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | single p d =>
      have hfp : (SemidirectProduct.inl f * SemidirectProduct.inr p :
          FreeGroup (Fin m) ⋊[pureArtin m] ↥(PureBraidGroup m)) = ⟨f, p⟩ := by
        ext <;> simp
      rw [inlAlg_single, inrAlg_single, single_mul_single, lin_single,
        FreeGroup.magnusAlg_single, magnusLin_single, hfp, magnus_combing_symm, map_smul,
        map_smul, smul_mul_smul_comm]

variable (R) in
/-- The algebra map from the group ring of the free group on `m` letters to the group ring of the
pure braid group on `m + 1` strands induced by the inverse of combing on the free factor: the
letter `x_k` goes to the pure braid `A_{k, m}`. -/
noncomputable def combFreeAlg (m : ℕ) :
    MonoidAlgebra R (FreeGroup (Fin m)) →ₐ[R] MonoidAlgebra R ↥(PureBraidGroup (m + 1)) :=
  mapDomainAlgHom R R ((combing m).symm.toMonoidHom.comp SemidirectProduct.inl)

variable (R) in
/-- The algebra map from the group ring of the pure braid group on `m` strands to the group ring
of the pure braid group on `m + 1` strands induced by the inverse of combing on the second
factor: a pure braid goes to the same braid with one straight strand added. -/
noncomputable def combInclAlg (m : ℕ) :
    MonoidAlgebra R ↥(PureBraidGroup m) →ₐ[R] MonoidAlgebra R ↥(PureBraidGroup (m + 1)) :=
  mapDomainAlgHom R R ((combing m).symm.toMonoidHom.comp SemidirectProduct.inr)

/-- `combFreeAlg` on a basis element. -/
@[simp]
lemma combFreeAlg_single (m : ℕ) (f : FreeGroup (Fin m)) (c : R) :
    combFreeAlg R m (single f c) = single ((combing m).symm (SemidirectProduct.inl f)) c := by
  simp [combFreeAlg, mapDomainAlgHom_apply]

/-- `combInclAlg` on a basis element. -/
@[simp]
lemma combInclAlg_single (m : ℕ) (p : ↥(PureBraidGroup m)) (c : R) :
    combInclAlg R m (single p c) = single ((combing m).symm (SemidirectProduct.inr p)) c := by
  simp [combInclAlg, mapDomainAlgHom_apply]

/-- The Magnus expansion on `m + 1` strands of a product of an element of the group ring of the
free factor and an element of the group ring of the pure braid group on `m` strands is the
product of the expansions of the factors. -/
theorem magnusLin_combFreeAlg_mul_combInclAlg (m : ℕ) (a : MonoidAlgebra R (FreeGroup (Fin m)))
    (b : MonoidAlgebra R ↥(PureBraidGroup m)) :
    magnusLin R (m + 1) (combFreeAlg R m a * combInclAlg R m b) =
      HorizontalAlgebra.strandFreeCompletion R (Fin.last m) (FreeGroup.magnusAlg R (Fin m) a) *
        HorizontalAlgebra.inclSuccCompletion R m (magnusLin R m b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | single f c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | single p d =>
      have hfp : (SemidirectProduct.inl f * SemidirectProduct.inr p :
          FreeGroup (Fin m) ⋊[pureArtin m] ↥(PureBraidGroup m)) = ⟨f, p⟩ := by
        ext <;> simp
      rw [combFreeAlg_single, combInclAlg_single, single_mul_single, ← map_mul, hfp,
        magnusLin_single, FreeGroup.magnusAlg_single, magnusLin_single, magnus_combing_symm,
        map_smul, map_smul, smul_mul_smul_comm]

/-- The linear extension of a function composed with a group isomorphism. -/
lemma lin_comp_mulEquiv {G H M : Type*} [Group G] [Group H] [AddCommGroup M] [Module R M]
    (e : G ≃* H) (f : G → M) (x : MonoidAlgebra R G) :
    lin R f x = lin R (fun h => f (e.symm h)) (mapDomainAlgHom R R e.toMonoidHom x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c => simp [mapDomainAlgHom_apply]

variable (R)

/-- The Magnus expansion of pure braids maps the `n`-th power of the augmentation ideal of the
group ring of the pure braid group into the series without terms of degree less than `n`. -/
theorem magnusLin_mem_degreeGE (m : ℕ) {n : ℕ} {x : MonoidAlgebra R ↥(PureBraidGroup m)}
    (hx : x ∈ augPow R ↥(PureBraidGroup m) n) :
    magnusLin R m x ∈ degreeGE (HorizontalAlgebra.gradedPart R m) n := by
  induction m generalizing n with
  | zero =>
    have h : magnus R 0 = fun _ => (1 : GradedCompletion (HorizontalAlgebra.gradedPart R 0)) :=
      funext (magnus_zero R)
    have h' := lin_mem_degreeGE (R := R)
      (1 : ↥(PureBraidGroup 0) →* GradedCompletion (HorizontalAlgebra.gradedPart R 0))
      (fun _ => component_zero_one) hx
    rw [magnusLin, h]
    exact h'
  | succ m ih =>
    rw [magnusLin, lin_comp_mulEquiv (combing m)]
    have hx' := augPow_le_fil (k := R) (single_pureArtin_sub_single_mem_augPow_two R) n
      (mapDomain_mem_augPow (combing m).toMonoidHom hx)
    refine fil_induction
      (C := fun z => lin R (fun g => magnus R (m + 1) ((combing m).symm g)) z ∈
        degreeGE (HorizontalAlgebra.gradedPart R (m + 1)) n) ?_ ?_ ?_ ?_ hx'
    · intro i j hij a ha b hb
      rw [lin_magnus_combing_symm_mul]
      exact degreeGE_antitone _ hij (mul_mem_degreeGE
        (strandFreeCompletion_mem_degreeGE _ (FreeGroup.magnusAlg_mem_degreeGE R _ ha))
        (inclSuccCompletion_mem_degreeGE (ih hb)))
    · rw [map_zero]
      exact zero_mem _
    · intro z w hz hw
      rw [map_add]
      exact add_mem hz hw
    · intro c z hz
      rw [map_smul]
      exact Submodule.smul_mem _ _ hz

section LowDegree

variable {m : ℕ}

/-- The constant term of the Magnus expansion of a pure braid is `1`. -/
theorem component_zero_magnus (β : ↥(PureBraidGroup m)) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R m) 0 (magnus R m β) = 1 := by
  have hx : MonoidAlgebra.single β (1 : R) - 1 ∈ augPow R ↥(PureBraidGroup m) 1 := by
    rw [augPow_one]
    exact single_sub_one_mem β
  have h := GradedCompletion.mem_degreeGE.mp (magnusLin_mem_degreeGE R m hx) 0 Nat.zero_lt_one
  rw [map_sub, MonoidAlgebra.one_def, magnusLin_single, magnusLin_single, one_smul, one_smul,
    magnus_one, map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at h
  exact h

/-- The term of degree one of the Magnus expansion of pure braids is additive. -/
theorem component_one_magnus_mul (β γ : ↥(PureBraidGroup m)) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart R m) 1 (magnus R m (β * γ)) =
      GradedCompletion.component (HorizontalAlgebra.gradedPart R m) 1 (magnus R m β) +
        GradedCompletion.component (HorizontalAlgebra.gradedPart R m) 1 (magnus R m γ) := by
  have hx : (MonoidAlgebra.single β (1 : R) - 1) * (MonoidAlgebra.single γ (1 : R) - 1) ∈
      augPow R ↥(PureBraidGroup m) 2 := by
    refine mul_mem_augPow_succ (single_sub_one_mem β) ?_
    rw [augPow_one]
    exact single_sub_one_mem γ
  have h := GradedCompletion.mem_degreeGE.mp (magnusLin_mem_degreeGE R m hx) 1 Nat.one_lt_two
  have he : (MonoidAlgebra.single β (1 : R) - 1) * (MonoidAlgebra.single γ (1 : R) - 1) =
      MonoidAlgebra.single (β * γ) (1 : R) - MonoidAlgebra.single β (1 : R) -
        MonoidAlgebra.single γ (1 : R) + MonoidAlgebra.single (1 : ↥(PureBraidGroup m)) 1 := by
    rw [sub_mul, mul_sub, mul_sub, MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one,
      one_mul, MonoidAlgebra.one_def]
    abel
  rw [he, map_add, map_sub, map_sub, magnusLin_single, magnusLin_single, magnusLin_single,
    magnusLin_single, one_smul, one_smul, one_smul, one_smul, magnus_one, map_add, map_sub,
    map_sub, GradedCompletion.component_one, if_neg one_ne_zero, add_zero] at h
  rw [← sub_eq_zero, ← h]
  abel

end LowDegree

end Braid
