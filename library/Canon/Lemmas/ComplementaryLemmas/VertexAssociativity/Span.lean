/-
A fusion product of modules over a vertex operator algebra is spanned by the products of vectors.
-/
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Weights
import Canon.Lemmas.Vertex.CommutativeFields
import Canon.Lemmas.Vertex.LocalFields

/-!
# A fusion product is spanned by the products of vectors

A stable subspace of a module over a vertex operator algebra is a module. So a fusion product has no
smaller stable subspace that contains all modes of its intertwining operator.

## Main results

* `ComplementaryLemmas.VertexAssociativity.submodule`: a stable subspace as a module.
* `ComplementaryLemmas.VertexAssociativity.span_mode_eq_top`: a fusion product is the span of the modes.
-/

open Set VertexOperator VertexOperatorAlgebra

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V}

/-- The parts of a vector of a stable subspace in the eigenspaces are in the subspace. -/
theorem mem_of_sum_mem {W : Type*} [AddCommGroup W] [Module ℂ W] {f : Module.End ℂ W}
    {p : Submodule ℂ W} (hp : ∀ x ∈ p, f x ∈ p) (s : Finset ℂ) (x : ℂ → W)
    (hx : ∀ μ, x μ ∈ f.eigenspace μ) (h : ∑ μ ∈ s, x μ ∈ p) : ∀ μ ∈ s, x μ ∈ p := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert ν s hν ih =>
    have h1 : ∀ μ ∈ s, x μ ∈ p := fun μ hμ => by
      have h2 := ih (fun μ => (μ - ν) • x μ) (fun μ => Submodule.smul_mem _ _ (hx μ)) (by
        have h3 := p.sub_mem (hp _ h) (p.smul_mem ν h)
        rw [Finset.sum_insert hν, map_add, Module.End.mem_eigenspace_iff.1 (hx ν), map_sum,
          smul_add, add_sub_add_left_eq_sub, Finset.smul_sum, ← Finset.sum_sub_distrib] at h3
        convert h3 using 2 with μ
        rw [Module.End.mem_eigenspace_iff.1 (hx μ), sub_smul]) μ hμ
      exact (p.smul_mem_iff (sub_ne_zero.2 (ne_of_mem_of_not_mem hμ hν))).1 h2
    intro μ hμ
    rcases Finset.mem_insert.1 hμ with rfl | hμ
    · rw [Finset.sum_insert hν] at h
      exact (p.add_mem_iff_left (p.sum_mem h1)).1 h
    · exact h1 μ hμ

/-- The Jacobi identity may be tested after an injective map of modules. -/
theorem jacobiIdentity_of_injective {ι M₁ M₂ M₃ M₃' : Type*} [AddGroupWithOne ι] [AddCommGroup M₁]
    [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃] [AddCommGroup M₃']
    [Module ℂ M₃'] {Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁} {Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂}
    {Y₃ : V →ₗ[ℂ] VertexOperator ℂ M₃} {Y₃' : V →ₗ[ℂ] VertexOperator ℂ M₃'} {I : ι → M₁ → M₂ → M₃}
    {f : M₃ →ₗ[ℂ] M₃'} (hf : Function.Injective f) (hY : IsHom Y₃ Y₃' f)
    (h : JacobiIdentity Y₁ Y₂ Y₃' fun n x₁ x₂ => f (I n x₁ x₂)) : JacobiIdentity Y₁ Y₂ Y₃ I := by
  intro a x₁ x₂ m r n
  refine hf ?_
  change f.toAddMonoidHom _ = f.toAddMonoidHom _
  rw [AddMonoidHom.map_finsum_of_injective _ hf, AddMonoidHom.map_finsum_of_injective _ hf]
  simpa [hY _ _ _] using h a x₁ x₂ m r n

section Submodule

variable (M : A.ModuleCat) {S : Submodule ℂ M.carrier} (hS : IsStable M.Y S)

/-- The field of a vector on a stable subspace. -/
def restrictField (a : V) : VertexOperator ℂ S :=
  VertexOperator.of_coeff (fun k => (ncoeff (M.Y a) (-k - 1)).restrict (hS a _)) fun x => by
    obtain ⟨N, hN⟩ := Local.exists_ncoeff_eq_zero (M.Y a) x.1
    refine ⟨-N, fun k hk => ?_⟩
    by_contra h
    exact hk (Subtype.ext (hN _ (by omega)))

/-- The modes on a stable subspace are the modes on the module. -/
theorem coe_ncoeff_restrictField (a : V) (n : ℤ) (x : S) :
    (ncoeff (restrictField M hS a) n x : M.carrier) = ncoeff (M.Y a) n x := by
  rw [restrictField, ncoeff_of_coeff]
  change ncoeff (M.Y a) (-(-n - 1) - 1) x = _
  rw [neg_sub, sub_neg_eq_add, add_sub_cancel_left]

/-- The fields on a stable subspace. -/
def restrictY : V →ₗ[ℂ] VertexOperator ℂ S where
  toFun := restrictField M hS
  map_add' a b := ext_ncoeff fun n => LinearMap.ext fun x => Subtype.ext (by
    simp [coe_ncoeff_restrictField])
  map_smul' c a := ext_ncoeff fun n => LinearMap.ext fun x => Subtype.ext (by
    simp [coe_ncoeff_restrictField])

/-- The modes on a stable subspace are the modes on the module. -/
theorem coe_ncoeff_restrictY (a : V) (n : ℤ) (x : S) :
    (ncoeff (restrictY M hS a) n x : M.carrier) = ncoeff (M.Y a) n x :=
  coe_ncoeff_restrictField M hS a n x

/-- The eigenspaces on a stable subspace. -/
theorem mem_eigenspace_restrictY {h : ℂ} {x : S} :
    x ∈ ((restrictY M hS A.conformalVector).stressCoeff 0).eigenspace h ↔
      (x : M.carrier) ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace h := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, stressCoeff, stressCoeff,
    ← coe_ncoeff_restrictY M hS, ← S.coe_smul, Subtype.coe_inj]

/-- A stable subspace of a module is a module. -/
def submodule : A.ModuleCat where
  carrier := S
  Y := restrictY M hS
  ncoeff_Y_vacuum n := LinearMap.ext fun x => Subtype.ext (by
    rw [coe_ncoeff_restrictY, M.ncoeff_Y_vacuum]
    split_ifs <;> rfl)
  jacobi := jacobiIdentity_of_injective S.subtype_injective (coe_ncoeff_restrictY M hS)
    fun a b x m r n => by
      simpa [coe_ncoeff_restrictY] using M.jacobi a b x m r n
  iSup_eigenspace := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨g, hg, hx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      (M.iSup_eigenspace ▸ Submodule.mem_top : x.1 ∈ _)
    have h1 := mem_of_sum_mem (hS A.conformalVector (0 + 1)) g.support g hg
      (hx.symm ▸ x.2 : g.sum (fun _ v => v) ∈ S)
    have h2 : x = ∑ μ ∈ g.support.attach, ⟨g μ, h1 μ μ.2⟩ := Subtype.ext (by
      rw [← hx, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach])
    rw [h2]
    exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem μ.1
      ((mem_eigenspace_restrictY M hS).2 (hg μ))
  finiteDimensional_eigenspace h := by
    have := M.finiteDimensional_eigenspace h
    exact Module.Finite.of_injective ((S.subtype.domRestrict _).codRestrict
      (((M.Y A.conformalVector).stressCoeff 0).eigenspace h)
        fun x => (mem_eigenspace_restrictY M hS).1 x.2)
      fun x y hxy => Subtype.ext (Subtype.ext (congrArg Subtype.val hxy :))
  exists_le_re := by
    obtain ⟨N, hN⟩ := M.exists_le_re
    refine ⟨N, fun h hh => hN h ?_⟩
    obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 hh
    exact (Submodule.ne_bot_iff _).2 ⟨x, (mem_eigenspace_restrictY M hS).1 hx, fun h =>
      h0 (Subtype.ext h)⟩
  hasFiniteLength := by
    obtain ⟨ℓ, hℓ⟩ := M.hasFiniteLength
    refine ⟨ℓ, fun c hc hm => hℓ (fun i => (c i).map S.subtype) (fun i a n x hx => ?_)
      ((Submodule.map_strictMono_of_injective S.subtype_injective).comp hm)⟩
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨_, hc i a n x hx, coe_ncoeff_restrictY M hS a n x⟩

end Submodule

variable {M₁ M₂ W : A.ModuleCat} (I : IntertwiningOperator M₁ M₂ W)

/-- The span of the modes of an intertwining operator is stable. -/
theorem isStable_span_mode :
    IsStable W.Y (Submodule.span ℂ {v | ∃ h x₁ x₂, I.mode h x₁ x₂ = v}) := by
  intro a n v hv
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v v' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul c v _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem v hv =>
    obtain ⟨h, x₁, x₂, rfl⟩ := hv
    have h1 := I.jacobi a x₁ x₂ n 0 h
    rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose ((0 : ℤ) : ℂ) j) • _) 0
      fun j hj => by rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero,
        zero_smul] ] at h1
    simp only [pow_zero, Ring.choose_zero_right, mul_one, one_smul, zpow_zero, Nat.cast_zero,
      add_zero, sub_zero, Int.cast_zero] at h1
    rw [eq_sub_iff_add_eq] at h1
    rw [← h1]
    refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨_, _, _, rfl⟩)
    exact finsum_induction (· ∈ Submodule.span ℂ _) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) fun _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, rfl⟩)

/-- An intertwining operator with values in the span of its modes. -/
def restrictMode :
    IntertwiningOperator M₁ M₂ (submodule W (isStable_span_mode I)) where
  mode h := LinearMap.mk₂ ℂ
    (fun x₁ x₂ => ⟨I.mode h x₁ x₂, Submodule.subset_span ⟨_, _, _, rfl⟩⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _)) (fun _ _ _ => Subtype.ext (map_smul _ _ _))
  mode_eq_zero h x₁ x₂ := by
    obtain ⟨N, hN⟩ := I.mode_eq_zero h x₁ x₂
    exact ⟨N, fun k hk => Subtype.ext (hN k hk)⟩
  jacobi := jacobiIdentity_of_injective (Submodule.subtype_injective _)
    (coe_ncoeff_restrictY W (isStable_span_mode I)) I.jacobi
  mode_translation h x₁ := LinearMap.ext fun x₂ => Subtype.ext
    (LinearMap.congr_fun (I.mode_translation h x₁) x₂)

variable {I}

/-- **A fusion product is spanned by the products of vectors.** -/
theorem span_mode_eq_top (hI : IsFusionProduct I) :
    Submodule.span ℂ {v | ∃ h x₁ x₂, I.mode h x₁ x₂ = v} = ⊤ := by
  obtain ⟨f, ⟨hf, hfI⟩, -⟩ := hI _ (restrictMode I)
  let g : W.carrier →ₗ[ℂ] W.carrier := Submodule.subtype _ ∘ₗ f
  have h1 : g = LinearMap.id := (hI W I).unique
    ⟨fun a n x => (congrArg Subtype.val (hf a n x)).trans
      (coe_ncoeff_restrictY W (isStable_span_mode I) a n (f x)),
      fun h x₁ x₂ => congrArg Subtype.val (hfI h x₁ x₂)⟩
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine eq_top_iff.2 fun x _ => ?_
  rw [← LinearMap.id_apply (R := ℂ) x, ← h1]
  exact (f x).2

end ComplementaryLemmas.VertexAssociativity
