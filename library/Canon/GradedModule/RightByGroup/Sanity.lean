import Canon.GradedModule.RightByGroup
import Canon.Lemmas.GradedModule.RightByGroupAbelian
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for graded right modules

An element of degree `n` of the algebra moves the component of degree `z` to the one of degree
`z + n`; an element has one degree only unless it is zero; maps keep degrees; the free module on
generators of given degrees is an example, and two pieces equal to everything are not possible in a
nonzero module.
The shifted idempotent projectives are built, and over the Laurent polynomials a generator of
degree `1/2` is sent by the variable to a nonzero element of degree `3/2`.
-/

namespace RightGradedModuleSanity

open CategoryTheory MulOpposite RightGradedModuleCat

universe u v w

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-- An element of degree `n` moves degree `z` to degree `z + n`. -/
theorem proj_smul (M : RightGradedModuleCat 𝒜 Λ) {z : Λ} {n : ℤ} {a : A} {m : M} (ha : a ∈ 𝒜 n)
    (hm : m ∈ M.deg z) : M.proj (z + (n : Λ)) (op a • m) = op a • m :=
  M.proj_of_mem (M.smul_mem ha hm)

/-- A nonzero element has one degree. -/
theorem eq_zero_of_mem_two (M : RightGradedModuleCat 𝒜 Λ) {z z' : Λ} (h : z ≠ z') {m : M}
    (hm : m ∈ M.deg z) (hm' : m ∈ M.deg z') : m = 0 :=
  (M.proj_of_mem hm').symm.trans (M.proj_of_mem_ne hm h)

/-- In a nonzero module no two pieces are everything. -/
theorem not_two_top (M : RightGradedModuleCat 𝒜 Λ) {z z' : Λ} (h : z ≠ z') {m : M} (hm : m ≠ 0) :
    ¬ (M.deg z = ⊤ ∧ M.deg z' = ⊤) := fun ⟨e, e'⟩ =>
  hm (eq_zero_of_mem_two M h (e ▸ AddSubgroup.mem_top m) (e' ▸ AddSubgroup.mem_top m))

/-- Maps keep degrees: between modules without a common degree every map is zero. -/
theorem hom_eq_zero {M N : RightGradedModuleCat 𝒜 Λ} (h : ∀ z, M.deg z = ⊥ ∨ N.deg z = ⊥)
    (f : M ⟶ N) : f = 0 := by
  refine hom_ext fun x => ?_
  induction x using M.induction_deg with
  | zero => exact map_zero f.1
  | homogeneous z x hx =>
    rcases h z with h | h
    · have h0 : x = 0 := (AddSubgroup.mem_bot (G := M)).1 (h ▸ hx)
      exact (congrArg f.1 h0).trans (map_zero f.1)
    · exact (AddSubgroup.mem_bot (G := N)).1 (h ▸ f.2 z x hx)
  | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The free module on one generator of degree `z` has a nonzero element of that degree. -/
theorem exists_generator [GradedAlgebra 𝒜] [Nontrivial A] (z : Λ) :
    ∃ m : free (𝒜 := 𝒜) (X := PUnit) (fun _ => z),
      m ∈ (free (𝒜 := 𝒜) (X := PUnit) (fun _ => z)).deg z ∧ m ≠ 0 :=
  ⟨(Finsupp.single PUnit.unit (1 : A) : PUnit →₀ A),
    AddSubgroup.subset_closure ⟨PUnit.unit, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩,
    fun h => one_ne_zero (Finsupp.single_eq_zero.1 h : (1 : A) = 0)⟩

/-- Acting by `a` on a multiple of a generator of a free module multiplies on the right. -/
theorem smul_free_single [GradedAlgebra 𝒜] {X : Type u} (d : X → Λ) (x : X) (a b : A) :
    op a • (show free (𝒜 := 𝒜) d from (Finsupp.single x b : X →₀ A)) =
      (Finsupp.single x (b * a) : X →₀ A) :=
  Finsupp.smul_single (op a) x b

/-- Example. Over the Laurent polynomials, whose variable has degree `1`, there is a module
graded by the complex numbers with an element of degree `1/2` that the variable sends to a
nonzero element of degree `3/2`. -/
theorem exists_half_degree :
    ∃ (M : RightGradedModuleCat (AddMonoidAlgebra.grade ℚ : ℤ → _) ℂ) (m : M),
      m ∈ M.deg (1 / 2) ∧
        op (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) • m ∈ M.deg (3 / 2) ∧
        op (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) • m ≠ 0 := by
  classical
  have hx : AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) ∈
      AddMonoidAlgebra.grade ℚ (1 : ℤ) := AddMonoidAlgebra.single_mem_grade (R := ℚ) 1 1
  refine ⟨free (fun _ : PUnit => (1 / 2 : ℂ)), (Finsupp.single PUnit.unit 1 : PUnit →₀ _),
    AddSubgroup.subset_closure ⟨PUnit.unit, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩,
    AddSubgroup.subset_closure ⟨PUnit.unit, 1, _, hx, by norm_num, ?_⟩, ?_⟩
  · exact (smul_free_single _ PUnit.unit _ _).trans (by rw [one_mul])
  · intro h
    have h' := (smul_free_single (fun _ : PUnit => (1 / 2 : ℂ)) PUnit.unit _ 1).symm.trans h
    rw [one_mul] at h'
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.1 (Finsupp.single_eq_zero.1 h'))

/-- Example. For an idempotent `e` of degree `0` and a degree `z` there is a projective module
with an element of degree `z` fixed by `e` through which such elements of any module correspond
to maps out of it: the right ideal `eA` with its grading shifted by `z`. -/
theorem exists_shifted_idempotent_projective [GradedAlgebra 𝒜] {e : A} (he : e ∈ 𝒜 0)
    (hee : e * e = e) (z : Λ) :
    ∃ (P : RightGradedModuleCat 𝒜 Λ) (g : P), Projective P ∧ g ∈ P.deg z ∧ op e • g = g ∧
      ∀ (M : RightGradedModuleCat 𝒜 Λ), ∀ m ∈ M.deg z, op e • m = m →
        ∃! φ : P ⟶ M, φ.1 g = m := by
  classical
  let d : PUnit → Λ := fun _ => z
  let F : RightGradedModuleCat 𝒜 Λ := free d
  let gen : F := (Finsupp.single PUnit.unit e : PUnit →₀ A)
  have hgen : gen ∈ F.deg z :=
    AddSubgroup.subset_closure ⟨PUnit.unit, 0, e, he, by simp [d], rfl⟩
  let f : F ⟶ F := freeLift d (fun _ => gen) fun _ => hgen
  have hf : ∀ a : A, f.1 (Finsupp.single PUnit.unit a : PUnit →₀ A) =
      (Finsupp.single PUnit.unit (e * a) : PUnit →₀ A) := fun a => by
    exact (freeLift_single d _ _ _ a).trans (smul_free_single d _ a e)
  have hff : ∀ v : F, f.1 (f.1 v) = f.1 v := fun (v : PUnit →₀ A) => by
    obtain ⟨a, rfl⟩ : ∃ a, Finsupp.single PUnit.unit a = v := ⟨v PUnit.unit, by ext; simp⟩
    rw [hf, hf, ← mul_assoc, hee]
  let P := F.sub f.1.range (proj_mem_range f)
  let r : F ⟶ P := ⟨f.1.rangeRestrict, fun w x hx => f.2 w x hx⟩
  let i : P ⟶ F := ⟨f.1.range.subtype, fun _ _ hx => hx⟩
  have hri : ∀ p : P, r.1 (i.1 p) = p := fun p => by
    obtain ⟨x, hx⟩ := p.2
    exact Subtype.ext ((congrArg f.1 hx.symm).trans ((hff x).trans hx))
  have hfg : f.1 (Finsupp.single PUnit.unit 1 : PUnit →₀ A) = gen :=
    (hf 1).trans (by rw [mul_one])
  let g : P := ⟨gen, (Finsupp.single PUnit.unit 1 : PUnit →₀ A), hfg⟩
  have heg : op e • g = g := Subtype.ext (by
    exact (smul_free_single d _ e e).trans (by rw [hee]))
  refine ⟨P, g, ⟨fun {E N} h p _ => ?_⟩, hgen, heg, fun M m hm hem => ?_⟩
  · exact ⟨i ≫ Projective.factorThru (r ≫ h) p, by
      rw [Category.assoc, Projective.factorThru_comp]
      exact hom_ext fun x => congrArg h.1 (hri x)⟩
  · refine ⟨i ≫ freeLift d (fun _ => m) fun _ => hm, ?_, fun φ hφ => hom_ext fun p => ?_⟩
    · exact (freeLift_single d (fun _ => m) (fun _ => hm) _ e).trans hem
    · obtain ⟨x, hx⟩ := p.2
      have hp : p = r.1 x := Subtype.ext hx.symm
      subst hp
      revert x
      intro x _
      change PUnit →₀ A at x
      obtain ⟨a, rfl⟩ : ∃ a, Finsupp.single PUnit.unit a = x := ⟨x PUnit.unit, by ext; simp⟩
      have e1 : r.1 (Finsupp.single PUnit.unit a : PUnit →₀ A) = op a • g :=
        Subtype.ext (freeLift_single d _ _ _ a)
      rw [e1, map_smul, map_smul, hφ]
      exact congrArg (op a • ·) ((freeLift_single d (fun _ => m) (fun _ => hm) _ e).trans hem).symm

end RightGradedModuleSanity
