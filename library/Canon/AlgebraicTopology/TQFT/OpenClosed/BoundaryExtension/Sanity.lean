import Canon.AlgebraicTopology.TQFT.OpenClosed.BoundaryExtension
import Mathlib.Algebra.DirectSum.LinearMap

universe u v w

open CategoryTheory DirectSum BoundaryExtension

namespace BoundaryExtensionSanity

section Helpers

variable {k : Type u} [Field k]

variable (k) in
/-- The grading of `k` with everything even. -/
def evenGrading : ZMod 2 → Submodule k k := fun i => if i = 0 then ⊤ else ⊥

lemma evenGrading_zero : evenGrading k 0 = ⊤ := if_pos rfl

lemma evenGrading_one : evenGrading k 1 = ⊥ := if_neg (by decide)

lemma eq_zero_of_mem_evenGrading {i : ZMod 2} {a : k} (ha : a ∈ evenGrading k i) (hi : i ≠ 0) :
    a = 0 := by
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · exact (hi rfl).elim
  · rwa [evenGrading_one, Submodule.mem_bot] at ha

lemma evenGrading_cases {i j : ZMod 2} {a b : k} (ha : a ∈ evenGrading k i)
    (hb : b ∈ evenGrading k j) : (i = 0 ∧ j = 0) ∨ a = 0 ∨ b = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr (Or.inr (eq_zero_of_mem_evenGrading hb hj))
  · exact Or.inr (Or.inl (eq_zero_of_mem_evenGrading ha hi))

instance : SetLike.GradedMonoid (evenGrading k) where
  one_mem := by rw [evenGrading_zero]; trivial
  mul_mem := fun i j a b ha hb => by
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · subst hi0 hj0; rw [add_zero, evenGrading_zero]; trivial
      · rw [eq_zero_of_mem_evenGrading hb hj0, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading ha hi0, zero_mul]; exact zero_mem _

noncomputable instance : GradedAlgebra (evenGrading k) :=
  GradedAlgebra.ofAlgHom (evenGrading k) (Algebra.ofId k (⨁ i, evenGrading k i))
    (Subsingleton.elim _ _) fun i x => by
      by_cases hi0 : i = 0
      · subst hi0
        rw [Algebra.ofId_apply, DirectSum.algebraMap_apply]
        congr 1
      · obtain rfl : x = 0 := Subtype.ext (eq_zero_of_mem_evenGrading x.2 hi0)
        simp

lemma superParity_of_mem {V : Type*} [AddCommGroup V] [Module k V] {𝒱 : ZMod 2 → Submodule k V}
    [Decomposition 𝒱] {i : ZMod 2} {x : V} (hx : x ∈ 𝒱 i) :
    superParity 𝒱 x = (-1 : k) ^ i.val • x := by
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rw [superParity_apply, decompose_of_mem_same 𝒱 hx,
      decompose_of_mem_ne 𝒱 hx (by decide : (0 : ZMod 2) ≠ 1), sub_zero, ZMod.val_zero, pow_zero,
      one_smul]
  · rw [superParity_apply, decompose_of_mem_same 𝒱 hx,
      decompose_of_mem_ne 𝒱 hx (by decide : (1 : ZMod 2) ≠ 0), zero_sub,
      show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]

lemma trace_evenGrading (ψ₁ ψ₂ : k) :
    LinearMap.trace k k (superParity (evenGrading k) ∘ₗ LinearMap.mulRight k ψ₂ ∘ₗ
      LinearMap.mulLeft k ψ₁) = ψ₁ * ψ₂ := by
  have hp : superParity (evenGrading k) = LinearMap.id := LinearMap.ext fun x => by
    have hx : x ∈ evenGrading k 0 := by rw [evenGrading_zero]; trivial
    rw [superParity_of_mem hx, ZMod.val_zero, pow_zero, one_smul, LinearMap.id_apply]
  have : superParity (evenGrading k) ∘ₗ LinearMap.mulRight k ψ₂ ∘ₗ LinearMap.mulLeft k ψ₁ =
      (ψ₁ * ψ₂) • LinearMap.id := by
    rw [hp, LinearMap.id_comp]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring
  rw [this, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

lemma isSymmetricFrobeniusSuperalgebra_smul {c : k} (hc : c ≠ 0) :
    GradedAlgebra.IsSymmetricFrobeniusSuperalgebra (evenGrading k) (c • LinearMap.mul k k) where
  finite := inferInstance
  nondegenerate := ⟨fun x hx => by simpa [hc] using hx 1, fun y hy => by simpa [hc] using hy 1⟩
  invariant a b d := by
    simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, mul_assoc]
  gradedSymm i j a b ha hb := by
    rcases evenGrading_cases ha hb with ⟨rfl, rfl⟩ | rfl | rfl
    · simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, ZMod.val_zero,
        mul_zero, pow_zero, one_mul]
      ring
    · simp
    · simp

lemma isFrobeniusSuperalgebra_mul :
    GradedAlgebra.IsFrobeniusSuperalgebra (evenGrading k) 0 (LinearMap.mul k k) where
  toIsSymmetricFrobeniusSuperalgebra := by
    simpa using isSymmetricFrobeniusSuperalgebra_smul (k := k) one_ne_zero
  supercomm := by
    intro i j a b ha hb
    rcases evenGrading_cases ha hb with ⟨rfl, rfl⟩ | rfl | rfl
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, mul_comm]
    · simp
    · simp
  degree i j a b ha hb hij := by
    rcases evenGrading_cases ha hb with ⟨rfl, rfl⟩ | rfl | rfl
    · exact absurd (add_zero 0) hij
    · simp
    · simp

variable (k) in
/-- The field `k` over itself: bulk metric `xy`, boundary metric `c xy` with `c² = 1`, `e = id`,
`f = c`. -/
noncomputable def selfExtension (c : k) (hc : c ^ 2 = 1) :
    BoundaryExtension (evenGrading k) 0 (LinearMap.mul k k) (evenGrading k)
      (c • LinearMap.mul k k) where
  bulk := isFrobeniusSuperalgebra_mul
  boundary := isSymmetricFrobeniusSuperalgebra_smul (by rintro rfl; simp at hc)
  toAlgHom := AlgHom.id k k
  map_mem _ _ h := h
  supercentral i j φ ψ hφ hψ := by
    rcases evenGrading_cases hφ hψ with ⟨rfl, rfl⟩ | rfl | rfl
    · rw [AlgHom.id_apply, ZMod.val_zero, mul_zero, pow_zero, one_smul, mul_comm]
    · simp
    · simp
  adjoint := c • LinearMap.id
  adjoint_spec φ ψ := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mul_apply', AlgHom.id_apply,
      smul_eq_mul]
    ring
  cardy ψ₁ ψ₂ := by
    rw [trace_evenGrading]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mul_apply', smul_eq_mul]
    linear_combination (ψ₁ * ψ₂) * hc

end Helpers

section General

variable {k : Type w} [Field k] {H : Type u} [Ring H] [Algebra k H] {O : Type v} [Ring O]
  [Algebra k O] {ℋ : ZMod 2 → Submodule k H} [GradedAlgebra ℋ] {n : ZMod 2}
  {η : LinearMap.BilinForm k H} {𝒪 : ZMod 2 → Submodule k O} [GradedAlgebra 𝒪]
  {ρ : LinearMap.BilinForm k O} (E : BoundaryExtension ℋ n η 𝒪 ρ)
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Characterisation: the adjoint `f` of `e` is determined by `η(φ, f(ψ)) = ρ(e(φ), ψ)`.
Catalogue: qt-def-boundary-extension-of-a-bulk-algebra. -/
theorem adjoint_unique (f' : O →ₗ[k] H) (hf' : ∀ φ ψ, η φ (f' ψ) = ρ (E.toAlgHom φ) ψ) :
    f' = E.adjoint :=
  LinearMap.ext fun ψ => sub_eq_zero.1 (E.bulk.nondegenerate.2 _ fun φ => by
    rw [map_sub, hf', E.adjoint_spec, sub_self])

/-- Cardy at `ψ₁ = ψ₂ = 1`: `η(f(1), f(1)) = sdim O = dim O₀ - dim O₁` (the supertrace of the
identity; a plain trace would give `dim O`).
Catalogue: qt-def-boundary-extension-of-a-bulk-algebra. -/
theorem metric_adjoint_one :
    η (E.adjoint 1) (E.adjoint 1) =
      (Module.finrank k (𝒪 0) : k) - (Module.finrank k (𝒪 1) : k) := by
  have := E.boundary.finite
  have hf : ∀ i, Set.MapsTo (superParity 𝒪) (𝒪 i) (𝒪 i) := fun i x hx => by
    rw [superParity_of_mem hx]; exact Submodule.smul_mem _ _ hx
  rw [E.cardy, LinearMap.mulRight_one, LinearMap.mulLeft_one, LinearMap.comp_id,
    LinearMap.comp_id, LinearMap.trace_eq_sum_trace_restrict (Decomposition.isInternal 𝒪) hf]
  have hr : ∀ i, (superParity 𝒪).restrict (hf i) = ((-1 : k) ^ i.val) • LinearMap.id :=
    fun i => LinearMap.ext fun x => Subtype.ext (superParity_of_mem x.2)
  simp only [hr, map_smul, LinearMap.trace_id, smul_eq_mul]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
    ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one, one_mul, neg_one_mul,
    sub_eq_add_neg]

/-- The module product is associative, `(φ₁φ₂)ψ = φ₁(φ₂ψ)` (it acts from the left).
Catalogue: qt-not-module-product-of-a-bulk-algebra-on-a-boundary-extension. -/
theorem moduleProduct_mul (φ₁ φ₂ : H) (ψ : O) :
    E.moduleProduct (φ₁ * φ₂) ψ = E.moduleProduct φ₁ (E.moduleProduct φ₂ ψ) := by
  simp only [moduleProduct_apply, map_mul, mul_assoc]

/-- Scalars `λ|0⟩` act by ordinary scalar multiplication: `(λ|0⟩)ψ = λψ`.
Catalogue: qt-not-module-product-of-a-bulk-algebra-on-a-boundary-extension. -/
theorem moduleProduct_algebraMap (c : k) (ψ : O) :
    E.moduleProduct (algebraMap k H c) ψ = c • ψ := by
  rw [moduleProduct_apply, AlgHom.commutes, Algebra.smul_def]

/-- Degenerate: a reduction of the zero boundary space has no labels (summands are nonzero).
Catalogue: qt-def-reduction-of-a-boundary-extension. -/
theorem Reduction.isEmpty_of_subsingleton [Subsingleton O] (R : E.Reduction Λ) : IsEmpty Λ :=
  ⟨fun a => R.ne_bot a a (by ext x; simp [Subsingleton.elim x 0])⟩

/-- A reduction of a nonzero boundary space has a label (the summands span `O`).
Catalogue: qt-def-reduction-of-a-boundary-extension. -/
theorem Reduction.nonempty_of_nontrivial [Nontrivial O] (R : E.Reduction Λ) : Nonempty Λ := by
  rcases isEmpty_or_nonempty Λ with h | h
  · obtain ⟨x, hx⟩ := exists_ne (0 : O)
    have htop := R.isInternal.submodule_iSup_eq_top
    rw [iSup_eq_bot.2 fun p => (h.false p.1).elim] at htop
    have hx' : x ∈ (⊥ : Submodule k O) := by rw [htop]; trivial
    exact (hx ((Submodule.mem_bot k).1 hx')).elim
  · exact h

/-- Degenerate: the zero boundary extension is reducible (the empty reduction is not trivial).
Catalogue: qt-def-reducible-irreducible-boundary-extension-trivial-reduction. -/
theorem isReducible_of_subsingleton [Subsingleton O] : E.IsReducible := by
  have htop : ∀ p : Submodule k O, p = ⊤ := fun p =>
    Submodule.eq_top_iff'.2 fun x => by simp [Subsingleton.elim x 0]
  exact ⟨Empty, inferInstance, inferInstance,
    { sub := fun a => a.elim
      isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (iSupIndep_subsingleton _) (htop _)
      ne_bot := fun a => a.elim
      decompose_mem := fun a => a.elim
      metric_eq_zero := fun a => a.elim
      mul_mem := fun a => a.elim
      mul_eq_zero := fun a => a.elim
      diagonal := fun φ => by simp [Subsingleton.elim (E.toAlgHom φ) 0] },
    by simp [Reduction.IsTrivial]⟩

/-- A topological D-brane has a nonzero boundary space.
Catalogue: qt-def-topological-d-brane. -/
theorem TopologicalDBrane.nontrivial (D : TopologicalDBrane.{u, v, w} ℋ n η) :
    Nontrivial D.carrier := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact D.isIrreducible (isReducible_of_subsingleton D.toBoundaryExtension)

/-- The D-branes `D a` are recovered from the unit: `1 = Σ_a 1^(a)` under `H_aa ≅ D a`.
Catalogue: qt-con-boundary-extension-of-the-bulk-theory-built-from-a-chosen-se. -/
theorem DBraneReduction.sum_symm_one {D : Λ → TopologicalDBrane.{u, v, w} ℋ n η}
    (R : E.DBraneReduction D) : ∑ a, ((R.diagEquiv a).symm 1 : O) = 1 := by
  simpa using (R.map_ext 1).symm

/-- A single D-brane is the boundary extension built from itself (one label, `H_** = O`).
Catalogue: qt-con-boundary-extension-of-the-bulk-theory-built-from-a-chosen-se. -/
theorem DBraneReduction.nonempty_self (D : TopologicalDBrane.{u, v, w} ℋ n η) :
    Nonempty (D.toBoundaryExtension.DBraneReduction (fun _ : Unit => D)) := by
  have := TopologicalDBrane.nontrivial D
  exact ⟨{
    sub := fun _ _ => ⊤
    isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_subsingleton _) iSup_const
    ne_bot := fun _ _ => top_ne_bot
    decompose_mem := fun _ _ _ _ _ => Submodule.mem_top
    metric_eq_zero := fun _ _ _ _ _ _ _ _ h => (h rfl).elim
    mul_mem := fun _ _ _ _ _ _ _ => Submodule.mem_top
    mul_eq_zero := fun _ _ _ _ _ _ _ _ h => (h rfl).elim
    diagonal := fun _ => Submodule.mem_iSup_of_mem () Submodule.mem_top
    diagEquiv := fun _ => LinearEquiv.ofTop ⊤ rfl
    map_mul := fun _ _ _ => rfl
    mem_iff := fun _ _ _ => Iff.rfl
    metric_eq := fun _ _ _ => rfl
    map_ext := fun _ => by rw [Finset.univ_unique, Finset.sum_singleton]; rfl }⟩

/-- The identities of the category of D-branes are orthogonal idempotents of `O`:
`1_a 1_b = 1_a` if `a = b` and `0` otherwise.
Catalogue: qt-con-category-of-d-branes. -/
theorem Reduction.val_id_mul_val_id (R : E.Reduction Λ) (a b : Λ) :
    Subtype.val (𝟙 (show R.DBrane from a)) * Subtype.val (𝟙 (show R.DBrane from b)) =
      if a = b then Subtype.val (𝟙 (show R.DBrane from a)) else (0 : O) := by
  change (R.unit.1 a : O) * R.unit.1 b = if a = b then (R.unit.1 a : O) else 0
  have horth : ∀ a b : Λ, a ≠ b → (R.unit.1 a : O) * R.unit.1 b = 0 := fun a b h =>
    R.mul_eq_zero a a b b _ _ (R.unit.1 a).2 (R.unit.1 b).2 h
  split_ifs with h
  · subst h
    calc (R.unit.1 a : O) * R.unit.1 a = ∑ b, (R.unit.1 a : O) * R.unit.1 b := by
          rw [Finset.sum_eq_single a (fun b _ hb => horth a b (Ne.symm hb))
            (fun h => (h (Finset.mem_univ a)).elim)]
      _ = R.unit.1 a := by rw [← Finset.mul_sum, R.unit.2.2, mul_one]
  · exact horth a b h

/-- The morphisms `a ⟶ b` are exactly the corner `1_b O 1_a` of `O` (so `Hom(a, b) = H_ba`,
not `H_ab`).
Catalogue: qt-con-category-of-d-branes. -/
theorem Reduction.exists_hom_iff (R : E.Reduction Λ) (a b : Λ) (ψ : O) :
    (∃ f : (show R.DBrane from a) ⟶ (show R.DBrane from b), Subtype.val f = ψ) ↔
      Subtype.val (𝟙 (show R.DBrane from b)) * ψ * Subtype.val (𝟙 (show R.DBrane from a)) =
        ψ := by
  constructor
  · rintro ⟨f, rfl⟩
    have h1 := congrArg Subtype.val (Category.comp_id f)
    have h2 := congrArg Subtype.val (Category.id_comp f)
    change (Subtype.val (𝟙 (show R.DBrane from b)) : O) * Subtype.val f = Subtype.val f at h1
    change (Subtype.val f : O) * Subtype.val (𝟙 (show R.DBrane from a)) = Subtype.val f at h2
    rw [h1, h2]
  · intro h
    change (R.unit.1 b : O) * ψ * R.unit.1 a = ψ at h
    have key : ∀ x : O, (R.unit.1 b : O) * x * R.unit.1 a ∈ R.sub b a := by
      intro x
      have hx : x ∈ ⨆ p : Λ × Λ, R.sub p.1 p.2 := R.isInternal.submodule_iSup_eq_top ▸ trivial
      induction hx using Submodule.iSup_induction' with
      | mem p x hx =>
        by_cases hc : b = p.1
        · by_cases hd : p.2 = a
          · exact R.mul_mem b p.2 a _ _ (R.mul_mem b b p.2 _ _ (R.unit.1 b).2 (hc ▸ hx))
              (hd ▸ (R.unit.1 a).2)
          · rw [R.mul_eq_zero b p.2 a a _ _ (R.mul_mem b b p.2 _ _ (R.unit.1 b).2 (hc ▸ hx))
              (R.unit.1 a).2 hd]
            exact zero_mem _
        · rw [R.mul_eq_zero b b p.1 p.2 _ _ (R.unit.1 b).2 hx hc, zero_mul]
          exact zero_mem _
      | zero => simp
      | add x y _ _ hx hy => simpa only [mul_add, add_mul] using add_mem hx hy
    exact ⟨⟨ψ, h ▸ key ψ⟩, rfl⟩

/-- `ρ` pairs `Hom(a, b)` with `Hom(b, a)` nondegenerately: a morphism `a ⟶ b` orthogonal to
every morphism `b ⟶ a` is zero.
Catalogue: qt-con-category-of-d-branes. -/
theorem Reduction.pairing_nondegenerate (R : E.Reduction Λ) {a b : R.DBrane} (f : a ⟶ b)
    (hf : ∀ g : b ⟶ a, ρ (Subtype.val f) (Subtype.val g) = 0) : Subtype.val f = (0 : O) := by
  refine E.boundary.nondegenerate.1 _ fun y => ?_
  have hy : y ∈ ⨆ p : Λ × Λ, R.sub p.1 p.2 := R.isInternal.submodule_iSup_eq_top ▸ trivial
  induction hy using Submodule.iSup_induction' with
  | mem p x hx =>
    by_cases hp : p = (a, b)
    · subst hp
      exact hf ⟨x, hx⟩
    · exact R.metric_eq_zero b a p.1 p.2 _ x f.2 hx hp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]

/-- Composition has degree zero: `f ∈ Hom(a, b)_i` and `g ∈ Hom(b, c)_j` give
`f ≫ g ∈ Hom(a, c)_{i+j}`.
Catalogue: qt-con-category-of-d-branes. -/
theorem Reduction.val_comp_mem (R : E.Reduction Λ) {a b c : R.DBrane} (f : a ⟶ b) (g : b ⟶ c)
    {i j : ZMod 2} (hf : Subtype.val f ∈ 𝒪 i) (hg : Subtype.val g ∈ 𝒪 j) :
    Subtype.val (f ≫ g) ∈ 𝒪 (i + j) := by
  have := SetLike.GradedMul.mul_mem hg hf
  rwa [add_comm] at this

/-- Even morphisms are fixed by the parity `(-1)^F`.
Catalogue: qt-con-even-subcategory-of-the-category-of-d-branes. -/
theorem Reduction.superParity_of_even (R : E.Reduction Λ) {a b : R.DBrane} (f : a ⟶ b)
    (hf : R.evenMorphisms f) : superParity 𝒪 (Subtype.val f) = Subtype.val f := by
  have h : Subtype.val f ∈ 𝒪 0 := hf
  rw [superParity_of_mem h, ZMod.val_zero, pow_zero, one_smul]

/-- Non-instance: a nonzero odd morphism is not in the even subcategory.
Catalogue: qt-con-even-subcategory-of-the-category-of-d-branes. -/
theorem Reduction.not_even_of_odd (R : E.Reduction Λ) {a b : R.DBrane} (f : a ⟶ b)
    (h1 : Subtype.val f ∈ 𝒪 1) (h0 : Subtype.val f ≠ 0) : ¬ R.evenMorphisms f := by
  intro hf
  have h : Subtype.val f ∈ 𝒪 0 := hf
  apply h0
  rw [← decompose_of_mem_same 𝒪 h1, decompose_of_mem_ne 𝒪 h (by decide : (0 : ZMod 2) ≠ 1)]

end General

section Self

variable {k : Type u} [Field k]

/-- `k` over itself with boundary metric `c η` is a boundary extension iff `c² = 1` (Cardy:
`η(f 1, f 1) = c²` must equal the supertrace `1`).
Catalogue: qt-def-boundary-extension-of-a-bulk-algebra. -/
theorem nonempty_selfExtension_iff (c : k) :
    Nonempty (BoundaryExtension (evenGrading k) 0 (LinearMap.mul k k) (evenGrading k)
      (c • LinearMap.mul k k)) ↔ c ^ 2 = 1 := by
  refine ⟨fun ⟨E⟩ => ?_, fun hc => ⟨selfExtension k c hc⟩⟩
  have h1 : E.adjoint 1 = c := by simpa using E.adjoint_spec 1 1
  have := E.cardy 1 1
  rw [trace_evenGrading, h1] at this
  simpa [sq] using this

/-- The one-dimensional extension `k` of `k` is irreducible: a reduction of a line has one label.
Catalogue: qt-def-reducible-irreducible-boundary-extension-trivial-reduction. -/
theorem selfExtension_isIrreducible : (selfExtension k 1 (one_pow 2)).IsIrreducible := by
  rintro ⟨Λ, _, _, R, hR⟩
  have := Reduction.nonempty_of_nontrivial (R := R)
  have h1 : 1 < Fintype.card Λ := by
    have := Fintype.card_pos (α := Λ)
    unfold Reduction.IsTrivial at hR
    omega
  obtain ⟨a, b, hab⟩ := (Fintype.one_lt_card_iff_nontrivial.1 h1).exists_pair_ne
  have hd := R.isInternal.submodule_iSupIndep.pairwiseDisjoint
    (show ((a, a) : Λ × Λ) ≠ (a, b) from fun h => hab (Prod.ext_iff.1 h).2)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (R.ne_bot a a)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (R.ne_bot a b)
  have hxb : x ∈ R.sub a b := by
    have := Submodule.smul_mem (R.sub a b) (x * y⁻¹) hy
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one] at this
  exact hx0 (Submodule.disjoint_def.1 hd x hx hxb)

/-- The field `k` is a topological D-brane of the bulk algebra `k`.
Catalogue: qt-def-topological-d-brane. -/
theorem nonempty_topologicalDBrane_self :
    Nonempty (TopologicalDBrane.{u, u, u} (evenGrading k) 0 (LinearMap.mul k k)) :=
  ⟨{ carrier := k
     grading := evenGrading k
     metric := (1 : k) • LinearMap.mul k k
     toBoundaryExtension := selfExtension k 1 (one_pow 2)
     isIrreducible := selfExtension_isIrreducible }⟩

end Self

section TwoSector

/-- `O_ab ⊆ ℚ` for `twoSector`: zero for `(a, b) = (false, true)`, all of `ℚ` otherwise. -/
def twoSpace (a b : Bool) : Submodule ℚ ℚ := if a = false ∧ b = true then ⊥ else ⊤

lemma twoSpace_mul_mem (a b c : Bool) (x : twoSpace a b) (y : twoSpace b c) :
    (x : ℚ) * y ∈ twoSpace a c := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  cases a <;> cases b <;> cases c <;> simp only [twoSpace] at hx hy ⊢ <;> simp_all

/-- Two boundary conditions over `ℚ`: `O_aa = ℚ`, `O_{true,false} = ℚ`, `O_{false,true} = 0`, the
product of `ℚ`, `θ = id`. -/
def twoSector : OpenSectorAlgebra.{0} ℚ Bool where
  O a b := twoSpace a b
  mul a b c := LinearMap.mk₂ ℚ (fun x y => ⟨x * y, twoSpace_mul_mem a b c x y⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_left_comm _ _ _))
  one a := ⟨1, by cases a <;> simp [twoSpace]⟩
  mul_assoc _ _ _ _ x y z := Subtype.ext (mul_assoc (x : ℚ) y z)
  one_mul _ _ x := Subtype.ext (one_mul (x : ℚ))
  mul_one _ _ x := Subtype.ext (mul_one (x : ℚ))
  trace a := (twoSpace a a).subtype
  finite _ := inferInstance
  nondegenerate a := by
    have h1 : (1 : ℚ) ∈ twoSpace a a := by cases a <;> simp [twoSpace]
    refine ⟨fun x hx => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · have h := hx ⟨1, h1⟩
      change (x : ℚ) * 1 = 0 at h
      simpa using h
    · have h := hy ⟨1, h1⟩
      change 1 * (y : ℚ) = 0 at h
      simpa using h

/-- The boundary category reads `Hom(β₀, β₁) = O_{β₀β₁}` (the interval with `β₀` at `0`): on
`twoSector`, `Hom(true, false) = O_{true,false} = ℚ` is nonzero while
`Hom(false, true) = O_{false,true} = 0`.
Catalogue: qt-def-open-closed-topological-field-theory-boundary-category. -/
theorem twoSector_boundaryCategory_hom :
    Nontrivial ((show twoSector.BoundaryCategory from true) ⟶
        (show twoSector.BoundaryCategory from false)) ∧
      Subsingleton ((show twoSector.BoundaryCategory from false) ⟶
        (show twoSector.BoundaryCategory from true)) := by
  refine ⟨?_, ?_⟩
  · change Nontrivial (twoSpace true false)
    exact ⟨⟨⟨1, by simp [twoSpace]⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  · change Subsingleton (twoSpace false true)
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx := x.2
    have hy := y.2
    simp only [twoSpace, and_self, if_true, Submodule.mem_bot] at hx hy
    rw [hx, hy]

end TwoSector

section FreedHopkins

variable {K : Type w} [Field K] {B₀ : Type v} (A : OpenSectorAlgebra.{u} K B₀)

/-- The identity-on-objects functor `ψ ↦ ψ.op` to the opposite of Moore–Segal's `B`. -/
def toOp : A.BoundaryCategory ⥤ A.BoundaryConditionᵒᵖ where
  obj a := Opposite.op (show A.BoundaryCondition from a)
  map {a b} ψ := Quiver.Hom.op
    (show (show A.BoundaryCondition from b) ⟶ (show A.BoundaryCondition from a) from ψ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Freed–Hopkins' boundary category is the opposite of Moore–Segal's category `B` of boundary
conditions (`Hom_B(b, a) = O_ab`).
Catalogue: qt-def-open-closed-topological-field-theory-boundary-category. -/
theorem toOp_isEquivalence : (toOp A).IsEquivalence where
  faithful := ⟨fun h => Quiver.Hom.op_inj h⟩
  full := ⟨fun f => ⟨f.unop, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨Y.unop, ⟨Iso.refl _⟩⟩⟩

end FreedHopkins

end BoundaryExtensionSanity
