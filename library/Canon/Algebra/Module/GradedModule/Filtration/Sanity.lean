import Canon.Algebra.Homology.SpectralSequence.Filtered.Homology.Sanity
import Canon.Algebra.Module.GradedModule.Filtration
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.TorsionFree

open scoped TensorProduct

namespace GradedModule.Filtration.Sanity

open GradedModule GradedModule.Filtration

/-- The ground ring `R` as a graded module, `R` in degree `0` and `0` elsewhere. -/
abbrev groundRing (R : Type*) [CommRing R] : ℤ → Type _ :=
  fun n => ↥(if n = 0 then (⊤ : Submodule R R) else ⊥)

/-- The constant filtration `F_p A = S` for every `p`. -/
abbrev constFiltration {R : Type*} [CommRing R] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (S : ∀ n, Submodule R (A n)) : Filtration R A where
  piece _ := S
  mono := monotone_const

/-- The degree filtration of `ℤ` in every degree: `F_p A_n = A_n` for `n ≤ p`, else `0`. -/
def degFiltration : Filtration ℤ (fun _ : ℤ => ℤ) where
  piece p n := if n ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The filtration `2ℤ ⊂ ℤ`, in every filtration degree and every internal degree. -/
abbrev twoFiltration : Filtration ℤ (fun _ : ℤ => ℤ) :=
  constFiltration fun _ => Submodule.span ℤ {(2 : ℤ)}

/-- The trivial filtration has `F_0 A = A` and `F_{-1} A = 0`. -/
theorem trivial_piece_zero_and_neg_one (R : Type*) [CommRing R] (A : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (n : ℤ) :
    (trivial : Filtration R A).piece 0 n = ⊤ ∧ (trivial : Filtration R A).piece (-1) n = ⊥ := by
  simp [trivial]

/-- The trivial filtration of any graded module is complete. -/
theorem trivial_isComplete (R : Type*) [CommRing R] (A : ℤ → Type*) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] : (trivial : Filtration R A).IsComplete := by
  intro n
  refine ⟨eq_top_iff.2 (le_iSup_of_le 0 (by simp [trivial])), fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x (-1))
  have key : ∀ b : A n, (Submodule.Quotient.mk b : A n ⧸ (trivial : Filtration R A).piece (-1) n) =
      Submodule.Quotient.mk a → b = a := by
    intro b hb
    rw [Submodule.Quotient.eq] at hb
    simpa [trivial, sub_eq_zero] using hb
  refine ⟨a, fun p => ?_, fun b hb => key b ((hb (-1)).trans ha.symm)⟩
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x p)
  rcases lt_or_ge p 0 with hp | hp
  · have h1 := hx p (-1) (by omega)
    rw [← hc, ← ha] at h1
    simp only [Submodule.mapQ_apply, LinearMap.id_apply] at h1
    rw [← hc, key c h1]
  · rw [← hc, Submodule.Quotient.eq]
    simp [trivial, hp]

/-- The ground ring `R` (in degree `0`) with its trivial filtration is complete. -/
theorem trivial_isComplete_groundRing (R : Type*) [CommRing R] :
    (trivial : Filtration R (groundRing R)).IsComplete :=
  trivial_isComplete R (groundRing R)

/-- The zero filtration of `ℤ` is not complete: `ℤ` is not the union of the `F_p`. -/
theorem not_isComplete_bot : ¬ (constFiltration fun _ => ⊥ :
    Filtration ℤ (fun _ : ℤ => ℤ)).IsComplete := by
  intro h
  have h0 := (h 0).1
  rw [iSup_const] at h0
  exact bot_ne_top h0

/-- The constant filtration `F_p = ℤ` is not complete: `ℤ → lim ℤ/F_p = 0` is not injective. -/
theorem not_isComplete_top : ¬ (constFiltration fun _ => ⊤ :
    Filtration ℤ (fun _ : ℤ => ℤ)).IsComplete := by
  intro h
  obtain ⟨a, -, hu⟩ := (h 0).2 (fun _ => 0) (fun p q _ => map_zero _)
  have h0 := hu 0 fun p => (Submodule.Quotient.mk_eq_zero _).2 Submodule.mem_top
  have h1 := hu 1 fun p => (Submodule.Quotient.mk_eq_zero _).2 Submodule.mem_top
  exact absurd (h0.trans h1.symm) (by norm_num)

/-- Over a field every filtration is flat. -/
theorem isFlat_of_field (K : Type*) [Field K] (A : ℤ → Type*) [∀ n, AddCommGroup (A n)]
    [∀ n, Module K (A n)] (F : Filtration K A) : F.IsFlat :=
  fun _ _ => inferInstance

/-- The filtration `2ℤ ⊂ ℤ` is not flat: `ℤ/2` is not a flat `ℤ`-module. -/
theorem not_isFlat_two : ¬ twoFiltration.IsFlat := by
  intro h
  have : Module.Flat ℤ (ℤ ⧸ Submodule.span ℤ {(2 : ℤ)}) := h 0 0
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := ℤ ⧸ Submodule.span ℤ {(2 : ℤ)})
    (IsRegular.of_ne_zero (by norm_num : (2 : ℤ) ≠ 0))
  have h1 : (Submodule.Quotient.mk 1 : ℤ ⧸ Submodule.span ℤ {(2 : ℤ)}) = 0 := by
    refine hreg ?_
    simp only [smul_zero]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
    exact Submodule.mem_span_singleton_self 2
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  rw [smul_eq_mul] at ha
  omega

/-- Over a field every filtration is split. -/
theorem isSplit_of_field (K : Type*) [Field K] (A : ℤ → Type*) [∀ n, AddCommGroup (A n)]
    [∀ n, Module K (A n)] (F : Filtration K A) : F.IsSplit :=
  fun _ _ => LinearMap.exists_rightInverse_of_surjective _ (Submodule.range_mkQ _)

/-- The filtration `2ℤ ⊂ ℤ` is not split: `0 → 2ℤ → ℤ → ℤ/2 → 0` does not split. -/
theorem not_isSplit_two : ¬ twoFiltration.IsSplit := by
  intro h
  obtain ⟨s, hs⟩ := h 0 0
  have h2 : (2 : ℤ) • s (Submodule.Quotient.mk 1) = 0 := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2, map_zero]
    simp
  have hm : s (Submodule.Quotient.mk 1) = 0 := by simpa using h2
  have h3 := LinearMap.congr_fun hs (Submodule.Quotient.mk 1)
  rw [LinearMap.comp_apply, hm, map_zero, LinearMap.id_apply, eq_comm,
    Submodule.Quotient.mk_eq_zero] at h3
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
  have ha' : a * 2 = 1 := ha
  omega

/-- For the degree filtration, `E⁰_{3,0} = (F_3/F_2)_3 = ℤ` is nonzero. -/
theorem associatedGraded_degFiltration_nontrivial :
    Nontrivial (degFiltration.associatedGraded (3, 0)) := by
  refine ⟨⟨Submodule.Quotient.mk ⟨1, by simp [degFiltration]⟩, 0, ?_⟩⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  simp [degFiltration]
  exact one_ne_zero

/-- For the degree filtration, `E⁰_{3,1} = (F_3/F_2)_4 = 0`: `E⁰` is concentrated on `q = 0`. -/
theorem associatedGraded_degFiltration_subsingleton :
    Subsingleton (degFiltration.associatedGraded (3, 1)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have ha := a.2
  have hb := b.2
  simp [degFiltration] at ha hb
  exact congrArg _ (ha.trans hb.symm)

/-- `E⁰` preserves identities. -/
theorem associatedGradedMap_id (R : Type*) [CommRing R] (A : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (F : Filtration R A) (pq : ℤ × ℤ) :
    F.associatedGradedMap F (fun _ => LinearMap.id) (fun _ _ _ hx => hx) pq = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H z => rfl

/-- `E⁰` preserves composition. -/
theorem associatedGradedMap_comp (R : Type*) [CommRing R] (A B C : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module R (B n)] [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (F : Filtration R A) (G : Filtration R B) (H : Filtration R C)
    (f : ∀ n, A n →ₗ[R] B n) (g : ∀ n, B n →ₗ[R] C n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n))
    (hg : ∀ p n, G.piece p n ≤ (H.piece p n).comap (g n)) (pq : ℤ × ℤ) :
    G.associatedGradedMap H g hg pq ∘ₗ F.associatedGradedMap G f hf pq =
      F.associatedGradedMap H (fun n => g n ∘ₗ f n) (fun p n _ hx => hg p n (hf p n hx)) pq := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H z => rfl

/-- In `F_2(A ⊗ B)` for the degree filtrations: `1 ⊗ 1 ∈ A_3 ⊗ B_{-1}` (from `F_3 ⊗ F_{-1}`). -/
theorem tmul_mem_tensor_degFiltration :
    DirectSum.lof ℤ _ (fun _ : {ij : ℤ × ℤ // ij.1 + ij.2 = 2} => ℤ ⊗[ℤ] ℤ)
        ⟨(3, -1), by norm_num⟩ ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) ∈
      (degFiltration.tensor degFiltration).piece 2 2 := by
  have h1 : (1 : ℤ) ∈ degFiltration.piece 3 3 := by simp [degFiltration]
  have h2 : (1 : ℤ) ∈ degFiltration.piece (-1) (-1) := by simp [degFiltration]
  refine Submodule.mem_iSup_of_mem ⟨(3, -1), by norm_num⟩
    (Submodule.mem_iSup_of_mem ⟨(3, -1), by norm_num⟩ ⟨⟨1, h1⟩ ⊗ₜ ⟨1, h2⟩, ?_⟩)
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
    Submodule.coe_subtype]
  rfl

/-- For the degree filtrations, `F_2(A ⊗ B)` is zero in degree `3`. -/
theorem tensor_degFiltration_piece_eq_bot :
    (degFiltration.tensor degFiltration).piece 2 3 = ⊥ := by
  refine iSup_eq_bot.2 fun ij => iSup_eq_bot.2 fun kl => LinearMap.range_eq_bot.2 ?_
  refine TensorProduct.ext' fun a b => ?_
  have ha := a.2
  have hb := b.2
  have hij := ij.2
  have hkl := kl.2
  simp only [degFiltration] at ha hb
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.zero_apply]
  by_cases h1 : kl.1.1 ≤ ij.1.1
  · have h2 : ¬ kl.1.2 ≤ ij.1.2 := by omega
    have hb' : (b : ℤ) = 0 := by simpa [h2] using hb
    simp [hb']
  · have ha' : (a : ℤ) = 0 := by simpa [h1] using ha
    simp [ha']

/-- The degree filtration is nondegenerate: in degree `0` it is `0` at `p = -1` and all of `ℤ` at
`p = 0`, so the inclusion `F_{-1} ⊆ F_0` is strict.
Catalogue: ht-def-filtration-of-a-module. -/
theorem degFiltration_piece_neg_one_zero :
    degFiltration.piece (-1) 0 = ⊥ ∧ degFiltration.piece 0 0 = ⊤ := by
  simp [degFiltration]

/-- The degree filtration is exhaustive: in every degree `n`, the union of the `F_p` is `ℤ`.
Catalogue: ht-def-filtration-of-a-module. -/
theorem iSup_degFiltration_piece (n : ℤ) : (⨆ p, degFiltration.piece p n) = ⊤ :=
  eq_top_iff.2 (le_iSup_of_le n (by simp [degFiltration]))

/-- The trivial filtration of `ℤ` is all of `ℤ` at `p = 0` in degree `0`. Catches an off-by-one
trivial filtration with `F_0 A = 0`.
Catalogue: ht-def-complete-filtration. -/
theorem trivial_int_piece_zero :
    (trivial : Filtration ℤ (fun _ : ℤ => ℤ)).piece 0 0 = ⊤ :=
  (trivial_piece_zero_and_neg_one ℤ _ 0).1

/-- The zero filtration of `ℤ` is not complete, because `ℤ` is not the union of the `F_p`. Catches
a completeness that drops the colimit condition `A = colim F_p A`.
Catalogue: ht-def-complete-filtration. -/
theorem not_isComplete_int_zero_filtration :
    ¬ (⟨fun _ _ => ⊥, monotone_const⟩ : Filtration ℤ (fun _ : ℤ => ℤ)).IsComplete :=
  not_isComplete_bot

/-- The constant filtration `F_p = ℤ` is not complete, because `ℤ → lim ℤ/F_p = 0` is not
injective. Catches a completeness that asks only for lifts, not unique lifts.
Catalogue: ht-def-complete-filtration. -/
theorem not_isComplete_int_top_filtration :
    ¬ (⟨fun _ _ => ⊤, monotone_const⟩ : Filtration ℤ (fun _ : ℤ => ℤ)).IsComplete :=
  not_isComplete_top

/-- The filtration `2ℤ ⊂ ℤ` is not flat, because `ℤ/2` is not flat. Catches a flatness asked of
the pieces `F_p A` instead of the quotients `A/F_p A`.
Catalogue: ht-def-flat-filtration. -/
theorem not_isFlat_int_two_filtration :
    ¬ (⟨fun _ _ => Submodule.span ℤ {(2 : ℤ)}, monotone_const⟩ :
      Filtration ℤ (fun _ : ℤ => ℤ)).IsFlat :=
  not_isFlat_two

/-- The filtration `2ℤ ⊂ ℤ` is not split. Catches a splitting that drops the section law.
Catalogue: ht-def-split-filtration. -/
theorem not_isSplit_int_two_filtration :
    ¬ (⟨fun _ _ => Submodule.span ℤ {(2 : ℤ)}, monotone_const⟩ :
      Filtration ℤ (fun _ : ℤ => ℤ)).IsSplit :=
  not_isSplit_two

/-- For the degree filtration of `ℤ`, `E⁰_{3,0} = (F_3/F_2)_3 = ℤ` is nonzero. Catches `E⁰_{p,q}`
taken in internal degree `q` instead of total degree `p + q`.
Catalogue: ht-def-associated-graded-module-2. -/
theorem associatedGraded_int_deg_nontrivial :
    let D : Filtration ℤ (fun _ : ℤ => ℤ) := ⟨fun p n => if n ≤ p then ⊤ else ⊥, fun p q h n => by
      dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega⟩
    Nontrivial (D.associatedGraded (3, 0)) :=
  associatedGraded_degFiltration_nontrivial

/-- `E⁰` of the identity of `ℤ` with its trivial filtration is the identity of `E⁰_{0,0} = ℤ`.
Catalogue: ht-def-associated-graded-module-2. -/
theorem associatedGradedMap_id_trivial_int :
    (trivial : Filtration ℤ (fun _ : ℤ => ℤ)).associatedGradedMap trivial
      (fun _ => LinearMap.id) (fun _ _ _ hx => hx) (0, 0) = LinearMap.id :=
  associatedGradedMap_id ℤ _ _ _

/-- For the degree filtrations of `ℤ`, `F_2(A ⊗ B)` is zero in degree `3`. Catches a tensor
filtration shifted up, summing over `i + j = p + 1`.
Catalogue: ht-con-filtration-of-a-tensor-product. -/
theorem tensor_int_deg_piece_two_three_eq_bot :
    let D : Filtration ℤ (fun _ : ℤ => ℤ) := ⟨fun p n => if n ≤ p then ⊤ else ⊥, fun p q h n => by
      dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega⟩
    (D.tensor D).piece 2 3 = ⊥ :=
  tensor_degFiltration_piece_eq_bot

/-- For the degree filtrations of `ℤ`, `F_2(A ⊗ B)` is nonzero in degree `2`: it holds
`1 ⊗ 1 ∈ A_3 ⊗ B_{-1}`. Catches a tensor filtration shifted down, over `i + j = p - 1`.
Catalogue: ht-con-filtration-of-a-tensor-product. -/
theorem tensor_int_deg_piece_two_two_ne_bot :
    let D : Filtration ℤ (fun _ : ℤ => ℤ) := ⟨fun p n => if n ≤ p then ⊤ else ⊥, fun p q h n => by
      dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega⟩
    (D.tensor D).piece 2 2 ≠ ⊥ := by
  intro D h
  have hm : _ ∈ (D.tensor D).piece 2 2 := tmul_mem_tensor_degFiltration
  rw [h, Submodule.mem_bot] at hm
  have := congrArg (fun x => TensorProduct.lid ℤ ℤ (x ⟨(3, -1), by norm_num⟩)) hm
  simp [DirectSum.lof_eq_of] at this

section HomologyFiltration

open ChainComplex.Filtration.Sanity ChainComplex.Filtration.HomologySanity FilteredHomologyExample

variable {R : Type*} [Ring R] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  (F : Filtration R A)

/-- Every element of `E⁰_{p,q}` is the class of an element of `F_p A_{p+q}`. -/
theorem associatedGraded_mk_surjective (p q : ℤ) (y : F.associatedGraded (p, q)) :
    ∃ x : F.piece p (p + q), (Submodule.Quotient.mk x : F.associatedGraded (p, q)) = y :=
  Submodule.Quotient.mk_surjective _ y

/-- The class in `E⁰_{p,q}` of `x ∈ F_p A_{p+q}` vanishes exactly when `x ∈ F_{p-1} A_{p+q}`: the
quotient is by `F_{p-1}`. -/
theorem associatedGraded_mk_eq_zero_iff (p q : ℤ) (x : F.piece p (p + q)) :
    (Submodule.Quotient.mk x : F.associatedGraded (p, q)) = 0 ↔
      (x : A (p + q)) ∈ F.piece (p - 1) (p + q) :=
  Submodule.Quotient.mk_eq_zero _

/-- Where `F_{p-1}` and `F_p` agree in degree `p + q`, the piece `E⁰_{p,q}` is zero. -/
theorem associatedGraded_subsingleton_of_eq (p q : ℤ)
    (h : F.piece (p - 1) (p + q) = F.piece p (p + q)) : Subsingleton (F.associatedGraded (p, q)) :=
  Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 h.ge)

/-- Where `F_{p-1}` and `F_p` differ in degree `p + q`, the piece `E⁰_{p,q}` is not zero. -/
theorem associatedGraded_nontrivial_of_ne (p q : ℤ)
    (h : F.piece (p - 1) (p + q) ≠ F.piece p (p + q)) : Nontrivial (F.associatedGraded (p, q)) :=
  Submodule.Quotient.nontrivial_iff.2 fun h' =>
    h (le_antisymm (F.mono (by omega) _) (Submodule.comap_subtype_eq_top.1 h'))

/-- Where `F_p` is everything and `F_{p-1}` is zero in degree `p + q`, the piece `E⁰_{p,q}` is
`A_{p+q}`: the class of `x` corresponds to `x`. -/
def associatedGradedEquivOfTopBot (p q : ℤ) (h₁ : F.piece p (p + q) = ⊤)
    (h₀ : F.piece (p - 1) (p + q) = ⊥) : F.associatedGraded (p, q) ≃ₗ[R] A (p + q) :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [h₀, Submodule.comap_bot, Submodule.ker_subtype])).trans (LinearEquiv.ofTop _ h₁)

theorem associatedGradedEquivOfTopBot_mk (p q : ℤ) (h₁ : F.piece p (p + q) = ⊤)
    (h₀ : F.piece (p - 1) (p + q) = ⊥) (x : F.piece p (p + q)) :
    associatedGradedEquivOfTopBot F p q h₁ h₀ (Submodule.Quotient.mk x) = (x : A (p + q)) :=
  rfl

end HomologyFiltration

section HomologyFiltrationExamples

open ChainComplex.Filtration.Sanity ChainComplex.Filtration.HomologySanity FilteredHomologyExample

universe v u

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ)

/-- `E⁰H_*` of a filtered chain complex, the source's case: for the image filtration
`F_pH_n(C) = im(H_n(F_pC) → H_n(C))`, the class in `E⁰_{p,q}H_*(C)` of `x ∈ F_pH_{p+q}(C)`
vanishes exactly when `x ∈ F_{p-1}H_{p+q}(C)`. -/
theorem homologyFiltration_associatedGraded_mk_eq_zero_iff (G : C.Filtration) (p q : ℤ)
    (x : G.homologyFiltration.piece p (p + q)) :
    (Submodule.Quotient.mk x : G.homologyFiltration.associatedGraded (p, q)) = 0 ↔
      (x : C.homology (p + q)) ∈ G.homologyFiltration.piece (p - 1) (p + q) :=
  associatedGraded_mk_eq_zero_iff G.homologyFiltration p q x

/-- For a chain complex filtered by degree, the top quotient `E⁰_{p,0}H_*(C) = F_pH_p/F_{p-1}H_p`
is all of `H_p(C)`. -/
theorem byDegree_homologyFiltration_associatedGraded_zero (p : ℤ) :
    Nonempty ((byDegree C).homologyFiltration.associatedGraded (p, 0) ≃ₗ[R] C.homology (p + 0)) :=
  ⟨associatedGradedEquivOfTopBot _ p 0 (byDegree_homologyFiltration_of_le C (by omega))
    (byDegree_homologyFiltration_of_lt C (by omega))⟩

/-- For a chain complex filtered by degree, `E⁰_{p,q}H_*(C) = 0` for `q ≠ 0`. -/
theorem byDegree_homologyFiltration_associatedGraded_of_ne (p : ℤ) {q : ℤ} (hq : q ≠ 0) :
    Subsingleton ((byDegree C).homologyFiltration.associatedGraded (p, q)) := by
  refine associatedGraded_subsingleton_of_eq _ p q ?_
  by_cases h : q < 0
  · rw [byDegree_homologyFiltration_of_le C (by omega),
      byDegree_homologyFiltration_of_le C (by omega)]
  · rw [byDegree_homologyFiltration_of_lt C (by omega),
      byDegree_homologyFiltration_of_lt C (by omega)]

/-- For `X = ℝP² ∨ S¹` filtered by `∅ ⊆ ℝP¹ ⊆ X`, the associated graded of `H_1(X)` has exactly
two nonzero pieces, `E⁰_{0,1}H = F_0H_1` and `E⁰_{1,0}H = H_1/F_0H_1`; `E⁰_{2,-1}H = 0`. -/
theorem wedge_homologyFiltration_associatedGraded :
    Nontrivial (filt.homologyFiltration.associatedGraded (0, 1)) ∧
      Nontrivial (filt.homologyFiltration.associatedGraded (1, 0)) ∧
      Subsingleton (filt.homologyFiltration.associatedGraded (2, -1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := wedge_homologyFiltration_one
  refine ⟨associatedGraded_nontrivial_of_ne _ 0 1 ?_, associatedGraded_nontrivial_of_ne _ 1 0 ?_,
    associatedGraded_subsingleton_of_eq _ 2 (-1) ?_⟩
  · show filt.homologyFiltration.piece (-1) 1 ≠ filt.homologyFiltration.piece 0 1
    rw [h0]
    exact fun h => h1 h.symm
  · show filt.homologyFiltration.piece 0 1 ≠ filt.homologyFiltration.piece 1 1
    rw [h3]
    exact h2
  · show filt.homologyFiltration.piece 1 1 = filt.homologyFiltration.piece 2 1
    rw [h3, homologyFiltration_eq_top filt 2 1 (filt_piece_of_pos (by omega) 1)]

end HomologyFiltrationExamples

end GradedModule.Filtration.Sanity


namespace GradedModule.Filtration.AssociatedGradedMapSanity

open GradedModule GradedModule.Filtration

section General

/-- The value of `E⁰f` on classes: the class of `x ∈ F_pA_{p+q}` goes to the class of `f x`. -/
theorem associatedGradedMap_mk (R : Type*) [Ring R] (A B : ℤ → Type*) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    (F : Filtration R A) (G : Filtration R B) (f : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n)) (p q : ℤ) (x : F.piece p (p + q)) :
    F.associatedGradedMap G f hf (p, q) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f (p + q) x, hf p (p + q) x.2⟩ :=
  rfl

/-- The kernel criterion: `E⁰f` vanishes in bidegree `(p, q)` exactly when `f` carries
`F_pA_{p+q}` into `G_{p-1}B_{p+q}`. It fixes the three conventions of the bidegree: the first
index is the filtration degree, the quotient is by the term one step below, and the internal
degree is the total degree `p + q`. -/
theorem associatedGradedMap_eq_zero_iff (R : Type*) [Ring R] (A B : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module R (B n)] (F : Filtration R A) (G : Filtration R B) (f : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n)) (p q : ℤ) :
    F.associatedGradedMap G f hf (p, q) = 0 ↔
      F.piece p (p + q) ≤ (G.piece (p - 1) (p + q)).comap (f (p + q)) := by
  constructor
  · intro h x hx
    have h0 := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [associatedGradedMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · intro h
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [associatedGradedMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact h x.2

/-- `E⁰f` is injective in bidegree `(p, q)` exactly when `f` is strict there: an element of
`F_pA_{p+q}` that `f` sends into `G_{p-1}B_{p+q}` already lies in `F_{p-1}A_{p+q}`. -/
theorem associatedGradedMap_injective_iff (R : Type*) [Ring R] (A B : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module R (B n)] (F : Filtration R A) (G : Filtration R B) (f : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n)) (p q : ℤ) :
    Function.Injective (F.associatedGradedMap G f hf (p, q)) ↔
      ∀ x ∈ F.piece p (p + q), f (p + q) x ∈ G.piece (p - 1) (p + q) →
        x ∈ F.piece (p - 1) (p + q) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx hfx
    have h0 := h (Submodule.Quotient.mk ⟨x, hx⟩) (by
      rw [associatedGradedMap_mk, Submodule.Quotient.mk_eq_zero]
      exact hfx)
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · intro h y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [associatedGradedMap_mk, Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.Quotient.mk_eq_zero]
    exact h x x.2 hy

/-- `E⁰f` is surjective in bidegree `(p, q)` when `f` carries `F_pA_{p+q}` onto `G_pB_{p+q}`. -/
theorem associatedGradedMap_surjective (R : Type*) [Ring R] (A B : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module R (B n)] (F : Filtration R A) (G : Filtration R B) (f : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n)) (p q : ℤ)
    (h : G.piece p (p + q) ≤ (F.piece p (p + q)).map (f (p + q))) :
    Function.Surjective (F.associatedGradedMap G f hf (p, q)) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, hx, hxz⟩ := h z.2
  refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
  rw [associatedGradedMap_mk]
  exact congrArg _ (Subtype.ext hxz)

/-- `E⁰` is additive in the map. -/
theorem associatedGradedMap_add (R : Type*) [Ring R] (A B : ℤ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, Module R (B n)] (F : Filtration R A) (G : Filtration R B) (f g : ∀ n, A n →ₗ[R] B n)
    (hf : ∀ p n, F.piece p n ≤ (G.piece p n).comap (f n))
    (hg : ∀ p n, F.piece p n ≤ (G.piece p n).comap (g n)) (pq : ℤ × ℤ) :
    F.associatedGradedMap G (fun n => f n + g n)
        (fun p n _ hx => Submodule.add_mem _ (hf p n hx) (hg p n hx)) pq =
      F.associatedGradedMap G f hf pq + F.associatedGradedMap G g hg pq := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

end General

section Polynomial

/-- A nonnegatively graded module, the source's case: `A_n = ℤⁿ` for `n ≥ 0` and `A_n = 0` for
`n < 0`. One may read it as the polynomials in `x`, `y` that are multiples of `y`, graded by total
degree: coordinate `i` of `A_n` is the coefficient of `x^{n-1-i} y^{i+1}`. -/
abbrev YPoly : ℤ → Type := fun n => Fin n.toNat → ℤ

/-- The filtration by the degree in `y`: `F_pA_n` holds the elements whose coordinates `i ≥ p`
vanish, the polynomials of `y`-degree at most `p`. -/
def yFiltration : Filtration ℤ YPoly where
  piece p n :=
    { carrier := {v | ∀ i : Fin n.toNat, p ≤ (i : ℤ) → v i = 0}
      add_mem' := fun {v w} hv hw i hi => by rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv i hi => by rw [Pi.smul_apply, hv i hi, smul_zero] }
  mono p q h n := fun _ hv i hi => hv i (h.trans hi)

/-- The Euler operator `y ∂/∂y`: it multiplies coordinate `i`, the coefficient of a monomial of
`y`-degree `i + 1`, by `i + 1`. -/
def eulerY (n : ℤ) : YPoly n →ₗ[ℤ] YPoly n where
  toFun v i := ((i : ℤ) + 1) * v i
  map_add' v w := funext fun i => mul_add _ _ _
  map_smul' c v := funext fun i => by simp [mul_left_comm]

/-- The operator `x ∂/∂y`: coordinate `i` of the value is `i + 2` times coordinate `i + 1`. -/
def xDy (n : ℤ) : YPoly n →ₗ[ℤ] YPoly n where
  toFun v i := if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * v ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' v w := funext fun i => by
    show (if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * (v + w) ⟨(i : ℕ) + 1, h⟩ else 0) =
      (if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * v ⟨(i : ℕ) + 1, h⟩ else 0) +
        (if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * w ⟨(i : ℕ) + 1, h⟩ else 0)
    by_cases h : (i : ℕ) + 1 < n.toNat
    · rw [dif_pos h, dif_pos h, dif_pos h, Pi.add_apply, mul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' c v := funext fun i => by
    show (if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * (c • v) ⟨(i : ℕ) + 1, h⟩ else 0) =
      c * (if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * v ⟨(i : ℕ) + 1, h⟩ else 0)
    by_cases h : (i : ℕ) + 1 < n.toNat
    · rw [dif_pos h, dif_pos h, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · rw [dif_neg h, dif_neg h, mul_zero]

/-- The Euler operator `y ∂/∂y` preserves the `y`-degree, so it is a map of filtered modules. -/
theorem eulerY_le (p n : ℤ) : yFiltration.piece p n ≤ (yFiltration.piece p n).comap (eulerY n) :=
  fun v hv i hi => by
    show ((i : ℤ) + 1) * v i = 0
    rw [hv i hi, mul_zero]

/-- The operator `x ∂/∂y` lowers the `y`-degree by one: it carries `F_p` into `F_{p-1}`. -/
theorem xDy_le_pred (p n : ℤ) :
    yFiltration.piece p n ≤ (yFiltration.piece (p - 1) n).comap (xDy n) :=
  fun v hv i hi => by
    show (if h : (i : ℕ) + 1 < n.toNat then ((i : ℤ) + 2) * v ⟨(i : ℕ) + 1, h⟩ else 0) = 0
    by_cases h : (i : ℕ) + 1 < n.toNat
    · rw [dif_pos h, hv ⟨(i : ℕ) + 1, h⟩ (by push_cast; omega), mul_zero]
    · rw [dif_neg h]

/-- The operator `x ∂/∂y` is a map of filtered modules. -/
theorem xDy_le (p n : ℤ) : yFiltration.piece p n ≤ (yFiltration.piece p n).comap (xDy n) :=
  fun _ hv => yFiltration.mono (by omega : p - 1 ≤ p) n (xDy_le_pred p n hv)

/-- The associated graded of the example is concentrated in the quadrant `p ≥ 1`, `q ≥ 0`:
`E⁰_{p,q} = 0` for `p < 1` or `q < 0`. In particular it vanishes in total degree `p + q ≤ 0`,
where `A_{p+q} = 0`. -/
theorem associatedGraded_yFiltration_subsingleton {p q : ℤ} (h : p < 1 ∨ q < 0) :
    Subsingleton (yFiltration.associatedGraded (p, q)) := by
  refine Sanity.associatedGraded_subsingleton_of_eq yFiltration p q
    (le_antisymm (yFiltration.mono (by omega) _) fun v hv i hi => ?_)
  have hi' := i.2
  exact hv i (by omega)

/-- The associated graded of the example, computed in the source's regime: for `p ≥ 1` and
`q ≥ 0` the piece `E⁰_{p,q}` is `ℤ`, the class of an element being its coordinate `p - 1`, the
coefficient of the monomial `x^q y^p` of `y`-degree `p` and total degree `p + q`. -/
theorem associatedGraded_yFiltration_equiv {p q : ℤ} (hp : 1 ≤ p) (hq : 0 ≤ q) :
    Nonempty (yFiltration.associatedGraded (p, q) ≃ₗ[ℤ] ℤ) := by
  have hlt : (p - 1).toNat < (p + q).toNat := by omega
  have hk : LinearMap.ker ((LinearMap.proj (⟨(p - 1).toNat, hlt⟩ : Fin (p + q).toNat) :
        YPoly (p + q) →ₗ[ℤ] ℤ).comp (yFiltration.piece p (p + q)).subtype) =
      (yFiltration.piece (p - 1) (p + q)).comap (yFiltration.piece p (p + q)).subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    constructor
    · intro hx i hi
      by_cases hip : p ≤ (i : ℤ)
      · exact x.2 i hip
      · have hi' : i = ⟨(p - 1).toNat, hlt⟩ := Fin.ext (by simp only; omega)
        rw [hi']
        exact hx
    · intro hx
      exact hx ⟨(p - 1).toNat, hlt⟩ (by simp only; omega)
  refine ⟨LinearEquiv.ofBijective (Submodule.liftQ _ _ hk.ge)
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hk.le), fun k => ?_⟩⟩
  refine ⟨Submodule.Quotient.mk ⟨fun i => if (i : ℕ) = (p - 1).toNat then k else 0,
    fun i hi => if_neg (by omega)⟩, ?_⟩
  exact if_pos rfl

/-- A map that is not the identity, computed: the Euler operator `y ∂/∂y` preserves the filtration
by `y`-degree, and `E⁰(y ∂/∂y)` is multiplication by `p` on `E⁰_{p,q}`, for every bidegree. The
first index of the bidegree is the filtration degree. -/
theorem associatedGradedMap_eulerY (p q : ℤ) :
    yFiltration.associatedGradedMap yFiltration eulerY eulerY_le (p, q) = p • LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [associatedGradedMap_mk, LinearMap.smul_apply, LinearMap.id_apply,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap]
  intro i hi
  show ((i : ℤ) + 1) * (x : YPoly (p + q)) i - p * (x : YPoly (p + q)) i = 0
  by_cases h : p ≤ (i : ℤ)
  · rw [x.2 i h, mul_zero, mul_zero, sub_zero]
  · rw [show ((i : ℤ) + 1) = p by omega, sub_self]

/-- The monomial `x y²` of degree `3`: coordinate `1` of `A_3`. -/
def xy2 : YPoly (2 + 1) := fun i => if (i : ℕ) = 1 then 1 else 0

/-- The monomial `x y²` has `y`-degree at most `2`. -/
theorem xy2_mem : xy2 ∈ yFiltration.piece 2 (2 + 1) := fun i hi => by
  have h3 : (i : ℕ) < 3 := i.2
  exact if_neg (by omega)

/-- The class of `x y²` in `E⁰_{2,1}` is not zero: `x y²` has `y`-degree exactly `2`. -/
theorem mk_xy2_ne_zero :
    (Submodule.Quotient.mk ⟨xy2, xy2_mem⟩ : yFiltration.associatedGraded (2, 1)) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  intro h
  have h1 : (1 : ℤ) = 0 := h (⟨1, by decide⟩ : Fin ((2 : ℤ) + 1).toNat) (by norm_num)
  exact one_ne_zero h1

/-- `E⁰(y ∂/∂y)` is neither the identity nor zero in bidegree `(2, 1)`: it doubles the nonzero
class of `x y²`. -/
theorem associatedGradedMap_eulerY_two_one :
    yFiltration.associatedGradedMap yFiltration eulerY eulerY_le (2, 1)
        (Submodule.Quotient.mk ⟨xy2, xy2_mem⟩) ≠ Submodule.Quotient.mk ⟨xy2, xy2_mem⟩ ∧
      yFiltration.associatedGradedMap yFiltration eulerY eulerY_le (2, 1) ≠ 0 := by
  have hmk : (Submodule.Quotient.mk ⟨(2 : ℤ) • xy2, Submodule.smul_mem _ _ xy2_mem⟩ :
      yFiltration.associatedGraded (2, 1)) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    intro h
    have h1 : (2 : ℤ) * 1 = 0 :=
      h (⟨1, by decide⟩ : Fin ((2 : ℤ) + 1).toNat) (by norm_num)
    norm_num at h1
  have hval : yFiltration.associatedGradedMap yFiltration eulerY eulerY_le (2, 1)
      (Submodule.Quotient.mk ⟨xy2, xy2_mem⟩) =
      Submodule.Quotient.mk ⟨(2 : ℤ) • xy2, Submodule.smul_mem _ _ xy2_mem⟩ := by
    rw [associatedGradedMap_eulerY]
    rfl
  refine ⟨fun h => ?_, fun h => hmk ?_⟩
  · rw [hval, Submodule.Quotient.eq, Submodule.mem_comap] at h
    have h1 : (2 : ℤ) * 1 - 1 = 0 :=
      h (⟨1, by decide⟩ : Fin ((2 : ℤ) + 1).toNat) (by norm_num)
    norm_num at h1
  · rw [← hval, h, LinearMap.zero_apply]

/-- A map that lowers the filtration dies in `E⁰`: `x ∂/∂y` is not zero, it lowers the `y`-degree,
and `E⁰(x ∂/∂y) = 0` in every bidegree. -/
theorem associatedGradedMap_xDy :
    xDy (2 + 1) xy2 ≠ 0 ∧
      ∀ pq : ℤ × ℤ, yFiltration.associatedGradedMap yFiltration xDy xDy_le pq = 0 := by
  refine ⟨fun h => ?_, fun pq => ?_⟩
  · have h0 := congrFun h (⟨0, by decide⟩ : Fin ((2 : ℤ) + 1).toNat)
    have h1 : xDy (2 + 1) xy2 ⟨0, by decide⟩ = 2 := by
      show (if h : (0 : ℕ) + 1 < ((2 : ℤ) + 1).toNat then (((0 : ℕ) : ℤ) + 2) * xy2 ⟨0 + 1, h⟩
        else 0) = 2
      rw [dif_pos (by decide)]
      simp [xy2]
    rw [h1] at h0
    exact two_ne_zero h0
  · obtain ⟨p, q⟩ := pq
    exact (associatedGradedMap_eq_zero_iff ℤ YPoly YPoly yFiltration yFiltration xDy xDy_le p q).2
      (xDy_le_pred p (p + q))

end Polynomial

section Homology

open CategoryTheory ChainComplex.Filtration.Sanity ChainComplex.Filtration.HomologySanity
  FilteredHomologyExample GradedModule.Filtration.Sanity

universe v u

variable {R : Type u} [Ring R] {C D : ChainComplex (ModuleCat.{v} R) ℤ} (F : C.Filtration)
  (G : D.Filtration) (φ : C ⟶ D)

/-- The source's second example, for maps: a chain map `φ` that carries `F_pC` into `G_pD` for
every `p` induces a map of filtered graded modules `H_*(C) → H_*(D)`, for the filtrations of the
homology by the images of the `H_*(F_p)`. -/
theorem homologyMap_le (hφ : ∀ p n, ∀ x ∈ F.piece p n, (φ.f n).hom x ∈ G.piece p n) (p n : ℤ) :
    F.homologyFiltration.piece p n ≤
      (G.homologyFiltration.piece p n).comap (HomologicalComplex.homologyMap φ n).hom :=
  fun x hx => map_homologyFiltration_le F G φ hφ p n ⟨x, hx, rfl⟩

/-- `E⁰H_*(φ)` for a map of filtered chain complexes: the class in `E⁰_{p,q}H_*(C)` of
`x ∈ F_pH_{p+q}(C)` goes to the class of `H_{p+q}(φ) x` in `E⁰_{p,q}H_*(D)`. -/
theorem associatedGradedMap_homologyMap_mk
    (hφ : ∀ p n, ∀ x ∈ F.piece p n, (φ.f n).hom x ∈ G.piece p n) (p q : ℤ)
    (x : F.homologyFiltration.piece p (p + q)) :
    F.homologyFiltration.associatedGradedMap G.homologyFiltration
        (fun n => (HomologicalComplex.homologyMap φ n).hom) (homologyMap_le F G φ hφ) (p, q)
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(HomologicalComplex.homologyMap φ (p + q)).hom x,
        homologyMap_le F G φ hφ p (p + q) x.2⟩ :=
  rfl

/-- Every chain map respects the filtrations by degree. -/
theorem byDegree_map_mem (p n : ℤ) :
    ∀ x ∈ (byDegree C).piece p n, (φ.f n).hom x ∈ (byDegree D).piece p n := by
  intro x hx
  by_cases h : n ≤ p
  · rw [byDegree_piece_of_le D h]
    exact Submodule.mem_top
  · rw [byDegree_piece_of_lt C (by omega), Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

/-- For the filtrations by degree, where `E⁰_{p,0}H_* = H_p`, the map `E⁰H_*(φ)` in bidegree
`(p, 0)` is `H_p(φ)`. -/
theorem byDegree_associatedGradedMap_homologyMap (p : ℤ)
    (y : (byDegree C).homologyFiltration.associatedGraded (p, 0)) :
    associatedGradedEquivOfTopBot (byDegree D).homologyFiltration p 0
        (byDegree_homologyFiltration_of_le D (by omega))
        (byDegree_homologyFiltration_of_lt D (by omega))
        ((byDegree C).homologyFiltration.associatedGradedMap (byDegree D).homologyFiltration
          (fun n => (HomologicalComplex.homologyMap φ n).hom)
          (homologyMap_le _ _ φ (byDegree_map_mem φ)) (p, 0) y) =
      (HomologicalComplex.homologyMap φ (p + 0)).hom
        (associatedGradedEquivOfTopBot (byDegree C).homologyFiltration p 0
          (byDegree_homologyFiltration_of_le C (by omega))
          (byDegree_homologyFiltration_of_lt C (by omega)) y) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

/-- Doubling, `x ↦ x + x`, on the cellular chains of `X = ℝP² ∨ S¹` respects the filtration by
`∅ ⊆ ℝP¹ ⊆ X`. -/
theorem wedge_double_mem (p n : ℤ) :
    ∀ x ∈ filt.piece p n, ((𝟙 chains + 𝟙 chains : chains ⟶ chains).f n).hom x ∈ filt.piece p n :=
  fun _ hx => Submodule.add_mem _ hx hx

/-- In `H_1(ℝP² ∨ S¹)` the classes that come from `ℝP¹` are killed by `2`: a cycle `k a` of `ℝP¹`
has `2 k a = d(k e)`. -/
theorem wedge_add_self_eq_zero (x : chains.homology 1)
    (hx : x ∈ filt.homologyFiltration.piece 0 1) : x + x = 0 := by
  obtain ⟨z, hz, rfl⟩ := (mem_homologyFiltration_iff filt 0 1 x).1 hx
  rw [filt_piece_zero] at hz
  let kE : ModuleCat.of ℤ ℤ ⟶ chains.X 2 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℤ _ (coord 1 idxA ((chains.iCycles 1).hom z) • chainE))
  let kk : ModuleCat.of ℤ ℤ ⟶ chains.X 1 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℤ _ ((chains.iCycles 1).hom z + (chains.iCycles 1).hom z))
  have hkk : kk ≫ chains.d 1 0 = 0 := by rw [d_one_zero, Limits.comp_zero]
  have hbd : kk = kE ≫ chains.d 2 1 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring (ext_coord fun t => ?_))
    show coord 1 t ((1 : ℤ) • ((chains.iCycles 1).hom z + (chains.iCycles 1).hom z)) =
      coord 1 t ((chains.d 2 1).hom
        ((1 : ℤ) • coord 1 idxA ((chains.iCycles 1).hom z) • chainE))
    rw [coord_d_two_one, one_smul, one_smul, map_add]
    have hc : (Finset.univ : Finset (Fin (cellCount 2))).card = 1 := rfl
    have hsum : ∑ j, coord 2 j (coord 1 idxA ((chains.iCycles 1).hom z) • chainE) =
        coord 1 idxA ((chains.iCycles 1).hom z) := by
      show ∑ _j : Fin (cellCount 2), coord 1 idxA ((chains.iCycles 1).hom z) * 1 = _
      rw [Finset.sum_const, hc, one_smul, mul_one]
    rw [hsum]
    by_cases ht : (t : ℕ) = 0
    · rw [show coeff 1 t = 2 from if_pos ⟨rfl, ht⟩, show t = idxA from Fin.ext ht]
      ring
    · rw [show coeff 1 t = 0 from if_neg fun h => ht h.2, zero_mul,
        hz t (fun h => h.elim (by omega) fun h' => ht h'.2), add_zero]
  have hzero : chains.liftCycles kk 0 (by simp) hkk ≫ chains.homologyπ 1 = 0 :=
    chains.liftCycles_homologyπ_eq_zero_of_boundary _ 0 (by simp) kE hbd
  have hz2 : (chains.liftCycles kk 0 (by simp) hkk).hom 1 = z + z := by
    apply (ModuleCat.mono_iff_injective (chains.iCycles 1)).1 inferInstance
    rw [map_add]
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ))
      (chains.liftCycles_i kk 0 (by simp) hkk)).trans (one_smul ℤ _)
  rw [← map_add, ← hz2]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ)) hzero

/-- The homology example with numbers: for `X = ℝP² ∨ S¹` filtered by `∅ ⊆ ℝP¹ ⊆ X`, doubling on
chains induces the zero map on `E⁰_{0,1}H_*(X)`, the image `ℤ/2` of `H_1(ℝP¹)`, although that
piece is not zero; so `E⁰` of doubling is not `E⁰` of the identity. -/
theorem wedge_associatedGradedMap_double :
    Nontrivial (filt.homologyFiltration.associatedGraded (0, 1)) ∧
      filt.homologyFiltration.associatedGradedMap filt.homologyFiltration
        (fun n => (HomologicalComplex.homologyMap (𝟙 chains + 𝟙 chains) n).hom)
        (homologyMap_le filt filt _ wedge_double_mem) (0, 1) = 0 := by
  refine ⟨wedge_homologyFiltration_associatedGraded.1, ?_⟩
  refine (associatedGradedMap_eq_zero_iff ℤ _ _ _ _ _ _ 0 1).2 fun x hx => ?_
  have h0 : filt.homologyFiltration.piece (0 - 1) (0 + 1) = ⊥ := wedge_homologyFiltration_one.1
  rw [Submodule.mem_comap, h0, Submodule.mem_bot]
  have hd : (HomologicalComplex.homologyMap (𝟙 chains + 𝟙 chains) (0 + 1)).hom x = x + x := by
    rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id]
    rfl
  rw [hd]
  exact wedge_add_self_eq_zero x hx

end Homology

section Signs

/-- No sign enters `E⁰f`, in a bidegree with both indices odd. Take `ℤ` in every degree, filtered
by `F_pA_n = A_n` for `n ≤ 2p` and `0` otherwise (the filtration of `ℤ[t] ⊗ Λ[s]`, `t` in degree
`2` and `s` in degree `1`, by word length), so that `E⁰_{1,1} = F_1A_2 / F_0A_2 = ℤ`, spanned by
the class of `t`. There `E⁰` of multiplication by `3` is multiplication by `3`, and not by `-3`. -/
theorem associatedGradedMap_three_smul_one_one :
    let D : Filtration ℤ (fun _ : ℤ => ℤ) := ⟨fun p n => if n ≤ 2 * p then ⊤ else ⊥,
      fun p q h n => by
        dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega⟩
    D.associatedGradedMap D (fun _ => (3 : ℤ) • LinearMap.id) (fun p n _ hx => by
        rw [Submodule.mem_comap, LinearMap.smul_apply]; exact (D.piece p n).smul_mem 3 hx) (1, 1) =
      (3 : ℤ) • LinearMap.id ∧
    D.associatedGradedMap D (fun _ => (3 : ℤ) • LinearMap.id) (fun p n _ hx => by
        rw [Submodule.mem_comap, LinearMap.smul_apply]; exact (D.piece p n).smul_mem 3 hx) (1, 1) ≠
      (-3 : ℤ) • LinearMap.id := by
  intro D
  have key : D.associatedGradedMap D (fun _ => (3 : ℤ) • LinearMap.id) (fun p n _ hx => by
      rw [Submodule.mem_comap, LinearMap.smul_apply]; exact (D.piece p n).smul_mem 3 hx) (1, 1) =
      (3 : ℤ) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H z => rfl
  refine ⟨key, fun h => ?_⟩
  rw [key] at h
  have h1 : (1 : ℤ) ∈ D.piece 1 (1 + 1) := by simp [D]
  have h2 := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨1, h1⟩)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at h2
  have h6 : (3 : ℤ) • (1 : ℤ) - (-3 : ℤ) • (1 : ℤ) ∈ D.piece (1 - 1) (1 + 1) := h2
  have hbot : D.piece (1 - 1) (1 + 1) = ⊥ := by simp [D]
  rw [hbot, Submodule.mem_bot] at h6
  norm_num at h6

/-- No sign enters `E⁰f`, in a bidegree of odd total degree: for the same filtration,
`E⁰_{1,0} = F_1A_1 / F_0A_1 = ℤ`, spanned by the class of `s`, and there `E⁰` of multiplication
by `3` is multiplication by `3`, and not by `-3`. -/
theorem associatedGradedMap_three_smul_one_zero :
    let D : Filtration ℤ (fun _ : ℤ => ℤ) := ⟨fun p n => if n ≤ 2 * p then ⊤ else ⊥,
      fun p q h n => by
        dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega⟩
    D.associatedGradedMap D (fun _ => (3 : ℤ) • LinearMap.id) (fun p n _ hx => by
        rw [Submodule.mem_comap, LinearMap.smul_apply]; exact (D.piece p n).smul_mem 3 hx) (1, 0) =
      (3 : ℤ) • LinearMap.id ∧
    D.associatedGradedMap D (fun _ => (3 : ℤ) • LinearMap.id) (fun p n _ hx => by
        rw [Submodule.mem_comap, LinearMap.smul_apply]; exact (D.piece p n).smul_mem 3 hx) (1, 0) ≠
      (-3 : ℤ) • LinearMap.id := by
  intro D
  have key : D.associatedGradedMap D (fun _ => (3 : ℤ) • LinearMap.id) (fun p n _ hx => by
      rw [Submodule.mem_comap, LinearMap.smul_apply]; exact (D.piece p n).smul_mem 3 hx) (1, 0) =
      (3 : ℤ) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | H z => rfl
  refine ⟨key, fun h => ?_⟩
  rw [key] at h
  have h1 : (1 : ℤ) ∈ D.piece 1 (1 + 0) := by simp [D]
  have h2 := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨1, h1⟩)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at h2
  have h6 : (3 : ℤ) • (1 : ℤ) - (-3 : ℤ) • (1 : ℤ) ∈ D.piece (1 - 1) (1 + 0) := h2
  have hbot : D.piece (1 - 1) (1 + 0) = ⊥ := by simp [D]
  rw [hbot, Submodule.mem_bot] at h6
  norm_num at h6

end Signs

end GradedModule.Filtration.AssociatedGradedMapSanity
