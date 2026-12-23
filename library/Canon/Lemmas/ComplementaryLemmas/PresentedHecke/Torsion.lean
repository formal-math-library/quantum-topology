import Canon.GroupTheory.Coxeter.Examples
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.CharacterCoefficients
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.TripleCharacter

/-!
# Torsion

For a realization of a Coxeter system without finite bonds and two colours `s` and `t` such that the
root of `t` is invariant under `s`, for example the affine Weyl group of `GL₂` over a field of
characteristic two, the Bott–Samelson object of `sts` is indecomposable. Its character is not the
Kazhdan–Lusztig basis element, since the coefficient of `s` has the constant term one.

## Main results

* `ComplementaryLemmas.GraphModel.isIndecomposableSummand_triple`
* `ComplementaryLemmas.GraphModel.hasTorsion`
* `ComplementaryLemmas.GraphModel.exists_hasTorsion`
-/

noncomputable section

universe u

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization LaurentPolynomial Idempotents

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word
open SoergelCalculus BruhatWords

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k]
  [AddCommGroup h] [Module k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}
  (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0) {s t : B} (hst : s ≠ t)
  (h0 : P.root t (P.coroot s) = 0) {X : GraphCategory P cs} (hX : X.word = [s, t, s])

include hd hM hst h0 hX

/-- If the root of `t` is invariant under `s`, the endomorphisms of `sts` of degree zero are the
combinations of the identity and of a morphism of square zero, and only multiples of the latter
factor through shorter words. -/
theorem exists_sq_eq_zero : ∃ ψ : X ⟶ X, ψ ≫ ψ = 0 ∧
    homogeneous X X 0 ≤ Submodule.span k {𝟙 X, ψ} ∧
      ∀ (Z : GraphCategory P cs) (d : ℤ), Z.word.length < 3 → ∀ i ∈ homogeneous X Z d,
        ∀ p ∈ homogeneous Z X (-d), i ≫ p ∈ Submodule.span k {ψ} := by
  obtain ⟨a, ha⟩ : ∃ a : X ⟶ (generators P cs).obj s, IsClass a 0 (word (closing P s t)) :=
    ⟨_, IsClass.of_mem (by rw [hX]; exact word_mem (isGraph_closing s t))⟩
  obtain ⟨b, hb⟩ : ∃ b : (generators P cs).obj s ⟶ X, IsClass b 0 (word (opening P s t)) :=
    ⟨_, IsClass.of_mem (by rw [hX]; exact word_mem (isGraph_opening s t))⟩
  have h₁ : b ≫ a = 0 := opening_closing hd h0 rfl ha hb
  refine ⟨a ≫ b, ?_, homogeneous_triple hd hM hst hX ha hb,
    fun Z d hZ i hi p hp => factor_mem_span hd hM hst hX ha hb hZ hi hp⟩
  rw [Category.assoc, reassoc_of% h₁, Limits.zero_comp, Limits.comp_zero]

omit hd hM hst h0 hX in
/-- An idempotent that differs from a scalar by a morphism of square zero is zero or the
identity. -/
theorem eq_zero_or_eq_id_of_sq_eq_zero (hX : 𝟙 X ≠ 0) {ν : X ⟶ X} (hν : ν ≫ ν = 0) {c : k}
    (h : (c • 𝟙 X + ν) ≫ (c • 𝟙 X + ν) = c • 𝟙 X + ν) :
    c • 𝟙 X + ν = 0 ∨ c • 𝟙 X + ν = 𝟙 X := by
  have h₁ : (c * c - c) • 𝟙 X + (2 * c - 1) • ν = 0 := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, hν, add_zero] at h
    rw [← sub_eq_zero] at h
    rw [← h]
    module
  have h₂ : (c * c - c) • ν = 0 := by
    have := congrArg (ν ≫ ·) h₁
    simpa [hν] using this
  have h₃ : (c * c - c) * (c * c - c) = 0 := by
    have := congrArg ((c * c - c) • ·) h₁
    simp only [smul_add, smul_smul, smul_zero] at this
    rw [mul_comm _ (2 * c - 1), mul_smul (2 * c - 1), h₂, smul_zero, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_right hX
  have h₄ : c * c = c := sub_eq_zero.1 (mul_self_eq_zero.1 h₃)
  rw [h₄, sub_self, zero_smul, zero_add] at h₁
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h₄ with rfl | rfl
  · left
    simpa using h₁
  · right
    have : (2 * 1 - 1 : k) = 1 := by ring
    rw [this, one_smul] at h₁
    rw [h₁, one_smul, add_zero]

/-- The only idempotents of degree zero of `sts` are zero and the identity. -/
theorem eq_zero_or_eq_id {φ : X ⟶ X} (hφ : φ ∈ homogeneous X X 0) (h : φ ≫ φ = φ) :
    φ = 0 ∨ φ = 𝟙 X := by
  obtain ⟨ψ, h₁, h₂, -⟩ := exists_sq_eq_zero hd hM hst h0 hX
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (h₂ hφ)
  exact eq_zero_or_eq_id_of_sq_eq_zero (id_ne_zero hd X)
    (by rw [Linear.smul_comp, Linear.comp_smul, h₁, smul_zero, smul_zero]) h

/-- The identity of `sts` does not factor through a shorter word. -/
theorem comp_ne_id {Z : GraphCategory P cs} (hZ : Z.word.length < 3) {d : ℤ} {i : X ⟶ Z}
    (hi : i ∈ homogeneous X Z d) {p : Z ⟶ X} (hp : p ∈ homogeneous Z X (-d)) : i ≫ p ≠ 𝟙 X := by
  intro h
  obtain ⟨ψ, h₁, -, h₂⟩ := exists_sq_eq_zero hd hM hst h0 hX
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h₂ Z d hZ i hi p hp)
  refine id_ne_zero hd X ?_
  rw [← Category.comp_id (𝟙 X), ← h, ← hc, Linear.smul_comp, Linear.comp_smul, h₁, smul_zero,
    smul_zero]

omit hX in
/-- The Bott–Samelson object of `sts` is the indecomposable object of `sts`. -/
theorem isIndecomposableSummand_triple :
    (GraphCategory.model P cs hd).IsIndecomposableSummand (GraphCategory.grading P cs hd)
      (cs.wordProd [s, t, s]) ((toKaroubi _).obj
        (⟨(GraphCategory.model P cs hd).word [s, t, s], 0⟩ :
          (GraphCategory.grading P cs hd).Shifted)) := by
  let X : GraphCategory P cs := (generators P cs).wordObj [s, t, s]
  refine ⟨⟨fun hz => ?_, fun e he => ?_⟩, fun ω hω h1 => ?_, fun ω d hω => ⟨fun r => ?_⟩⟩
  · exact id_ne_zero hd X (congrArg (fun f => f.f.1) (hz.eq_of_src (𝟙 _) 0))
  · have h₁ : (e.f.1 : X ⟶ X) ∈ homogeneous X X 0 := by
      have h₂ : (e.f.1 : X ⟶ X) ∈ homogeneous X X (0 - 0) := e.f.2
      rwa [sub_self] at h₂
    rcases eq_zero_or_eq_id hd hM hst h0 (X := X) rfl h₁ (congrArg (fun f => f.f.1) he) with h | h
    · exact Or.inl (Karoubi.hom_ext _ _ (Subtype.ext h))
    · exact Or.inr (Karoubi.hom_ext _ _ (Subtype.ext h))
  · obtain rfl := eq_triple_of_isReduced cs (hM s t hst) hω h1.symm
    exact ⟨Retract.refl _⟩
  · let Z : GraphCategory P cs := (generators P cs).wordObj ω
    have hZ : Z.word.length < 3 := by
      rw [(isReduced_triple cs (hM s t hst)).eq] at hω
      rwa [wordObj_word]
    have h₁ : (r.i.f.1 : X ⟶ Z) ∈ homogeneous X Z (d - 0) := r.i.f.2
    have h₂ : (r.r.f.1 : Z ⟶ X) ∈ homogeneous Z X (0 - d) := r.r.f.2
    rw [sub_zero] at h₁
    rw [zero_sub] at h₂
    exact comp_ne_id hd hM hst h0 (X := X) rfl hZ h₁ h₂ (congrArg (fun f => f.f.1) r.retract)

omit hX in
/-- The characteristic occurs as torsion: the character of the object of `sts` is not the
Kazhdan–Lusztig basis element. -/
theorem hasTorsion (hb : P.IsBalanced) : DiagrammaticHeckeModel.HasTorsion P cs hb hd := by
  refine ⟨_, _, ⟨_, isIndecomposableSummand_triple hd hM hst h0, rfl⟩, fun h => ?_⟩
  have h₁ := congrArg (fun a => ((cs.standardBasis _).repr a (cs.simple s)).coeff 0) h
  have h₂ := isReduced_triple cs (hM s t hst)
  have h₃ : cs.simple s ≠ cs.wordProd [s, t, s] := fun e => by
    have := h₂.eq
    rw [← e, cs.length_simple] at this
    simp at this
  have h₄ := (cs.exists_isReduced (cs.simple s)).choose_spec
  have h₅ : ((generators P cs).wordObj (cs.exists_isReduced (cs.simple s)).choose).word = [s] :=
    (wordObj_word _).trans (eq_singleton_of_wordProd_eq cs h₄.1 h₄.2.symm)
  have h₆ := coeff_gradedRank_triple hd hM hst (X := (generators P cs).wordObj [s, t, s]) rfl h₅
  refine one_ne_zero (α := ℤ) (h₆.symm.trans ?_)
  refine (congrArg (fun a => a.coeff 0) (repr_diagrammaticCharacter
    (GraphCategory.grading P cs hd) h₂ (cs.simple s))).symm.trans ?_
  exact h₁.trans (coeff_repr_klBasis cs _ h₃)

omit hd hM hst h0 hX in
/-- The affine Weyl group of `GL₂` acts on the lattice of rank two through its finite quotient. Over
a field of characteristic two this realization has torsion. -/
theorem exists_hasTorsion (k : Type u) [Field k] [CharP k 2] :
    ∃ (P : CoxeterMatrix.infiniteDihedral.Realization k (Fin 2 → k)) (hb : P.IsBalanced)
      (hd : P.IsDemazureSurjective), P.coroot = ![![1, -1], ![-1, 1]] ∧
        (∀ v, P.root 0 v = v 0 - v 1 ∧ P.root 1 v = v 1 - v 0) ∧
          DiagrammaticHeckeModel.HasTorsion P CoxeterMatrix.infiniteDihedral.toCoxeterSystem
            hb hd := by
  have hM (s t : Fin 2) (hst : s ≠ t) : CoxeterMatrix.infiniteDihedral s t = 0 := if_neg hst
  let x (i : Fin 2) : Dual k (Fin 2 → k) := LinearMap.proj i
  let r : Fin 2 → Dual k (Fin 2 → k) := ![x 0 - x 1, x 1 - x 0]
  let c : Fin 2 → Fin 2 → k := ![![1, -1], ![-1, 1]]
  have hrc (s : Fin 2) : r s (c s) = 2 := by fin_cases s <;> simp [r, c, x] <;> norm_num
  let P : CoxeterMatrix.infiniteDihedral.Realization k (Fin 2 → k) :=
    { coroot := c
      root := r
      root_coroot := hrc
      isLiftable := fun s t => by
        by_cases h : s = t
        · subst h
          rw [CoxeterMatrix.diagonal, pow_one]
          exact LinearMap.ext (Module.involutive_preReflection (hrc s))
        · rw [hM s t h, pow_zero]
      twoColorQuantum_eq_zero := fun s t h h' => (h' (hM s t h)).elim }
  have hd : P.IsDemazureSurjective := fun s => by
    constructor
    · intro a
      fin_cases s
      · exact ⟨![a, 0], by simp [P, r, x]⟩
      · exact ⟨![0, a], by simp [P, r, x]⟩
    · intro a
      fin_cases s
      · exact ⟨a • x 0, by simp [P, c, x, Dual.eval]⟩
      · exact ⟨a • x 1, by simp [P, c, x, Dual.eval]⟩
  refine ⟨P, fun s t h h' => (h' (hM s t h)).elim, hd, rfl, fun v => ⟨rfl, rfl⟩,
    hasTorsion hd hM (s := 0) (t := 1) (by decide) ?_ _⟩
  change (-1 : k) - 1 = 0
  rw [← neg_add', one_add_one_eq_two, CharTwo.two_eq_zero, neg_zero]

end ComplementaryLemmas.GraphModel
