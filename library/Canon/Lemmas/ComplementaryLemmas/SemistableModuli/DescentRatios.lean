/-
Line bundles on a quotient from ratios on the charts.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Ample
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartGenerators

/-!
# Line bundles on a quotient from ratios on the charts

Let a stack be covered by finitely many charts modulo an affine group with a normalised integral.
Functions on the charts that change as the ratios of sections of a line bundle do are the ratios of
sections of a line bundle on the quotient.

## Main definitions

* `ComplementaryLemmas.SemistableModuli.IsRatio`: functions that change as ratios do.

## Main results

* `ComplementaryLemmas.SemistableModuli.IsRatio.exists_isInvertible`: the line bundle.
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TopologicalSpace AlgebraicGeometry StatementNotions
open scoped TensorProduct
open AlgebraicGeometry.Scheme.Modules hiding pullback
open AlgebraicGeometry.QuotientCharts.Quotient

namespace ComplementaryLemmas.SemistableModuli

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient)

variable (A) in
/-- The functions on the charts change as the ratios of sections of a line bundle do. -/
structure IsRatio (t : ∀ i, ι → A.B i) : Prop where
  self (i : ι) : t i i = 1
  mul {R : Type u} [CommRing R] [Algebra k R] {z : Y}
    (e : π.obj z ≅ (Spec (.of R)).asOver (Spec (.of k))) {i j : ι} {f : z ⟶ A.obj i}
    {f' : z ⟶ A.obj j} {b : A.B i →ₐ[k] R} {b' : A.B j →ₐ[k] R} (hf : A.LiesOver e f b)
    (hf' : A.LiesOver e f' b') (l : ι) : b (t i l) = b (t i j) * b' (t j l)

variable {t : ∀ i, ι → A.B i}

/-- They are invariant under the group. -/
theorem IsRatio.mem_invariants (ht : IsRatio A t) (hA : A.IsAtlas) (i j : ι) :
    t i j ∈ A.invariants i := by
  obtain ⟨z, e, f, f', hf, hf'⟩ := hA.exists_hom_translate (i := i)
    (Algebra.TensorProduct.includeLeft : A.B i →ₐ[k] A.B i ⊗[k] H)
    Algebra.TensorProduct.includeRight
  have h := ht.mul e hf hf' j
  rw [ht.self, map_one, one_mul] at h
  exact (h.trans (DFunLike.congr_fun
    ((A.isAlgebraCoaction i).translate_includeLeft (AlgHom.id k _)) _)).symm

/-- The function on the quotient of a chart. -/
abbrev IsRatio.section (ht : IsRatio A t) (hA : A.IsAtlas) (i j : ι) :
    Γ(Spec (.of (A.invariants i)), ⊤) :=
  (Scheme.ΓSpecIso (.of (A.invariants i))).inv ⟨t i j, ht.mem_invariants hA i j⟩

/-- The functions are multiplicative where two charts meet. -/
theorem IsRatio.section_mul [π.IsFiberedInGroupoids] (ht : IsRatio A t) (hA : A.IsAtlas)
    (hμ : IsNormalizedIntegral μ) (i j l : ι) :
    (pullback.fst (Q.chartMap i) (Q.chartMap j)).appTop (ht.section hA i j) *
        (pullback.snd (Q.chartMap i) (Q.chartMap j)).appTop (ht.section hA j l) =
      (pullback.fst (Q.chartMap i) (Q.chartMap j)).appTop (ht.section hA i l) := by
  refine Q.overlap_section_ext hA hμ fun R _ _ z e f f' b b' hf hf' c hc hc' ↦ ?_
  have key {l : ι} (b : A.B l →ₐ[k] R) (x : A.invariants l) :
      (invariantPoint b).appTop ((Scheme.ΓSpecIso (.of (A.invariants l))).inv x) =
        (Scheme.ΓSpecIso (.of R)).inv (b x) :=
    congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (b.comp (A.invariants l).val).toRingHom)) x).symm
  have h₁ (x) : c.appTop ((pullback.fst (Q.chartMap i) (Q.chartMap j)).appTop x) =
      (invariantPoint b).appTop x := by
    rw [← hc]
    rfl
  have h₂ (x) : c.appTop ((pullback.snd (Q.chartMap i) (Q.chartMap j)).appTop x) =
      (invariantPoint b').appTop x := by
    rw [← hc']
    rfl
  rw [map_mul, h₁, h₁, h₂, key, key, key, ← map_mul]
  exact congrArg _ (ht.mul e hf hf' l).symm

variable (A t) in
/-- The function on the base of the family of a chart. -/
def chartRatio (i j : ι) : Γ((π.obj (A.obj i)).left, ⊤) :=
  (A.toBase i).appTop ((Scheme.ΓSpecIso (.of (A.B i))).inv (t i j))

/-- **The line bundle** on the quotient with these ratios: over the chart `i` the section `σ i` is a
generator and the section `σ j` is the function times `σ i`. -/
theorem IsRatio.exists_isInvertible [π.IsFiberedInGroupoids] [Finite ι] (ht : IsRatio A t)
    (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) :
    ∃ (N : Q.pt.left.Modules) (_ : N.IsQuasicoherent) (σ : ι → Γ(N, ⊤)), N.IsInvertible ∧
      (∀ i, IsGenerator ((Q.pullModule N).obj (A.obj i)) (Q.pull N (σ i) (A.obj i))) ∧
      ∀ i j, Q.pull N (σ j) (A.obj i) = chartRatio A t i j • Q.pull N (σ i) (A.obj i) := by
  have hself (i : ι) : ht.section hA i i = 1 :=
    (congrArg _ (Subtype.ext (ht.self i))).trans (map_one _)
  obtain ⟨N, σ, hN, h₁, h₂⟩ := exists_sections_of_cover Q.chartMap Q.exists_mem_range
    (ht.section hA) hself (ht.section_mul Q hA hμ)
  have := hN.isQuasicoherent
  have h₃ (i j : ι) := h₂ i j (A.toBase i ≫ Spec.map (CommRingCat.ofHom
    (algebraMap (A.invariants i) (A.B i)))) (Q.toPt (A.obj i)) (congrArg (·.left) (Q.q_obj i)).symm
  have h₄ (i j : ι) : pullbackSectionHom (Q.toPt (A.obj i)) N le_top (σ j) =
      Q.pull N (σ j) (A.obj i) :=
    res_self _
  refine ⟨N, this, σ, hN, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h : ⊤ ≤ Q.toPt (A.obj i) ⁻¹ᵁ nonvanishingLocus N (σ i) := fun x _ ↦ by
      change Q.toPt (A.obj i) x ∈ nonvanishingLocus N (σ i)
      rw [show Q.toPt (A.obj i) = _ from congrArg (·.left) (Q.q_obj i)]
      refine (h₁ i i _).2 ?_
      rw [hself, Scheme.basicOpen_one]
      trivial
    have h₅ := (isGenerator_res_nonvanishingLocus hN (σ i)).pullbackSection_of_le
      (Q.toPt (A.obj i)) hN.isQuasicoherent h
    rw [Scheme.Modules.pullbackSection_res] at h₅
    exact (res_self _).subst (motive := fun s ↦ IsGenerator _ s) h₅
  · have h₅ := h₃ i j
    rw [h₄, h₄] at h₅
    refine h₅.trans (congrArg (· • _) (congrArg (A.toBase i).appTop ?_))
    exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (algebraMap (A.invariants i) (A.B i)))) ⟨t i j, ht.mem_invariants hA i j⟩).symm

end ComplementaryLemmas.SemistableModuli
