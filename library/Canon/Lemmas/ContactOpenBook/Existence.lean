/-
A supporting open book from a complex function turned by a Reeb field.
-/
import Canon.Lemmas.ContactOpenBook.FibredComplement
import Canon.Lemmas.ContactOpenBook.LinearForms
import Canon.Lemmas.ContactOpenBook.RadialProjection
import Canon.Lemmas.ContactOpenBook.Tubes
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Manifold3.OpenBook

/-!
# The open book of a turned function

Let `α` be a positive contact form on a closed three-manifold, `H` a positive function and `s` a
complex function with zeros, at each of which `ds` is positive on the planes of `α`.  If the Reeb
field of `α / H` turns the argument of `s` forward at a rate bounded below, the argument is the
projection of an open book to which `α / H` is adapted.

* `ContactOpenBook.exists_supportingOpenBook_of_turning`: the open book.
-/

open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open Set Function Filter Module

noncomputable section

namespace ContactOpenBook

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : V →ₗ[ℝ] ℝ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
  (hB : ∀ u v, B v u = -B u v)

include hB in
/-- A multiple of a vector off the kernel of `A` and two others span the volume of the projections
of the two to the kernel. -/
theorem volume_smul_eq {X : V} (hX : A X ≠ 0) (μ : ℝ) (u v : V) :
    A (μ • X) * B u v - A u * B (μ • X) v + A v * B (μ • X) u =
      μ * A X * B (u - (A u / A X) • X) (v - (A v / A X) • X) := by
  have h0 : B X X = 0 := by linarith [hB X X]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h0,
    hB X u]
  field_simp
  ring

include hB in
/-- Where the volume of three vectors is not zero, some pair of vectors of the kernel of `A` has
positive area. -/
theorem exists_pos_area {X : V} (hX : A X ≠ 0) {b : Fin 3 → V}
    (hb : A (b 0) * B (b 1) (b 2) - A (b 1) * B (b 0) (b 2) + A (b 2) * B (b 0) (b 1) ≠ 0) :
    ∃ u v, A u = 0 ∧ A v = 0 ∧ 0 < B u v := by
  set e : Fin 3 → V := fun i => b i - (A (b i) / A X) • X with he
  have hAe : ∀ i, A (e i) = 0 := fun i => by simp [he, hX]
  by_contra! h
  have hz : ∀ i j, B (e i) (e j) = 0 := fun i j => le_antisymm (h _ _ (hAe i) (hAe j))
    (by linarith [h _ _ (hAe j) (hAe i), hB (e i) (e j)])
  refine hb ?_
  have h0 : B X X = 0 := by linarith [hB X X]
  have hexp : ∀ i j, B (b i) (b j) =
      A (b i) / A X * B X (e j) - A (b j) / A X * B X (e i) := fun i j => by
    have := hz i j
    simp only [he, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h0,
      hB X (b i)] at this ⊢
    linarith
  rw [hexp 1 2, hexp 0 2, hexp 0 1]
  ring

include hB in
/-- If `X` is annihilated by `B` and has value one, the area of the first two vectors of a basis
is the volume of the basis times the last coordinate of `X`. -/
theorem area_eq_coordinate_mul_volume {X : V} (hX : A X = 1) (hXB : ∀ v, B X v = 0)
    {b : Fin 3 → V} {x : Fin 3 → ℝ} (hx : x 0 • b 0 + x 1 • b 1 + x 2 • b 2 = X) :
    B (b 0) (b 1) =
      x 2 * (A (b 0) * B (b 1) (b 2) - A (b 1) * B (b 0) (b 2) + A (b 2) * B (b 0) (b 1)) := by
  have h00 : B (b 0) (b 0) = 0 := by linarith [hB (b 0) (b 0)]
  have h11 : B (b 1) (b 1) = 0 := by linarith [hB (b 1) (b 1)]
  have eA := congrArg A hx
  have e0 := hXB (b 0)
  have e1 := hXB (b 1)
  rw [← hx] at e0 e1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h00, h11,
    hX, hB (b 0) (b 1), hB (b 0) (b 2), hB (b 1) (b 2)] at eA e0 e1
  linear_combination (-B (b 0) (b 1)) * eA - A (b 1) * e0 + A (b 0) * e1

end LinearAlgebra

/-- A map of the plane that multiplies each point by a positive number has a differential at the
origin that does so too, if it is onto. -/
theorem exists_pos_fderiv_eq_smul {g : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} (hg : HasFDerivAt g D 0)
    (hray : ∀ w, ∃ c : ℝ, 0 < c ∧ g w = c • w) (hD : Surjective D) {a : ℂ} (ha : a ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ D a = p • a := by
  have h0 : g 0 = 0 := by obtain ⟨c, -, h⟩ := hray 0; simpa using h
  have hd : HasDerivAt (fun r : ℝ => g (r • a)) (D a) 0 := by
    have := hg.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const a) (by simp)
    simpa [comp_def] using this
  have hlim := hd.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, h0, sub_zero] at hlim
  set S : Set ℂ := {z | (conj a * z).im = 0 ∧ 0 ≤ (conj a * z).re}
  have hS : IsClosed S := (isClosed_eq (Complex.continuous_im.comp (continuous_const.mul continuous_id))
    continuous_const).inter (isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_const.mul continuous_id)))
  have hmem : D a ∈ S := hS.mem_of_tendsto hlim <| eventually_nhdsWithin_of_forall fun r hr => by
    obtain ⟨c, hc, h⟩ := hray (r • a)
    have hr' : (0 : ℝ) < r := hr
    refine ⟨?_, ?_⟩
    · rw [h]
      simp [Complex.mul_im]
      ring
    · rw [h, smul_smul, smul_smul, show r⁻¹ * c * r = c by field_simp]
      simp [Complex.mul_re]
      nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
  have hz : D a = ((conj a * D a).re / ‖a‖ ^ 2) • a := by
    have h1 : conj a * D a = ((conj a * D a).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hmem.1)
    rw [Complex.real_smul]
    have ha' : ((‖a‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha))
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff ha', ← h1, ← Complex.conj_mul' a]
    ring
  refine ⟨_, ?_, hz⟩
  refine lt_of_le_of_ne (div_nonneg hmem.2 (sq_nonneg _)) fun he => ha ?_
  have hinj : Injective D := (LinearMap.injective_iff_surjective
    (f := (D : ℂ →ₗ[ℝ] ℂ))).2 hD
  exact hinj (by rw [hz, ← he, zero_smul, map_zero])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A map into an oriented three-manifold that preserves the orientation of `ℝ × ℂ` carries
`(1, 0)`, `(0, 1)`, `(0, i)` to a positive basis. -/
theorem exists_basis_of_preservesAt {o : Manifold.Orientation (𝓡 3) M} {f : ℝ × ℂ → M} {q : ℝ × ℂ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      o f q) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (f q)),
      b.orientation = o.toFun (f q) ∧ ∀ k : Fin 3,
        b (finCongr finrank_euclideanSpace_fin.symm k) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f q (Manifold3.realComplexBasis k) := by
  obtain ⟨A₀, hA, hAo⟩ := h
  let A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A₀
  refine ⟨((Manifold3.realComplexBasis.reindex
    (finCongr Manifold3.finrank_real_prod_complex.symm)).map A).reindex (finCongr A.finrank_eq),
    ?_, fun k => ?_⟩
  · refine Eq.trans ?_ hAo
    have h1 := Basis.orientation_reindex ((Manifold3.realComplexBasis.reindex
      (finCongr Manifold3.finrank_real_prod_complex.symm)).map A) (finCongr A.finrank_eq)
    refine h1.trans ?_
    rw [Basis.orientation_map, ← Manifold3.stdOrientationRealComplex_eq]
    rfl
  · refine Eq.trans ?_ (hA (Manifold3.realComplexBasis k))
    show (((Manifold3.realComplexBasis.reindex _).map A).reindex _) _ = A _
    simp only [Basis.reindex_apply, Basis.map_apply]
    rfl

variable [T2Space M] [CompactSpace M]

/-- Two forms of one cooriented contact structure are isotopic. -/
theorem isContactIsotopic_smul {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    Manifold3.IsContactIsotopic o α (fun x => f x • α x) := by
  have hcontact : ∀ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → (∀ x, 0 < g x) →
      Manifold3.IsContactForm o (fun x => g x • α x) := fun g hg hgp => by
    refine ⟨hα.1.fun_smul hg, fun x b hb => ?_⟩
    have hp := hα.2 x b hb
    let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
    rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
      funext i; fin_cases i <;> rfl, Manifold.wedgeOne_apply_two] at hp ⊢
    rw [Manifold.extDeriv_fun_smul hg hα.1]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_one,
      ContinuousLinearMap.mul_apply', smul_eq_mul] at hp ⊢
    refine lt_of_lt_of_eq (mul_pos (mul_pos (hgp x) (hgp x)) hp) ?_
    ring
  let τ : ℝ → M → ℝ := fun t x => 1 - Real.smoothTransition t + Real.smoothTransition t * f x
  refine ⟨inferInstance, inferInstance, fun t x => τ t x • α x, fun x₀ => ?_,
    fun t => hcontact _ (contMDiff_const.add (contMDiff_const.mul hf)) fun x => ?_,
    by funext x; simp [τ], by funext x; simp [τ]⟩
  · set e := extChartAt (𝓡 3) x₀
    have hfs : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    have hσ : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.smoothTransition p.1)
        (univ ×ˢ e.target) := (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    refine ((((contDiffOn_const (c := (1 : ℝ))).sub hσ).add (hσ.mul (hfs.comp contDiffOn_snd
      fun p hp => hp.2))).smul ((hα.1 x₀).comp contDiffOn_snd fun p hp => hp.2)).congr
      fun p _ => ?_
    ext v
    rfl
  · rcases (Real.smoothTransition.nonneg t).lt_or_eq with h | h
    · nlinarith [Real.smoothTransition.le_one t, mul_pos h (hpos x)]
    · show 0 < 1 - Real.smoothTransition t + Real.smoothTransition t * f x
      rw [← h]
      simp

/-- If the Reeb field of `α / H` turns the argument of `s` forward at a rate bounded below, and
`ds` is positive on the planes of `α` at the zeros of `s`, of which there is one, the argument of
`s` is the projection of an open book that supports `α`. -/
theorem exists_supportingOpenBook_of_turning {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α)
    {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    {H : M → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hHpos : ∀ x, 0 < H x)
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXα : ∀ x, α x ![X x] = H x)
    (hXd : ∀ x v, Manifold.extDeriv (𝓡 3) (fun y => (H y)⁻¹ • α y) x ![X x, v] = 0)
    {c : ℝ} (hc : 0 < c)
    (hturn : ∀ x, c * ‖s x‖ ^ 2 ≤
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x))).im)
    (hpair : ∀ x, s x = 0 → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im)
    (hzero : ∃ x, s x = 0) :
    ∃ B : Manifold3.OpenBook o, Manifold3.IsSupportingOpenBook o α B.binding B.proj := by
  have hvol : ∀ (γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      Manifold3.IsContactForm o γ → ∀ x
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
      b.orientation = o.toFun x →
      let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
      0 < γ x ![e 0] * Manifold.extDeriv (𝓡 3) γ x ![e 1, e 2] -
        γ x ![e 1] * Manifold.extDeriv (𝓡 3) γ x ![e 0, e 2] +
        γ x ![e 2] * Manifold.extDeriv (𝓡 3) γ x ![e 0, e 1] := fun γ hγ x b hb => by
    intro e
    have h2 := hγ.2 x b hb
    rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
      funext i; fin_cases i <;> rfl, Manifold.wedgeOne_apply_two] at h2
    simpa using h2
  have hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x) := fun x hx => by
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
    obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡 3) x), b.orientation = o.toFun x :=
      ⟨_, Basis.orientation_adjustToOrientation
        ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))) : Basis _ ℝ (TangentSpace (𝓡 3) x)) _⟩
    obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    have hv := hvol α hα x b hb
    simp only [hA, hB] at hv
    obtain ⟨u, v, hu, hv', huv⟩ := exists_pos_area hBs
      (b := fun k => b (finCongr finrank_euclideanSpace_fin.symm k))
      (show A (X x) ≠ 0 by rw [← hA, hXα]; exact (hHpos x).ne') hv.ne'
    have hp := hpair x hx u v (by rw [hA, hu]) (by rw [hA, hv']) (by rwa [hB])
    intro (z : ℂ)
    set p : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u
    set q : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v
    refine ⟨((conj z * q).im / (conj p * q).im) • u + ((conj p * z).im / (conj p * q).im) • v, ?_⟩
    rw [map_add, map_smul, map_smul]
    show ((conj z * q).im / (conj p * q).im) • p + ((conj p * z).im / (conj p * q).im) • q = z
    have key : (conj z * q).im • p + (conj p * z).im • q = (conj p * q).im • z := by
      apply Complex.ext <;> simp [Complex.mul_im] <;> ring
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, key, smul_smul,
      inv_mul_cancel₀ hp.ne', one_smul]
  obtain ⟨n, L, T, hL, hT, hTs⟩ := exists_link_tube_of_regular o hs hreg
  set β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun y => (H y)⁻¹ • α y
  have hiso : Manifold3.IsContactIsotopic o α β := isContactIsotopic_smul hα
    (hH.inv₀ fun x => (hHpos x).ne') fun x => inv_pos.2 (hHpos x)
  have hβ : Manifold3.IsContactForm o β := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := hiso
    exact h1 ▸ hA 1
  set π : M → ℂ := fun x => s x / (‖s x‖ : ℂ)
  have hmem : ∀ x, x ∉ ⋃ i, range (L i) → s x ≠ 0 := fun x hx h0 => hx (by
    have : x ∈ L.carrier := hL ▸ h0
    exact this)
  have hπd : ∀ x, s x ≠ 0 → ∀ v, (conj (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v)).im =
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im / ‖s x‖ ^ 2 := fun x hx v => by
    have hg := (contDiffAt_unit hx).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h := mfderiv_comp_apply x hg.mdifferentiableAt ((hs x).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h
    rw [show π = (fun z : ℂ => z / (‖z‖ : ℂ)) ∘ s from rfl, h]
    exact im_conj_unit_fderiv hx _
  have hθ : ∀ x, s x ≠ 0 →
      0 < (conj (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (X x))).im := fun x hx => by
    rw [hπd x hx]
    exact div_pos (lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.2 hx) 2)) (hturn x))
      (pow_pos (norm_pos_iff.2 hx) 2)
  have hopen : Manifold3.IsSupportingOpenBook.IsOpenBook o L π := by
    refine ⟨fun x hx => ?_, ?_, T, hT, fun i t w hw => ?_⟩
    · have hx' := hmem x hx
      refine ⟨?_, ?_, fun h0 => ?_⟩
      · exact (contDiffAt_unit hx').contMDiffAt.comp x (hs x)
      · simp [π, hx']
      · have := hθ x hx'
        rw [h0] at this
        have h' : 0 < (conj (π x) * (0 : ℂ)).im := this
        simp at h'
    · have key : ∀ S : Set M, S = {x | s x = 0} →
          ∃ p : ↥(Sᶜ) → Circle, (∀ x, (p x : ℂ) = π x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
        rintro S rfl
        exact exists_isFiberBundle_arg hs hreg hX hc hturn
      exact key _ hL
    · obtain ⟨c', hc', he⟩ := hTs i t w
      show s _ / (‖s _‖ : ℂ) = _
      rw [he, norm_smul, Real.norm_of_nonneg hc'.le, Complex.real_smul, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc'.ne')]
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := hzero
    have : x ∈ L.carrier := by rw [hL]; exact hx
    obtain ⟨i, -⟩ := mem_iUnion.1 this
    exact i.pos
  refine ⟨⟨n, hn, L, π, hopen⟩, hn, hopen, β, hiso, fun i t => ?_, fun x hx b hb hpage hturn' => ?_⟩
  · -- the binding
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) := by
      have h := (T.contMDiff' i (t, 0)).mdifferentiableAt (by simp)
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have hL' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
      have hd : HasFDerivAt (fun r : ℝ => (r, (0 : ℂ)))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
      rw [show L i = T i ∘ fun r : ℝ => (r, (0 : ℂ)) from funext fun r => (T.core' i r).symm,
        mfderiv_comp t hTd hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
      rfl
    have hcore : T i (t, 0) = L i t := T.core' i t
    obtain ⟨b, hb, hbe⟩ := exists_basis_of_preservesAt (hT i (t, 0))
    obtain ⟨A, B, hA, hB, hBs⟩ :=
      exists_linear_bilinear (α (T i (t, 0))) (Manifold.extDeriv (𝓡 3) α (T i (t, 0)))
    let x := T i (t, 0)
    have hx0 : s x = 0 := by
      have : x ∈ L.carrier := by
        show T i (t, 0) ∈ L.carrier
        rw [hcore]
        exact mem_iUnion.2 ⟨i, t, rfl⟩
      rwa [hL] at this
    set u := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ))
    set a₁ := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((0 : ℝ), (1 : ℂ))
    set a₂ := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((0 : ℝ), Complex.I)
    let g : ℝ × ℂ → ℂ := s ∘ T i
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) g (t, 0) :=
      ((hs x).mdifferentiableAt (by simp)).comp (t, 0) hTd
    have hg' : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) v) =
        fderiv ℝ g (t, 0) v := fun v => by
      rw [← mfderiv_eq_fderiv]
      exact (mfderiv_comp_apply (t, 0) ((hs x).mdifferentiableAt (by simp)) hTd v).symm
    have hgD := (mdifferentiableAt_iff_differentiableAt.1 hgd).hasFDerivAt
    have hu0 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u = 0 := by
      refine (hg' _).trans ?_
      have h1 : HasDerivAt (fun r : ℝ => g (r, 0)) (fderiv ℝ g (t, 0) ((1 : ℝ), (0 : ℂ))) t :=
        hgD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      refine h1.unique ?_
      rw [show (fun r : ℝ => g (r, 0)) = fun _ => (0 : ℂ) from funext fun r => by
        obtain ⟨c', -, he⟩ := hTs i r 0
        simpa [g] using he]
      exact hasDerivAt_const t (0 : ℂ)
    let D : ℂ →L[ℝ] ℂ := (fderiv ℝ g (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
    have hD : HasFDerivAt (fun w : ℂ => g (t, w)) D 0 :=
      hgD.comp (0 : ℂ) ((hasFDerivAt_const t (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ)))
    have hDv : ∀ w : ℂ, D w = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((0 : ℝ), w)) := fun w => (hg' _).symm
    have hDsurj : Surjective D := fun z => by
      obtain ⟨v, rfl⟩ := hreg x hx0 z
      obtain ⟨w, rfl⟩ : ∃ w : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) w = v := by
        obtain ⟨A', hA', -⟩ := hT i (t, 0)
        exact ⟨A'.symm v, (hA' _).symm.trans (A'.apply_symm_apply v)⟩
      refine ⟨w.2, ?_⟩
      refine Eq.trans ?_ (hg' w).symm
      show fderiv ℝ g (t, 0) ((0 : ℝ), w.2) = fderiv ℝ g (t, 0) w
      have h10 : fderiv ℝ g (t, 0) ((1 : ℝ), (0 : ℂ)) = 0 := (hg' _).symm.trans hu0
      conv_rhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), w.2) by ext <;> simp,
        map_add, map_smul, h10, smul_zero, zero_add]
    have hray : ∀ w, ∃ c : ℝ, 0 < c ∧ g (t, w) = c • w := fun w => hTs i t w
    obtain ⟨p, hp, hpe⟩ := exists_pos_fderiv_eq_smul hD hray hDsurj one_ne_zero
    obtain ⟨q, hq, hqe⟩ := exists_pos_fderiv_eq_smul hD hray hDsurj Complex.I_ne_zero
    rw [hDv] at hpe hqe
    have hX0 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x) = 0 :=
      mfderiv_eq_zero_of_turning hs (contMDiff_mfderiv_field hs hX)
        (fun y => le_trans (by positivity) (hturn y)) hx0 (hreg x hx0)
    obtain ⟨y, hy⟩ : ∃ y : Fin 3 → ℝ, X x = y 0 • u + y 1 • a₁ + y 2 • a₂ := by
      refine ⟨fun k => b.repr (X x) (finCongr finrank_euclideanSpace_fin.symm k), ?_⟩
      conv_lhs => rw [← b.sum_repr (X x)]
      rw [← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm), Fin.sum_univ_three,
        hbe, hbe, hbe, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two]
    have hXu : X x = y 0 • u := by
      have h := hX0
      rw [hy, map_add, map_add, map_smul, map_smul, map_smul, hu0, hpe, hqe, smul_zero,
        zero_add] at h
      have h' : y 1 • (p • (1 : ℂ)) + y 2 • (q • Complex.I) = 0 := h
      have h1 : y 1 = 0 := by
        simpa [hp.ne'] using congrArg Complex.re h'
      have h2 : y 2 = 0 := by
        simpa [hq.ne'] using congrArg Complex.im h'
      rw [hy, h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    have hy0 : y 0 ≠ 0 := fun h0 => by
      have := hXα x
      rw [hA, hXu, h0, zero_smul, map_zero] at this
      exact (hHpos x).ne this
    have hu : u = (y 0)⁻¹ • X x := by rw [hXu, smul_smul, inv_mul_cancel₀ hy0, one_smul]
    have hAX : A (X x) = H x := by rw [← hA, hXα]
    have hv := hvol α hα x b hb
    simp only [x, hbe, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, hA, hB] at hv
    change 0 < A u * B a₁ a₂ - A a₁ * B u a₂ + A a₂ * B u a₁ at hv
    rw [hu, volume_smul_eq hBs (hAX ▸ (hHpos x).ne') (y 0)⁻¹ a₁ a₂, hAX] at hv
    set e₁ := a₁ - (A a₁ / H x) • X x
    set e₂ := a₂ - (A a₂ / H x) • X x
    have he : ∀ a, A (a - (A a / H x) • X x) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x
        (a - (A a / H x) • X x) = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x a := fun a => by
      refine ⟨?_, ?_⟩
      · rw [map_sub, map_smul, hAX, smul_eq_mul, div_mul_cancel₀ _ (hHpos x).ne', sub_self]
      · rw [map_sub, map_smul, hX0, smul_zero, sub_zero]
    have hBpos : 0 < B e₁ e₂ := by
      by_contra! hle
      rcases hle.lt_or_eq with hlt | heq
      · have := hpair x hx0 e₂ e₁ (by rw [hA, (he a₂).1]) (by rw [hA, (he a₁).1])
          (by rw [hB, hBs]; linarith)
        rw [(he a₁).2, (he a₂).2, hpe, hqe] at this
        simp at this
        nlinarith
      · rw [heq, mul_zero] at hv
        exact lt_irrefl _ hv
    have hμ : 0 < (y 0)⁻¹ :=
      (mul_pos_iff_of_pos_right (hHpos x)).1 ((mul_pos_iff_of_pos_right hBpos).1 hv)
    rw [hL']
    refine lt_of_lt_of_eq (mul_pos (inv_pos.2 (hHpos x)) (mul_pos hμ (hHpos x))) ?_
    show _ = ((H (L i t))⁻¹ • α (L i t)) (fun _ => u)
    rw [← hcore, show (fun _ : Fin 1 => u) = ![u] from funext fun k => by fin_cases k; rfl,
      ContinuousAlternatingMap.smul_apply, hA, hu, map_smul, hAX, smul_eq_mul, smul_eq_mul]
  · -- the pages
    have hx' := hmem x hx
    obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (β x) (Manifold.extDeriv (𝓡 3) β x)
    set e : Fin 3 → TangentSpace (𝓡 3) x :=
      fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
    set y : Fin 3 → ℝ := fun k => b.repr (X x) (finCongr finrank_euclideanSpace_fin.symm k)
    have hy : y 0 • e 0 + y 1 • e 1 + y 2 • e 2 = X x := by
      conv_rhs => rw [← b.sum_repr (X x)]
      rw [← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm), Fin.sum_univ_three]
    have hAX : A (X x) = 1 := by
      rw [← hA]
      show ((H x)⁻¹ • α x) ![X x] = 1
      rw [ContinuousAlternatingMap.smul_apply, hXα, smul_eq_mul, inv_mul_cancel₀ (hHpos x).ne']
    have hv := hvol β hβ x b hb
    simp only [hA, hB] at hv
    let θ : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ :=
      ((Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (π x)))).comp
        (show TangentSpace (𝓡 3) x →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x)).toLinearMap
    have h : 0 < θ (X x) := hθ x hx'
    have h0 : θ (e 0) = 0 := hpage 0 (by norm_num)
    have h1 : θ (e 1) = 0 := hpage 1 (by norm_num)
    have h2 : 0 < θ (e 2) := hturn'
    rw [← hy, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, smul_zero, smul_zero,
      zero_add, zero_add, smul_eq_mul] at h
    show 0 < Manifold.extDeriv (𝓡 3) β x ![e 0, e 1]
    rw [hB, area_eq_coordinate_mul_volume hBs hAX (fun v => by rw [← hB]; exact hXd x v) hy]
    exact mul_pos ((mul_pos_iff_of_pos_right h2).1 h) hv

end ContactOpenBook
