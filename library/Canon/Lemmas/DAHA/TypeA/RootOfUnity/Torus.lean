/-
Operators on the space of the torus at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Gaussian
import Canon.DAHA.TypeA.EvaluationPairing

/-!
# The space of the torus at roots of unity

With `q = r²` a primitive `M`-th root of unity and `v² = q^β` the kernel of the evaluation pairing
consists of the symmetric polynomials that vanish at the admissible points, so the elements that
commute with the `T_i`, the Fourier transform and the twist induce endomorphisms of the space of
the torus, and the latter two realise `σ = τ₊ τ₋⁻¹ τ₊` and the inverse of `τ₋`.

## Main definitions

* `DAHA.TypeA.finiteHeckeCentralizer`: the elements that commute with the `T_i`.
* `DAHA.TypeA.InducesOnTorus F A`: a map of Laurent polynomials induces `A`.

## Main results

* `DAHA.TypeA.mem_evaluationKernel_iff`: the kernel of the pairing.
* `DAHA.TypeA.exists_fourier_unit`, `DAHA.TypeA.exists_twist_induces`: the induced `S` and `T`.
* `DAHA.TypeA.actsOnTorusSpace_lift`: conjugation by a word in operators that realise two words.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {r v A₀ : Kˣ}
  {P : (Fin (n + 1) → ZMod M) → Laurent K n}

/-- A Laurent polynomial is in `symmetricLaurent` if every exchange of neighbours fixes it. -/
theorem mem_symmetricLaurent {f : Laurent K n} :
    f ∈ symmetricLaurent K n ↔ ∀ i, simpleSwap i f = f := by
  simp [symmetricLaurent, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- The evaluation pairing as a value in the algebra. -/
theorem evaluationPairing_apply (f g : Laurent K n) :
    evaluationPairing n r v f g =
      scaledEvaluation n (r ^ 2) 1 v (yLaurent (invertVars f) * scaledOfLaurent g) := by
  rw [evaluation_mul_ofLaurent, ← scalarTauWord_sigma_ofLaurent (c := r) (by rw [mul_one, sq])]
  rfl

/-- The elements that commute with every `T_i`: they keep symmetric polynomials symmetric, contain
the spherical algebra and are closed under the words in `τ₊`, `τ₋`. -/
def finiteHeckeCentralizer (n : ℕ) (r v : Kˣ) : Subalgebra K (ScaledAlgebra n (r ^ 2) 1 v) :=
  Subalgebra.centralizer K
    (Set.range fun i : Fin n => (tUnit (i : ℕ) : (ScaledAlgebra n (r ^ 2) 1 v)ˣ).val)

/-- An element commutes with the `T_i` if it is in `finiteHeckeCentralizer`. -/
theorem mem_finiteHeckeCentralizer {H : ScaledAlgebra n (r ^ 2) 1 v} :
    H ∈ finiteHeckeCentralizer n r v ↔
      ∀ i < n, Commute H
        ((tUnit i : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) := by
  simp only [finiteHeckeCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact ⟨fun h i hi => (h ⟨i, hi⟩).symm, fun h i => (h i i.2).eq.symm⟩

/-- A word keeps `finiteHeckeCentralizer`. -/
theorem tauWord_mem_finiteHeckeCentralizer (g : FreeGroup (Fin 2)) {H : ScaledAlgebra n (r ^ 2) 1 v}
    (hH : H ∈ finiteHeckeCentralizer n r v) : tauWord n r v g H ∈ finiteHeckeCentralizer n r v :=
  mem_finiteHeckeCentralizer.2 fun i hi =>
    scalarTauWord_commute (c := r) (mem_finiteHeckeCentralizer.1 hH) g i hi

/-- The spherical algebra commutes with the `T_i`. -/
theorem mem_finiteHeckeCentralizer_of_spherical {H : ScaledAlgebra n (r ^ 2) 1 v}
    (hH : H ∈ sphericalAlgebra n r v) : H ∈ finiteHeckeCentralizer n r v :=
  mem_finiteHeckeCentralizer.2 fun i hi => (hH ⟨i, hi⟩).2.trans (hH ⟨i, hi⟩).1.symm

/-- A symmetric polynomial in the `X` is in `finiteHeckeCentralizer`. -/
theorem ofLaurent_mem_finiteHeckeCentralizer {f : Laurent K n} (hf : f ∈ symmetricLaurent K n) :
    scaledOfLaurent f ∈ finiteHeckeCentralizer n r v :=
  mem_finiteHeckeCentralizer.2 fun i _ =>
    (commute_tUnit_ofLaurent (mem_symmetricLaurent.1 hf) i).symm

/-! ### Induced endomorphisms -/

/-- The map `F` carries symmetric polynomials to symmetric ones and induces `A` on the space of
the torus. -/
def InducesOnTorus (F : Laurent K n →ₗ[K] Laurent K n)
    (A : Module.End K (TorusSpace n r v)) : Prop :=
  ∀ f : symmetricLaurent K n, ∃ g : symmetricLaurent K n,
    (g : Laurent K n) = F f ∧ A (Submodule.Quotient.mk f) = Submodule.Quotient.mk g

/-- The value of an induced endomorphism. -/
theorem InducesOnTorus.apply {F : Laurent K n →ₗ[K] Laurent K n}
    {A : Module.End K (TorusSpace n r v)} (h : InducesOnTorus F A) {f g : symmetricLaurent K n}
    (hg : (g : Laurent K n) = F f) :
    A (Submodule.Quotient.mk f) = Submodule.Quotient.mk g := by
  obtain ⟨g', hg', hA⟩ := h f
  rw [hA, Subtype.ext (hg'.trans hg.symm)]

/-- A map induces at most one endomorphism. -/
theorem InducesOnTorus.unique {F : Laurent K n →ₗ[K] Laurent K n}
    {A A' : Module.End K (TorusSpace n r v)} (h : InducesOnTorus F A) (h' : InducesOnTorus F A') :
    A = A' :=
  LinearMap.ext fun z => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨g, hg, hA⟩ := h f
    rw [hA, h'.apply hg]

/-- An element acts by at most one endomorphism. -/
theorem actsOnTorusSpace_unique {H : ScaledAlgebra n (r ^ 2) 1 v}
    {A A' : Module.End K (TorusSpace n r v)} (h : ActsOnTorusSpace H A)
    (h' : ActsOnTorusSpace H A') : A = A' :=
  InducesOnTorus.unique h h'

variable (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot (r ^ 2) M)
  (ht : v ^ 2 = (r ^ 2) ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p))

include hβ hM hq ht hP in
/-- The kernel of the pairing consists of the polynomials that vanish at the admissible points. -/
theorem mem_evaluationKernel_iff (g : symmetricLaurent K n) :
    g ∈ evaluationKernel n r v ↔ (g : Laurent K n) ∈ vanishingSubmodule (r ^ 2) v β M := by
  have hg := mem_symmetricLaurent.1 g.2
  rw [mem_vanishingSubmodule_iff_pairing hβ hM hq ht hP hg]
  simp only [evaluationKernel, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.flip_apply, LinearMap.zero_apply]
  refine ⟨fun h f hf => ?_, fun h => ?_⟩
  · have hi := h.2 ⟨invertVars f, mem_symmetricLaurent.2 (simpleSwap_invertVars hf)⟩
    change evaluationPairing n r v (invertVars f) (g : Laurent K n) = 0 at hi
    rwa [evaluationPairing_apply, invertVars_invertVars] at hi
  · have hv := sq_ne_one_of_isPrimitiveRoot (K := K) hβ hM hq ht
    have hV : ∀ f : Laurent K n, (g : Laurent K n) ∈ vanishingSubmodule (r ^ 2) v β M →
        scaledEvaluation n (r ^ 2) 1 v (yLaurent f * scaledOfLaurent (g : Laurent K n)) = 0 :=
      fun f hm => pairing_eq_zero_of_mem hβ hM hq ht _ hm
    have hgV := (mem_vanishingSubmodule_iff_pairing hβ hM hq ht hP hg).2 h
    refine ⟨fun f => ?_, fun f => ?_⟩
    · change evaluationPairing n r v (g : Laurent K n) (f : Laurent K n) = 0
      rw [evaluationPairing_apply, evaluation_yLaurent_mul_ofLaurent_comm hv
        (simpleSwap_invertVars hg) (mem_symmetricLaurent.1 f.2)]
      exact pairing_eq_zero_of_mem hβ hM hq ht _
        ((invertVars_mem_vanishingSubmodule hq.pow_eq_one ht hg).2 hgV)
    · change evaluationPairing n r v (f : Laurent K n) (g : Laurent K n) = 0
      rw [evaluationPairing_apply]
      exact hV _ hgV

include hβ hM hq ht hP in
/-- Two classes are equal if the difference vanishes at the admissible points. -/
theorem torusMk_eq_iff {f g : symmetricLaurent K n} :
    (Submodule.Quotient.mk f : TorusSpace n r v) = Submodule.Quotient.mk g ↔
      (f : Laurent K n) - g ∈ vanishingSubmodule (r ^ 2) v β M := by
  rw [Submodule.Quotient.eq, mem_evaluationKernel_iff hβ hM hq ht hP]
  rfl

include hβ hM hq ht hP in
/-- A map that keeps symmetry and vanishing induces an endomorphism. -/
theorem exists_inducesOnTorus (F : Laurent K n →ₗ[K] Laurent K n)
    (hs : ∀ f, (∀ i, simpleSwap i f = f) → ∀ i, simpleSwap i (F f) = F f)
    (hmem : ∀ f, (∀ i, simpleSwap i f = f) → f ∈ vanishingSubmodule (r ^ 2) v β M →
      F f ∈ vanishingSubmodule (r ^ 2) v β M) :
    ∃ A : Module.End K (TorusSpace n r v), InducesOnTorus F A := by
  let G : symmetricLaurent K n →ₗ[K] symmetricLaurent K n :=
    LinearMap.codRestrict (Subalgebra.toSubmodule (symmetricLaurent K n))
      (F ∘ₗ (symmetricLaurent K n).val.toLinearMap)
      fun f => mem_symmetricLaurent.2 (hs _ (mem_symmetricLaurent.1 f.2))
  have hG : evaluationKernel n r v ≤ (evaluationKernel n r v).comap G := fun f hf => by
    rw [Submodule.mem_comap, mem_evaluationKernel_iff hβ hM hq ht hP] at *
    exact hmem _ (mem_symmetricLaurent.1 f.2) hf
  exact ⟨(evaluationKernel n r v).mapQ _ G hG, fun f => ⟨G f, rfl, rfl⟩⟩

include hβ hM hq ht hP in
/-- An element that commutes with the `T_i` acts on the space of the torus. -/
theorem exists_actsOnTorusSpace {H : ScaledAlgebra n (r ^ 2) 1 v}
    (hH : H ∈ finiteHeckeCentralizer n r v) :
    ∃ A : Module.End K (TorusSpace n r v), ActsOnTorusSpace H A :=
  exists_inducesOnTorus hβ hM hq ht hP _
    (fun _ hf => simpleSwap_polynomialRep (mem_finiteHeckeCentralizer.1 hH) hf)
    (fun _ _ hf => polynomialRep_mem_vanishingSubmodule hβ hq ht H _ hf)

include hβ hM hq ht hP in
/-- The Fourier transform induces an invertible endomorphism. -/
theorem exists_fourier_unit :
    ∃ S : (Module.End K (TorusSpace n r v))ˣ,
      InducesOnTorus (fourierMap (r ^ 2) v β P) S.val := by
  have hc : r * r = r ^ 2 := (sq r).symm
  obtain ⟨A, hA⟩ := exists_inducesOnTorus hβ hM hq ht hP (fourierMap (r ^ 2) v β P)
    (fun _ hf => simpleSwap_fourierMap hP hf) (fun _ hf => fourierMap_mem hβ hM hq ht hP hf)
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨g, hg, hAg⟩ := hA f
    rw [hAg, Submodule.Quotient.mk_eq_zero, mem_evaluationKernel_iff hβ hM hq ht hP, hg] at hz
    rw [Submodule.Quotient.mk_eq_zero, mem_evaluationKernel_iff hβ hM hq ht hP]
    exact mem_of_fourierMap_mem hβ hM hq ht hP hc (mem_symmetricLaurent.1 f.2) hz
  have hsurj : Function.Surjective A := fun z => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨g, hg, hgf⟩ := exists_fourierMap_eq hβ hM hq ht hP hc (mem_symmetricLaurent.1 f.2)
    obtain ⟨g', hg', hAg⟩ := hA ⟨g, mem_symmetricLaurent.2 hg⟩
    exact ⟨_, hAg.trans ((torusMk_eq_iff hβ hM hq ht hP).2 (by rwa [hg']))⟩
  exact ⟨((Module.End.isUnit_iff A).2 ⟨hinj, hsurj⟩).unit, hA⟩

include hβ hM hq ht hP in
/-- The twist induces an endomorphism. -/
theorem exists_twist_induces (A₀ : Kˣ) :
    ∃ W : Module.End K (TorusSpace n r v),
      InducesOnTorus (twistMap (r ^ 2) v A₀ β P) W :=
  exists_inducesOnTorus hβ hM hq ht hP _ (fun _ hf => simpleSwap_twistMap hP hf)
    fun _ hf => twistMap_mem hβ hM hq ht hP hf

include hβ hM hq ht hP in
/-- An intertwining of maps modulo vanishing gives one of the induced endomorphisms. -/
theorem InducesOnTorus.mul_eq_mul {F G G' : Laurent K n →ₗ[K] Laurent K n}
    {X B B' : Module.End K (TorusSpace n r v)} (hX : InducesOnTorus F X)
    (hB : InducesOnTorus G B) (hB' : InducesOnTorus G' B')
    (h : ∀ f, (∀ i, simpleSwap i f = f) →
      F (G f) - G' (F f) ∈ vanishingSubmodule (r ^ 2) v β M) : X * B = B' * X :=
  LinearMap.ext fun z => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨g, hg, hBf⟩ := hB f
    obtain ⟨u, hu, hXg⟩ := hX g
    obtain ⟨g', hg', hXf⟩ := hX f
    obtain ⟨u', hu', hB'g⟩ := hB' g'
    rw [Module.End.mul_apply, Module.End.mul_apply, hBf, hXg, hXf, hB'g,
      torusMk_eq_iff hβ hM hq ht hP, hu, hg, hu', hg']
    exact h _ (mem_symmetricLaurent.1 f.2)

include hβ hM hq ht hP in
/-- A multiple of the Fourier transform conjugates an element to its image under
`σ = τ₊ τ₋⁻¹ τ₊`. -/
theorem actsOnTorusSpace_sigma {X : (Module.End K (TorusSpace n r v))ˣ} {a : K}
    {S : Module.End K (TorusSpace n r v)} (hS : InducesOnTorus (fourierMap (r ^ 2) v β P) S)
    (hX : X.val = a • S) {H : ScaledAlgebra n (r ^ 2) 1 v} (hH : H ∈ finiteHeckeCentralizer n r v)
    {A : Module.End K (TorusSpace n r v)} (hA : ActsOnTorusSpace H A) :
    ActsOnTorusSpace (tauWord n r v sigmaWord H) (X.val * A * (X⁻¹).val) := by
  obtain ⟨A', hA'⟩ :=
    exists_actsOnTorusSpace hβ hM hq ht hP (tauWord_mem_finiteHeckeCentralizer sigmaWord hH)
  have h : S * A = A' * S := InducesOnTorus.mul_eq_mul hβ hM hq ht hP hS hA hA' fun f _ =>
    fourierMap_polynomialRep hβ hM hq ht hP (sq r).symm H f
  have h' : X.val * A = A' * X.val := by rw [hX, smul_mul_assoc, mul_smul_comm, h]
  rwa [h', Units.mul_inv_cancel_right]

include hβ hM hq ht hP in
/-- A multiple of the twist conjugates the image of an element under `τ₋` to a scaling of the
element. -/
theorem actsOnTorusSpace_tauMinus {c : Kˣ} (hA₀ : A₀ ^ M * (r ^ 2) ^ M.choose 2 = 1)
    (hr : c⁻¹ = (r ^ 2)⁻¹ * A₀ * v ^ n) {X : (Module.End K (TorusSpace n r v))ˣ} {a : K}
    {W : Module.End K (TorusSpace n r v)}
    (hW : InducesOnTorus (twistMap (r ^ 2) v A₀ β P) W) (hX : X.val = a • W)
    {H : ScaledAlgebra n (r ^ 2) 1 v} (hH : H ∈ finiteHeckeCentralizer n r v)
    {A : Module.End K (TorusSpace n r v)} (hA : ActsOnTorusSpace (scaleHom (r * c⁻¹) 1 H) A) :
    ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((X⁻¹).val * A * X.val) := by
  have hH' := tauWord_mem_finiteHeckeCentralizer (FreeGroup.of 1) hH
  obtain ⟨A', hA'⟩ := exists_actsOnTorusSpace hβ hM hq ht hP hH'
  have h : W * A' = A * W := InducesOnTorus.mul_eq_mul hβ hM hq ht hP hW hA' hA fun f hf => by
    have h1 := twistMap_intertwine hβ hM hq ht hP (sq r).symm hA₀ hr
      (mem_finiteHeckeCentralizer.1 hH') hf
    have h2 := scaleHom_comp_scalarTauWord (n := n) (q := r ^ 2) (e := 1) (v := v) r
      (FreeGroup.of 1) (r * c⁻¹) 1 H
    rwa [show scalarTauWord n (r ^ 2) 1 v r (FreeGroup.of 1)⁻¹
        (scaleHom (r * c⁻¹) 1 (tauWord n r v (FreeGroup.of 1) H)) = scaleHom (r * c⁻¹) 1 H by
      change scalarTauWord n (r ^ 2) 1 v r (FreeGroup.of 1)⁻¹
        (scaleHom (r * c⁻¹) 1 (scalarTauWord n (r ^ 2) 1 v r (FreeGroup.of 1) H)) = _
      rw [h2, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
      simp [modularImage, lowerLetter]] at h1
  have h' : X.val * A' = A * X.val := by rw [hX, smul_mul_assoc, mul_smul_comm, h]
  rwa [mul_assoc, ← h', Units.inv_mul_cancel_left]

include hβ hM hq ht hP in
/-- If two units realise two words on the elements that commute with the `T_i`, every word in
them realises the word in the two. -/
theorem actsOnTorusSpace_lift {w : Fin 2 → FreeGroup (Fin 2)}
    {X : Fin 2 → (Module.End K (TorusSpace n r v))ˣ}
    (hX : ∀ i, ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
      ActsOnTorusSpace (tauWord n r v (w i) H) ((X i).val * A * ((X i)⁻¹).val))
    (h : FreeGroup (Fin 2)) :
    ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
      ActsOnTorusSpace (tauWord n r v (FreeGroup.lift w h) H)
        ((FreeGroup.lift X h).val * A * ((FreeGroup.lift X h)⁻¹).val) := by
  induction h using FreeGroup.induction_on with
  | C1 =>
    intro H _ A hA
    simpa using hA
  | of i =>
    intro H hH A hA
    simpa using hX i H hH A hA
  | inv_of i ih =>
    intro H hH A hA
    simp only [map_inv, inv_inv, FreeGroup.lift_apply_of] at ih ⊢
    have hH' := tauWord_mem_finiteHeckeCentralizer (w i)⁻¹ hH
    obtain ⟨A', hA'⟩ := exists_actsOnTorusSpace hβ hM hq ht hP hH'
    have h1 := ih _ hH' A' hA'
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at h1
    rw [actsOnTorusSpace_unique hA h1, map_inv] at *
    simpa [mul_assoc] using hA'
  | mul b d hb hd =>
    intro H hH A hA
    have h1 := hb _ (tauWord_mem_finiteHeckeCentralizer _ hH) _ (hd H hH A hA)
    simpa [map_mul, mul_inv_rev, mul_assoc] using h1

end DAHA.TypeA

end
