/-
Products of integrals of kernels on two blocks of entries.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.PowerKernel
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Products of kernels

A division of the entries of `N ^ m` into `a` and `b` entries turns a product of the integrals of
two kernels against the fields of the two blocks into the integral of one kernel, the signed
product of the pull-backs, against all the fields.

## Main results

* `BVBFV.isSmoothKernel_productKernel`: the product of smooth kernels is smooth.
* `BVBFV.exists_productKernel_value`: its integral is the product of the integrals.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {a b m p q : ℕ}

/-- The entries of the first block. -/
def blockLeft (e : Fin a ⊕ Fin b ≃ Fin m) : PowerVector n m →L[ℝ] PowerVector n a :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (e (Sum.inl k))

/-- The entries of the second block. -/
def blockRight (e : Fin a ⊕ Fin b ≃ Fin m) : PowerVector n m →L[ℝ] PowerVector n b :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (e (Sum.inr k))

/-- A multiple of the product of kernels pulled back from two blocks of entries. -/
def productKernel (e : Fin a ⊕ Fin b ≃ Fin m) (c : ℝ)
    (γ : (Fin a → P.N) → PowerVector n a [⋀^Fin p]→L[ℝ] ℝ)
    (δ : (Fin b → P.N) → PowerVector n b [⋀^Fin q]→L[ℝ] ℝ) (y : Fin m → P.N) :
    PowerVector n m [⋀^Fin (p + q)]→L[ℝ] ℝ :=
  c • Manifold.wedgeAt ((γ fun k => y (e (Sum.inl k))).compContinuousLinearMap (blockLeft e))
    ((δ fun k => y (e (Sum.inr k))).compContinuousLinearMap (blockRight e))

/-- **The product of smooth kernels is smooth.** -/
theorem isSmoothKernel_productKernel (e : Fin a ⊕ Fin b ≃ Fin m) (c : ℝ)
    {γ : (Fin a → P.N) → PowerVector n a [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    {δ : (Fin b → P.N) → PowerVector n b [⋀^Fin q]→L[ℝ] ℝ} (hδ : IsSmoothKernel δ) :
    IsSmoothKernel (productKernel e c γ δ) := by
  intro x
  obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ)
    (E := PowerVector n m) (p := p) (q := q)
  have hL : ContDiffOn ℝ ∞ (fun u : PowerVector n m =>
      (kernelInChart γ (fun k => x (e (Sum.inl k))) (blockLeft e u)).compContinuousLinearMap
        (blockLeft e)) (powerTarget x) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (blockLeft e) :
      (PowerVector n a [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] PowerVector n m [⋀^Fin p]→L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hγ fun k => x (e (Sum.inl k))).comp ((blockLeft e).contDiff.contDiffOn (s := powerTarget x)) fun u hu k => hu _)
  have hR : ContDiffOn ℝ ∞ (fun u : PowerVector n m =>
      (kernelInChart δ (fun k => x (e (Sum.inr k))) (blockRight e u)).compContinuousLinearMap
        (blockRight e)) (powerTarget x) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (blockRight e) :
      (PowerVector n b [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] PowerVector n m [⋀^Fin q]→L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hδ fun k => x (e (Sum.inr k))).comp ((blockRight e).contDiff.contDiffOn (s := powerTarget x)) fun u hu k => hu _)
  refine (((B.contDiff.comp_contDiffOn hL).clm_apply hR).const_smul c).congr fun u _ => ?_
  show _ = c • B _ _
  rw [hB]
  set T : PowerVector n m →L[ℝ] PowerVector n m := ContinuousLinearMap.pi fun v =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) (x v) (powerPoint x u v) (powerPoint x u v)).comp
        (ContinuousLinearMap.proj v)
  show (productKernel e c γ δ (powerPoint x u)).compContinuousLinearMap T = _
  refine Eq.trans (?_ : _ = c • (Manifold.wedgeAt
      ((γ fun k => powerPoint x u (e (Sum.inl k))).compContinuousLinearMap (blockLeft e))
      ((δ fun k => powerPoint x u (e (Sum.inr k))).compContinuousLinearMap
        (blockRight e))).compContinuousLinearMap T) ?_
  · rfl
  · rw [← Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap]
    rfl

/-- An arrangement of the arguments multiplies a product by a sign. -/
theorem exists_sign_wedgeValue_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M N : ℕ} (τ : Fin M ≃ Fin N) :
    ∃ s : ℝ, s * s = 1 ∧ ∀ (l : List (HomForm V)) (u : Fin N → V),
      wedgeValue l (u ∘ ⇑τ) = s * wedgeValue l u := by
  obtain rfl : M = N := by simpa using Fintype.card_congr τ
  refine ⟨((Equiv.Perm.sign τ : ℤ) : ℝ), Manifold.WedgeAlgebra.sign_mul_sign τ, fun l u => ?_⟩
  by_cases h : degreeSum l = M
  · subst h
    rw [wedgeValue_eq_wedgeList l rfl, wedgeValue_eq_wedgeList l rfl]
    exact ((wedgeList l).toAlternatingMap.map_perm u τ).trans
      (by rw [Units.smul_def, zsmul_eq_mul]; rfl)
  · rw [wedgeValue_of_degreeSum_ne h, wedgeValue_of_degreeSum_ne h, mul_zero]

/-- The coordinates of `N ^ m` as those of the first block followed by those of the second. -/
def blockIndex (n : ℕ) (e : Fin a ⊕ Fin b ≃ Fin m) :
    Fin (0 * (n + 1) + m * n) ≃ Fin (0 * (n + 1) + a * n + (0 * (n + 1) + b * n)) :=
  (powerIndex n m).trans <| (Equiv.prodCongr e.symm (Equiv.refl _)).trans <|
    (Equiv.sumProdDistrib _ _ _).trans <|
      (Equiv.sumCongr (powerIndex n a).symm (powerIndex n b).symm).trans finSumFinEquiv

/-- The frame of `N ^ m` is made of the frames of the blocks. -/
theorem powerFrame_block (e : Fin a ⊕ Fin b ≃ Fin m) (c y : Fin m → P.N) :
    (fun x => (blockLeft e (powerFrame c y x), blockRight e (powerFrame c y x))) =
      Fin.append
          (fun x => (powerFrame (fun k => c (e (Sum.inl k))) (fun k => y (e (Sum.inl k))) x,
            (0 : PowerVector n b)))
          (fun x => ((0 : PowerVector n a),
            powerFrame (fun k => c (e (Sum.inr k))) (fun k => y (e (Sum.inr k))) x)) ∘
        ⇑(blockIndex n e) := by
  funext x
  obtain ⟨⟨v, r⟩, rfl⟩ := (powerIndex n m).symm.surjective x
  obtain ⟨s, rfl⟩ := e.surjective v
  rcases s with k | k
  · have hx : blockIndex n e ((powerIndex n m).symm (e (Sum.inl k), r)) =
        Fin.castAdd _ ((powerIndex n a).symm (k, r)) := by
      simp [blockIndex]
    rw [Function.comp_apply, hx, Fin.append_left]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j = k
      · subst hj
        simp [blockLeft, powerFrame]
      · simp [blockLeft, powerFrame, hj]
    · simp [blockRight, powerFrame]
  · have hx : blockIndex n e ((powerIndex n m).symm (e (Sum.inr k), r)) =
        Fin.natAdd _ ((powerIndex n b).symm (k, r)) := by
      simp [blockIndex]
    rw [Function.comp_apply, hx, Fin.append_right]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [blockLeft, powerFrame]
    · by_cases hj : j = k
      · subst hj
        simp [blockRight, powerFrame]
      · simp [blockRight, powerFrame, hj]

/-- The factor in front and the fields of one block, as labels. -/
def blockLabels {k : ℕ} (j₀ : Fin 2) (σ : Fin k → Fin m) : List (Fin 2 ⊕ Fin m) :=
  Sum.inl j₀ :: (List.finRange k).map fun x => Sum.inr (σ x)

/-- Two blocks of labels are all labels. -/
theorem perm_blockLabels (e : Fin a ⊕ Fin b ≃ Fin m) :
    List.Perm (Sum.inl 0 :: Sum.inl 1 :: (List.finRange m).map Sum.inr)
      (blockLabels 0 (fun x => e (Sum.inl x)) ++ blockLabels 1 fun x => e (Sum.inr x)) := by
  refine List.Perm.cons _ ?_
  refine List.Perm.trans (List.Perm.cons _ ?_) List.perm_middle.symm
  rw [show ((List.finRange a).map fun x => (Sum.inr (e (Sum.inl x)) : Fin 2 ⊕ Fin m)) ++
      (List.finRange b).map (fun x => Sum.inr (e (Sum.inr x))) =
    ((List.finRange a).map (fun x => e (Sum.inl x)) ++
      (List.finRange b).map fun x => e (Sum.inr x)).map Sum.inr by simp [Function.comp_def]]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).2 fun v => ?_)
  · refine List.Nodup.append ((List.nodup_finRange a).map fun x y h => by simpa using h)
      ((List.nodup_finRange b).map fun x y h => by simpa using h) fun v hv hv' => ?_
    simp only [List.mem_map, List.mem_finRange, true_and] at hv hv'
    obtain ⟨x, rfl⟩ := hv
    obtain ⟨y, hy⟩ := hv'
    simp at hy
  · simp only [List.mem_finRange, List.mem_append, List.mem_map, true_and, true_iff]
    obtain ⟨s | s, rfl⟩ := e.surjective v
    exacts [Or.inl ⟨s, rfl⟩, Or.inr ⟨s, rfl⟩]

/-- **The coefficient of a product kernel** is, up to one sign, the product of the
coefficients. -/
theorem exists_sign_kernelCoeff (e : Fin a ⊕ Fin b ≃ Fin m)
    (i : Fin m → (boundaryFields P).Index) (p q : ℕ)
    (hA : p + ∑ k, boundaryDegree (i (e (Sum.inl k))) = 0 * (n + 1) + a * n)
    (hB : q + ∑ k, boundaryDegree (i (e (Sum.inr k))) = 0 * (n + 1) + b * n) :
    ∃ s : ℝ, s * s = 1 ∧ ∀ (c : ℝ) (γ : (Fin a → P.N) → PowerVector n a [⋀^Fin p]→L[ℝ] ℝ)
      (δ : (Fin b → P.N) → PowerVector n b [⋀^Fin q]→L[ℝ] ℝ)
      (β : ∀ k, (boundaryFields P).space (i k)) (x : Fin m → P.N) (u : PowerVector n m),
      kernelCoeff i (productKernel e c γ δ) β x u = c * s *
        (kernelCoeff (fun k => i (e (Sum.inl k))) γ (fun k => β (e (Sum.inl k)))
            (fun k => x (e (Sum.inl k))) (blockLeft e u) *
          kernelCoeff (fun k => i (e (Sum.inr k))) δ (fun k => β (e (Sum.inr k)))
            (fun k => x (e (Sum.inr k))) (blockRight e u)) := by
  let d : Fin 2 ⊕ Fin m → ℕ := Sum.elim ![p, q] fun k => boundaryDegree (i k)
  obtain ⟨c₁, hc₁, hperm⟩ := exists_sign_wedgeValue_perm (V := PowerVector n m)
    (perm_blockLabels (a := a) (b := b) e) d
  obtain ⟨c₂, hc₂, harr⟩ := exists_sign_wedgeValue_equiv
    (V := PowerVector n a × PowerVector n b) (blockIndex n e)
  refine ⟨c₁ * c₂, by linear_combination c₂ * c₂ * hc₁ + hc₂, fun c γ δ β x u => ?_⟩
  set y := powerPoint x u with hy
  set A : HomForm (PowerVector n a) := ⟨p, γ fun k => y (e (Sum.inl k))⟩
  set B : HomForm (PowerVector n b) := ⟨q, δ fun k => y (e (Sum.inr k))⟩
  set LA := A :: List.ofFn (fieldAt (fun k => i (e (Sum.inl k))) (fun k => β (e (Sum.inl k)))
    fun k => y (e (Sum.inl k)))
  set LB := B :: List.ofFn (fieldAt (fun k => i (e (Sum.inr k))) (fun k => β (e (Sum.inr k)))
    fun k => y (e (Sum.inr k)))
  let f : ∀ j, PowerVector n m [⋀^Fin (d j)]→L[ℝ] ℝ := fun j => match j with
    | Sum.inl ⟨0, _⟩ => A.2.compContinuousLinearMap (blockLeft e)
    | Sum.inl ⟨1, _⟩ => B.2.compContinuousLinearMap (blockRight e)
    | Sum.inr k => (fieldValue (i k) (β k) (y k)).compContinuousLinearMap
        (ContinuousLinearMap.proj k)
  have h1 : ((blockLabels (0 : Fin 2) fun k => e (Sum.inl k)) ++
        blockLabels 1 fun k => e (Sum.inr k)).map (fun j => (⟨d j, f j⟩ : HomForm (PowerVector n m))) =
      (LA.map (fun w : HomForm (PowerVector n a) =>
          (⟨w.1, w.2.compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ (PowerVector n a) (PowerVector n b))⟩ :
          HomForm (PowerVector n a × PowerVector n b))) ++
        LB.map (fun w : HomForm (PowerVector n b) =>
          (⟨w.1, w.2.compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ (PowerVector n a) (PowerVector n b))⟩ :
          HomForm (PowerVector n a × PowerVector n b)))).map
        fun w : HomForm (PowerVector n a × PowerVector n b) =>
          (⟨w.1, w.2.compContinuousLinearMap ((blockLeft e).prod (blockRight e))⟩ :
          HomForm (PowerVector n m)) := by
    simp only [LA, LB]
    rw [show fieldAt (fun k => i (e (Sum.inl k))) (fun k => β (e (Sum.inl k)))
        (fun k => y (e (Sum.inl k))) = fun k => _ from funext (fieldAt_eq _ _ _),
      show fieldAt (fun k => i (e (Sum.inr k))) (fun k => β (e (Sum.inr k)))
        (fun k => y (e (Sum.inr k))) = fun k => _ from funext (fieldAt_eq _ _ _)]
    simp only [blockLabels, List.map_append, List.map_cons, List.map_map, List.ofFn_eq_map,
      Function.comp_def]
    rfl
  have h2 : ((Sum.inl 0 :: Sum.inl 1 :: (List.finRange m).map Sum.inr : List (Fin 2 ⊕ Fin m))).map
        (fun j => (⟨d j, f j⟩ : HomForm (PowerVector n m))) =
      (⟨p, A.2.compContinuousLinearMap (blockLeft e)⟩ : HomForm (PowerVector n m)) ::
        ⟨q, B.2.compContinuousLinearMap (blockRight e)⟩ :: List.ofFn (fieldAt i β y) := by
    rw [show fieldAt i β y = fun k => _ from funext (fieldAt_eq i β y)]
    simp only [List.map_cons, List.map_map, List.ofFn_eq_map, Function.comp_def]
    rfl
  have hdA : degreeSum LA = 0 * (n + 1) + a * n := by
    show p + degreeSum _ = _
    rw [degreeSum_fieldAt, hA]
  have hdB : degreeSum LB = 0 * (n + 1) + b * n := by
    show q + degreeSum _ = _
    rw [degreeSum_fieldAt, hB]
  calc kernelCoeff i (productKernel e c γ δ) β x u
      = c * wedgeValue (⟨p + q, Manifold.wedgeAt (A.2.compContinuousLinearMap (blockLeft e))
          (B.2.compContinuousLinearMap (blockRight e))⟩ :: List.ofFn (fieldAt i β y)) (powerFrame x y) :=
        wedgeValue_smul [] _ c _ _
    _ = c * (c₁ * wedgeValue (LA.map (fun w : HomForm (PowerVector n a) =>
          (⟨w.1, w.2.compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ (PowerVector n a) (PowerVector n b))⟩ :
          HomForm (PowerVector n a × PowerVector n b))) ++
          LB.map (fun w : HomForm (PowerVector n b) =>
            (⟨w.1, w.2.compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ (PowerVector n a) (PowerVector n b))⟩ :
          HomForm (PowerVector n a × PowerVector n b))))
          (fun z => (blockLeft e (powerFrame x y z), blockRight e (powerFrame x y z)))) := by
        congr 1
        refine (wedgeValue_wedgeAt_cons ⟨p, A.2.compContinuousLinearMap (blockLeft e)⟩
          ⟨q, B.2.compContinuousLinearMap (blockRight e)⟩ _ _).trans ?_
        rw [← h2, hperm f, h1]
        exact congrArg _ (wedgeValue_map_comp _ _ _)
    _ = _ := by
        rw [powerFrame_block, harr, wedgeValue_fst_snd LA LB hdA hdB]
        show c * (c₁ * (c₂ * (_ * _))) = c * (c₁ * c₂) * _
        simp only [kernelCoeff, LA, LB, A, B, hy]
        rw [mul_assoc c, mul_assoc c₁]
        rfl

/-- The weight is multiplicative over the blocks. -/
theorem powerWeight_block (e : Fin a ⊕ Fin b ≃ Fin m) (x : Fin m → P.N) (u : PowerVector n m) :
    powerWeight x u =
      powerWeight (fun k => x (e (Sum.inl k))) (blockLeft e u) *
        powerWeight (fun k => x (e (Sum.inr k))) (blockRight e u) := by
  simp only [powerWeight, ← e.prod_comp, Fintype.prod_sum_type]
  exact mul_mul_mul_comm _ _ _ _

/-- Lebesgue measure of the entries is the product over the blocks. -/
theorem setIntegral_block (e : Fin a ⊕ Fin b ≃ Fin m) (s : Set (PowerVector n a))
    (t : Set (PowerVector n b)) (g : PowerVector n a → ℝ) (h : PowerVector n b → ℝ) :
    ∫ u in (fun u => (blockLeft e u, blockRight e u)) ⁻¹' s ×ˢ t,
        g (blockLeft e u) * h (blockRight e u) = (∫ v in s, g v) * ∫ w in t, h w := by
  set E : Fin m → Type := fun _ => EuclideanSpace ℝ (Fin n)
  have h1 := (volume_measurePreserving_piCongrLeft E e).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun x => E (e x))
  have h3 := h1.trans (μb := volume) h2
  have hpre := h3.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun w => g w.1 * h w.2) (s ×ˢ t)
  rw [Measure.volume_eq_prod, setIntegral_prod_mul] at hpre
  exact hpre

/-- The integral over a product of charts factors. -/
theorem kernelTerm_productKernel (e : Fin a ⊕ Fin b ≃ Fin m)
    {i : Fin m → (boundaryFields P).Index} {c s : ℝ} (hcs : c * s = 1)
    {γ : (Fin a → P.N) → PowerVector n a [⋀^Fin p]→L[ℝ] ℝ}
    {δ : (Fin b → P.N) → PowerVector n b [⋀^Fin q]→L[ℝ] ℝ}
    {β : ∀ k, (boundaryFields P).space (i k)} (x : Fin m → P.N)
    (h : ∀ u, kernelCoeff i (productKernel e c γ δ) β x u = c * s *
      (kernelCoeff (fun k => i (e (Sum.inl k))) γ (fun k => β (e (Sum.inl k)))
          (fun k => x (e (Sum.inl k))) (blockLeft e u) *
        kernelCoeff (fun k => i (e (Sum.inr k))) δ (fun k => β (e (Sum.inr k)))
          (fun k => x (e (Sum.inr k))) (blockRight e u))) :
    kernelTerm i (productKernel e c γ δ) β x =
      kernelTerm (fun k => i (e (Sum.inl k))) γ (fun k => β (e (Sum.inl k)))
          (fun k => x (e (Sum.inl k))) *
        kernelTerm (fun k => i (e (Sum.inr k))) δ (fun k => β (e (Sum.inr k)))
          (fun k => x (e (Sum.inr k))) := by
  have hset : powerTarget x = (fun u : PowerVector n m => (blockLeft e u, blockRight e u)) ⁻¹'
      (powerTarget fun k => x (e (Sum.inl k))) ×ˢ powerTarget fun k => x (e (Sum.inr k)) := by
    ext u
    refine ⟨fun hu => ⟨fun k => hu _, fun k => hu _⟩, fun hu v => ?_⟩
    obtain ⟨k | k, rfl⟩ := e.surjective v
    exacts [hu.1 k, hu.2 k]
  unfold kernelTerm
  rw [hset, ← setIntegral_block e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show powerWeight x u * kernelCoeff i (productKernel e c γ δ) β x u = _
  rw [powerWeight_block e x u, h, hcs, one_mul, mul_mul_mul_comm]

/-- **The integral of a product kernel**: for a sign which depends only on the degrees it is the
product of the two integrals. -/
theorem exists_productKernel_value (e : Fin a ⊕ Fin b ≃ Fin m)
    (i : Fin m → (boundaryFields P).Index) (p q : ℕ)
    (hA : p + ∑ k, boundaryDegree (i (e (Sum.inl k))) = 0 * (n + 1) + a * n)
    (hB : q + ∑ k, boundaryDegree (i (e (Sum.inr k))) = 0 * (n + 1) + b * n) :
    ∃ c : ℝ, ∀ (γ : (Fin a → P.N) → PowerVector n a [⋀^Fin p]→L[ℝ] ℝ)
      (δ : (Fin b → P.N) → PowerVector n b [⋀^Fin q]→L[ℝ] ℝ)
      (β : ∀ k, (boundaryFields P).space (i k)),
      powerKernelValue i (productKernel e c γ δ) β =
        powerKernelValue (fun k => i (e (Sum.inl k))) γ (fun k => β (e (Sum.inl k))) *
          powerKernelValue (fun k => i (e (Sum.inr k))) δ (fun k => β (e (Sum.inr k))) := by
  obtain ⟨s, hs, h⟩ := exists_sign_kernelCoeff e i p q hA hB
  refine ⟨s, fun γ δ β => ?_⟩
  simp only [powerKernelValue]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl P.N)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) (fun x => ?_) fun x _ =>
      kernelTerm_productKernel e hs x fun u => h s γ δ β x u
  simp only [Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun hx => ⟨fun k => hx _, fun k => hx _⟩, fun hx v => ?_⟩
  obtain ⟨k | k, rfl⟩ := e.surjective v
  exacts [hx.1 k, hx.2 k]

end BVBFV
