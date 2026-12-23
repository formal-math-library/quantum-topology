/-
The term of moving perturbations is continuous in the frames and the connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Gluing.FamilyFieldMap

/-!
# Nearby terms of moving perturbations

Along a family of paths of frames at rest outside an interval the multipliers of the term beside
the moving Hessian are near those of one member, uniformly in the time, and the derivatives of two
gradients are Lipschitz in the supremum of the connection.  So in the operator norm of square mean
the term is near that of the member along a bounded path where the connection is near the path.

## Main results

* `FarTopology.InstantonClosed.Cylinder.eventually_norm_movingPathTerm_sub_le`: the term.
* `FarTopology.InstantonClosed.Cylinder.eventually_norm_movingPath_sub_le`: its extensions.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A continuous family of paths at rest outside an interval is near each member, uniformly. -/
theorem eventually_norm_sub_le_of_rest_outside {Y : Type*} [SeminormedAddCommGroup Y]
    {Z : ℝ → ℝ → M → Y} (hZ : Continuous fun p : (ℝ × ℝ) × M => Z p.1.1 p.1.2 p.2) {R : ℝ}
    (hl : ∀ s t, t ≤ -R → Z s t = Z s (-R)) (hr : ∀ s t, R ≤ t → Z s t = Z s R) (s₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ t x, ‖Z s t x - Z s₀ t x‖ ≤ ε := by
  set K : Set ℝ := insert (-R) (insert R (Icc (-R) R))
  have hf : Continuous fun q : ℝ × ℝ × M => ‖Z q.1 q.2.1 q.2.2 - Z s₀ q.2.1 q.2.2‖ :=
    ((hZ.comp (((continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))).sub (hZ.comp (((continuous_const.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))).norm
  have hloc := (((isCompact_Icc (a := -R) (b := R)).insert R |>.insert (-R)).prod
    (isCompact_univ (X := M))).eventually_forall_of_forall_eventually (x₀ := s₀)
    (P := fun s q => ‖Z s q.1 q.2 - Z s₀ q.1 q.2‖ < ε) fun q _ =>
      (hf.tendsto (s₀, q)).eventually (eventually_lt_nhds (by simpa using hε))
  have hsame : ∀ t, ∃ τ ∈ K, ∀ s, Z s t = Z s τ := fun t => by
    by_cases hlt : t ≤ -R
    · exact ⟨-R, mem_insert _ _, fun s => hl s t hlt⟩
    by_cases hrt : R ≤ t
    · exact ⟨R, mem_insert_of_mem _ (mem_insert _ _), fun s => hr s t hrt⟩
    exact ⟨t, mem_insert_of_mem _ (mem_insert_of_mem _
      ⟨(not_le.1 hlt).le, (not_le.1 hrt).le⟩), fun _ => rfl⟩
  refine hloc.mono fun s hs t x => ?_
  obtain ⟨τ, hτ, heq⟩ := hsame t
  rw [heq s, heq s₀]
  exact (hs (τ, x) ⟨hτ, trivial⟩).le

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] {e e' : OrientedFrame o}
  (P : PerturbationFamily e) (P' : PerturbationFamily e')

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- A product of three operators is near another if the factors are. -/
theorem norm_mul_mul_sub_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (O O' X X' I I' : End ℝ V) {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hO : ∀ v, ‖O v‖ ≤ A * ‖v‖) (hX : ∀ v, ‖X v‖ ≤ B * ‖v‖) (hX' : ∀ v, ‖X' v‖ ≤ B * ‖v‖)
    (hI' : ∀ v, ‖I' v‖ ≤ C * ‖v‖) (hdO : ∀ v, ‖O' v - O v‖ ≤ a * ‖v‖)
    (hdX : ∀ v, ‖X' v - X v‖ ≤ b * ‖v‖) (hdI : ∀ v, ‖I' v - I v‖ ≤ c * ‖v‖) (u : V) :
    ‖(O' * X' * I') u - (O * X * I) u‖ ≤ (a * B * C + A * b * C + A * B * c) * ‖u‖ := by
  rw [show (O' * X' * I') u - (O * X * I) u = (O' (X' (I' u)) - O (X' (I' u))) +
      O (X' (I' u) - X (I' u)) + O (X (I' u - I u)) by
    simp only [Module.End.mul_apply, map_sub]; abel]
  refine norm_add₃_le.trans ((add_le_add (add_le_add
    (((hdO _).trans (mul_le_mul_of_nonneg_left ((hX' _).trans
      (mul_le_mul_of_nonneg_left (hI' u) hB)) ha)))
    ((hO _).trans (mul_le_mul_of_nonneg_left ((hdX _).trans
      (mul_le_mul_of_nonneg_left (hI' u) hb)) hA)))
    ((hO _).trans (mul_le_mul_of_nonneg_left ((hX _).trans
      (mul_le_mul_of_nonneg_left (hdI u) hB)) hA))).trans_eq ?_)
  ring

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The components from a continuous family of frames depend continuously on it. -/
theorem continuous_transition_family (F : ℝ → ℝ → OrientedFrame o)
    (hF : ∀ a b, Continuous fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) :
    Continuous fun p : (ℝ × ℝ) × M => fun a b => (F p.1.1 p.1.2).transition e p.2 a b := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have hM : Continuous fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 :=
    continuous_pi fun i => continuous_pi fun j => hF i j
  simp only [fun (p : (ℝ × ℝ) × M) =>
    congrFun (inv_transition e (F p.1.1 p.1.2)).symm p.2, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_apply, smul_eq_mul]
  exact (hM.matrix_det.inv₀ fun p => (det_transition_pos e _ p.2).ne').mul
    (hM.matrix_adjugate.matrix_elem a b)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Near components of a form are those by near matrices of a near form. -/
theorem norm_matForm_matForm_sub_le {T T' : M → Matrix (Fin 3) (Fin 3) ℝ} {Tb Q τ : ℝ}
    (hTb : 0 ≤ Tb) (hτ : 0 ≤ τ) (hT : ∀ x a b, |T x a b| ≤ Tb)
    (hdT : ∀ x a b, |T' x a b - T x a b| ≤ τ) {A A' : Form M} (hA' : ∀ a x, ‖A' a x‖ ≤ Q)
    (hd : ∀ a x, ‖A' a x - A a x‖ ≤ τ) (a : Fin 3) (x : M) :
    ‖matForm T' A' a x - matForm T A a x‖ ≤ (3 * Q + 3 * Tb) * τ := by
  have h1 := norm_matForm_sub_le (T := T' - T) (A := 0) (A' := A') hτ hdT
    (fun i y => by simpa using hA' i y) a x
  have h2 := norm_matForm_sub_le (T := T) (A := A) (A' := A') hTb hT hd a x
  rw [show matForm T' A' a x - matForm T A a x =
      (matForm (T' - T) A' a x - matForm (T' - T) 0 a x) +
      (matForm T A' a x - matForm T A a x) by
    simp only [matForm, Pi.sub_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib,
      Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero]
    abel]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

omit [T2Space M] in
/-- Multiplications by near multipliers are near. -/
theorem norm_mulField_sub_le {Z Z' : M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z)
    (hZ' : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Z') {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x, ‖Z' x - Z x‖ ≤ τ) (v : PairFields e) :
    ‖mulField Z' hZ' v - mulField Z hZ v‖ ≤ τ * ‖v‖ :=
  norm_le_mul_of_pointwise hτ fun x => by
    show ‖(Z' x - Z x) (v x)‖ ≤ τ * ‖v x‖
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

variable (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {R : ℝ} (hl : ∀ s t, t ≤ -R → F s t = F s (-R)) (hr : ∀ s t, R ≤ t → F s t = F s R)

include hF hl hr

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- **The multipliers of nearby members are near** those of a member, with a bound at the member. -/
theorem eventually_multipliers_sub_le (s₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ t x, ‖fromGradient e (F s₀) t x‖ ≤ C ∧ ‖intoGradient e (F s₀) t x‖ ≤ C ∧
      ∀ a b, |(F s₀ t).transition e x a b| ≤ C) ∧
    ∀ τ > 0, ∀ᶠ s in 𝓝 s₀, ∀ t x, ‖driftTerm e (F s) t x - driftTerm e (F s₀) t x‖ ≤ τ ∧
      ‖fromGradient e (F s) t x - fromGradient e (F s₀) t x‖ ≤ τ ∧
      ‖intoGradient e (F s) t x - intoGradient e (F s₀) t x‖ ≤ τ ∧
      ∀ a b, |(F s t).transition e x a b - (F s₀ t).transition e x a b| ≤ τ := by
  have hFs := isSmoothFamily_transition_family (e := e) F hF
  obtain ⟨jD, -, jI, jO⟩ := contMDiff_familyMultipliers (e := e) F hF
  have hdl : ∀ s t, t ≤ -R → driftTerm e (F s) t = driftTerm e (F s) (-R) := fun s t ht =>
    ((driftTerm_eq_zero_of_ray (F s) (hFs s)).2 (hl s) t ht).trans
      ((driftTerm_eq_zero_of_ray (F s) (hFs s)).2 (hl s) _ le_rfl).symm
  have hdr : ∀ s t, R ≤ t → driftTerm e (F s) t = driftTerm e (F s) R := fun s t ht =>
    ((driftTerm_eq_zero_of_ray (F s) (hFs s)).1 (hr s) t ht).trans
      ((driftTerm_eq_zero_of_ray (F s) (hFs s)).1 (hr s) _ le_rfl).symm
  have hml := fun s t (ht : t ≤ -R) => frameMultipliers_congr (e := e) (F s) (hl s t ht)
  have hmr := fun s t (ht : R ≤ t) => frameMultipliers_congr (e := e) (F s) (hr s t ht)
  set T : ℝ → ℝ → M → Fin 3 → Fin 3 → ℝ := fun s t x a b => (F s t).transition e x a b with hTd
  have hTc : Continuous fun p : (ℝ × ℝ) × M => T p.1.1 p.1.2 p.2 :=
    continuous_transition_family F fun a b => (hF a b).continuous
  have hTl : ∀ s t, t ≤ -R → T s t = T s (-R) := fun s t ht => by simp only [hTd, hl s t ht]
  have hTr : ∀ s t, R ≤ t → T s t = T s R := fun s t ht => by simp only [hTd, hr s t ht]
  have hm := isSmoothFamily_multipliers (e := e) (F s₀) (hFs s₀)
  set R' := max R 0
  have hl' : ∀ {Y : Type} (Z : ℝ → ℝ → Y), (∀ s t, t ≤ -R → Z s t = Z s (-R)) →
      ∀ t, t ≤ -R' → Z s₀ t = Z s₀ (-R') := fun Z h t ht => by
    rw [h s₀ t (ht.trans (neg_le_neg (le_max_left _ _))), h s₀ _ (neg_le_neg (le_max_left _ _))]
  have hr' : ∀ {Y : Type} (Z : ℝ → ℝ → Y), (∀ s t, R ≤ t → Z s t = Z s R) →
      ∀ t, R' ≤ t → Z s₀ t = Z s₀ R' := fun Z h t ht => by
    rw [h s₀ t ((le_max_left _ _).trans ht), h s₀ _ (le_max_left _ _)]
  obtain ⟨Cb, hC0, hO⟩ := exists_norm_le_of_rays (Z := fromGradient e (F s₀))
    (ContMDiff.continuous hm.2.2.2) (le_max_right R 0)
    (hl' (fun s => fromGradient e (F s)) fun s t ht => (hml s t ht).2.2)
    (hr' (fun s => fromGradient e (F s)) fun s t ht => (hmr s t ht).2.2)
  obtain ⟨Ci, -, hI⟩ := exists_norm_le_of_rays (Z := intoGradient e (F s₀))
    (ContMDiff.continuous hm.2.2.1) (le_max_right R 0)
    (hl' (fun s => intoGradient e (F s)) fun s t ht => (hml s t ht).2.1)
    (hr' (fun s => intoGradient e (F s)) fun s t ht => (hmr s t ht).2.1)
  obtain ⟨Ct, -, hT⟩ := exists_norm_le_of_rays (Z := T s₀)
    (hTc.comp (f := fun p : ℝ × M => ((s₀, p.1), p.2))
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) (le_max_right R 0)
    (hl' T hTl) (hr' T hTr)
  have hentry : ∀ {f : Fin 3 → Fin 3 → ℝ} {c : ℝ}, ‖f‖ ≤ c → ∀ a b, |f a b| ≤ c :=
    fun {f c} h a b => le_trans (le_trans (norm_le_pi_norm (f a) b) (norm_le_pi_norm f a)) h
  refine ⟨max Cb (max Ci Ct), hC0.trans (le_max_left _ _), fun t x =>
    ⟨(hO t x).trans (le_max_left _ _), (hI t x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun a b => (hentry (hT t x) a b).trans ((le_max_right _ _).trans (le_max_right _ _))⟩,
    fun τ hτ => ?_⟩
  filter_upwards [eventually_norm_sub_le_of_rest_outside jD.continuous hdl hdr s₀ hτ,
    eventually_norm_sub_le_of_rest_outside jI.continuous (fun s t ht => (hml s t ht).2.1)
      (fun s t ht => (hmr s t ht).2.1) s₀ hτ,
    eventually_norm_sub_le_of_rest_outside jO.continuous (fun s t ht => (hml s t ht).2.2)
      (fun s t ht => (hmr s t ht).2.2) s₀ hτ,
    eventually_norm_sub_le_of_rest_outside hTc hTl hTr s₀ hτ] with s hD hI hO hT t x
  exact ⟨hD t x, hO t x, hI t x, hentry (hT t x)⟩

variable {η : ℝ → P.Element} {η' : ℝ → P'.Element} {N : ℝ} (hN : ∀ t, ‖η t‖ + ‖η' t‖ ≤ N)

include hN

/-- **The term is near that of a member** of a family at connections near a bounded path,
uniformly in the time. -/
theorem eventually_norm_movingPathTerm_sub_le {A₀ : ℝ → Form M} (hA₀ : ∀ t, IsConnection (A₀ t))
    {Ab : ℝ} (hAb : ∀ t i x, ‖A₀ t i x‖ ≤ Ab) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ s in 𝓝 s₀, ∀ (t : ℝ) {A : Form M} (hA : IsConnection A),
      (∀ i x, ‖A i x - A₀ t i x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖movingPathTerm P P' (F s) (isSmoothFamily_transition_family F hF s) η η' t hA u -
          movingPathTerm P P' (F s₀) (isSmoothFamily_transition_family F hF s₀) η η' t (hA₀ t) u‖ ≤
            ε * ‖u‖ := by
  obtain ⟨Mb, hMb, hb, hev⟩ := eventually_multipliers_sub_le (e := e) F hF hl hr s₀
  obtain ⟨Cb, hCb0, hbr⟩ := exists_norm_bracketMap_formField_sub_le (e := e)
  obtain ⟨C₂, hC₂, htwo⟩ := exists_norm_twoGradientTerm_sub_le P P'
  have hN0 : 0 ≤ N := le_trans (by positivity) (hN 0)
  set Q := max Ab 0 + 1
  have hQ : 0 ≤ Q := by positivity
  set c := C₂ * N
  have hc : 0 ≤ c := mul_nonneg hC₂ hN0
  set L := 3 * Q + 3 * Mb + 1
  have hL : 0 < L := by positivity
  set D := 1 + Cb + (c * (Mb + 1) + Mb * (c * L) * (Mb + 1) + Mb * c)
  have hD : 0 < D := by positivity
  set τ := min 1 (ε / D)
  have hτ : 0 < τ := lt_min one_pos (div_pos hε hD)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hev τ hτ] with s hs t A hA hd u
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hA₁ := isConnection_matForm (F s t) e hA
  have hA₀₁ := isConnection_matForm (F s₀ t) e (hA₀ t)
  have hd₁ : ∀ a x, ‖matForm ((F s t).transition e) A a x -
      matForm ((F s₀ t).transition e) (A₀ t) a x‖ ≤ L * τ := fun a x =>
    (norm_matForm_matForm_sub_le (T := (F s₀ t).transition e) (T' := (F s t).transition e)
      (Tb := Mb) (Q := Q) hMb hτ.le (fun y => (hb t y).2.2) (fun y => (hs t y).2.2.2)
      (fun i y => (norm_le_insert' _ (A₀ t i y)).trans (add_le_add
        ((hAb t i y).trans (le_max_left _ _)) ((hd i y).trans hτ1))) hd a x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ.le)
  have hX : ∀ {B : Form M} (hB : IsConnection B) v,
      ‖twoGradientTerm P P' (η t) (η' t) hB v‖ ≤ c * ‖v‖ := fun hB v =>
    (htwo _ _ hB hB v).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hN t) hC₂) (norm_nonneg v))
  have hdX : ∀ v, ‖twoGradientTerm P P' (η t) (η' t) hA₁ v -
      twoGradientTerm P P' (η t) (η' t) hA₀₁ v‖ ≤ c * (L * τ) * ‖v‖ := fun v =>
    ((htwo _ _ hA₀₁ hA₁ v).2 _ (mul_pos hL hτ) hd₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN t) hC₂) (mul_pos hL hτ).le)
      (norm_nonneg v))
  have hm := fun r => isSmoothFamily_multipliers (e := e) (F r)
    (isSmoothFamily_transition_family F hF r)
  have hI' : ∀ v : PairFields e, ‖mulField (e := e) _ (contMDiff_slice (hm s).2.2.1 t) v‖ ≤
      (Mb + 1) * ‖v‖ := norm_mulField_le _ (by positivity)
    fun x => (norm_le_insert' _ (intoGradient e (F s₀) t x)).trans
      (add_le_add (hb t x).2.1 (((hs t x).2.2.1).trans hτ1))
  have h1 := norm_mulField_sub_le (e := e) (contMDiff_slice (hm s₀).1 t)
    (contMDiff_slice (hm s).1 t) hτ.le (fun x => (hs t x).1) u
  have h2 := hbr (hA₀ t) hA τ hd u hτ.le
  have h3 := norm_mul_mul_sub_le (mulField (e := e) _ (contMDiff_slice (hm s₀).2.2.2 t))
    (mulField _ (contMDiff_slice (hm s).2.2.2 t)) (twoGradientTerm P P' (η t) (η' t) hA₀₁)
    (twoGradientTerm P P' (η t) (η' t) hA₁)
    (mulField _ (contMDiff_slice (hm s₀).2.2.1 t)) (mulField _ (contMDiff_slice (hm s).2.2.1 t))
    hτ.le (b := c * (L * τ)) (mul_nonneg hc (mul_pos hL hτ).le) hMb hc
    (norm_mulField_le _ hMb fun x => (hb t x).1) (hX hA₀₁) (hX hA₁) hI'
    (norm_mulField_sub_le _ _ hτ.le fun x => (hs t x).2.1) hdX
    (norm_mulField_sub_le _ _ hτ.le fun x => (hs t x).2.2.1) u
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply] at h3
  simp only [movingPathTerm, LinearMap.neg_apply, LinearMap.add_apply, Module.End.mul_apply]
  rw [neg_sub_neg, norm_sub_rev, add_sub_add_comm, add_sub_add_comm]
  refine norm_add₃_le.trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
  calc _ = D * τ := by simp only [D]; ring
    _ ≤ D * (ε / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le
    _ = ε := mul_div_cancel₀ _ hD.ne'

/-- **The extensions of the terms along nearby paths are near.** -/
theorem eventually_norm_movingPath_sub_le {A₀ : ℝ → Form M} (hA₀ : ∀ t, IsConnection (A₀ t))
    {Ab : ℝ} (hAb : ∀ t i x, ‖A₀ t i x‖ ≤ Ab) {s₀ : ℝ}
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' (F s₀)
      (isSmoothFamily_transition_family F hF s₀) η η' t (hA₀ t)) B₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ s in 𝓝 s₀, ∀ (A : ℝ → Form M) (hA : ∀ t, IsConnection (A t)),
      (∀ t i x, ‖A t i x - A₀ t i x‖ ≤ ρ) →
      ∀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P' (F s)
          (isSmoothFamily_transition_family F hF s) η η' t (hA t)) B → ‖B - B₀‖ ≤ ε := by
  obtain ⟨ρ, hρ, h⟩ :=
    eventually_norm_movingPathTerm_sub_le P P' F hF hl hr hN hA₀ hAb s₀ hε
  refine ⟨ρ, hρ, h.mono fun s hs A hA hd B hB => (BoundedContinuousFunction.norm_le hε.le).2
    fun t => norm_le_of_forall_coe hε.le fun u => ?_⟩
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_apply, hB.apply_coe, hB₀.apply_coe,
    ← Completion.coe_sub, Completion.norm_coe]
  exact hs t (hA t) (hd t) u

end FarTopology.InstantonClosed.Cylinder

end
