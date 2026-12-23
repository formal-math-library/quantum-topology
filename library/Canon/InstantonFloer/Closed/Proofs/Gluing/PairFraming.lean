/-
The framing of the glued border along glued pairs of trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedNear

/-!
# The glued border frames along glued pairs

Along a regular trajectory of index two the two equations of the pieces frame the operator as
soon as they see both lines of kernel, and the late ends of trajectories near two pieces are near
the end of the second piece.

* `FarTopology.InstantonClosed.isFraming_of_injective_kernel`: equations which see the kernel.
* `FarTopology.InstantonClosed.linearizedOperator_orientation_onto`: regular trajectories.
* `FarTopology.InstantonClosed.eventually_isPathFraming_gluedPair`: the framing.
* `FarTopology.InstantonClosed.eventually_norm_gluedPair_end_le`: the ends.
* `FarTopology.InstantonClosed.eventually_isPathSign_gluedPair_regular`: framing and sign.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Filter UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- **Equations frame an operator which is onto** as soon as they are injective on a part of its
kernel of their number of dimensions, and on the whole kernel. -/
theorem isFraming_of_injective_kernel {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hlin : IsLinearMap ℝ fun u : U0 => D u) {b : Border U T} (hm : b.m = 0)
    (hQ0 : ∀ i, (fun u => b.Q u i) ∈ Q0) (hadd : ∀ u ∈ U0, ∀ v ∈ U0, b.Q (u + v) = b.Q u + b.Q v)
    (hsmul : ∀ (c : ℝ), ∀ u ∈ U0, b.Q (c • u) = c • b.Q u) {v : Fin b.n → U}
    (hv : ∀ i, v i ∈ U0) (hind : LinearIndependent ℝ v) (hDv : ∀ i, D (v i) = 0)
    (hon : ∀ f ∈ T0, ∃ u ∈ U0, D u = f)
    (hinj : ∀ u ∈ U0, D u = 0 → b.Q u = 0 → u = 0) : b.IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  change m = 0 at hm
  subst hm
  change ∀ u ∈ U0, D u = 0 → Q u = 0 → u = 0 at hinj
  change ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v at hadd
  change ∀ (c : ℝ), ∀ u ∈ U0, Q (c • u) = c • Q u at hsmul
  let V : (Fin n → ℝ) →ₗ[ℝ] U0 := Fintype.linearCombination ℝ fun i => (⟨v i, hv i⟩ : U0)
  let QL : U0 →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u => Q u
      map_add' := fun u w => hadd _ u.2 _ w.2
      map_smul' := fun c u => hsmul c _ u.2 }
  have hDV : ∀ z, D (V z) = 0 := fun z => by
    show hlin.mk' _ (V z) = 0
    rw [show V z = ∑ i, z i • (⟨v i, hv i⟩ : U0) by simp [V, Fintype.linearCombination_apply],
      map_sum, Finset.sum_eq_zero]
    intro i _
    rw [map_smul]
    simp [IsLinearMap.mk'_apply, hDv]
  have hL : Function.Surjective (QL ∘ₗ V) := LinearMap.injective_iff_surjective.1 <|
    (injective_iff_map_eq_zero (QL ∘ₗ V)).2 fun z hz => funext fun i =>
      Fintype.linearIndependent_iff.1 hind z (by
        have h := hinj _ (V z).2 (hDV z) hz
        simpa [V, Fintype.linearCombination_apply] using h) i
  refine ⟨fun j => j.elim0, hQ0, hadd, hsmul, fun f hf y => ?_⟩
  obtain ⟨u₀, hu₀, hDu₀⟩ := hon f hf
  obtain ⟨z, hz⟩ := hL (y - Q u₀)
  replace hz : Q (V z) = y - Q u₀ := hz
  have hsum : D (u₀ + V z) = f := by
    have h := hlin.map_add ⟨u₀, hu₀⟩ (V z)
    simpa [hDu₀, hDV] using h
  have hQsum : Q (u₀ + V z) = y := by rw [hadd _ hu₀ _ (V z).2, hz, add_sub_cancel]
  have hu : u₀ + (V z : U) ∈ U0 := U0.add_mem hu₀ (V z).2
  have hext : ∀ x : U × (Fin 0 → ℝ), Border.extend D ψ Q N x = (D x.1, Q x.1) := fun x => by
    simp [Border.extend, Matrix.mulVec_empty]
  refine ⟨(u₀ + V z, 0), ⟨hu, (hext _).trans (Prod.ext hsum hQsum)⟩, fun x hx => ?_⟩
  obtain ⟨hxu, hxe⟩ := hx
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 ((hext x).symm.trans hxe)
  simp only at hx1 hx2
  have hd := U0.sub_mem hxu hu
  refine sub_eq_zero.1 (hinj _ hd ?_ ?_)
  · have h := hlin.map_add ⟨_, hd⟩ ⟨_, hu⟩
    simpa [hx1, hsum] using h
  · have h := hadd _ hd _ hu
    rw [sub_add_cancel, hx2, hQsum] at h
    simpa using h.symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β γ : Form M} {A B : ℝ → Form M}
  {a b : ℝ → ℝ} {E : ℝ → ℝ → Form M}

/-- **The operator along a regular trajectory on the sections of the orientations**: it is onto
and its kernel there decays. -/
theorem linearizedOperator_orientation_onto {hα : IsConnection α} {hβ : IsConnection β}
    (h : IsFlowLine P π α β A) (hreg : IsRegular P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    (∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
        linearizedOperator P π A u = f) ∧
      ∀ u ∈ orientationSubmodule e, linearizedOperator P π A u = 0 → u ∈ sections e := by
  obtain ⟨K, B, hK, hBs, hD, κ, hκ, C, -, hp, hm⟩ := exists_linearizedData hα h hα hβ
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hα hβ hinjβ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hα hα hinjα
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian hα hβ hinjβ hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian hα hα hinjα hBm
  have htop := rightHandSides_eq_top_of_isRegular hα h hα hβ hreg hinjα hinjβ hK hBs hD hκ hp hm
  refine ⟨fun f hf => ?_, fun u hu hu0 => ?_⟩
  · rw [← SetLike.mem_coe, coe_orientationSubmodule] at hf
    obtain ⟨u, hu, hDu⟩ :=
      exists_orientation_preimage hK hD hκ (hp Bp hBp) (hm Bm hBm) hgp hgm htop hf
    exact ⟨u, by rwa [← SetLike.mem_coe, coe_orientationSubmodule], hDu⟩
  · rw [← SetLike.mem_coe, coe_orientationSubmodule] at hu
    exact orientation_kernel_mem_sections hK hD hκ (hm Bm hBm) hgm hu hu0

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- The equations of two borders with one equation each, moved to two times. -/
theorem gluedBorder_two {x₁ x₂ : Border (PairPath M) (PairPath M)} {L₁ L₂ : ℝ → Pair M → Pair M}
    (hx₁ : IsPathFraming e L₁ x₁) (hx₂ : IsPathFraming e L₂ x₂) (hm₁ : x₁.m = 0)
    (hn₁ : x₁.n = 1) (hm₂ : x₂.m = 0) (hn₂ : x₂.n = 1) (p : ℝ × ℝ) :
    (gluedBorder x₂ x₁ p).m = 0 ∧ (gluedBorder x₂ x₁ p).n = 2 ∧
      (∀ i, (fun u => (gluedBorder x₂ x₁ p).Q u i) ∈ evalForms M) ∧
      (∀ u ∈ orientationSubmodule e, ∀ v ∈ orientationSubmodule e,
        (gluedBorder x₂ x₁ p).Q (u + v) = (gluedBorder x₂ x₁ p).Q u + (gluedBorder x₂ x₁ p).Q v) ∧
      (∀ (c : ℝ), ∀ u ∈ orientationSubmodule e,
        (gluedBorder x₂ x₁ p).Q (c • u) = c • (gluedBorder x₂ x₁ p).Q u) ∧
      ∀ u, (gluedBorder x₂ x₁ p).Q u = 0 →
        (∀ i, x₂.Q (shift (-p.1) u) i = 0) ∧ ∀ i, x₁.Q (shift (-p.2) u) i = 0 := by
  obtain ⟨m₁, n₁, ψ₁, Q₁, N₁⟩ := x₁
  obtain ⟨m₂, n₂, ψ₂, Q₂, N₂⟩ := x₂
  change m₁ = 0 at hm₁
  change n₁ = 1 at hn₁
  change m₂ = 0 at hm₂
  change n₂ = 1 at hn₂
  subst hm₁ hn₁ hm₂ hn₂
  obtain ⟨-, -, he₁, ha₁, hs₁, -⟩ := hx₁
  obtain ⟨-, -, he₂, ha₂, hs₂, -⟩ := hx₂
  refine ⟨rfl, rfl, fun (i : Fin (1 + 1)) => ?_, fun u hu v hv => ?_, fun c u hu => ?_,
    fun u hu => ?_⟩
  · show (fun u => Fin.append (Q₂ (shift (-p.1) u)) (Q₁ (shift (-p.2) u)) i) ∈ evalForms M
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact comp_shift_mem_evalForms _ (he₂ j)
    · simp only [Fin.append_right]
      exact comp_shift_mem_evalForms _ (he₁ j)
  · funext (i : Fin (1 + 1))
    show Fin.append (Q₂ (shift (-p.1) (u + v))) (Q₁ (shift (-p.2) (u + v))) i =
      Fin.append (Q₂ (shift (-p.1) u)) (Q₁ (shift (-p.2) u)) i +
        Fin.append (Q₂ (shift (-p.1) v)) (Q₁ (shift (-p.2) v)) i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact congrFun (ha₂ _ (shift_mem_orientationSubmodule _ hu) _
        (shift_mem_orientationSubmodule _ hv)) j
    · simp only [Fin.append_right]
      exact congrFun (ha₁ _ (shift_mem_orientationSubmodule _ hu) _
        (shift_mem_orientationSubmodule _ hv)) j
  · funext (i : Fin (1 + 1))
    show Fin.append (Q₂ (shift (-p.1) (c • u))) (Q₁ (shift (-p.2) (c • u))) i =
      c • Fin.append (Q₂ (shift (-p.1) u)) (Q₁ (shift (-p.2) u)) i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact congrFun (hs₂ c _ (shift_mem_orientationSubmodule _ hu)) j
    · simp only [Fin.append_right]
      exact congrFun (hs₁ c _ (shift_mem_orientationSubmodule _ hu)) j
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (Fin.append_left (Q₂ (shift (-p.1) u)) (Q₁ (shift (-p.2) u)) i).symm.trans
        (congrFun hu _)
    · exact (Fin.append_right (Q₂ (shift (-p.1) u)) (Q₁ (shift (-p.2) u)) i).symm.trans
        (congrFun hu _)

/-- **The glued border frames along the trajectories of a glued pair**, where these are regular of
index two and their kernel vectors are near combinations of the velocities on the windows. -/
theorem eventually_isPathFraming_gluedPair {x₁ x₂ : Border (PairPath M) (PairPath M)}
    {L₁ L₂ : ℝ → Pair M → Pair M} (hx₁ : IsPathFraming e L₁ x₁) (hx₂ : IsPathFraming e L₂ x₂)
    (hm₁ : x₁.m = 0) (hn₁ : x₁.n = 1) (hm₂ : x₂.m = 0) (hn₂ : x₂.n = 1)
    (hp₁ : ∀ i, 0 < x₁.Q (velocity A) i) (hp₂ : ∀ i, 0 < x₂.Q (velocity B) i)
    {q : ℝ → Form M} {hα : IsConnection α} (hinjα : Function.Injective (hessianEnd P π hα))
    (hE : ∀ᶠ T in atTop, IsIndexTwoTrajectory P π α (q T) (E T) ∧ IsRegular P π (E T) ∧
      ∃ hq : IsConnection (q T), Function.Injective (hessianEnd P π hq))
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ u ∈ sections e, u ≠ 0 →
      linearizedOperator P π (E T) u = 0 → ∃ l₁ l₂ : ℝ, 0 < |l₁| + |l₂| ∧
        ∀ s ∈ Icc (-r) r, ∀ x,
          (‖(u (a T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (a T + s)).2 i x - l₁ • (velocity A s).2 i x‖ ≤ ε * (|l₁| + |l₂|)) ∧
          (‖(u (b T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (b T + s)).2 i x - l₂ • (velocity B s).2 i x‖ ≤ ε * (|l₁| + |l₂|))) :
    ∀ᶠ T in atTop,
      IsPathFraming e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) := by
  let i₁ : Fin x₁.n := Fin.cast hn₁.symm 0
  let i₂ : Fin x₂.n := Fin.cast hn₂.symm 0
  obtain ⟨R₁, W₁, hW₁, hq₁⟩ := exists_abs_evalForm_sub_le (hx₁.2.2.1 i₁) (velocity A)
  obtain ⟨R₂, W₂, hW₂, hq₂⟩ := exists_abs_evalForm_sub_le (hx₂.2.2.1 i₂) (velocity B)
  set m := min (x₁.Q (velocity A) i₁) (x₂.Q (velocity B) i₂)
  have hm : 0 < m := lt_min (hp₁ i₁) (hp₂ i₂)
  set ε := m / (W₁ + W₂ + 1)
  have hε : 0 < ε := by positivity
  have hεW : ε * (W₁ + W₂) < m := by
    rw [show ε * (W₁ + W₂) = m * ((W₁ + W₂) / (W₁ + W₂ + 1)) by simp only [ε]; ring]
    exact mul_lt_of_lt_one_right hm ((div_lt_one (by positivity)).2 (lt_add_one _))
  filter_upwards [hE, hconc (max R₁ R₂) ε hε] with T ⟨⟨hflow, v, w, hv, hw, hind, hDv, hDw, hspan⟩,
    hreg, hq, hinjq⟩ hc
  obtain ⟨hon, hker⟩ := linearizedOperator_orientation_onto hflow hreg hinjα hinjq
  obtain ⟨hgm, hgn, he, hadd, hsmul, hzero⟩ :=
    gluedBorder_two hx₁ hx₂ hm₁ hn₁ hm₂ hn₂ (b T, a T)
  have hso : ∀ {u : PairPath M}, u ∈ sections e → u ∈ orientationSubmodule e := fun hu =>
    sectionsSubmodule_le_orientationSubmodule (by
      rw [← SetLike.mem_coe, coe_sectionsSubmodule]; exact hu)
  refine ⟨by simp [hgm], ?_⟩
  rw [pathOperator_hessian_zero]
  refine isFraming_of_injective_kernel (v := ![v, w] ∘ Fin.cast hgn)
    (isLinearMap_linearizedOperator hflow.1 (orientationSubmodule_le_smoothPaths (e := e)))
    hgm he hadd hsmul (fun i => ?_) (hind.comp _ (Fin.cast_injective _)) (fun i => ?_) hon
    fun u hu hDu hQu => ?_
  · show ![v, w] (Fin.cast hgn i) ∈ orientationSubmodule e
    generalize Fin.cast hgn i = j
    fin_cases j
    exacts [hso hv, hso hw]
  · show linearizedOperator P π (E T) (![v, w] (Fin.cast hgn i)) = 0
    generalize Fin.cast hgn i = j
    fin_cases j
    exacts [hDv, hDw]
  by_contra hne
  obtain ⟨l₁, l₂, hl, hc'⟩ := hc u (hker u hu hDu) hne hDu
  obtain ⟨h₂, h₁⟩ := hzero u hQu
  have g₁ : |0 - l₁ * x₁.Q (velocity A) i₁| ≤ ε * (|l₁| + |l₂|) * W₁ := by
    rw [← h₁ i₁]
    refine hq₁ u (a T) l₁ _ fun s hs x => ?_
    obtain ⟨g, g'⟩ := (hc' s ⟨(neg_le_neg (le_max_left _ _)).trans hs.1,
      hs.2.trans (le_max_left _ _)⟩ x).1
    exact ⟨by simpa [velocity] using g, g'⟩
  have g₂ : |0 - l₂ * x₂.Q (velocity B) i₂| ≤ ε * (|l₁| + |l₂|) * W₂ := by
    rw [← h₂ i₂]
    refine hq₂ u (b T) l₂ _ fun s hs x => ?_
    obtain ⟨g, g'⟩ := (hc' s ⟨(neg_le_neg (le_max_right _ _)).trans hs.1,
      hs.2.trans (le_max_right _ _)⟩ x).2
    exact ⟨by simpa [velocity] using g, g'⟩
  rw [zero_sub, abs_neg, abs_mul, abs_of_pos (hp₁ i₁)] at g₁
  rw [zero_sub, abs_neg, abs_mul, abs_of_pos (hp₂ i₂)] at g₂
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left _ _ : m ≤ x₁.Q (velocity A) i₁) (abs_nonneg l₁),
    mul_le_mul_of_nonneg_left (min_le_right _ _ : m ≤ x₂.Q (velocity B) i₂) (abs_nonneg l₂),
    mul_lt_mul_of_pos_right hεW hl]

omit [ConnectedSpace M] in
/-- A path with ends tends in every order to its late end. -/
theorem tendsto_embed_isEndPath (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (n : ℕ) :
    Tendsto (fun t => (trivialScale e).embed n (formField e (A t) (h.1 t))) atTop
      (𝓝 ((trivialScale e).embed n (formField e β hβ))) := by
  obtain ⟨C, δ, hδ, -, hlate, -⟩ :=
    exists_bound_connectionEmbed isConnection_trivial h hα hβ n
  simp only [connectionEmbed_trivial] at hlate
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono hlate) ?_
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C

omit [ConnectedSpace M] in
/-- The late ends of paths near two pieces tend in every order to that of the second. -/
theorem eventually_norm_end_sub_le (hnear : IsNearPieces e atTop a b A B E)
    (hB : IsEndPath e β γ B) (hβ : IsConnection β) (hγ : IsConnection γ) {q : ℝ → Form M}
    (hE : ∀ᶠ T in atTop, IsEndPath e α (q T) (E T)) (hα : IsConnection α) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ hq : IsConnection (q T),
      ‖(trivialScale e).embed n (formField e (q T) hq) -
        (trivialScale e).embed n (formField e γ hγ)‖ ≤ ε := by
  filter_upwards [hE, hnear n 0 ε hε] with T hp hT hq
  refine le_of_tendsto ((tendsto_embed_isEndPath hp hα hq n).sub
    ((tendsto_embed_isEndPath hB hβ hγ n).comp (tendsto_atTop_add_const_right atTop (-b T)
      tendsto_id))).norm ?_
  filter_upwards [eventually_ge_atTop ((a T + b T) / 2)] with t ht
  exact hT.2 t (by linarith) (hp.1 t) (hB.1 _)

/-- In the third order a connection is bounded by its embedding. -/
theorem exists_norm_le_embed_formField : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b c : Form M) (hb : IsConnection b)
    (hc : IsConnection c), ∀ i x, ‖b i x - c i x‖ ≤ C *
      ‖(trivialScale e).embed 3 (formField e b hb) -
        (trivialScale e).embed 3 (formField e c hc)‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_embed_pathPairFields (e := e) (F := fun _ => e) (R₀ := 0)
    (fun i j => (contMDiff_transition e e i j).comp contMDiff_snd) (fun _ _ => rfl)
    (fun _ _ => rfl) (n := 3) le_rfl
  refine ⟨C, hC, fun b c hb hc i x => ?_⟩
  set w := formField e b hb - formField e c hc
  have hw := isSmoothPair_toPair w
  let u : smoothPaths M := ⟨fun _ => toPair w,
    ⟨hw.1.comp contMDiff_snd, fun a => (hw.2.2 a).1.comp contMDiff_snd⟩,
    fun _ y => ⟨hw.2.1 y, fun a => (hw.2.2 a).2 y⟩⟩
  have hu : pathPairFields e (fun _ => e) u 0 = w := by
    show frameFields e e (smoothField e u 0) = w
    rw [frameFields_self]
    exact toPair_injective (toPair_smoothField u 0)
  have h' := ((h u 0 x).2 i).2.1
  rw [hu, map_sub] at h'
  simpa [u, w, toPair_formField] using h'

/-- **The late ends of paths near two pieces are near the end of the second.** -/
theorem eventually_norm_gluedPair_end_le (hnear : IsNearPieces e atTop a b A B E)
    (hB : IsEndPath e β γ B) (hβ : IsConnection β) (hγ : IsConnection γ) {q : ℝ → Form M}
    (hE : ∀ᶠ T in atTop, IsConnection (q T) ∧ IsEndPath e α (q T) (E T)) (hα : IsConnection α)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ i x, ‖q T i x - γ i x‖ ≤ ε := by
  obtain ⟨C, hC, hsup⟩ := exists_norm_le_embed_formField (e := e)
  filter_upwards [hE, eventually_norm_end_sub_le hnear hB hβ hγ (hE.mono fun _ h => h.2) hα 3
    (show 0 < ε / (C + 1) by positivity)] with T ⟨hq, _⟩ hqn i x
  refine (hsup _ _ hq hγ i x).trans ((mul_le_mul_of_nonneg_left (hqn hq) hC).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Borders glued along a pair of trajectories count the product of the signs.**  Along regular
trajectories of index two near the pieces, ending at transforms of the end of the second, borders
of one equation positive on the velocities glue to a framing with the product of their signs,
provided that they frame along every family with fixed ends near the pieces (`hframe`). -/
theorem eventually_isPathSign_gluedPair_regular (hS : HasSwitchTheory P π)
    (d : OrientationData P π) {fα fβ : Border (PairPath M) (PairPath M)}
    (hα : IsEndFraming P π α fα) (hndα : IsNondegenerate P π α) (hβ : IsEndFraming P π β fβ)
    (hγ : γ ∈ criticalSet P π) (hγi : IsIrreducible e γ) (hndγ : IsNondegenerate P π γ)
    (hA : IsEndPath e α β A) (hB : IsEndPath e β γ B) {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun t => hessian P π (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => hessian P π (B t)) x₂) (hm₁ : x₁.m = 0) (hn₁ : x₁.n = 1)
    (hm₂ : x₂.m = 0) (hn₂ : x₂.n = 1) (hp₁ : ∀ i, 0 < x₁.Q (velocity A) i)
    (hp₂ : ∀ i, 0 < x₂.Q (velocity B) i) {s t : ℤ} (hsu : IsUnit s) (htu : IsUnit t)
    (hs : IsPathSign e (fun t => hessian P π (A t)) x₁ fα fβ s)
    (ht : IsPathSign e (fun t => hessian P π (B t)) x₂ fβ (pointFraming d γ) t) {q : ℝ → Form M}
    (hab : Tendsto (fun T => b T - a T) atTop atTop)
    (hE : ∀ᶠ T in atTop, IsIndexTwoTrajectory P π α (q T) (E T) ∧ IsRegular P π (E T) ∧
      ∃ k ∈ gaugeGroup M, q T = InstantonFloer.Closed.gaugeTransform e k γ)
    (hnear : IsNearPieces e atTop a b A B E)
    (hconc : ∀ r, ∀ ε > 0, ∀ᶠ T in atTop, ∀ u ∈ sections e, u ≠ 0 →
      linearizedOperator P π (E T) u = 0 → ∃ l₁ l₂ : ℝ, 0 < |l₁| + |l₂| ∧
        ∀ s ∈ Icc (-r) r, ∀ x,
          (‖(u (a T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (a T + s)).2 i x - l₁ • (velocity A s).2 i x‖ ≤ ε * (|l₁| + |l₂|)) ∧
          (‖(u (b T + s)).1 x‖ ≤ ε * (|l₁| + |l₂|) ∧
            ∀ i, ‖(u (b T + s)).2 i x - l₂ • (velocity B s).2 i x‖ ≤ ε * (|l₁| + |l₂|)))
    (hframe : ∀ p : ℝ → ℝ → Form M, (∀ᶠ T in atTop, IsEndPath e α γ (p T)) →
      IsNearPieces e atTop a b A B p → ∀ᶠ T in atTop,
        IsPathFraming e (fun t => hessian P π (p T t)) (gluedBorder x₂ x₁ (b T, a T))) :
    ∀ᶠ T in atTop,
      IsPathFraming e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) ∧
      IsPathSign e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) fα
        (pointFraming d (q T)) (s * t) := by
  obtain ⟨η, hη, hbij⟩ := exists_radius_isPathFraming_constant hγ.1
    (injective_hessianEnd_of_isNondegenerate hγ.1 hγi hndγ)
  have hE' : ∀ᶠ T in atTop, IsConnection (q T) ∧ IsEndPath e α (q T) (E T) :=
    hE.mono fun T ⟨h, _, k, hk, hq⟩ =>
      ⟨hq ▸ isConnection_gaugeTransform e hk hγ.1, isEndPath_of_isFlowLine h.1⟩
  have hEx := eventually_isPathFraming_gluedPair hx₁ hx₂ hm₁ hn₁ hm₂ hn₂ hp₁ hp₂ (q := q)
    (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 hndα) (hE.mono
      fun T ⟨h, hr, k, hk, hq⟩ => ⟨h, hr, hq ▸ isConnection_gaugeTransform e hk hγ.1,
        injective_hessianEnd_of_isNondegenerate _ (hq ▸ isIrreducible_gaugeTransform hγi hk)
          (by
            rw [hq]
            by_contra hdeg
            exact not_isNondegenerate_gaugeTransform P π (star_mem_gaugeGroup hk)
              (gaugeTransform_mem_criticalSet P π hk hγ) hdeg
              (by rwa [gaugeTransform_star_gaugeTransform hk]))⟩) hconc
  exact eventually_isPathSign_gluedPair_moved hS d hα hγ hγi hη
    (fun p hp q hq C hC hCn => hbij p q C hp.1 hq.1 hC hCn) hab hβ.1.1 hA hB
    (hE.mono fun T ⟨h, _, k, hk, hq⟩ => ⟨k, hk, hq, isEndPath_of_isFlowLine h.1⟩) hnear
    (fun ε hε => eventually_norm_gluedPair_end_le hnear hB hβ.1.1 hγ.1 hE' hα.1.1 hε) hEx hframe
    ((hS.spliced α β γ A B _ _ _ hα hβ (isEndFraming_pointFraming d hγ hγi) hA
      hB).eventually_isPathSign hx₁ hx₂ hs ht hsu htu)

end FarTopology.InstantonClosed

end
