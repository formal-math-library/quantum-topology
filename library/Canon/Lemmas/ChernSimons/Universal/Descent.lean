/-
The Chern–Weil four-form of a connection on the base of its bundle.
-/
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Manifold.SubmersionDescent

/-!
# Descent of the Chern–Weil four-form

The Chern–Weil form of a connection is invariant under the group and vanishes on vertical vectors,
so in a local trivialisation it is the pullback of its restriction to a local section. This gives
the form on the base, in any dimension.

## Main results

* `PrincipalBundle.IsConnection.chernWeilForm_smul`: invariance.
* `PrincipalBundle.IsConnection.chernWeilForm_eq_of_vertical`: horizontality.
* `PrincipalBundle.IsConnection.exists_baseForm`: the smooth form on the base.
-/

open Bundle MulOpposite Set LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IM I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The Chern–Weil four-form does not change under the translations of the group. -/
theorem IsConnection.chernWeilForm_smul (hΘ : P.IsConnection I IP hP Θ)
    (pol : invariantForms I G 2) (g : G) (p : P.E) (v : Fin 4 → TangentSpace IP p) :
    invariantForms.chernWeilForm I IP pol Θ (op g • p)
        (fun i => mfderiv IP IP (fun q : P.E => op g • q) p (v i)) =
      invariantForms.chernWeilForm I IP pol Θ p v := by
  have hinv : ∀ a b : GroupLieAlgebra I G,
      pol.1 ![adjoint I G g⁻¹ a, adjoint I G g⁻¹ b] = pol.1 ![a, b] := fun a b => by
    refine Eq.trans (congrArg pol.1 (funext fun i => ?_)) (pol.2.2 g⁻¹ ![a, b])
    fin_cases i <;> rfl
  rw [chernWeilForm_apply_four, chernWeilForm_apply_four]
  simp only [hΘ.curvatureForm_smul, hinv]

/-- The curvature is antisymmetric. -/
theorem curvatureForm_swap (p : P.E) (a b : TangentSpace IP p) :
    curvatureForm I IP Θ p a b = -curvatureForm I IP Θ p b a := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  set f := extDerivWithin (formInChart I IP Θ p) (range IP) (extChartAt IP p p)
  have h := f.toAlternatingMap.map_swap (v := (![b, a] : Fin 2 → EP)) (i := 0) (j := 1)
    (by decide)
  rw [show (![b, a] : Fin 2 → EP) ∘ Equiv.swap 0 1 = ![a, b] by
    funext i; fin_cases i <;> rfl] at h
  show @id (GroupLieAlgebra I G) (f ![a, b]) + ⁅Θ p a, Θ p b⁆ =
    -(@id (GroupLieAlgebra I G) (f ![b, a]) + ⁅Θ p b, Θ p a⁆)
  rw [show f ![a, b] = -f ![b, a] from h, neg_add, lie_skew]
  rfl

/-- The Chern–Weil four-form vanishes when one vector is vertical. -/
theorem IsConnection.chernWeilForm_eq_zero_of_vertical (hΘ : P.IsConnection I IP hP Θ)
    (pol : invariantForms I G 2) (p : P.E) (v : Fin 4 → TangentSpace IP p) (i : Fin 4)
    (ξ : GroupLieAlgebra I G) (hv : v i = mfderiv I IP (fun a : G => op a • p) 1 ξ) :
    invariantForms.chernWeilForm I IP pol Θ p v = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : ∀ w, curvatureForm I IP Θ p (v i) w = 0 := fun w => by
    rw [hv]; exact hΘ.curvatureForm_vertical p ξ w
  have h2 : ∀ w, curvatureForm I IP Θ p w (v i) = 0 := fun w => by
    rw [curvatureForm_swap, h1, neg_zero]
  have hl : ∀ b : GroupLieAlgebra I G, pol.1 ![0, b] = 0 := fun b =>
    pol.1.map_coord_zero (0 : Fin 2) rfl
  have hr : ∀ b : GroupLieAlgebra I G, pol.1 ![b, 0] = 0 := fun b =>
    pol.1.map_coord_zero (1 : Fin 2) rfl
  rw [chernWeilForm_apply_four]
  fin_cases i <;> simp_all

/-- Four vectors that differ by vertical vectors have one value of the Chern–Weil form. -/
theorem IsConnection.chernWeilForm_eq_of_vertical (hΘ : P.IsConnection I IP hP Θ)
    (pol : invariantForms I G 2) (p : P.E) (v w : Fin 4 → TangentSpace IP p)
    (h : ∀ i, ∃ ξ : GroupLieAlgebra I G, w i - v i = mfderiv I IP (fun a : G => op a • p) 1 ξ) :
    invariantForms.chernWeilForm I IP pol Θ p v =
      invariantForms.chernWeilForm I IP pol Θ p w := by
  classical
  set α := invariantForms.chernWeilForm I IP pol Θ p
  suffices ∀ s : Finset (Fin 4), α (s.piecewise w v) = α v by
    simpa using (this Finset.univ).symm
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.piecewise_insert, ← ih]
    obtain ⟨ξ, hξ⟩ := h i
    have hz : α (Function.update (s.piecewise w v) i (w i - v i)) = 0 :=
      hΘ.chernWeilForm_eq_zero_of_vertical pol p _ i ξ (by rw [Function.update_self, hξ])
    rw [α.map_update_sub, sub_eq_zero] at hz
    have hu : Function.update (s.piecewise w v) i (v i) = s.piecewise w v :=
      Function.update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ hi).symm
    rwa [hu] at hz

/-- **The Chern–Weil four-form descends.** A connection has a smooth four-form on the base that
pulls back to its Chern–Weil form. -/
theorem IsConnection.exists_baseForm (hΘ : P.IsConnection I IP hP Θ)
    (pol : invariantForms I G 2) :
    ∃ Ω : (b : M) → TangentSpace IM b [⋀^Fin 4]→L[ℝ] ℝ, Manifold.IsSmoothForm IM Ω ∧
      Manifold.pullback IP IM P.proj Ω = invariantForms.chernWeilForm I IP pol Θ := by
  choose e hb he hes hesymm using hP.exists_trivialization
  have hsec : ∀ (b₀ b : M), b ∈ (e b₀).baseSet → ContMDiffAt IM IP ∞
      (fun y => (e b₀).toOpenPartialHomeomorph.symm (y, (1 : G))) b := fun b₀ b hbb =>
    ((hesymm b₀).contMDiffAt ((e b₀).open_target.mem_nhds ((e b₀).mem_target.2 hbb))).comp b
      (contMDiffAt_id.prodMk contMDiffAt_const)
  let Ω : (b : M) → TangentSpace IM b [⋀^Fin 4]→L[ℝ] ℝ := fun b =>
    Manifold.pullback IM IP (fun y => (e b).toOpenPartialHomeomorph.symm (y, (1 : G)))
      (invariantForms.chernWeilForm I IP pol Θ) b
  have hpull : Manifold.pullback IP IM P.proj Ω = invariantForms.chernWeilForm I IP pol Θ := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    set t := e (P.proj p)
    set s : M → P.E := fun y => t.toOpenPartialHomeomorph.symm (y, (1 : G))
    set h : P.E → G := fun q => (t q).2
    set r : P.E → P.E := fun q => s (P.proj q)
    have hp : p ∈ t.source := t.mem_source.2 (hb _)
    have hfix : ∀ q ∈ t.source, op (h q) • r q = q := fun q hq => by
      have hq' : P.proj q ∈ t.baseSet := t.mem_source.1 hq
      have hr : r q ∈ t.source := t.toOpenPartialHomeomorph.map_target (t.mem_target.2 hq')
      have hpr : P.proj (r q) = P.proj q := t.proj_symm_apply' hq'
      have hmem : op (h q) • r q ∈ t.source := by
        rw [t.mem_source, P.proj_smul, hpr]
        exact hq'
      refine t.toOpenPartialHomeomorph.injOn hmem hq (Prod.ext ?_ ?_)
      · show (t (op (h q) • r q)).1 = (t q).1
        rw [t.coe_fst hmem, t.coe_fst hq, P.proj_smul, hpr]
      · show (t (op (h q) • r q)).2 = (t q).2
        rw [he _ (r q) hr (h q)]
        show (t (t.toOpenPartialHomeomorph.symm (P.proj q, (1 : G)))).2 * h q = h q
        rw [t.apply_symm_apply' hq']
        exact one_mul _
    have hh : MDifferentiableAt IP I h p :=
      (contMDiff_snd.contMDiffAt.comp p
        ((hes (P.proj p)).contMDiffAt (t.open_source.mem_nhds hp))).mdifferentiableAt (by simp)
    have hproj : MDifferentiableAt IP IM P.proj p :=
      hP.contMDiff_proj.mdifferentiableAt (by simp)
    have hs : MDifferentiableAt IM IP s (P.proj p) :=
      (hsec _ _ (hb _)).mdifferentiableAt (by simp)
    have hr : MDifferentiableAt IP IP r p := hs.comp p hproj
    let tr : TangentSpace IP p → EP := fun w => mfderiv IP IP (fun q : P.E => op (h p) • q) (r p)
      (mfderiv IM IP s (P.proj p) (mfderiv IP IM P.proj p w))
    have hvec : ∀ w : TangentSpace IP p, ∃ ξ : GroupLieAlgebra I G,
        @id EP w - tr w = @id EP (mfderiv I IP (fun a : G => op a • p) 1 ξ) := by
      intro w
      have hA : ContMDiff (IP.prod I) IP ∞ (fun z : P.E × G ↦ op z.2 • z.1) := hP.contMDiff_smul
      have e1 := mfderiv_comp_apply_of_eq (g := fun z : P.E × G ↦ op z.2 • z.1)
        (f := fun q => (r q, h q)) p (hA.mdifferentiableAt (by simp)) (hr.prodMk hh) rfl w
      rw [mfderiv_prodMk hr hh] at e1
      have e2 := mfderiv_prod_eq_add_apply (I := IP) (I' := I) (I'' := IP)
        (f := fun z : P.E × G ↦ op z.2 • z.1) (p := (r p, h p))
        (v := ((mfderiv IP IP r p w : EP), (mfderiv IP I h p w : E)))
        (hA.mdifferentiableAt (by simp))
      have hid : mfderiv IP IP ((fun z : P.E × G ↦ op z.2 • z.1) ∘ fun q => (r q, h q)) p =
          ContinuousLinearMap.id ℝ EP := by
        have hev : ((fun z : P.E × G ↦ op z.2 • z.1) ∘ fun q => (r q, h q)) =ᶠ[𝓝 p] id :=
          Filter.eventuallyEq_of_mem (t.open_source.mem_nhds hp) hfix
        rw [hev.mfderiv_eq, mfderiv_id]
        rfl
      rw [hid] at e1
      have e3 : @id EP w =
          @id EP (mfderiv IP IP (fun q : P.E ↦ op (h p) • q) (r p) (mfderiv IP IP r p w)) +
            @id EP (mfderiv I IP (fun z : G ↦ op z • r p) (h p) (mfderiv IP I h p w)) :=
        e1.trans e2
      have e4 : tr w =
          @id EP (mfderiv IP IP (fun q : P.E ↦ op (h p) • q) (r p) (mfderiv IP IP r p w)) :=
        congrArg (mfderiv IP IP (fun q : P.E ↦ op (h p) • q) (r p))
          (mfderiv_comp_apply p hs hproj w).symm
      refine ⟨mfderiv I I (fun z : G => (h p)⁻¹ * z) (h p) (mfderiv IP I h p w), ?_⟩
      have b1 : (fun z : G ↦ op z • r p) =
          (fun a : G ↦ op a • p) ∘ fun z : G ↦ (h p)⁻¹ * z := by
        funext z
        show op z • r p = op ((h p)⁻¹ * z) • p
        refine ((congrArg (op ((h p)⁻¹ * z) • ·) (hfix p hp).symm).trans ?_).symm
        show op ((h p)⁻¹ * z) • op (h p) • r p = op z • r p
        rw [smul_smul, ← op_mul, mul_inv_cancel_left]
      have b2 := mfderiv_comp_apply_of_eq (g := fun a : G ↦ op a • p)
        (f := fun z : G ↦ (h p)⁻¹ * z) (h p)
        ((hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp))
        ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
        (inv_mul_cancel (h p)) (mfderiv IP I h p w)
      rw [← b1] at b2
      rw [e4, e3, add_sub_cancel_left]
      exact b2
    choose ξ hξ using fun i => hvec (v i)
    set u : Fin 4 → EP := fun i => tr (v i)
    have key : ∀ q, q = p →
        (show EP [⋀^Fin 4]→L[ℝ] ℝ from invariantForms.chernWeilForm I IP pol Θ q) u =
        (show EP [⋀^Fin 4]→L[ℝ] ℝ from invariantForms.chernWeilForm I IP pol Θ p) u := by
      rintro q rfl; rfl
    refine Eq.trans ?_ (hΘ.chernWeilForm_eq_of_vertical pol p (show Fin 4 → TangentSpace IP p
      from u) v fun i => ⟨ξ i, hξ i⟩)
    refine Eq.trans ?_ (key _ (hfix p hp))
    exact (hΘ.chernWeilForm_smul pol (h p) (r p) _).symm
  refine ⟨Ω, Manifold.isSmoothForm_of_pullback_section (Z := P.E) (J := IP)
    (fun p => hP.contMDiff_proj.mdifferentiableAt (by simp)) (fun b => ?_) ?_, hpull⟩
  · refine ⟨fun y => (e b).toOpenPartialHomeomorph.symm (y, (1 : G)), ?_, ?_⟩
    · filter_upwards [(e b).open_baseSet.mem_nhds (hb b)] with y hy
      exact hsec b y hy
    · filter_upwards [(e b).open_baseSet.mem_nhds (hb b)] with y hy
      exact (e b).proj_symm_apply' hy
  · rw [hpull]
    exact isSmoothForm_chernWeilForm_four pol (isSmoothForm_oneForm hΘ.contMDiff)

end PrincipalBundle
