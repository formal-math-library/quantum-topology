/-
The transgression form of two connections on the product of their bundles.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Transgression
import Canon.Lemmas.Gauge.TrivialisedProduct

/-!
# The difference form of two bundles with connection

Let `T → B` and `T' → B'` be smooth principal bundles of one group with connections `Θ`, `Θ'`. On
the product of their total spaces there is a form whose derivative is the difference of the
Chern–Weil forms of the bases. It is basic for the diagonal action of the group, and a map that
pulls `Θ` and `Θ'` back to one connection pulls it back to zero.

## Main results

* `ChernSimons.DataIndependence.differenceForm`: the form.
* `ChernSimons.DataIndependence.chainIntegral_differenceForm_chainBoundary`: its derivative, on
  chains.
* `ChernSimons.DataIndependence.integral_differenceForm_smul`: the integral over a simplex does not
  change under a change of gauge.
* `ChernSimons.DataIndependence.pullback_differenceForm_eq_zero`: the vanishing.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.DataIndependence

open TrivialisedFields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {ET : Type} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type} [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} {T : PrincipalBundle.{0} G B} [ChartedSpace HT T.E]
  [IsManifold IT ∞ T.E] {hT : T.IsSmooth IB I IT}
  {Θ : ∀ p : T.E, TangentSpace IT p →L[ℝ] GroupLieAlgebra I G}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

/-- The map `(m, g) ↦ φ m * g` of the product bundle given by a map `φ` to a total space. -/
abbrev orbitMap (φ : M → T.E) (q : (product G M).E) : T.E :=
  op q.2 • φ q.1

include hT in
omit [IsTopologicalGroup G] [LieGroup I ∞ G] in
/-- The map of the product bundle is smooth. -/
theorem contMDiff_orbitMap {φ : M → T.E} (hφ : ContMDiff IM IT ∞ φ) :
    ContMDiff (IM.prod I) IT ∞ fun q : M × G => op q.2 • φ q.1 :=
  hT.contMDiff_smul.comp ((hφ.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The connection that the map of the product bundle pulls back. -/
theorem isConnection_orbitMap [IsManifold IM ∞ M] {φ : M → T.E} (hφ : ContMDiff IM IT ∞ φ)
    (hΘ : T.IsConnection I IT hT Θ) :
    (product G M).IsConnection I (IM.prod I) (isSmooth_product I G IM) fun q =>
      Θ (orbitMap φ q) ∘L mfderiv (IM.prod I) IT (orbitMap φ) q :=
  PrincipalBundle.isConnection_comp_mfderiv (isSmooth_product I G IM) (φ := orbitMap φ)
    (contMDiff_orbitMap (hT := hT) hφ)
    (fun g q => by
      show op (q.2 * g) • φ q.1 = op g • op q.2 • φ q.1
      rw [op_mul, mul_smul]) hΘ

variable [FiniteDimensional ℝ E]
  {EB' : Type} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] {HB' : Type} [TopologicalSpace HB']
  {IB' : ModelWithCorners ℝ EB' HB'} {B' : Type} [TopologicalSpace B'] [ChartedSpace HB' B']
  [IsManifold IB' ∞ B']
  {ET' : Type} [NormedAddCommGroup ET'] [NormedSpace ℝ ET'] {HT' : Type} [TopologicalSpace HT']
  {IT' : ModelWithCorners ℝ ET' HT'} {T' : PrincipalBundle.{0} G B'} [ChartedSpace HT' T'.E]
  [IsManifold IT' ∞ T'.E] {hT' : T'.IsSmooth IB' I IT'}
  {Θ' : ∀ p : T'.E, TangentSpace IT' p →L[ℝ] GroupLieAlgebra I G}
  (hΘ : T.IsConnection I IT hT Θ) (hΘ' : T'.IsConnection I IT' hT' Θ')
  {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1))

/-- The form on the product of the total spaces whose pullback to the product bundle is the
Chern–Simons form from the second connection to the first. -/
def differenceForm : (n : T.E × T'.E) → TangentSpace (IT.prod IT') n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ :=
  (FurtherTheory.Transgression.exists_form
    (isConnection_orbitMap (contMDiff_snd (I := IT) (J := IT')) hΘ')
    (isConnection_orbitMap (contMDiff_fst (I := IT) (J := IT')) hΘ) pol).choose

/-- The pullback of the difference form to the product bundle. -/
theorem pullback_fst_differenceForm :
    pullback ((IT.prod IT').prod I) (IT.prod IT') (Prod.fst : (T.E × T'.E) × G → T.E × T'.E)
      (differenceForm hΘ hΘ' pol) = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨fun q : (T.E × T'.E) × G => Θ' (op q.2 • q.1.2) ∘L
          mfderiv ((IT.prod IT').prod I) IT' (fun q : (T.E × T'.E) × G => op q.2 • q.1.2) q,
          AffineSubspace.mem_top _ _ _⟩
        ⟨fun q : (T.E × T'.E) × G => Θ (op q.2 • q.1.1) ∘L
          mfderiv ((IT.prod IT').prod I) IT (fun q : (T.E × T'.E) × G => op q.2 • q.1.1) q,
          AffineSubspace.mem_top _ _ _⟩ :=
  (FurtherTheory.Transgression.exists_form
    (isConnection_orbitMap (contMDiff_snd (I := IT) (J := IT')) hΘ')
    (isConnection_orbitMap (contMDiff_fst (I := IT) (J := IT')) hΘ) pol).choose_spec

/-- **The derivative of the difference form**, on chains: over `∂w` it integrates to the
difference of the Chern–Weil forms over the images of `w` in the two bases. -/
theorem chainIntegral_differenceForm_chainBoundary
    {Ω : (b : B) → TangentSpace IB b [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hΩ : pullback IT IB T.proj Ω = LieGroup.invariantForms.chernWeilForm I IT pol Θ)
    {Ω' : (b : B') → TangentSpace IB' b [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hΩ' : pullback IT' IB' T'.proj Ω' = LieGroup.invariantForms.chernWeilForm I IT' pol Θ')
    (w : SmoothSimplex (IT.prod IT') (T.E × T'.E) (2 * k + 1 + 1) →₀ ℤ) :
    chainIntegral (IT.prod IT') (differenceForm hΘ hΘ' pol) (chainBoundary (2 * k + 1) w) =
      chainIntegral IB Ω (pushChain (hT.contMDiff_proj.comp contMDiff_fst) (2 * k + 1 + 1) w) -
        chainIntegral IB' Ω'
          (pushChain (hT'.contMDiff_proj.comp contMDiff_snd) (2 * k + 1 + 1) w) := by
  rw [chainIntegral_pushChain, chainIntegral_pushChain]
  refine FurtherTheory.Transgression.chainIntegral_chainBoundary
    (isConnection_orbitMap (contMDiff_snd (I := IT) (J := IT')) hΘ')
    (isConnection_orbitMap (contMDiff_fst (I := IT) (J := IT')) hΘ) pol
    (pullback_fst_differenceForm hΘ hΘ' pol) ?_ ?_ w
  · exact FurtherTheory.Transgression.pullback_proj_pullback_base pol hΘ' hΩ'
      (isSmooth_product I G _) (contMDiff_orbitMap (hT := hT') contMDiff_snd)
      (hT'.contMDiff_proj.comp contMDiff_snd) fun q => (T'.proj_smul _ _).symm
  · exact FurtherTheory.Transgression.pullback_proj_pullback_base pol hΘ hΩ
      (isSmooth_product I G _) (contMDiff_orbitMap (hT := hT) contMDiff_fst)
      (hT.contMDiff_proj.comp contMDiff_fst) fun q => (T.proj_smul _ _).symm

variable {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type} [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S]

/-- The pullback of the difference form by the first component of a map `φ` to the product bundle
is given by the maps `F`, `F'` to the total spaces that `φ` induces. -/
theorem pullback_fst_comp_differenceForm {φ : S → (T.E × T'.E) × G}
    (hφ : ContMDiff IS ((IT.prod IT').prod I) ∞ φ) {F : S → T.E} {F' : S → T'.E}
    (h : ∀ s, op (φ s).2 • (φ s).1 = (F s, F' s)) :
    pullback IS (IT.prod IT') (fun s => (φ s).1) (differenceForm hΘ hΘ' pol) =
      LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨fun s => Θ' (F' s) ∘L mfderiv IS IT' F' s, AffineSubspace.mem_top _ _ _⟩
        ⟨fun s => Θ (F s) ∘L mfderiv IS IT F s, AffineSubspace.mem_top _ _ _⟩ := by
  obtain rfl : (fun s => op (φ s).2 • (φ s).1.1) = F := funext fun s => congrArg Prod.fst (h s)
  obtain rfl : (fun s => op (φ s).2 • (φ s).1.2) = F' := funext fun s => congrArg Prod.snd (h s)
  have hφd := hφ.mdifferentiable (by simp)
  have hK := (contMDiff_orbitMap (hT := hT) (contMDiff_fst (I := IT) (J := IT') (M := T.E)
    (N := T'.E))).mdifferentiable (by simp)
  have hK' := (contMDiff_orbitMap (hT := hT') (contMDiff_snd (I := IT) (J := IT') (M := T.E)
    (N := T'.E))).mdifferentiable (by simp)
  refine (pullback_comp (f := φ) (g := Prod.fst) mdifferentiable_fst hφd _).trans ?_
  rw [pullback_fst_differenceForm]
  let _ := (product G (T.E × T'.E)).prodTotalChartedSpace (H' := ModelProd (ModelProd HT HT') H)
    (HX := ℝ) ℝ
  have := (product G (T.E × T'.E)).isManifold_prodTotal ((IT.prod IT').prod I) 𝓘(ℝ, ℝ) ℝ
  refine (FurtherTheory.Transgression.chernSimonsForm_comp_mfderiv pol
    (PrincipalBundle.isConnection_universalConnectionSegment
      (isConnection_orbitMap (contMDiff_snd (I := IT) (J := IT')) hΘ')
      (isConnection_orbitMap (contMDiff_fst (I := IT) (J := IT')) hΘ)).contMDiff hφ).symm.trans ?_
  congr 2
  · exact funext fun s => (comp_mfderiv_comp hK' hφd Θ' s).symm
  · exact funext fun s => (comp_mfderiv_comp hK hφd Θ s).symm

/-- The difference form is basic: its pullbacks by the diagonal action and by the projection
agree. -/
theorem pullback_smul_differenceForm :
    pullback ((IT.prod IT').prod I) (IT.prod IT') (fun z : (T.E × T'.E) × G => op z.2 • z.1)
      (differenceForm hΘ hΘ' pol) = pullback ((IT.prod IT').prod I) (IT.prod IT') Prod.fst
        (differenceForm hΘ hΘ' pol) := by
  have ha : ContMDiff ((IT.prod IT').prod I) (IT.prod IT') ∞
      fun z : (T.E × T'.E) × G => op z.2 • z.1 :=
    (contMDiff_orbitMap (hT := hT) contMDiff_fst).prodMk
      (contMDiff_orbitMap (hT := hT') contMDiff_snd)
  refine ChernSimons.Universal.eq_of_pullback_proj_eq (I := I)
    (isSmooth_product I G ((IT.prod IT').prod I) (M := (T.E × T'.E) × G)) ?_
  have h₁ := pullback_fst_comp_differenceForm hΘ hΘ' pol
    (φ := fun q : ((T.E × T'.E) × G) × G => (op q.1.2 • q.1.1, q.2))
    ((ha.comp contMDiff_fst).prodMk contMDiff_snd) fun _ => rfl
  have h₂ := pullback_fst_comp_differenceForm hΘ hΘ' pol
    (φ := fun q : ((T.E × T'.E) × G) × G => (q.1.1, q.1.2 * q.2))
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)) fun q =>
        show op (q.1.2 * q.2) • q.1.1 = op q.2 • op q.1.2 • q.1.1 by rw [op_mul, mul_smul]
  exact (pullback_comp (ha.mdifferentiable (by simp)) mdifferentiable_fst _).symm.trans
    (h₁.trans (h₂.symm.trans (pullback_comp mdifferentiable_fst mdifferentiable_fst _)))

/-- The integral of the difference form over a simplex does not change when the simplex is moved
along the orbits. -/
theorem integral_differenceForm_smul {σ σ' : SmoothSimplex (IT.prod IT') (T.E × T'.E) (2 * k + 1)}
    (h : ∀ x, ∃ g : G, σ'.1 x = op g • σ.1 x) :
    σ'.integral (IT.prod IT') (differenceForm hΘ hΘ' pol) =
      σ.integral (IT.prod IT') (differenceForm hΘ hΘ' pol) := by
  have hd : ∀ (τ : SmoothSimplex (IT.prod IT') (T.E × T'.E) (2 * k + 1)) {x},
      x ∈ affineSimplex (2 * k + 1) → MDifferentiableWithinAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (IT.prod IT') (τ.affine (IT.prod IT')) (affineSimplex (2 * k + 1)) x := fun τ x hx => by
    obtain ⟨V, g, hV, hsub, hg, hτ⟩ := τ.exists_contMDiffOn_affine
    exact ((((hg x (hsub hx)).contMDiffAt (hV.mem_nhds (hsub hx))).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).congr (fun y hy => hτ y hy) (hτ x hx)
  have ha : MDifferentiable ((IT.prod IT').prod I) (IT.prod IT')
      fun z : (T.E × T'.E) × G => op z.2 • z.1 :=
    ((contMDiff_orbitMap (hT := hT) contMDiff_fst).prodMk
      (contMDiff_orbitMap (hT := hT') contMDiff_snd)).mdifferentiable (by simp)
  refine MeasureTheory.setIntegral_congr_fun (AffineSimplex.isClosed _).measurableSet fun x hx => ?_
  set s := σ.affine (IT.prod IT')
  set s' := σ'.affine (IT.prod IT')
  have hg : ∀ y ∈ affineSimplex (2 * k + 1), ∃ g : G, s' y = op g • s y := fun y hy => by
    simp only [s, s', σ.affine_of_mem hy, σ'.affine_of_mem hy, h]
  -- the group element is smooth, in a local trivialisation
  obtain ⟨e, hb, he, hes, -⟩ := hT.exists_trivialization (T.proj (s x).1)
  have hx₁ : (s x).1 ∈ e.source := e.mem_source.2 hb
  have hx₂ : (s' x).1 ∈ e.source := e.mem_source.2 (by
    obtain ⟨g, hgx⟩ := hg x hx
    rw [hgx]
    exact (T.proj_smul (op g) (s x).1).symm ▸ hb)
  have hc : ∀ {p : T.E}, p ∈ e.source → MDifferentiableAt IT I (fun p => (e p).2) p := fun hp =>
    ((contMDiffAt_snd.comp _ ((hes _ hp).contMDiffAt
      (e.open_source.mem_nhds hp)))).mdifferentiableAt (by simp)
  let v : (Fin (2 * k + 1) → ℝ) → G := fun y => (e (s y).1).2⁻¹ * (e (s' y).1).2
  have hv :
      MDifferentiableWithinAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) I v (affineSimplex (2 * k + 1)) x := by
    have hm : MDifferentiable (I.prod I) I fun z : G × G => z.1⁻¹ * z.2 :=
      (contMDiff_fst.inv.mul contMDiff_snd).mdifferentiable (n := ∞) (by simp)
    refine (hm _).comp_mdifferentiableWithinAt x (MDifferentiableWithinAt.prodMk
      ((hc hx₁).comp_mdifferentiableWithinAt x (mdifferentiableAt_fst.comp_mdifferentiableWithinAt x
        (hd σ hx)))
      ((hc hx₂).comp_mdifferentiableWithinAt x (mdifferentiableAt_fst.comp_mdifferentiableWithinAt x
        (hd σ' hx))))
  have hev : ∀ y ∈ affineSimplex (2 * k + 1), (s y).1 ∈ e.source → s' y = op (v y) • s y :=
    fun y hy hye => by
      obtain ⟨g, hgy⟩ := hg y hy
      have hvg : v y = g := by
        show (e (s y).1).2⁻¹ * (e (s' y).1).2 = g
        rw [hgy]
        exact (congrArg _ (he _ hye g)).trans (inv_mul_cancel_left _ _)
      rw [hvg, hgy]
  let w : (Fin (2 * k + 1) → ℝ) → (T.E × T'.E) × G := fun y => (s y, v y)
  have hw : MDifferentiableWithinAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ((IT.prod IT').prod I) w
    (affineSimplex (2 * k + 1)) x := (hd σ hx).prodMk hv
  have hu := AffineSimplex.uniqueMDiffWithinAt hx
  have e₁ : mfderivWithin 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (IT.prod IT') s (affineSimplex (2 * k + 1)) x =
      (mfderiv ((IT.prod IT').prod I) (IT.prod IT') Prod.fst (w x)).comp
        (mfderivWithin 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ((IT.prod IT').prod I) w
          (affineSimplex (2 * k + 1)) x) :=
    mfderiv_comp_mfderivWithin (f := w) (g := Prod.fst) x mdifferentiableAt_fst hw hu
  have e₂ : (mfderivWithin 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (IT.prod IT') s'
        (affineSimplex (2 * k + 1)) x : (Fin (2 * k + 1) → ℝ) →L[ℝ] ET × ET') =
      (mfderiv ((IT.prod IT').prod I) (IT.prod IT')
        (fun z : (T.E × T'.E) × G => op z.2 • z.1) (w x)).comp
        (mfderivWithin 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ((IT.prod IT').prod I) w
          (affineSimplex (2 * k + 1)) x) := by
    refine Eq.trans ?_ (mfderiv_comp_mfderivWithin (f := w)
      (g := fun z : (T.E × T'.E) × G => op z.2 • z.1) x (ha _) hw hu)
    refine Filter.EventuallyEq.mfderivWithin_eq ?_ (hev x hx hx₁)
    filter_upwards [self_mem_nhdsWithin, (continuous_fst.continuousAt.comp_continuousWithinAt
      (hd σ hx).continuousWithinAt).preimage_mem_nhdsWithin (e.open_source.mem_nhds hx₁)]
      with y hy hye using hev y hy hye
  have hη := DFunLike.congr_fun (congrFun (pullback_smul_differenceForm hΘ hΘ' pol) (w x)) fun j =>
    mfderivWithin 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ((IT.prod IT').prod I) w (affineSimplex (2 * k + 1)) x
      (Pi.single j (1 : ℝ))
  refine (congrArg (show (ET × ET') [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ from
    differenceForm hΘ hΘ' pol (s' x)) (funext fun j => DFunLike.congr_fun e₂ _)).trans
      ((form_apply_congr_point _ (hev x hx hx₁) _).trans (hη.trans ?_))
  exact (congrArg (show (ET × ET') [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ from
    differenceForm hΘ hΘ' pol (s x)) (funext fun j => DFunLike.congr_fun e₁ _)).symm

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- Two bundle maps that pull `Θ` and `Θ'` back to one connection pull the difference form back to
zero. -/
theorem pullback_differenceForm_eq_zero (hA : P.IsConnection I IP hP A) {F : P.E → T.E}
    {F' : P.E → T'.E} (hF : F ∈ PrincipalBundle.connectionMaps Θ A)
    (hF' : F' ∈ PrincipalBundle.connectionMaps Θ' A) :
    pullback IP (IT.prod IT') (fun p => (F p, F' p)) (differenceForm hΘ hΘ' pol) = 0 := by
  have hact := contMDiff_orbitMap (hT := hP) (contMDiff_id (I := IP) (M := P.E))
  refine ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) (isSmooth_product I G IP) ?_
  have h := pullback_fst_comp_differenceForm hΘ hΘ' pol
    (φ := fun q : P.E × G => ((F q.1, F' q.1), q.2))
    (((hF.1.comp contMDiff_fst).prodMk (hF'.1.comp contMDiff_fst)).prodMk contMDiff_snd)
    (F := F ∘ fun q => op q.2 • q.1) (F' := F' ∘ fun q => op q.2 • q.1)
    fun q => (Prod.ext (hF.2.1 q.2 q.1) (hF'.2.1 q.2 q.1)).symm
  have e : ∀ q : P.E × G, Θ ((F ∘ fun q : P.E × G => op q.2 • q.1) q) ∘L
      mfderiv (IP.prod I) IT (F ∘ fun q : P.E × G => op q.2 • q.1) q =
        A (op q.2 • q.1) ∘L mfderiv (IP.prod I) IP (fun q : P.E × G => op q.2 • q.1) q := fun q =>
    (comp_mfderiv_comp (hF.1.mdifferentiable (by simp)) (hact.mdifferentiable (by simp)) Θ q).trans
      (congrArg (· ∘L _) (hF.2.2 _))
  have e' : ∀ q : P.E × G, Θ' ((F' ∘ fun q : P.E × G => op q.2 • q.1) q) ∘L
      mfderiv (IP.prod I) IT' (F' ∘ fun q : P.E × G => op q.2 • q.1) q =
        A (op q.2 • q.1) ∘L mfderiv (IP.prod I) IP (fun q : P.E × G => op q.2 • q.1) q := fun q =>
    (comp_mfderiv_comp (hF'.1.mdifferentiable (by simp))
      (hact.mdifferentiable (by simp)) Θ' q).trans
      (congrArg (· ∘L _) (hF'.2.2 _))
  rw [funext e, funext e'] at h
  rw [pullback_zero]
  refine (pullback_comp ((hF.1.prodMk hF'.1).mdifferentiable (by simp)) mdifferentiable_fst
    _).symm.trans (h.trans ?_)
  exact FurtherTheory.Transgression.chernSimonsForm_self
    (isConnection_orbitMap (contMDiff_id (I := IP)) hA) pol

end ChernSimons.DataIndependence

end
