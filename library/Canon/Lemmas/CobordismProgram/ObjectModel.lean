import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Objects of the cobordism category from closed manifolds

An object of the cobordism category stores a closed manifold `M ⊆ ℝ^r` with a structure on the
sum of a line and its tangent bundle as the structured cylinder `ℝ × M`.  Here the cylinder is
made from such data, at any time, and the unit circle of the plane, framed by the time direction
and the counterclockwise tangent vector, is an object in dimension two.
-/

namespace CobordismProgram

open Bundle HigherBord
open scoped ContDiff

noncomputable section

variable {r c d : ℕ} {M : Set (Fin r → ℝ)}

/-- The cylinder `ℝ × M` over the point, inside `ℝ^r × ℝ × |Δ^0|_e`. -/
def timeProduct (M : Set (Fin r → ℝ)) : Set (Total r 1 0) :=
  Prod.fst ⁻¹' M

/-- The equations of `ℝ × M` made from equations `F` of `M`: the last one fixes the simplex
coordinate. -/
def timeProductEquation (F : (Fin r → ℝ) → Fin c → ℝ) (e : Ambient r 1 0) : Fin (c + 1) → ℝ :=
  Fin.snoc (F e.1) (e.2.2 0 - 1)

/-- The derivative of the equations of `ℝ × M`. -/
theorem fderiv_timeProductEquation {F : (Fin r → ℝ) → Fin c → ℝ} (hF : ContDiff ℝ ∞ F)
    (x e : Ambient r 1 0) :
    fderiv ℝ (timeProductEquation F) x e = Fin.snoc (fderiv ℝ F x.1 e.1) (e.2.2 0) := by
  let τ : Ambient r 1 0 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
  let fstL : Ambient r 1 0 →L[ℝ] (Fin r → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))
  have hd : HasFDerivAt (timeProductEquation F) (ContinuousLinearMap.pi
      (Fin.lastCases τ fun i =>
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ F x.1)).comp fstL)) x := by
    refine hasFDerivAt_pi.2 fun j => ?_
    induction j using Fin.lastCases with
    | last => simpa [timeProductEquation, τ] using (τ.hasFDerivAt (x := x)).sub_const (1 : ℝ)
    | cast i =>
      have h := (hasFDerivAt_pi'.1 (hF.differentiable (by simp) x.1).hasFDerivAt i).comp x
        (fstL.hasFDerivAt (x := x))
      simpa [timeProductEquation, fstL, Function.comp_def] using h
  rw [hd.fderiv]
  ext j
  induction j using Fin.lastCases with
  | last => simp [τ]
  | cast i => simp [fstL]

/-- Local equations of `M` give local equations of `ℝ × M`. -/
theorem isLocalEquation_timeProductEquation {F : (Fin r → ℝ) → Fin c → ℝ} {x : Total r 1 0}
    (hF : IsLocalEquation M x.1 F) :
    IsLocalEquation (Total.toAmbient '' timeProduct M) x.toAmbient (timeProductEquation F) := by
  obtain ⟨hsm, hsur, U, hU, hxU, hMU⟩ := hF
  refine ⟨?_, fun y => ?_, Prod.fst ⁻¹' U, hU.preimage continuous_fst, hxU, ?_⟩
  · refine contDiff_pi.2 fun j => ?_
    induction j using Fin.lastCases with
    | last =>
      simp only [timeProductEquation, Fin.snoc_last]
      fun_prop
    | cast i =>
      simpa [timeProductEquation, Function.comp_def] using (contDiff_pi.1 hsm i).comp contDiff_fst
  · obtain ⟨v, hv⟩ := hsur (Fin.init y)
    refine ⟨(v, 0, fun _ => y (Fin.last c)), ?_⟩
    rw [fderiv_timeProductEquation hsm]
    change Fin.snoc (fderiv ℝ F x.1 v) _ = y
    rw [hv]
    exact Fin.snoc_init_self y
  · ext e
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, heU⟩
      refine ⟨funext fun j => ?_, heU⟩
      have hy0 : F y.1 = 0 := ((Set.ext_iff.1 hMU _).1 ⟨hy, heU⟩).1
      induction j using Fin.lastCases with
      | last =>
        have h := y.2.2.2
        rw [Fin.sum_univ_one] at h
        simp [timeProductEquation, Total.toAmbient, h]
      | cast i => simpa [timeProductEquation, Total.toAmbient] using congrFun hy0 i
    · rintro ⟨he, heU⟩
      have h1 : e.2.2 0 - 1 = 0 := by
        simpa [timeProductEquation] using congrFun he (Fin.last c)
      have h0 : F e.1 = 0 := funext fun i => by
        simpa [timeProductEquation] using congrFun he i.castSucc
      exact ⟨⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩),
        ((Set.ext_iff.1 hMU e.1).2 ⟨h0, heU⟩).1, rfl⟩, heU⟩

/-- The vertical vectors of `ℝ × M` are a tangent vector of `M` and any time component. -/
theorem mem_verticalSpace_timeProduct (hM : IsSubmanifold d M) {x : Total r 1 0} (hx : x.1 ∈ M)
    (v : (Fin r → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace (timeProduct M) x ↔ v.1 ∈ tangentSpace M x.1 := by
  obtain ⟨c, F, -, hF⟩ := hM x.1 hx
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_timeProductEquation hF) ⟨x, hx, rfl⟩,
    tangentSpace_eq_ker hF hx, LinearMap.mem_ker, LinearMap.mem_ker]
  change fderiv ℝ (timeProductEquation F) x.toAmbient (v.1, v.2, 0) = 0 ↔ _
  rw [fderiv_timeProductEquation hF.1]
  constructor
  · intro h
    exact funext fun i => by simpa [Total.toAmbient] using congrFun h i.castSucc
  · intro h
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simpa [Total.toAmbient] using congrFun h i

/-- The cylinder over a compact submanifold is a family over the point. -/
theorem isFamily_timeProduct (hM : IsSubmanifold d M) (hc : IsCompact M) :
    IsFamily (d + 1) Set.univ (timeProduct M) where
  mem_domain _ _ := trivial
  isCompact_inter _ _ hK := hc.prod hK
  submersion x hx := by
    obtain ⟨c, F, hdim, hF⟩ := hM x.1 hx
    refine ⟨⟨x, hx, rfl⟩, c + 1, timeProductEquation F, ?_, isLocalEquation_timeProductEquation hF,
      fun e he => (isLocalEquation_timeProductEquation hF).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      simp only [Module.finrank_pi, Fintype.card_fin] at hdim
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A compact submanifold of dimension `d` of `ℝ^r` with a structure on the sum of its tangent
bundle and a line, given on pairs of a point and a pair of a tangent vector and a number, is an
object of the cobordism category in dimension `d + 1` at every time: its cylinder is the graph of
the translation invariant structure on `ℝ × M`. -/
theorem exists_cobObj_of_isSubmanifold (hM : IsSubmanifold d M) (hc : IsCompact M)
    (σ : (Fin r → ℝ) × ((Fin r → ℝ) × ℝ) → TotalSpace F E)
    (hσ : ContinuousOn σ {q | q.1 ∈ M ∧ q.2.1 ∈ tangentSpace M q.1})
    (hlin : ∀ p ∈ M, ∃ (b : X) (L : (tangentSpace M p × ℝ) ≃ₗ[ℝ] E b),
      ∀ w : tangentSpace M p × ℝ, σ (p, ((w.1 : Fin r → ℝ), w.2)) = TotalSpace.mk' F b (L w))
    (a : ℝ) :
    ∃ A : CobObj F E (d + 1) 0, (∀ s, A.time s = a) ∧ ∀ z, z ∈ A.cylinder ↔
      ∃ p ∈ M, ∃ v ∈ tangentSpace M p, ∃ t b : ℝ,
        z = (((extendZero r p, fun _ => t, graphParam z), (extendZero r v, fun _ => b)),
          σ (p, (v, b))) := by
  let f : verticalBundle (timeProduct M) → TotalSpace F E := fun q =>
    σ (q.1.1.1, (q.1.2.1, q.1.2.2 0))
  have hmem : ∀ q : verticalBundle (timeProduct M),
      q.1.1.1 ∈ M ∧ q.1.2.1 ∈ tangentSpace M q.1.1.1 :=
    fun q => ⟨q.2.1, (mem_verticalSpace_timeProduct hM q.2.1 _).1 q.2.2⟩
  have hcont : Continuous f :=
    hσ.comp_continuous ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((continuous_apply 0).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) hmem
  have hbun : IsBundleMap F (timeProduct M) f := by
    refine ⟨hcont, fun x => ?_⟩
    obtain ⟨b, L, hL⟩ := hlin x.1.1 x.2
    let T : verticalSpace (timeProduct M) x.1 ≃ₗ[ℝ] (tangentSpace M x.1.1 × ℝ) :=
      { toFun := fun v => (⟨v.1.1, (mem_verticalSpace_timeProduct hM x.2 _).1 v.2⟩, v.1.2 0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(w.1.1, fun _ => w.2), (mem_verticalSpace_timeProduct hM x.2 _).2 w.1.2⟩
        left_inv := fun v =>
          Subtype.ext (Prod.ext rfl (funext fun i => congrArg v.1.2 (Subsingleton.elim 0 i)))
        right_inv := fun _ => rfl }
    exact ⟨b, T.trans L, fun v => hL (T v)⟩
  refine ⟨⟨fun _ => a, ⟨fun _ => a, contDiff_const, fun _ => rfl⟩, bundleGraph f, ?_,
    .of_isFamily (isFamily_timeProduct hM hc) hbun rfl⟩, fun _ => rfl, fun z => ⟨?_, ?_⟩⟩
  · rintro t _ ⟨q, rfl⟩
    let x' : Total r 1 0 := (q.1.1.1, fun i => q.1.1.2.1 i + t, q.1.1.2.2)
    have hx' : x'.1 ∈ M := q.2.1
    exact ⟨⟨(x', q.1.2), hx', (mem_verticalSpace_timeProduct hM hx' _).2 (hmem q).2⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨_, (hmem q).1, _, (hmem q).2, q.1.1.2.1 0, q.1.2.2 0, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_)) rfl
    · exact funext fun i => congrArg q.1.1.2.1 (Subsingleton.elim i 0)
    · exact funext fun i => congrArg q.1.2.2 (Subsingleton.elim i 0)
  · rintro ⟨p, hp, v, hv, t, b, hz⟩
    exact ⟨⟨((p, fun _ => t, graphParam z), (v, fun _ => b)), hp,
      (mem_verticalSpace_timeProduct hM hp _).2 hv⟩, hz.symm⟩

/-! ### A point -/

/-- A point of `ℝ^r` is a submanifold of dimension zero. -/
theorem isSubmanifold_singleton (v : Fin r → ℝ) : IsSubmanifold 0 ({v} : Set (Fin r → ℝ)) := by
  rintro p rfl
  refine ⟨r, fun q => q - p, by simp, contDiff_id.sub contDiff_const, fun y => ⟨y, ?_⟩, Set.univ,
    isOpen_univ, trivial, ?_⟩
  · rw [fderiv_sub_const, fderiv_fun_id]
    rfl
  · ext q
    simp [sub_eq_zero]

/-! ### The circle -/

/-- The unit circle of the plane. -/
def unitCircle : Set (Fin 2 → ℝ) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1}

/-- The equation of the unit circle. -/
def unitCircleEquation (p : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ => p 0 ^ 2 + p 1 ^ 2 - 1

/-- The derivative of the equation of the unit circle. -/
theorem fderiv_unitCircleEquation (p v : Fin 2 → ℝ) :
    fderiv ℝ unitCircleEquation p v = fun _ => 2 * p 0 * v 0 + 2 * p 1 * v 1 := by
  let coord : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hd : HasFDerivAt unitCircleEquation (ContinuousLinearMap.pi fun _ : Fin 1 =>
      (2 * p 0) • coord 0 + (2 * p 1) • coord 1) p := by
    refine hasFDerivAt_pi.2 fun _ => ?_
    have h := (((coord 0).hasFDerivAt (x := p)).pow 2).add (((coord 1).hasFDerivAt (x := p)).pow 2)
    exact (h.sub_const 1).congr_fderiv (by simp [coord, two_mul, add_smul])
  rw [hd.fderiv]
  funext i
  simp [coord]

/-- The equation of the unit circle is a local equation at each of its points. -/
theorem isLocalEquation_unitCircle {p : Fin 2 → ℝ} (hp : p ∈ unitCircle) :
    IsLocalEquation unitCircle p unitCircleEquation := by
  refine ⟨contDiff_pi.2 fun _ => ?_, fun y => ⟨(y 0 / 2) • p, ?_⟩, Set.univ, isOpen_univ, trivial,
    ?_⟩
  · simp only [unitCircleEquation]
    fun_prop
  · rw [fderiv_unitCircleEquation]
    funext i
    rw [Subsingleton.elim i 0]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    linear_combination y 0 * hp'
  · ext q
    simp [unitCircle, unitCircleEquation, funext_iff, sub_eq_zero]

/-- The tangent vectors of the unit circle are orthogonal to the radius. -/
theorem mem_tangentSpace_unitCircle {p : Fin 2 → ℝ} (hp : p ∈ unitCircle) (v : Fin 2 → ℝ) :
    v ∈ tangentSpace unitCircle p ↔ p 0 * v 0 + p 1 * v 1 = 0 := by
  rw [tangentSpace_eq_ker (isLocalEquation_unitCircle hp) hp, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_unitCircleEquation]
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    linarith
  · intro h
    funext i
    simp only [Pi.zero_apply]
    linarith

/-- The unit circle is a compact submanifold of dimension one. -/
theorem isSubmanifold_unitCircle : IsSubmanifold 1 unitCircle :=
  fun _ hp => ⟨1, unitCircleEquation, by simp, isLocalEquation_unitCircle hp⟩

/-- The unit circle is compact. -/
theorem isCompact_unitCircle : IsCompact unitCircle := by
  refine (isCompact_Icc (a := fun _ : Fin 2 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun p hp => ?_
  have h : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  constructor <;> intro i <;> fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1),
      sq_nonneg (p 1 + 1), sq_nonneg (p 1 - 1)]

/-- In dimension two the unit circle, framed by the direction of time and the counterclockwise
unit tangent vector, is an object over the bundle `ℝ^2` over a point: the cylinder over the
circle has a point over each time and each point of the circle, its vertical vectors are sent to
the pair of their time component and their angular component. -/
theorem exists_cobObj_unitCircle (a : ℝ) :
    ∃ A : CobObj (Fin 2 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 2 → ℝ)) 2 0,
      (∀ s, A.time s = a) ∧ ∀ z, z ∈ A.cylinder ↔
        ∃ p ∈ unitCircle, ∃ v : Fin 2 → ℝ, p 0 * v 0 + p 1 * v 1 = 0 ∧ ∃ t b : ℝ,
          z = (((extendZero 2 p, fun _ => t, graphParam z), (extendZero 2 v, fun _ => b)),
            TotalSpace.mk PUnit.unit ![b, p 0 * v 1 - p 1 * v 0]) := by
  let σ : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × ℝ) →
      TotalSpace (Fin 2 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 2 → ℝ)) :=
    fun q => TotalSpace.mk PUnit.unit ![q.2.2, q.1 0 * q.2.1 1 - q.1 1 * q.2.1 0]
  have hσ : Continuous σ := by
    have h : Continuous fun q : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × ℝ) =>
        (![q.2.2, q.1 0 * q.2.1 1 - q.1 1 * q.2.1 0] : Fin 2 → ℝ) :=
      continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    exact (Bundle.Trivial.homeomorphProd PUnit.{1} (Fin 2 → ℝ)).symm.continuous.comp
      (continuous_const.prodMk h)
  have hlin : ∀ p ∈ unitCircle, ∃ (b : PUnit.{1})
      (L : (tangentSpace unitCircle p × ℝ) ≃ₗ[ℝ] Bundle.Trivial PUnit.{1} (Fin 2 → ℝ) b),
      ∀ w : tangentSpace unitCircle p × ℝ,
        σ (p, ((w.1 : Fin 2 → ℝ), w.2)) = TotalSpace.mk' (Fin 2 → ℝ) b (L w) := by
    intro p hp
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    let L : (tangentSpace unitCircle p × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun w => ![w.2, p 0 * (w.1 : Fin 2 → ℝ) 1 - p 1 * (w.1 : Fin 2 → ℝ) 0]
        map_add' := fun u w => by
          funext i
          fin_cases i <;> simp
          ring
        map_smul' := fun k w => by
          funext i
          fin_cases i <;> simp
          ring
        invFun := fun u => (⟨![-(u 1 * p 1), u 1 * p 0],
          (mem_tangentSpace_unitCircle hp _).2 (by simp; ring)⟩, u 0)
        left_inv := fun w => by
          have hw := (mem_tangentSpace_unitCircle hp _).1 w.1.2
          refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
          fin_cases i <;> simp
          · linear_combination (w.1 : Fin 2 → ℝ) 0 * hp' - p 0 * hw
          · linear_combination (w.1 : Fin 2 → ℝ) 1 * hp' - p 1 * hw
        right_inv := fun u => by
          funext i
          fin_cases i <;> simp
          linear_combination u 1 * hp' }
    exact ⟨PUnit.unit, L, fun _ => rfl⟩
  obtain ⟨A, hA, hcyl⟩ := exists_cobObj_of_isSubmanifold isSubmanifold_unitCircle
    isCompact_unitCircle σ hσ.continuousOn hlin a
  refine ⟨A, hA, fun z => (hcyl z).trans ?_⟩
  constructor
  · rintro ⟨p, hp, v, hv, t, b, h⟩
    exact ⟨p, hp, v, (mem_tangentSpace_unitCircle hp v).1 hv, t, b, h⟩
  · rintro ⟨p, hp, v, hv, t, b, h⟩
    exact ⟨p, hp, v, (mem_tangentSpace_unitCircle hp v).2 hv, t, b, h⟩

end

end CobordismProgram
