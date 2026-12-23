import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.Data
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.SimplexExtension
import Canon.Lemmas.Topology.VectorBundleSum

/-!
# A disc moved by a smooth pair

A smooth orthonormal pair and a smooth tilt over an extended simplex move the standard disc to a
smooth family of round discs, and continuous orthonormal frames of fibres are a structure on it.

## Main definitions

* `CobordismProgram.RoundDiscs.modelSet D`: the tilted discs in the standard plane.
* `CobordismProgram.RoundDiscs.movedSet U D`: their images under the pair.

## Main results

* `CobordismProgram.RoundDiscs.exists_disc`: a family of round discs with these data.
-/

open CategoryTheory Simplicial Opposite Set Bundle HigherBord HigherCat Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace CobordismProgram.RoundDiscs

variable {l r : ℕ}

/-- The times of a tilted disc. -/
def times (c w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)]

/-- The tilted discs in the standard plane over the parameters. -/
def modelSet (D : ExtSimplex l → Fin 2 → ℝ) : Set (Total 2 2 l) :=
  {x | x.2.1 = times (D x.2.2) x.1 ∧ x.1 0 ^ 2 + x.1 1 ^ 2 < 4}

/-- The discs moved into the planes of a pair. -/
def movedSet (U : ExtSimplex l → Fin 2 → Fin r → ℝ) (D : ExtSimplex l → Fin 2 → ℝ) :
    Set (Total r 2 l) :=
  (fun x : Total 2 2 l => (x.1 0 • U x.2.2 0 + x.1 1 • U x.2.2 1, x.2)) '' modelSet D

/-- The equations of the model. -/
def modelEquation (D : (Fin (l + 1) → ℝ) → Fin 2 → ℝ) (e : Ambient 2 2 l) : Fin 3 → ℝ :=
  ![e.2.1 0 - (D e.2.2 0 * e.1 0 + D e.2.2 1 * e.1 1), e.2.1 1 + (e.1 0 ^ 2 + e.1 1 ^ 2),
    ∑ i, e.2.2 i - 1]

/-- The equations are smooth. -/
theorem contDiff_modelEquation {D : (Fin (l + 1) → ℝ) → Fin 2 → ℝ} (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (modelEquation D) := by
  have hd : ∀ i, ContDiff ℝ ∞ fun e : Ambient 2 2 l => D e.2.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (hD.comp (contDiff_snd.snd))
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 2 2 l =>
      e.2.1 0 - (D e.2.2 0 * e.1 0 + D e.2.2 1 * e.1 1)
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 2 2 l => e.2.1 1 + (e.1 0 ^ 2 + e.1 1 ^ 2)
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 2 2 l => ∑ i, e.2.2 i - 1
    fun_prop

/-- The derivative of the equations. -/
theorem fderiv_modelEquation {D : (Fin (l + 1) → ℝ) → Fin 2 → ℝ} (hD : ContDiff ℝ ∞ D)
    (x e : Ambient 2 2 l) :
    fderiv ℝ (modelEquation D) x e =
      ![e.2.1 0 - (fderiv ℝ D x.2.2 e.2.2 0 * x.1 0 + D x.2.2 0 * e.1 0 +
          (fderiv ℝ D x.2.2 e.2.2 1 * x.1 1 + D x.2.2 1 * e.1 1)),
        e.2.1 1 + 2 * (x.1 0 * e.1 0 + x.1 1 * e.1 1), ∑ i, e.2.2 i] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_modelEquation hD).differentiable (by simp) x) fun i => ?_
  have hl : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hd : ∀ j, HasDerivAt (fun s : ℝ => D (x.2.2 + s • e.2.2) j) (fderiv ℝ D x.2.2 e.2.2 j) 0 :=
    hasDerivAt_pi.1 (((hD.differentiable (by simp)) _).hasFDerivAt.hasLineDerivAt e.2.2)
  fin_cases i
  · refine ((hl (x.2.1 0) (e.2.1 0)).sub (((hd 0).mul (hl (x.1 0) (e.1 0))).add
      ((hd 1).mul (hl (x.1 1) (e.1 1))))).congr_deriv ?_
    simp
  · refine ((hl (x.2.1 1) (e.2.1 1)).add (((hl (x.1 0) (e.1 0)).pow 2).add
      ((hl (x.1 1) (e.1 1)).pow 2))).congr_deriv ?_
    simp
    ring
  · exact (HasDerivAt.fun_sum fun i _ => hl (x.2.2 i) (e.2.2 i)).sub_const 1

/-- The equations cut out the model. -/
theorem isLocalEquation_model {D : (Fin (l + 1) → ℝ) → Fin 2 → ℝ} (hD : ContDiff ℝ ∞ D)
    {D₀ : ExtSimplex l → Fin 2 → ℝ} (hD₀ : ∀ s, D s.1 = D₀ s) {x : Total 2 2 l}
    (hx : x ∈ modelSet D₀) :
    IsLocalEquation (Total.toAmbient '' modelSet D₀) x.toAmbient (modelEquation D) := by
  refine ⟨contDiff_modelEquation hD, fun y => ?_, {e | e.1 0 ^ 2 + e.1 1 ^ 2 < 4},
    isOpen_lt (by fun_prop) continuous_const, hx.2, Set.ext fun e => ?_⟩
  · let σ : Fin (l + 1) → ℝ := Pi.single 0 (y 2)
    refine ⟨(0, ![y 0 + (fderiv ℝ D x.2.2.1 σ 0 * x.1 0 + fderiv ℝ D x.2.2.1 σ 1 * x.1 1), y 1],
      σ), ?_⟩
    rw [fderiv_modelEquation hD]
    funext i
    fin_cases i <;> simp [Total.toAmbient, σ]
  constructor
  · rintro ⟨⟨q, ⟨hq, -⟩, rfl⟩, he⟩
    refine ⟨?_, he⟩
    show modelEquation D q.toAmbient = 0
    funext i
    fin_cases i
    · simp [modelEquation, Total.toAmbient, hq, times, hD₀]
    · simp [modelEquation, Total.toAmbient, hq, times]
    · simp [modelEquation, Total.toAmbient, q.2.2.2]
  · rintro ⟨h, he⟩
    change modelEquation D e = 0 at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [modelEquation] at h0 h1 h2
    let q : Total 2 2 l := (e.1, e.2.1, ⟨e.2.2, by linarith⟩)
    refine ⟨⟨q, ⟨funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), he⟩, rfl⟩, he⟩
    · simp [q, times, ← hD₀]
      linarith
    · simp [q, times]
      linarith

/-- The model moved into the ambient space of the pair. -/
def planeMap (U : (Fin (l + 1) → ℝ) → Fin 2 → Fin r → ℝ) (e : Ambient 2 2 l) : Ambient r 2 l :=
  (e.1 0 • U e.2.2 0 + e.1 1 • U e.2.2 1, e.2)

/-- The map keeps the times and the parameters to first order. -/
theorem fderiv_planeMap_snd {U : (Fin (l + 1) → ℝ) → Fin 2 → Fin r → ℝ} (hU : ContDiff ℝ ∞ U)
    (x e : Ambient 2 2 l) : (fderiv ℝ (planeMap U) x e).2 = e.2 := by
  have hd : DifferentiableAt ℝ (planeMap U) x := by
    refine ContDiff.differentiable ?_ (n := ∞) (by simp) x
    unfold planeMap
    fun_prop
  exact DFunLike.congr_fun (hd.hasFDerivAt.snd.unique hasFDerivAt_snd) e

/-- Along the plane the derivative of the map is the pair. -/
theorem fderiv_planeMap_fibre {U : (Fin (l + 1) → ℝ) → Fin 2 → Fin r → ℝ}
    (hU : ContDiff ℝ ∞ U) (x e : Ambient 2 2 l) (he : e.2.2 = 0) :
    fderiv ℝ (planeMap U) x e = (e.1 0 • U x.2.2 0 + e.1 1 • U x.2.2 1, e.2) := by
  have hd : DifferentiableAt ℝ (planeMap U) x := by
    refine ContDiff.differentiable ?_ (n := ∞) (by simp) x
    unfold planeMap
    fun_prop
  refine Prod.ext ?_ (fderiv_planeMap_snd hU x e)
  have h := (hasFDerivAt_fst.comp x hd.hasFDerivAt).hasLineDerivAt e
  refine HasDerivAt.unique h ?_
  have e' : (fun t : ℝ => (Prod.fst ∘ planeMap U) (x + t • e)) = fun t =>
      (x.1 0 + t * e.1 0) • U x.2.2 0 + (x.1 1 + t * e.1 1) • U x.2.2 1 := funext fun t => by
    simp [planeMap, he]
  rw [e']
  have hl : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  exact ((hl _ _).smul_const _).add ((hl _ _).smul_const _)

variable {U : ExtSimplex l → Fin 2 → Fin r → ℝ} {D : ExtSimplex l → Fin 2 → ℝ}
  (hU : ∀ s, IsOrthPair (U s))
include hU

/-- The coordinates of a moved point. -/
theorem coords_moved (s : ExtSimplex l) (w : Fin 2 → ℝ) :
    (fun i => (w 0 • U s 0 + w 1 • U s 1) ⬝ᵥ U s i) = w :=
  funext ((hU s).combination_dot w)

variable (hUs : ExtSimplex.IsSmooth U) (hDs : ExtSimplex.IsSmooth D)
include hUs hDs

/-- **Submersivity passes from the model to the moved discs**, and the tangent planes are those
of the pair. -/
theorem submersive_moved {x : Total 2 2 l} (hx : x ∈ modelSet D) :
    (∀ {G : Type} [AddCommGroup G] [Module ℝ G] {p : Ambient 2 2 l →ₗ[ℝ] G} {T : Submodule ℝ G}
        (p' : Ambient r 2 l →ₗ[ℝ] G) (_ : ∀ e e', e'.2 = e.2 → p' e' = p e),
        IsSubmersiveOnAt (2 + l) (Total.toAmbient '' modelSet D) p T x.toAmbient →
          IsSubmersiveOnAt (2 + l) (Total.toAmbient '' movedSet U D) p' T
            (Total.toAmbient (x.1 0 • U x.2.2 0 + x.1 1 • U x.2.2 1, x.2))) ∧
      ∀ u : (Fin r → ℝ) × (Fin 2 → ℝ),
        u ∈ verticalSpace (movedSet U D) (x.1 0 • U x.2.2 0 + x.1 1 • U x.2.2 1, x.2) ↔
          ∃ a : Fin 2 → ℝ, u = (a 0 • U x.2.2 0 + a 1 • U x.2.2 1,
            ![D x.2.2 0 * a 0 + D x.2.2 1 * a 1, -(2 * (x.1 0 * a 0 + x.1 1 * a 1))]) := by
  obtain ⟨U', hU', hUU⟩ := hUs
  obtain ⟨D', hD', hDD⟩ := hDs
  have hΦ : ContDiff ℝ ∞ (planeMap U') := by
    unfold planeMap
    fun_prop
  have hΦx : planeMap U' x.toAmbient =
      Total.toAmbient (x.1 0 • U x.2.2 0 + x.1 1 • U x.2.2 1, x.2) := by
    simp [planeMap, Total.toAmbient, hUU]
  have hinj : Function.Injective (fderiv ℝ (planeMap U') x.toAmbient) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    have h2 : e.2 = 0 := (fderiv_planeMap_snd hU' _ e).symm.trans (congrArg Prod.snd he)
    rw [fderiv_planeMap_fibre hU' _ e (congrArg Prod.snd h2)] at he
    refine Prod.ext ((hU x.2.2).combination_injective (m' := 0) ?_) h2
    simpa [Total.toAmbient, hUU] using congrArg Prod.fst he
  have h1 : ∀ᶠ z in 𝓝 x.toAmbient, z ∈ Total.toAmbient '' modelSet D →
      planeMap U' z ∈ Total.toAmbient '' movedSet U D := Eventually.of_forall fun z hz => by
    obtain ⟨q, hq, rfl⟩ := hz
    exact ⟨_, ⟨q, hq, rfl⟩, by simp [planeMap, Total.toAmbient, hUU]⟩
  have h2 : ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ y in 𝓝 (planeMap U' x.toAmbient),
      y ∈ Total.toAmbient '' movedSet U D →
        y ∈ planeMap U' '' (Total.toAmbient '' modelSet D ∩ W) := fun W hW => by
    let Ψ : Ambient r 2 l → Ambient 2 2 l := fun e => (fun i => e.1 ⬝ᵥ U' e.2.2 i, e.2)
    have hΨc : Continuous Ψ := by
      have := hU'.continuous
      unfold Ψ dotProduct
      fun_prop
    have hΨ : ∀ q : Total 2 2 l, Ψ (planeMap U' q.toAmbient) = q.toAmbient := fun q =>
      Prod.ext (funext fun i => by
        simpa [Ψ, planeMap, Total.toAmbient, hUU] using congrFun (coords_moved hU q.2.2 q.1) i) rfl
    filter_upwards [hΨc.continuousAt.preimage_mem_nhds ((hΨ x).symm ▸ hW)] with y hyW
    rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have e : planeMap U' q.toAmbient =
        Total.toAmbient (q.1 0 • U q.2.2 0 + q.1 1 • U q.2.2 1, q.2) := by
      simp [planeMap, Total.toAmbient, hUU]
    refine ⟨q.toAmbient, ⟨⟨q, hq, rfl⟩, ?_⟩, e⟩
    rw [← hΨ q, e]
    exact hyW
  refine ⟨fun {G} _ _ {p T} p' hp h => ?_, fun u => ?_⟩
  · exact hΦx ▸ h.image hΦ hinj h1 h2 fun e => hp e _ (fderiv_planeMap_snd hU' _ e)
  have hxM : x.toAmbient ∈ Total.toAmbient '' modelSet D := ⟨x, hx, rfl⟩
  have hF := isLocalEquation_model hD' hDD hx
  show (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace _ _ ↔ _
  rw [← hΦx, tangentSpace_image hF hxM hΦ hinj h1 h2, tangentSpace_eq_ker hF hxM]
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_modelEquation hD']
  constructor
  · rintro ⟨e, he, hu⟩
    have he2 : e.2 = (u.2, 0) := (fderiv_planeMap_snd hU' _ e).symm.trans (congrArg Prod.snd hu)
    rw [fderiv_planeMap_fibre hU' _ e (congrArg Prod.snd he2)] at hu
    have he0 := congrFun he 0
    have he1 := congrFun he 1
    simp [he2, Total.toAmbient, hDD] at he0 he1
    refine ⟨e.1, Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · simpa [Total.toAmbient, hUU] using (congrArg Prod.fst hu).symm
    · simp
      linarith
    · simp
      linarith
  · rintro ⟨a, rfl⟩
    refine ⟨(a, ![D x.2.2 0 * a 0 + D x.2.2 1 * a 1, -(2 * (x.1 0 * a 0 + x.1 1 * a 1))], 0),
      ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [Total.toAmbient, hDD]
    · rw [fderiv_planeMap_fibre hU' _ _ rfl]
      simp [Total.toAmbient, hUU]

omit hU hUs hDs in
/-- The intervals `[-4, -2] ≤ [2, 4]` over an extended simplex. -/
def intervals (k : Fin 2 → ℕ) (l : ℕ) : ∀ i, IntSimplex (k i) l := fun i =>
  { a := fun j _ => if (j : ℕ) = 0 then -4 else 2
    b := fun j _ => if (j : ℕ) = 0 then -2 else 4
    smooth_a := fun _ => ExtSimplex.isSmooth_const _
    smooth_b := fun _ => ExtSimplex.isSmooth_const _
    lt := fun j _ => by split_ifs <;> norm_num
    a_mono := fun j j' hj _ => by
      have : (j : ℕ) ≤ (j' : ℕ) := hj
      split_ifs <;> first | omega | norm_num
    b_mono := fun j j' hj _ => by
      have : (j : ℕ) ≤ (j' : ℕ) := hj
      split_ifs <;> first | omega | norm_num }

omit hU hUs hDs in
/-- The times of a disc are far from the ends of its box. -/
theorem times_bounds {c w : Fin 2 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1)
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4) :
    (-2 < times c w 0 ∧ times c w 0 < 2) ∧ -4 < times c w 1 ∧ times c w 1 ≤ 0 := by
  have : (c 0 * w 0 + c 1 * w 1) ^ 2 < 2 ^ 2 := by
    nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)]
  exact ⟨abs_lt.1 (abs_lt_of_sq_lt_sq this zero_le_two),
    by simpa [times] using neg_lt_neg hw, by
    show -(w 0 ^ 2 + w 1 ^ 2) ≤ 0
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]⟩

omit hUs hDs in
/-- The moved discs are bounded in the space of the pair. -/
theorem isBounded_movedSet : Bornology.IsBounded (Prod.fst '' movedSet U D) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin r → ℝ)) (r := 4)).subset ?_
  rintro _ ⟨_, ⟨x, ⟨-, hw⟩, rfl⟩, rfl⟩
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_)
  have h0 := abs_le.1 ((hU x.2.2).abs_le_one 0 i)
  have h1 := abs_le.1 ((hU x.2.2).abs_le_one 1 i)
  rw [Real.norm_eq_abs]
  show |x.1 0 * U x.2.2 0 i + x.1 1 * U x.2.2 1 i| ≤ 4
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x.1 0 - U x.2.2 0 i), sq_nonneg (x.1 1 - U x.2.2 1 i),
    sq_nonneg (x.1 0 + U x.2.2 0 i), sq_nonneg (x.1 1 + U x.2.2 1 i)]

/-- The moved discs are closed over the box. -/
theorem mem_movedSet_of_mem_closure (k : Fin 2 → ℕ) {y : HigherBord.Total r 2 l}
    (hy : y ∈ closure (movedSet U D)) (hbox : y.2 ∈ boxFamily (intervals k l)) :
    y ∈ movedSet U D := by
  let co : HigherBord.Total r 2 l → Fin 2 → ℝ := fun y i => y.1 ⬝ᵥ U y.2.2 i
  have hUc := continuous_of_isSmooth hUs
  have hDc := continuous_of_isSmooth hDs
  have hcl : IsClosed {y : HigherBord.Total r 2 l |
      y.1 = co y 0 • U y.2.2 0 + co y 1 • U y.2.2 1 ∧ y.2.1 = times (D y.2.2) (co y)} := by
    unfold co times dotProduct HigherBord.Total
    refine (isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_) <;> fun_prop
  have hsub : movedSet U D ⊆ {y : HigherBord.Total r 2 l |
      y.1 = co y 0 • U y.2.2 0 + co y 1 • U y.2.2 1 ∧ y.2.1 = times (D y.2.2) (co y)} := by
    rintro _ ⟨x, ⟨ht, -⟩, rfl⟩
    have e : co (x.1 0 • U x.2.2 0 + x.1 1 • U x.2.2 1, x.2) = x.1 := coords_moved hU x.2.2 x.1
    exact ⟨by rw [e], by rw [e]; exact ht⟩
  obtain ⟨h1, h2⟩ := closure_minimal hsub hcl hy
  refine ⟨(co y, y.2), ⟨h2, ?_⟩, Prod.ext h1.symm rfl⟩
  have h := (hbox 1).1
  rw [h2] at h
  simp [intervals, times] at h
  linarith

variable (hD : ∀ s, D s 0 ^ 2 + D s 1 ^ 2 ≤ 1) {k : Fin 2 → ℕ}
include hD

/-- The moved discs as an embedded bordism. -/
def movedSimplex (hk : ∀ i, 1 ≤ k i) : PBordSimplex r 2 2 k l where
  I := intervals k l
  M := movedSet U D
  subset_box := by
    rintro _ ⟨x, ⟨ht, hw⟩, rfl⟩ i
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := times_bounds (hD x.2.2) hw
    have hlast : ((Fin.last (k i) : Fin (k i + 1)) : ℕ) ≠ 0 := by
      simpa using Nat.one_le_iff_ne_zero.1 (hk i)
    simp only [intervals, Fin.val_zero, if_true, if_neg hlast, ht]
    revert i
    exact Fin.forall_fin_two.2 ⟨fun _ => ⟨by linarith, by linarith⟩,
      fun _ => ⟨by linarith, by linarith⟩⟩
  isBounded := isBounded_movedSet hU
  isClosed _ hy hbox := mem_movedSet_of_mem_closure hU hUs hDs k hy hbox
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded (isBounded_movedSet hU)
    (fun _ hy hbox => mem_movedSet_of_mem_closure hU hUs hDs k hy hbox) hK hKc
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨D', hD', hDD⟩ := id hDs
    refine (submersive_moved hU hUs hDs hx).1 (p := simplexProj 2 2 l) _
      (fun e e' h => congrArg Prod.snd h)
      ⟨⟨x, hx, rfl⟩, 3, modelEquation D', ?_, isLocalEquation_model hD' hDD hx, fun e he => ?_,
        fun σ hσ => ?_⟩
    · simp [Module.finrank_prod, Ambient]
      omega
    · rw [fderiv_modelEquation hD'] at he
      simpa [simplexDirection, simplexProj] using congrFun he 2
    · refine ⟨(0, ![fderiv ℝ D' x.2.2.1 σ 0 * x.1 0 + fderiv ℝ D' x.2.2.1 σ 1 * x.1 1, 0], σ),
        ?_, rfl⟩
      rw [fderiv_modelEquation hD']
      have : ∑ i, σ i = 0 := by simpa [simplexDirection] using hσ
      funext i
      fin_cases i <;> simp [Total.toAmbient, this]
  cut_submersive := by
    rintro i j _ ⟨x, hx, rfl⟩ ha hb
    obtain ⟨D', hD', hDD⟩ := id hDs
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := times_bounds (hD x.2.2) hx.2
    simp only [intervals, hx.1] at ha hb
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exfalso
      split_ifs at ha hb <;> linarith
    refine (submersive_moved hU hUs hDs hx).1 (p := cutProj 2 2 l 1) _
      (fun e e' h => by show (fun m : {m // _} => e'.2.1 m.1, e'.2.2) = _; rw [h]; rfl)
      ⟨⟨x, hx, rfl⟩, 3, modelEquation D', ?_, isLocalEquation_model hD' hDD hx, fun e he => ?_,
        fun q hq => ?_⟩
    · simp [Module.finrank_prod, Ambient]
      omega
    · rw [fderiv_modelEquation hD'] at he
      exact ⟨trivial, by simpa [simplexDirection, cutProj] using congrFun he 2⟩
    · have hne : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := fun e => by
        simp [times, e] at ha hb
        split_ifs at ha hb <;> linarith
      let a : Fin 2 → ℝ := (-(q.1 ⟨1, le_rfl⟩) / (2 * (x.1 0 ^ 2 + x.1 1 ^ 2))) • x.1
      refine ⟨(a, ![fderiv ℝ D' x.2.2.1 q.2 0 * x.1 0 + D' x.2.2.1 0 * a 0 +
        (fderiv ℝ D' x.2.2.1 q.2 1 * x.1 1 + D' x.2.2.1 1 * a 1), q.1 ⟨1, le_rfl⟩], q.2), ?_, ?_⟩
      · rw [fderiv_modelEquation hD']
        have : ∑ i, q.2 i = 0 := by simpa [simplexDirection] using hq.2
        funext i
        fin_cases i
        · simp [Total.toAmbient]
        · simp [Total.toAmbient, a]
          field_simp
          ring
        · simp [Total.toAmbient, this]
      · refine Prod.ext (funext fun m => ?_) rfl
        obtain ⟨m, hm⟩ := m
        obtain rfl : m = 1 := le_antisymm (Fin.le_last m) hm
        rfl

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **Round discs from smooth planes and continuous frames.** -/
theorem exists_disc (hk : ∀ i, 1 ≤ k i) (x : C(ExtSimplex l, X))
    (b : ∀ s, Fin 2 → E (x s)) (hb : ∀ s, Orthonormal ℝ (b s))
    (hbc : ∀ i, Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (x s) (b s i)) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l,
      IsRoundDiscFamily E p.1.1 (p.1.2 0) ∧
        ∀ s, IsDiscAt (p.1.2 0) s (fun i => extendZero r (U s i)) (D s) (x s) (b s) := by
  let τ := movedSimplex hU hUs hDs hD hk
  have hvert : ∀ q : τ.M, ∀ u : (Fin r → ℝ) × (Fin 2 → ℝ), u ∈ verticalSpace τ.M q.1 ↔
      ∃ a : Fin 2 → ℝ, u = (a 0 • U q.1.2.2 0 + a 1 • U q.1.2.2 1,
        ![D q.1.2.2 0 * a 0 + D q.1.2.2 1 * a 1,
          -(2 * ((q.1.1 ⬝ᵥ U q.1.2.2 0) * a 0 + (q.1.1 ⬝ᵥ U q.1.2.2 1) * a 1))]) := by
    rintro ⟨_, x', hx', rfl⟩ u
    simp only [(hU x'.2.2).combination_dot]
    exact (submersive_moved hU hUs hDs hx').2 u
  let triv : ∀ q : τ.M, verticalSpace τ.M q.1 ≃ₗ[ℝ] E (x q.1.2.2) := fun q =>
    { toFun := fun u => (u.1.1 ⬝ᵥ U q.1.2.2 0) • b q.1.2.2 0 + (u.1.1 ⬝ᵥ U q.1.2.2 1) • b q.1.2.2 1
      map_add' := fun u u' => by simp [add_dotProduct, add_smul]; abel
      map_smul' := fun t u => by simp [smul_smul]
      invFun := fun e => ⟨_, (hvert q _).2 ⟨fun i => inner ℝ (b q.1.2.2 i) e, rfl⟩⟩
      left_inv := fun u => by
        obtain ⟨a, ha⟩ := (hvert q u.1).1 u.2
        refine Subtype.ext ?_
        simp [ha, (hU q.1.2.2).combination_dot, inner_add_right, inner_smul_right,
          orthonormal_iff_ite.1 (hb q.1.2.2), (hb q.1.2.2).1]
      right_inv := fun e => by
        simp only [(hU q.1.2.2).combination_dot fun i => inner ℝ (b q.1.2.2 i) e]
        exact combination_inner (hb q.1.2.2) e }
  have hbase : Continuous fun q : τ.M => x q.1.2.2 :=
    x.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hcont : Continuous fun q : verticalBundle τ.M => TotalSpace.mk'
      (EuclideanSpace ℝ (Fin 2)) (x q.1.1.2.2) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) := by
    have hs : Continuous fun q : verticalBundle τ.M => q.1.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    have hUc := (continuous_of_isSmooth hUs).comp hs
    have := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 2)) (E := E)
      (Finset.univ : Finset (Fin 2)) (f := fun q : verticalBundle τ.M => x q.1.1.2.2)
      (x.continuous.comp hs) (c := fun i q => q.1.2.1 ⬝ᵥ U q.1.1.2.2 i)
      (v := fun i q => b q.1.1.2.2 i)
      (fun i _ => by
        have : Continuous fun q : verticalBundle τ.M => q.1.2.1 :=
          continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
        unfold dotProduct
        exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp this).mul
          ((continuous_apply j).comp ((continuous_apply i).comp hUc)))
      (fun i _ => (hbc i).comp hs)
    exact this.congr fun q => congrArg (TotalSpace.mk (x q.1.1.2.2)) (Fin.sum_univ_two _)
  let σ := StrSimplex.ofContinuous τ (fun q => x q.1.2.2) hbase triv hcont
  have hG : ∀ z, z ∈ σ.graphInf ↔ ∃ (s : ExtSimplex l) (w a : Fin 2 → ℝ),
      w 0 ^ 2 + w 1 ^ 2 < 4 ∧
        z = roundPoint E (fun i => extendZero r (U s i)) (D s) (x s) (b s) s w a := by
    have hz : ∀ (s : ExtSimplex l) (m : Fin 2 → ℝ), extendZero r (m 0 • U s 0 + m 1 • U s 1) =
        m 0 • extendZero r (U s 0) + m 1 • extendZero r (U s 1) := fun s m => by
      funext i
      by_cases hi : i < r <;> simp [extendZero, hi]
    intro z
    constructor
    · rintro ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩
      obtain ⟨x', ⟨ht, hw⟩, hyx⟩ := id hy
      obtain rfl : (x'.1 0 • U x'.2.2 0 + x'.1 1 • U x'.2.2 1, x'.2) = y := hyx
      obtain ⟨a, ha⟩ := (hvert ⟨_, hy⟩ u).1 hu
      dsimp only at ha
      subst ha
      refine ⟨x'.2.2, x'.1, a, hw, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext (hz _ _) (Prod.ext ht rfl)) (Prod.ext (hz _ _) ?_)) ?_
      · simp [roundPoint, (hU x'.2.2).combination_dot]
      · refine congrArg (TotalSpace.mk (x x'.2.2)) ?_
        show ((a 0 • U x'.2.2 0 + a 1 • U x'.2.2 1) ⬝ᵥ U x'.2.2 0) • b x'.2.2 0 +
          ((a 0 • U x'.2.2 0 + a 1 • U x'.2.2 1) ⬝ᵥ U x'.2.2 1) • b x'.2.2 1 = _
        rw [(hU x'.2.2).combination_dot, (hU x'.2.2).combination_dot]
    · rintro ⟨s, w, a, hw, rfl⟩
      have hy : (w 0 • U s 0 + w 1 • U s 1, times (D s) w, s) ∈ τ.M :=
        ⟨(w, times (D s) w, s), ⟨rfl, hw⟩, rfl⟩
      refine ⟨⟨(_, (a 0 • U s 0 + a 1 • U s 1, _)), hy, (hvert ⟨_, hy⟩ _).2 ⟨a, rfl⟩⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext (hz _ _) (Prod.ext rfl rfl)) (Prod.ext (hz _ _) ?_)) ?_
      · simp [roundPoint, (hU s).combination_dot]
      · refine congrArg (TotalSpace.mk (x s)) ?_
        show ((a 0 • U s 0 + a 1 • U s 1) ⬝ᵥ U s 0) • b s 0 +
          ((a 0 • U s 0 + a 1 • U s 1) ⬝ᵥ U s 1) • b s 1 = _
        rw [(hU s).combination_dot, (hU s).combination_dot]
  let p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l :=
    ⟨(intervals k l, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩
  have hd : ∀ s, IsDiscAt (p.1.2 0) s (fun i => extendZero r (U s i)) (D s) (x s) (b s) :=
    fun s => ⟨(hU s).isOrthonormalPair, hD s, hb s, fun z hz => (hG z).trans ⟨?_, ?_⟩⟩
  · exact ⟨p, ⟨fun i j s => ⟨rfl, rfl⟩, fun s => ⟨_, _, _, _, hd s⟩⟩, hd⟩
  · rintro ⟨s', w, a, hw, rfl⟩
    obtain rfl : s' = s := hz
    exact ⟨w, a, hw, rfl⟩
  · rintro ⟨w, a, hw, rfl⟩
    exact ⟨s, w, a, hw, rfl⟩

end CobordismProgram.RoundDiscs

end
