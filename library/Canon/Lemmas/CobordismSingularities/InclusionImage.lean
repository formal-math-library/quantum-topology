import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Bordism.Higher.FibrePreimage
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.Stratum

/-!
# The images of the inclusions of shorter data

A stratum all of whose points have first coordinate `1` is the shift of a stratum with one wall
less: its double then lies at the values `1` and `-1` of that coordinate, and the sheet at `1`,
with the coordinate dropped, is the double of the new stratum.  Hence a bordism of a datum comes
from the shorter datum exactly when its stratum of the greatest codimension is empty and every
other point has radial coordinate `1` in that codimension.

## Main results

* `CobordismSingularities.IsBundleStratum.unshift`, `CobordismSingularities.IsStratum.unshift`:
  the converses of the shifts of strata.
* `CobordismSingularities.SingularityDatum.exists_inclusion_eq_iff`: the image of the inclusion
  of the shorter datum.
* `CobordismSingularities.SingularityDatum.exists_baseInclusion_eq_iff`: the image of the
  inclusion of the framed bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open scoped ContDiff

namespace CobordismSingularities

variable {r n N j c l m : ℕ} {L : Type} {K : Fin n → ℕ}

/-- The change of coordinates that puts the exponential of the last coordinate in front. -/
private noncomputable def expFront (e : Ambient (r + 1) n l) : Fin (r + 1) → ℝ :=
  Fin.cons (Real.exp (e.1 (Fin.last r))) fun i => e.1 i.castSucc

/-- It is smooth. -/
private theorem contDiff_expFront : ContDiff ℝ ∞ (expFront (r := r) (n := n) (l := l)) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [expFront, Fin.cons_zero]
    exact Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ (Fin.last r)).comp contDiff_fst)
  | succ i =>
    simp only [expFront, Fin.cons_succ]
    exact (contDiff_apply ℝ ℝ i.castSucc).comp contDiff_fst

/-- Its derivative. -/
private theorem fderiv_expFront (e v : Ambient (r + 1) n l) :
    fderiv ℝ expFront e v =
      Fin.cons (Real.exp (e.1 (Fin.last r)) * v.1 (Fin.last r)) fun i => v.1 i.castSucc := by
  let p : Fin (r + 1) → (Ambient (r + 1) n l →L[ℝ] ℝ) := fun i =>
    (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))
  have h : HasFDerivAt (expFront (r := r) (n := n) (l := l))
      (ContinuousLinearMap.pi
        (Fin.cases (Real.exp (e.1 (Fin.last r)) • p (Fin.last r)) fun i => p i.castSucc)) e := by
    refine hasFDerivAt_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [expFront, Fin.cons_zero, Fin.cases_zero]
      exact
        (Real.hasDerivAt_exp (e.1 (Fin.last r))).comp_hasFDerivAt e (p (Fin.last r)).hasFDerivAt
    | succ i =>
      have hi : HasFDerivAt (fun y : Ambient (r + 1) n l => y.1 i.castSucc) (p i.castSucc) e :=
        (p i.castSucc).hasFDerivAt
      simpa [expFront] using hi
  rw [h.fderiv]
  funext i
  induction i using Fin.cases with
  | zero => simp [p]
  | succ i => simp [p]

/-- Its derivative along the positions is onto. -/
private theorem exists_fderiv_expFront (e : Ambient (r + 1) n l) (u : Fin (r + 1) → ℝ) :
    ∃ v, fderiv ℝ expFront e (v, 0) = u := by
  refine ⟨Fin.snoc (fun i => u i.succ) (u 0 / Real.exp (e.1 (Fin.last r))), ?_⟩
  rw [fderiv_expFront]
  funext i
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Fin.snoc_last]
    field_simp
  | succ i => simp

/-- A vertical vector of a family at the values `±1` of the first coordinate has no component
there. -/
private theorem verticalSpace_apply_zero (σ : PBordSimplex (r + 1) N n K l)
    (h1 : ∀ x ∈ σ.M, x.1 0 * x.1 0 = 1) {x : Total (r + 1) n l} (hx : x ∈ σ.M)
    {w : (Fin (r + 1) → ℝ) × (Fin n → ℝ)} (hw : w ∈ verticalSpace σ.M x) : w.1 0 = 0 := by
  obtain ⟨-, d, F, -, hF, -⟩ := σ.submersion x hx
  have hmem : (w.1, w.2, 0) ∈ tangentConeAt ℝ (Total.toAmbient '' σ.M) x.toAmbient := by
    rw [← coe_tangentSpace_eq_tangentConeAt hF ⟨x, hx, rfl⟩]
    exact hw
  let p : Ambient (r + 1) n l →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))
  have hd : HasFDerivWithinAt (fun e => p e * p e) (p x.toAmbient • p + p x.toAmbient • p)
      (Total.toAmbient '' σ.M) x.toAmbient :=
    (p.hasFDerivAt.mul p.hasFDerivAt).hasFDerivWithinAt
  have hc : HasFDerivWithinAt (fun e => p e * p e) (0 : Ambient (r + 1) n l →L[ℝ] ℝ)
      (Total.toAmbient '' σ.M) x.toAmbient := by
    refine (hasFDerivWithinAt_const (1 : ℝ) _ _).congr ?_ (h1 x hx)
    rintro _ ⟨y, hy, rfl⟩
    exact h1 y hy
  have h : x.1 0 * w.1 0 + x.1 0 * w.1 0 = 0 := by
    simpa [p, Total.toAmbient] using hd.unique_on hc hmem
  have hne : x.1 0 ≠ 0 := fun h0 => by simpa [h0] using h1 x hx
  exact (mul_eq_zero.1 (by linarith : x.1 0 * w.1 0 = 0)).resolve_left hne

/-- Putting `a` in front of a vector with last coordinate `0` moves the others one place up. -/
private theorem shiftInf_extendZero_of_last (a : ℝ) {u : Fin (r + 1) → ℝ}
    (hu : u (Fin.last r) = 0) :
    shiftInf a (extendZero (r + 1) u) =
      extendZero (r + 1) (Fin.cons a fun i => u i.castSucc) := by
  funext p
  cases p with
  | zero => simp [shiftInf, extendZero]
  | succ p =>
    rcases lt_trichotomy p r with hp | rfl | hp
    · simp only [shiftInf, extendZero, dif_pos (Nat.lt_succ_of_lt hp),
        dif_pos (Nat.succ_lt_succ hp)]
      exact (Fin.cons_succ (α := fun _ => ℝ) a (fun i : Fin r => u i.castSucc) ⟨p, hp⟩).symm
    · simpa [shiftInf, extendZero, Fin.last] using hu
    · simp [shiftInf, extendZero, not_lt.2 hp.le, not_lt.2 (Nat.succ_le_of_lt hp)]

/-- The vertical vectors of the preimage under `expFront`, at last coordinate `0`. -/
private theorem mem_verticalSpace_expFront (σ : PBordSimplex (r + 1) N n K l)
    {y : Total (r + 1) n l} (hy : Total.fibreMap expFront y ∈ σ.M) (h0 : y.1 (Fin.last r) = 0)
    (v : (Fin (r + 1) → ℝ) × (Fin n → ℝ)) :
    v ∈ verticalSpace (Total.fibreMap expFront ⁻¹' σ.M) y ↔
      (Fin.cons (v.1 (Fin.last r)) (fun i => v.1 i.castSucc), v.2) ∈
        verticalSpace σ.M (Total.fibreMap expFront y) := by
  obtain ⟨-, d, F, -, hF, -⟩ := σ.submersion _ hy
  have hg : ContDiff ℝ ∞ fun e : Ambient (r + 1) n l => (expFront e, e.2) :=
    contDiff_expFront.prodMk contDiff_snd
  have htr : LinearMap.range
      (fderiv ℝ (fun e : Ambient (r + 1) n l => (expFront e, e.2)) y.toAmbient :
        Ambient (r + 1) n l →ₗ[ℝ] Ambient (r + 1) n l) ⊔
      tangentSpace (Total.toAmbient '' σ.M) (Total.fibreMap expFront y).toAmbient = ⊤ :=
    eq_top_iff.2 fun e _ => Submodule.mem_sup_left (by
      obtain ⟨e', he', -⟩ :=
        exists_fderiv_fibreMap_eq contDiff_expFront (exists_fderiv_expFront y.toAmbient) e
      exact ⟨e', he'⟩)
  have hT := tangentSpace_preimage_of_transverse hg
    (show (Total.fibreMap expFront y).toAmbient ∈ Total.toAmbient '' σ.M from ⟨_, hy, rfl⟩) hF htr
  have hd : fderiv ℝ (fun e : Ambient (r + 1) n l => (expFront e, e.2)) y.toAmbient
      (v.1, v.2, 0) = (Fin.cons (v.1 (Fin.last r)) (fun i => v.1 i.castSucc), v.2, 0) := by
    rw [((contDiff_expFront.differentiable (by simp)).differentiableAt.hasFDerivAt.prodMk
      hasFDerivAt_snd).fderiv]
    change (fderiv ℝ expFront y.toAmbient (v.1, v.2, 0), _) = _
    rw [fderiv_expFront]
    simp [Total.toAmbient, h0]
  unfold verticalSpace
  rw [Total.image_preimage_fibreMap, Submodule.mem_comap]
  refine Iff.trans (Iff.of_eq (congrArg (fun S => _ ∈ S) hT)) ?_
  exact Iff.of_eq (congrArg (fun e => e ∈ tangentSpace _ _) hd)

section Bundle

variable {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- The double of a stratum whose graph has first coordinate `1` lies at the values `±1` of this
coordinate. -/
private theorem IsBundleGraph.mul_self_eq_one {σ : PBordSimplex (r + 1) (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (hsym : IsWallSymmetric σ.M (c + 1))
    (hG : IsBundleGraph σ (c + 1) G) (h : ∀ z ∈ G, z.1.1.1 0 = 1) :
    ∀ x ∈ σ.M, x.1 0 * x.1 0 = 1 := by
  classical
  suffices H : ∀ (S : Finset (Fin (r + 1))), ∀ x ∈ σ.M, (∀ p ∈ S, (p : ℕ) < c + 1) →
      (∀ p : Fin (r + 1), (p : ℕ) < c + 1 → p ∉ S → 0 ≤ x.1 p) → x.1 0 * x.1 0 = 1 by
    intro x hx
    refine H (Finset.univ.filter fun p => (p : ℕ) < c + 1) x hx (fun p hp => ?_) fun p hp hn => ?_
    · exact (Finset.mem_filter.1 hp).2
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩) hn
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x hx _ hpos
    obtain ⟨F, -, -, rfl⟩ := hG
    have hq : (x, 0) ∈ cornerBundle σ.M (c + 1) :=
      ⟨⟨hx, Submodule.zero_mem _⟩, fun p hp => hpos p hp (Finset.notMem_empty p)⟩
    have h0 : extendZero (r + 1) x.1 0 = 1 := h _ ⟨⟨(x, 0), hq⟩, rfl⟩
    have h0' : x.1 0 = 1 := by simpa [extendZero] using h0
    rw [h0', one_mul]
  | @insert p S hp ih =>
    intro x hx hlt hpos
    have hlt' : ∀ q ∈ S, (q : ℕ) < c + 1 := fun q hq => hlt q (Finset.mem_insert_of_mem hq)
    by_cases hxp : 0 ≤ x.1 p
    · refine ih x hx hlt' fun q hq hn => ?_
      by_cases hqp : q = p
      · exact hqp ▸ hxp
      · exact hpos q hq fun h' => (Finset.mem_insert.1 h').elim hqp hn
    · have hy := hsym x hx p (hlt p (Finset.mem_insert_self p S))
      have h' := ih _ hy hlt' fun q hq hn => by
        by_cases hqp : q = p
        · subst hqp
          change 0 ≤ Function.update x.1 q (-x.1 q) q
          rw [Function.update_self]
          linarith
        · change 0 ≤ Function.update x.1 p (-x.1 p) q
          rw [Function.update_of_ne hqp]
          exact hpos q hq fun h' => (Finset.mem_insert.1 h').elim hqp hn
      by_cases hp0 : (0 : Fin (r + 1)) = p
      · subst hp0
        simpa [Function.update_self] using h'
      · simpa [Function.update_of_ne hp0] using h'

/-- At a point of a stratum with first coordinate `1` the vectors have first coordinate `0`. -/
theorem IsBundleStratum.vector_apply_zero {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum (c + 1) I G)
    (hG : ∀ β, ∀ z ∈ G β, z.1.1.1 0 = 1) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l}
    (hz : z ∈ G β) : z.1.2.1 0 = 0 := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, hsym, hF⟩ := hσ β
  cases r with
  | zero =>
    obtain ⟨F, -, -, hGF⟩ := hF
    rw [hGF] at hz
    obtain ⟨q, rfl⟩ := hz
    simp [extendZero]
  | succ r =>
    have h1 := hF.mul_self_eq_one hsym (hG β)
    obtain ⟨F, -, -, hGF⟩ := hF
    rw [hGF] at hz
    obtain ⟨q, rfl⟩ := hz
    change extendZero (r + 1) q.1.2.1 0 = 0
    simpa [extendZero] using verticalSpace_apply_zero (σ β) h1 q.2.1.1 q.2.1.2

/-- **The converse of the shift.** A stratum at the value `1` of the first coordinate, with this
coordinate dropped, is a stratum with one wall less. -/
theorem IsBundleStratum.unshift {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum (c + 1) I G)
    (hG : ∀ β, ∀ z ∈ G β, z.1.1.1 0 = 1) :
    IsBundleStratum c I fun β => GraphInf.shift 1 ⁻¹' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  cases r with
  | zero =>
    have he : ∀ β, GraphInf.shift 1 ⁻¹' G β =
        (∅ : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) := fun β =>
      Set.eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨x, -, hx⟩ := (hσ β).2.2.exists_mem hz
        have h0 : (1 : ℝ) = extendZero 0 x.1 0 := congrArg (fun y : TotalInf n l => y.1 0) hx
        simp [extendZero] at h0
    simp only [he]
    exact isBundleStratum_empty I
  | succ r =>
    have h1 : ∀ β, ∀ x ∈ (σ β).M, x.1 0 * x.1 0 = 1 := fun β =>
      (hσ β).2.2.mul_self_eq_one (hσ β).2.1 (hG β)
    -- a point over the family has last coordinate `0`
    have hlast : ∀ β (y : Total (r + 1) n l),
        Total.fibreMap expFront y ∈ (σ β).M → y.1 (Fin.last r) = 0 := by
      intro β y hy
      have h : Real.exp (y.1 (Fin.last r)) * Real.exp (y.1 (Fin.last r)) = 1 := by
        simpa [Total.fibreMap, expFront, Total.toAmbient] using h1 β _ hy
      rw [← Real.exp_add, Real.exp_eq_one_iff] at h
      linarith
    have hpt : ∀ β (y : Total (r + 1) n l), Total.fibreMap expFront y ∈ (σ β).M →
        Total.fibreMap expFront y = (Fin.cons 1 (fun i => y.1 i.castSucc), y.2) := by
      intro β y hy
      simp [Total.fibreMap, expFront, Total.toAmbient, hlast β y hy]
    have hb : ∀ β, Bornology.IsBounded
        (Prod.fst '' (Total.fibreMap (expFront (r := r)) ⁻¹' (σ β).M)) := by
      intro β
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (σ β).isBounded
      refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun i => ?_
      induction i using Fin.lastCases with
      | last => simp [hlast β y hy]
      | cast i =>
        refine le_max_of_le_left (le_trans ?_ (hC _ ⟨_, hy, rfl⟩))
        simpa [Total.fibreMap, expFront, Total.toAmbient] using
          norm_le_pi_norm (Total.fibreMap expFront y).1 i.succ
    let τ : Fin m → PBordSimplex (r + 1) (n - j) n K l := fun β =>
      (σ β).fibrePreimage expFront contDiff_expFront exists_fderiv_expFront (hb β)
    -- the vertical vectors of the new families
    have hv : ∀ β (y : Total (r + 1) n l), Total.fibreMap expFront y ∈ (σ β).M →
        ∀ v : (Fin (r + 1) → ℝ) × (Fin n → ℝ), (v ∈ verticalSpace (τ β).M y ↔
          (Fin.cons (v.1 (Fin.last r)) (fun i => v.1 i.castSucc), v.2) ∈
            verticalSpace (σ β).M (Total.fibreMap expFront y)) := fun β y hy v =>
      mem_verticalSpace_expFront (σ β) hy (hlast β y hy) v
    have hv0 : ∀ β (y : Total (r + 1) n l), Total.fibreMap expFront y ∈ (σ β).M →
        ∀ v ∈ verticalSpace (τ β).M y, v.1 (Fin.last r) = 0 := fun β y hy v h =>
      by simpa using verticalSpace_apply_zero (σ β) (h1 β) hy ((hv β y hy v).1 h)
    refine ⟨r + 1, τ, fun β β' hne => (hdisj hne).preimage _,
      fun β => ⟨(hσ β).1, fun y hy p hp => ?_, ?_⟩⟩
    · induction p using Fin.lastCases with
      | last =>
        rw [hlast β y hy, neg_zero, ← hlast β y hy, Function.update_eq_self]
        exact hy
      | cast p =>
        have h' := (hσ β).2.1 _ hy p.succ (Nat.succ_lt_succ hp)
        change Total.fibreMap expFront _ ∈ (σ β).M
        convert h' using 1
        refine Prod.ext (funext fun i => ?_) rfl
        induction i using Fin.cases with
        | zero =>
          simp [Total.fibreMap, expFront, Total.toAmbient, (Fin.castSucc_ne_last p).symm,
            Function.update, (Fin.succ_ne_zero p).symm]
        | succ i =>
          by_cases hi : i = p
          · subst hi
            simp [Total.fibreMap, expFront, Total.toAmbient]
          · simp [Total.fibreMap, expFront, Total.toAmbient, Function.update_of_ne, hi]
    obtain ⟨-, -, F, hF, hlin, hGF⟩ := hσ β
    have hmem : ∀ q ∈ cornerBundle (τ β).M c,
        ((Total.fibreMap expFront q.1, (Fin.cons (q.2.1 (Fin.last r))
          (fun i => q.2.1 i.castSucc), q.2.2)) :
            Total (r + 1) n l × ((Fin (r + 1) → ℝ) × (Fin n → ℝ))) ∈
          cornerBundle (σ β).M (c + 1) := by
      rintro ⟨y, v⟩ ⟨⟨hy, hvv⟩, hpos⟩
      refine ⟨⟨hy, (hv β y hy v).1 hvv⟩, fun p hp => ?_⟩
      induction p using Fin.cases with
      | zero => exact (Real.exp_pos _).le
      | succ p => exact hpos p.castSucc (Nat.lt_of_succ_lt_succ hp)
    let φ : cornerBundle (τ β).M c → cornerBundle (σ β).M (c + 1) :=
      fun q => ⟨_, hmem q.1 q.2⟩
    have hφc : Continuous φ := by
      apply Continuous.subtype_mk
      have hy : Continuous fun q : cornerBundle (τ β).M c => Total.fibreMap expFront q.1.1 :=
        (Total.continuous_fibreMap contDiff_expFront.continuous).comp
          (continuous_fst.comp continuous_subtype_val)
      exact hy.prodMk (by fun_prop)
    -- the graph of the new framing, shifted, is the old one over its source
    have himg : ∀ q : cornerBundle (τ β).M c,
        GraphInf.shift 1 (((q.1.1.toInf, (extendZero (r + 1) q.1.2.1, q.1.2.2)), F (φ q)) :
          GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l) =
        (((φ q).1.1.toInf, (extendZero (r + 1) (φ q).1.2.1, (φ q).1.2.2)), F (φ q)) := by
      intro q
      have hy := hlast β q.1.1 q.2.1.1
      have hw := hv0 β q.1.1 q.2.1.1 q.1.2 q.2.1.2
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · change shiftInf 1 (extendZero (r + 1) q.1.1.1) = extendZero (r + 1) (φ q).1.1.1
        rw [shiftInf_extendZero_of_last 1 hy]
        exact congrArg (fun x : Total (r + 1) n l => extendZero (r + 1) x.1)
          (hpt β q.1.1 q.2.1.1).symm
      · change shiftInf 0 (extendZero (r + 1) q.1.2.1) = _
        rw [shiftInf_extendZero_of_last 0 hw]
        change _ = extendZero (r + 1) (Fin.cons (q.1.2.1 (Fin.last r)) _)
        rw [hw]
    have hsurj : Function.Surjective φ := by
      intro q
      have hq0 : q.1.1.1 0 = 1 := by
        rcases mul_self_eq_one_iff.1 (h1 β _ q.2.1.1) with h | h
        · exact h
        · have := q.2.2 0 (Nat.succ_pos c)
          rw [h] at this
          norm_num at this
      have hw0 := verticalSpace_apply_zero (σ β) (h1 β) q.2.1.1 q.2.1.2
      let y : Total (r + 1) n l := (Fin.snoc (fun i => q.1.1.1 i.succ) 0, q.1.1.2)
      let v : (Fin (r + 1) → ℝ) × (Fin n → ℝ) :=
        (Fin.snoc (fun i => q.1.2.1 i.succ) 0, q.1.2.2)
      have hy : Total.fibreMap expFront y = q.1.1 := by
        refine Prod.ext (funext fun i => ?_) rfl
        induction i using Fin.cases with
        | zero => simp [y, Total.fibreMap, expFront, Total.toAmbient, hq0]
        | succ i => simp [y, Total.fibreMap, expFront, Total.toAmbient]
      have hv' : ((Fin.cons (v.1 (Fin.last r)) fun i => v.1 i.castSucc, v.2) :
          (Fin (r + 1) → ℝ) × (Fin n → ℝ)) = q.1.2 := by
        refine Prod.ext (funext fun i => ?_) rfl
        induction i using Fin.cases with
        | zero => simp [v, hw0]
        | succ i => simp [v]
      have hyM : Total.fibreMap expFront y ∈ (σ β).M := hy.symm ▸ q.2.1.1
      refine ⟨⟨(y, v), ⟨hyM, (hv β y hyM v).2 (by rw [hv', hy]; exact q.2.1.2)⟩,
        fun p hp => ?_⟩, Subtype.ext (Prod.ext hy hv')⟩
      induction p using Fin.lastCases with
      | last => simp [y]
      | cast p => simpa [y] using q.2.2 p.succ (Nat.succ_lt_succ hp)
    refine ⟨F ∘ φ, hF.comp hφc, fun y hy hpos => ?_, ?_⟩
    · have hy' : Total.fibreMap expFront y ∈ (σ β).M := hy
      obtain ⟨a, e, he⟩ := hlin _ hy'
        (hmem (y, 0) ⟨⟨hy, Submodule.zero_mem _⟩, hpos⟩).2
      let T : verticalSpace (τ β).M y ≃ₗ[ℝ]
          verticalSpace (σ β).M (Total.fibreMap expFront y) :=
        { toFun := fun v => ⟨_, (hv β y hy' v.1).1 v.2⟩
          map_add' := fun v w => Subtype.ext (Prod.ext (funext fun i => by
            induction i using Fin.cases <;> simp) rfl)
          map_smul' := fun s v => Subtype.ext (Prod.ext (funext fun i => by
            induction i using Fin.cases <;> simp) rfl)
          invFun := fun w => ⟨(Fin.snoc (fun i => w.1.1 i.succ) 0, w.1.2), (hv β y hy' _).2 (by
            have hw := verticalSpace_apply_zero (σ β) (h1 β) hy' w.2
            convert w.2 using 1
            refine Prod.ext (funext fun i => ?_) rfl
            induction i using Fin.cases <;> simp [hw])⟩
          left_inv := fun v => Subtype.ext (Prod.ext (funext fun i => by
            have hw := hv0 β y hy' v.1 v.2
            induction i using Fin.lastCases <;> simp [hw]) rfl)
          right_inv := fun w => Subtype.ext (Prod.ext (funext fun i => by
            have hw := verticalSpace_apply_zero (σ β) (h1 β) hy' w.2
            induction i using Fin.cases <;> simp [hw]) rfl) }
      refine ⟨a, T.trans e, fun q hq => ?_⟩
      subst hq
      exact he (φ q) rfl
    · ext z
      constructor
      · intro hz
        have hz' : GraphInf.shift 1 z ∈ G β := hz
        rw [hGF] at hz'
        obtain ⟨q, hq⟩ := hz'
        obtain ⟨p, rfl⟩ := hsurj q
        exact ⟨p, GraphInf.shift_injective 1 ((himg p).trans hq)⟩
      · rintro ⟨p, rfl⟩
        change GraphInf.shift 1 _ ∈ G β
        rw [hGF]
        exact ⟨φ p, (himg p).symm⟩

end Bundle

/-- A point with first coordinate `1` whose vector has first coordinate `0` is a shift. -/
theorem exists_shift_eq {F B : Type} {E : B → Type} {z : GraphInf F E n l}
    (h : z.1.1.1 0 = 1) (h' : z.1.2.1 0 = 0) :
    z ∈ Set.range (GraphInf.shift 1 : GraphInf F E n l → _) :=
  ⟨(((fun p => z.1.1.1 (p + 1), z.1.1.2), (fun p => z.1.2.1 (p + 1), z.1.2.2)), z.2),
    Prod.ext (Prod.ext
      (Prod.ext (funext fun p => by cases p <;> simp [GraphInf.shift, shiftInf, h]) rfl)
      (Prod.ext (funext fun p => by cases p <;> simp [GraphInf.shift, shiftInf, h']) rfl)) rfl⟩

/-- At a point of a framed stratum with first coordinate `1` the vectors have first coordinate
`0`. -/
theorem IsStratum.vector_apply_zero {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum (c + 1) I G)
    (hG : ∀ β, ∀ z ∈ G β, z.1.1.1 0 = 1) (β : Fin m) {z : StratumGraph n j L l}
    (hz : z ∈ G β) : z.1.2.1 0 = 0 :=
  (isBundleStratum_iff.2 h).vector_apply_zero hG β hz

/-- **The converse of the shift** for framed strata. -/
theorem IsStratum.unshift {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum (c + 1) I G)
    (hG : ∀ β, ∀ z ∈ G β, z.1.1.1 0 = 1) :
    IsStratum c I fun β => GraphInf.shift 1 ⁻¹' G β :=
  isBundleStratum_iff.1 ((isBundleStratum_iff.2 h).unshift hG)

namespace SingularityDatum

variable {k : ℕ}

/-- A bordism comes from the shorter datum exactly when its stratum of the greatest codimension is
empty and every point of the others has new radial coordinate `1`. -/
theorem exists_toLonger_eq_iff (X : SingularityDatum n (k + 1)) (p : X.toShape.Tuple m K l) :
    (∃ q, X.toLonger q = p) ↔ (∀ β, p.1.2 (Fin.last (k + 1)) β = ∅) ∧
      ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2 j.castSucc β, z.1.1.1 0 = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨fun β => ?_, fun j β z hz => ?_⟩
    · change X.toShape.shiftGraphs q.1.2 (Fin.last (k + 1)) β = ∅
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_last]
    · have hz' : z ∈ X.toShape.shiftGraphs q.1.2 j.castSucc β := hz
      simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc] at hz'
      obtain ⟨w, -, rfl⟩ := hz'
      rfl
  rintro ⟨htop, hone⟩
  have hs : ∀ j : Fin (k + 1),
      IsStratum (k - (j : ℕ) + 1) p.1.1 (p.1.2 j.castSucc) := fun j => by
    have h := p.2.1 j.castSucc
    rwa [show k + 1 - (j.castSucc : ℕ) = k - (j : ℕ) + 1 by
      rw [Fin.val_castSucc]
      omega] at h
  let G : ∀ j : Fin (k + 1), Fin m → Set (X.below.toShape.Graph j l) := fun j β =>
    GraphInf.shift 1 ⁻¹' p.1.2 j.castSucc β
  have himage : ∀ (j : Fin (k + 1)) (β : Fin m),
      GraphInf.shift 1 '' G j β = p.1.2 j.castSucc β := fun j β =>
    Set.image_preimage_eq_of_subset fun z hz =>
      exists_shift_eq (hone j β z hz) ((hs j).vector_apply_zero (hone j) β hz)
  have hG : X.below.toShape.IsTuple p.1.1 G := by
    refine ⟨fun j => (hs j).unshift (hone j), ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩,
      X.below.isLink, X.below.length_le⟩
    · exact p.2.2.1 j.castSucc β _ hz (q + 1)
        fun h => hq ((succ_mem_stratumCoords_iff (Nat.le_of_lt_succ j.isLt)).1 h)
    · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i.castSucc j β
      refine ⟨ε, hc, hpos, fun z hz => ?_⟩
      have hz' : (GraphInf.shift 1 z).1.1.1 (radialCoord (k + 1) (i.castSucc : ℕ)) <
          ε (GraphInf.shift 1 z).1.1.2 := by
        rw [Fin.val_castSucc, radialCoord_succ i.isLt]
        exact hz
      have e1 : p.1.2 i.castSucc.succ β = GraphInf.shift 1 '' G i.succ β :=
        (himage i.succ β).symm
      have e2 := X.toShape.coneGraph_shift i j (G i.succ β)
      have h := hε (GraphInf.shift 1 z) hz'
      rw [e1] at h
      exact h.trans ((Set.ext_iff.1 e2 _).trans (GraphInf.shift_injective 1).mem_set_image)
  refine ⟨⟨(p.1.1, G), hG⟩, Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))⟩
  change X.toShape.shiftGraphs G j β = p.1.2 j β
  induction j using Fin.lastCases with
  | last =>
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_last]
    exact (htop β).symm
  | cast j =>
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    exact himage j β

variable {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The image of the inclusion of the shorter datum: the bordisms with empty stratum of the
greatest codimension and new radial coordinate `1` everywhere else. -/
theorem exists_inclusion_eq_iff (X : SingularityDatum n (k + 1))
    (p : ((X.bord.obj m).obj K).obj L) :
    (∃ q, ((X.inclusion.app m).app K).app L q = p) ↔
      (∀ β, p.1.2 (Fin.last (k + 1)) β = ∅) ∧
        ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2 j.castSucc β, z.1.1.1 0 = 1 :=
  X.exists_toLonger_eq_iff p

/-- The image of the inclusion of the framed bordisms: the bordisms without singular points whose
points all have the label `x` and radial coordinates `1`. -/
theorem exists_baseInclusion_eq_iff : ∀ {k : ℕ} (X : SingularityDatum n k) (x : X.Label 0)
    (p : ((X.bord.obj m).obj K).obj L),
    (∃ q, ((X.baseInclusion x).app m |>.app K).app L q = p) ↔
      ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2 j β,
        (j : ℕ) = 0 ∧ HEq z.2.proj.ofTopology x ∧ ∀ i < k, z.1.1.1 i = 1 := by
  intro k
  induction k with
  | zero =>
    intro X x p
    constructor
    · rintro ⟨q, rfl⟩ j β z hz
      obtain rfl : j = 0 := Fin.eq_zero j
      obtain ⟨w, -, rfl⟩ := hz
      exact ⟨rfl, HEq.rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · intro h
      obtain ⟨q, hqI, hqG⟩ := relabel_isStratum (p.2.1 0)
      refine ⟨q, Subtype.ext (Prod.ext hqI (funext fun j => funext fun β => ?_))⟩
      obtain rfl : j = 0 := Fin.eq_zero j
      change X.labelGraph x '' q.1.2 β = p.1.2 0 β
      rw [show q.1.2 β = _ from hqG β, Set.image_image]
      refine (Set.image_congr fun z hz => ?_).trans (Set.image_id _)
      obtain ⟨z1, a, v⟩ := z
      obtain rfl : a.ofTopology = x := eq_of_heq (h 0 β _ hz).2.1
      rfl
  | succ k ih =>
    intro X x p
    constructor
    · rintro ⟨q, rfl⟩ j β z hz
      have hz' : z ∈ X.toShape.shiftGraphs
          ((((X.below.baseInclusion x).app m).app K).app L q).1.2 j β := hz
      induction j using Fin.lastCases with
      | last =>
        simp only [SingularityShape.shiftGraphs, Fin.lastCases_last] at hz'
        exact hz'.elim
      | cast j =>
        simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc] at hz'
        obtain ⟨w, hw, rfl⟩ := hz'
        obtain ⟨h1, h2, h3⟩ := (ih X.below x _).1 ⟨q, rfl⟩ j β w hw
        refine ⟨h1, h2, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i => exact h3 i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      obtain ⟨p', hp'⟩ := (X.exists_inclusion_eq_iff p).2
        ⟨fun β => Set.eq_empty_of_forall_notMem fun z hz => Nat.succ_ne_zero k (h _ β z hz).1,
          fun j β z hz => (h _ β z hz).2.2 0 k.succ_pos⟩
      subst hp'
      obtain ⟨q, rfl⟩ := (ih X.below x p').2 fun j β z hz => by
        have hmem : GraphInf.shift 1 z ∈
            (((X.inclusion.app m).app K).app L p').1.2 j.castSucc β := by
          change GraphInf.shift 1 z ∈ X.toShape.shiftGraphs p'.1.2 j.castSucc β
          simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
          exact ⟨z, hz, rfl⟩
        obtain ⟨h1, h2, h3⟩ := h _ β _ hmem
        exact ⟨h1, h2, fun i hi => h3 (i + 1) (Nat.succ_lt_succ hi)⟩
      exact ⟨q, rfl⟩

end SingularityDatum

end CobordismSingularities
