import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigMoved

/-!
# Affine changes of time of families of structured configurations

An increasing affine change of the times carries a family of configurations to one.  The vectors
taken to the frames have their time components scaled; the offsets of the walls have none and the
components in the boxes of the links are read in the frames, so the walls are kept, and the
products with the cones are carried to products with the cones.

## Main definitions

* `CobordismSingularities.Structured.Excision.scaleValue a v`, `configAffineTime a b μ`.

## Main results

* `IsConfigFamily.affineTime`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (liftVector timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {P : Type} [TopologicalSpace P]

/-- A value with the time components of the vectors of its representatives scaled. -/
def scaleValue (a : Fin n → ℝ) (v : ConfigValue X) : ConfigValue X :=
  mapValueVec (timeScale a).toLinearMap v

/-- Scaling the times keeps vectors without time components. -/
theorem timeScale_spatial (a : Fin n → ℝ) (x : ℕ → ℝ) : timeScale a (x, 0) = (x, 0) :=
  Prod.ext rfl (funext fun i ↦ mul_zero (a i))

/-- Scaling the times does not change the walls of a representative and their conditions. -/
theorem IsWalls.mapVec {i : Fin k} {β : StratumRep X i.succ} (h : IsWalls i β)
    (T : Ambient n →ₗ[ℝ] Ambient n) : IsWalls i (β.mapVec T) where
  unique := h.unique
  injective := h.injective
  domain := h.domain
  empty := h.empty
  add_mem := h.add_mem
  smul_mem := h.smul_mem
  point_eq := h.point_eq
  support := h.support

/-- Scalings of the times of values compose. -/
theorem scaleValue_scaleValue (a a' : Fin n → ℝ) (v : ConfigValue X) :
    scaleValue a' (scaleValue a v) = scaleValue (a' * a) v := by
  obtain ⟨j, r, rfl⟩ := exists_mkValue v
  exact congrArg (mkValue j) (Rep.ext rfl (funext fun d ↦
    Prod.ext rfl (funext fun i ↦ (mul_assoc (a' i) (a i) ((r.vec d).2 i)).symm)) rfl)

/-- The trivial scaling. -/
theorem scaleValue_one (v : ConfigValue X) : scaleValue (1 : Fin n → ℝ) v = v := by
  obtain ⟨j, r, rfl⟩ := exists_mkValue v
  exact congrArg (mkValue j) (Rep.ext rfl (funext fun d ↦
    Prod.ext rfl (funext fun i ↦ one_mul ((r.vec d).2 i))) rfl)

/-- A member with its times moved by an affine map and the time components of its values scaled by
the linear part. -/
def configAffineTime (a b : Fin n → ℝ) (μ : ConfigMember X m K) : ConfigMember X m K :=
  ⟨(μ.affineTime a b).base, fun e ↦ ((μ.affineTime a b).value e).map (scaleValue a)⟩

/-- The identical change of time. -/
theorem configAffineTime_one (μ : ConfigMember X m K) : configAffineTime 1 0 μ = μ := by
  rw [configAffineTime, FieldMember.affineTime_one]
  refine FieldMember.ext rfl (funext fun e ↦ ?_)
  show (μ.value e).map _ = _
  cases μ.value e with
  | none => rfl
  | some v => exact congrArg some (scaleValue_one v)

/-- A point with a value, moved. -/
def moveStratum (a b : Fin n → ℝ) (z : Ambient n × ConfigValue X) :
    Ambient n × ConfigValue X :=
  (affinePointTime a b z.1, scaleValue a z.2)

/-- Moving back. -/
theorem moveStratum_inv {a : Fin n → ℝ} (b : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (z : Ambient n × ConfigValue X) :
    moveStratum a⁻¹ (-(b / a)) (moveStratum a b z) = z := by
  refine Prod.ext (affinePointTime_inv ha z.1) ((scaleValue_scaleValue _ _ _).trans ?_)
  rw [show a⁻¹ * a = 1 from funext fun i ↦ inv_mul_cancel₀ (ha i)]
  exact scaleValue_one _

/-- Moving forth after back. -/
theorem moveStratum_inv' {a : Fin n → ℝ} (b : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (z : Ambient n × ConfigValue X) :
    moveStratum a b (moveStratum a⁻¹ (-(b / a)) z) = z := by
  have h := moveStratum_inv (a := a⁻¹) (-(b / a)) (fun i ↦ inv_ne_zero (ha i)) z
  rwa [inv_inv, show -(-(b / a) / a⁻¹) = b from funext fun i ↦ by
    simp only [Pi.neg_apply, Pi.div_apply, Pi.inv_apply]
    field_simp [ha i]] at h

/-- Changes of time carry products with cones to products with cones. -/
theorem moveStratum_mem_coneAt {a b : Fin n → ℝ} {i : Fin k}
    {S : Set (Ambient n × ConfigValue X)} {z : Ambient n × ConfigValue X}
    (hz : z ∈ coneAt i S) : moveStratum a b z ∈ coneAt i (moveStratum a b '' S) := by
  obtain ⟨zS, hS, β, hβ, x, hx, j, e, r, hr, pt, r', hover, h₁, h₂⟩ := hz
  refine ⟨_, ⟨zS, hS, rfl⟩, β.mapVec (timeScale a).toLinearMap, ?_, x, hx, j, e, r, hr, pt,
    r'.mapVec (timeScale a).toLinearMap, ?_, ?_, ?_⟩
  · show scaleValue a zS.2 = _
    rw [hβ]
    rfl
  · rw [addRadial_mapVec _ _ (timeScale_spatial a _)]
    exact hover.mapVec fun w _ ↦ timeScale_spatial a _
  · show affinePointTime a b z.1 = _
    rw [h₁]
    rfl
  · show scaleValue a z.2 = _
    rw [h₂]
    rfl

/-- The products with cones of moved points are the moved products. -/
theorem moveStratum_mem_coneAt_iff {a b : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {i : Fin k}
    {S : Set (Ambient n × ConfigValue X)} {z : Ambient n × ConfigValue X} :
    moveStratum a b z ∈ coneAt i (moveStratum a b '' S) ↔ z ∈ coneAt i S := by
  refine ⟨fun h ↦ ?_, moveStratum_mem_coneAt⟩
  have := moveStratum_mem_coneAt (a := a⁻¹) (b := -(b / a)) h
  rwa [moveStratum_inv b ha, ← image_comp,
    show moveStratum a⁻¹ (-(b / a)) ∘ moveStratum a b = id from funext (moveStratum_inv b ha),
    image_id] at this

variable {a b : Fin n → ℝ} {μ : ConfigMember X m K}

/-- The value of a moved member at a moved point. -/
theorem configAffineTime_value (ha : ∀ i, a i ≠ 0) (e : Ambient n) :
    (configAffineTime a b μ).value (affinePointTime a b e) = (μ.value e).map (scaleValue a) := by
  show ((μ.value _).map fun v ↦ v).map _ = _
  rw [affinePointTime_inv ha]
  cases μ.value e <;> rfl

/-- A moved member's values come from those of the member. -/
theorem exists_of_configAffineTime_value (ha : ∀ i, a i ≠ 0) {β : Fin m} {e : Ambient n}
    (he : e ∈ (configAffineTime a b μ).base.part β) {v : ConfigValue X}
    (hv : (configAffineTime a b μ).value e = some v) :
    ∃ e₀ ∈ μ.base.part β, ∃ v₀, μ.value e₀ = some v₀ ∧ e = affinePointTime a b e₀ ∧
      v = scaleValue a v₀ := by
  obtain ⟨e₀, he₀, rfl⟩ := he
  rw [configAffineTime_value ha] at hv
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact ⟨e₀, he₀, v₀, hv₀, rfl, rfl⟩

/-- The strata of a moved member. -/
theorem memberStrata_configAffineTime (ha : ∀ i, a i ≠ 0) (β : Fin m) :
    memberStrata (configAffineTime a b μ) β = moveStratum a b '' memberStrata μ β := by
  ext z
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    obtain ⟨e₀, he₀, v₀, hv₀, rfl, rfl⟩ := exists_of_configAffineTime_value ha he hv
    exact ⟨_, ⟨e₀, he₀, v₀, hv₀, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e₀, he₀, v₀, hv₀, rfl⟩, rfl⟩
    exact ⟨affinePointTime a b e₀, ⟨e₀, he₀, rfl⟩, scaleValue a v₀,
      by rw [configAffineTime_value ha, hv₀]; rfl, rfl⟩

/-- A moved member satisfies the conditions of a configuration. -/
theorem IsConfigMember.affineTime (h : IsConfigMember μ) (ha : ∀ i, a i ≠ 0) :
    IsConfigMember (configAffineTime a b μ) := by
  refine ⟨fun β e he v hv ↦ ?_, fun β e he v hv y hy hfold ↦ ?_, fun β e he v hv ↦ ?_,
    fun β e he v hv hpos j r hr ↦ ?_, fun β e he v hv i r hr ↦ ?_⟩ <;>
    obtain ⟨e₀, he₀, v₀, hv₀, rfl, rfl⟩ := exists_of_configAffineTime_value ha he hv
  · exact h.standIn β e₀ he₀ v₀ hv₀
  · obtain ⟨h₁, h₂⟩ := h.invariant β e₀ he₀ v₀ hv₀ y hy hfold
    exact ⟨⟨_, h₁, rfl⟩, (configAffineTime_value ha (y, e₀.2)).trans
      (by rw [h₂]; rfl)⟩
  · exact h.support β e₀ he₀ v₀ hv₀
  · obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hr
    obtain ⟨hli, hd, hw⟩ := h.frame β e₀ he₀ v₀ hv₀ hpos j r₀ hr₀
    have hinj : Function.Injective (timeScale a) := fun x y hxy ↦ by
      rw [timeScale_apply, timeScale_apply, Prod.ext_iff] at hxy
      exact Prod.ext hxy.1 (funext fun i ↦ mul_left_cancel₀ (ha i) (congrFun hxy.2 i))
    refine ⟨hli.map' (timeScale a).toLinearMap (LinearMap.ker_eq_bot.2 hinj), fun d ↦
      ⟨?_, fun hle ↦ ?_⟩, hw⟩
    · have hu : (configAffineTime a b μ).base.union = affinePointTime a b '' μ.base.union := by
        simp [configAffineTime, FieldMember.affineTime, FamilyMember.union,
          FamilyMember.affineTime, image_iUnion]
      rw [hu, span_tangentConeAt_affinePointTime ha]
      exact ⟨liftVector (r₀.vec d), (hd d).1, Prod.ext rfl rfl⟩
    · show timeScale a (r₀.vec d) = 0
      rw [(hd d).2 hle]
      exact map_zero _
  · obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hr
    obtain ⟨hw, hrad⟩ := h.walls β e₀ he₀ v₀ hv₀ i r₀ hr₀
    exact ⟨hw.mapVec _, hrad⟩

/-- The inverse change of time, as a function of the time and the parameter. -/
theorem continuous_affineTime_inv (a b : C(P, Fin n → ℝ)) (ha : ∀ s i, a s i ≠ 0) :
    Continuous fun q : (Fin n → ℝ) × P ↦
      ((fun d ↦ (a q.2 d)⁻¹ * q.1 d + -(b q.2 d / a q.2 d), q.2) : (Fin n → ℝ) × P) := by
  refine (continuous_pi fun d ↦ ?_).prodMk continuous_snd
  have hs : ∀ c : C(P, Fin n → ℝ), Continuous fun q : (Fin n → ℝ) × P ↦ c q.2 d := fun c ↦
    (continuous_apply d).comp (c.continuous.comp continuous_snd)
  exact (((hs a).inv₀ fun q ↦ ha q.2 d).mul ((continuous_apply d).comp continuous_fst)).add
    ((hs b).div (hs a) fun q ↦ ha q.2 d).neg

/-- Scaling the time components of values is continuous in scale and value. -/
theorem continuous_scaleValue :
    Continuous fun z : (Fin n → ℝ) × ConfigValue X ↦ scaleValue z.1 z.2 := by
  let e : (Fin n → ℝ) × ConfigValue X ≃ₜ Σ j, StratumValue X j × (Fin n → ℝ) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  suffices Continuous fun z : Σ j, StratumValue X j × (Fin n → ℝ) ↦
      scaleValue z.2.2 (⟨z.1, z.2.1⟩ : ConfigValue X) from
    (this.comp e.continuous).congr fun z ↦ by
      obtain ⟨p, j, q⟩ := z
      rfl
  refine continuous_sigma fun j ↦ ?_
  have hrep : Continuous fun w : StratumRep X j × (Fin n → ℝ) ↦
      w.1.mapVec (timeScale w.2).toLinearMap := by
    refine Rep.continuous_iff.2
      ⟨(Rep.continuous_frame_vec (P := X.Frame j)).fst.comp continuous_fst,
        continuous_pi fun d ↦ ?_⟩
    have hd : Continuous fun w : StratumRep X j × (Fin n → ℝ) ↦ w.1.vec d :=
      (continuous_apply d).comp
        ((Rep.continuous_frame_vec (P := X.Frame j)).snd.comp continuous_fst)
    exact hd.fst.prodMk (continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp hd.snd))
  have hclass : Continuous fun w : StratumValue X j × (Fin n → ℝ) ↦
      mapClass (timeScale w.2).toLinearMap w.1 :=
    ((MulAction.isOpenQuotientMap_quotientMk
      (Γ := Matrix.orthogonalGroup (Fin (n - j)) ℝ) (T := StratumRep X j)).prodMap
      IsOpenQuotientMap.id).continuous_comp_iff.1 (continuous_quotient_mk'.comp hrep)
  exact continuous_sigmaMk.comp hclass

/-- Affine changes of time keep families of configurations. -/
theorem IsConfigFamily.affineTime {v : P → ConfigMember X m K} (hv : IsConfigFamily v)
    (a b : C(P, Fin n → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsConfigFamily fun s ↦ configAffineTime (a s) (b s) (v s) := by
  have ha' : ∀ s i, a s i ≠ 0 := fun s i ↦ (ha s i).ne'
  have hfam := hv.fieldFamily.affineTime a b ha
  let back : (Fin n → ℝ) × P → (Fin n → ℝ) × P :=
    fun q ↦ (fun d ↦ (a q.2 d)⁻¹ * q.1 d + -(b q.2 d / a q.2 d), q.2)
  have hback : Continuous back := continuous_affineTime_inv a b ha'
  have hin : ∀ q : (Fin n → ℝ) × P,
      q.1 ∈ timeBox (configAffineTime (a q.2) (b q.2) (v q.2)).base →
      (back q).1 ∈ timeBox (v (back q).2).base := fun q hq d ↦ by
    obtain ⟨h₁, h₂⟩ := hq d
    have hpos := ha q.2 d
    have e : (back q).1 d = (q.1 d - b q.2 d) / a q.2 d := by
      show (a q.2 d)⁻¹ * q.1 d + -(b q.2 d / a q.2 d) = _
      ring
    rw [mem_Ioo, e, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    change a q.2 d * (v q.2).base.lo d 0 + b q.2 d < q.1 d at h₁
    change q.1 d < a q.2 d * (v q.2).base.hi d (Fin.last (K d)) + b q.2 d at h₂
    constructor <;> nlinarith
  refine ⟨⟨hfam.isMemberFamily, fun s e he ↦ ?_, ?_⟩,
    fun s ↦ (hv.member s).affineTime (ha' s), fun β i j ↦ ?_, fun β i i' q hq ↦ ?_,
    fun β i q hq ↦ ?_⟩
  · show (((v s).affineTime (a s) (b s)).value e).map _ = none
    rw [hfam.value_eq_none s e he]
    rfl
  · obtain ⟨w, hw, hwv⟩ := hfam.exists_value
    refine ⟨fun p ↦ scaleValue (a p.1.2) (w p),
      continuous_scaleValue.comp ((a.continuous.comp
        (continuous_snd.comp continuous_subtype_val)).prodMk hw), fun p ↦ ⟨?_, trivial⟩⟩
    show (((v p.1.2).affineTime (a p.1.2) (b p.1.2)).value p.1.1).map _ = _
    rw [(hwv p).1]
    rfl
  · -- the walls are those over the points moved back
    have hφ : Continuous fun q : Ambient n × P ↦
        ((affinePointTime (a q.2)⁻¹ (-(b q.2 / a q.2)) q.1, q.2) : Ambient n × P) :=
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp (hback.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).prodMk continuous_snd
    refine (hv.walls β i j).comap hφ ?_
    rintro w ⟨he, r, hr, hf, hmem⟩
    obtain ⟨e₀, he₀, v₀, hv₀, he', hval⟩ := exists_of_configAffineTime_value (ha' _) he hr
    obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hval.symm
    show affinePointTime _ _ w.1.1.1.1 ∈ _ ∧ _
    rw [he', affinePointTime_inv (ha' _)]
    exact ⟨he₀, r₀, hv₀.trans (congrArg some hr₀), hf, hmem⟩
  · obtain ⟨c, hc, hev⟩ := hv.translated β i i' _ (hin q hq)
    refine ⟨c, hc, ((hback.tendsto q).eventually hev).mono fun q' h e he ht r hr ↦ ?_⟩
    obtain ⟨e₀, he₀, v₀, hv₀, he', hval⟩ := exists_of_configAffineTime_value (ha' _) he hr
    obtain ⟨r₀, hr₀, rfl⟩ := exists_mapValueVec_eq hval.symm
    refine h e₀ he₀ ?_ r₀ (hv₀.trans (congrArg some hr₀))
    refine (congrArg Prod.snd (affinePointTime_inv (b := b q'.2) (ha' q'.2) e₀)).symm.trans ?_
    rw [← he']
    exact funext fun d ↦ congrArg (fun x ↦ (a q'.2 d)⁻¹ * x + -(b q'.2 d / a q'.2 d))
      (congrFun ht d)
  · obtain ⟨c, hc, hev⟩ := hv.collar β i _ (hin q hq)
    refine ⟨c, hc, ((hback.tendsto q).eventually hev).mono fun q' h z ht hcd hlt ↦ ?_⟩
    have hz : z = moveStratum (a q'.2) (b q'.2)
        (moveStratum (a q'.2)⁻¹ (-(b q'.2 / a q'.2)) z) :=
      (moveStratum_inv' _ (ha' _) z).symm
    have key := h (moveStratum (a q'.2)⁻¹ (-(b q'.2 / a q'.2)) z)
      (funext fun d ↦ by
        show (a q'.2 d)⁻¹ * z.1.2 d + -(b q'.2 d / a q'.2 d) = _
        rw [ht]) hcd hlt
    rw [memberStrata_configAffineTime (ha' _), hz, moveStratum_mem_coneAt_iff (ha' _),
      Function.Injective.mem_set_image fun x y hxy ↦ by
        rw [← moveStratum_inv _ (ha' _) x, hxy, moveStratum_inv _ (ha' _)]]
    exact key

end CobordismSingularities.Structured.Excision
