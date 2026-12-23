import Canon.CobordismSingularities.Proofs.Excision.Comparison.Members

/-!
# Affine changes of time of families of configurations

An increasing affine change of the times carries a family of configurations to one: the frames
have their time components scaled, and the products with the cones are carried to products with
the cones, as the times of a product are those of its stratum and the time components of its
vectors are combinations of those of the frame of the stratum.

## Main definitions

* `CobordismSingularities.Excision.scaleTimes a μ`, `configAffineTime a b μ`.

## Main results

* `IsConfigFamily.affineTime`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ} {P : Type} [TopologicalSpace P]

/-- A value with the time components of its vectors scaled. -/
def scaleValue (a : Fin n → ℝ) (v : ConfigValue X) : ConfigValue X :=
  (v.1, fun d ↦ timeScale a (v.2 d))

/-- A member with the time components of its values scaled. -/
def scaleTimes (a : Fin n → ℝ) (μ : ConfigMember X m K) : ConfigMember X m K :=
  ⟨μ.base, fun e ↦ (μ.value e).map (scaleValue a)⟩

/-- A member with its times moved by an affine map and the time components of its values scaled by
the linear part. -/
def configAffineTime (a b : Fin n → ℝ) (μ : ConfigMember X m K) : ConfigMember X m K :=
  scaleTimes a (μ.affineTime a b)

/-- The identical change of time. -/
theorem configAffineTime_one (μ : ConfigMember X m K) : configAffineTime 1 0 μ = μ := by
  rw [configAffineTime, FieldMember.affineTime_one]
  refine FieldMember.ext rfl (funext fun e ↦ ?_)
  have h : scaleValue (X := X) (1 : Fin n → ℝ) = id := funext fun v ↦
    Prod.ext rfl (funext fun d ↦ Prod.ext rfl (funext fun i ↦ one_mul ((v.2 d).2 i)))
  show (μ.value e).map _ = _
  rw [h]
  cases μ.value e <;> rfl

/-- A point with a value, moved. -/
def moveStratum (a b : Fin n → ℝ) (z : Ambient n × ConfigValue X) :
    Ambient n × ConfigValue X :=
  (affinePointTime a b z.1, scaleValue a z.2)

/-- Moving back. -/
theorem moveStratum_inv {a : Fin n → ℝ} (b : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (z : Ambient n × ConfigValue X) :
    moveStratum a⁻¹ (-(b / a)) (moveStratum a b z) = z := by
  refine Prod.ext (affinePointTime_inv ha z.1) (Prod.ext rfl (funext fun d ↦ ?_))
  refine Prod.ext rfl (funext fun i ↦ ?_)
  simp [moveStratum, scaleValue, timeScale_apply, ha i]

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
  obtain ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := hz
  refine ⟨_, ⟨zS, hS, rfl⟩, x, hx, j, zE, hE, r, hr, ?_, h₂, fun d ↦ ?_⟩
  · show affinePointTime a b z.1 = _
    rw [h₁]
    rfl
  · have h := h₃ d
    split_ifs at h ⊢ with hd
    · obtain ⟨zE', hE', hx', hd', c, w, hw, he⟩ := h
      refine ⟨zE', hE', hx', hd', c, w, hw, ?_⟩
      show timeScale a (z.2.2 d) = _
      rw [he, timeScale_apply]
      refine Prod.ext rfl (funext fun t ↦ ?_)
      simp [moveStratum, scaleValue, timeScale_apply, Finset.mul_sum, mul_left_comm]
    · show timeScale a (z.2.2 d) = 0
      rw [h]
      exact map_zero _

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
    fun β e he v hv hpos ↦ ?_⟩ <;>
    obtain ⟨e₀, he₀, v₀, hv₀, rfl, rfl⟩ := exists_of_configAffineTime_value ha he hv
  · exact h.standIn β e₀ he₀ v₀ hv₀
  · obtain ⟨h₁, h₂⟩ := h.invariant β e₀ he₀ v₀ hv₀ y hy hfold
    exact ⟨⟨_, h₁, rfl⟩, (configAffineTime_value ha (y, e₀.2)).trans
      (by rw [h₂]; rfl)⟩
  · exact h.support β e₀ he₀ v₀ hv₀
  · obtain ⟨hli, hd⟩ := h.frame β e₀ he₀ v₀ hv₀ hpos
    have hinj : Function.Injective (timeScale a) := fun x y hxy ↦ by
      rw [timeScale_apply, timeScale_apply, Prod.ext_iff] at hxy
      exact Prod.ext hxy.1 (funext fun i ↦ mul_left_cancel₀ (ha i) (congrFun hxy.2 i))
    refine ⟨hli.map' (timeScale a).toLinearMap (LinearMap.ker_eq_bot.2 hinj), fun d ↦
      ⟨?_, fun hle ↦ ?_⟩⟩
    · have hu : (configAffineTime a b μ).base.union = affinePointTime a b '' μ.base.union := by
        simp [configAffineTime, scaleTimes, FieldMember.affineTime, FamilyMember.union,
          FamilyMember.affineTime, image_iUnion]
      rw [hu, span_tangentConeAt_affinePointTime ha]
      refine ⟨liftVector (v₀.2 d), (hd d).1, Prod.ext ?_ rfl⟩
      rfl
    · show timeScale a (v₀.2 d) = 0
      rw [(hd d).2 hle]
      exact map_zero _

/-- Affine changes of time keep families of configurations. -/
theorem IsConfigFamily.affineTime {v : P → ConfigMember X m K} (hv : IsConfigFamily v)
    (a b : C(P, Fin n → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsConfigFamily fun s ↦ configAffineTime (a s) (b s) (v s) := by
  have ha' : ∀ s i, a s i ≠ 0 := fun s i ↦ (ha s i).ne'
  have hfam := hv.fieldFamily.affineTime a b ha
  refine ⟨⟨hfam.isMemberFamily, fun s e he ↦ ?_, ?_⟩,
    fun s ↦ (hv.member s).affineTime (ha' s), fun β i q hq ↦ ?_⟩
  · show (((v s).affineTime (a s) (b s)).value e).map _ = none
    rw [hfam.value_eq_none s e he]
    rfl
  · obtain ⟨w, hw, hwv⟩ := hfam.exists_value
    refine ⟨fun p ↦ scaleValue (a p.1.2) (w p), hw.fst.prodMk (continuous_pi fun d ↦ ?_),
      fun p ↦ ⟨?_, trivial⟩⟩
    · have hwd : Continuous fun p ↦ (w p).2 d := (continuous_apply d).comp hw.snd
      refine hwd.fst.prodMk (continuous_pi fun i ↦ ?_)
      exact ((continuous_apply i).comp (a.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).mul ((continuous_apply i).comp hwd.snd)
    · show (((v p.1.2).affineTime (a p.1.2) (b p.1.2)).value p.1.1).map _ = _
      rw [(hwv p).1]
      rfl
  · let back : (Fin n → ℝ) × P → (Fin n → ℝ) × P :=
      fun q ↦ (fun d ↦ (a q.2 d)⁻¹ * q.1 d + -(b q.2 d / a q.2 d), q.2)
    have hback : Continuous back := by
      refine (continuous_pi fun d ↦ ?_).prodMk continuous_snd
      have hs : ∀ c : C(P, Fin n → ℝ), Continuous fun q : (Fin n → ℝ) × P ↦ c q.2 d := fun c ↦
        (continuous_apply d).comp (c.continuous.comp continuous_snd)
      exact (((hs a).inv₀ fun q ↦ ha' q.2 d).mul ((continuous_apply d).comp continuous_fst)).add
        ((hs b).div (hs a) fun q ↦ ha' q.2 d).neg
    have hin : (back q).1 ∈ timeBox (v (back q).2).base := fun d ↦ by
      obtain ⟨h₁, h₂⟩ := hq d
      have hpos := ha q.2 d
      have e : (back q).1 d = (q.1 d - b q.2 d) / a q.2 d := by
        show (a q.2 d)⁻¹ * q.1 d + -(b q.2 d / a q.2 d) = _
        ring
      rw [mem_Ioo, e, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
      change a q.2 d * (v q.2).base.lo d 0 + b q.2 d < q.1 d at h₁
      change q.1 d < a q.2 d * (v q.2).base.hi d (Fin.last (K d)) + b q.2 d at h₂
      constructor <;> nlinarith
    obtain ⟨c, hc, hev⟩ := hv.collar β i _ hin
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

end CobordismSingularities.Excision
