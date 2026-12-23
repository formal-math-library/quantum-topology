/-
A framed tangle and its tubes carried by a smooth map of the box.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.WindowMap

/-!
# Carried tangles

A smooth map `Φ` of the box with the ends fixed, injective on a framed tangle, carries it to a
tangle; a field `E` added to the framing makes the carried framing when the image of a framing
vector is, up to a positive factor and a tangent vector, its sum with `E`.  A map of the cube
over `Φ` then carries tubes of the tangle to tubes of the carried one.

## Main results

* `FiniteTypeFoundations.exists_movedTangle`, `FiniteTypeFoundations.AreTubesOf.moved`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The framing vector of a point of a tangle is carried by `Φ` to its sum with `E`. -/
def IsCarriedFrame (Φ E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p v fr : ℝ × ℝ × ℝ) : Prop :=
  fderiv ℝ Φ p v ≠ 0 ∧ (∀ c : ℝ, fr + E p ≠ c • fderiv ℝ Φ p v) ∧
    ∃ A B : ℝ, 0 < A ∧ fderiv ℝ Φ p fr = A • (fr + E p) + B • fderiv ℝ Φ p v

/-- All framing vectors of a framed tangle are carried. -/
def IsCarriedFraming {a c : ℕ} (Φ E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : FramedTangleB a c) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      IsCarriedFrame Φ E (T.arc i t) (deriv (T.arc i) t) (T.arcFrame i t)) ∧
    ∀ j t, IsCarriedFrame Φ E (T.circle j t) (deriv (T.circle j) t) (T.circleFrame j t)

variable {Φ E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem deriv_comp_eq_fderiv (hΦ : ContDiff ℝ ∞ Φ) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) : deriv (fun t => Φ (γ t)) t = fderiv ℝ Φ (γ t) (deriv γ t) :=
  ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt).deriv

/-- **The carried tangle.** -/
theorem exists_movedTangle {a c : ℕ} (T : FramedTangleB a c) (hΦ : ContDiff ℝ ∞ Φ)
    (hE : ContDiff ℝ ∞ E) (hcar : IsCarriedFraming Φ E T)
    (hinj : InjOn Φ T.toTangleB.carrier)
    (hbox : ∀ p ∈ T.toTangleB.carrier, p ∈ TangleB.openBox T.width T.height →
      Φ p ∈ TangleB.openBox T.width T.height)
    (hend : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 ∨ q.2.2 = T.height → Φ q = q ∧ E q = 0) :
    ∃ T' : FramedTangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = Φ (T.arc i t) ∧
        T'.arcFrame i t = T.arcFrame i t + E (T.arc i t)) ∧
      ∀ j t, T'.circle j t = Φ (T.circle j t) ∧
        T'.circleFrame j t = T.circleFrame j t + E (T.circle j t) := by
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ T.toTangleB.carrier := fun i t ht =>
    Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hC : ∀ j t, T.circle j t ∈ T.toTangleB.carrier := fun j t =>
    Or.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩)
  exact ⟨
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := fun i t => Φ (T.arc i t)
      circle := fun j t => Φ (T.circle j t)
      arcFrame := fun i t => T.arcFrame i t + E (T.arc i t)
      circleFrame := fun j t => T.circleFrame j t + E (T.circle j t)
      arc_contDiff := fun i => hΦ.comp (T.arc_contDiff i)
      circle_contDiff := fun j => hΦ.comp (T.circle_contDiff j)
      circle_periodic := fun j t => congrArg Φ (T.circle_periodic j t)
      arc_deriv_ne_zero := fun i t ht => by
        rw [deriv_comp_eq_fderiv hΦ (T.arc_contDiff i)]
        exact (hcar.1 i t ht).1
      circle_deriv_ne_zero := fun j t => by
        rw [deriv_comp_eq_fderiv hΦ (T.circle_contDiff j)]
        exact (hcar.2 j t).1
      arc_injective := fun i i' t ht t' ht' e =>
        T.arc_injective i i' t ht t' ht' (hinj (hA i t ht) (hA i' t' ht') e)
      circle_injective := fun j j' t ht t' ht' e =>
        T.circle_injective j j' t ht t' ht' (hinj (hC j t) (hC j' t') e)
      arc_ne_circle := fun i j t ht t' e =>
        T.arc_ne_circle i j t ht t' (hinj (hA i t ht) (hC j t') e)
      arc_mem_openBox := fun i t ht =>
        hbox _ (hA i t (Ioo_subset_Icc_self ht)) (T.arc_mem_openBox i t ht)
      circle_mem_openBox := fun j t => hbox _ (hC j t) (T.circle_mem_openBox j t)
      arc_zero_mem := fun i => by
        rw [(hend _ (T.arc_zero_mem i).2.2.2).1]; exact T.arc_zero_mem i
      arc_one_mem := fun i => by
        rw [(hend _ (T.arc_one_mem i).2.2.2).1]; exact T.arc_one_mem i
      arcFrame_not_tangent := fun i t ht r => by
        rw [deriv_comp_eq_fderiv hΦ (T.arc_contDiff i)]
        exact (hcar.1 i t ht).2.1 r
      arcFrame_zero := fun i => by
        rw [(hend _ (T.arc_zero_mem i).2.2.2).2, add_zero]; exact T.arcFrame_zero i
      arcFrame_one := fun i => by
        rw [(hend _ (T.arc_one_mem i).2.2.2).2, add_zero]; exact T.arcFrame_one i
      arcFrame_contDiff := fun i => (T.arcFrame_contDiff i).add (hE.comp (T.arc_contDiff i))
      circleFrame_not_tangent := fun j t r => by
        rw [deriv_comp_eq_fderiv hΦ (T.circle_contDiff j)]
        exact (hcar.2 j t).2.1 r
      circleFrame_periodic := fun j t => by
        show _ + E (T.circle j (t + 1)) = _
        rw [T.circleFrame_periodic j t, T.circle_periodic j t]
      circleFrame_contDiff := fun j =>
        (T.circleFrame_contDiff j).add (hE.comp (T.circle_contDiff j)) },
    rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

variable {g f k : ℕ} {T T' : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- **Carried tubes.** -/
theorem AreTubesOf.moved (hT : AreTubesOf T K J) (hΦ : ContDiff ℝ ∞ Φ)
    (hcar : IsCarriedFraming Φ E T)
    (hw : T'.width = T.width) (hh : T'.height = T.height)
    (hA : ∀ i t, T'.arc i t = Φ (T.arc i t) ∧ T'.arcFrame i t = T.arcFrame i t + E (T.arc i t))
    (hC : ∀ j t, T'.circle j t = Φ (T.circle j t) ∧
      T'.circleFrame j t = T.circleFrame j t + E (T.circle j t))
    {F : Space → Space} (hF : ContDiff ℝ ∞ F)
    (hconj : ∀ q, F (boxToCube T.toTangleB q) = boxToCube T.toTangleB (Φ q))
    (hfix : ∀ y ∉ openCube, F y = y) (hinj : InjOn F (tubeSet K J))
    (hcube : ∀ y ∈ tubeSet K J, y ∈ openCube → F y ∈ openCube) :
    AreTubesOf T' (fun a => F ∘ K a) fun j => F ∘ J j := by
  have hbox : boxToCube T'.toTangleB = boxToCube T.toTangleB := by
    funext q; simp [boxToCube, hw, hh]
  have hlinb : boxToCubeLinear T'.toTangleB = boxLinear T.toTangleB := by
    funext q; simp [boxToCubeLinear, boxLinear, hw, hh]
  have hb : ∀ q, HasFDerivAt (boxToCube T.toTangleB) (boxLinear T.toTangleB) q := fun q => by
    rw [show boxToCube T.toTangleB = fun q => boxLinear T.toTangleB q + !₂[-1, 0, -1] from
      funext (boxToCube_eq _)]
    exact (boxLinear T.toTangleB).hasFDerivAt.add_const _
  have hDF : ∀ q v, fderiv ℝ F (boxToCube T.toTangleB q) (boxLinear T.toTangleB v) =
      boxLinear T.toTangleB (fderiv ℝ Φ q v) := fun q v => by
    have h1 : HasFDerivAt (fun q => F (boxToCube T.toTangleB q))
        ((fderiv ℝ F (boxToCube T.toTangleB q)).comp (boxLinear T.toTangleB)) q :=
      (hF.differentiable (by simp) _).hasFDerivAt.comp q (hb q)
    have h2 : HasFDerivAt (fun q => F (boxToCube T.toTangleB q))
        ((boxLinear T.toTangleB).comp (fderiv ℝ Φ q)) q :=
      ((hb _).comp q (hΦ.differentiable (by simp) q).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => hconj y)
    exact DFunLike.congr_fun (h1.unique h2) v
  have key : ∀ {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {L : ℝ × ℂ → Space},
      ContDiff ℝ ∞ γ → ContDiff ℝ ∞ γ' → (∀ t, γ' t = Φ (γ t)) →
      (∀ t, ν' t = ν t + E (γ t)) →
      (∀ t ∈ s, IsCarriedFrame Φ E (γ t) (deriv γ t) (ν t)) →
      IsTubeAlong (fun t => boxToCube T.toTangleB (γ t))
        (fun t => boxToCubeLinear T.toTangleB (ν t)) s L →
      IsTubeAlong (fun t => boxToCube T'.toTangleB (γ' t))
        (fun t => boxToCubeLinear T'.toTangleB (ν' t)) s (F ∘ L) := by
    intro γ γ' ν ν' s L hγ hγ' e₁ e₂ hs hL
    rw [hbox, hlinb]
    have ed : deriv γ' = fun t => fderiv ℝ Φ (γ t) (deriv γ t) := funext fun t => by
      rw [show γ' = fun t => Φ (γ t) from funext e₁, deriv_comp_eq_fderiv hΦ hγ]
    refine IsTubeAlong.reframe (hL.map (γ' := fun t => boxToCube T.toTangleB (γ' t))
      (v' := fun t => fderiv ℝ F (boxToCube T.toTangleB (γ t)) (boxToCubeLinear T.toTangleB (ν t)))
      (fun p => hF.contDiffAt) fun t ht => ⟨by rw [hconj, e₁], ?_, rfl⟩) fun t ht => ?_
    · rw [deriv_boxToCube_comp _ hγ', deriv_boxToCube_comp _ hγ, hDF, ed]
    · obtain ⟨-, -, A, B, hA', e⟩ := hs t ht
      refine ⟨A, B, hA', ?_⟩
      rw [deriv_boxToCube_comp _ hγ', ← boxLinear_apply, hDF, e, map_add, map_smul, map_smul,
        e₂, ed]
  refine ⟨fun a => key (T.arc_contDiff _) (T'.arc_contDiff _) (fun t => (hA _ t).1)
      (fun t => (hA _ t).2) (hcar.1 _) (hT.1 a),
    fun j => key (T.circle_contDiff j) (T'.circle_contDiff j) (fun t => (hC j t).1)
      (fun t => (hC j t).2) (fun t _ => hcar.2 j t) (hT.2.1 j),
    fun a u hu => ?_, fun a t ht u hu => ?_,
    fun j t u hu => ?_, fun x hx y hy e => ?_, fun x hx y hy e => ?_,
    fun a j t u t' u' ht hu hu' e => ?_⟩
  · obtain ⟨e0, e1⟩ := hT.2.2.1 a u hu
    have hz : ∀ b, (endPoint a b u : Space) ∉ openCube := fun b h => by
      have := h.2.2
      rw [coe_endPoint a b hu] at this
      rcases Bool.eq_false_or_eq_true a.isTop with e | e <;> simp [faceHeight, e] at this
    exact ⟨by show F _ = _; rw [e0, hfix _ (hz false)],
      by show F _ = _; rw [e1, hfix _ (hz true)]⟩
  · exact hcube _ (hT.mem_tubeSet_arc a (Ioo_subset_Icc_self ht) hu)
      (hT.2.2.2.1 a t ht u hu)
  · obtain ⟨h, e⟩ := hT.2.2.2.2.1 j t u hu
    exact ⟨hcube _ (hT.mem_tubeSet_circle j t hu) h, congrArg F e⟩
  · exact hT.2.2.2.2.2.1 hx hy (hinj (hT.mem_tubeSet_arc _ hx.1 hx.2)
      (hT.mem_tubeSet_arc _ hy.1 hy.2) e)
  · exact hT.2.2.2.2.2.2.1 hx hy (hinj (hT.mem_tubeSet_circle _ _ hx.2)
      (hT.mem_tubeSet_circle _ _ hy.2) e)
  · exact hT.2.2.2.2.2.2.2 a j t u t' u' ht hu hu'
      (hinj (hT.mem_tubeSet_arc _ ht hu) (hT.mem_tubeSet_circle _ _ hu') e)

end FiniteTypeFoundations

end
