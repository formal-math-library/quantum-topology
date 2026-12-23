/-
A torus end of a cusped hyperbolic 3-manifold is one of its cusps.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspRegion
import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Lemmas.Hyperbolic.CurveLift
import Mathlib.Topology.Homotopy.Lifting

/-!
# Torus ends and cusps

A torus end of a cusped hyperbolic manifold and one of its cusps have deep parts that are cofinal
in each other. The end lifts into the horoball of that cusp, and the translations of the lift
generate the group of the cusp. No further topology of the end is used.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_isEndAtCusp`: a torus end is at a cusp.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_lift`: the equivariant lift of the end
  into the horoball, whose two translations generate the group of the cusp.
-/

noncomputable section

open Set Matrix Topology

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}

/-- The end `e` is at the cusp with coordinate `g`: its deep parts and those of the cusp are
cofinal in each other. -/
structure IsEndAtCusp (g : SpecialLinearGroup (Fin 2) ℂ) (e : (Circle × Circle) × ℝ → X) :
    Prop where
  /-- Deep in the end one is deep in the cusp. -/
  exists_end_subset : ∀ T, 1 ≤ T → ∃ t, e '' {q | t < q.2} ⊆ S.deepCusp g T
  /-- Deep in the cusp one is deep in the end. -/
  exists_cusp_subset : ∀ t, ∃ T, 1 ≤ T ∧ S.deepCusp g T ⊆ e '' {q | t < q.2}

variable {S} {m l : Fin k → S.Γ} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
  {e : (Circle × Circle) × ℝ → X}

namespace IsCuspCoordinates

/-- The part of an end above some level lies in the deep part of one cusp. -/
theorem exists_end_subset_deepCusp (h : S.IsCuspCoordinates m l g a b)
    (he : Manifold3.IsTorusEnd e) {T : ℝ} (hT : 1 ≤ T) :
    ∃ i t, e '' {q | t < q.2} ⊆ S.deepCusp (g i) T := by
  obtain ⟨t, ht⟩ := he.exists_disjoint_of_isCompact (h.isCompact_compl_iUnion_deepCusp T)
  have hcov : e '' {q | t < q.2} ⊆ ⋃ i, S.deepCusp (g i) T := fun x hx =>
    not_notMem.1 (disjoint_left.1 ht hx)
  obtain ⟨i, hi⟩ := (he.isPreconnected_image_Ioi t).exists_subset_of_subset_iUnion
    (he.nonempty_image_Ioi t) (fun i => S.isOpen_deepCusp (g i) T) (fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inl rfl
      · exact Or.inr (h.disjoint_deepCusp hij hT hT)) hcov
  exact ⟨i, t, hi⟩

/-- Two deep parts that contain parts of one end belong to the same cusp. -/
theorem eq_of_end_subset (h : S.IsCuspCoordinates m l g a b) (he : Manifold3.IsTorusEnd e)
    {i j : Fin k} {T T' t t' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T')
    (hi : e '' {q | t < q.2} ⊆ S.deepCusp (g i) T)
    (hj : e '' {q | t' < q.2} ⊆ S.deepCusp (g j) T') : i = j := by
  by_contra hij
  obtain ⟨_, q, hq, rfl⟩ := he.nonempty_image_Ioi (max t t')
  rw [mem_ofPred_eq, max_lt_iff] at hq
  exact disjoint_left.1 (h.disjoint_deepCusp hij hT hT') (hi ⟨q, hq.1, rfl⟩) (hj ⟨q, hq.2, rfl⟩)

/-- A torus end is at one of the cusps. -/
theorem exists_isEndAtCusp (h : S.IsCuspCoordinates m l g a b) (he : Manifold3.IsTorusEnd e) :
    ∃ i, S.IsEndAtCusp (g i) e := by
  obtain ⟨i, t₁, h₁⟩ := h.exists_end_subset_deepCusp he le_rfl
  have hsub : ∀ T, 1 ≤ T → ∃ t, e '' {q | t < q.2} ⊆ S.deepCusp (g i) T := fun T hT => by
    obtain ⟨j, t, ht⟩ := h.exists_end_subset_deepCusp he hT
    exact ⟨t, h.eq_of_end_subset he hT le_rfl ht h₁ ▸ ht⟩
  refine ⟨i, hsub, fun t => ?_⟩
  obtain ⟨T, hT, hTd⟩ := h.exists_forall_disjoint_deepCusp (he.isCompact_level (t + 1))
  refine ⟨T, hT, ?_⟩
  set U : Set X := S.deepCusp (g i) T
  have hU : IsPreconnected U := S.isPreconnected_deepCusp _ (zero_le_one.trans hT)
  -- the end above `t + 1` is open and closed in the deep part
  have hdisj : ∀ x ∈ U, x ∈ e '' {q | t + 1 ≤ q.2} → x ∈ e '' {q | t + 1 < q.2} := by
    rintro _ hx ⟨q, hq, rfl⟩
    refine ⟨q, (show t + 1 < q.2 from lt_of_le_of_ne hq fun heq => ?_), rfl⟩
    exact disjoint_left.1 (hTd i) hx ⟨q, heq.symm, rfl⟩
  obtain ⟨t', ht'⟩ := hsub T hT
  have hne : (U ∩ e '' {q | t + 1 < q.2}).Nonempty := by
    obtain ⟨_, q, hq, rfl⟩ := he.nonempty_image_Ioi (max t' (t + 1))
    rw [mem_ofPred_eq, max_lt_iff] at hq
    exact ⟨e q, ht' ⟨q, hq.1, rfl⟩, q, hq.2, rfl⟩
  have hUsub : U ⊆ e '' {q | t + 1 < q.2} := by
    refine hU.subset_left_of_subset_union (he.isOpen_image_Ioi _)
      (he.isClosed_image_Ici (t + 1)).isOpen_compl ?_ (fun x hx => ?_) hne
    · rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hx'
      exact hx' ⟨q, (show t + 1 ≤ q.2 from le_of_lt hq), rfl⟩
    · by_cases hx' : x ∈ e '' {q | t + 1 ≤ q.2}
      · exact Or.inl (hdisj x hx hx')
      · exact Or.inr hx'
  exact hUsub.trans (image_mono fun q hq => (lt_add_one t).trans hq)

/-- A continuous map of a preconnected space into the preimage in `H³` of a horoball of a cusp
stays in this horoball as soon as it meets it. -/
theorem mem_horoball_of_forall_proj_mem (h : S.IsCuspCoordinates m l g a b) {i : Fin k}
    {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] {F : α → UpperHalfSpace}
    (hF : Continuous F) (hp : ∀ v, S.proj (F v) ∈ S.deepCusp (g i) 1) {v₀ : α}
    (hv₀ : F v₀ ∈ horoball (g i)) (v : α) : F v ∈ horoball (g i) := by
  let U : S.Γ → Set UpperHalfSpace := fun γ =>
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g i)
  have hUo : ∀ γ, IsOpen (U γ) := fun γ =>
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).toHomeomorph.isOpenMap _ (isOpen_horoball (g i))
  have hUd : ∀ γ δ : S.Γ, U γ = U δ ∨ Disjoint (U γ) (U δ) := by
    intro γ δ
    rw [or_iff_not_imp_right, not_disjoint_iff]
    rintro ⟨_, ⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
    obtain ⟨-, hmem⟩ := h.eq_of_nonempty i i
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace))
      (S.Γ.mul_mem (S.Γ.inv_mem γ.2) δ.2)
      ⟨p, ⟨q, hq, by
        change (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm
          ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) = p
        rw [hqp]
        exact (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply p⟩, hp⟩
    have himg := image_horoball_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
    calc U γ = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ''
          (((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ *
            (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) '' horoball (g i)) := by rw [himg]
      _ = U δ := by
        rw [image_image]
        exact image_congr fun x _ =>
          (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).apply_symm_apply _
  have hcov : range F ⊆ ⋃ γ, U γ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨_, hq, hqw⟩ := hp w
    obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hqw
    exact mem_iUnion.2 ⟨⟨γ, hγ⟩, _, hq, hγq⟩
  obtain ⟨γ, hγ⟩ := (isPreconnected_range hF).exists_subset_of_subset_iUnion
    ⟨_, mem_range_self v₀⟩ hUo hUd hcov
  rcases hUd γ 1 with heq | hdis
  · obtain ⟨q, hq, hqv⟩ := heq ▸ hγ (mem_range_self v)
    exact hqv ▸ hq
  · exact absurd ⟨F v₀, hv₀, rfl⟩ (disjoint_left.1 hdis (hγ (mem_range_self v₀)))

/-- The end lifts to a continuous map of `ℝ³` into the horoball of its cusp, equivariant under two
elements of the group of the cusp. -/
theorem exists_lift_subset (h : S.IsCuspCoordinates m l g a b) (he : Manifold3.IsTorusEnd e)
    {i : Fin k} {t₀ : ℝ} (ht₀ : e '' {q | t₀ < q.2} ⊆ S.deepCusp (g i) 1) :
    ∃ (F : C(ℝ × ℝ × ℝ, UpperHalfSpace)) (M L : S.Γ),
      (∀ x y t : ℝ, S.proj (F (x, y, t)) =
        e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t)) ∧
      (∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
        ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
          (F (x, y, t))) ∧
      (∀ v, F v ∈ horoball (g i)) ∧
      (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ∧
      (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  have cov := S.proj_isCoveringMap
  set Q : C(ℝ × ℝ × ℝ, X) := ⟨fun v =>
    e ((Circle.exp (2 * Real.pi * v.1), Circle.exp (2 * Real.pi * v.2.1)), t₀ + Real.exp v.2.2),
    he.isOpenEmbedding.continuous.comp (by fun_prop)⟩ with hQ
  have hQmem : ∀ v, Q v ∈ S.deepCusp (g i) 1 := fun v =>
    ht₀ ⟨_, lt_add_of_pos_right t₀ (Real.exp_pos _), rfl⟩
  obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hpQ⟩ := hQmem 0
  obtain ⟨F, ⟨hF0, hFQ⟩, -⟩ := cov.existsUnique_continuousMap_lifts Q 0 (g i • p₀) hpQ
  have hproj : ∀ v, S.proj (F v) = Q v := fun v => congrFun hFQ v
  have hball : ∀ v, F v ∈ horoball (g i) := fun v =>
    h.mem_horoball_of_forall_proj_mem F.continuous (fun w => hproj w ▸ hQmem w) (v₀ := 0)
      ⟨p₀, hp₀, hF0.symm⟩ v
  have htr : ∀ d : ℝ × ℝ × ℝ, (∀ v, Q (v + d) = Q v) → ∃ γ : S.Γ,
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ∧
      ∀ v, F (v + d) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (F v) := by
    intro d hd
    obtain ⟨γ, hγ, hγF⟩ := S.proj_eq_iff_exists_mem.1
      (show S.proj (F 0) = S.proj (F (0 + d)) by rw [hproj, hproj, hd])
    have heq : (fun v => F (v + d)) = fun v => γ (F v) :=
      cov.eq_of_comp_eq (F.continuous.comp (continuous_id.add continuous_const))
        (γ.continuous.comp F.continuous) (funext fun v => by
          show S.proj (F (v + d)) = S.proj (γ (F v))
          rw [S.proj_apply_of_mem hγ, hproj, hproj, hd]) 0 hγF.symm
    exact ⟨⟨γ, hγ⟩, (h.eq_of_nonempty i i γ hγ ⟨_, ⟨_, hball 0, hγF⟩, hball (0 + d)⟩).2,
      congrFun heq⟩
  have hper : ∀ x : ℝ, Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x) := by
    intro x
    rw [mul_add, mul_one]
    exact Circle.periodic_exp _
  obtain ⟨M, hMc, hM⟩ := htr (1, 0, 0) fun v => by simp [hQ, hper]
  obtain ⟨L, hLc, hL⟩ := htr (0, 1, 0) fun v => by simp [hQ, hper]
  refine ⟨F, M, L, fun x y t => hproj (x, y, t), fun p q x y t => ?_, hball, hMc, hLc⟩
  have hx := apply_add_intCast_of_apply_add_one (σ := fun s => F (s, y + q, t))
    (γ := (M : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (fun s => by simpa using hM (s, y + q, t)) p x
  have hy := apply_add_intCast_of_apply_add_one (σ := fun s => F (x, s, t))
    (γ := (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (fun s => by simpa using hL (x, s, t)) q y
  exact hx.trans (congrArg _ hy)

/-- A path in the part of an end above a level comes from a path in `ℝ³`, whose ends differ by
integers in the circle coordinates when the path is closed. -/
theorem exists_path_coordinates {e : (Circle × Circle) × ℝ → X} (he : Manifold3.IsTorusEnd e)
    {t₀ : ℝ} {c : C(unitInterval, X)} (hc : ∀ s, c s ∈ e '' {q | t₀ < q.2}) (hclosed : c 1 = c 0) :
    ∃ (v : C(unitInterval, ℝ × ℝ × ℝ)) (p q : ℤ),
      (∀ s, e ((Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2.1)),
        t₀ + Real.exp (v s).2.2) = c s) ∧
      v 1 = ((v 0).1 + p, (v 0).2.1 + q, (v 0).2.2) := by
  have he' := he.tail t₀
  have hc' : ∀ s, c s ∈ range fun q : (Circle × Circle) × ℝ => e (q.1, t₀ + Real.exp q.2) :=
    fun s => by rw [he.range_tail t₀]; exact hc s
  let z : C(unitInterval, (Circle × Circle) × ℝ) :=
    ⟨fun s => he'.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨_, hc' s⟩,
      he'.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
        (c.continuous.subtype_mk _)⟩
  have hz : ∀ s, e ((z s).1, t₀ + Real.exp (z s).2) = c s := fun s =>
    congrArg Subtype.val
      (he'.isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hc' s⟩)
  have hz1 : z 1 = z 0 := he'.isOpenEmbedding.injective (by simp only [hz, hclosed])
  let z₁ : C(unitInterval, Circle) := ⟨fun s => (z s).1.1, by fun_prop⟩
  let z₂ : C(unitInterval, Circle) := ⟨fun s => (z s).1.2, by fun_prop⟩
  obtain ⟨θ₁, hθ₁⟩ := Circle.exp_surjective (z 0).1.1
  obtain ⟨θ₂, hθ₂⟩ := Circle.exp_surjective (z 0).1.2
  set l₁ := Circle.isCoveringMap_exp.liftPath z₁ θ₁ hθ₁.symm
  set l₂ := Circle.isCoveringMap_exp.liftPath z₂ θ₂ hθ₂.symm
  have hl₁e : ∀ s, Circle.exp (l₁ s) = (z s).1.1 :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts z₁ θ₁ hθ₁.symm)
  have hl₂e : ∀ s, Circle.exp (l₂ s) = (z s).1.2 :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts z₂ θ₂ hθ₂.symm)
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 (show Circle.exp (l₁ 1) = Circle.exp (l₁ 0) by
    rw [hl₁e, hl₁e, hz1])
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 (show Circle.exp (l₂ 1) = Circle.exp (l₂ 0) by
    rw [hl₂e, hl₂e, hz1])
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨⟨fun s => (l₁ s / (2 * Real.pi), l₂ s / (2 * Real.pi), (z s).2), by fun_prop⟩,
    p, q, fun s => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, mul_div_cancel₀ _ hpi, hl₁e, hl₂e]
    exact hz s
  · simp only [ContinuousMap.coe_mk, hp, hq, hz1, Prod.mk.injEq, and_true]
    constructor <;> field_simp

/-- The translations of a lift of an end into the horoball of its cusp generate the elements of
the group of this cusp. -/
theorem mem_closure_of_lift (h : S.IsCuspCoordinates m l g a b) (he : Manifold3.IsTorusEnd e)
    {i : Fin k} {t₀ T : ℝ} (hT : 1 ≤ T) (hTsub : S.deepCusp (g i) T ⊆ e '' {q | t₀ < q.2})
    {F : C(ℝ × ℝ × ℝ, UpperHalfSpace)} {M L : S.Γ}
    (hproj : ∀ x y t : ℝ, S.proj (F (x, y, t)) =
      e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t))
    (hequiv : ∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
      ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
        (F (x, y, t)))
    (hball : ∀ v, F v ∈ horoball (g i))
    (hMc : (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    (hLc : (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {w : ℂ}
    (hw : ∀ p, γ (g i • p) = g i • UpperHalfSpace.shift w p) :
    γ ∈ Subgroup.closure
      {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  have hT0 : 0 < T + 1 := by linarith
  let P : C(unitInterval, UpperHalfSpace) :=
    ⟨fun s => g i • UpperHalfSpace.mk ((s : ℝ) * w) (T + 1) hT0,
      (continuous_const_smul _).comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hP1 : P 1 = γ (P 0) := by
    show g i • UpperHalfSpace.mk _ _ _ = γ (g i • UpperHalfSpace.mk _ _ _)
    rw [hw]
    congr 1
    exact UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl
  obtain ⟨v, p, q, hv, hv1⟩ := exists_path_coordinates he
    (c := ⟨fun s => S.proj (P s), S.proj_continuous.comp P.continuous⟩)
    (fun s => hTsub ⟨_, ⟨_, lt_add_one T, rfl⟩, rfl⟩)
    (show S.proj (P 1) = S.proj (P 0) by rw [hP1, S.proj_apply_of_mem hγ])
  have hv' : ∀ s, S.proj (F (v s)) = S.proj (P s) := fun s =>
    (hproj (v s).1 (v s).2.1 (v s).2.2).trans (hv s)
  obtain ⟨δ, hδ, hδ0⟩ := S.proj_eq_iff_exists_mem.1 (hv' 0)
  have heq : (fun s => δ (F (v s))) = P :=
    S.proj_isCoveringMap.eq_of_comp_eq (δ.continuous.comp (F.continuous.comp v.continuous))
      P.continuous (funext fun s => by
        show S.proj (δ (F (v s))) = S.proj (P s)
        rw [S.proj_apply_of_mem hδ, hv']) 0 hδ0
  set N : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
    (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q
    with hN
  have hNF : F (v 1) = N (F (v 0)) := by
    rw [hv1]
    exact hequiv p q _ _ _
  have hP0 : P 0 ∈ horoball (g i) :=
    ⟨_, (show (1 : ℝ) < T + 1 from lt_add_of_le_of_pos hT one_pos), rfl⟩
  have hδc := (h.eq_of_nonempty i i δ hδ ⟨P 0, ⟨_, hball (v 0), hδ0⟩, hP0⟩).2
  obtain ⟨u₁, hu₁⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hδc
  obtain ⟨u₂, hu₂⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i)
    (mul_mem (zpow_mem hMc p) (zpow_mem hLc q))
  have hcomm : δ * N = N * δ := commute_of_shift hu₁ hu₂
  have hfix : ((γ * δ)⁻¹ * (δ * N)) (F (v 0)) = F (v 0) := by
    have e1 : (δ * N) (F (v 0)) = (γ * δ) (F (v 0)) := by
      show δ (N (F (v 0))) = γ (δ (F (v 0)))
      rw [← hNF, congrFun heq 1, congrFun heq 0, hP1]
    show (γ * δ).symm ((δ * N) (F (v 0))) = _
    rw [e1]
    exact (γ * δ).symm_apply_apply _
  have hNΓ : N ∈ S.Γ := S.Γ.mul_mem (S.Γ.zpow_mem M.2 p) (S.Γ.zpow_mem L.2 q)
  have h1 := inv_mul_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem (S.Γ.mul_mem hγ hδ))
    (S.Γ.mul_mem hδ hNΓ)) _ hfix)
  rw [hcomm] at h1
  rw [mul_right_cancel h1, hN]
  set G : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  exact Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (k := G) (mem_insert _ _)) p)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (k := G) (mem_insert_of_mem _ rfl)) q)

/-- The equivariant lift of the part of an end above some level into the horoball of its cusp:
the translations `M` and `L` of the lift along the two circles generate the group of the cusp. -/
theorem exists_lift (h : S.IsCuspCoordinates m l g a b) (he : Manifold3.IsTorusEnd e) {i : Fin k}
    (hi : S.IsEndAtCusp (g i) e) :
    ∃ (F : C(ℝ × ℝ × ℝ, UpperHalfSpace)) (t₀ : ℝ) (M L : S.Γ),
      (∀ x y t : ℝ, S.proj (F (x, y, t)) =
        e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t)) ∧
      (∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
        ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
          (F (x, y, t))) ∧
      (∀ v, F v ∈ horoball (g i)) ∧
      Subgroup.closure
          {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} =
        Subgroup.closure
          {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  obtain ⟨t₀, ht₀⟩ := hi.exists_end_subset 1 le_rfl
  obtain ⟨F, M, L, hproj, hequiv, hball, hMc, hLc⟩ := h.exists_lift_subset he ht₀
  refine ⟨F, t₀, M, L, hproj, hequiv, hball,
    le_antisymm ((Subgroup.closure_le _).2 (insert_subset hMc (singleton_subset_iff.2 hLc))) ?_⟩
  obtain ⟨T, hT, hTsub⟩ := hi.exists_cusp_subset t₀
  rw [Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact h.mem_closure_of_lift he hT hTsub hproj hequiv hball hMc hLc (m i).2 (h.shift_meridian i)
  · exact h.mem_closure_of_lift he hT hTsub hproj hequiv hball hMc hLc (l i).2 (h.shift_longitude i)

end IsCuspCoordinates

end CompleteStructure

end Hyperbolic
