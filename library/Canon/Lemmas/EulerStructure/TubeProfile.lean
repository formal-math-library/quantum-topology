/-
Vector fields given by profiles in the coordinates of a tube.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.PolarChart
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.TangentSection

/-!
# Profile fields of a tube

A profile gives for each radius `r` a real number `a` and a complex number `b`; in the coordinates
`(t, w)` of a tube it stands for the vector field `(a, b w)` at the radius `r = ‖w‖`.  Fields of
this kind on the tube, continued by a given field outside, are continuous when the profiles are
and agree with the given field on a shell, and homotopies of profiles give homotopies of fields.

## Main definitions

* `Knot.Tube.profileVec`, `Knot.Tube.profileField`

## Main results

* `Knot.Tube.continuous_profileField`, `Knot.Tube.continuousAt_profileField`
* `Knot.Tube.profileField_ne_zero`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The vector `(a, b w)` of the profile `f` at the point `(t, w)`, where `(a, b) = f ‖w‖`. -/
def profileVec (f : ℝ → ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℂ := ((f ‖p.2‖).1, (f ‖p.2‖).2 * p.2)

/-- The field with the profiles `f` on the points of radius less than `R` of the tube and the
field `v` elsewhere. -/
def profileField (T : Tube L) (R : ℝ) (f : Fin n → ℝ → ℝ × ℂ)
    (v : ∀ x : M, TangentSpace (𝓡 3) x) (x : M) : TangentSpace (𝓡 3) x :=
  open Classical in
  if h : ∃ q : Fin n × (ℝ × ℂ), ‖q.2.2‖ < R ∧ T q.1 q.2 = x then
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T h.choose.1) h.choose.2
      (profileVec (f h.choose.1) h.choose.2) : EuclideanSpace ℝ (Fin 3))
  else v x

variable (T : Tube L) {R : ℝ} {f : Fin n → ℝ → ℝ × ℂ} {v : ∀ x : M, TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a tube does not change when the circle coordinate moves by periods. -/
theorem mfderiv_add_int_mul (i : Fin n) (t : ℝ) (k : ℤ) (w : ℂ) (u : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t + k * (2 * Real.pi), w) u :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, w) u := by
  have hd := (T.contMDiff i).mdifferentiable (by simp) (t + k * (2 * Real.pi), w)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hd ⊢
  have h := mfderiv_add_const_of_periodic (f := T i) (c := ((k * (2 * Real.pi), 0) : ℝ × ℂ))
    (fun q => by
      obtain ⟨s, z⟩ := q
      rw [show ((s, z) : ℝ × ℂ) + (k * (2 * Real.pi), 0) = (s + k * (2 * Real.pi), z) from
        Prod.ext rfl (add_zero z)]
      exact T.apply_add_int_mul i s k z)
    (p := (t, w)) (by simpa using hd)
  rw [show ((t, w) : ℝ × ℂ) + (k * (2 * Real.pi), 0) = (t + k * (2 * Real.pi), w) from
    Prod.ext rfl (add_zero w)] at h
  exact congrArg (fun φ : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h

omit [IsManifold (𝓡 3) ∞ M] in
/-- At a point of the tube the field is the vector of the profile. -/
theorem profileField_apply (i : Fin n) (p : ℝ × ℂ) (hp : ‖p.2‖ < R) :
    profileField T R f v (T i p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (profileVec (f i) p) := by
  have h : ∃ q : Fin n × (ℝ × ℂ), ‖q.2.2‖ < R ∧ T q.1 q.2 = T i p := ⟨(i, p), hp, rfl⟩
  obtain ⟨hj, hw, k, hk⟩ := T.injective (s := h.choose.2.1) (w := h.choose.2.2) (t := p.1)
    (w' := p.2) h.choose_spec.2
  have hq : h.choose = (i, (p.1 + k * (2 * Real.pi), p.2)) :=
    Prod.ext hj (Prod.ext (by linarith) hw)
  refine (dif_pos h).trans ?_
  generalize h.choose = q at hq ⊢
  subst hq
  exact T.mfderiv_add_int_mul i p.1 k p.2 _

omit [IsManifold (𝓡 3) ∞ M] in
/-- Off the tube the field is the given one. -/
theorem profileField_of_forall_ne {x : M} (hx : ∀ i (p : ℝ × ℂ), ‖p.2‖ < R → T i p ≠ x) :
    profileField T R f v x = v x :=
  dif_neg fun ⟨q, hq, e⟩ => hx q.1 q.2 hq e

omit [IsManifold (𝓡 3) ∞ M] in
/-- On a shell where the given field has the profiles, the field is the given one. -/
theorem profileField_eq {x : M}
    (h : ∀ i (p : ℝ × ℂ), ‖p.2‖ < R → T i p = x →
      v (T i p) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (profileVec (f i) p)) :
    profileField T R f v x = v x := by
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < R ∧ T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    rw [T.profileField_apply i p hp, h i p hp rfl]
  · simp only [not_exists, not_and] at hx
    exact T.profileField_of_forall_ne hx

/-- The lift of a moving tube vector is continuous. -/
theorem continuous_tangent_apply {Z : Type*} [TopologicalSpace Z] (i : Fin n) {q : Z → ℝ × ℂ}
    {u : Z → ℝ × ℂ} (hq : Continuous q) (hu : Continuous u) :
    Continuous fun z => (⟨T i (q z),
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (q z) (u z)⟩ : TangentBundle (𝓡 3) M) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
    have h := T.contMDiff i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have e : ∀ x u : ℝ × ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) x u :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x u := fun x u => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine ((h1.continuous_tangentMap (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
      (hq.prodMk hu))).congr fun z => ?_
  exact congrArg (fun w => (⟨T i (q z), w⟩ : TangentBundle (𝓡 3) M)) (e _ _).symm

variable {Z : Type*} [TopologicalSpace Z] {F : Z → Fin n → ℝ → ℝ × ℂ}

/-- The vector of a continuous family of profiles moves continuously. -/
theorem continuous_profileVec {g : Z → ℝ → ℝ × ℂ} (hg : Continuous fun a : Z × ℝ => g a.1 a.2) :
    Continuous fun a : Z × ℝ × ℂ => profileVec (g a.1) a.2 := by
  have h := hg.comp (show Continuous fun a : Z × ℝ × ℂ => (a.1, ‖a.2.2‖) by fun_prop)
  exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).mul (by fun_prop))

/-- A family of profile fields is continuous at the points of the tube. -/
theorem continuousAt_profileField (hF : ∀ i, Continuous fun a : Z × ℝ => F a.1 i a.2) (z : Z)
    (i : Fin n) (p : ℝ × ℂ) (hp : ‖p.2‖ < R) :
    ContinuousAt (fun a : Z × M =>
      (⟨a.2, profileField T R (F a.1) v a.2⟩ : TangentBundle (𝓡 3) M)) (z, T i p) := by
  set G := fun a : Z × M => (⟨a.2, profileField T R (F a.1) v a.2⟩ : TangentBundle (𝓡 3) M)
  set g := Prod.map (id : Z → Z) (T i)
  have hU : IsOpen {a : Z × ℝ × ℂ | ‖a.2.2‖ < R} := isOpen_lt (by fun_prop) continuous_const
  have hG : ContinuousAt (G ∘ g) (z, p) := by
    refine (T.continuous_tangent_apply i (q := fun a : Z × ℝ × ℂ => a.2) continuous_snd
      (continuous_profileVec (g := fun z => F z i) (hF i))).continuousAt.congr ?_
    filter_upwards [hU.mem_nhds (show (z, p) ∈ {a : Z × ℝ × ℂ | ‖a.2.2‖ < R} from hp)] with a ha
    exact congrArg (fun u => (⟨T i a.2, u⟩ : TangentBundle (𝓡 3) M))
      (T.profileField_apply i a.2 ha).symm
  intro S hS
  have h1 : g '' (g ⁻¹' (G ⁻¹' S)) ∈ 𝓝 (g (z, p)) :=
    (IsOpenMap.id.prodMap (T.isOpenMap i)).image_mem_nhds (hG hS)
  exact mem_map.2 (mem_of_superset h1 (image_preimage_subset _ _))

/-- A family of profile fields that agree with the given field on a shell is continuous. -/
theorem continuous_profileField [T2Space M] {r : ℝ} (hr : r < R)
    (hF : ∀ i, Continuous fun a : Z × ℝ => F a.1 i a.2)
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))
    (h : ∀ z i (p : ℝ × ℂ), r < ‖p.2‖ → ‖p.2‖ < R →
      v (T i p) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (profileVec (F z i) p)) :
    Continuous fun a : Z × M =>
      (⟨a.2, profileField T R (F a.1) v a.2⟩ : TangentBundle (𝓡 3) M) := by
  refine continuous_iff_continuousAt.2 fun ⟨z, x⟩ => ?_
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < R ∧ T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    exact T.continuousAt_profileField hF z i p hp
  simp only [not_exists, not_and] at hx
  set K : Set M := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) r) with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (T.isCompact_image_closedBall i r).isClosed
  have hxK : x ∈ Kᶜ := fun hxK => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hxK
    exact hx i p ((mem_closedBall_zero_iff.1 hp).trans_lt hr) e
  refine (hv.comp continuous_snd).continuousAt.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hxK)]
    with a ha
  refine congrArg (fun u => (⟨a.2, u⟩ : TangentBundle (𝓡 3) M))
    (T.profileField_eq fun i p hp e => h a.1 i p ?_ hp).symm
  by_contra hle
  exact ha (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, e⟩)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A profile field has no zero where the axial profile does not vanish, or the radius and the
disc profile do not. -/
theorem profileField_apply_ne_zero (i : Fin n) (p : ℝ × ℂ) (hp : ‖p.2‖ < R)
    (h : (f i ‖p.2‖).1 ≠ 0 ∨ p.2 ≠ 0 ∧ (f i ‖p.2‖).2 ≠ 0) :
    profileField T R f v (T i p) ≠ 0 := by
  rw [T.profileField_apply i p hp]
  intro e
  have h0 := T.mfderiv_injective i p (e.trans (map_zero _).symm)
  rcases h with h | ⟨h, h'⟩
  · exact h (congrArg Prod.fst h0)
  · exact mul_ne_zero h' h (congrArg Prod.snd h0)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A profile field continued by a field without zeros has no zeros. -/
theorem profileField_ne_zero (hv : ∀ x, v x ≠ 0)
    (h : ∀ i (p : ℝ × ℂ), ‖p.2‖ < R →
      (f i ‖p.2‖).1 ≠ 0 ∨ p.2 ≠ 0 ∧ (f i ‖p.2‖).2 ≠ 0) (x : M) :
    profileField T R f v x ≠ 0 := by
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < R ∧ T i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    exact T.profileField_apply_ne_zero i p hp (h i p hp)
  · simp only [not_exists, not_and] at hx
    rw [T.profileField_of_forall_ne hx]
    exact hv x

end Knot.Tube

end
