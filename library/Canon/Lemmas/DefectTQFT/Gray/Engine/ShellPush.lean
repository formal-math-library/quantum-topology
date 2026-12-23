/-
Homeomorphisms supported in a shell of the cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Orientation
import Canon.Lemmas.DefectTQFT.Gray.Engine.Shell

/-!
# Homeomorphisms supported in a shell

A track on the boundary of the cube that keeps the height and every face, with a map of the
smaller cube that agrees with its lower end, becomes a piecewise affine homeomorphism of space:
from the identity it pushes the boundary by its upper end, and to the identity it moves only
inside the cube. Being injective and somewhere the identity, it keeps the orientation of space.

## Main results

* `DefectTQFT.IsTrack`, `DefectTQFT.IsInner`, `DefectTQFT.exists_shellPush`.
* `DefectTQFT.det_pos_of_eqOn_open`: a piecewise affine homeomorphism of space which is the
  identity somewhere keeps the sign of the determinant of every frame on which it is affine.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT

variable {δ : ℝ}

/-- A track on the boundary of the cube, keeping the faces and the two ends of time. -/
structure IsTrack (T : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) : Prop where
  isPiecewiseAffine : IsPiecewiseAffine T
  mem : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 →
    ∀ s ∈ Icc (0 : ℝ) 1, (∀ i, (T (p, s)).1 i ∈ Icc (0 : ℝ) 1 ∧ (p i = 0 → (T (p, s)).1 i = 0) ∧
      (p i = 1 → (T (p, s)).1 i = 1)) ∧ (T (p, s)).2 ∈ Icc (0 : ℝ) 1 ∧
        (s = 0 → (T (p, s)).2 = 0) ∧ (s = 1 → (T (p, s)).2 = 1)

/-- A map of the smaller cube that agrees with the lower end of a track. -/
structure IsInner (δ : ℝ) (T : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ)
    (E : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  isPiecewiseAffine : IsPiecewiseAffine E
  mem : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q →
    (∀ i, E q i ∈ Icc (0 : ℝ) 1) ∧ δ ≤ cubeDepth (E q)
  apply_shellMap : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 →
    E (shellMap δ (p, 0)) = shellMap δ (T (p, 0))

/-- The track read in the shell, the map `E` inside. -/
def shellTrack (δ : ℝ) (T : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) (E : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if cubeDepth q ≤ δ then shellMap δ (T (shellPoint δ q, shellHeight δ q)) else E q

/-- The same, with the cube and the rest of space mapped compatibly. -/
def shellExtend (δ : ℝ) (T : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) (E : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    (Fin 3 → ℝ) → Fin 3 → ℝ :=
  cubeExtend fun q => shellTrack δ T E (cubeClamp q)

variable {T T' : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ} {E E' : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- A track keeps the boundary. -/
theorem cubeDepth_eq_zero_of_track (hT : IsTrack T) {p : Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth p = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cubeDepth (T (p, s)).1 = 0 := by
  obtain ⟨hm, -⟩ := hT.mem p hp hd s hs
  obtain ⟨-, i, hi⟩ := mem_cubeBoundary_iff.2 ⟨hp, hd⟩
  refine (mem_cubeBoundary_iff.1 ⟨⟨fun j => (hm j).1.1, fun j => (hm j).1.2⟩, i, ?_⟩).2
  exact hi.imp (hm i).2.1 (hm i).2.2

/-- The track read in the shell on a point of the shell. -/
theorem shellTrack_shellMap (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {p : Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth p = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    shellTrack δ T E (shellMap δ (p, s)) = shellMap δ (T (p, s)) := by
  rw [shellTrack, if_pos ((cubeDepth_shellMap h0.le h1 hp hd s).trans_le (shellPush_mem h0.le s).2),
    shellHeight_shellMap h0 h1 hp hd hs, shellPoint_shellMap h0 h1 hp hd hs]

/-- Points of the shell of the unit cube are pushed points of the boundary. -/
theorem exists_eq_shellMap (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {q : Fin 3 → ℝ}
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth q ≤ δ) :
    ∃ p s, (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth p = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧
      shellMap δ (p, s) = q := by
  obtain ⟨⟨hp, hpd⟩, hs⟩ := shellPoint_mem h0 h1 hq hd
  exact ⟨_, _, hp, hpd, hs, shellMap_shellPoint δ q⟩

/-- From the inner end of the shell inwards the track reads the inner map. -/
theorem shellTrack_of_le_depth (hE : IsInner δ T E) (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) {q : Fin 3 → ℝ}
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hd : δ ≤ cubeDepth q) : shellTrack δ T E q = E q := by
  by_cases h : cubeDepth q ≤ δ
  · obtain ⟨p, s, hp, hpd, hs, rfl⟩ := exists_eq_shellMap h0 h1 hq h
    rw [cubeDepth_shellMap h0.le h1 hp hpd, shellPush_of_mem hs] at hd
    obtain rfl : s = 0 := le_antisymm (by nlinarith) hs.1
    rw [shellTrack_shellMap h0 h1 hp hpd hs, hE.apply_shellMap p hp hpd]
  · rw [shellTrack, if_neg h]

theorem isCubeMap_shellTrack (hT : IsTrack T) (hE : IsInner δ T E) (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 4) : IsCubeMap fun q => shellTrack δ T E (cubeClamp q) := by
  have key : ∀ q ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, shellTrack δ T E (cubeClamp q) i ∈ Icc (0 : ℝ) 1 ∧
      (q i = 0 → shellTrack δ T E (cubeClamp q) i = 0) ∧
      (q i = 1 → shellTrack δ T E (cubeClamp q) i = 1) := by
    intro q hq i
    rw [cubeClamp_of_mem hq]
    by_cases hd : cubeDepth q ≤ δ
    · obtain ⟨p, s, hp, hpd, hs, rfl⟩ :=
        exists_eq_shellMap h0 h1 (fun j => ⟨hq.1 j, hq.2 j⟩) hd
      rw [shellTrack_shellMap h0 h1 hp hpd hs]
      obtain ⟨hm, hs', -, hone⟩ := hT.mem p hp hpd s hs
      have hc := shellPush_mem h0.le s
      have hc' := hc.2.trans h1
      have hd' := shellPush_mem h0.le (T (p, s)).2
      simp only [shellMap]
      obtain ⟨hr, hz, ho⟩ := hm i
      have hb := shellCoord_mem hd'.1 (hd'.2.trans h1) hr
      have hb0 := shellCoord_mem hc.1 hc' (hp i)
      have hpush : shellPush δ s = 0 → shellPush δ (T (p, s)).2 = 0 := fun h => by
        rw [shellPush_of_mem hs, mul_eq_zero, sub_eq_zero] at h
        rw [hone (h.resolve_left h0.ne').symm, shellPush_of_mem ⟨zero_le_one, le_rfl⟩, sub_self,
          mul_zero]
      refine ⟨⟨hd'.1.trans hb.1, hb.2.trans (by linarith [hd'.1])⟩, fun h => ?_, fun h => ?_⟩
      · have hc0 : shellPush δ s = 0 := le_antisymm (hb0.1.trans h.le) hc.1
        rw [hc0, shellCoord_of_zero (hp i)] at h
        rw [hpush hc0, hz h, shellCoord_zero le_rfl]
      · have hc0 : shellPush δ s = 0 := le_antisymm (by linarith [hb0.2, h.ge]) hc.1
        rw [hc0, shellCoord_of_zero (hp i)] at h
        rw [hpush hc0, ho h, shellCoord_of_zero ⟨zero_le_one, le_rfl⟩]
    · rw [shellTrack, if_neg hd]
      have hi : 0 < endDist (q i) := h0.trans_le ((not_le.1 hd).le.trans (cubeDepth_le q i))
      refine ⟨(hE.mem q (fun j => ⟨hq.1 j, hq.2 j⟩) (not_le.1 hd).le).1 i, fun h => ?_,
        fun h => ?_⟩ <;> simp [endDist, h] at hi
  exact ⟨fun q hq => ⟨fun i => (key q hq i).1.1, fun i => (key q hq i).1.2⟩,
    fun q hq i => (key q hq i).2.1, fun q hq i => (key q hq i).2.2⟩

theorem isPiecewiseAffine_shellExtend (hT : IsTrack T) (hE : IsInner δ T E) (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 4) : IsPiecewiseAffine (shellExtend δ T E) := by
  refine IsPiecewiseAffine.cubeExtend ?_
  have hc : IsPiecewiseAffine (cubeClamp : (Fin 3 → ℝ) → Fin 3 → ℝ) :=
    IsPiecewiseAffine.pi fun i => (IsPiecewiseAffine.const (0 : ℝ)).max
      ((IsPiecewiseAffine.const (1 : ℝ)).min (IsPiecewiseAffine.id.apply i))
  refine IsPiecewiseAffine.if_le
    (((isPiecewiseAffine_shellMap δ).comp (hT.isPiecewiseAffine.comp
      ((isPiecewiseAffine_shellPoint δ).prodMk (isPiecewiseAffine_shellHeight δ)))).comp hc)
    (hE.isPiecewiseAffine.comp hc) (isPiecewiseAffine_cubeDepth.comp hc).continuous
    continuous_const fun q hq => ?_
  have h := shellTrack_of_le_depth hE h0 h1
    (fun i => ⟨cubeClamp_nonneg q i, cubeClamp_le_one q i⟩) hq.ge
  rwa [shellTrack, if_pos hq.le] at h

theorem shellExtend_shellExtend (hT' : IsTrack T') (hE : IsInner δ T E) (hE' : IsInner δ T' E')
    (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    (hinv : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 →
      ∀ s ∈ Icc (0 : ℝ) 1, T (T' (p, s)) = (p, s))
    (hEinv : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q → E (E' q) = q)
    (q : Fin 3 → ℝ) : shellExtend δ T E (shellExtend δ T' E' q) = q := by
  rw [shellExtend, shellExtend, cubeExtend_cubeExtend (isCubeMap_shellTrack hT' hE' h0 h1)]
  have key : ∀ r ∈ Icc (0 : Fin 3 → ℝ) 1,
      shellTrack δ T E (cubeClamp (shellTrack δ T' E' (cubeClamp r))) = r := fun r hr => by
    rw [cubeClamp_of_mem ((isCubeMap_shellTrack hT' hE' h0 h1).mapsTo hr), cubeClamp_of_mem hr]
    by_cases hd : cubeDepth r ≤ δ
    · obtain ⟨p, s, hp, hpd, hs, rfl⟩ := exists_eq_shellMap h0 h1 (fun j => ⟨hr.1 j, hr.2 j⟩) hd
      obtain ⟨hm, hs', -⟩ := hT'.mem p hp hpd s hs
      rw [shellTrack_shellMap h0 h1 hp hpd hs, ← Prod.mk.eta (p := T' (p, s)),
        shellTrack_shellMap h0 h1 (fun i => (hm i).1) (cubeDepth_eq_zero_of_track hT' hp hpd hs)
          hs', Prod.mk.eta, hinv p hp hpd s hs]
    · have hr' : ∀ j, r j ∈ Icc (0 : ℝ) 1 := fun j => ⟨hr.1 j, hr.2 j⟩
      have hd' := (not_le.1 hd).le
      rw [shellTrack_of_le_depth hE' h0 h1 hr' hd',
        shellTrack_of_le_depth hE h0 h1 (hE'.mem r hr' hd').1 (hE'.mem r hr' hd').2,
        hEinv r hr' hd']
  rw [cubeExtend, key _ (cubeClamp_mem q), sub_self, add_zero]

/-- A track and its inverse, with inverse inner maps, give a piecewise affine homeomorphism of
space. Where the upper end of the track is the identity, so it is outside the cube. -/
theorem exists_shellPush (hT : IsTrack T) (hT' : IsTrack T') (hE : IsInner δ T E)
    (hE' : IsInner δ T' E') (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    (h12 : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 →
      ∀ s ∈ Icc (0 : ℝ) 1, T (T' (p, s)) = (p, s) ∧ T' (T (p, s)) = (p, s))
    (hE12 : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q →
      E (E' q) = q ∧ E' (E q) = q) :
    ∃ h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine h ∧ IsPiecewiseAffine h.symm ∧
      IsCubeMap h ∧ IsCubeMap h.symm ∧
      (∀ q, (∀ i, q i ∈ Icc (0 : ℝ) 1) → δ ≤ cubeDepth q → h q = E q) ∧
      (∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 → ∀ s ∈ Icc (0 : ℝ) 1,
        h (shellMap δ (p, s)) = shellMap δ (T (p, s))) ∧
      ((∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 → T (p, 1) = (p, 1)) →
        ∀ q, (∃ i, q i ∉ Ioo (0 : ℝ) 1) → h q = q) := by
  have hA := isPiecewiseAffine_shellExtend hT hE h0 h1
  have hA' := isPiecewiseAffine_shellExtend hT' hE' h0 h1
  let h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    { toFun := shellExtend δ T E
      invFun := shellExtend δ T' E'
      left_inv := shellExtend_shellExtend hT hE' hE h0 h1
        (fun p hp hd s hs => (h12 p hp hd s hs).2) fun q hq hd => (hE12 q hq hd).2
      right_inv := shellExtend_shellExtend hT' hE hE' h0 h1
        (fun p hp hd s hs => (h12 p hp hd s hs).1) fun q hq hd => (hE12 q hq hd).1
      continuous_toFun := hA.continuous
      continuous_invFun := hA'.continuous }
  have cube : ∀ {S : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ},
      IsTrack S → IsInner δ S F → IsCubeMap (shellExtend δ S F) := fun {S F} hS hF => by
    have hm := isCubeMap_shellTrack hS hF h0 h1
    have e : ∀ q ∈ Icc (0 : Fin 3 → ℝ) 1, shellExtend δ S F q = shellTrack δ S F (cubeClamp q) :=
      fun q hq => cubeExtend_of_mem _ hq
    exact ⟨fun q hq => e q hq ▸ hm.mapsTo hq, fun q hq i hi => e q hq ▸ hm.face_zero q hq i hi,
      fun q hq i hi => e q hq ▸ hm.face_one q hq i hi⟩
  refine ⟨h, hA, hA', cube hT hE, cube hT' hE', fun q hq hd => ?_, fun p hp hd s hs => ?_,
    fun hone q hq => ?_⟩
  · have hqc : q ∈ Icc (0 : Fin 3 → ℝ) 1 := ⟨fun i => (hq i).1, fun i => (hq i).2⟩
    show shellExtend δ T E q = E q
    rw [shellExtend, cubeExtend_of_mem _ hqc, cubeClamp_of_mem hqc,
      shellTrack_of_le_depth hE h0 h1 hq hd]
  · have hc := shellPush_mem h0.le s
    have hqc : shellMap δ (p, s) ∈ Icc (0 : Fin 3 → ℝ) 1 :=
      ⟨fun i => hc.1.trans (shellCoord_mem hc.1 (hc.2.trans h1) (hp i)).1,
        fun i => (shellCoord_mem hc.1 (hc.2.trans h1) (hp i)).2.trans (sub_le_self _ hc.1)⟩
    show shellExtend δ T E _ = _
    rw [shellExtend, cubeExtend_of_mem _ hqc, cubeClamp_of_mem hqc,
      shellTrack_shellMap h0 h1 hp hd hs]
  · obtain ⟨i, hi⟩ := hq
    have hp : ∀ j, cubeClamp q j ∈ Icc (0 : ℝ) 1 :=
      fun j => ⟨cubeClamp_nonneg q j, cubeClamp_le_one q j⟩
    have hb : cubeDepth (cubeClamp q) = 0 :=
      (mem_cubeBoundary_iff.1 ⟨cubeClamp_mem q, i, by
        simp only [mem_Ioo, not_and_or, not_lt] at hi
        rcases hi with hi | hi
        · exact .inl (cubeClamp_apply_of_le_zero hi)
        · exact .inr (cubeClamp_apply_of_one_le hi)⟩).2
    have he : shellTrack δ T E (cubeClamp q) = cubeClamp q := by
      have := shellTrack_shellMap (T := T) (E := E) h0 h1 hp hb (s := 1) ⟨zero_le_one, le_rfl⟩
      rwa [hone _ hp hb, shellMap_one hp] at this
    show shellExtend δ T E q = q
    rw [shellExtend, cubeExtend, cubeClamp_of_mem (cubeClamp_mem q), he]
    abel

/-- A piecewise affine injective map of space which is the identity on a nonempty open set keeps
the sign of every determinant of a frame on which it is affine. -/
theorem det_pos_of_eqOn_open {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} (hf : IsPiecewiseAffine f)
    (hinj : Function.Injective f) {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hid : EqOn f id U) (q : Fin (n + 1) → Fin n → ℝ)
    (haff : ∀ w ∈ stdSimplex ℝ (Fin (n + 1)), f (∑ a, w a • q a) = ∑ a, w a • f (q a))
    (h : (Matrix.of fun a : Fin n => q a.succ - q 0).det ≠ 0) :
    0 < (Matrix.of fun a : Fin n => q a.succ - q 0).det *
      (Matrix.of fun a : Fin n => f (q a.succ) - f (q 0)).det := by
  classical
  let E : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := Fintype.linearCombination ℝ fun a : Fin n => q a.succ - q 0
  let E' : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    Fintype.linearCombination ℝ fun a : Fin n => f (q a.succ) - f (q 0)
  have hmat : ∀ r : Fin n → Fin n → ℝ,
      LinearMap.det (Fintype.linearCombination ℝ r) = (Matrix.of r).det := fun r => by
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose (Matrix.of r)]
    congr 1
    ext i j
    simp [LinearMap.toMatrix'_apply, Fintype.linearCombination_apply_single]
  have hE : LinearMap.det E ≠ 0 := by rw [hmat]; exact h
  let e := LinearMap.equivOfDetNeZero E hE
  let L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := E' ∘ₗ e.symm.toLinearMap
  let a : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ :=
    AffineMap.const ℝ _ (f (q 0)) + L.toAffineMap - AffineMap.const ℝ _ (L (q 0))
  -- the open simplex
  let V : Set (Fin n → ℝ) :=
    (fun x => e.symm (x - q 0)) ⁻¹' {c : Fin n → ℝ | (∀ i, 0 < c i) ∧ ∑ i, c i < 1}
  have hV : IsOpen V := by
    refine IsOpen.preimage ?_ ?_
    · exact e.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)
    · rw [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hVne : V.Nonempty := by
    refine ⟨q 0 + E fun _ => ((n : ℝ) + 1)⁻¹, ?_⟩
    simp only [V, mem_preimage, add_sub_cancel_left]
    rw [show E _ = e (fun _ => ((n : ℝ) + 1)⁻¹) from rfl, e.symm_apply_apply]
    exact ⟨fun _ => by positivity, by simp; rw [← div_eq_mul_inv, div_lt_one (by positivity)]; simp⟩
  have hfa : EqOn f a V := fun x hx => by
    obtain ⟨hc0, hc1⟩ := hx
    set c := e.symm (x - q 0)
    have hxc : x = ∑ i, (Fin.cons (1 - ∑ i, c i) c : Fin (n + 1) → ℝ) i • q i := by
      have h' : E c = x - q 0 := e.apply_symm_apply _
      rw [Fintype.linearCombination_apply] at h'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h'
      rw [sub_smul, one_smul, eq_add_of_sub_eq h'.symm]
      abel
    have hfc := haff (Fin.cons (1 - ∑ i, c i) c)
      ⟨fun i => by cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; linarith
        | succ j => simp only [Fin.cons_succ]; exact (hc0 j).le,
      by simp [Fin.sum_univ_succ]⟩
    rw [← hxc] at hfc
    rw [hfc]
    have hax : a x = f (q 0) + E' c := by
      show f (q 0) + L x - L (q 0) = _
      rw [add_sub_assoc, ← map_sub]
      rfl
    rw [hax, Fintype.linearCombination_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sub_smul, one_smul]
    abel
  have key := det_mul_det_pos hf hinj (a := AffineMap.id ℝ _) (b := a) hU hne hid hV hVne hfa
  have hlin : a.linear = L := by simp [a]
  rw [AffineMap.id_linear, LinearMap.det_id, one_mul, hlin] at key
  have hEL : E' = L ∘ₗ E := LinearMap.ext fun x => by
    show E' x = E' (e.symm (e x))
    rw [e.symm_apply_apply]
  rw [← hmat, ← hmat]
  show 0 < LinearMap.det E * LinearMap.det E'
  rw [hEL, LinearMap.det_comp, mul_left_comm]
  exact mul_pos key (mul_self_pos.2 hE)

end DefectTQFT

end
