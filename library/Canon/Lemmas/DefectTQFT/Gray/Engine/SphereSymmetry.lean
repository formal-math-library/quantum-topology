/-
Symmetries of the decorated boundary of the cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.SphereIsotopy
import Canon.Lemmas.DefectTQFT.Gray.Engine.StripIsotopy

/-!
# Symmetries of the boundary of the cube

Two identifications of a decorated sphere with the boundary of the cube that keep faces and, on
the four faces with markers, the lines of the first coordinate differ by a symmetry: an
invertible piecewise affine map of the boundary with these properties. On each marked face it
is the map of a symmetry of the strip diagram there.

## Main definitions and results

* `DefectTQFT.IsSphereSymmetry`, `DefectTQFT.facePoint`.
* `DefectTQFT.IsSphereSymmetry.exists_stripSymmetry`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- Inverse maps of the boundary of the cube that keep every face and on the four marked faces
carry the lines of the first coordinate to such lines. -/
structure IsSphereSymmetry (e e' : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  facetPair : ∀ π : Fin 3 × Bool, FacetPair π e e'
  lines : ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2), ∀ q' ∈ cubeFacet (k.1.succ, k.2),
    (∀ j, j ≠ 0 → q' j = q j) → ∀ j, j ≠ 0 → e q' j = e q j

/-- The point of a marked face with the height `x` at the level `s`. -/
def facePoint (k : Fin 2 × Bool) (x s : ℝ) : Fin 3 → ℝ :=
  fun j => if j = 0 then x else if j = levelCoord k then s else if k.2 then 1 else 0

theorem levelCoord_ne_zero (k : Fin 2 × Bool) : levelCoord k ≠ 0 := Fin.succ_ne_zero _

theorem facePoint_zero (k : Fin 2 × Bool) (x s : ℝ) : facePoint k x s 0 = x := if_pos rfl

theorem facePoint_level (k : Fin 2 × Bool) (x s : ℝ) : facePoint k x s (levelCoord k) = s := by
  simp [facePoint, levelCoord_ne_zero]

/-- Points of a marked face are given by height and level. -/
theorem facePoint_self {k : Fin 2 × Bool} {q : Fin 3 → ℝ} (hq : q ∈ cubeFacet (k.1.succ, k.2)) :
    facePoint k (q 0) (q (levelCoord k)) = q := by
  have h := hq.2
  obtain ⟨i, c⟩ := k
  funext j
  fin_cases i <;> fin_cases j <;> simp_all [facePoint, levelCoord]

/-- Heights and levels in the unit interval give points of the face. -/
theorem facePoint_mem {k : Fin 2 × Bool} {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : facePoint k x s ∈ cubeFacet (k.1.succ, k.2) := by
  obtain ⟨i, c⟩ := k
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · simp only [facePoint, Pi.zero_apply]
    split_ifs <;> first | exact hx.1 | exact hs.1 | norm_num
  · simp only [facePoint, Pi.one_apply]
    split_ifs <;> first | exact hx.2 | exact hs.2 | norm_num
  · fin_cases i <;> simp [facePoint, levelCoord]

/-- The nearest point of the unit interval. -/
theorem clamp_mem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- An injective continuous map of the unit interval that fixes both ends, continued by the
identity, increases. -/
theorem strictMono_clamp_extend {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    StrictMono fun x => f (max 0 (min 1 x)) + (x - max 0 (min 1 x)) := by
  have hm : StrictMonoOn f (Icc 0 1) :=
    hf.strictMonoOn_of_injOn_Icc zero_le_one (h0.le.trans (zero_le_one.trans h1.ge)) hi
  intro x y hxy
  have hx := clamp_mem x
  have hy := clamp_mem y
  have hxc : max 0 (min 1 x) ≤ max 0 (min 1 y) := max_le_max le_rfl (min_le_min le_rfl hxy.le)
  rcases eq_or_lt_of_le hxc with h | h
  · simp only [h]
    linarith
  · have h2 := hm hx hy h
    have h3 : x - max 0 (min 1 x) ≤ y - max 0 (min 1 y) := by
      rcases le_total x 0 with a | a <;> rcases le_total y 0 with b | b <;>
        rcases le_total x 1 with c | c <;> rcases le_total y 1 with d | d <;>
        simp [a, b, c, d] <;> linarith
    simp only
    linarith

variable {L : Fin 4 → Type u} {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- On a marked face a symmetry that keeps a function is a symmetry of its diagram there, the
height and the level being continued by the identity. -/
theorem IsSphereSymmetry.exists_stripSymmetry (h : IsSphereSymmetry e e') (k : Fin 2 × Bool)
    {lab : (Fin 3 → ℝ) → Σ i, L i}
    (hkeep : ∀ q ∈ cubeFacet (k.1.succ, k.2), lab (e q) = lab q)
    (hside : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      lab (facePoint k x t) = lab (facePoint k (max 0 (min 1 x)) t)) :
    ∃ (a : ℝ × ℝ → ℝ) (b : ℝ → ℝ), IsStripSymmetry (fun x t => lab (facePoint k x t)) a b ∧
      ∀ q ∈ cubeFacet (k.1.succ, k.2),
        e q 0 = a (q 0, q (levelCoord k)) ∧ e q (levelCoord k) = b (q (levelCoord k)) := by
  classical
  set π : Fin 3 × Bool := (k.1.succ, k.2)
  have hP := h.facetPair π
  set cl : ℝ → ℝ := fun x => max 0 (min 1 x) with hcl
  have hclm : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := clamp_mem
  have hclid : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → cl x = x := fun hx => by
    simp [hcl, hx.1, hx.2]
  set a : ℝ × ℝ → ℝ := fun z => e (facePoint k (cl z.1) (cl z.2)) 0 + (z.1 - cl z.1) with ha
  set b : ℝ → ℝ := fun t => e (facePoint k 0 (cl t)) (levelCoord k) + (t - cl t) with hb
  have into : ∀ {x t : ℝ}, x ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      e (facePoint k x t) ∈ cubeFacet π := fun hx ht =>
    hP.map_mem π ⟨facePoint_mem hx ht, facePoint_mem hx ht⟩
  have edge : ∀ {q : Fin 3 → ℝ}, q ∈ cubeFacet π → ∀ (j : Fin 3) (v : ℝ), (v = 0 ∨ v = 1) →
      q j = v → e q j = v := fun {q} hq j v hv hqj => by
    rcases hv with rfl | rfl
    · exact (hP.map_mem (j, false) ⟨hq, hq.1, hqj⟩).2
    · exact (hP.map_mem (j, true) ⟨hq, hq.1, hqj⟩).2
  -- the level does not depend on the height
  have level : ∀ {x t : ℝ}, x ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      e (facePoint k x t) (levelCoord k) = e (facePoint k 0 t) (levelCoord k) := fun {x t} hx ht =>
    h.lines k _ (facePoint_mem (left_mem_Icc.2 zero_le_one) ht) _ (facePoint_mem hx ht)
      (fun j hj => by simp [facePoint, hj]) _ (levelCoord_ne_zero k)
  have point : ∀ {x t : ℝ}, x ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      e (facePoint k x t) = facePoint k (a (x, t)) (b t) := fun {x t} hx ht => by
    simp only [ha, hb, hclid hx, hclid ht, sub_self, add_zero, ← level hx ht]
    exact (facePoint_self (into hx ht)).symm
  have inj : InjOn e (cubeFacet π) := fun p hp q hq hpq => by
    rw [← hP.inv_map p hp, hpq, hP.inv_map q hq]
  -- the level
  have pa_cl : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ},
      IsPiecewiseAffine f → IsPiecewiseAffine fun z => cl (f z) := fun hf =>
    (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min hf)
  have pa_coord : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} (j : Fin 3),
      IsPiecewiseAffine f → IsPiecewiseAffine g →
      IsPiecewiseAffine fun z => e (facePoint k (cl (f z)) (cl (g z))) j := by
    intro E _ _ f g j hf hg
    have hp : IsPiecewiseAffine fun z => facePoint k (cl (f z)) (cl (g z)) :=
      IsPiecewiseAffine.pi fun j => by
        simp only [facePoint]
        split_ifs
        exacts [pa_cl hf, pa_cl hg, IsPiecewiseAffine.const _, IsPiecewiseAffine.const _]
    obtain ⟨A, hA⟩ := (hP.pa_map.comp (hp.piecewiseAffineOn univ)
      fun z _ => facePoint_mem (hclm _) (hclm _)).exists_finset
    have hc := (hP.pa_map.comp (hp.piecewiseAffineOn univ)
      fun z _ => facePoint_mem (hclm _) (hclm _)).continuousOn
    exact (⟨continuousOn_univ.1 hc, A, fun z => hA z trivial⟩ :
      IsPiecewiseAffine fun z => e (facePoint k (cl (f z)) (cl (g z)))).apply j
  have pa_a : IsPiecewiseAffine a :=
    (pa_coord 0 IsPiecewiseAffine.fst IsPiecewiseAffine.snd).add
      (IsPiecewiseAffine.fst.sub (pa_cl IsPiecewiseAffine.fst))
  have pa_b : IsPiecewiseAffine b := by
    have := (pa_coord (levelCoord k) (IsPiecewiseAffine.const (E := ℝ) 0)
      IsPiecewiseAffine.id).add (IsPiecewiseAffine.id.sub (pa_cl IsPiecewiseAffine.id))
    simpa [hclid (left_mem_Icc.2 zero_le_one)] using this
  have ma : ∀ t, StrictMono fun x => a (x, t) := fun t => by
    have ht := hclm t
    refine strictMono_clamp_extend (f := fun x => e (facePoint k x (cl t)) 0) ?_ ?_
      (edge (facePoint_mem (left_mem_Icc.2 zero_le_one) ht) 0 0 (.inl rfl) (facePoint_zero ..))
      (edge (facePoint_mem (right_mem_Icc.2 zero_le_one) ht) 0 1 (.inr rfl) (facePoint_zero ..))
    · refine (continuous_apply (0 : Fin 3)).comp_continuousOn
        (hP.pa_map.continuousOn.comp ?_ fun x hx => facePoint_mem hx ht)
      exact (continuous_pi fun j => by
        simp only [facePoint]
        split_ifs <;> fun_prop).continuousOn
    · intro x hx y hy hxy
      have : e (facePoint k x (cl t)) = e (facePoint k y (cl t)) := by
        simp only at hxy
        rw [← facePoint_self (into hx ht), ← facePoint_self (into hy ht), hxy, level hx ht,
          level hy ht]
      simpa [facePoint_zero] using congrFun (inj (facePoint_mem hx ht) (facePoint_mem hy ht) this) 0
  have a0 : ∀ x t, x ≤ 0 ∨ 1 ≤ x → a (x, t) = x := fun x t hx => by
    simp only [ha]
    rcases hx with hx | hx
    · rw [show cl x = 0 from max_eq_left ((min_le_right _ _).trans hx),
        edge (facePoint_mem (left_mem_Icc.2 zero_le_one) (hclm t)) 0 0 (.inl rfl)
        (facePoint_zero ..), zero_add, sub_zero]
    · rw [show cl x = 1 from by simp [hcl, hx],
        edge (facePoint_mem (right_mem_Icc.2 zero_le_one) (hclm t)) 0 1 (.inr rfl)
        (facePoint_zero ..), add_sub_cancel]
  have b0 : ∀ t, t ≤ 0 ∨ 1 ≤ t → b t = t := fun t ht => by
    simp only [hb]
    rcases ht with ht | ht
    · simp [hcl, ht, edge (facePoint_mem (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one))
        _ 0 (.inl rfl) (facePoint_level ..)]
    · simp [hcl, ht, edge (facePoint_mem (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one))
        _ 1 (.inr rfl) (facePoint_level ..)]
  have mb : StrictMono b := by
    refine strictMono_clamp_extend (f := fun t => e (facePoint k 0 t) (levelCoord k)) ?_ ?_
      (edge (facePoint_mem (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)) _ 0 (.inl rfl)
        (facePoint_level ..))
      (edge (facePoint_mem (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)) _ 1
        (.inr rfl) (facePoint_level ..))
    · refine (continuous_apply (levelCoord k)).comp_continuousOn
        (hP.pa_map.continuousOn.comp ?_ fun x hx => facePoint_mem (left_mem_Icc.2 zero_le_one) hx)
      exact (continuous_pi fun j => by
        simp only [facePoint]
        split_ifs <;> fun_prop).continuousOn
    · intro t ht u hu htu
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have : e (facePoint k 0 t) = e (facePoint k 0 u) := by
        simp only at htu
        rw [← facePoint_self (into h0 ht), ← facePoint_self (into h0 hu), htu,
          edge (facePoint_mem h0 ht) 0 0 (.inl rfl) (facePoint_zero ..),
          edge (facePoint_mem h0 hu) 0 0 (.inl rfl) (facePoint_zero ..)]
      simpa [facePoint_level] using
        congrFun (inj (facePoint_mem h0 ht) (facePoint_mem h0 hu) this) (levelCoord k)
  refine ⟨a, b, ⟨pa_a, pa_b, ma, mb, a0, fun x t => ?_, b0, fun x t ht => ?_⟩, fun q hq => ?_⟩
  · simp only [ha]
    rw [show cl (cl t) = cl t from hclid (hclm t)]
  · have hbt : b t ∈ Icc (0 : ℝ) 1 :=
      ⟨(b0 0 (.inl le_rfl)).symm.le.trans (mb.monotone ht.1),
        (mb.monotone ht.2).trans (b0 1 (.inr le_rfl)).le⟩
    show lab (facePoint k (a (x, t)) (b t)) = lab (facePoint k x t)
    rw [hside _ _ hbt, hside x t ht]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hax : a (x, t) ∈ Icc (0 : ℝ) 1 :=
        ⟨(a0 0 t (.inl le_rfl)).symm.le.trans ((ma t).monotone hx.1),
          ((ma t).monotone hx.2).trans (a0 1 t (.inr le_rfl)).le⟩
      rw [show max 0 (min 1 x) = x from hclid hx, show max 0 (min 1 (a (x, t))) = a (x, t) from
        hclid hax, ← point hx ht]
      exact hkeep _ (facePoint_mem hx ht)
    · have hx' : x ≤ 0 ∨ 1 ≤ x := by
        rcases le_total x 0 with h | h
        · exact .inl h
        · exact .inr (le_of_lt (not_le.1 fun h' => hx ⟨h, h'⟩))
      rw [a0 x t hx']
      have hc : a (cl x, t) = cl x := a0 _ t (by
        rcases hx' with h | h <;> simp [hcl, h])
      rw [← hkeep _ (facePoint_mem (hclm x) ht), point (hclm x) ht, hc]
  · have hx : q 0 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1 0, hq.1.2 0⟩
    have ht : q (levelCoord k) ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1 _, hq.1.2 _⟩
    have := point hx ht
    rw [facePoint_self hq] at this
    rw [this, facePoint_zero, facePoint_level]
    exact ⟨rfl, rfl⟩

end DefectTQFT
