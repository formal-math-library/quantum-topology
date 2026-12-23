import Canon.Geometry.Manifold.Bordism.FramedTwo
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Composites of framed curves

* `Bordism.OrthoFramedCurves.continuous_frameAt`: the frames along a circle, a periodic function.
* `Bordism.OrthoFramedCurves.isGluing_of_unitInterval`: composites whose pieces run inside `[0, 1]`.
* `Bordism.OrthoFramedCurves.IsPiece.exists_loop`: a circle runs once around a circle.
* `Bordism.OrthoFramedCurves.IsGluing.of_homeo`: curves homeomorphic to a composite are a composite.
-/

open unitInterval

noncomputable section

namespace Bordism

/-- The reflection of the last coordinate is an involution. -/
theorem reflectLast_mul_reflectLast : reflectLast * reflectLast = 1 := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

namespace OrthoFramedCurves

section
variable {m : Type} [Fintype m] [DecidableEq m] (C : OrthoFramedCurves m)

/-- The frames of a circle depend continuously on its parameter. -/
theorem continuous_frameAt (j : C.loops) : Continuous (C.frameAt (.inr j)) := by
  have h := ContinuousOn.comp_fract'' (f := Set.IccExtend zero_le_one (C.loopFrame j))
    (C.loopFrame j).continuous.Icc_extend'.continuousOn (by simpa using C.loopFrame_closed j)
  refine h.congr fun x => ?_
  simp [frameAt, Set.IccExtend_of_mem, Int.fract_nonneg, (Int.fract_lt_one x).le]

/-- On `[0, 1]` the frames are those of the component. -/
theorem frameAt_coe (k : C.arcs.ι ⊕ C.loops) (s : I) :
    C.frameAt k s = Sum.elim C.arcs.frame C.loopFrame k s := by
  rcases k with i | j
  · exact congrArg (C.arcs.frame i) (Set.projIcc_val zero_le_one s)
  · obtain h | h := lt_or_eq_of_le (le_one s)
    · exact congrArg (C.loopFrame j) (Subtype.ext (Int.fract_eq_self.2 ⟨nonneg s, h⟩))
    · obtain rfl : s = 1 := Subtype.ext h
      refine Eq.trans (congrArg (C.loopFrame j) (Subtype.ext ?_)) (C.loopFrame_closed j)
      simp

/-- Parameters in `[0, 1]` name one point of a circle if they are equal or its two ends. -/
theorem samePoint_inr_coe_iff (j : C.loops) (s t : I) :
    C.SamePoint (.inr j) s t ↔ s = t ∨ s ∈ ({0, 1} : Set I) ∧ t ∈ ({0, 1} : Set I) := by
  have h0 (s : I) : Int.fract (s : ℝ) = 0 ↔ s ∈ ({0, 1} : Set I) := by
    obtain h | h := lt_or_eq_of_le (le_one s)
    · rw [Int.fract_eq_self.2 ⟨nonneg s, h⟩]
      exact ⟨fun h => Or.inl (Subtype.ext h), fun h' => by
        rcases h' with rfl | rfl
        · rfl
        · exact (lt_irrefl _ h).elim⟩
    · obtain rfl : s = 1 := Subtype.ext h
      simp
  change Int.fract (s : ℝ) = Int.fract (t : ℝ) ↔ _
  constructor
  · intro h
    obtain hs | hs := lt_or_eq_of_le (le_one s)
    · obtain ht | ht := lt_or_eq_of_le (le_one t)
      · rw [Int.fract_eq_self.2 ⟨nonneg s, hs⟩, Int.fract_eq_self.2 ⟨nonneg t, ht⟩] at h
        exact Or.inl (Subtype.ext h)
      · rw [ht, Int.fract_one] at h
        exact Or.inr ⟨(h0 s).1 h, Or.inr (Subtype.ext ht)⟩
    · rw [hs, Int.fract_one] at h
      exact Or.inr ⟨Or.inr (Subtype.ext hs), (h0 t).1 h.symm⟩
  · rintro (rfl | ⟨hs, ht⟩)
    · rfl
    · rw [(h0 s).2 hs, (h0 t).2 ht]

end

/-- A path in `[0, 1]` as a path of real numbers. -/
def realPath (p : C(I, I)) : C(I, ℝ) := ⟨fun t => p t, by fun_prop⟩

/-- Two numbers of `[0, 1]` name one point of a component: they are equal, or both are ends of a
circle. -/
def SameUnitPoint (C : OrthoFramedCurves (Fin 2)) : C.arcs.ι ⊕ C.loops → I → I → Prop
  | .inl _, s, s' => s = s'
  | .inr _, s, s' => s = s' ∨ (s ∈ ({0, 1} : Set I) ∧ s' ∈ ({0, 1} : Set I))

theorem samePoint_coe_iff (C : OrthoFramedCurves (Fin 2)) (k : C.arcs.ι ⊕ C.loops) (s t : I) :
    C.SamePoint k s t ↔ C.SameUnitPoint k s t := by
  rcases k with i | j
  · exact Subtype.ext_iff.symm
  · exact C.samePoint_inr_coe_iff j s t

namespace IsPiece

variable {A C : OrthoFramedCurves (Fin 2)} {i : A.arcs.ι ⊕ A.loops} {k : C.arcs.ι ⊕ C.loops}
  {p : C(I, ℝ)} (h : IsPiece A C i k p)

include h

theorem isParameter (t : I) : C.IsParameter k (p t) := h.1 t

theorem samePoint_iff (s t : I) : C.SamePoint k (p s) (p t) ↔ A.SamePoint i s t := h.2.1 s t

theorem frameAt_eq (t : I) :
    C.frameAt k (p t) = if p 0 < p 1 then A.frameAt i t else A.frameAt i t * reflectLast := h.2.2 t

end IsPiece

/-- A circle with its own parameter is a piece of every circle with the same frames. -/
theorem isPiece_loop {A C : OrthoFramedCurves (Fin 2)} {j : A.loops} {k : C.loops}
    (h : C.loopFrame k = A.loopFrame j) :
    IsPiece A C (.inr j) (.inr k) (realPath (ContinuousMap.id I)) := by
  refine ⟨fun _ => trivial, fun _ _ => Iff.rfl, fun t => ?_⟩
  refine Eq.trans ?_ (if_pos (show ((0 : I) : ℝ) < ((1 : I) : ℝ) by simp)).symm
  exact congrArg (fun f : C(I, Matrix.orthogonalGroup (Fin 2) ℝ) =>
    f ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) h

/-- Pieces that run inside `[0, 1]` and keep the circles with their parameters make `C` a
composite. -/
theorem isGluing_of_unitInterval {A B C : OrthoFramedCurves (Fin 2)}
    {φ : A.arcs.targetPoints.Iso B.arcs.sourcePoints}
    (a₁ : A.arcs.ι → C.arcs.ι ⊕ C.loops) (p₁ : A.arcs.ι → C(I, I))
    (a₂ : B.arcs.ι → C.arcs.ι ⊕ C.loops) (p₂ : B.arcs.ι → C(I, I))
    (l₁ : A.loops → C.loops) (l₂ : B.loops → C.loops)
    (f₁ : ∀ i t, Sum.elim C.arcs.frame C.loopFrame (a₁ i) (p₁ i t) =
      if p₁ i 0 < p₁ i 1 then A.arcs.frame i t else A.arcs.frame i t * reflectLast)
    (f₂ : ∀ i t, Sum.elim C.arcs.frame C.loopFrame (a₂ i) (p₂ i t) =
      if p₂ i 0 < p₂ i 1 then B.arcs.frame i t else B.arcs.frame i t * reflectLast)
    (g₁ : ∀ j, C.loopFrame (l₁ j) = A.loopFrame j) (g₂ : ∀ j, C.loopFrame (l₂ j) = B.loopFrame j)
    (i₁ : Function.Injective l₁) (i₂ : Function.Injective l₂) (hl : ∀ j j', l₁ j ≠ l₂ j')
    (h₁ : ∀ i, ∀ k ∈ Set.range l₁ ∪ Set.range l₂, a₁ i ≠ .inr k)
    (h₂ : ∀ i, ∀ k ∈ Set.range l₁ ∪ Set.range l₂, a₂ i ≠ .inr k)
    (hcov : ∀ k s, (∃ i t, a₁ i = k ∧ p₁ i t = s) ∨ (∃ i t, a₂ i = k ∧ p₂ i t = s) ∨
      (∃ j, k = .inr (l₁ j)) ∨ ∃ j, k = .inr (l₂ j))
    (e₁ : ∀ i i' t t', a₁ i = a₁ i' → C.SameUnitPoint (a₁ i) (p₁ i t) (p₁ i' t') → i = i' ∧ t = t')
    (e₂ : ∀ i i' t t', a₂ i = a₂ i' → C.SameUnitPoint (a₂ i) (p₂ i t) (p₂ i' t') → i = i' ∧ t = t')
    (hm : ∀ i i' t t', a₁ i = a₂ i' → C.SameUnitPoint (a₁ i) (p₁ i t) (p₂ i' t') →
      ∃ x : A.arcs.targetPoints.carrier, x.1.1 = i ∧ t = (if x.1.2 then 1 else 0) ∧
        (φ.equiv x).1.1 = i' ∧ t' = (if (φ.equiv x).1.2 then 1 else 0))
    (hx : ∀ x : A.arcs.targetPoints.carrier, a₁ x.1.1 = a₂ (φ.equiv x).1.1 ∧
      C.SameUnitPoint (a₁ x.1.1) (p₁ x.1.1 (if x.1.2 then 1 else 0))
        (p₂ (φ.equiv x).1.1 (if (φ.equiv x).1.2 then 1 else 0)))
    (k₁ : ∀ i b, A.arcs.kind i b ≠ .outgoing → ∃ k b', a₁ i = .inl k ∧
      p₁ i (if b then 1 else 0) = (if b' then 1 else 0) ∧ C.arcs.kind k b' = A.arcs.kind i b)
    (k₂ : ∀ i b, B.arcs.kind i b ≠ .incoming → ∃ k b', a₂ i = .inl k ∧
      p₂ i (if b then 1 else 0) = (if b' then 1 else 0) ∧ C.arcs.kind k b' = B.arcs.kind i b)
    (hb : ∀ k (b : Bool), (∃ i b', A.arcs.kind i b' ≠ .outgoing ∧ a₁ i = .inl k ∧
      p₁ i (if b' then 1 else 0) = (if b then 1 else 0)) ∨
      ∃ i b', B.arcs.kind i b' ≠ .incoming ∧ a₂ i = .inl k ∧
        p₂ i (if b' then 1 else 0) = (if b then 1 else 0)) :
    IsGluing A B φ C := by
  have hend {s : I} {b : Bool} (h : s = if b then 1 else 0) : (s : ℝ) = if b then 1 else 0 := by
    rw [h]; cases b <;> simp
  have hpiece {D : OrthoFramedCurves (Fin 2)} {i : D.arcs.ι} {k : C.arcs.ι ⊕ C.loops} {p : C(I, I)}
      (hf : ∀ t, Sum.elim C.arcs.frame C.loopFrame k (p t) =
        if p 0 < p 1 then D.arcs.frame i t else D.arcs.frame i t * reflectLast)
      (hi : ∀ s t, C.SameUnitPoint k (p s) (p t) → s = t) :
      IsPiece D C (.inl i) k (realPath p) := by
    refine ⟨fun t => ?_, fun s t => ⟨fun h => congrArg Subtype.val
      (hi s t ((C.samePoint_coe_iff k _ _).1 h)), fun h => ?_⟩, fun t => ?_⟩
    · rcases k with k | k
      exacts [(p t).2, trivial]
    · obtain rfl : s = t := Subtype.ext h
      rcases k with k | k <;> rfl
    · refine (C.frameAt_coe k (p t)).trans ((hf t).trans ?_)
      rw [D.frameAt_coe]
      rfl
  refine ⟨Sum.elim a₁ fun j => .inr (l₁ j), Sum.elim (fun i => realPath (p₁ i))
    fun _ => realPath (ContinuousMap.id I), Sum.elim a₂ fun j => .inr (l₂ j),
    Sum.elim (fun i => realPath (p₂ i)) fun _ => realPath (ContinuousMap.id I), ?_, ?_, ?_, ?_, ?_,
    ?_, fun i b h => ?_, fun i b h => ?_, fun k b => ?_⟩
  · rintro (i | j)
    exacts [hpiece (f₁ i) fun s t h => (e₁ i i s t rfl h).2, isPiece_loop (g₁ j)]
  · rintro (i | j)
    exacts [hpiece (f₂ i) fun s t h => (e₂ i i s t rfl h).2, isPiece_loop (g₂ j)]
  · rintro (k | k) x hx
    · obtain ⟨i, t, h, ht⟩ | ⟨i, t, h, ht⟩ | ⟨j, h⟩ | ⟨j, h⟩ := hcov (.inl k) ⟨x, hx⟩
      · exact Or.inl ⟨.inl i, t, h, congrArg Subtype.val ht⟩
      · exact Or.inr ⟨.inl i, t, h, congrArg Subtype.val ht⟩
      · cases h
      · cases h
    · have hs : Int.fract x ∈ I := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      have hf {y : ℝ} (h : y = Int.fract x) : C.SamePoint (.inr k) y x :=
        (congrArg Int.fract h).trans (Int.fract_fract x)
      obtain ⟨i, t, h, ht⟩ | ⟨i, t, h, ht⟩ | ⟨j, h⟩ | ⟨j, h⟩ := hcov (.inr k) ⟨Int.fract x, hs⟩
      · exact Or.inl ⟨.inl i, t, h, hf (congrArg Subtype.val ht)⟩
      · exact Or.inr ⟨.inl i, t, h, hf (congrArg Subtype.val ht)⟩
      · exact Or.inl ⟨.inr j, ⟨_, hs⟩, h.symm, hf rfl⟩
      · exact Or.inr ⟨.inr j, ⟨_, hs⟩, h.symm, hf rfl⟩
  · rintro (i | j) (i' | j') s t h hst
    · exact congrArg Sum.inl (e₁ i i' s t h ((C.samePoint_coe_iff _ _ _).1 hst)).1
    · exact (h₁ i _ (Or.inl ⟨j', rfl⟩) h).elim
    · exact (h₁ i' _ (Or.inl ⟨j, rfl⟩) h.symm).elim
    · exact congrArg Sum.inr (i₁ (Sum.inr_injective h))
  · rintro (i | j) (i' | j') s t h hst
    · exact congrArg Sum.inl (e₂ i i' s t h ((C.samePoint_coe_iff _ _ _).1 hst)).1
    · exact (h₂ i _ (Or.inr ⟨j', rfl⟩) h).elim
    · exact (h₂ i' _ (Or.inr ⟨j, rfl⟩) h.symm).elim
    · exact congrArg Sum.inr (i₂ (Sum.inr_injective h))
  · intro i i' s t
    constructor
    · rintro ⟨h, hst⟩
      rcases i with i | j <;> rcases i' with i' | j'
      · obtain ⟨x, hi, hs, hi', ht⟩ := hm i i' s t h ((C.samePoint_coe_iff _ _ _).1 hst)
        exact ⟨x, congrArg Sum.inl hi.symm, hs, congrArg Sum.inl hi'.symm, ht⟩
      · exact (h₁ i _ (Or.inr ⟨j', rfl⟩) h).elim
      · exact (h₂ i' _ (Or.inl ⟨j, rfl⟩) h.symm).elim
      · exact (hl j j' (Sum.inr_injective h)).elim
    · rintro ⟨x, rfl, rfl, rfl, rfl⟩
      exact ⟨(hx x).1, (C.samePoint_coe_iff _ _ _).2 (hx x).2⟩
  · obtain ⟨k, b', hk, hp, hkind⟩ := k₁ i b h
    exact ⟨k, b', hk, hend hp, hkind⟩
  · obtain ⟨k, b', hk, hp, hkind⟩ := k₂ i b h
    exact ⟨k, b', hk, hend hp, hkind⟩
  · obtain ⟨i, b', h, hk, hp⟩ | ⟨i, b', h, hk, hp⟩ := hb k b
    exacts [Or.inl ⟨i, b', h, hk, hend hp⟩, Or.inr ⟨i, b', h, hk, hend hp⟩]

/-- The path along an interval or once around a circle does not come back. -/
theorem IsPiece.ne {A C : OrthoFramedCurves (Fin 2)} {i : A.arcs.ι ⊕ A.loops}
    {k : C.arcs.ι ⊕ C.loops} {p : C(I, ℝ)} (h : IsPiece A C i k p) : p 0 ≠ p 1 := by
  have hrefl (x : ℝ) : C.SamePoint k x x := by rcases k with k | k <;> rfl
  have hsame {s t : I} (hst : p s = p t) : A.SamePoint i s t :=
    (h.samePoint_iff s t).1 (hst ▸ hrefl _)
  intro h01
  rcases i with i | j
  · exact zero_ne_one (α := ℝ) (hsame h01)
  have hinj {s t : I} (hs : s < 1) (ht : t < 1) (hst : p s = p t) : s = t := by
    have h' : Int.fract (s : ℝ) = Int.fract (t : ℝ) := hsame hst
    rw [Int.fract_eq_self.2 ⟨nonneg s, hs⟩, Int.fract_eq_self.2 ⟨nonneg t, ht⟩] at h'
    exact Subtype.ext h'
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : (0 : I) < m := Subtype.coe_lt_coe.1 (by norm_num [m])
  have hm1 : m < 1 := Subtype.coe_lt_coe.1 (by norm_num [m])
  have hne : p 0 ≠ p m := fun e => hm0.ne (hinj (zero_lt_one' I) hm1 e)
  -- the value halfway is taken on both sides of the middle
  have hmem : (p 0 + p m) / 2 ∈ Set.uIcc (p 0) (p m) := by
    rw [Set.mem_uIcc]
    obtain h' | h' := le_total (p 0) (p m)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hs'⟩ := intermediate_value_uIcc p.continuous.continuousOn hmem
  obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc (a := 1) (b := m) p.continuous.continuousOn
    (h01 ▸ hmem)
  rw [← h01] at ht'
  rw [Set.uIcc_of_le hm0.le] at hs
  rw [Set.uIcc_of_ge hm1.le] at ht
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hne (by rw [e, ← h01] at ht'; linarith)
  have hst := hinj (hs.2.trans_lt hm1) ht1 (hs'.trans ht'.symm)
  obtain rfl : s = m := le_antisymm hs.2 (hst ▸ ht.1)
  exact hne (by linarith)

/-- An interval does not run around a whole circle. -/
theorem IsPiece.abs_sub_lt_one {A C : OrthoFramedCurves (Fin 2)} {i : A.arcs.ι} {j : C.loops}
    {p : C(I, ℝ)} (h : IsPiece A C (.inl i) (.inr j) p) : |p 1 - p 0| < 1 := by
  by_contra! h1
  have hint {x : ℝ} (hx : x ∈ Set.uIcc (p 0) (p 1)) (hx' : Int.fract x = Int.fract (p 0)) :
      x = p 0 := by
    obtain ⟨s, -, rfl⟩ := intermediate_value_uIcc p.continuous.continuousOn hx
    have hs : (s : ℝ) = ((0 : I) : ℝ) := (h.samePoint_iff s 0).1 hx'
    rw [Subtype.ext hs]
  obtain h1 | h1 := le_abs.1 h1
  · have h2 := hint (x := p 0 + 1) (Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩))
      (by exact_mod_cast Int.fract_add_intCast (p 0) 1)
    linarith
  · have h2 := hint (x := p 0 - 1) (Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
      (by exact_mod_cast Int.fract_sub_intCast (p 0) 1)
    linarith

/-- A circle goes to a circle and runs once around it. -/
theorem IsPiece.exists_loop {A C : OrthoFramedCurves (Fin 2)} {j : A.loops}
    {k : C.arcs.ι ⊕ C.loops} {p : C(I, ℝ)} (h : IsPiece A C (.inr j) k p) :
    ∃ j', k = .inr j' ∧ ∀ x, ∃ t, Int.fract (p t) = Int.fract x := by
  have h01 : C.SamePoint k (p 0) (p 1) :=
    (h.samePoint_iff 0 1).2 (show Int.fract _ = Int.fract _ by simp)
  obtain k | j' := k
  · exact (h.ne h01).elim
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 (show Int.fract (p 0) = Int.fract (p 1) from h01)
  have hn0 : n ≠ 0 := fun h0 => h.ne (by rw [h0, Int.cast_zero] at hn; linarith)
  refine ⟨j', rfl, fun x => ?_⟩
  -- a number between the two values that differs from `x` by an integer
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x + m ∈ Set.uIcc (p 0) (p 1) := by
    obtain h0 | h0 := hn0.lt_or_gt
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      refine ⟨-⌊x - p 0⌋, Set.mem_uIcc.2 (Or.inl ?_)⟩
      push_cast
      constructor <;> linarith [Int.floor_le (x - p 0), Int.lt_floor_add_one (x - p 0)]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      refine ⟨-⌊x - p 1⌋, Set.mem_uIcc.2 (Or.inr ?_)⟩
      push_cast
      constructor <;> linarith [Int.floor_le (x - p 1), Int.lt_floor_add_one (x - p 1)]
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc p.continuous.continuousOn hm
  exact ⟨t, by rw [ht, Int.fract_add_intCast]⟩

/-! ### Change of parameters -/

/-- The extension of a path to the real line by `r (x + 1) = r x + (r 1 - r 0)`. -/
def extend (r : C(I, ℝ)) (x : ℝ) : ℝ :=
  r ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ + ⌊x⌋ * (r 1 - r 0)

theorem extend_coe (r : C(I, ℝ)) (s : I) : extend r s = r s := by
  obtain h | h := lt_or_eq_of_le (le_one s)
  · have h' := Int.fract_eq_self.2 ⟨nonneg s, h⟩
    rw [extend, Int.floor_eq_zero_iff.2 ⟨nonneg s, h⟩, Int.cast_zero, zero_mul, add_zero]
    exact congrArg r (Subtype.ext h')
  · obtain rfl : s = 1 := Subtype.ext h
    have h0 : (⟨Int.fract ((1 : I) : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = 0 :=
      Subtype.ext (by simp)
    rw [extend, h0]
    simp

theorem continuous_extend (r : C(I, ℝ)) : Continuous (extend r) := by
  have h := ContinuousOn.comp_fract'' (f := fun x => Set.IccExtend zero_le_one r x - x * (r 1 - r 0))
    (by fun_prop) (by simp)
  refine (h.add (continuous_id.mul (continuous_const (y := r 1 - r 0)))).congr fun x => ?_
  change Set.IccExtend zero_le_one r (Int.fract x) - Int.fract x * (r 1 - r 0) +
    x * (r 1 - r 0) = _
  rw [Set.IccExtend_of_mem _ _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, extend,
    ← Int.self_sub_fract x]
  ring

theorem strictMono_extend {r : C(I, ℝ)} (h : StrictMono r) : StrictMono (extend r) := by
  intro x y hxy
  have hd := h (zero_lt_one' I)
  obtain he | hlt := (Int.floor_mono hxy.le).eq_or_lt
  · rw [extend, extend, he]
    have hxy' : Int.fract x < Int.fract y := by
      rw [Int.fract, Int.fract, he]; linarith
    linarith [h (show (⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : I) <
      ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ from hxy')]
  · have h1 := h (show (⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : I) < 1 from
      Int.fract_lt_one x)
    have h2 := h.monotone (nonneg' (t := ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩))
    have h3 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hlt
    rw [extend, extend]
    nlinarith

/-- A homeomorphism of framed curves: each interval and circle is run through once by a path in the
other curves, with its frames, and the ends keep their kinds. -/
structure Homeo (C C' : OrthoFramedCurves (Fin 2)) where
  /-- The intervals match. -/
  arcs : C.arcs.ι ≃ C'.arcs.ι
  /-- The circles match. -/
  loops : C.loops ≃ C'.loops
  /-- The path along each component. -/
  path : C.arcs.ι ⊕ C.loops → C(I, ℝ)
  injective : ∀ k, Function.Injective (path k)
  isPiece : ∀ k, IsPiece C C' k (Equiv.sumCongr arcs loops k) (path k)
  kind_eq : ∀ i b, ∃ b', path (.inl i) (if b then 1 else 0) = (if b' then 1 else 0) ∧
    C'.arcs.kind (arcs i) b' = C.arcs.kind i b

namespace Homeo

variable {A B C C' : OrthoFramedCurves (Fin 2)} (ψ : Homeo C C')

/-- The fractional part of a number as a point of the interval. -/
def fractPoint (x : ℝ) : I := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- A path around a circle changes by an integer. -/
theorem exists_int (j : C.loops) : ∃ n : ℤ, ψ.path (.inr j) 1 - ψ.path (.inr j) 0 = n := by
  have h := ((ψ.isPiece (.inr j)).samePoint_iff 0 1).2 (show Int.fract _ = Int.fract _ by simp)
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 (show Int.fract _ = Int.fract _ from h)
  exact ⟨-n, by push_cast; linarith⟩

/-- The extended path around a circle is the path up to integers. -/
theorem fract_extend (j : C.loops) (x : ℝ) :
    Int.fract (extend (ψ.path (.inr j)) x) = Int.fract (ψ.path (.inr j) (fractPoint x)) := by
  obtain ⟨n, hn⟩ := ψ.exists_int j
  rw [extend, hn, ← Int.cast_mul, Int.fract_add_intCast]
  rfl

theorem samePoint_extend (k : C.arcs.ι ⊕ C.loops) {x y : ℝ} (hx : C.IsParameter k x)
    (hy : C.IsParameter k y) :
    C'.SamePoint (Equiv.sumCongr ψ.arcs ψ.loops k) (extend (ψ.path k) x) (extend (ψ.path k) y) ↔
      C.SamePoint k x y := by
  rcases k with i | j
  · rw [← (show ((⟨x, hx⟩ : I) : ℝ) = x from rfl), ← (show ((⟨y, hy⟩ : I) : ℝ) = y from rfl),
      extend_coe, extend_coe]
    exact (ψ.isPiece (.inl i)).samePoint_iff _ _
  · have h := (ψ.isPiece (.inr j)).samePoint_iff (fractPoint x) (fractPoint y)
    change Int.fract _ = Int.fract _ ↔ Int.fract (Int.fract x) = Int.fract (Int.fract y) at h
    change Int.fract _ = Int.fract _ ↔ Int.fract x = Int.fract y
    rw [ψ.fract_extend, ψ.fract_extend, h, Int.fract_fract, Int.fract_fract]

theorem isParameter_extend (k : C.arcs.ι ⊕ C.loops) {x : ℝ} (hx : C.IsParameter k x) :
    C'.IsParameter (Equiv.sumCongr ψ.arcs ψ.loops k) (extend (ψ.path k) x) := by
  rcases k with i | j
  · rw [← (show ((⟨x, hx⟩ : I) : ℝ) = x from rfl), extend_coe]
    exact (ψ.isPiece (.inl i)).isParameter _
  · trivial

theorem frameAt_extend (k : C.arcs.ι ⊕ C.loops) {x : ℝ} (hx : C.IsParameter k x) :
    C'.frameAt (Equiv.sumCongr ψ.arcs ψ.loops k) (extend (ψ.path k) x) =
      if ψ.path k 0 < ψ.path k 1 then C.frameAt k x else C.frameAt k x * reflectLast := by
  rcases k with i | j
  · rw [← (show ((⟨x, hx⟩ : I) : ℝ) = x from rfl), extend_coe]
    exact (ψ.isPiece (.inl i)).frameAt_eq _
  · have h := (ψ.isPiece (.inr j)).frameAt_eq (fractPoint x)
    have h1 : C.frameAt (.inr j) (fractPoint x) = C.frameAt (.inr j) x :=
      congrArg (C.loopFrame j) (Subtype.ext (Int.fract_fract x))
    rw [h1] at h
    exact (congrArg (C'.loopFrame (ψ.loops j)) (Subtype.ext (ψ.fract_extend j x))).trans h

theorem exists_extend_eq (k : C.arcs.ι ⊕ C.loops) {y : ℝ}
    (hy : C'.IsParameter (Equiv.sumCongr ψ.arcs ψ.loops k) y) :
    ∃ x, C.IsParameter k x ∧ extend (ψ.path k) x = y := by
  have hne : ψ.path k 0 ≠ ψ.path k 1 := fun h => zero_ne_one (ψ.injective k h)
  rcases k with i | j
  · obtain ⟨b₀, h₀, -⟩ := ψ.kind_eq i false
    obtain ⟨b₁, h₁, -⟩ := ψ.kind_eq i true
    simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁
    have h := mem_range_of_exists_le_of_exists_ge (c := y) (ψ.path (.inl i)).continuous
    rw [h₀, h₁] at hne
    obtain ⟨t, ht⟩ : y ∈ Set.range (ψ.path (.inl i)) := by
      cases b₀ <;> cases b₁ <;> simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁ hne
      · exact (hne rfl).elim
      · exact h ⟨0, by rw [h₀]; exact hy.1⟩ ⟨1, by rw [h₁]; exact hy.2⟩
      · exact h ⟨1, by rw [h₁]; exact hy.1⟩ ⟨0, by rw [h₀]; exact hy.2⟩
      · exact (hne rfl).elim
    exact ⟨t, t.2, (extend_coe _ t).trans ht⟩
  · set r := ψ.path (.inr j)
    have hint (n : ℤ) : extend r n = r 0 + n * (r 1 - r 0) := by
      rw [extend, Int.floor_intCast]
      congr 2
      exact Subtype.ext (Int.fract_intCast n)
    have hd : r 1 - r 0 ≠ 0 := sub_ne_zero.2 hne.symm
    set n := ⌊(y - r 0) / (r 1 - r 0)⌋
    have h₁ := Int.floor_le ((y - r 0) / (r 1 - r 0))
    have h₂ := (Int.lt_floor_add_one ((y - r 0) / (r 1 - r 0))).le
    have hn := hint n
    have hn' := hint (n + 1)
    push_cast at hn'
    obtain ⟨x, hx⟩ : y ∈ Set.range (extend r) := by
      refine mem_range_of_exists_le_of_exists_ge (continuous_extend r) ?_ ?_
      all_goals
        obtain hlt | hlt := hd.lt_or_gt
      · exact ⟨n + 1, by rw [hn']; rw [div_le_iff_of_neg hlt] at h₂; linarith⟩
      · exact ⟨n, by rw [hn]; rw [le_div_iff₀ hlt] at h₁; linarith⟩
      · exact ⟨n, by rw [hn]; rw [le_div_iff_of_neg hlt] at h₁; linarith⟩
      · exact ⟨n + 1, by rw [hn']; rw [div_le_iff₀ hlt] at h₂; linarith⟩
    exact ⟨x, trivial, hx⟩

/-- The extended path runs in the direction of the path. -/
theorem extend_lt_extend_iff (k : C.arcs.ι ⊕ C.loops) {x y : ℝ} (hxy : x ≠ y) :
    extend (ψ.path k) x < extend (ψ.path k) y ↔ (x < y ↔ ψ.path k 0 < ψ.path k 1) := by
  obtain h | h := (ψ.path k).continuous.strictMono_of_inj_boundedOrder' (ψ.injective k)
  · rw [(strictMono_extend h).lt_iff_lt]
    simp [h zero_lt_one]
  · have h' : StrictMono (-ψ.path k) := fun s t hst => neg_lt_neg (h hst)
    have he (x : ℝ) : extend (-ψ.path k) x = -extend (ψ.path k) x := by
      simp only [extend, ContinuousMap.neg_apply]
      ring
    have hm := (strictMono_extend h').lt_iff_lt (a := y) (b := x)
    rw [he, he, neg_lt_neg_iff] at hm
    rw [hm, iff_false_right (h zero_lt_one).not_gt, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hxy.symm⟩

/-- A piece of curves is carried to a piece. -/
theorem isPiece_extend {i : A.arcs.ι ⊕ A.loops} {k : C.arcs.ι ⊕ C.loops} {p : C(I, ℝ)}
    (h : IsPiece A C i k p) :
    IsPiece A C' i (Equiv.sumCongr ψ.arcs ψ.loops k)
      ⟨fun t => extend (ψ.path k) (p t), (continuous_extend _).comp p.continuous⟩ := by
  refine ⟨fun t => ψ.isParameter_extend k (h.isParameter t), fun s t =>
    (ψ.samePoint_extend k (h.isParameter s) (h.isParameter t)).trans (h.samePoint_iff s t),
    fun t => (ψ.frameAt_extend k (h.isParameter t)).trans ?_⟩
  rw [h.frameAt_eq]
  change _ = if extend (ψ.path k) (p 0) < extend (ψ.path k) (p 1) then _ else _
  simp only [ψ.extend_lt_extend_iff k h.ne]
  by_cases h₁ : p 0 < p 1 <;> by_cases h₂ : ψ.path k 0 < ψ.path k 1 <;>
    simp [h₁, h₂, mul_assoc, reflectLast_mul_reflectLast]

end Homeo

/-- Curves that are homeomorphic to a composite, with their framings and ends, are a composite. -/
theorem IsGluing.of_homeo {A B C C' : OrthoFramedCurves (Fin 2)}
    {φ : A.arcs.targetPoints.Iso B.arcs.sourcePoints} (h : IsGluing A B φ C) (ψ : Homeo C C') :
    IsGluing A B φ C' := by
  obtain ⟨a, p, b, q, hp, hq, hcov, ha, hb, hm, hA, hB, hends⟩ := h
  set e := Equiv.sumCongr ψ.arcs ψ.loops
  -- points of two pieces in one component of `C'` agree if they do in `C`
  have key {k k' : C.arcs.ι ⊕ C.loops} {x y : ℝ} (hx : C.IsParameter k x)
      (hy : C.IsParameter k' y) : (e k = e k' ∧ C'.SamePoint (e k) (extend (ψ.path k) x)
        (extend (ψ.path k') y)) ↔ k = k' ∧ C.SamePoint k x y := by
    rw [e.apply_eq_iff_eq]
    refine and_congr_right fun h => ?_
    subst h
    exact ψ.samePoint_extend k hx hy
  have hend {i : C.arcs.ι} {b : Bool} {x : ℝ} (hx : x = if b then 1 else 0) :
      ∃ b', extend (ψ.path (.inl i)) x = (if b' then 1 else 0) ∧
        C'.arcs.kind (ψ.arcs i) b' = C.arcs.kind i b := by
    obtain ⟨b', hb', hk⟩ := ψ.kind_eq i b
    refine ⟨b', Eq.trans ?_ hb', hk⟩
    rw [← extend_coe, hx]
    cases b <;> simp
  refine ⟨fun i => e (a i), fun i => ⟨fun t => extend (ψ.path (a i)) (p i t),
      (continuous_extend _).comp (p i).continuous⟩, fun i => e (b i),
    fun i => ⟨fun t => extend (ψ.path (b i)) (q i t), (continuous_extend _).comp (q i).continuous⟩,
    fun i => ψ.isPiece_extend (hp i), fun i => ψ.isPiece_extend (hq i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' y hy
    obtain ⟨k, rfl⟩ := e.surjective k'
    obtain ⟨x, hx, rfl⟩ := ψ.exists_extend_eq k hy
    obtain ⟨i, t, rfl, ht⟩ | ⟨i, t, rfl, ht⟩ := hcov k x hx
    · exact Or.inl ⟨i, t, rfl, (ψ.samePoint_extend _ ((hp i).isParameter t) hx).2 ht⟩
    · exact Or.inr ⟨i, t, rfl, (ψ.samePoint_extend _ ((hq i).isParameter t) hx).2 ht⟩
  · intro i i' s t h hst
    obtain ⟨h, hst⟩ := (key ((hp i).isParameter s) ((hp i').isParameter t)).1 ⟨h, hst⟩
    exact ha i i' s t h hst
  · intro i i' s t h hst
    obtain ⟨h, hst⟩ := (key ((hq i).isParameter s) ((hq i').isParameter t)).1 ⟨h, hst⟩
    exact hb i i' s t h hst
  · exact fun i i' s t => (key ((hp i).isParameter s) ((hq i').isParameter t)).trans (hm i i' s t)
  · intro i d hd
    obtain ⟨k, d', hk, hx, hkind⟩ := hA i d hd
    obtain ⟨c, hc, hkind'⟩ := hend (i := k) hx
    refine ⟨ψ.arcs k, c, congrArg e hk, Eq.trans ?_ hc, hkind'.trans hkind⟩
    rw [← hk]
    rfl
  · intro i d hd
    obtain ⟨k, d', hk, hx, hkind⟩ := hB i d hd
    obtain ⟨c, hc, hkind'⟩ := hend (i := k) hx
    refine ⟨ψ.arcs k, c, congrArg e hk, Eq.trans ?_ hc, hkind'.trans hkind⟩
    rw [← hk]
    rfl
  · intro k' c
    obtain ⟨k, rfl⟩ := ψ.arcs.surjective k'
    -- the end `c` is the image of an end of the interval
    obtain ⟨d, hd⟩ : ∃ d : Bool, extend (ψ.path (.inl k)) (if d then 1 else 0) =
        if c then 1 else 0 := by
      obtain ⟨c₀, h₀, -⟩ := hend (i := k) (b := false) rfl
      obtain ⟨c₁, h₁, -⟩ := hend (i := k) (b := true) rfl
      by_cases hc : c₀ = c
      · exact ⟨false, hc ▸ h₀⟩
      by_cases hc' : c₁ = c
      · exact ⟨true, hc' ▸ h₁⟩
      · obtain rfl : c₀ = c₁ := by revert hc hc'; cases c₀ <;> cases c₁ <;> cases c <;> decide
        have h := (ψ.samePoint_extend (.inl k) (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩).1 (h₀.trans h₁.symm)
        exact (zero_ne_one h).elim
    obtain ⟨i, d', h, hk, hx⟩ | ⟨i, d', h, hk, hx⟩ := hends k d
    · refine Or.inl ⟨i, d', h, congrArg e hk, Eq.trans ?_ hd⟩
      rw [← hx, ← hk]
      rfl
    · refine Or.inr ⟨i, d', h, congrArg e hk, Eq.trans ?_ hd⟩
      rw [← hx, ← hk]
      rfl

end OrthoFramedCurves

end Bordism
