import Canon.CobordismGeneral.Slices.Proofs.Slice

/-!
# Conditions along the wall on regular bordisms and on their slices

The wall is the hyperplane on which the first coordinate `x` of `ℝ^∞` vanishes. At a point of the
wall a frame `w` gives two covectors in its coordinates: `d`, the values of `dx`, and `b`, the last
times. The condition that is kept when bordisms are straightened in the last time asks for `0 < d`
at the last vector, before and after `d` is projected away from `b`. It makes the last time regular
on the wall. On slices, where `d` is orthogonal to `b`, it asks for `0 < d` at the last vector.

## Main definitions

* `CobordismProgram.Walls.IsTransverse σ`: a family crosses the wall transversally, also inside
  its cuts.
* `CobordismProgram.Walls.IsRegularPair b d`: the condition at a point of the wall.
* `CobordismProgram.Walls.regularWallSub n`: framed bordisms without critical points of the last
  time on them or on their walls.
* `CobordismProgram.Walls.slicedWallSub n`: sliced bordisms with walls.
* `CobordismProgram.Walls.regularWallSubOn K`, `slicedWallSubOn K`: those with a further condition
  `K` on the first coordinate and the last times at every point.
-/

open CategoryTheory Opposite Set HigherCat Canon Canon.Bordism Matrix
open CobordismLow (Opens.fieldBord Opens.value Opens.basePoint)
open CobordismLow.Slices (IsRegular)
open CobordismGeneral.Slices (lastTimes slicedType)

noncomputable section

namespace CobordismProgram.Walls

section Transverse

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- The first coordinate in `ℝ^∞` of a vector. -/
def wallCoord {n : ℕ} (e : Ambient n) : ℝ := e.1 0

/-- The first coordinates of a tuple of vectors. -/
def wallDiff {n r : ℕ} (w : Fin r → Ambient n) (j : Fin r) : ℝ := wallCoord (w j)

/-- The first coordinate of a linear combination. -/
theorem wallCoord_sum {n r : ℕ} (c : Fin r → ℝ) (w : Fin r → Ambient n) :
    wallCoord (∑ j, c j • w j) = c ⬝ᵥ wallDiff w := by
  simp [wallCoord, wallDiff, dotProduct, Prod.fst_sum, Finset.sum_apply]

/-- A family of bordisms crosses the wall transversally: at each of its points on the wall some
tangent vector leaves the wall, and over an interval of a direction `i` some such vector moves no
time from `i` on. -/
def IsTransverse {l : ℕ} (σ : BordismFamily n m k l) : Prop :=
  ∀ p ∈ σ.total, wallCoord p.1 = 0 →
    (∃ e ∈ verticalTangent σ.total p, wallCoord e ≠ 0) ∧
      ∀ i j, p.1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) →
        ∃ e ∈ verticalTangent σ.total p, wallCoord e ≠ 0 ∧ ∀ i', i ≤ i' → e.2 i' = 0

/-- Reindexing keeps families transverse to the wall. -/
theorem IsTransverse.reindex {σ : BordismFamily n m k b.len} (h : IsTransverse σ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsTransverse (σ.reindex φ g f) := by
  intro p hp h0
  have hb := ((σ.isOpenPullback_reindex φ g f).toBase ⟨p, hp⟩).2
  rw [(σ.isOpenPullback_reindex φ g f).verticalTangent_eq hp]
  exact ⟨(h _ hb h0).1, fun i j hij ↦ (h _ hb h0).2 i (g i j) hij⟩

end Transverse

variable {n : ℕ}

/-- The condition on last times `b` and first coordinates `d` of a frame at a point of the wall:
`d` is positive at the last vector, and so is its projection away from `b`, scaled. -/
def IsRegularPair (b d : Fin (n + 1) → ℝ) : Prop :=
  0 < d (Fin.last n) ∧
    (d ⬝ᵥ b) * b (Fin.last n) < (b ⬝ᵥ b) * d (Fin.last n)

/-- The last basis vector meets the condition with every `b` off its line. -/
theorem isRegularPair_single {b : Fin (n + 1) → ℝ} (h : ∃ j : Fin n, b j.castSucc ≠ 0) :
    IsRegularPair b (Pi.single (Fin.last n) 1) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨by simp, ?_⟩
  have hsum : 0 < ∑ i : Fin n, b i.castSucc * b i.castSucc :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩
  simp only [single_dotProduct, one_mul, Pi.single_eq_same, mul_one]
  rw [dotProduct, Fin.sum_univ_castSucc]
  linarith

/-- Where the covectors are orthogonal, the condition is positivity at the last vector. -/
theorem isRegularPair_of_dotProduct_eq_zero {b d : Fin (n + 1) → ℝ} (hb : b ≠ 0)
    (hd : 0 < d (Fin.last n)) (h : d ⬝ᵥ b = 0) : IsRegularPair b d :=
  ⟨hd, by
    rw [h, zero_mul]
    exact mul_pos (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      fun e ↦ hb (dotProduct_self_eq_zero.1 e.symm)) hd⟩

/-- Under the condition the last times do not all vanish. -/
theorem IsRegularPair.ne_zero {b d : Fin (n + 1) → ℝ} (h : IsRegularPair b d) : b ≠ 0 := by
  rintro rfl
  simpa using h.2

/-- A combination of a frame that moves no last time and leaves the wall. -/
theorem IsRegularPair.exists_level {w : Fin (n + 1) → Ambient (n + 1)}
    (h : IsRegularPair (lastTimes w) (wallDiff w)) :
    ∃ e ∈ Submodule.span ℝ (range w), e.2 (Fin.last n) = 0 ∧ 0 < wallCoord e := by
  set b := lastTimes w with hb
  set c : Fin (n + 1) → ℝ := (b ⬝ᵥ b) • Pi.single (Fin.last n) (1 : ℝ) - b (Fin.last n) • b
  refine ⟨∑ j, c j • w j, Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)), ?_, ?_⟩
  · have : (∑ j, c j • w j).2 (Fin.last n) = c ⬝ᵥ b := by
      simp [Prod.snd_sum, dotProduct, hb, lastTimes]
    rw [this]
    simp only [c, sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    ring
  · rw [wallCoord_sum]
    simp only [c, sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    have := h.2
    rw [dotProduct_comm (wallDiff w)] at this
    linarith [mul_comm (b (Fin.last n)) (b ⬝ᵥ wallDiff w)]

section Subs

variable {m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A framed family meets the condition at all its points of the wall. -/
def IsWallRegular (σ : StructuredFamily (framingStructure (n + 1)) m k a) : Prop :=
  ∀ q : σ.family.total, wallCoord q.1.1 = 0 →
    IsRegularPair (lastTimes ((σ.str : Framing σ.family.total).vec q))
      (wallDiff ((σ.str : Framing σ.family.total).vec q))

/-- Reindexing keeps the condition. -/
theorem IsWallRegular.reindex {σ : StructuredFamily (framingStructure (n + 1)) m k b}
    (h : IsWallRegular σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsWallRegular (σ.reindex φ g f) :=
  fun q hq ↦ h ((σ.family.isOpenPullback_reindex φ g f).toBase q) hq

/-- Framed families without critical points of the last time on them or on their walls, where they
cross the wall transversally. -/
structure IsWallFamily (σ : StructuredFamily (framingStructure (n + 1)) m k a) : Prop where
  /-- The last time is regular on the family. -/
  regular : IsRegular σ.family
  /-- The wall is crossed transversally. -/
  transverse : IsTransverse σ.family
  /-- The condition at the points of the wall. -/
  wallRegular : IsWallRegular σ

/-- Reindexing keeps such families. -/
theorem IsWallFamily.reindex {σ : StructuredFamily (framingStructure (n + 1)) m k b}
    (h : IsWallFamily σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) : IsWallFamily (σ.reindex φ g f) :=
  ⟨h.regular.reindex φ g f, h.transverse.reindex φ g f, h.wallRegular.reindex φ g f⟩

/-- A condition on the first coordinate and the last times holds at every point of a framed
family. -/
def HasTimeCondition (K : ℝ → (Fin (n + 1) → ℝ) → Prop)
    (σ : StructuredFamily (framingStructure (n + 1)) m k a) : Prop :=
  ∀ q : σ.family.total,
    K (wallCoord q.1.1) (lastTimes ((σ.str : Framing σ.family.total).vec q))

/-- Reindexing keeps such a condition. -/
theorem HasTimeCondition.reindex {K : ℝ → (Fin (n + 1) → ℝ) → Prop}
    {σ : StructuredFamily (framingStructure (n + 1)) m k b} (h : HasTimeCondition K σ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    HasTimeCondition K (σ.reindex φ g f) :=
  fun q ↦ h ((σ.family.isOpenPullback_reindex φ g f).toBase q)

/-- **The framed bordisms with walls without critical points of the last time**, on them or on
their walls, with a condition on the first coordinate and the last times at every point. -/
def regularWallSubOn (K : ℝ → (Fin (n + 1) → ℝ) → Prop) :
    CobordismLow.Local.Sub (Functor.uncurry.obj
      (Bridge.ofGammaSpace (StructuredFamily.gammaSpace (framingStructure (n + 1))))) :=
  CobordismLow.Local.Sub.ofMem
    (fun {_ _} σ ↦ IsWallFamily (σ : StructuredFamily (framingStructure (n + 1)) _ _ _) ∧
      HasTimeCondition K (σ : StructuredFamily (framingStructure (n + 1)) _ _ _))
    (fun f _ h ↦ ⟨h.1.reindex some (fun _ ↦ OrderHom.id) f.unop,
      h.2.reindex some (fun _ ↦ OrderHom.id) f.unop⟩)
    fun _ _ _ h ↦ ⟨(h.1.reindex _ _ _).reindex _ _ _, (h.2.reindex _ _ _).reindex _ _ _⟩

variable (n) in
/-- **The framed bordisms with walls without critical points of the last time**, on them or on
their walls. -/
abbrev regularWallSub : CobordismLow.Local.Sub (Functor.uncurry.obj
    (Bridge.ofGammaSpace (StructuredFamily.gammaSpace (framingStructure (n + 1))))) :=
  regularWallSubOn fun _ _ ↦ True

end Subs

section Sliced

variable {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- A sliced family is positive at the last vector along the wall. -/
def IsSliceInward (σ : StructuredFamily (fieldStructure (slicedType n)) m k a) : Prop :=
  ∀ q : σ.family.total, wallCoord q.1.1 = 0 →
    0 < wallDiff (Opens.value σ q).1 (Fin.last n)

/-- Reindexing keeps sliced families positive along the wall. -/
theorem IsSliceInward.reindex {σ : StructuredFamily (fieldStructure (slicedType n)) m k b}
    (h : IsSliceInward σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsSliceInward (σ.reindex φ g f) :=
  fun q hq ↦ h (Opens.basePoint σ φ g f q) hq

/-- A condition on the first coordinate and the direction holds at every point of a sliced
family. -/
def HasSliceCondition (K : ℝ → (Fin (n + 1) → ℝ) → Prop)
    (σ : StructuredFamily (fieldStructure (slicedType n)) m k a) : Prop :=
  ∀ q : σ.family.total, K (wallCoord q.1.1) (Opens.value σ q).2.1

/-- Reindexing keeps such a condition. -/
theorem HasSliceCondition.reindex {K : ℝ → (Fin (n + 1) → ℝ) → Prop}
    {σ : StructuredFamily (fieldStructure (slicedType n)) m k b} (h : HasSliceCondition K σ)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    HasSliceCondition K (σ.reindex φ g f) :=
  fun q ↦ h (Opens.basePoint σ φ g f q)

/-- **The sliced bordisms with walls**: transverse to the wall and positive along it, with a
condition on the first coordinate and the direction at every point. -/
def slicedWallSubOn (K : ℝ → (Fin (n + 1) → ℝ) → Prop) :
    CobordismLow.Local.Sub (Opens.fieldBord (slicedType n)) :=
  CobordismLow.Local.Sub.ofMem
    (fun {_ _} σ ↦ IsTransverse (σ : StructuredFamily (fieldStructure (slicedType n)) _
      _ _).family ∧
      IsSliceInward (σ : StructuredFamily (fieldStructure (slicedType n)) _ _ _) ∧
        HasSliceCondition K (σ : StructuredFamily (fieldStructure (slicedType n)) _ _ _))
    (fun f _ h ↦ ⟨h.1.reindex some (fun _ ↦ OrderHom.id) f.unop,
      h.2.1.reindex some (fun _ ↦ OrderHom.id) f.unop,
      h.2.2.reindex some (fun _ ↦ OrderHom.id) f.unop⟩)
    fun _ _ _ h ↦ ⟨(h.1.reindex _ _ _).reindex _ _ _, (h.2.1.reindex _ _ _).reindex _ _ _,
      (h.2.2.reindex _ _ _).reindex _ _ _⟩

variable (n) in
/-- **The sliced bordisms with walls**: transverse to the wall and positive along it. -/
abbrev slicedWallSub : CobordismLow.Local.Sub (Opens.fieldBord (slicedType n)) :=
  slicedWallSubOn fun _ _ ↦ True

end Sliced

end CobordismProgram.Walls
