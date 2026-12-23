/-
The square without its corners, with its four sides as mirrors.
-/
import Canon.Geometry.Orbifold.Basic

/-!
# The quadrilateral orbifold

The square without its corners is a two-dimensional orbifold whose singular locus consists of the
four open sides, which are mirrors: the isotropy group has order two on the sides and is trivial
elsewhere. The segment that joins two opposite sides is a one-dimensional suborbifold.

## Main definitions and results

* `Pinching.Square`, `Pinching.Square.orbifold`.
* `Pinching.Square.card_isotropyGroup`.
* `Pinching.Square.isSuborbifold_segment`.
-/

open Set Topology TopologicalSpace

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The square without its corners. -/
abbrev Square : Type := {p : Plane // |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ (|p 0| < 1 ∨ |p 1| < 1)}

namespace Square

/-- The sign of a side. -/
def sign (s : Bool) : ℝ := if s then 1 else -1

/-- The square of a sign is one. -/
theorem sign_mul_sign (s : Bool) : sign s * sign s = 1 := by cases s <;> simp [sign]

/-- The absolute value of a sign is one. -/
theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> simp [sign]

/-- Coordinates adapted to a side: the distance from the line of the side, and the coordinate along
it. The first index tells the axis that is orthogonal to the side. -/
def toSide : Bool × Bool → Plane ≃ₜ Plane
  | (false, s) =>
    { toFun x := !₂[1 - sign s * x 0, x 1]
      invFun y := !₂[sign s * (1 - y 0), y 1]
      left_inv x := by
        ext i
        fin_cases i
        · simp [← mul_assoc, sign_mul_sign]
        · simp
      right_inv y := by
        ext i
        fin_cases i
        · simp [← mul_assoc, sign_mul_sign]
        · simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  | (true, s) =>
    { toFun x := !₂[1 - sign s * x 1, x 0]
      invFun y := !₂[y 1, sign s * (1 - y 0)]
      left_inv x := by
        ext i
        fin_cases i
        · simp
        · simp [← mul_assoc, sign_mul_sign]
      right_inv y := by
        ext i
        fin_cases i
        · simp [← mul_assoc, sign_mul_sign]
        · simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The reflection that fixes the second axis. -/
def reflect : Plane ≃ₜ Plane where
  toFun y := !₂[-y 0, y 1]
  invFun y := !₂[-y 0, y 1]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem reflect_zero (y : Plane) : reflect y 0 = -y 0 := rfl

@[simp] theorem reflect_one (y : Plane) : reflect y 1 = y 1 := rfl

/-- Folding the plane along the second axis. -/
def foldPlane (y : Plane) : Plane := !₂[|y 0|, y 1]

@[simp] theorem foldPlane_zero (y : Plane) : foldPlane y 0 = |y 0| := rfl

@[simp] theorem foldPlane_one (y : Plane) : foldPlane y 1 = y 1 := rfl

/-- Two points of the plane are equal if their coordinates are. -/
theorem ext_plane {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Folding is continuous. -/
theorem continuous_foldPlane : Continuous foldPlane := by
  unfold foldPlane
  fun_prop

/-- The two points with the same folded point are mirror images. -/
theorem foldPlane_eq_iff {x y : Plane} : foldPlane x = foldPlane y ↔ x = y ∨ reflect x = y := by
  constructor
  · intro h
    have h0 : |x 0| = |y 0| := congrArg (· 0) h
    have h1 : x 1 = y 1 := congrArg (· 1) h
    rcases abs_eq_abs.1 h0 with h0 | h0
    · exact Or.inl (ext_plane h0 h1)
    · exact Or.inr (ext_plane (by simp [h0]) h1)
  · rintro (rfl | rfl)
    · rfl
    · exact ext_plane (by simp) (by simp)

/-- The domain of the chart at a side. -/
def collar : Opens Plane where
  carrier := {y | |y 0| + |y 1| < 1}
  is_open' := isOpen_lt (by fun_prop) continuous_const

/-- The collar is symmetric. -/
theorem reflect_mem {y : Plane} (hy : y ∈ collar) : reflect y ∈ collar := by
  have hy' : |y 0| + |y 1| < 1 := hy
  show |-y 0| + |y 1| < 1
  rwa [abs_neg]

/-- The reflection of the collar. -/
def mirror : collar ≃ₜ collar where
  toFun y := ⟨reflect y, reflect_mem y.2⟩
  invFun y := ⟨reflect y, reflect_mem y.2⟩
  left_inv y := Subtype.ext (reflect.left_inv y.1)
  right_inv y := Subtype.ext (reflect.left_inv y.1)
  continuous_toFun := (reflect.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (reflect.continuous.comp continuous_subtype_val).subtype_mk _

/-- The reflection of the collar is an involution. -/
theorem mirror_mul_mirror : mirror * mirror = 1 :=
  Homeomorph.ext fun y => Subtype.ext (reflect.left_inv y.1)

/-- The reflection of the collar moves a point. -/
theorem mirror_ne_one : mirror ≠ 1 := fun h => by
  have h1 := congrArg (fun y : collar => y.1 0)
    (DFunLike.congr_fun h ⟨!₂[1 / 2, 0], show |(1 / 2 : ℝ)| + |(0 : ℝ)| < 1 by
      norm_num [abs_of_pos]⟩)
  have h2 : -(1 / 2 : ℝ) = 1 / 2 := h1
  norm_num at h2

/-- The group of order two of a mirror. -/
def mirrorGroup : Subgroup (collar ≃ₜ collar) where
  carrier := {1, mirror}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [mirror_mul_mirror]
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right mirror_mul_mirror]

/-- The points fixed by a reflection have no interior. -/
theorem interior_fixed_mirror : interior {y : collar | mirror y = y} = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  have hW : IsOpen (Subtype.val '' interior {y : collar | mirror y = y}) :=
    collar.isOpen.isOpenMap_subtype_val _ isOpen_interior
  have hfix : ∀ z ∈ Subtype.val '' interior {y : collar | mirror y = y}, z 0 = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ {y : collar | mirror y = y} := interior_subset hz
    have h2 : -z.1 0 = z.1 0 := congrArg (fun y : collar => y.1 0) h1
    linarith
  have hf : Continuous fun t : ℝ => y.1 + t • (EuclideanSpace.single 0 1 : Plane) := by fun_prop
  have hpre : (fun t : ℝ => y.1 + t • (EuclideanSpace.single 0 1 : Plane)) ⁻¹'
      (Subtype.val '' interior {y : collar | mirror y = y}) = {0} := by
    ext t
    constructor
    · intro ht
      have h1 := hfix _ ht
      have h2 := hfix _ ⟨y, hy, rfl⟩
      simpa [h2] using h1
    · rintro rfl
      exact ⟨y, hy, by simp⟩
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ hW.preimage hf)

/-- The square lies on one side of the line of a side. -/
theorem toSide_nonneg (i : Bool × Bool) (x : Square) : 0 ≤ toSide i x 0 := by
  obtain ⟨x, h0, h1, -⟩ := x
  rw [abs_le] at h0 h1
  obtain ⟨_ | _, _ | _⟩ := i
  · show 0 ≤ 1 - -1 * x 0
    linarith
  · show 0 ≤ 1 - 1 * x 0
    linarith
  · show 0 ≤ 1 - -1 * x 1
    linarith
  · show 0 ≤ 1 - 1 * x 1
    linarith

/-- The folded collar lies in the square. -/
theorem toSide_symm_mem (i : Bool × Bool) {y : Plane} (hy : y ∈ collar) :
    |(toSide i).symm (foldPlane y) 0| ≤ 1 ∧ |(toSide i).symm (foldPlane y) 1| ≤ 1 ∧
      (|(toSide i).symm (foldPlane y) 0| < 1 ∨ |(toSide i).symm (foldPlane y) 1| < 1) := by
  have hy' : |y 0| + |y 1| < 1 := hy
  have h0 := abs_nonneg (y 0)
  have h1 := abs_nonneg (y 1)
  have hs : ∀ s : Bool, |sign s * (1 - |y 0|)| = 1 - |y 0| := fun s => by
    rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (by linarith)]
  obtain ⟨_ | _, s⟩ := i
  · change |sign s * (1 - |y 0|)| ≤ 1 ∧ |y 1| ≤ 1 ∧ (|sign s * (1 - |y 0|)| < 1 ∨ |y 1| < 1)
    rw [hs]
    exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · change |y 1| ≤ 1 ∧ |sign s * (1 - |y 0|)| ≤ 1 ∧ (|y 1| < 1 ∨ |sign s * (1 - |y 0|)| < 1)
    rw [hs]
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

/-- The folding map of the collar onto a neighbourhood of a side. -/
def sideProj (i : Bool × Bool) (y : collar) : Square :=
  ⟨(toSide i).symm (foldPlane y), toSide_symm_mem i y.2⟩

/-- The points of the collar over a point of the square. -/
theorem sideProj_eq_iff {i : Bool × Bool} {y : collar} {x : Square} :
    sideProj i y = x ↔ toSide i x = y ∨ reflect (toSide i x) = y := by
  have h0 := toSide_nonneg i x
  have hfold : foldPlane (toSide i x) = toSide i x := ext_plane (abs_of_nonneg h0) rfl
  rw [← foldPlane_eq_iff, hfold, sideProj, Subtype.ext_iff, Homeomorph.symm_apply_eq]
  exact eq_comm

/-- The folding map is continuous. -/
theorem continuous_sideProj (i : Bool × Bool) : Continuous (sideProj i) :=
  ((toSide i).symm.continuous.comp
    (continuous_foldPlane.comp continuous_subtype_val)).subtype_mk _

/-- The folding map is open. -/
theorem isOpenMap_sideProj (i : Bool × Bool) : IsOpenMap (sideProj i) := by
  intro V hV
  have hV' : IsOpen (Subtype.val '' V) := collar.isOpen.isOpenMap_subtype_val V hV
  have he : sideProj i '' V = (fun x : Square => toSide i x) ⁻¹' (Subtype.val '' V) ∪
      (fun x : Square => reflect (toSide i x)) ⁻¹' (Subtype.val '' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      rcases sideProj_eq_iff.1 h with h | h
      · exact Or.inl ⟨y, hy, h.symm⟩
      · exact Or.inr ⟨y, hy, h.symm⟩
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, hy, sideProj_eq_iff.2 (Or.inl h.symm)⟩
      · exact ⟨y, hy, sideProj_eq_iff.2 (Or.inr h.symm)⟩
  rw [he]
  have h1 : Continuous fun x : Square => toSide i x :=
    (toSide i).continuous.comp continuous_subtype_val
  exact (hV'.preimage h1).union (hV'.preimage (reflect.continuous.comp h1))

/-- The chart at a side. -/
def sideChart (i : Bool × Bool) : OrbifoldChart (continuousGroupoid Plane) Square where
  source := collar
  group := mirrorGroup
  finite_group := ((finite_singleton mirror).insert 1).to_subtype
  group_mem g hg := by
    rcases hg with rfl | rfl
    · exact ⟨OpenPartialHomeomorph.ofSet collar collar.isOpen,
        mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
    · exact ⟨reflect.toOpenPartialHomeomorph.restrOpen collar collar.isOpen,
        mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, by simp, fun _ => rfl⟩
  interior_fixedPoints g hg hne := by
    rcases hg with rfl | rfl
    · exact absurd rfl hne
    · exact interior_fixed_mirror
  proj := sideProj i
  continuous_proj := continuous_sideProj i
  isOpenMap_proj := isOpenMap_sideProj i
  proj_eq_proj_iff x y := by
    rw [sideProj, sideProj, Subtype.mk.injEq, (toSide i).symm.injective.eq_iff, foldPlane_eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, Subtype.ext h⟩
      · exact ⟨mirror, Or.inr rfl, Subtype.ext h⟩
    · rintro ⟨g, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The open square. -/
def openSquare : Opens Plane where
  carrier := {x | |x 0| < 1 ∧ |x 1| < 1}
  is_open' := (isOpen_lt (f := fun x : Plane => |x 0|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun x : Plane => |x 1|) (by fun_prop) continuous_const)

/-- The points of an open subset of the open square, as points of the square. -/
def inclusion {U : Opens Plane} (hU : U ≤ openSquare) (x : U) : Square :=
  ⟨x, (hU x.2).1.le, (hU x.2).2.le, Or.inl (hU x.2).1⟩

/-- The chart on an open subset of the open square. -/
def interiorChart (U : Opens Plane) (hU : U ≤ openSquare) :
    OrbifoldChart (continuousGroupoid Plane) Square where
  source := U
  group := ⊥
  finite_group := inferInstance
  group_mem g hg := by
    obtain rfl := Subgroup.mem_bot.1 hg
    exact ⟨OpenPartialHomeomorph.ofSet U U.isOpen,
      mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  interior_fixedPoints g hg hne := absurd (Subgroup.mem_bot.1 hg) hne
  proj := inclusion hU
  continuous_proj := continuous_subtype_val.subtype_mk _
  isOpenMap_proj V hV := by
    refine isOpen_induced_iff.2 ⟨_, U.isOpen.isOpenMap_subtype_val V hV, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, Subtype.ext h⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  proj_eq_proj_iff x y := by
    constructor
    · intro h
      have h' : (inclusion hU x).1 = (inclusion hU y).1 := congrArg _ h
      exact ⟨1, one_mem _, Subtype.ext h'⟩
    · rintro ⟨g, hg, rfl⟩
      rw [Subgroup.mem_bot.1 hg]
      rfl

/-- The inclusion of a smaller open subset. -/
def interiorHom {U V : Opens Plane} (hU : U ≤ openSquare) (hV : V ≤ openSquare) (h : U ≤ V) :
    (interiorChart U hU).Hom id (interiorChart V hV) where
  toFun x := ⟨x, h x.2⟩
  mem := ⟨OpenPartialHomeomorph.ofSet U U.isOpen,
    mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  hom := 1
  map_apply g x := by
    have hg : (g : (interiorChart U hU).source ≃ₜ (interiorChart U hU).source) = 1 :=
      Subgroup.mem_bot.1 g.2
    rw [hg]
    rfl
  proj_apply _ := rfl

/-- The inclusion of an open subset of the open square, near a side, into the chart at the side. -/
def interiorSideHom {U : Opens Plane} (hU : U ≤ openSquare) (i : Bool × Bool)
    (h : ∀ x ∈ U, toSide i x ∈ collar) : (interiorChart U hU).Hom id (sideChart i) where
  toFun x := ⟨toSide i x, h x x.2⟩
  mem := ⟨(toSide i).toOpenPartialHomeomorph.restrOpen U U.isOpen,
    mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, univ_inter _, fun _ => rfl⟩
  hom := 1
  map_apply g x := by
    have hg : (g : (interiorChart U hU).source ≃ₜ (interiorChart U hU).source) = 1 :=
      Subgroup.mem_bot.1 g.2
    rw [hg]
    rfl
  proj_apply x := sideProj_eq_iff.2 (Or.inl rfl)

/-- The identity of the chart at a side. -/
def sideHom (i : Bool × Bool) : (sideChart i).Hom id (sideChart i) where
  toFun := id
  mem := ⟨OpenPartialHomeomorph.ofSet collar collar.isOpen,
    mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  hom := MonoidHom.id _
  map_apply _ _ := rfl
  proj_apply _ := rfl

/-- The image of the chart at a side. -/
theorem mem_range_sideProj {i : Bool × Bool} {x : Square} :
    x ∈ range (sideProj i) ↔ toSide i x ∈ collar := by
  constructor
  · rintro ⟨y, h⟩
    rcases sideProj_eq_iff.1 h with h | h
    · exact h ▸ y.2
    · have := reflect_mem y.2
      rwa [← h, show reflect (reflect (toSide i x)) = toSide i x from reflect.left_inv _] at this
  · exact fun h => ⟨⟨_, h⟩, sideProj_eq_iff.2 (Or.inl rfl)⟩

/-- A point in the image of the chart at a side is closer to this side than to the others. -/
theorem abs_lt_of_mem_collar {t : Bool} {x : Plane} :
    (toSide (false, t) x ∈ collar → |x 1| < sign t * x 0) ∧
      (toSide (true, t) x ∈ collar → |x 0| < sign t * x 1) := by
  constructor <;> intro h
  · have h' : |1 - sign t * x 0| + |x 1| < 1 := h
    linarith [le_abs_self (1 - sign t * x 0)]
  · have h' : |1 - sign t * x 1| + |x 0| < 1 := h
    linarith [le_abs_self (1 - sign t * x 1)]

/-- The images of the charts at different sides do not meet. -/
theorem eq_of_mem_collar {i j : Bool × Bool} {x : Plane} (hi : toSide i x ∈ collar)
    (hj : toSide j x ∈ collar) : i = j := by
  have hs : ∀ (s : Bool) (a : ℝ), sign s * a ≤ |a| := fun s a => by
    cases s
    · simpa [sign] using neg_le_abs a
    · simpa [sign] using le_abs_self a
  have heq : ∀ {s t : Bool} {a : ℝ}, 0 < sign s * a → 0 < sign t * a → s = t := by
    intro s t a h h'
    cases s <;> cases t <;> simp [sign] at h h' ⊢ <;> linarith
  obtain ⟨_ | _, s⟩ := i <;> obtain ⟨_ | _, t⟩ := j
  · have h1 := abs_lt_of_mem_collar.1 hi
    have h2 := abs_lt_of_mem_collar.1 hj
    rw [heq ((abs_nonneg _).trans_lt h1) ((abs_nonneg _).trans_lt h2)]
  · have h1 := (abs_lt_of_mem_collar.1 hi).trans_le (hs _ _)
    have h2 := (abs_lt_of_mem_collar.2 hj).trans_le (hs _ _)
    exact absurd h1 h2.not_gt
  · have h1 := (abs_lt_of_mem_collar.2 hi).trans_le (hs _ _)
    have h2 := (abs_lt_of_mem_collar.1 hj).trans_le (hs _ _)
    exact absurd h1 h2.not_gt
  · have h1 := abs_lt_of_mem_collar.2 hi
    have h2 := abs_lt_of_mem_collar.2 hj
    rw [heq ((abs_nonneg _).trans_lt h1) ((abs_nonneg _).trans_lt h2)]

/-- A point of the square lies in the open square, or on a side. -/
theorem mem_openSquare_or (x : Square) :
    x.1 ∈ openSquare ∨ ∃ i, toSide i x ∈ collar ∧ toSide i x 0 = 0 := by
  obtain ⟨x, h0, h1, h⟩ := x
  have hs : ∀ a : ℝ, |a| = 1 → ∃ s, 1 - sign s * a = 0 := fun a ha => by
    rcases (abs_eq zero_le_one).1 ha with rfl | rfl
    · exact ⟨true, by simp [sign]⟩
    · exact ⟨false, by simp [sign]⟩
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · obtain ⟨s, hs⟩ := hs _ h1
      refine Or.inr ⟨(true, s), ?_, hs⟩
      show |1 - sign s * x 1| + |x 0| < 1
      rwa [hs, abs_zero, zero_add]
  · obtain ⟨s, hs⟩ := hs _ h0
    refine Or.inr ⟨(false, s), ?_, hs⟩
    show |1 - sign s * x 0| + |x 1| < 1
    rw [hs, abs_zero, zero_add]
    exact h.resolve_left h0.not_lt

/-- **The quadrilateral orbifold.** -/
def orbifold : Orbifold 2 Square where
  atlas := {c | (∃ U hU, c = interiorChart U hU) ∨ ∃ i, c = sideChart i}
  t2Space := inferInstance
  covers x := by
    rcases mem_openSquare_or x with h | ⟨i, h, -⟩
    · exact ⟨_, Or.inl ⟨openSquare, le_rfl, rfl⟩, ⟨x, h⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, mem_range_sideProj.2 h⟩
  compatible := by
    have near : ∀ U (hU : U ≤ openSquare) i, ∀ x ∈ range (interiorChart U hU).proj ∩
        range (sideChart i).proj, ∃ e : OrbifoldChart (continuousGroupoid Plane) Square,
        (∃ V hV, e = interiorChart V hV) ∧ x ∈ range e.proj ∧
          Nonempty (e.Hom id (interiorChart U hU)) ∧ Nonempty (e.Hom id (sideChart i)) := by
      rintro U hU i x ⟨⟨y, rfl⟩, hx⟩
      have h1 : toSide i y ∈ collar := mem_range_sideProj.1 hx
      let V : Opens Plane := U ⊓ ⟨toSide i ⁻¹' collar, collar.isOpen.preimage (toSide i).continuous⟩
      exact ⟨_, ⟨V, inf_le_left.trans hU, rfl⟩, ⟨⟨y, y.2, h1⟩, rfl⟩,
        ⟨interiorHom _ _ inf_le_left⟩, ⟨interiorSideHom _ i fun z hz => hz.2⟩⟩
    rintro _ (⟨U, hU, rfl⟩ | ⟨i, rfl⟩) _ (⟨V, hV, rfl⟩ | ⟨j, rfl⟩) x hx
    · obtain ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩ := hx
      have hyz : z.1 = y.1 := congrArg Subtype.val hz
      exact ⟨_, Or.inl ⟨U ⊓ V, inf_le_left.trans hU, rfl⟩, ⟨⟨y, y.2, hyz ▸ z.2⟩, rfl⟩,
        ⟨interiorHom _ _ inf_le_left⟩, ⟨interiorHom _ _ inf_le_right⟩⟩
    · obtain ⟨e, he, h⟩ := near U hU j x hx
      exact ⟨e, Or.inl he, h⟩
    · obtain ⟨e, he, h1, h2, h3⟩ := near V hV i x hx.symm
      exact ⟨e, Or.inl he, h1, h3, h2⟩
    · obtain rfl := eq_of_mem_collar (mem_range_sideProj.1 hx.1) (mem_range_sideProj.1 hx.2)
      exact ⟨_, Or.inr ⟨i, rfl⟩, hx.1, ⟨sideHom i⟩, ⟨sideHom i⟩⟩

/-- A point of the collar is folded to a side if and only if it lies on the axis. -/
theorem sideProj_mem_openSquare (i : Bool × Bool) (y : collar) :
    (sideProj i y).1 ∈ openSquare ↔ y.1 0 ≠ 0 := by
  have hy : |y.1 0| + |y.1 1| < 1 := y.2
  have h0 := abs_nonneg (y.1 0)
  have h1 := abs_nonneg (y.1 1)
  have hs : ∀ s : Bool, |sign s * (1 - |y.1 0|)| = 1 - |y.1 0| := fun s => by
    rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (by linarith)]
  have key : 1 - |y.1 0| < 1 ↔ y.1 0 ≠ 0 := by rw [sub_lt_self_iff, abs_pos]
  obtain ⟨_ | _, s⟩ := i
  · change |sign s * (1 - |y.1 0|)| < 1 ∧ |y.1 1| < 1 ↔ _
    rw [hs, key, and_iff_left (by linarith)]
  · change |y.1 1| < 1 ∧ |sign s * (1 - |y.1 0|)| < 1 ↔ _
    rw [hs, key, and_iff_right (by linarith)]

/-- **The isotropy groups** have order two on the sides, and are trivial elsewhere. -/
theorem card_isotropyGroup (x : Square) [Decidable (x.1 ∈ openSquare)] :
    Nat.card (orbifold.isotropyGroup x) = if x.1 ∈ openSquare then 1 else 2 := by
  have key : ∀ c ∈ orbifold.atlas, ∀ y : c.source, c.proj y = x →
      Nat.card (c.isotropy y) = if x.1 ∈ openSquare then 1 else 2 := by
    rintro _ (⟨U, hU, rfl⟩ | ⟨i, rfl⟩) y rfl
    · have h0 : ((interiorChart U hU).proj y).1 ∈ openSquare := hU y.2
      have h : (interiorChart U hU).isotropy y = ⊥ :=
        eq_bot_iff.2 fun g hg => hg.1
      rw [if_pos h0, h, Subgroup.card_bot]
    · have h2 : Nat.card mirrorGroup = 2 := by
        refine Nat.card_eq_two_iff.2 ⟨1, ⟨mirror, Or.inr rfl⟩,
          fun h => mirror_ne_one (congrArg Subtype.val h).symm, eq_univ_of_forall ?_⟩
        rintro ⟨g, rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hfix : mirror y = y ↔ y.1 0 = 0 := by
        constructor
        · intro h
          have h3 : -y.1 0 = y.1 0 := congrArg (fun z : collar => z.1 0) h
          linarith
        · exact fun h => Subtype.ext (ext_plane (by
            show -y.1 0 = y.1 0
            rw [h, neg_zero]) rfl)
      have hx := sideProj_mem_openSquare i y
      split_ifs with h
      · have h3 : (sideChart i).isotropy y = ⊥ := by
          refine eq_bot_iff.2 fun g hg => ?_
          rcases hg.1 with h4 | h4
          · exact h4
          · exact absurd (hfix.1 (h4 ▸ hg.2)) (hx.1 h)
        rw [h3, Subgroup.card_bot]
      · have h3 : (sideChart i).isotropy y = mirrorGroup := by
          refine le_antisymm (fun g hg => hg.1) fun g hg => ⟨hg, ?_⟩
          rcases hg with rfl | rfl
          · rfl
          · exact hfix.2 (not_not.1 fun h4 => h (hx.2 h4))
        rw [h3]
        exact h2
  exact key _ (orbifold.covers x).choose_spec.1 _ (orbifold.covers x).choose_spec.2.choose_spec

/-- The segment that joins two opposite sides. -/
def segment : Set Square := {x | x.1 1 = 0}

/-- **The segment is a one-dimensional suborbifold.** -/
theorem isSuborbifold_segment : orbifold.IsSuborbifold 1 segment := by
  have hchart : ∀ c ∈ orbifold.atlas, orbifold.IsChart c := fun c hc d hd x hx => by
    obtain ⟨e, -, h⟩ := orbifold.compatible c hc d hd x hx
    exact ⟨e, trivial, h⟩
  have hset : ∀ y : Plane, (∀ i : Fin 2, 1 ≤ i.val → y i = 0) ↔ y 1 = 0 := fun y =>
    ⟨fun h => h 1 le_rfl, fun h i hi => by
      obtain rfl : i = 1 := Fin.ext (by omega)
      exact h⟩
  refine ⟨one_le_two, fun x hx => ?_⟩
  rcases mem_openSquare_or x with h | ⟨⟨_ | _, s⟩, h, h0⟩
  · refine ⟨_, hchart _ (Or.inl ⟨openSquare, le_rfl, rfl⟩), ⟨⟨x, h⟩, rfl⟩, ?_⟩
    ext y
    exact (hset y).symm
  · refine ⟨_, hchart _ (Or.inr ⟨(false, s), rfl⟩), mem_range_sideProj.2 h, ?_⟩
    ext y
    exact (hset y).symm
  · have h1 : 1 - sign s * x.1 1 = 0 := h0
    have h2 : x.1 1 = 0 := hx
    rw [h2] at h1
    norm_num at h1

/-- The segment is compact. -/
theorem isCompact_segment : IsCompact segment := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' segment = {x : Plane | |x 0| ≤ 1 ∧ x 1 = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨x, h0, by simp [h1], Or.inr (by simp [h1])⟩, h1, rfl⟩
  rw [he]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (f := fun x : Plane => |x 0|) (by fun_prop) continuous_const).inter
      (isClosed_eq (f := fun x : Plane => x 1) (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, hx.2]
    simpa [Real.sqrt_sq_eq_abs] using hx.1

end Square

end ComplementaryLemmas.Pinching
