/-
Multi-periodic domains from the alternating sums at the crossings of several families of curves.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerChart
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain

/-!
# Crossings of several families of curves

Several families of closed curves on a surface, any two crossing and no three through one point.
At a crossing of two of them a small pencil has one point in each quarter.  A function constant
on the regions, zero at the basepoints, whose alternating sums over the pencils vanish at all
crossings is periodic for each family against all the others, that is multi-periodic.

## Main results

* `FloerAnalysis.exists_isCrossingData`: the pencil at a crossing.
* `FloerAnalysis.isPeriodicDomain_of_alternating`: the criterion.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Topology Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d n : ℕ}
  {c : Fin n → Fin d → Circle → S} {i j : Fin n} {p : S}

/-- The points of the curves of one of several families. -/
def familySet (c : Fin n → Fin d → Circle → S) (l : Fin n) : Set S :=
  ⋃ k, range (c l k)

/-- The side of each family at a crossing of the families `i` and `j`. -/
def crossSide (i j l : Fin n) : ℤ :=
  if l = i then -1 else if l = j then 1 else 0

/-- The direction `κ`, the radius `δ` and the chart `Ψ` at the crossing `p` of the families `i`
and `j`: in `Ψ` they are the two axes and no other family comes near, every family has its side,
and the four points of the pencil lie in the four quarters. -/
structure IsCrossingData (c : Fin n → Fin d → Circle → S) (i j : Fin n) (p : S) (κ : ℂ) (δ : ℝ)
    (Ψ : OpenPartialHomeomorph S ℂ) : Prop where
  /-- The direction is not zero. -/
  kappa_ne_zero : κ ≠ 0
  /-- The radius is positive. -/
  delta_pos : 0 < δ
  /-- The radius is at most that of the disc at the crossing. -/
  delta_le : δ ≤ radius p
  /-- The pencil is small. -/
  kappa_small : ‖κ‖ * radius p < δ
  /-- Every family has its side. -/
  side : ∀ l, HasCornerSide p κ δ (familySet c l) (crossSide i j l)
  /-- The only point of two families near the crossing is the crossing. -/
  eq_or_far : ∀ l l', l ≠ l' → ∀ x ∈ familySet c l ∩ familySet c l', x = p ∨ ¬ IsNear p δ x
  /-- The values of the chart fill the unit disc. -/
  target_eq : Ψ.target = ball 0 1
  /-- The crossing lies in the domain. -/
  mem_source : p ∈ Ψ.source
  /-- The axes. -/
  axes : ∀ x ∈ Ψ.source, (x ∈ familySet c i ↔ (Ψ x).im = 0) ∧
    (x ∈ familySet c j ↔ (Ψ x).re = 0) ∧ ∀ l, l ≠ i → l ≠ j → x ∉ familySet c l
  /-- The point of `κ` is in the first quarter. -/
  first : pencilPoint p κ ∈ Ψ.source ∧ 0 < (Ψ (pencilPoint p κ)).re ∧
    0 < (Ψ (pencilPoint p κ)).im
  /-- The point of `i κ` is in the second quarter. -/
  second : pencilPoint p (I * κ) ∈ Ψ.source ∧ (Ψ (pencilPoint p (I * κ))).re < 0 ∧
    0 < (Ψ (pencilPoint p (I * κ))).im
  /-- The point of `-κ` is in the third quarter. -/
  third : pencilPoint p (-κ) ∈ Ψ.source ∧ (Ψ (pencilPoint p (-κ))).re < 0 ∧
    (Ψ (pencilPoint p (-κ))).im < 0
  /-- The point of `-i κ` is in the fourth quarter. -/
  fourth : pencilPoint p (-(I * κ)) ∈ Ψ.source ∧ 0 < (Ψ (pencilPoint p (-(I * κ)))).re ∧
    (Ψ (pencilPoint p (-(I * κ)))).im < 0

variable [RiemannSurface S]

/-- The curves of a family form a closed set. -/
theorem isClosed_familySet (hc : ∀ l, IsCurveFamily (c l)) (l : Fin n) :
    IsClosed (familySet c l) :=
  isClosed_iUnion_of_finite fun k => (isCompact_range ((hc l).continuous k)).isClosed

/-- At every crossing of two families there is a pencil with a point in each quarter. -/
theorem exists_isCrossingData (hc : ∀ l, IsCurveFamily (c l))
    (hx : ∀ l l', l ≠ l' → Crosses (c l) (c l'))
    (htri : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₂ ≠ l₃ → l₁ ≠ l₃ → ∀ x ∈ familySet c l₁,
      x ∈ familySet c l₂ → x ∉ familySet c l₃)
    (hij : i ≠ j) (hpi : p ∈ familySet c i) (hpj : p ∈ familySet c j) :
    ∃ (κ : ℂ) (δ : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), IsCrossingData c i j p κ δ Ψ := by
  classical
  obtain ⟨k, hk⟩ := mem_iUnion.1 hpi
  obtain ⟨s, hs⟩ := hk
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hpj
  obtain ⟨s', hs'⟩ := hk'
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective s'
  set U : Set S := ⋂ l, if l = i ∨ l = j then univ else (familySet c l)ᶜ with hU
  have hUm : U ∈ 𝓝 (c i k (Circle.exp θ)) := by
    rw [hs]
    refine iInter_mem.2 fun l => ?_
    split_ifs with h
    · exact univ_mem
    · push Not at h
      exact (isClosed_familySet hc l).isOpen_compl.mem_nhds
        (htri i j l hij h.2.symm h.1.symm p hpi hpj)
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ :=
    exists_straightening_crossing (n := 1) one_ne_zero (hc i) (hc j) (hx i j hij)
      (hc i).contMDiff (hc j).contMDiff (hs.trans hs'.symm) hUm
  rw [hs] at hΨ
  obtain ⟨κ, δ, h1, h2, h3, h4, hnear, hA, hB, hO, q0, q1, q2, q3⟩ :=
    exists_corner_data one_ne_zero hΨ
  have hother : ∀ x ∈ Ψ.source, ∀ l, l ≠ i → l ≠ j → x ∉ familySet c l :=
    fun x hxs l hli hlj => by
      have := mem_iInter.1 (hsub hxs) l
      rwa [if_neg (not_or.2 ⟨hli, hlj⟩)] at this
  have haxes : ∀ x ∈ Ψ.source, (x ∈ familySet c i ↔ (Ψ x).im = 0) ∧
      (x ∈ familySet c j ↔ (Ψ x).re = 0) ∧ ∀ l, l ≠ i → l ≠ j → x ∉ familySet c l :=
    fun x hxs => ⟨(hax x hxs).1, (hax x hxs).2, hother x hxs⟩
  refine ⟨κ, δ, Ψ, ⟨h1, h2, h3, h4, fun l => ?_, fun l l' hll x hxx => ?_, hΨ.target_eq,
    hΨ.mem_source, haxes, q0, q1, q2, q3⟩⟩
  · unfold crossSide
    split_ifs with hli hlj
    · exact hA _ fun x hxl hxs => (haxes x hxs).1.1 (hli ▸ hxl)
    · exact hB _ fun x hxl hxs => (haxes x hxs).2.1.1 (hlj ▸ hxl)
    · exact hO _ (disjoint_left.2 fun x hxl hxs => hother x hxs l hli hlj hxl)
  · by_cases hn : IsNear p δ x
    · left
      have hxs := hnear x hn
      have hin : ∀ m, x ∈ familySet c m → m = i ∨ m = j := fun m hm => by
        by_contra h
        exact hother x hxs m (not_or.1 h).1 (not_or.1 h).2 hm
      have hboth : x ∈ familySet c i ∧ x ∈ familySet c j := by
        rcases hin l hxx.1 with rfl | rfl <;> rcases hin l' hxx.2 with rfl | rfl
        · exact absurd rfl hll
        · exact hxx
        · exact hxx.symm
        · exact absurd rfl hll
      refine Ψ.injOn hxs hΨ.mem_source ?_
      rw [hΨ.map_self]
      exact Complex.ext ((haxes x hxs).2.1.1 hboth.2) ((haxes x hxs).1.1 hboth.1)
    · exact Or.inr hn

omit [RiemannSurface S] in
/-- A function continuous off the curves is constant on each quarter of a crossing chart: its
values at two points of one quarter agree. -/
theorem IsCrossingData.eq_of_quarter {κ : ℂ} {δ : ℝ} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : IsCrossingData c i j p κ δ Ψ) {φ : S → ℤ}
    (hφ : ContinuousOn φ (⋃ l, familySet c l)ᶜ) {x y : S} (hxs : x ∈ Ψ.source)
    (hys : y ∈ Ψ.source) (hre : 0 < (Ψ x).re * (Ψ y).re) (him : 0 < (Ψ x).im * (Ψ y).im) :
    φ x = φ y := by
  set Q : Set ℂ := ball 0 1 ∩ {z | 0 < (Ψ x).re * z.re ∧ 0 < (Ψ x).im * z.im} with hQ
  have hconv : Convex ℝ Q :=
    (convex_ball 0 1).inter ((convex_halfSpace_gt (f := fun z : ℂ => (Ψ x).re * z.re)
      ⟨fun a b => by simp [mul_add], fun r a => by simp; ring⟩ 0).inter
      (convex_halfSpace_gt (f := fun z : ℂ => (Ψ x).im * z.im)
        ⟨fun a b => by simp [mul_add], fun r a => by simp; ring⟩ 0))
  have hQt : Q ⊆ Ψ.target := fun z hz => h.target_eq ▸ hz.1
  have hpre : IsPreconnected (Ψ.symm '' Q) :=
    hconv.isPreconnected.image _ (Ψ.continuousOn_symm.mono hQt)
  have hmem : ∀ u ∈ Ψ.source, 0 < (Ψ x).re * (Ψ u).re → 0 < (Ψ x).im * (Ψ u).im →
      u ∈ Ψ.symm '' Q := fun u hu h1 h2 =>
    ⟨Ψ u, ⟨h.target_eq ▸ Ψ.map_source hu, h1, h2⟩, Ψ.left_inv hu⟩
  have hre0 : (Ψ x).re ≠ 0 := fun e => by simp [e] at hre
  have him0 : (Ψ x).im ≠ 0 := fun e => by simp [e] at him
  refine eq_of_continuousOn_of_isPreconnected hφ hpre ?_
    (hmem x hxs (mul_self_pos.2 hre0) (mul_self_pos.2 him0)) (hmem y hys hre him)
  rintro _ ⟨z, hz, rfl⟩ hm
  obtain ⟨l, hl⟩ := mem_iUnion.1 hm
  obtain ⟨ha1, ha2, ha3⟩ := h.axes _ (Ψ.map_target (hQt hz))
  rw [Ψ.right_inv (hQt hz)] at ha1 ha2
  by_cases hli : l = i
  · exact hz.2.2.ne' (by rw [ha1.1 (hli ▸ hl), mul_zero])
  by_cases hlj : l = j
  · exact hz.2.1.ne' (by rw [ha2.1 (hlj ▸ hl), mul_zero])
  exact ha3 l hli hlj hl

/-- A function continuous off all the curves that is zero on `b`, with vanishing alternating sum
over the pencil at every crossing, is a periodic domain for every family against the others. -/
theorem isPeriodicDomain_of_alternating (hc : ∀ l, IsCurveFamily (c l))
    (hx : ∀ l l', l ≠ l' → Crosses (c l) (c l'))
    (htri : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₂ ≠ l₃ → l₁ ≠ l₃ → ∀ x ∈ familySet c l₁,
      x ∈ familySet c l₂ → x ∉ familySet c l₃)
    {φ : S → ℤ} (hφ : ContinuousOn φ (⋃ l, familySet c l)ᶜ) {b : Set S} (hb : ∀ y ∈ b, φ y = 0)
    (halt : ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData c i j p κ δ Ψ →
      φ (pencilPoint p κ) - φ (pencilPoint p (I * κ)) + φ (pencilPoint p (-κ)) -
        φ (pencilPoint p (-(I * κ))) = 0)
    (i : Fin n) :
    Manifold3.IsPeriodicDomain univ (familySet c i) (⋃ j ∈ {j | j ≠ i}, familySet c j) b φ := by
  refine isPeriodicDomain_of_isSplit (fun p => ?_) hb
  have hBc : IsClosed (⋃ j ∈ {j | j ≠ i}, familySet c j) :=
    (Set.toFinite _).isClosed_biUnion fun l _ => isClosed_familySet hc l
  have hO : ∀ {x : S}, x ∉ familySet c i → x ∉ ⋃ j ∈ {j | j ≠ i}, familySet c j →
      x ∈ (⋃ l, familySet c l)ᶜ := fun {x} hA hB hm => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    by_cases hli : l = i
    · exact hA (hli ▸ hl)
    · exact hB (mem_biUnion hli hl)
  by_cases hpA : p ∈ familySet c i
  swap
  · exact ⟨_, (isClosed_familySet hc i).isOpen_compl, hpA, fun _ => 0, φ, continuousOn_const,
      hφ.mono fun x hx => hO hx.1 hx.2, fun x _ => (zero_add _).symm⟩
  by_cases hpB : p ∈ ⋃ j ∈ {j | j ≠ i}, familySet c j
  swap
  · exact ⟨_, hBc.isOpen_compl, hpB, φ, fun _ => 0, hφ.mono fun x hx => hO hx.2 hx.1,
      continuousOn_const, fun x _ => (add_zero _).symm⟩
  obtain ⟨j, hji, hpj⟩ : ∃ j, j ≠ i ∧ p ∈ familySet c j := by simpa using hpB
  obtain ⟨κ, δ, Ψ, h⟩ := exists_isCrossingData hc hx htri hji.symm hpA hpj
  have h0 := halt i j p κ δ Ψ hji.symm h
  obtain ⟨s0, r0, i0⟩ := h.first
  obtain ⟨s1, r1, i1⟩ := h.second
  obtain ⟨s2, r2, i2⟩ := h.third
  obtain ⟨s3, r3, i3⟩ := h.fourth
  refine ⟨Ψ.source, Ψ.open_source, h.mem_source,
    fun x => if 0 < (Ψ x).im then φ (pencilPoint p (I * κ)) else φ (pencilPoint p (-κ)),
    fun x => if 0 < (Ψ x).re then φ (pencilPoint p κ) - φ (pencilPoint p (I * κ)) else 0,
    continuousOn_ite_pos (continuous_im.comp_continuousOn (Ψ.continuousOn.mono sdiff_subset))
      (fun x hx e => hx.2 ((h.axes x hx.1).1.2 e)) _ _,
    continuousOn_ite_pos (continuous_re.comp_continuousOn (Ψ.continuousOn.mono sdiff_subset))
      (fun x hx e => hx.2 (mem_biUnion hji ((h.axes x hx.1).2.1.2 e))) _ _, ?_⟩
  rintro x ⟨hxs, hxn⟩
  have him : (Ψ x).im ≠ 0 := fun e => hxn (Or.inl ((h.axes x hxs).1.2 e))
  have hre : (Ψ x).re ≠ 0 := fun e => hxn (Or.inr (mem_biUnion hji ((h.axes x hxs).2.1.2 e)))
  rcases him.lt_or_gt with hi | hi <;> rcases hre.lt_or_gt with hr | hr
  · rw [h.eq_of_quarter hφ hxs s2 (mul_pos_of_neg_of_neg hr r2) (mul_pos_of_neg_of_neg hi i2)]
    simp [hi.not_gt, hr.not_gt]
  · rw [h.eq_of_quarter hφ hxs s3 (mul_pos hr r3) (mul_pos_of_neg_of_neg hi i3)]
    simp [hi.not_gt, hr]
    linarith
  · rw [h.eq_of_quarter hφ hxs s1 (mul_pos_of_neg_of_neg hr r1) (mul_pos hi i1)]
    simp [hi, hr.not_gt]
  · rw [h.eq_of_quarter hφ hxs s0 (mul_pos hr r0) (mul_pos hi i0)]
    simp [hi, hr]

end FloerAnalysis
