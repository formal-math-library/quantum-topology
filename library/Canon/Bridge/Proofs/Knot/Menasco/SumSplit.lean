/-
The group of a connected sum of links as an amalgam over the meridian of the summed components.
-/
import Canon.Bridge.Proofs.Knot.Menasco.SmallLoops
import Canon.Bridge.Proofs.Knot.WirtingerLabels
import Canon.Knot.PrimeLink
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Knot.SummandGroup
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# The group of a connected sum of links

Let three links be in sum position at the plane `x = 0`.  The inversion at the pole `(0, 1, 0)`
turns their images into sets to which `Knot.SumGroup.exists_monoidHom_of_sum_sides` applies: the
group of the sum is the pushout of the groups of the summands over a small circle around the point
`(0, -1, 0)`, and closed curves on one side of the plane are carried to themselves.

## Main results

* `Knot.SumGroup.exists_pos_forall_mem_invSet_iff`: the inverted image of a capped link;
* `Knot.Link.exists_sumSplit`: the pushout.
-/

noncomputable section

open Set Filter Topology Real FundamentalGroup
open scoped Manifold

namespace Canon

/-- A continuous map that sends the base point to a given one carries curves that represent a
class up to conjugation to such curves. -/
theorem IsFreelyConj.mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {y : Y} {γ : C(Circle, X)} {g : FundamentalGroup X x} (h : IsFreelyConj γ g) (f : C(X, Y))
    (c : Path (γ 1) x) (hy : f x = y) :
    IsFreelyConj (f.comp γ) (FundamentalGroup.mapOfEq f hy g) := by
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact h.map f c

/-- A closed curve represents the class of the loop that runs along it. -/
theorem isFreelyConj_fromPath {X : Type*} [TopologicalSpace X] {x : X} (γ : C(Circle, X))
    (h : γ 1 = x) (ν : Path x x) (hν : ∀ t : unitInterval, ν t = γ (Circle.exp (2 * π * t))) :
    IsFreelyConj γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ν)) := by
  subst h
  refine IsFreelyConj.of_path (Path.refl _) ?_
  rw [fundamentalGroupMulEquivOfPath_refl,
    show curveClass γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ν) from
      congrArg (fun l => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
        (Path.ext (γ₁ := circlePath.map γ.continuous) (funext fun t => (hν t).symm))]

end Canon

namespace Knot

namespace SumGroup

/-- A compact set of the half-space `s x < 0` keeps away from the plane after inversion. -/
theorem exists_pos_forall_mul_invert_apply_zero_le {s : ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (h : ∀ p ∈ C, s * p 0 < 0) :
    ∃ a > 0, ∀ p ∈ C, p ≠ pole → s * invert p 0 ≤ -(2 * a) := by
  have hd : Continuous poleDistSq := by unfold poleDistSq; fun_prop
  have hD : ∀ p, 0 < 1 + poleDistSq p := fun p => by
    have : 0 ≤ poleDistSq p := by unfold poleDistSq; positivity
    linarith
  have hf : Continuous fun p => -(s * p 0) / (1 + poleDistSq p) :=
    Continuous.div (by fun_prop) (by fun_prop) fun p => (hD p).ne'
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
    refine ⟨_, div_pos (neg_pos.2 (h q hq)) (hD q), fun p hp hpp => ?_⟩
    have hm := isMinOn_iff.1 hmin p hp
    have h0 : 0 < -(s * q 0) / (1 + poleDistSq q) := div_pos (neg_pos.2 (h q hq)) (hD q)
    rw [le_div_iff₀ (hD p)] at hm
    rw [invert_apply_zero, ← mul_div_assoc, div_le_iff₀ (poleDistSq_pos hpp)]
    nlinarith

/-- **A capped link is long after inversion.**  If the component `i₀` of a link runs along the
unit circle where `s cos t > c`, with `c < 0`, and lies in `s x < 0` where `s cos t < 0`, and the
other components lie in `s x < 0`, then for some `a > 0` the inverted image of the link is the
axis and the pole in the half-space `s x > -2a`. -/
theorem exists_pos_forall_mem_invSet_iff {n : ℕ}
    (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i₀ : Fin n) {s c : ℝ} (hc : c < 0)
    (hcap : ∀ t, c < s * Real.cos t → l i₀ t = !₂[Real.cos t, Real.sin t, 0])
    (hside : ∀ t, s * Real.cos t < 0 → s * (l i₀ t) 0 < 0)
    (ho : ∀ j, j ≠ i₀ → ∀ t, s * (l j t) 0 < 0) :
    ∃ a > 0, ∀ q : EuclideanSpace ℝ (Fin 3), -(2 * a) < s * q 0 →
      (q ∈ invSet l.carrier ↔ q ∈ axisX ∪ {pole}) := by
  obtain ⟨a₁, ha₁, h₁⟩ := exists_pos_forall_mem_invSet_range_iff (l.contMDiff i₀).continuous
    (l.periodic i₀) hc hcap hside
  have hC : IsCompact (⋃ j : {j // j ≠ i₀}, range (l j.1)) := isCompact_iUnion fun j =>
    (l.periodic j.1).compact_of_continuous (by positivity) (l.contMDiff j.1).continuous
  obtain ⟨a₂, ha₂, h₂⟩ := exists_pos_forall_mul_invert_apply_zero_le (s := s) hC fun p hp => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ho j.1 j.2 t
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun q hq => ?_⟩
  have e1 := min_le_left a₁ a₂
  have e2 := min_le_right a₁ a₂
  rw [← h₁ q (by linarith)]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i₀ with rfl | hne
      · exact Or.inr hj
      · by_cases hqp : q = pole
        · exact Or.inl hqp
        · have := h₂ _ (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩) (invert_ne_pole hqp)
          rw [invert_invert hqp] at this
          linarith
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨i₀, h⟩)

/-- Small circles about the axis go into a given neighbourhood of `(0, -1, 0)` on inversion. -/
theorem exists_radius {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ∈ 𝓝 !₂[0, -1, 0]) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ζ : Circle, invert (circlePoint r ζ) ∈ N := by
  have hinv : ContinuousOn invert ({pole} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ :=
    continuousOn_iff_continuous_domRestrict.2
      (continuous_invert_comp continuous_subtype_val fun p => p.2)
  have hC : Continuous fun p : ℝ × Circle => circlePoint p.1 p.2 := by
    unfold circlePoint
    fun_prop
  have hev : ∀ ζ ∈ (univ : Set Circle), ∀ᶠ p : ℝ × Circle in 𝓝 (0, ζ),
      invert (circlePoint p.1 p.2) ∈ N := fun ζ _ => by
    have hq : circlePoint 0 ζ ≠ pole := fun h => by
      simpa [circlePoint, pole] using congrArg (fun p => p 1) h
    refine (ContinuousAt.comp (g := invert) (x := ((0 : ℝ), ζ))
      (hinv.continuousAt (isOpen_compl_singleton.mem_nhds hq)) hC.continuousAt).preimage_mem_nhds ?_
    rwa [show (invert ∘ fun p : ℝ × Circle => circlePoint p.1 p.2) (0, ζ) = !₂[0, -1, 0] by
      ext k
      fin_cases k <;> simp [invert, circlePoint, poleDistSq]; norm_num]
  have hsmall := (isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually
    (P := fun (r : ℝ) ζ => invert (circlePoint r ζ) ∈ N) hev
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((hsmall.filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨r, h3, h2, fun ζ => h1 ζ (mem_univ ζ)⟩

/-- A closed curve that runs round the circle of radius `r` about the axis represents the class
of the meridian loop. -/
theorem exists_isFreelyConj_meridianLoop {r : ℝ} {A : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ ζ : Circle, circlePoint r ζ ∈ A) :
    ∃ γ : C(Circle, ↥A), (∀ z, (γ z).1 = circlePoint r (Circle.exp (π / 2) * z)) ∧
      Canon.IsFreelyConj γ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (meridianLoop A r h))) := by
  refine ⟨⟨fun z => ⟨circlePoint r (Circle.exp (π / 2) * z), h _⟩,
    ((continuous_circlePoint r).comp (continuous_const.mul continuous_id)).subtype_mk _⟩,
    fun _ => rfl, Canon.isFreelyConj_fromPath _ (Subtype.ext (by simp)) _ fun t => Subtype.ext ?_⟩
  show circlePoint r (Circle.exp (π / 2 + ((1 : ℤ) : ℝ) * t * (2 * π))) =
    circlePoint r (Circle.exp (π / 2) * Circle.exp (2 * π * t))
  rw [← Circle.exp_add, Int.cast_one, one_mul, mul_comm (t : ℝ)]

/-- The map induced by a homeomorphism, after that of its inverse, is the identity. -/
theorem mapOfEq_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (b : Y) (a : FundamentalGroup Y b) :
    _root_.FundamentalGroup.mapOfEq (e : C(X, Y)) (e.apply_symm_apply b)
      (_root_.FundamentalGroup.map (e.symm : C(Y, X)) b a) = a :=
  (FundamentalGroup.mapOfEq_map (f := (e.symm : C(Y, X))) (g := (e : C(X, Y)))
    (k := ContinuousMap.id _) (ContinuousMap.ext e.apply_symm_apply) b (e.apply_symm_apply b) a
    ).trans (Canon.fundamentalGroup_map_id a)

/-- The sum of links in sum position has, after inversion, the points of the summand of a side on
that side. -/
theorem mem_invSet_carrier_iff {n n' n'' : ℕ} {s c : ℝ}
    {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {l' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
    {l'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n''} {i : Fin n} {i' : Fin n'} {i'' : Fin n''}
    (hc : c < 0) (hcap : ∀ t, c < s * Real.cos t → l' i' t = !₂[Real.cos t, Real.sin t, 0])
    (hside : ∀ t, 0 < s * Real.cos t → 0 < s * (l'' i'' t) 0)
    (hk' : ∀ t, s * Real.cos t ≤ 0 → l i t = l' i' t)
    (hk'' : ∀ t, 0 ≤ s * Real.cos t → l i t = l'' i'' t)
    (hin : ∀ j, j ≠ i' → ∃ j', l j' = l' j)
    (hall : ∀ j, j ≠ i → (∃ j', l' j' = l j) ∨ ∀ t, 0 < s * (l j t) 0)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : s * q 0 ≤ 0) :
    q ∈ invSet l.carrier ↔ q ∈ invSet l'.carrier := by
  refine mem_invSet_iff_of_side (s := s) (fun p hp => ?_) hq
  have hK := mem_range_iff_of_side (k := l i) (k' := l' i') (k'' := l'' i'') hc hcap hside hk'
    hk'' hp
  constructor
  · rintro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hne
    · exact mem_iUnion.2 ⟨i', hK.1 hj⟩
    · rcases hall j hne with ⟨j', he⟩ | hpos
      · exact mem_iUnion.2 ⟨j', he.symm ▸ hj⟩
      · obtain ⟨t, rfl⟩ := hj
        linarith [hpos t]
  · rintro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i' with rfl | hne
    · exact mem_iUnion.2 ⟨i, hK.2 hj⟩
    · obtain ⟨j', he⟩ := hin j hne
      exact mem_iUnion.2 ⟨j', he.symm ▸ hj⟩

end SumGroup

namespace Link

open SumGroup Canon

variable {n₁ n₂ n : ℕ}

/-- A closed curve near a point, read as a curve in the complement of a link, goes over to
itself. -/
theorem isFreelyConj_of_side {s : ℝ} {A B : Set (EuclideanSpace ℝ (Fin 3))} (hA : pole ∈ A)
    (hB : pole ∈ B) {y₁ : ↥(invSet A)ᶜ} {y : ↥(invSet B)ᶜ}
    (F : C(↥(invSet A)ᶜ, ↥(invSet B)ᶜ)) (hF : F y₁ = y)
    (hfix : ∀ p, s * p.1 0 ≤ 0 → (F p).1 = p.1)
    (γ : C(Circle, ↥Aᶜ)) (hγ : ∀ z, s * (γ z).1 0 ≤ 0) (γ' : C(Circle, ↥Bᶜ))
    (hγ' : ∀ z, (γ' z).1 = (γ z).1) {g : FundamentalGroup ↥Aᶜ ((invHomeomorph A hA).symm y₁)}
    (hg : IsFreelyConj γ g) [PathConnectedSpace ↥Aᶜ] :
    IsFreelyConj γ' (FundamentalGroup.map ((invHomeomorph B hB).symm : C(_, ↥Bᶜ)) y
      (FundamentalGroup.mapOfEq F hF (FundamentalGroup.mapOfEq
        (invHomeomorph A hA : C(↥Aᶜ, _)) ((invHomeomorph A hA).apply_symm_apply y₁) g))) := by
  let c : Path (γ 1) ((invHomeomorph A hA).symm y₁) := (PathConnectedSpace.joined _ _).somePath
  have h1 := hg.mapOfEq (invHomeomorph A hA : C(↥Aᶜ, ↥(invSet A)ᶜ)) c
    ((invHomeomorph A hA).apply_symm_apply y₁)
  let c1 := (c.map (invHomeomorph A hA).continuous).cast rfl
    ((invHomeomorph A hA).apply_symm_apply y₁).symm
  have h2 := h1.mapOfEq F c1 hF
  have h3 := h2.map ((invHomeomorph B hB).symm : C(↥(invSet B)ᶜ, ↥Bᶜ))
    ((c1.map F.continuous).cast rfl hF.symm)
  refine cast (congrArg (fun δ => IsFreelyConj δ _) ?_) h3
  ext z : 1
  refine Subtype.ext ?_
  show invert (F (invHomeomorph A hA (γ z))).1 = _
  have hp : (γ z).1 ≠ pole := fun h => (γ z).2 (h ▸ hA)
  rw [hfix, hγ']
  · exact invert_invert hp
  · show s * invert (γ z).1 0 ≤ 0
    rw [invert_apply_zero, ← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hγ z]) (poleDistSq_pos hp).le

/-- **The group of a connected sum of links.**  For three links in sum position the group of the
sum is the pushout of the groups of the summands over a meridian class `ν`, which has a
representative in any given neighbourhood of the point `(0, -1, 0)` and on which the linking
number with the summed component is `±1`; closed curves in `x < 0` and in `x > 0` are carried to
themselves. -/
theorem exists_sumSplit (l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
    (l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂) (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i₁ : Fin n₁} {i₂ : Fin n₂} {i : Fin n} (hpos : IsSumPosition (l₁ i₁) (l₂ i₂) (l i))
    (hl : ∀ j, j ≠ i₁ → (∀ t, (l₁ j t) 0 < 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₁ j)
    (hr : ∀ j, j ≠ i₂ → (∀ t, 0 < (l₂ j t) 0) ∧ ∃ j', j' ≠ i ∧ l j' = l₂ j)
    (hall : ∀ j', j' ≠ i → (∃ j, j ≠ i₁ ∧ l₁ j = l j') ∨ ∃ j, j ≠ i₂ ∧ l₂ j = l j')
    {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ∈ 𝓝 !₂[0, -1, 0]) :
    ∃ (y₁ : l₁.complement) (y₂ : l₂.complement) (y : l.complement)
      (j₁ : FundamentalGroup l₁.complement y₁ →* FundamentalGroup l.complement y)
      (j₂ : FundamentalGroup l₂.complement y₂ →* FundamentalGroup l.complement y)
      (ν₁ : FundamentalGroup l₁.complement y₁) (ν₂ : FundamentalGroup l₂.complement y₂),
      j₁ ν₁ = j₂ ν₂ ∧
      (∀ (G : Type) [Group G] (f₁ : FundamentalGroup l₁.complement y₁ →* G)
        (f₂ : FundamentalGroup l₂.complement y₂ →* G), f₁ ν₁ = f₂ ν₂ →
        ∃ h : FundamentalGroup l.complement y →* G, h.comp j₁ = f₁ ∧ h.comp j₂ = f₂) ∧
      (∀ (γ : C(Circle, l₁.complement)) (γ' : C(Circle, l.complement)),
        (∀ z, (γ z).1 0 < 0) → (∀ z, (γ' z).1 = (γ z).1) →
        ∀ g, IsFreelyConj γ g → IsFreelyConj γ' (j₁ g)) ∧
      (∀ (γ : C(Circle, l₂.complement)) (γ' : C(Circle, l.complement)),
        (∀ z, 0 < (γ z).1 0) → (∀ z, (γ' z).1 = (γ z).1) →
        ∀ g, IsFreelyConj γ g → IsFreelyConj γ' (j₂ g)) ∧
      (∃ γ : C(Circle, l₁.complement), (∀ z, (γ z).1 ∈ N) ∧ IsFreelyConj γ ν₁) ∧
      (∃ γ : C(Circle, l₂.complement), (∀ z, (γ z).1 ∈ N) ∧ IsFreelyConj γ ν₂) ∧
      (∃ γ : C(Circle, l.complement), (∀ z, (γ z).1 ∈ N) ∧ IsFreelyConj γ (j₁ ν₁)) ∧
      (∃ χ : FundamentalGroup l₁.complement y₁ →* Multiplicative ℤ,
        χ ν₁ = Multiplicative.ofAdd 1) ∧
      ∃ χ : FundamentalGroup l₂.complement y₂ →* Multiplicative ℤ,
        χ ν₂ = Multiplicative.ofAdd 1 := by
  obtain ⟨⟨c₁, hc₁, hcap₁, hside₁⟩, ⟨c₂, hc₂, hcap₂, hside₂⟩, hk₂, hk₁⟩ := hpos
  obtain ⟨a₁, ha₁, hL₁⟩ := exists_pos_forall_mem_invSet_iff l₁ i₁ (s := 1) hc₁
    (fun t h => hcap₁ t (by linarith)) (fun t h => by linarith [hside₁ t (by linarith)])
    (fun j hj t => by linarith [(hl j hj).1 t])
  obtain ⟨a₂, ha₂, hL₂⟩ := exists_pos_forall_mem_invSet_iff l₂ i₂ (s := -1) (c := -c₂)
    (by linarith) (fun t h => hcap₂ t (by linarith))
    (fun t h => by linarith [hside₂ t (by linarith)]) (fun j hj t => by linarith [(hr j hj).1 t])
  set a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  have hA1 : ∀ q : EuclideanSpace ℝ (Fin 3), -(2 * a) < q 0 →
      (q ∈ invSet l₁.carrier ↔ q ∈ axisX ∪ {pole}) := fun q hq =>
    hL₁ q (by linarith [min_le_left a₁ a₂])
  have hA2 : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 < 2 * a →
      (q ∈ invSet l₂.carrier ↔ q ∈ axisX ∪ {pole}) := fun q hq =>
    hL₂ q (by linarith [min_le_right a₁ a₂])
  have hA3 : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ≤ 0 →
      (q ∈ invSet l.carrier ↔ q ∈ invSet l₁.carrier) := fun q hq =>
    mem_invSet_carrier_iff (s := 1) (i := i) hc₁ (fun t h => hcap₁ t (by linarith))
      (fun t h => by linarith [hside₂ t (by linarith)])
      (fun t h => hk₁ t (by linarith)) (fun t h => hk₂ t (by linarith))
      (fun j hj => let ⟨j', _, he⟩ := (hl j hj).2; ⟨j', he⟩)
      (fun j hj => (hall j hj).imp (fun ⟨j', _, he⟩ => ⟨j', he⟩)
        fun ⟨j', hj', he⟩ t => by rw [← he]; linarith [(hr j' hj').1 t]) (by linarith)
  have hA4 : ∀ q : EuclideanSpace ℝ (Fin 3), 0 ≤ q 0 →
      (q ∈ invSet l.carrier ↔ q ∈ invSet l₂.carrier) := fun q hq =>
    mem_invSet_carrier_iff (s := -1) (i := i) (c := -c₂) (by linarith)
      (fun t h => hcap₂ t (by linarith)) (fun t h => by linarith [hside₁ t (by linarith)])
      (fun t h => hk₂ t (by linarith)) (fun t h => hk₁ t (by linarith))
      (fun j hj => let ⟨j', _, he⟩ := (hr j hj).2; ⟨j', he⟩)
      (fun j hj => (hall j hj).symm.imp (fun ⟨j', _, he⟩ => ⟨j', he⟩)
        fun ⟨j', hj', he⟩ t => by rw [← he]; linarith [(hl j' hj').1 t]) (by linarith)
  -- the pole lies on the three links
  have hpi : (!₂[Real.cos (π / 2), Real.sin (π / 2), 0] : EuclideanSpace ℝ (Fin 3)) = pole := by
    ext k
    fin_cases k <;> simp [pole]
  have hpole₁ : pole ∈ l₁.carrier :=
    mem_iUnion.2 ⟨i₁, π / 2, by rw [hcap₁ _ (by rw [Real.cos_pi_div_two]; exact hc₁), hpi]⟩
  have hpole₂ : pole ∈ l₂.carrier :=
    mem_iUnion.2 ⟨i₂, π / 2, by rw [hcap₂ _ (by rw [Real.cos_pi_div_two]; exact hc₂), hpi]⟩
  have hpole : pole ∈ l.carrier := mem_iUnion.2 ⟨i, π / 2, by
    rw [hk₁ _ (by rw [Real.cos_pi_div_two]), hcap₁ _ (by rw [Real.cos_pi_div_two]; exact hc₁),
      hpi]⟩
  have hconn : ∀ {k : ℕ} (m : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      PathConnectedSpace ↥m.carrierᶜ := fun m => by
    have := isPathConnected_iff_pathConnectedSpace.1
      (Canon.Link.isPathConnected_complement m.toPeriodOne)
    exact m.complementPeriodOne.surjective.pathConnectedSpace m.complementPeriodOne.continuous
  have := hconn l₁
  have := hconn l₂
  let e₁ := invHomeomorph l₁.carrier hpole₁
  let e₂ := invHomeomorph l₂.carrier hpole₂
  let e := invHomeomorph l.carrier hpole
  have hp₁ : IsPathConnected (invSet l₁.carrier)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.2 (e₁.surjective.pathConnectedSpace e₁.continuous)
  have hp₂ : IsPathConnected (invSet l₂.carrier)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.2 (e₂.surjective.pathConnectedSpace e₂.continuous)
  -- a small radius
  obtain ⟨r, hr, hr1, hrN⟩ := exists_radius hN
  have hm₁ : ∀ ζ : Circle, circlePoint r ζ ∈ (invSet l₁.carrier)ᶜ := fun ζ h =>
    circlePoint_mem_compl_axisX_pole hr hr1 ζ
      ((hA1 _ (by rw [circlePoint_apply_zero]; linarith)).1 h)
  have hm₂ : ∀ ζ : Circle, circlePoint r ζ ∈ (invSet l₂.carrier)ᶜ := fun ζ h =>
    circlePoint_mem_compl_axisX_pole hr hr1 ζ
      ((hA2 _ (by rw [circlePoint_apply_zero]; linarith)).1 h)
  have hm : ∀ ζ : Circle, circlePoint r ζ ∈ (invSet l.carrier)ᶜ := fun ζ h =>
    hm₁ ζ ((hA3 _ (by rw [circlePoint_apply_zero])).1 h)
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hex, -, ⟨F₁, hF₁, hfix₁, rfl⟩, ⟨F₂, hF₂, hfix₂, rfl⟩⟩ :=
    exists_monoidHom_of_sum_sides.{0} ha hr hr1 hA1 hA2 hA3 hA4 hp₁ hp₂
      (meridianLoop _ r hm₁) (fun _ => rfl) (meridianLoop _ r hm₂) (fun _ => rfl)
      (meridianLoop _ r hm) (fun _ => rfl)
  -- the classes in the inverted complements, taken back
  set b₁ : ↥(invSet l₁.carrier)ᶜ := ⟨circlePoint r (Circle.exp (π / 2)), hm₁ _⟩
  set b₂ : ↥(invSet l₂.carrier)ᶜ := ⟨circlePoint r (Circle.exp (π / 2)), hm₂ _⟩
  set b : ↥(invSet l.carrier)ᶜ := ⟨circlePoint r (Circle.exp (π / 2)), hm _⟩
  let T₁ : FundamentalGroup ↥l₁.carrierᶜ (e₁.symm b₁) →*
      FundamentalGroup ↥(invSet l₁.carrier)ᶜ b₁ :=
    FundamentalGroup.mapOfEq (e₁ : C(↥l₁.carrierᶜ, _)) (e₁.apply_symm_apply b₁)
  let T₂ : FundamentalGroup ↥l₂.carrierᶜ (e₂.symm b₂) →*
      FundamentalGroup ↥(invSet l₂.carrier)ᶜ b₂ :=
    FundamentalGroup.mapOfEq (e₂ : C(↥l₂.carrierᶜ, _)) (e₂.apply_symm_apply b₂)
  let S := FundamentalGroup.map (e.symm : C(_, ↥l.carrierᶜ)) b
  let S₁ := FundamentalGroup.map (e₁.symm : C(_, ↥l₁.carrierᶜ)) b₁
  let S₂ := FundamentalGroup.map (e₂.symm : C(_, ↥l₂.carrierᶜ)) b₂
  have hTS₁ : ∀ a, T₁ (S₁ a) = a := mapOfEq_map_symm e₁ b₁
  have hTS₂ : ∀ a, T₂ (S₂ a) = a := mapOfEq_map_symm e₂ b₂
  refine ⟨e₁.symm b₁, e₂.symm b₂, e.symm b, S.comp ((FundamentalGroup.mapOfEq F₁ hF₁).comp T₁),
    S.comp ((FundamentalGroup.mapOfEq F₂ hF₂).comp T₂),
    S₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (meridianLoop _ r hm₁))),
    S₂ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (meridianLoop _ r hm₂))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S (_root_.FundamentalGroup.mapOfEq F₁ hF₁ (T₁ (S₁ _))) =
      S (_root_.FundamentalGroup.mapOfEq F₂ hF₂ (T₂ (S₂ _)))
    rw [hTS₁, hTS₂, hJ₁, hJ₂]
  · intro G _ f₁ f₂ hf
    obtain ⟨h, hh₁, hh₂⟩ := hex G (f₁.comp S₁) (f₂.comp S₂) hf
    set M := _root_.FundamentalGroup.mapOfEq (e : C(↥l.carrierᶜ, ↥(invSet l.carrier)ᶜ))
      (e.apply_symm_apply b)
    have hMS : ∀ a, M (S a) = a := mapOfEq_map_symm e b
    refine ⟨h.comp M, MonoidHom.ext fun x => ?_, MonoidHom.ext fun x => ?_⟩
    · obtain ⟨d, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e₁.symm b₁).2 x
      show h (M (S (_root_.FundamentalGroup.mapOfEq F₁ hF₁ (T₁ (S₁ d))))) = f₁ (S₁ d)
      rw [hMS, hTS₁]
      exact DFunLike.congr_fun hh₁ d
    · obtain ⟨d, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e₂.symm b₂).2 x
      show h (M (S (_root_.FundamentalGroup.mapOfEq F₂ hF₂ (T₂ (S₂ d))))) = f₂ (S₂ d)
      rw [hMS, hTS₂]
      exact DFunLike.congr_fun hh₂ d
  · intro γ γ' hγ hγ' g hg
    exact isFreelyConj_of_side (s := 1) hpole₁ hpole F₁ hF₁
      (fun p hp => hfix₁ p (by linarith)) γ (fun z => (one_mul _).trans_le (hγ z).le) γ' hγ' hg
  · intro γ γ' hγ hγ' g hg
    exact isFreelyConj_of_side (s := -1) hpole₂ hpole F₂ hF₂
      (fun p hp => hfix₂ p (by linarith)) γ
      (fun z => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hγ z).le) γ' hγ' hg
  · obtain ⟨γ, hγ, hγc⟩ := exists_isFreelyConj_meridianLoop hm₁
    have := isPathConnected_iff_pathConnectedSpace.1 hp₁
    exact ⟨(e₁.symm : C(_, ↥l₁.carrierᶜ)).comp γ, fun z => by
      show invert (γ z).1 ∈ N
      rw [hγ]; exact hrN _, hγc.map _ (PathConnectedSpace.joined _ _).somePath⟩
  · obtain ⟨γ, hγ, hγc⟩ := exists_isFreelyConj_meridianLoop hm₂
    have := isPathConnected_iff_pathConnectedSpace.1 hp₂
    exact ⟨(e₂.symm : C(_, ↥l₂.carrierᶜ)).comp γ, fun z => by
      show invert (γ z).1 ∈ N
      rw [hγ]; exact hrN _, hγc.map _ (PathConnectedSpace.joined _ _).somePath⟩
  · obtain ⟨γ, hγ, hγc⟩ := exists_isFreelyConj_meridianLoop hm
    have := hconn l
    have := e.surjective.pathConnectedSpace e.continuous
    refine ⟨(e.symm : C(_, ↥l.carrierᶜ)).comp γ, fun z => ?_, ?_⟩
    · show invert (γ z).1 ∈ N
      rw [hγ]
      exact hrN _
    · show IsFreelyConj _ (S (_root_.FundamentalGroup.mapOfEq F₁ hF₁ (T₁ (S₁ _))))
      rw [hTS₁, hJ₁]
      exact hγc.map _ (PathConnectedSpace.joined _ _).somePath
  · obtain ⟨χ, hχ⟩ := exists_monoidHom_meridianLoop_eq_ofAdd_one
      ((l₁.contDiff i₁).of_le ENat.LEInfty.out) (l₁.periodic i₁) (δ := -c₁) (by linarith)
      (fun t h => hcap₁ t (by linarith [neg_abs_le (Real.cos t)]))
      (fun t h0 => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · linarith [hside₁ t h]
        · have h3 : l₁ i₁ t 0 = Real.cos t := by rw [hcap₁ t (by linarith)]; rfl
          exact hne (h3 ▸ h0)) hr hr1
      (fun ζ h => hm₁ ζ (h.imp id fun h => mem_iUnion.2 ⟨i₁, h⟩))
    let ι : C(↥(invSet l₁.carrier)ᶜ, ↥(invSet (range (l₁ i₁)))ᶜ) :=
      ⟨fun p => ⟨p.1, fun h => p.2 (h.imp id fun h => mem_iUnion.2 ⟨i₁, h⟩)⟩,
        continuous_subtype_val.subtype_mk _⟩
    exact ⟨(χ.comp (FundamentalGroup.map ι b₁)).comp T₁,
      (congrArg (χ.comp (FundamentalGroup.map ι b₁)) (hTS₁ _)).trans hχ⟩
  · obtain ⟨χ, hχ⟩ := exists_monoidHom_meridianLoop_eq_ofAdd_one
      ((l₂.contDiff i₂).of_le ENat.LEInfty.out) (l₂.periodic i₂) hc₂
      (fun t h => hcap₂ t (lt_of_le_of_lt (le_abs_self _) h))
      (fun t h0 => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h3 : l₂ i₂ t 0 = Real.cos t := by rw [hcap₂ t (by linarith)]; rfl
          exact hne (h3 ▸ h0)
        · linarith [hside₂ t h]) hr hr1
      (fun ζ h => hm₂ ζ (h.imp id fun h => mem_iUnion.2 ⟨i₂, h⟩))
    let ι : C(↥(invSet l₂.carrier)ᶜ, ↥(invSet (range (l₂ i₂)))ᶜ) :=
      ⟨fun p => ⟨p.1, fun h => p.2 (h.imp id fun h => mem_iUnion.2 ⟨i₂, h⟩)⟩,
        continuous_subtype_val.subtype_mk _⟩
    exact ⟨(χ.comp (FundamentalGroup.map ι b₂)).comp T₂,
      (congrArg (χ.comp (FundamentalGroup.map ι b₂)) (hTS₂ _)).trans hχ⟩

end Link

end Knot

end
