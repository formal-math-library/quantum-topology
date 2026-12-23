/-
Tests for elementary cobordisms.
-/
import Canon.Bordism.ElementaryCobordism
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.MorseSurfaceBottom

/-!
# Tests for `BordismB.IsElementaryCobordism`
-/

namespace BordismB

namespace ElementaryCobordismSanity

open scoped Manifold ContDiff
open Set Filter Topology

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **The normalised form.**  A Morse function adapted to a bordism, with values in `[0, 1]`,
which has at most one critical point shows that the bordism is an elementary cobordism: the
source's interval `[a, b]` may be taken to be `[0, 1]`. -/
theorem isElementaryCobordism_of_adaptedMorseFunction {W : BordismB M N}
    (f : AdaptedMorseFunction W)
    (h : {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x}.Subsingleton) :
    W.IsElementaryCobordism :=
  ⟨0, 1, f.toFun, one_pos, f.contMDiff_toFun, f.mem_Icc, f.preimage_zero, f.preimage_one,
    fun x hx => ⟨f.isInteriorPoint x hx, f.nondegenerate x hx⟩, h⟩

/-- A Morse function on a surface cobordism, with values in `[a, b]` and normalised along the
collars, which has at most one critical point shows that the surface is an elementary
cobordism. -/
theorem isElementaryCobordism_of_isMorseOn {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : W.carrier → ℝ} {a b : ℝ} (h : IsMorseOn W f a b)
    (hc : (criticalSet W f).Subsingleton) : W.IsElementaryCobordism := by
  refine ⟨a, b, f, h.lt, h.contMDiff, h.apply_mem_Icc, ?_, ?_, fun x hx => ⟨?_, h.nondegenerate x hx⟩,
    hc⟩
  · ext x
    exact ⟨fun hx => h.mem_image_inCollar_of_apply_eq hx,
      by rintro ⟨p, hp, rfl⟩; exact h.apply_inCollar_of_eq_zero hp⟩
  · ext x
    exact ⟨fun hx => h.mem_image_outCollar_of_apply_eq hx,
      by rintro ⟨p, hp, rfl⟩; exact h.apply_outCollar_of_eq_zero hp⟩
  · exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right
      (h.not_mem_boundary_of_mem_criticalSet hx)

/-- **The cylinder is elementary**: the cylinder over a closed oriented `1`-manifold has a Morse
function without critical points. -/
theorem isElementaryCobordism_cylinder (M : ClosedOrientedManifold 1) :
    (cylinder M).IsElementaryCobordism := by
  obtain ⟨F, hF, hc⟩ := exists_isMorseOn_cylinder M (a := 0) (t := 1) one_pos
  exact isElementaryCobordism_of_isMorseOn hF (by rw [hc]; exact subsingleton_empty)

/-- **The disc is elementary**: the disc, a cobordism from the empty manifold to the circle, has
a Morse function whose only critical point is a minimum. -/
theorem isElementaryCobordism_disc : disc.IsElementaryCobordism := by
  obtain ⟨F, p, hF, hc, -⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  exact isElementaryCobordism_of_isMorseOn hF (by rw [hc]; exact subsingleton_singleton)

/-- **The cap is elementary**: the disc read from the circle to the empty manifold has a Morse
function whose only critical point is a maximum. -/
theorem isElementaryCobordism_cap : cap.IsElementaryCobordism := by
  obtain ⟨F, p, hF, hc, -⟩ :=
    exists_isMorseOn_cap (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  exact isElementaryCobordism_of_isMorseOn hF (by rw [hc]; exact subsingleton_singleton)

/-- **The pair of pants is elementary**: it has a Morse function whose only critical point is a
saddle. -/
theorem isElementaryCobordism_pants : pants.IsElementaryCobordism := by
  obtain ⟨F, p, σ, hF, hc, -⟩ :=
    exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  exact isElementaryCobordism_of_isMorseOn hF (by rw [hc]; exact subsingleton_singleton)

/-- **The reversed pair of pants is elementary.** -/
theorem isElementaryCobordism_copants : copants.IsElementaryCobordism := by
  obtain ⟨F, p, hF, hc, -⟩ :=
    exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  exact isElementaryCobordism_of_isMorseOn hF (by rw [hc]; exact subsingleton_singleton)

/-- **A pair of pants beside a cylinder is elementary**: the disjoint union of the pair of pants
with the cylinder over a closed oriented `1`-manifold has a Morse function with one critical
point, the saddle of the pair of pants. -/
theorem isElementaryCobordism_pants_sum_cylinder (L : ClosedOrientedManifold 1) :
    (pants.sum (cylinder L)).IsElementaryCobordism := by
  obtain ⟨F, p, σ, hF, hc, -⟩ :=
    exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨G, hG, hcG⟩ := exists_isMorseOn_cylinder L (a := 0) (t := 1) one_pos
  refine isElementaryCobordism_of_isMorseOn (hF.sum hG) ?_
  rw [criticalSet_sum hF hG, hc, hcG, image_empty, union_empty, image_singleton]
  exact subsingleton_singleton

/-- **The bordism without points is elementary**, in every dimension: every function on it is a
Morse function without critical points. -/
theorem isElementaryCobordism_emptyBordism (M N : ClosedOrientedManifold m) [IsEmpty M.carrier]
    [IsEmpty N.carrier] : (emptyBordism M N).IsElementaryCobordism :=
  ⟨0, 1, fun _ => 0, one_pos, fun x => isEmptyElim x, fun x => isEmptyElim x,
    Subsingleton.elim _ _, Subsingleton.elim _ _, fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩

/-- **A lowest point is critical.**  Let `f` be a smooth function on a bordism which takes only
the values `a` and `b` at boundary points, and let `S` be a set of points, both open and closed,
on which `f` stays above `a` and which has a point below `b`.  Then `f` has a critical point in
`S`, at which it takes its least value on `S`. -/
theorem exists_isCriticalPoint_forall_le (W : BordismB M N) {f : W.carrier → ℝ} {a b : ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hbd : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x → f x = a ∨ f x = b)
    {S : Set W.carrier} (hS : IsClopen S) (hq : ∃ q ∈ S, f q < b) (hSa : ∀ x ∈ S, a < f x) :
    ∃ x ∈ S, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ∧ ∀ y ∈ S, f x ≤ f y := by
  obtain ⟨q, hqS, hqb⟩ := hq
  obtain ⟨x, hxS, hmin⟩ :=
    hS.isClosed.isCompact.exists_isMinOn ⟨q, hqS⟩ hf.continuous.continuousOn
  refine ⟨x, hxS, ?_, fun y hy => hmin hy⟩
  have hxb : f x < b := (hmin hqS).trans_lt hqb
  have hxa : a < f x := hSa x hxS
  have hint : (𝓡∂ (m + 1)).IsInteriorPoint x := by
    rcases (𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · rcases hbd x h with h' | h' <;> linarith
  exact Manifold.isCriticalPoint_of_isLocalMin hint (hf.mdifferentiableAt (by simp))
    (Filter.eventually_of_mem (hS.isOpen.mem_nhds hxS) fun y hy => hmin hy)

/-- **A highest point is critical.**  Under the hypotheses of
`exists_isCriticalPoint_forall_le` with the two values exchanged, `f` has a critical point in
`S` at which it takes its greatest value on `S`. -/
theorem exists_isCriticalPoint_forall_ge (W : BordismB M N) {f : W.carrier → ℝ} {a b : ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hbd : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x → f x = a ∨ f x = b)
    {S : Set W.carrier} (hS : IsClopen S) (hq : ∃ q ∈ S, a < f q) (hSb : ∀ x ∈ S, f x < b) :
    ∃ x ∈ S, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ∧ ∀ y ∈ S, f y ≤ f x := by
  obtain ⟨q, hqS, hqa⟩ := hq
  obtain ⟨x, hxS, hx, hmin⟩ := exists_isCriticalPoint_forall_le W (f := fun y => a + b - f y)
    (a := a) (b := b) (contMDiff_const.sub hf)
    (fun x hx => by rcases hbd x hx with h | h <;> [right; left] <;> rw [h] <;> ring)
    hS ⟨q, hqS, by linarith⟩ (fun x hx => by linarith [hSb x hx])
  exact ⟨x, hxS, (Manifold.isCriticalPoint_const_sub_iff (a + b)).1 hx,
    fun y hy => by linarith [hmin y hy]⟩

/-- The values of a Morse function on a cobordism at the boundary points are the two end
values. -/
theorem eq_or_eq_of_isBoundaryPoint (W : BordismB M N) {f : W.carrier → ℝ} {a b : ℝ}
    (ha : f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0})
    (hb : f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0}) (x : W.carrier)
    (hx : (𝓡∂ (m + 1)).IsBoundaryPoint x) : f x = a ∨ f x = b := by
  have hx' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hx
  rw [W.boundary_eq, ← ha, ← hb] at hx'
  exact hx'

/-- **A closed manifold with a point is not elementary.**  On a bordism between two empty
manifolds which has a point, a Morse function has a lowest and a highest point, both critical;
were they one point, the function would be constant, and a critical point of a constant function
is degenerate. -/
theorem not_isElementaryCobordism_of_isEmpty_of_nonempty (W : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty W.carrier] : ¬ W.IsElementaryCobordism := by
  rintro ⟨a, b, f, hab, hf, hIcc, ha, hb, hcrit, hsub⟩
  have hne_a : ∀ x, a < f x := fun x => lt_of_le_of_ne (hIcc x).1 fun h => by
    have hx : x ∈ f ⁻¹' {a} := h.symm
    rw [ha] at hx
    obtain ⟨p, -, -⟩ := hx
    exact isEmptyElim p.2
  have hne_b : ∀ x, f x < b := fun x => lt_of_le_of_ne (hIcc x).2 fun h => by
    have hx : x ∈ f ⁻¹' {b} := h
    rw [hb] at hx
    obtain ⟨p, -, -⟩ := hx
    exact isEmptyElim p.2
  have hbd := eq_or_eq_of_isBoundaryPoint W ha hb
  obtain ⟨q⟩ := ‹Nonempty W.carrier›
  obtain ⟨x₀, -, hx₀, hmin⟩ := exists_isCriticalPoint_forall_le W hf hbd isClopen_univ
    ⟨q, mem_univ q, hne_b q⟩ fun x _ => hne_a x
  obtain ⟨x₁, -, hx₁, hmax⟩ := exists_isCriticalPoint_forall_ge W hf hbd isClopen_univ
    ⟨q, mem_univ q, hne_a q⟩ fun x _ => hne_b x
  obtain rfl : x₀ = x₁ := hsub hx₀ hx₁
  have hfun : f = fun _ => f x₀ :=
    funext fun y => le_antisymm (hmax y (mem_univ y)) (hmin y (mem_univ y))
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (m + 1)))
  obtain ⟨v, hv⟩ := (hcrit x₀ hx₀).2.exists_chartHessian_ne_zero (hcrit x₀ hx₀).1 hu
  apply hv
  rw [hfun]
  simp [Manifold.chartHessianB, Function.comp_def]

/-- **The sphere is not elementary**, in every dimension: as a bordism from the empty manifold
to itself, the unit sphere has no Morse function with fewer than two critical points. -/
theorem not_isElementaryCobordism_sphere (m : ℕ) : ¬ (sphere m).IsElementaryCobordism :=
  not_isElementaryCobordism_of_isEmpty_of_nonempty _

/-- **The torus is not elementary.** -/
theorem not_isElementaryCobordism_torusBordism : ¬ CircleWitness.torusBordism.IsElementaryCobordism :=
  not_isElementaryCobordism_of_isEmpty_of_nonempty _

/-- **Two discs are not elementary.**  A Morse function on the disjoint union of two discs, a
bordism from the empty manifold to two circles, has a critical point in each disc, where it is
least on that disc; so it has at least two critical points. -/
theorem not_isElementaryCobordism_disc_sum_disc : ¬ (disc.sum disc).IsElementaryCobordism := by
  rintro ⟨a, b, f, hab, hf, hIcc, ha, hb, hcrit, hsub⟩
  have hne_a : ∀ x, a < f x := fun x => lt_of_le_of_ne (hIcc x).1 fun h => by
    have hx : x ∈ f ⁻¹' {a} := h.symm
    rw [ha] at hx
    obtain ⟨p, -, -⟩ := hx
    rcases p.2 with e | e <;> exact isEmptyElim e
  have hbd := eq_or_eq_of_isBoundaryPoint (disc.sum disc) ha hb
  have key : ∀ t : EuclideanHalfSpace 1 × (circle.sum circle).carrier, t.1.1 0 ≠ 0 →
      f ((disc.sum disc).outCollar t) < b := by
    intro t ht
    refine lt_of_le_of_ne (hIcc _).2 fun h => ?_
    have hx : (disc.sum disc).outCollar t ∈ f ⁻¹' {b} := h
    rw [hb] at hx
    obtain ⟨p, hp, hpt⟩ := hx
    rw [(disc.sum disc).injective_outCollar hpt] at hp
    exact ht hp
  have h1 : (Manifold.halfLineMk 1).1 0 ≠ 0 := by
    simp [Manifold.halfLineMk]
  obtain ⟨x, ⟨x', rfl⟩, hx, -⟩ := exists_isCriticalPoint_forall_le (disc.sum disc) hf hbd
    (S := range Sum.inl) ⟨isClosed_range_inl, isOpen_range_inl⟩
    ⟨(disc.sum disc).outCollar (Manifold.halfLineMk 1, Sum.inl (1 : Circle)),
      ⟨disc.outCollar (Manifold.halfLineMk 1, (1 : Circle)), rfl⟩, key _ h1⟩ fun x _ => hne_a x
  obtain ⟨y, ⟨y', rfl⟩, hy, -⟩ := exists_isCriticalPoint_forall_le (disc.sum disc) hf hbd
    (S := range Sum.inr) ⟨isClosed_range_inr, isOpen_range_inr⟩
    ⟨(disc.sum disc).outCollar (Manifold.halfLineMk 1, Sum.inr (1 : Circle)),
      ⟨disc.outCollar (Manifold.halfLineMk 1, (1 : Circle)), rfl⟩, key _ h1⟩ fun x _ => hne_a x
  exact Sum.inl_ne_inr (hsub hx hy)

/-- **Elementary cobordisms form a class of morphisms.**  A bordism equivalent to an elementary
cobordism (diffeomorphic to it by an orientation-preserving diffeomorphism which respects the
collars near the boundary) is an elementary cobordism: a Morse function is carried along the
diffeomorphism, with the same number of critical points. -/
theorem isElementaryCobordism_of_equiv {W W' : BordismB M N} (h : W.Equiv W')
    (hW : W.IsElementaryCobordism) : W'.IsElementaryCobordism := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  obtain ⟨a, b, f, hab, hf, hIcc, ha, hb, hcrit, hsub⟩ := hW
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ.symm y :=
    fun y => ψ.symm.isLocalDiffeomorph y
  have hc : ∀ y, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ ψ.symm) y ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f (ψ.symm y) := fun y =>
    Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc y)
      (hf.mdifferentiableAt (by simp))
  refine ⟨a, b, f ∘ ψ.symm, hab, hf.comp ψ.symm.contMDiff, fun x => hIcc _, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      have hy' : ψ.symm y ∈ f ⁻¹' {a} := hy
      rw [ha] at hy'
      obtain ⟨p, hp, hpy⟩ := hy'
      refine ⟨p, hp, ?_⟩
      rw [← hin p (by rw [show p.1.1 0 = 0 from hp]; exact hε), hpy, ψ.apply_symm_apply]
    · rintro ⟨p, hp, rfl⟩
      have hp' : W.inCollar p ∈ f ⁻¹' {a} := by
        rw [ha]
        exact ⟨p, hp, rfl⟩
      rw [← hin p (by rw [show p.1.1 0 = 0 from hp]; exact hε)]
      simpa using hp'
  · ext y
    constructor
    · intro hy
      have hy' : ψ.symm y ∈ f ⁻¹' {b} := hy
      rw [hb] at hy'
      obtain ⟨p, hp, hpy⟩ := hy'
      refine ⟨p, hp, ?_⟩
      rw [← hout p (by rw [show p.1.1 0 = 0 from hp]; exact hε'), hpy, ψ.apply_symm_apply]
    · rintro ⟨p, hp, rfl⟩
      have hp' : W.outCollar p ∈ f ⁻¹' {b} := by
        rw [hb]
        exact ⟨p, hp, rfl⟩
      rw [← hout p (by rw [show p.1.1 0 = 0 from hp]; exact hε')]
      simpa using hp'
  · intro y hy
    obtain ⟨hint, hnd⟩ := hcrit _ ((hc y).1 hy)
    have hint' : (𝓡∂ (m + 1)).IsInteriorPoint y := ((hloc y).isInteriorPoint_iff (by simp)).2 hint
    exact ⟨hint', (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc y)
      (Filter.Eventually.of_forall fun z => hf z) hint' hint).2 hnd⟩
  · intro y hy y' hy'
    exact ψ.symm.injective (hsub ((hc y).1 hy) ((hc y').1 hy'))

end ElementaryCobordismSanity

end BordismB
