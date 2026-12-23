/-
The covering of the total space of a locally trivial map to the circle by the product of the
line and a fibre.
-/
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.Unwrapping

/-!
# The covering by the product of the line and the fibre

Let `f : N → S¹` be the mapping torus of a homeomorphism of its fibre `F` through `x₀`: an
unwrapping `Φ` identifies the fibre product of `f` with `Circle.exp` with `ℝ × F`.  Followed by
the projection of the fibre product to `N`, and with the line shifted so that `0` lies over
`f x₀`, this gives a covering map `q : ℝ × F → N` over the exponential.  It is the identity on
`{0} × F` and maps every slice `{s} × F` bijectively onto the fibre of `f` over
`f x₀ · exp s`.

## Main results

* `Topology.CircleBundle.IsUnwrapping.lineCover`: the map `q`.
* `Topology.CircleBundle.IsUnwrapping.exists_cover`: its properties.
* `Topology.CircleBundle.exists_cover_of_bundle`: the same for a locally trivial map and a
  point of `N`.
-/

open Set Bundle Topology Real

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N] {f : C(N, Circle)} {x₀ : N}
  {Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀})} {h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})}

/-- The shift of the line by `c` on the product of the line and a space. -/
def shiftLine (F : Type*) [TopologicalSpace F] (c : ℝ) : ℝ × F ≃ₜ ℝ × F :=
  (Homeomorph.addRight c).prodCongr (Homeomorph.refl F)

/-- The shift of the line by `c` sends `(r, y)` to `(r + c, y)`. -/
@[simp]
theorem shiftLine_apply (F : Type*) [TopologicalSpace F] (c : ℝ) (a : ℝ × F) :
    shiftLine F c a = (a.1 + c, a.2) :=
  rfl

/-- The covering of `N` by the product of the line and the fibre `F` of `f` through `x₀` that
an unwrapping `Φ` gives: the point `(s, y)` is sent to the point of `N` under the point of the
unwrapped space that `Φ` sends to `(s + arg (f x₀), y)`. -/
noncomputable def IsUnwrapping.lineCover (_ : IsUnwrapping f x₀ Φ h) :
    C(ℝ × ↥(f ⁻¹' {f x₀}), N) :=
  (unwrappedProj f).comp
    ((Φ.symm : C(ℝ × ↥(f ⁻¹' {f x₀}), Unwrapped f)).comp
      (shiftLine ↥(f ⁻¹' {f x₀}) (Complex.arg (f x₀ : ℂ)) :
        C(ℝ × ↥(f ⁻¹' {f x₀}), ℝ × ↥(f ⁻¹' {f x₀}))))

/-- The value of the map `q` at `(s, y)`: the point of `N` under the point of the unwrapped
space that `Φ` sends to `(s + arg (f x₀), y)`. -/
theorem IsUnwrapping.lineCover_apply (hΦ : IsUnwrapping f x₀ Φ h) (a : ℝ × ↥(f ⁻¹' {f x₀})) :
    hΦ.lineCover a = (Φ.symm (a.1 + Complex.arg (f x₀ : ℂ), a.2)).1.1 :=
  rfl

/-- The second coordinate of the point of the unwrapped space that `Φ` sends to `(r, y)`
is `r`. -/
theorem IsUnwrapping.snd_symm_apply (hΦ : IsUnwrapping f x₀ Φ h) (r : ℝ)
    (y : ↥(f ⁻¹' {f x₀})) : (Φ.symm (r, y)).1.2 = r := by
  rw [← hΦ.fst_apply, Φ.apply_symm_apply]

/-- The map `q` is a covering map. -/
theorem IsUnwrapping.isCoveringMap_lineCover (hΦ : IsUnwrapping f x₀ Φ h) :
    IsCoveringMap hΦ.lineCover :=
  (isCoveringMap_unwrappedProj f).comp_homeomorph
    ((shiftLine ↥(f ⁻¹' {f x₀}) (Complex.arg (f x₀ : ℂ))).trans Φ.symm)

/-- The map `q` lies over the exponential: `f (q (s, y)) = f x₀ · exp s`. -/
theorem IsUnwrapping.map_lineCover (hΦ : IsUnwrapping f x₀ Φ h) (a : ℝ × ↥(f ⁻¹' {f x₀})) :
    f (hΦ.lineCover a) = f x₀ * Circle.exp a.1 := by
  rw [hΦ.lineCover_apply, (Φ.symm (a.1 + Complex.arg (f x₀ : ℂ), a.2)).2, hΦ.snd_symm_apply,
    Circle.exp_add, Circle.exp_arg, mul_comm]

/-- The map `q` is the identity on the slice `{0} × F`. -/
theorem IsUnwrapping.lineCover_zero (hΦ : IsUnwrapping f x₀ Φ h) (y : ↥(f ⁻¹' {f x₀})) :
    hΦ.lineCover (0, y) = y := by
  rw [hΦ.lineCover_apply]
  simp only [zero_add]
  exact hΦ.symm_arg y

/-- The map `q` is injective on every slice `{s} × F`. -/
theorem IsUnwrapping.lineCover_injective (hΦ : IsUnwrapping f x₀ Φ h) (s : ℝ)
    (y y' : ↥(f ⁻¹' {f x₀})) (hy : hΦ.lineCover (s, y) = hΦ.lineCover (s, y')) : y = y' := by
  rw [hΦ.lineCover_apply, hΦ.lineCover_apply] at hy
  have e : Φ.symm (s + Complex.arg (f x₀ : ℂ), y) = Φ.symm (s + Complex.arg (f x₀ : ℂ), y') :=
    Subtype.ext (Prod.ext hy ((hΦ.snd_symm_apply _ _).trans (hΦ.snd_symm_apply _ _).symm))
  exact (Prod.ext_iff.1 (Φ.symm.injective e)).2

/-- The map `q` sends the slice `{s} × F` onto the fibre of `f` over `f x₀ · exp s`. -/
theorem IsUnwrapping.exists_lineCover_eq (hΦ : IsUnwrapping f x₀ Φ h) (x : N) (s : ℝ)
    (hx : f x = f x₀ * Circle.exp s) : ∃ y, hΦ.lineCover (s, y) = x := by
  have hp : f x = Circle.exp (s + Complex.arg (f x₀ : ℂ)) := by
    rw [hx, Circle.exp_add, Circle.exp_arg, mul_comm]
  refine ⟨(Φ ⟨(x, s + Complex.arg (f x₀ : ℂ)), hp⟩).2, ?_⟩
  rw [hΦ.lineCover_apply]
  have e : (s + Complex.arg (f x₀ : ℂ), (Φ ⟨(x, s + Complex.arg (f x₀ : ℂ)), hp⟩).2) =
      Φ ⟨(x, s + Complex.arg (f x₀ : ℂ)), hp⟩ :=
    Prod.ext (hΦ.fst_apply ⟨(x, s + Complex.arg (f x₀ : ℂ)), hp⟩).symm rfl
  rw [e, Φ.symm_apply_apply]

/-- **The covering by the product of the line and the fibre.**  Let `f : N → S¹` have an
unwrapping `Φ` with fibre `F = f⁻¹(f x₀)`.  Then `N` is covered by `ℝ × F`: there is a covering
map `q` over the exponential, `f (q (s, y)) = f x₀ · exp s`, that is the identity on the slice
`{0} × F` and is bijective from each slice `{s} × F` onto the fibre of `f` over
`f x₀ · exp s`. -/
theorem IsUnwrapping.exists_cover (hΦ : IsUnwrapping f x₀ Φ h) :
    ∃ q : C(ℝ × ↥(f ⁻¹' {f x₀}), N), IsCoveringMap q ∧
      (∀ a, f (q a) = f x₀ * Circle.exp a.1) ∧ (∀ y, q (0, y) = y) ∧
      (∀ s y y', q (s, y) = q (s, y') → y = y') ∧
      ∀ x s, f x = f x₀ * Circle.exp s → ∃ y, q (s, y) = x :=
  ⟨hΦ.lineCover, hΦ.isCoveringMap_lineCover, hΦ.map_lineCover, hΦ.lineCover_zero,
    hΦ.lineCover_injective, hΦ.exists_lineCover_eq⟩

/-- A locally trivial map `f : N → S¹` is covered by the product of the line and its fibre
through a point `x₀`: a covering map `q : ℝ × f⁻¹(f x₀) → N` over the exponential that is the
identity on the slice at `0` and bijective from each slice onto a fibre of `f`. -/
theorem exists_cover_of_bundle_point (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) :
    ∃ q : C(ℝ × ↥(f ⁻¹' {f x₀}), N), IsCoveringMap q ∧
      (∀ a, f (q a) = f x₀ * Circle.exp a.1) ∧ (∀ y, q (0, y) = y) ∧
      (∀ s y y', q (s, y) = q (s, y') → y = y') ∧
      ∀ x s, f x = f x₀ * Circle.exp s → ∃ y, q (s, y) = x := by
  obtain ⟨Φ, h, hΦ⟩ := exists_isUnwrapping f hf x₀
  exact hΦ.exists_cover

/-- A locally trivial map to the circle with an empty fibre has an empty total space: the
image is open and closed in the circle, which is connected. -/
theorem isEmpty_of_isEmpty_fibre (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (b₀ : Circle)
    (hb₀ : IsEmpty ↥(f ⁻¹' {b₀})) : IsEmpty N := by
  have hconn : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hopen : IsOpen (range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨e, he⟩ := hf (f x)
    refine Filter.mem_of_superset (e.open_baseSet.mem_nhds he) fun b' hb' => ?_
    exact ⟨e.toPartialHomeomorph.symm (b', ⟨x, rfl⟩), e.proj_symm_apply' hb'⟩
  have hclosed : IsClosed (range f) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro b hb
    obtain ⟨e, he⟩ := hf b
    refine Filter.mem_of_superset (e.open_baseSet.mem_nhds he) ?_
    rintro _ hb' ⟨x', rfl⟩
    exact hb ⟨(e x').2.1, (e x').2.2⟩
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h0 | h1
  · exact ⟨fun x => (h0 ▸ mem_range_self x : f x ∈ (∅ : Set Circle))⟩
  · obtain ⟨x, hx⟩ := (h1 ▸ mem_univ b₀ : b₀ ∈ range f)
    exact (hb₀.false ⟨x, hx⟩).elim

/-- **The covering by the product of the line and a fibre**, for a locally trivial map
`f : N → S¹` and any point `b₀` of the circle: a covering map `q : ℝ × f⁻¹(b₀) → N` over the
exponential, `f (q (s, y)) = b₀ · exp s`, that is the identity on the slice `{0} × f⁻¹(b₀)` and
bijective from each slice `{s} × f⁻¹(b₀)` onto the fibre of `f` over `b₀ · exp s`. -/
theorem exists_cover_of_bundle (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (b₀ : Circle) :
    ∃ q : C(ℝ × ↥(f ⁻¹' {b₀}), N), IsCoveringMap q ∧ (∀ a, f (q a) = b₀ * Circle.exp a.1) ∧
      (∀ y, q (0, y) = y) ∧ (∀ s y y', q (s, y) = q (s, y') → y = y') ∧
      ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x := by
  by_cases hb : ∃ x₀, f x₀ = b₀
  · obtain ⟨x₀, rfl⟩ := hb
    exact exists_cover_of_bundle_point f hf x₀
  · have hF : IsEmpty ↥(f ⁻¹' {b₀}) := ⟨fun y => hb ⟨y.1, y.2⟩⟩
    have hN : IsEmpty N := isEmpty_of_isEmpty_fibre f hf b₀ hF
    refine ⟨⟨fun a => isEmptyElim a.2, continuous_iff_continuousAt.2 fun a => isEmptyElim a.2⟩,
      IsCoveringMap.of_isEmpty _, fun a => isEmptyElim a.2, fun y => isEmptyElim y,
      fun _ y => isEmptyElim y, fun x => isEmptyElim x⟩

end Topology.CircleBundle
