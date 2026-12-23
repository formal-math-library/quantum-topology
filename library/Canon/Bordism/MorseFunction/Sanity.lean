import Canon.Bordism.MorseFunction
import Canon.Bordism.Morse.Sanity
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorseSlicing

/-!
# Tests for Morse functions on a cobordism

* The Morse functions on a cobordism `W` are the functions of the adapted Morse functions
  `BordismB.AdaptedMorseFunction W`; hence every cobordism between closed oriented
  one-manifolds has a Morse function.
* First properties: a Morse function is continuous, the boundary of the cobordism is the union
  of its level sets at `0` and at `1`, its values lie strictly between `0` and `1` exactly at the
  interior points, its critical points are interior points, each level contains at most one
  critical point, the index of a critical point is at most `2`, and `1 - f` is a Morse function
  on the reversed cobordism.
* Examples: the height function of a cylinder, which has no critical point, and the function
  `(1 + ‖z‖²) / 2` on a disc, which has exactly one critical point, of index `0`.
* Functions on a nonempty cylinder that are not Morse functions on it: constants, the height
  read downwards, half the height, `(1 + t) / 2`, the function `3 t² - 2 t³` of the height `t`
  (critical on the boundary) and the function `4 (t - 1/2)³ + 1/2` (degenerate critical points).
-/

namespace BordismB

namespace MorseFunctionSanity

open scoped Manifold ContDiff

section General

variable {S₀ S₁ : ClosedOrientedManifold 1} {W : BordismB S₀ S₁} {f : W.carrier → ℝ}

/-- The Morse functions on a cobordism are the functions of the adapted Morse functions on it:
for these the critical points are asked to be interior points, which amounts to the critical
values being neither `0` nor `1`, and there are finitely many of them by compactness. -/
theorem isMorseFunction_iff_exists_adaptedMorseFunction :
    IsMorseFunction W f ↔ ∃ F : AdaptedMorseFunction W, F.toFun = f := by
  constructor
  · rintro ⟨hsm, hIcc, h0, h1, -, hnd, hinj, hne⟩
    refine ⟨⟨f, hsm, h0, h1, hIcc, hnd, fun x hx => ?_, hinj⟩, rfl⟩
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hi | hb
    · exact hi
    · have hb' : x ∈ (𝓡∂ 2).boundary W.carrier := hb
      rw [W.boundary_eq, ← h0, ← h1] at hb'
      rcases hb' with hb' | hb'
      · exact absurd hb' (hne x hx).1
      · exact absurd hb' (hne x hx).2
  · rintro ⟨F, rfl⟩
    exact ⟨F.contMDiff_toFun, F.mem_Icc, F.preimage_zero, F.preimage_one,
      F.finite_setOf_isCriticalPoint, F.nondegenerate, F.injOn, fun x hx =>
        ⟨(F.apply_mem_Ioo_of_isCriticalPoint hx).1.ne',
          (F.apply_mem_Ioo_of_isCriticalPoint hx).2.ne⟩⟩

/-- Every cobordism between closed oriented one-manifolds has a Morse function. -/
theorem exists_isMorseFunction (W : BordismB S₀ S₁) :
    ∃ f : W.carrier → ℝ, IsMorseFunction W f := by
  obtain ⟨F⟩ := nonempty_adaptedMorseFunction W
  exact ⟨F.toFun, isMorseFunction_iff_exists_adaptedMorseFunction.2 ⟨F, rfl⟩⟩

/-- A Morse function on a cobordism is continuous. -/
theorem continuous_of_isMorseFunction (h : IsMorseFunction W f) : Continuous f :=
  h.1.continuous

/-- The boundary of the cobordism is the union of the level sets of a Morse function at `0` and
at `1`. -/
theorem boundary_eq_preimage_of_isMorseFunction (h : IsMorseFunction W f) :
    (𝓡∂ 2).boundary W.carrier = f ⁻¹' {0} ∪ f ⁻¹' {1} := by
  rw [W.boundary_eq, h.2.2.1, h.2.2.2.1]

/-- A Morse function on a cobordism takes its values strictly between `0` and `1` exactly at the
interior points of the cobordism. -/
theorem apply_mem_Ioo_iff_of_isMorseFunction (h : IsMorseFunction W f) (x : W.carrier) :
    f x ∈ Set.Ioo (0 : ℝ) 1 ↔ (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨F, rfl⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact MorseSanity.apply_mem_Ioo_iff F x

/-- The critical points of a Morse function on a cobordism are interior points. -/
theorem isInteriorPoint_of_isCriticalPoint (h : IsMorseFunction W f) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f x) : (𝓡∂ 2).IsInteriorPoint x :=
  (apply_mem_Ioo_iff_of_isMorseFunction h x).1
    ⟨lt_of_le_of_ne (h.2.1 x).1 (Ne.symm (h.2.2.2.2.2.2.2 x hx).1),
      lt_of_le_of_ne (h.2.1 x).2 (h.2.2.2.2.2.2.2 x hx).2⟩

/-- Each level of a Morse function on a cobordism contains at most one critical point. -/
theorem subsingleton_critical_level (h : IsMorseFunction W f) (c : ℝ) :
    {x | Manifold.IsCriticalPoint (𝓡∂ 2) f x ∧ f x = c}.Subsingleton :=
  fun _ hx _ hy => h.2.2.2.2.2.2.1 hx.1 hy.1 (hx.2.trans hy.2.symm)

/-- The index of a critical point of a Morse function on a cobordism, the number of negative
eigenvalues of the Hessian, is one of `0`, `1`, `2`. -/
theorem morseIndex_le_two_of_isMorseFunction (_ : IsMorseFunction W f) {x : W.carrier}
    (_ : Manifold.IsCriticalPoint (𝓡∂ 2) f x) : Manifold.morseIndexB (𝓡∂ 2) f x ≤ 2 := by
  have h := Manifold.morseIndex_le_finrank (I := 𝓡∂ 2) f x
  simpa using h

/-- If `f` is a Morse function on the cobordism `W` from `S₀` to `S₁`, then `1 - f` is a Morse
function on the reversed cobordism, from `S₁` to `S₀`. -/
theorem isMorseFunction_reverse (h : IsMorseFunction W f) :
    IsMorseFunction W.reverse (fun x => 1 - f x) := by
  obtain ⟨F, rfl⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact isMorseFunction_iff_exists_adaptedMorseFunction.2 ⟨MorseSanity.reverseMorse F, rfl⟩

end General

section Cylinder

variable (M : ClosedOrientedManifold 1)

/-- The height function `(t, x) ↦ t` of the cylinder `[0, 1] × M` is a Morse function on the
cylinder. -/
theorem isMorseFunction_cylinderHeight : IsMorseFunction (cylinder M) (cylinderHeight M) :=
  isMorseFunction_iff_exists_adaptedMorseFunction.2 ⟨MorseSanity.cylinderMorse M, rfl⟩

/-- The height function of a cylinder has no critical point. -/
theorem not_isCriticalPoint_cylinderHeight (x : (cylinder M).carrier) :
    ¬ Manifold.IsCriticalPoint (𝓡∂ 2) (cylinderHeight M) x :=
  BordismB.not_isCriticalPoint_cylinderHeight M x

/-- A constant function on a nonempty cylinder is not a Morse function on it. -/
theorem not_isMorseFunction_const [Nonempty M.carrier] (c : ℝ) :
    ¬ IsMorseFunction (cylinder M) (fun _ => c) := fun h => by
  obtain ⟨F, hF⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact MorseSanity.not_exists_adaptedMorseFunction_const M c ⟨F, fun x => congrFun hF x⟩

/-- The height function of a nonempty cylinder read downwards, `1 - t`, is not a Morse function
on the cylinder: its zero set is the outgoing end. -/
theorem not_isMorseFunction_one_sub_cylinderHeight [Nonempty M.carrier] :
    ¬ IsMorseFunction (cylinder M) (fun x => 1 - cylinderHeight M x) := fun h => by
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  have hx : (cylinder M).inCollar (Manifold.halfLineMk 0, y) ∈
      (fun x => 1 - cylinderHeight M x) ⁻¹' {0} := by
    rw [h.2.2.1]
    exact ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  have h0 : (cylinder M).inCollar (Manifold.halfLineMk 0, y) ∈ cylinderHeight M ⁻¹' {0} := by
    rw [cylinderHeight_preimage_zero]
    exact ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  have hx' : 1 - cylinderHeight M ((cylinder M).inCollar (Manifold.halfLineMk 0, y)) = 0 := hx
  have h0' : cylinderHeight M ((cylinder M).inCollar (Manifold.halfLineMk 0, y)) = 0 := h0
  rw [h0'] at hx'
  norm_num at hx'

/-- Half the height function of a nonempty cylinder is not a Morse function on it: it does not
reach the value `1` on the outgoing end. -/
theorem not_isMorseFunction_half [Nonempty M.carrier] :
    ¬ IsMorseFunction (cylinder M) (fun x => cylinderHeight M x / 2) := fun h => by
  obtain ⟨F, hF⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact MorseSanity.not_exists_adaptedMorseFunction_half M ⟨F, fun x => congrFun hF x⟩

/-- The function `(1 + t) / 2` of the height `t` of a nonempty cylinder is not a Morse function
on it, although it is smooth without critical points and takes the value `1` exactly on the
outgoing end: it does not vanish on the incoming end. -/
theorem not_isMorseFunction_half_add [Nonempty M.carrier] :
    ¬ IsMorseFunction (cylinder M) (fun x => (1 + cylinderHeight M x) / 2) := fun h => by
  obtain ⟨F, hF⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact MorseSanity.not_exists_adaptedMorseFunction_half_add M ⟨F, fun x => congrFun hF x⟩

/-- The function `3 t² - 2 t³` of the height `t` of a nonempty cylinder is not a Morse function
on it, although it is smooth with the right level sets at `0` and `1`: the points of the
boundary are critical, with critical values `0` and `1`. -/
theorem not_isMorseFunction_smoothstep [Nonempty M.carrier] :
    ¬ IsMorseFunction (cylinder M)
      (fun x => 3 * cylinderHeight M x ^ 2 - 2 * cylinderHeight M x ^ 3) := fun h => by
  obtain ⟨F, hF⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact MorseSanity.not_exists_adaptedMorseFunction_smoothstep M ⟨F, fun x => congrFun hF x⟩

/-- The function `4 (t - 1/2)³ + 1/2` of the height `t` of a nonempty cylinder is not a Morse
function on it, although it is smooth with the right level sets at `0` and `1`: the points at
height `1/2` are critical and the Hessian vanishes there. -/
theorem not_isMorseFunction_cubic [Nonempty M.carrier] :
    ¬ IsMorseFunction (cylinder M)
      (fun x => 4 * (cylinderHeight M x - 1 / 2) ^ 3 + 1 / 2) := fun h => by
  obtain ⟨F, hF⟩ := isMorseFunction_iff_exists_adaptedMorseFunction.1 h
  exact MorseSanity.not_exists_adaptedMorseFunction_cubic M ⟨F, fun x => congrFun hF x⟩

end Cylinder

section Disc

/-- On a cobordism `W` from the empty one-manifold to the circle with the standard disc model
`ι`, the function `x ↦ (1 + ‖ι x‖²) / 2` is a Morse function: it is `1` exactly on the boundary
circle and it is never `0`.  Its critical points are the points over the centre of the disc,
and the index there is `0`. -/
theorem isMorseFunction_disc {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) :
    IsMorseFunction W (fun x => (1 + ‖ι x‖ ^ 2) / 2) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 2) / 2) x ↔ ι x = 0) ∧
      ∀ x, ι x = 0 → Manifold.morseIndexB (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 2) / 2) x = 0 :=
  ⟨isMorseFunction_iff_exists_adaptedMorseFunction.2 ⟨MorseSanity.discMorse h, rfl⟩,
    isCriticalPoint_half_norm_sq_iff h, fun _ h0 => morseIndex_half_norm_sq_of_isStandardDisc h h0⟩

/-- Some cobordism from the empty one-manifold to the circle, a disc, has a Morse function with
exactly one critical point, of index `0`. -/
theorem exists_isMorseFunction_disc :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle) (f : W.carrier → ℝ) (c : W.carrier),
      IsMorseFunction W f ∧ (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f x ↔ x = c) ∧
        Manifold.morseIndexB (𝓡∂ 2) f c = 0 := by
  obtain ⟨W, ι, h⟩ := exists_isStandardDisc
  obtain ⟨c, hc⟩ : ∃ c, ι c = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  obtain ⟨hM, hcrit, hidx⟩ := isMorseFunction_disc h
  exact ⟨W, _, c, hM, fun x => (hcrit x).trans
    ⟨fun hx => h.1.1 (hx.trans hc.symm), fun hx => hx ▸ hc⟩, hidx c hc⟩

end Disc

end MorseFunctionSanity

end BordismB
