/-
Tests for multiplicative line bundles over a groupoid.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidLineBundle
import Canon.Lemmas.FiniteGauge.CocycleLineBundle

/-!
# Tests for `CategoryTheory.Groupoid.MultiplicativeLineBundle`

* the unit vector of a multiplicative line bundle has norm one and is the only two-sided unit, so
  the field `unit` carries no choice; the gluing of two nonzero vectors is nonzero;
* a unit frame `s` of a bundle has structure constants `c (f, g)` of norm one which form a
  `2`-cocycle, normalised when `s` is the unit on identities; conversely every normalised
  circle-valued `2`-cocycle is the family of structure constants of `ofCocycle`;
* examples: the trivial bundle, and the Pauli lines over `ℤ/2 × ℤ/2` acting on itself by
  conjugation, whose gluing is not symmetric;
* the central extension by the circle which a bundle is: its morphisms over `f` are the unit
  vectors of `L_f`, closed under the gluing, each with a unique inverse; the circle acts on them
  freely and transitively, compatibly with the gluing; for the Pauli lines the unit vectors `1`
  over `(1, 0)` and `(0, 1)` anticommute;
* non-examples: the constants `2`, and a normalised `2`-cochain on `ℤ/3` which is not a cocycle,
  are not the structure constants of any bundle;
* over a group, seen as a groupoid with one object, the lines and the gluing are a multiplicative
  line bundle over the group in the sense of `_root_.MultiplicativeLineBundle`.
-/

namespace GroupoidLineBundleSanity

open CategoryTheory TensorProduct

universe u₂ v₂ w

section General

variable {N : Type u₂} [Groupoid.{v₂} N] (K : Groupoid.MultiplicativeLineBundle.{u₂, v₂, w} N)

/-- The unit vector of a multiplicative line bundle has norm one. -/
theorem norm_unit (X : N) : ‖K.unit X‖ = 1 := by
  have : Nontrivial (K.line (𝟙 X)) :=
    Module.nontrivial_of_finrank_eq_succ (K.line (𝟙 X)).finrank_eq_one
  have h := congrArg norm (K.mul_unit_left (𝟙 X) (K.unit X))
  rw [K.norm_mul] at h
  have h0 : K.unit X ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := exists_ne (0 : K.line (𝟙 X))
    exact ha (by rw [← K.mul_unit_left (𝟙 X) a, h0, zero_tmul, map_zero])
  have hpos := norm_pos_iff.2 h0
  nlinarith

/-- The unit is the only left unit for the gluing on the line over an identity: the field `unit`
is determined by the lines and the gluing. -/
theorem eq_unit_of_mul_left (X : N) (u : K.line (𝟙 X))
    (hu : ∀ a : K.line (𝟙 X), K.mul (Category.id_comp (𝟙 X)) (u ⊗ₜ a) = a) : u = K.unit X := by
  rw [← hu (K.unit X)]
  exact (K.mul_unit_right (𝟙 X) u).symm

/-- The gluing of two nonzero vectors is nonzero. -/
theorem mul_tmul_ne_zero {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    {a : K.line f} {b : K.line g} (ha : a ≠ 0) (hb : b ≠ 0) : K.mul e (a ⊗ₜ b) ≠ 0 := by
  rw [← norm_ne_zero_iff, K.norm_mul]
  exact mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

/-- The structure constants of a unit frame have norm one. -/
theorem norm_structureConstant (s : ∀ {X Y : N} (f : X ⟶ Y), K.line f)
    (hs : ∀ {X Y : N} (f : X ⟶ Y), ‖s f‖ = 1) (c : ∀ {X Y Z : N}, (X ⟶ Y) → (Y ⟶ Z) → ℂ)
    (hc : ∀ {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h),
      K.mul e (s f ⊗ₜ s g) = c f g • s h)
    {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) : ‖c f g‖ = 1 := by
  have h := congrArg norm (hc f g (f ≫ g) rfl)
  rw [K.norm_mul, hs, hs, norm_smul, hs, mul_one, mul_one] at h
  exact h.symm

/-- The structure constants of a unit frame form a `2`-cocycle: this is the associativity of the
gluing. -/
theorem structureConstant_cocycle (s : ∀ {X Y : N} (f : X ⟶ Y), K.line f)
    (hs : ∀ {X Y : N} (f : X ⟶ Y), ‖s f‖ = 1) (c : ∀ {X Y Z : N}, (X ⟶ Y) → (Y ⟶ Z) → ℂ)
    (hc : ∀ {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h),
      K.mul e (s f ⊗ₜ s g) = c f g • s h)
    {W X Y Z : N} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    c f g * c (f ≫ g) h = c g h * c f (g ≫ h) := by
  have key := K.mul_assoc (rfl : f ≫ g = f ≫ g) (rfl : g ≫ h = g ≫ h)
    (rfl : (f ≫ g) ≫ h = (f ≫ g) ≫ h) (Category.assoc f g h).symm (s f) (s g) (s h)
  rw [hc f g _ rfl, hc g h _ rfl, ← smul_tmul', tmul_smul, map_smul, map_smul, hc _ h _ rfl,
    hc f _ _ (Category.assoc f g h).symm, smul_smul, smul_smul] at key
  have h0 : s ((f ≫ g) ≫ h) ≠ 0 := norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero)
  exact smul_left_injective ℂ h0 key

/-- The structure constants are normalised when the frame is the unit on identities. -/
theorem structureConstant_id (s : ∀ {X Y : N} (f : X ⟶ Y), K.line f)
    (hs : ∀ {X Y : N} (f : X ⟶ Y), ‖s f‖ = 1) (hu : ∀ X : N, s (𝟙 X) = K.unit X)
    (c : ∀ {X Y Z : N}, (X ⟶ Y) → (Y ⟶ Z) → ℂ)
    (hc : ∀ {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h),
      K.mul e (s f ⊗ₜ s g) = c f g • s h)
    {X Y : N} (f : X ⟶ Y) : c (𝟙 X) f = 1 ∧ c f (𝟙 Y) = 1 := by
  have h0 : s f ≠ 0 := norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero)
  have h₁ := hc (𝟙 X) f f (Category.id_comp f)
  have h₂ := hc f (𝟙 Y) f (Category.comp_id f)
  rw [hu, K.mul_unit_left] at h₁
  rw [hu, K.mul_unit_right] at h₂
  exact ⟨(smul_left_injective ℂ h0 (h₁.symm.trans (one_smul ℂ _).symm)),
    (smul_left_injective ℂ h0 (h₂.symm.trans (one_smul ℂ _).symm))⟩

end General

section Examples

open Groupoid.MultiplicativeLineBundle

variable {N : Type u₂} [Groupoid.{v₂} N]

/-- The bundle of a normalised circle-valued `2`-cocycle `c`: every line is `ℂ`, and the gluing
over `f ≫ g = h` is `a ⊗ b ↦ c (f, g) a b`.  So `c` is the family of structure constants of its
unit frame `1`: every normalised circle-valued `2`-cocycle comes from a bundle. -/
theorem ofCocycle_mul (c : CircleCocycle N) {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (a b : ℂ) : (ofCocycle c).mul e (a ⊗ₜ[ℂ] b) = (c.1 f g : ℂ) * (a * b) :=
  rfl

/-- The unit of the bundle of a cocycle is `1 ∈ ℂ`. -/
theorem ofCocycle_unit (c : CircleCocycle N) (X : N) : (ofCocycle c).unit X = (1 : ℂ) :=
  rfl

/-- Example: in the trivial bundle the gluing is the product of `ℂ`. -/
theorem trivial_mul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (a b : ℂ) :
    (trivial N).mul e (a ⊗ₜ[ℂ] b) = a * b := by
  change ((1 : Circle) : ℂ) * (a * b) = a * b
  rw [Circle.coe_one, one_mul]

/-- Example (the Pauli lines over `ℤ/2 × ℤ/2` acting on itself by conjugation): the gluing of
`L⟨x, g₁⟩ ⊗ L⟨g₁ x g₁⁻¹, g₂⟩` is the product of `ℂ` times the sign `(-1) ^ (g₁₂ g₂₁)`. -/
theorem pauli_mul {x y z : ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2))} (f : x ⟶ y)
    (g : y ⟶ z) (a b : ℂ) :
    pauli.mul (f := f) (g := g) rfl (a ⊗ₜ[ℂ] b) =
      ((pauliSign (arrow f) (arrow g) : ℤ) : ℂ) * (a * b) := by
  change (signCircle (pauliSign (arrow f) (arrow g)) : ℂ) * (a * b) = _
  congr 1
  rcases Int.units_eq_one_or (pauliSign (arrow f) (arrow g)) with h | h <;> rw [h]
  · simp
  · rw [signCircle_neg_one]
    simp

/-- The Pauli gluing is not symmetric: for the group elements `(1, 0)` and `(0, 1)` the sign is `1`
in one order and `-1` in the other. -/
theorem pauliSign_ne :
    pauliSign (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1 ∧
      pauliSign (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) = -1 := by
  decide

end Examples

section UnitVectors

variable {N : Type u₂} [Groupoid.{v₂} N] (K : Groupoid.MultiplicativeLineBundle.{u₂, v₂, w} N)

/-- The morphisms of the central extension `Ĝ` over `f` are the unit vectors of `L_f`, composed by
the gluing: the gluing of two unit vectors is a unit vector. -/
theorem norm_mul_tmul_eq_one {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    {a : K.line f} {b : K.line g} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖K.mul e (a ⊗ₜ b)‖ = 1 := by
  rw [K.norm_mul, ha, hb, one_mul]

/-- Condition (ii) of a central extension: the composition of unit vectors is compatible with the
action of the scalars, `(λ · a) ∘ (μ · b) = (λ μ) · (a ∘ b)`. -/
theorem mul_smul_tmul_smul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (z w : ℂ) (a : K.line f) (b : K.line g) :
    K.mul e ((z • a) ⊗ₜ (w • b)) = (z * w) • K.mul e (a ⊗ₜ b) := by
  rw [smul_tmul_smul, map_smul]

/-- Condition (i) of a central extension: the circle acts freely and transitively on the unit
vectors of every line. For unit vectors `a`, `b` of `L_f` exactly one `z` of norm one has
`b = z • a`. -/
theorem existsUnique_circle_smul_eq {X Y : N} (f : X ⟶ Y) {a b : K.line f} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : ∃! z : Circle, b = (z : ℂ) • a := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' a ha0).1 (K.line f).finrank_eq_one b
  have hc : ‖c‖ = 1 := by rwa [norm_smul, ha, mul_one] at hb
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, rfl, fun z hz => ?_⟩
  exact Circle.ext (smul_left_injective ℂ ha0 hz).symm

/-- Inverses in `Ĝ`: a unit vector `a` of `L_f` has exactly one right inverse for the gluing, a
vector `b` of the line of the inverse morphism with `a ∘ b` the unit; it is a unit vector. -/
theorem existsUnique_mul_eq_unit {X Y : N} (f : X ⟶ Y) {a : K.line f} (ha : ‖a‖ = 1) :
    ∃! b : K.line (Groupoid.inv f), K.mul (Groupoid.comp_inv f) (a ⊗ₜ b) = K.unit X ∧ ‖b‖ = 1 := by
  let φ : K.line (Groupoid.inv f) →ₗ[ℂ] K.line (𝟙 X) :=
    (K.mul (Groupoid.comp_inv f)).toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ a
  have hinj : Function.Injective φ := by
    intro b b' hb
    have h0 : ‖K.mul (Groupoid.comp_inv f) (a ⊗ₜ (b - b'))‖ = 0 := by
      rw [tmul_sub, map_sub]
      exact norm_eq_zero.2 (sub_eq_zero.2 hb)
    rw [K.norm_mul, ha, one_mul] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have : FiniteDimensional ℂ (K.line (Groupoid.inv f)) :=
    Module.finite_of_finrank_eq_succ (K.line _).finrank_eq_one
  have : FiniteDimensional ℂ (K.line (𝟙 X)) :=
    Module.finite_of_finrank_eq_succ (K.line _).finrank_eq_one
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ)
    (((K.line _).finrank_eq_one).trans (K.line _).finrank_eq_one.symm)).1 hinj (K.unit X)
  have hb' : K.mul (Groupoid.comp_inv f) (a ⊗ₜ b) = K.unit X := hb
  have hb1 : ‖b‖ = 1 := by
    have h := congrArg norm hb'
    rwa [K.norm_mul, ha, one_mul, norm_unit] at h
  exact ⟨b, ⟨hb', hb1⟩, fun b' hb'' => hinj (hb''.1.trans hb'.symm)⟩

end UnitVectors

section PauliUnitVectors

open Groupoid.MultiplicativeLineBundle

/-- In the groupoid of the abelian group `ℤ/2 × ℤ/2` acting on itself by conjugation, every group
element `g` is a morphism `⟨x, g⟩ : x ⟶ x` at every object `x`. -/
theorem exists_arrow_eq (x : ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)))
    (g : Multiplicative (ZMod 2 × ZMod 2)) : ∃ f : x ⟶ x, arrow f = g :=
  ⟨⟨ConjAct.toConjAct g, by
    change ConjAct.toConjAct g • x.back = x.back
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, mul_comm, inv_mul_cancel_left]⟩, rfl⟩

/-- Example (the central extension for the Pauli lines): at an object `x`, the unit vectors `1`
over the morphisms `⟨x, (1, 0)⟩` and `⟨x, (0, 1)⟩` compose to `1` in one order and to `-1` in the
other, as the Pauli matrices do. The vertex groups of the extension are not abelian, although
those of the groupoid are. -/
theorem pauli_mul_one_tmul_one {x : ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2))}
    (f g : x ⟶ x) (hf : arrow f = Multiplicative.ofAdd (1, 0))
    (hg : arrow g = Multiplicative.ofAdd (0, 1)) :
    pauli.mul (f := f) (g := g) rfl ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) ∧
      pauli.mul (f := g) (g := f) rfl ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (-1 : ℂ) := by
  rw [pauli_mul, pauli_mul, hf, hg, pauliSign_ne.1, pauliSign_ne.2]
  norm_num
  exact ⟨rfl, rfl⟩

end PauliUnitVectors

section NonExamples

/-- Non-example: the constants `2` are not the structure constants of a unit frame of a bundle. -/
theorem not_structureConstant_two {N : Type u₂} [Groupoid.{v₂} N] [Nonempty N]
    (K : Groupoid.MultiplicativeLineBundle.{u₂, v₂, w} N) :
    ¬ ∃ s : ∀ {X Y : N} (f : X ⟶ Y), K.line f, (∀ {X Y : N} (f : X ⟶ Y), ‖s f‖ = 1) ∧
      ∀ {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h),
        K.mul e (s f ⊗ₜ s g) = (2 : ℂ) • s h := by
  rintro ⟨s, hs, hc⟩
  obtain ⟨X⟩ := ‹Nonempty N›
  have h := norm_structureConstant K s hs (fun _ _ => 2) hc (𝟙 X) (𝟙 X)
  norm_num at h

/-- A normalised `2`-cochain on `ℤ/3` which is not a cocycle: `-1` at `(1, 1)` and `1` elsewhere. -/
def cochain (f g : Multiplicative (ZMod 3)) : ℂ :=
  if f.toAdd = 1 ∧ g.toAdd = 1 then -1 else 1

/-- Non-example: the cochain `cochain` on `ℤ/3` is not the family of structure constants of a
unit frame of a bundle over `ℤ/3`, although it is normalised and of norm one. -/
theorem not_structureConstant_cochain
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} (SingleObj (Multiplicative (ZMod 3)))) :
    ¬ ∃ s : ∀ {X Y : SingleObj (Multiplicative (ZMod 3))} (f : X ⟶ Y), K.line f,
      (∀ {X Y : SingleObj (Multiplicative (ZMod 3))} (f : X ⟶ Y), ‖s f‖ = 1) ∧
      ∀ {X Y Z : SingleObj (Multiplicative (ZMod 3))} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
        (e : f ≫ g = h), K.mul e (s f ⊗ₜ s g) = cochain f g • s h := by
  rintro ⟨s, hs, hc⟩
  have h := structureConstant_cocycle K s hs (fun f g => cochain f g) hc
    (W := SingleObj.star _) (X := SingleObj.star _) (Y := SingleObj.star _)
    (Z := SingleObj.star _) (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3))
    (Multiplicative.ofAdd (2 : ZMod 3))
  have e₁ : cochain (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3)) = -1 :=
    if_pos (by decide)
  have e₂ : cochain (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3))
      (Multiplicative.ofAdd (2 : ZMod 3)) = 1 := if_neg (by decide)
  have e₃ : cochain (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (2 : ZMod 3)) = 1 :=
    if_neg (by decide)
  have e₄ : cochain (Multiplicative.ofAdd (1 : ZMod 3))
      (Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3)) = 1 :=
    if_neg (by decide)
  change cochain _ _ * cochain (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3))
    _ = cochain _ _ * cochain _ (Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3))
    at h
  rw [e₁, e₂, e₃, e₄] at h
  norm_num at h

end NonExamples

end GroupoidLineBundleSanity
