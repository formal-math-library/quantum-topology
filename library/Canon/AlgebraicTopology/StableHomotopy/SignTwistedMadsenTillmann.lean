import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann

/-!
# The Thom spectrum `MTĤ_n^{(σ-1)}`

For a symmetry type `(H_n, ρ_n)` with extended symmetry group `Ĥ_n` and
`ρ̂_n : Ĥ_n → {±1} × O(n)`, Freed–Hopkins (8.45) write `MTĤ_n^{(σ-1)}` for the Thom spectrum
`Thom(BĤ_n; -ρ̂_n + σ - 1)` of the virtual bundle `-V + σ - 1` over the classifying space of
`Ĥ_n`, where `V` is the vector bundle of the component of `ρ̂_n` in `O(n)` and `σ` is the line
bundle of its component in `{±1}`. This file constructs it in the Grassmannian model.

## The construction

Let a group `Γ` act on a space `P`, on `ℝⁿ` through `ρ : Γ → O(n)` and on `ℝ` through a sign
`ε : Γ → {±1}`. Over the Stiefel–Borel space `X_q = (P × V_n(ℝ^q)) / Γ` of
`Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann` there are the complement bundle `Q_q`,
of rank `q - n`, and the line bundle `σ`. The Thom spaces of the bundles `Q_q ⊕ σ` make up the
Thom spectrum of `-V + σ` over `P / Γ`, and its desuspension is the Thom spectrum of
`-V + σ - 1`.

## Main definitions

* `SequentialSpectrum.desuspension X`: the spectrum `X` with its degrees shifted up by one.
* `StiefelThom.SignDisc P q n`: the unit disc bundle of `Q_q ⊕ σ` over `P × V_n(ℝ^q)`;
  `StiefelThom.SignSpace ε ρ P q`: the Thom space of `Q_q ⊕ σ` over `X_q`;
  `StiefelThom.signSpectrum ε ρ P`: the spectrum of these Thom spaces.
* `SymmetryType.Stabilization.signTwistedMadsenTillmann T k`: the spectrum `MTĤ_m^{(σ-1)}` for
  `m = n + k`.
-/

open Matrix
open scoped unitInterval

universe u

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u})

/-- The spaces of the desuspension of a spectrum by a shift: a point in degree `0` and the space
`X_q` in degree `q + 1`. -/
def desuspensionSpace : ℕ → Type u
  | 0 => PUnit
  | q + 1 => X.space q

instance : ∀ q, TopologicalSpace (X.desuspensionSpace q)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | q + 1 => X.top q

/-- The base points of the desuspension of a spectrum by a shift. -/
def desuspensionBase : ∀ q, X.desuspensionSpace q
  | 0 => PUnit.unit
  | q + 1 => X.base q

/-- The structure maps of the desuspension of a spectrum by a shift: the constant map from the
point in degree `0`, and the structure map of `X_q` in degree `q + 1`. -/
def desuspensionStructMap : ∀ q, C(I × X.desuspensionSpace q, X.desuspensionSpace (q + 1))
  | 0 => ContinuousMap.const _ (X.base 0)
  | q + 1 => X.structMap q

/-- The desuspension `Σ⁻¹X` of a spectrum by a shift of degrees: its `0`-th space is a point and
its `(q + 1)`-st space is `X_q`, with the structure maps of `X`. -/
def desuspension : SequentialSpectrum.{u} where
  space := X.desuspensionSpace
  base := X.desuspensionBase
  structMap := X.desuspensionStructMap
  structMap_zero q x := by
    cases q with
    | zero => rfl
    | succ q => exact X.structMap_zero q x
  structMap_one q x := by
    cases q with
    | zero => rfl
    | succ q => exact X.structMap_one q x
  structMap_base q t := by
    cases q with
    | zero => rfl
    | succ q => exact X.structMap_base q t

end SequentialSpectrum

namespace StiefelThom

variable {Γ : Type} [Group Γ] {n q : ℕ} {P : Type}

/-- The unit disc bundle of the sum of the complement bundle and a line over `P × V_n(ℝ^q)`: the
quadruples `(p, A, v, t)` of a point `p` of `P`, an orthonormal frame `A` of `n` vectors of
`ℝ^q`, a vector `v` of `ℝ^q` orthogonal to the frame and a real number `t`, the coordinate of the
line, with `|v|² + t² ≤ 1`. -/
def SignDisc (P : Type) (q n : ℕ) : Type :=
  {y : Disc P true q 0 n × ℝ // y.1.1.2.2 ⬝ᵥ y.1.1.2.2 + y.2 ^ 2 ≤ 1}

instance [TopologicalSpace P] : TopologicalSpace (SignDisc P q n) :=
  instTopologicalSpaceSubtype

namespace SignDisc

/-- The point `p` of `P` of a point `(p, A, v, t)` of the disc bundle. -/
def point (y : SignDisc P q n) : P :=
  y.1.1.1.1

/-- The frame `A` of a point `(p, A, v, t)` of the disc bundle: the matrix whose `n` columns are
the vectors of the frame. -/
def frame (y : SignDisc P q n) : Matrix (Fin q ⊕ Fin 0) (Fin n) ℝ :=
  y.1.1.1.2.1

/-- The vector `v` of a point `(p, A, v, t)` of the disc bundle. -/
def vector (y : SignDisc P q n) : Fin q ⊕ Fin 0 → ℝ :=
  y.1.1.1.2.2

/-- The coordinate `t` of the line of a point `(p, A, v, t)` of the disc bundle. -/
def lineCoord (y : SignDisc P q n) : ℝ :=
  y.1.2

/-- The square length `|v|² + t²` of the vector `(v, t)` of a point `(p, A, v, t)`. -/
def sqNorm (y : SignDisc P q n) : ℝ :=
  y.vector ⬝ᵥ y.vector + y.lineCoord ^ 2

/-- The action of `Γ` on the disc bundle, through `ρ : Γ → O(n)` on the frames and through the
sign `ε : Γ → {±1}` on the line: `γ • (p, A, v, t) = (γ • p, A ρ(γ)⁻¹, v, ε(γ) t)`. -/
def smul (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P] (γ : Γ)
    (y : SignDisc P q n) : SignDisc P q n :=
  ⟨(Disc.smul ρ γ y.1.1, ((ε γ : ℤ) : ℝ) * y.1.2), by
    have h : ((ε γ : ℤ) : ℝ) * ((ε γ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (ε γ) with h | h <;> simp [h]
    have h2 : (((ε γ : ℤ) : ℝ) * y.1.2) ^ 2 = y.1.2 ^ 2 := by
      rw [mul_pow, pow_two ((ε γ : ℤ) : ℝ), h, one_mul]
    change y.1.1.1.2.2 ⬝ᵥ y.1.1.1.2.2 + (((ε γ : ℤ) : ℝ) * y.1.2) ^ 2 ≤ 1
    rw [h2]
    exact y.2⟩

theorem smul_one (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P]
    (y : SignDisc P q n) : smul ε ρ 1 y = y := by
  refine Subtype.ext (Prod.ext (Disc.smul_one ρ y.1.1) ?_)
  change ((ε 1 : ℤ) : ℝ) * y.1.2 = y.1.2
  simp

theorem smul_mul (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P] (γ δ : Γ)
    (y : SignDisc P q n) : smul ε ρ (γ * δ) y = smul ε ρ γ (smul ε ρ δ y) := by
  refine Subtype.ext (Prod.ext (Disc.smul_mul ρ γ δ y.1.1) ?_)
  change ((ε (γ * δ) : ℤ) : ℝ) * y.1.2 = ((ε γ : ℤ) : ℝ) * (((ε δ : ℤ) : ℝ) * y.1.2)
  rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc]

theorem sqNorm_smul (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P] (γ : Γ)
    (y : SignDisc P q n) : sqNorm (smul ε ρ γ y) = sqNorm y := by
  have h : ((ε γ : ℤ) : ℝ) * ((ε γ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (ε γ) with h | h <;> simp [h]
  change y.1.1.1.2.2 ⬝ᵥ y.1.1.1.2.2 + (((ε γ : ℤ) : ℝ) * y.1.2) ^ 2 = _
  rw [mul_pow, pow_two ((ε γ : ℤ) : ℝ), h, one_mul]
  rfl

/-- The point over the same point of `P × V_n(ℝ^q)` in the disc bundle one level up, at the
height `s = 2 t - 1` of the new coordinate:
`(p, A, v, t') ↦ (p, A, (√(1 - s²) v, s), √(1 - s²) t')`. -/
noncomputable def raise (t : I) (y : SignDisc P q n) : SignDisc P (q + 1) n :=
  ⟨(Disc.raise t y.1.1, √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2), by
    have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
    change (Disc.raise t y.1.1).1.2.2 ⬝ᵥ (Disc.raise t y.1.1).1.2.2 +
      (√(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2) ^ 2 ≤ 1
    rw [Disc.raise_dotProduct, mul_pow, Real.sq_sqrt ht]
    nlinarith [y.2]⟩

theorem raise_smul (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P] (t : I)
    (γ : Γ) (y : SignDisc P q n) : raise t (smul ε ρ γ y) = smul ε ρ γ (raise t y) :=
  Subtype.ext (Prod.ext (Disc.raise_smul ρ t γ y.1.1) (mul_left_comm _ _ _))

/-- The square length of the vector of a raised point, for `s = 2 t - 1`:
`(1 - s²) (|v|² + t'²) + s²`. -/
theorem sqNorm_raise (t : I) (y : SignDisc P q n) :
    sqNorm (raise t y) = (1 - (2 * (t : ℝ) - 1) ^ 2) * sqNorm y + (2 * (t : ℝ) - 1) ^ 2 := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  change (Disc.raise t y.1.1).1.2.2 ⬝ᵥ (Disc.raise t y.1.1).1.2.2 +
    (√(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2) ^ 2 = _
  rw [Disc.raise_dotProduct, mul_pow, Real.sq_sqrt ht]
  change _ = (1 - (2 * (t : ℝ) - 1) ^ 2) * (y.1.1.1.2.2 ⬝ᵥ y.1.1.1.2.2 + y.1.2 ^ 2) + _
  ring

theorem continuous_raise [TopologicalSpace P] :
    Continuous fun p : I × SignDisc P q n => raise p.1 p.2 := by
  have hval : Continuous fun p : I × SignDisc P q n => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun p : I × SignDisc P q n => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk ((Disc.continuous_raise.comp
    (continuous_fst.prodMk hval.fst)).prodMk ?_) _
  exact (Real.continuous_sqrt.comp (by fun_prop)).mul hval.snd

end SignDisc

/-- The points of the disc bundle, with a base point added, that become the base point of the
Thom space: the added point and the vectors of length one. -/
def IsSignCollapsed : SignDisc P q n ⊕ Unit → Prop :=
  Sum.elim (fun y => y.sqNorm = 1) fun _ => True

/-- The relation on the disc bundle with a base point added whose classes are the points of the
Thom space: two points are related when both are collapsed or when they lie in one orbit
of `Γ`. -/
def SignRel (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P]
    (a b : SignDisc P q n ⊕ Unit) : Prop :=
  (IsSignCollapsed a ∧ IsSignCollapsed b) ∨ ∃ γ : Γ, Sum.map (SignDisc.smul ε ρ γ) id a = b

theorem isSignCollapsed_map_smul (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ)
    [MulAction Γ P] (γ : Γ) (a : SignDisc P q n ⊕ Unit) :
    IsSignCollapsed (Sum.map (SignDisc.smul ε ρ γ) id a) ↔ IsSignCollapsed a := by
  rcases a with y | u
  · change (SignDisc.smul ε ρ γ y).sqNorm = 1 ↔ y.sqNorm = 1
    rw [SignDisc.sqNorm_smul]
  · exact Iff.rfl

theorem signRel_equivalence (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P] :
    Equivalence (SignRel ε ρ : SignDisc P q n ⊕ Unit → SignDisc P q n ⊕ Unit → Prop) where
  refl a := Or.inr ⟨1, by rcases a with y | u <;> simp [SignDisc.smul_one]⟩
  symm := by
    rintro a b (h | ⟨γ, rfl⟩)
    · exact Or.inl h.symm
    · refine Or.inr ⟨γ⁻¹, ?_⟩
      rcases a with y | u
      · simp [← SignDisc.smul_mul, SignDisc.smul_one]
      · rfl
  trans := by
    rintro a b d (h | ⟨γ, rfl⟩) (h' | ⟨δ, rfl⟩)
    · exact Or.inl ⟨h.1, h'.2⟩
    · exact Or.inl ⟨h.1, (isSignCollapsed_map_smul ε ρ δ b).2 h.2⟩
    · exact Or.inl ⟨(isSignCollapsed_map_smul ε ρ γ a).1 h'.1, h'.2⟩
    · refine Or.inr ⟨δ * γ, ?_⟩
      rcases a with y | u
      · simp [SignDisc.smul_mul]
      · rfl

/-- The equivalence relation on the disc bundle with a base point added whose quotient is the
Thom space. -/
def signSetoid (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (P : Type) [MulAction Γ P]
    (q : ℕ) : Setoid (SignDisc P q n ⊕ Unit) :=
  ⟨SignRel ε ρ, signRel_equivalence ε ρ⟩

/-- The Thom space of the bundle `Q_q ⊕ σ` over the Stiefel–Borel space
`X_q = (P × V_n(ℝ^q)) / Γ`, where `Q_q` is the complement bundle of the plane spanned by the
frame and `σ = (P × V_n(ℝ^q)) ×_Γ ℝ` is the line bundle of the sign `ε : Γ → {±1}`: the unit disc
bundle over `P × V_n(ℝ^q)` with a point added, modulo the action
`γ • (p, A, v, t) = (γ • p, A ρ(γ)⁻¹, v, ε(γ) t)` of `Γ`, with the vectors of length one
identified with the added point, which is the base point. -/
def SignSpace (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (P : Type) [MulAction Γ P]
    (q : ℕ) : Type :=
  Quotient (signSetoid ε ρ P q)

instance (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [TopologicalSpace P]
    [MulAction Γ P] : TopologicalSpace (SignSpace ε ρ P q) :=
  instTopologicalSpaceQuotient

namespace SignSpace

variable (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) [MulAction Γ P]

/-- The class of a point of the disc bundle in the Thom space. -/
def mk (y : SignDisc P q n) : SignSpace ε ρ P q :=
  Quotient.mk _ (Sum.inl y)

/-- The base point of the Thom space. -/
def base : SignSpace ε ρ P q :=
  Quotient.mk _ (Sum.inr ())

variable {ε ρ}

theorem mk_eq_base {y : SignDisc P q n} (h : y.sqNorm = 1) : mk ε ρ y = base ε ρ :=
  Quotient.sound (Or.inl ⟨h, trivial⟩)

theorem rel_raise (t : I) {a b : SignDisc P q n ⊕ Unit} (h : SignRel ε ρ a b) :
    SignRel ε ρ (Sum.map (SignDisc.raise t) id a) (Sum.map (SignDisc.raise t) id b) := by
  have key : ∀ d : SignDisc P q n ⊕ Unit, IsSignCollapsed d →
      IsSignCollapsed (Sum.map (SignDisc.raise t) id d) := by
    rintro (y | u) hd
    · change (SignDisc.raise t y).sqNorm = 1
      have hy : y.sqNorm = 1 := hd
      rw [SignDisc.sqNorm_raise, hy]
      ring
    · trivial
  rcases h with h | ⟨γ, rfl⟩
  · exact Or.inl ⟨key a h.1, key b h.2⟩
  · refine Or.inr ⟨γ, ?_⟩
    rcases a with y | u
    · exact congrArg Sum.inl (SignDisc.raise_smul ε ρ t γ y).symm
    · rfl

variable (ε ρ) in
/-- The structure map `S¹ ∧ Thom(X_q) → Thom(X_{q+1})` of the Thom spaces, on
`[0, 1] × Thom(X_q)`: it takes `(t, [p, A, v, t'])` to
`[p, A, (√(1 - s²) v, s), √(1 - s²) t']` for `s = 2 t - 1`. -/
noncomputable def structFun (p : I × SignSpace ε ρ P q) : SignSpace ε ρ P (q + 1) :=
  Quotient.map' (Sum.map (SignDisc.raise p.1) id) (fun _ _ h => rel_raise p.1 h) p.2

theorem continuous_structFun [TopologicalSpace P] :
    Continuous (structFun ε ρ : I × SignSpace ε ρ P q → SignSpace ε ρ P (q + 1)) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  have h : Continuous fun p : I × (SignDisc P q n ⊕ Unit) =>
      Sum.map (SignDisc.raise p.1) (id : Unit → Unit) p.2 := by
    have h' : Continuous (Sum.map (fun p : I × SignDisc P q n => SignDisc.raise p.1 p.2)
        (fun p : I × Unit => p.2) ∘
          (Homeomorph.prodSumDistrib : I × (SignDisc P q n ⊕ Unit) ≃ₜ _)) :=
      (SignDisc.continuous_raise.sumMap continuous_snd).comp (Homeomorph.continuous _)
    refine h'.congr ?_
    rintro ⟨t, y | u⟩ <;> rfl
  exact continuous_quotient_mk'.comp h

theorem structFun_base (t : I) : structFun ε ρ (t, (base ε ρ : SignSpace ε ρ P q)) = base ε ρ :=
  rfl

theorem structFun_zero (x : SignSpace ε ρ P q) : structFun ε ρ (0, x) = base ε ρ := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with y | u
    · refine mk_eq_base ?_
      rw [SignDisc.sqNorm_raise]
      norm_num
    · rfl

theorem structFun_one (x : SignSpace ε ρ P q) : structFun ε ρ (1, x) = base ε ρ := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with y | u
    · refine mk_eq_base ?_
      rw [SignDisc.sqNorm_raise]
      norm_num
    · rfl

end SignSpace

/-- The Thom spectrum of the virtual bundle `-V + σ` over `P / Γ`, where `V = P ×_Γ ℝⁿ` is the
vector bundle of `ρ : Γ → O(n)` and `σ = P ×_Γ ℝ` is the line bundle of the sign
`ε : Γ → {±1}`, in the Grassmannian model: its `q`-th space is the Thom space of the bundle
`Q_q ⊕ σ`, of rank `q - n + 1`, over the space `X_q = (P × V_n(ℝ^q)) / Γ`, and the structure
maps come from the isomorphism of the pullback of `Q_{q+1}` with the sum of `Q_q` and a trivial
line. -/
noncomputable def signSpectrum (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (P : Type)
    [TopologicalSpace P] [MulAction Γ P] : SequentialSpectrum.{0} where
  space q := SignSpace ε ρ P q
  base _ := SignSpace.base ε ρ
  structMap _ := ⟨SignSpace.structFun ε ρ, SignSpace.continuous_structFun⟩
  structMap_zero _ := SignSpace.structFun_zero
  structMap_one _ := SignSpace.structFun_one
  structMap_base _ := SignSpace.structFun_base

end StiefelThom

open StiefelThom

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The spectrum `MTĤ_m^{(σ-1)} = Thom(BĤ_m; -ρ̂_m + σ - 1)` of a stabilization `(H_m, ρ_m, i_m)`
of a symmetry type in dimension `n`, for `m = n + k`: the Thom spectrum of the virtual bundle
`-V + σ - 1` over the classifying space `BĤ_m = EĤ_m / Ĥ_m` of the extended symmetry group. Here
`V = EĤ_m ×_{Ĥ_m} ℝᵐ` is the vector bundle of the component of `ρ̂_m : Ĥ_m → {±1} × O(m)` in
`O(m)`, the line bundle `σ = EĤ_m ×_{Ĥ_m} ℝ` is that of its component in `{±1}`, the sign
representation pulled back along `Ĥ_m → {±1}`, and `1` is the trivial line bundle.

In the Grassmannian model the `0`-th space is a point and the `(q + 1)`-st space is the Thom
space `Thom(X_q; Q_q ⊕ σ)`, where `X_q = (EĤ_m × V_m(ℝ^q)) / Ĥ_m` is the space of pairs of a point
`b` of `BĤ_m` and an isometric embedding of the fibre of `V` at `b` in `ℝ^q`, and `Q_q` is the
bundle of the complements of the images: the sum of `Q_q` and `V` is the trivial bundle `ℝ^q`, so
that `Q_q ⊕ σ`, of rank `q + 1 - m`, differs from `-V + σ - 1` by the trivial bundle `ℝ^{q+1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.70
See more: freed-hopkins-reflection-positivity-invertible-phases p.70
Convention: the dimension is `m = n + k`, and for `k = 0` the group is the extended symmetry group of the given symmetry type; the classifying space is the orbit space of Milnor's infinite join `EĤ_m`; a point of the Thom space other than the base point is the orbit of a quadruple `(e, A, v, t)` of a point of `EĤ_m`, an orthonormal frame `A` of `m` vectors of `ℝ^q`, a vector `v` of `ℝ^q` orthogonal to the frame and a real number `t` with `|v|² + t² < 1`, under `γ • (e, A, v, t) = (γ • e, A ρ(γ)⁻¹, v, ε(γ) t)` for `ρ̂_m(γ) = (ε(γ), ρ(γ))`; the quadruples with `|v|² + t² = 1` give the base point. -/
noncomputable def signTwistedMadsenTillmann (k : ℕ) : SequentialSpectrum.{0} :=
  (signSpectrum (sign (T.extendedRep k)) (rotation (T.extendedRep k))
    (MilnorJoin (T.extendedGroup k))).desuspension

end SymmetryType.Stabilization
