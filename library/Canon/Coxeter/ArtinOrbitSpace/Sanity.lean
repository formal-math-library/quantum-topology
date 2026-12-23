import Canon.Coxeter.ArtinOrbitSpace
import Canon.Coxeter.TitsCone
import Canon.Coxeter.TitsCone.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the complements of complexified reflection arrangements and their orbit spaces

The complement in `V_ℂ` is `V_ℂ` without the translates by `W` of the complex hyperplanes
`⟨e_s, -⟩ = 0`, and the tube is `{x + iy | x ∈ I}` without those of `f e_s = 0`. Both, and the
square, are invariant. For one generator the complement is `ℂ` without the origin and the square
function separates the orbits; for the infinite dihedral group the tube and the square differ and
neither has all real parts. On an invariant set the orbit space is Mathlib's orbit quotient.
-/

namespace CoxeterMatrix.ArtinOrbitSpaceSanity

open CoxeterMatrix.TitsConeSanity

variable {B : Type*} (M : CoxeterMatrix B)

/-- No reflection fixes both of two vectors exactly when no translate of the pair is fixed by a
simple reflection. -/
theorem forall_reflection_iff {W E : Type*} [Group W] [AddCommGroup E] [Module ℝ E]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ρ : Representation ℝ W E) (x y : E) :
    (∀ r, cs.IsReflection r → ¬(ρ r x = x ∧ ρ r y = y)) ↔
      ∀ (w : W) (s : B),
        ¬(ρ (cs.simple s) (ρ w x) = ρ w x ∧ ρ (cs.simple s) (ρ w y) = ρ w y) := by
  have key : ∀ (g : W) (i : B) (v : E),
      ρ (g * cs.simple i * g⁻¹) v = v ↔ ρ (cs.simple i) (ρ g⁻¹ v) = ρ g⁻¹ v := fun g i v => by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact ⟨fun h => by simpa using congrArg (ρ g⁻¹) h,
      fun h => by simpa using congrArg (ρ g) h⟩
  constructor
  · intro h w s hs
    refine h (w⁻¹ * cs.simple s * w⁻¹⁻¹) ⟨w⁻¹, s, rfl⟩ ?_
    rwa [key, key, inv_inv]
  · rintro h _ ⟨g, i, rfl⟩ hr
    rw [key, key] at hr
    exact h g⁻¹ i hr

/-- A simple reflection fixes a vector of `V` exactly on its hyperplane. -/
theorem tits_simple_eq_self_iff [Fintype B] [DecidableEq B] (s : B) (x : B → ℝ) :
    M.titsRepresentation (M.simple s) x = x ↔ ∑ r, x r * M.geometricCartanMatrix r s = 0 := by
  rw [funext_iff]
  simp only [titsRepresentation_simple_apply, sub_eq_self]
  exact ⟨fun h => by simpa using h s, fun h t => by simp [h]⟩

/-- A simple reflection fixes a form exactly when it vanishes at the root. -/
theorem dual_simple_eq_self_iff (s : B) (f : B → ℝ) :
    M.dualTitsRepresentation (M.simple s) f = f ↔ f s = 0 := by
  rw [funext_iff]
  simp only [dualTitsRepresentation_simple_apply, sub_eq_self]
  refine ⟨fun h => ?_, fun h t => by simp [h]⟩
  simpa [CoxeterMatrix.geometricCartanMatrix] using h s

/-! ### The complement in `V_ℂ` -/

/-- The source's `M_Γ`: `V_ℂ` without the translates of the complexified hyperplanes
`⟨e_s, -⟩ = 0`, by real and imaginary parts. -/
theorem mem_complement_canonical [Fintype B] [DecidableEq B] (p : (B → ℝ) × (B → ℝ)) :
    p ∈ M.complexArrangementComplement ↔
      ∀ (w : M.Group) (s : B),
        ¬(∑ r, M.titsRepresentation w p.1 r * M.geometricCartanMatrix r s = 0 ∧
          ∑ r, M.titsRepresentation w p.2 r * M.geometricCartanMatrix r s = 0) :=
  (forall_reflection_iff M.toCoxeterSystem M.titsRepresentation p.1 p.2).trans
    (forall_congr' fun w => forall_congr' fun s => not_congr (by
      rw [M.toCoxeterSystem_simple, tits_simple_eq_self_iff, tits_simple_eq_self_iff]))

/-- The source's `M_Γ` over `ℂ`: the vectors `z = x + iy` of which no translate by `W` satisfies
an equation `⟨e_s, z⟩ = 0`. -/
theorem mem_complement_canonical_complex [Fintype B] [DecidableEq B] (p : (B → ℝ) × (B → ℝ)) :
    p ∈ M.complexArrangementComplement ↔
      ∀ (w : M.Group) (s : B),
        ∑ r, ((M.titsRepresentation w p.1 r : ℂ) + M.titsRepresentation w p.2 r * Complex.I) *
          (M.geometricCartanMatrix r s : ℂ) ≠ 0 := by
  rw [mem_complement_canonical]
  refine forall_congr' fun w => forall_congr' fun s => not_congr ?_
  rw [Complex.ext_iff, Complex.re_sum, Complex.im_sum]
  simp

/-- A translate of a point with both parts fixed by a simple reflection lies on a hyperplane. -/
theorem translate_not_mem_complex [Finite B] (w : M.Group) (s : B) (x y : B → ℝ)
    (hx : M.titsRepresentation (M.simple s) x = x) (hy : M.titsRepresentation (M.simple s) y = y) :
    (M.titsRepresentation w x, M.titsRepresentation w y) ∉ M.complexArrangementComplement :=
  fun h => (forall_reflection_iff M.toCoxeterSystem M.titsRepresentation _ _).1 h w⁻¹ s
    (by simpa using And.intro hx hy)

/-- The mirror of a conjugate of a simple reflection is removed as well. -/
theorem conj_mirror_not_mem :
    ∀ (M : CoxeterMatrix (Fin 2)) (i j : Fin 2) (x : Fin 2 → ℝ),
      M.titsRepresentation (M.simple i) x = x →
        (M.titsRepresentation (M.simple j) x, 0) ∉ M.complexArrangementComplement :=
  fun M i j x hx => by
    simpa using translate_not_mem_complex M (M.simple j) i x 0 hx (map_zero _)

/-- The complement in `V_ℂ` is invariant. -/
theorem mapsTo_complexArrangementComplement [Finite B] (w : M.Group) (p : (B → ℝ) × (B → ℝ))
    (hp : p ∈ M.complexArrangementComplement) :
    (M.titsRepresentation w p.1, M.titsRepresentation w p.2) ∈ M.complexArrangementComplement :=
  (forall_reflection_iff M.toCoxeterSystem M.titsRepresentation _ _).2 fun v s => by
    simpa [map_mul] using
      (forall_reflection_iff M.toCoxeterSystem M.titsRepresentation _ _).1 hp (v * w) s

/-- In type `A₂` a real vector on the mirror of `s₀` is removed from `M_Γ`. -/
theorem mirror_not_mem_typeA₂ : (![1, 2], 0) ∉ typeA₂.complexArrangementComplement := fun h => by
  refine (mem_complement_canonical_complex _ _).1 h 1 0 ?_
  norm_num [Fin.sum_univ_two, CoxeterMatrix.geometricCartanMatrix, typeA₂,
    Real.cos_pi_div_three]

/-- A Coxeter matrix on one index is that of one generator. -/
theorem eq_single (M : CoxeterMatrix (Fin 1)) : M = single :=
  CoxeterMatrix.ext (Matrix.ext fun i j => by
    fin_cases i
    fin_cases j
    exact M.diagonal 0)

/-- With one generator, every element of the group is `1` or the generator. -/
theorem eq_one_or_simple (w : single.Group) : w = 1 ∨ w = single.simple 0 := by
  induction w using single.toCoxeterSystem.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w i ih =>
    fin_cases i
    simp only [CoxeterMatrix.toCoxeterSystem_simple]
    rcases ih with rfl | rfl
    · exact Or.inr (mul_one _)
    · exact Or.inl (by simpa using single.toCoxeterSystem.simple_mul_simple_self 0)

/-- The generator acts on the line by `-1`. -/
theorem titsRepresentation_single (f : Fin 1 → ℝ) :
    single.titsRepresentation (single.simple 0) f = -f := by
  funext t
  rw [titsRepresentation_simple_apply]
  fin_cases t
  norm_num [CoxeterMatrix.geometricCartanMatrix, single]
  ring

/-- With one generator the complement is `ℂ` without the origin. -/
theorem mem_complement_single (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ single.complexArrangementComplement ↔
      ((p.1 0 : ℝ) : ℂ) + (p.2 0 : ℝ) * Complex.I ≠ 0 := by
  have key : ((p.1 0 : ℝ) : ℂ) + (p.2 0 : ℝ) * Complex.I = 0 ↔ p.1 0 = 0 ∧ p.2 0 = 0 := by
    simp [Complex.ext_iff]
  rw [ne_eq, key]
  constructor
  · intro h hzero
    refine h (single.simple 0) ⟨1, 0, by simp⟩ ?_
    rw [titsRepresentation_single, titsRepresentation_single]
    constructor <;> funext t <;> fin_cases t <;> simp [hzero.1, hzero.2]
  · intro h r hr hfix
    rcases eq_one_or_simple r with rfl | rfl
    · have := CoxeterSystem.IsReflection.odd_length hr
      simp at this
    · rw [titsRepresentation_single, titsRepresentation_single] at hfix
      refine h ⟨?_, ?_⟩
      · have := congrFun hfix.1 0
        simp at this
        linarith
      · have := congrFun hfix.2 0
        simp at this
        linarith

/-- With one generator a non-zero real vector and a non-zero imaginary one are kept. -/
theorem mem_complement_of_ne_zero :
    ∀ (M : CoxeterMatrix (Fin 1)) (x : Fin 1 → ℝ), x ≠ 0 →
      (x, 0) ∈ M.complexArrangementComplement ∧ (0, x) ∈ M.complexArrangementComplement := by
  intro M x hx
  obtain rfl := eq_single M
  have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
  simp [mem_complement_single, h0]

/-- With one generator the action on the complement is free and properly discontinuous. -/
theorem actsFreely_single :
    single.titsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
      single.complexArrangementComplement := by
  refine ⟨mapsTo_complexArrangementComplement _, fun p hp w hw => ?_, fun K _ _ => ?_⟩
  · rcases eq_one_or_simple w with rfl | rfl
    · rfl
    · exact (hp (single.simple 0) ⟨1, 0, by simp⟩
        ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩).elim
  · exact Set.Finite.subset (Set.toFinite {1, single.simple 0}) fun w _ => eq_one_or_simple w

/-- On the whole plane the action is not free: the origin is fixed. -/
theorem not_actsFreely_univ :
    ¬single.titsRepresentation.ActsFreelyProperlyDiscontinuouslyOn Set.univ := fun h => by
  have h1 := h.2.1 (0, 0) trivial (single.simple 0) (by simp)
  have h2 := titsRepresentation_single 1
  rw [h1] at h2
  have := congrFun h2 0
  simp at this
  norm_num at this

/-! ### Orbit spaces -/

/-- Two points of a set have the same image exactly when they are in one orbit. -/
theorem mk_eq_mk_iff {k W E : Type*} [CommSemiring k] [Group W] [AddCommMonoid E] [Module k E]
    [TopologicalSpace E] (ρ : Representation k W E) (Y : Set (E × E)) (p q : Y) :
    (Quotient.mk _ p : ρ.DiagonalOrbitSpace Y) = Quotient.mk _ q ↔
      ∃ w : W, ρ w p.1.1 = q.1.1 ∧ ρ w p.1.2 = q.1.2 := by
  rw [Quotient.eq]
  exact exists_congr fun w => Prod.mk_inj

/-- For an action on the line: two points are identified exactly when one element moves both
parts of the first to those of the second. -/
theorem mk_eq_mk_iff_line :
    ∀ {W : Type} [Group W] (ρ : Representation ℝ W ℝ) (Y : Set (ℝ × ℝ)) (p q : Y),
      (Quotient.mk _ p : ρ.DiagonalOrbitSpace Y) = Quotient.mk _ q ↔
        ∃ w : W, ρ w p.1.1 = q.1.1 ∧ ρ w p.1.2 = q.1.2 :=
  fun ρ Y p q => mk_eq_mk_iff ρ Y p q

/-- A set of the orbit space is open exactly when its preimage is open. -/
theorem isOpen_iff {k W E : Type*} [CommSemiring k] [Group W] [AddCommMonoid E] [Module k E]
    [TopologicalSpace E] (ρ : Representation k W E) (Y : Set (E × E))
    (U : Set (ρ.DiagonalOrbitSpace Y)) :
    IsOpen U ↔ IsOpen ((fun p => (Quotient.mk _ p : ρ.DiagonalOrbitSpace Y)) ⁻¹' U) :=
  Iff.rfl

/-- For the trivial group the orbit space is the plane, so none of its points is open. -/
theorem not_isOpen_point :
    ∀ p : (Set.univ : Set (ℝ × ℝ)),
      ¬IsOpen {z : (1 : Representation ℝ Unit ℝ).DiagonalOrbitSpace Set.univ |
        z = Quotient.mk _ p} := by
  intro p h
  let g : ℝ → (Set.univ : Set (ℝ × ℝ)) := fun t => ⟨(t, p.1.2), trivial⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have h' := ((isOpen_iff _ _ _).1 h).preimage hg
  refine not_isOpen_singleton p.1.1 ?_
  convert h' using 1
  ext t
  show t ∈ ({p.1.1} : Set ℝ) ↔
    (Quotient.mk _ (g t) : (1 : Representation ℝ Unit ℝ).DiagonalOrbitSpace Set.univ) =
      Quotient.mk _ p
  refine Iff.trans ?_ (mk_eq_mk_iff _ _ _ _).symm
  simp [g]

/-- On an invariant set the orbit space is Mathlib's quotient of the set by the action. -/
theorem diagonalOrbitSpace_eq_orbitQuotient {k W E : Type*} [CommSemiring k] [Group W]
    [AddCommMonoid E] [Module k E] [TopologicalSpace E] (ρ : Representation k W E)
    (Y : Set (E × E)) [MulAction W Y]
    (hsmul : ∀ (w : W) (p : Y), ((w • p : Y) : E × E) = (ρ w p.1.1, ρ w p.1.2)) :
    ρ.DiagonalOrbitSpace Y = TopCat.of (Quotient (MulAction.orbitRel W Y)) := by
  have hs : ρ.diagonalOrbitSetoid Y = MulAction.orbitRel W Y := by
    ext p q
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w⁻¹, inv_smul_eq_iff.2 (Subtype.ext ((hsmul w p).trans hw).symm)⟩
    · rintro ⟨w, hw⟩
      refine ⟨w⁻¹, (hsmul w⁻¹ p).symm.trans (congrArg Subtype.val ?_)⟩
      rw [← hw, inv_smul_smul]
  rw [Representation.DiagonalOrbitSpace, hs]

/-- With one generator two points are identified exactly when their squares are equal. -/
theorem mk_eq_mk_single (p q : single.complexArrangementComplement) :
    (Quotient.mk _ p :
        single.titsRepresentation.DiagonalOrbitSpace single.complexArrangementComplement) =
        Quotient.mk _ q ↔
      (((p.1.1 0 : ℝ) : ℂ) + (p.1.2 0 : ℝ) * Complex.I) ^ 2 =
        (((q.1.1 0 : ℝ) : ℂ) + (q.1.2 0 : ℝ) * Complex.I) ^ 2 := by
  rw [mk_eq_mk_iff, sq_eq_sq_iff_eq_or_eq_neg]
  have ext1 : ∀ f g : Fin 1 → ℝ, f = g ↔ f 0 = g 0 :=
    fun f g => ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  constructor
  · rintro ⟨w, h1, h2⟩
    rcases eq_one_or_simple w with rfl | rfl
    · left
      simp only [map_one, Module.End.one_apply] at h1 h2
      rw [h1, h2]
    · right
      rw [titsRepresentation_single] at h1 h2
      rw [← h1, ← h2]
      simp
      ring
  · rintro (h | h)
    · simp only [Complex.ext_iff] at h
      exact ⟨1, by simpa [ext1] using h.1, by simpa [ext1] using h.2⟩
    · simp only [Complex.ext_iff] at h
      refine ⟨single.simple 0, ?_, ?_⟩ <;> rw [titsRepresentation_single, ext1]
      · simp at h; simp [h.1]
      · simp at h; simp [h.2]

/-- The topology of the source's `N_Γ`: a set is open exactly when the points above it are those
of an open set of `V_ℂ` in the complement. -/
theorem isOpen_orbitSpace_canonical [Finite B]
    (U : Set (M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement)) :
    IsOpen U ↔ ∃ O : Set ((B → ℝ) × (B → ℝ)), IsOpen O ∧
      ∀ p : M.complexArrangementComplement, p.1 ∈ O ↔ (Quotient.mk _ p :
          M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement) ∈ U :=
  (isOpen_coinduced.trans isOpen_induced_iff).trans
    (exists_congr fun _ => and_congr_right fun _ => Set.ext_iff)

/-! ### Free and properly discontinuous actions -/

/-- Hyperbolic scaling of the plane by powers of `2`. -/
noncomputable def hyperbolic : Representation ℝ (Multiplicative ℤ) (ℝ × ℝ) where
  toFun n := (((2 : ℝ) ^ n.toAdd) • LinearMap.id).prodMap (((2 : ℝ) ^ (-n.toAdd)) • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [zpow_add₀, mul_comm]

/-- Hyperbolic scaling is free on the punctured plane, but not properly discontinuous. -/
theorem not_properlyDiscontinuous_hyperbolic :
    (∀ p ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ≠ 0}, ∀ n, (hyperbolic n p.1, hyperbolic n p.2) = p → n = 1)
      ∧ ¬hyperbolic.ActsFreelyProperlyDiscontinuouslyOn
          {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ≠ 0} := by
  constructor
  · rintro ⟨⟨a, b⟩, c⟩ hp n hn
    have h := congrArg Prod.fst hn
    simp [hyperbolic] at h
    by_contra hne
    have hne' : n.toAdd ≠ 0 := fun e => hne (by simpa using e)
    rcases h with ⟨ha, hb⟩
    refine hp ?_
    have h2 : (2 : ℝ) ^ n.toAdd ≠ 1 := fun e => hne' ((zpow_eq_one_iff_right₀ (by norm_num)
      (by norm_num)).1 e)
    have h3 : ((2 : ℝ) ^ n.toAdd)⁻¹ ≠ 1 := fun e => h2 (inv_eq_one.1 e)
    exact Prod.ext ((mul_left_eq_self₀.1 ha).resolve_left h2)
      ((mul_left_eq_self₀.1 hb).resolve_left h3)
  · intro h
    set S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (fun t : ℝ => (((1 : ℝ), t), (0, 0))) '' Set.Icc 0 1 ∪
        (fun t : ℝ => ((t, (1 : ℝ)), (0, 0))) '' Set.Icc 0 1 with hS
    have hK : IsCompact S :=
      (isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))
    have hsub : S ⊆ {p | p.1 ≠ 0} := by
      rintro _ (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) <;> simp [Prod.ext_iff]
    refine (h.2.2 S hsub hK).not_infinite (Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => Multiplicative.ofAdd (m : ℤ))
      (fun a b e => by simpa using e) fun m => ?_)
    have ht : ((2 : ℝ) ^ m)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
    refine ⟨((((2 : ℝ) ^ m)⁻¹, 1), ((0 : ℝ), (0 : ℝ))),
      Or.inr ⟨((2 : ℝ) ^ m)⁻¹, ht, rfl⟩, ?_⟩
    rw [hS]
    refine Set.mem_union_left _ ((Set.mem_image _ _ _).2 ⟨((2 : ℝ) ^ m)⁻¹, ht, ?_⟩)
    simp [hyperbolic]

/-- No representation of the group of order two is free on all pairs: the origin is fixed. -/
theorem not_actsFreely_zmod_two :
    ∀ ρ : Representation ℝ (Multiplicative (ZMod 2)) ℝ,
      ¬ρ.ActsFreelyProperlyDiscontinuouslyOn Set.univ := fun ρ h => by
  have := h.2.1 (0, 0) trivial (Multiplicative.ofAdd 1) (by simp)
  revert this
  decide

/-- A set that the group does not map to itself does not qualify, however free the action is
there: the half plane of positive real part for the sign change of the line. -/
theorem not_actsFreely_halfPlane :
    ∀ ρ : Representation ℝ (Multiplicative (ZMod 2)) ℝ,
      (∀ x, ρ (Multiplicative.ofAdd 1) x = -x) →
        ¬ρ.ActsFreelyProperlyDiscontinuouslyOn {p : ℝ × ℝ | 0 < p.1} := fun ρ hρ h => by
  have h1 := h.1 (Multiplicative.ofAdd 1) (1, 0) (by simp)
  norm_num [hρ] at h1

/-- On an invariant set the notion is Mathlib's: the action on the set has trivial stabilisers
and is properly discontinuous. -/
theorem actsFreely_iff_properlyDiscontinuousSMul {k W E : Type*} [CommSemiring k] [Group W]
    [AddCommMonoid E] [Module k E] [TopologicalSpace E] (ρ : Representation k W E)
    (Y : Set (E × E)) [MulAction W Y]
    (hsmul : ∀ (w : W) (p : Y), ((w • p : Y) : E × E) = (ρ w p.1.1, ρ w p.1.2)) :
    ρ.ActsFreelyProperlyDiscontinuouslyOn Y ↔
      (∀ p : Y, MulAction.stabilizer W p = ⊥) ∧ ProperlyDiscontinuousSMul W Y := by
  constructor
  · rintro ⟨-, hfree, hpd⟩
    refine ⟨fun p => (Subgroup.eq_bot_iff_forall _).2 fun w hw => hfree p p.2 w ?_, ⟨?_⟩⟩
    · rw [← hsmul, MulAction.mem_stabilizer_iff.1 hw]
    · intro K L hK hL
      have hKL : IsCompact (Subtype.val '' (K ∪ L)) :=
        (hK.union hL).image continuous_subtype_val
      refine (hpd _ (by rintro _ ⟨x, -, rfl⟩; exact x.2) hKL).subset ?_
      rintro w ⟨_, ⟨x, hx, rfl⟩, hxL⟩
      refine ⟨x, ⟨x, Or.inl hx, rfl⟩, ⟨_, Or.inr hxL, ?_⟩⟩
      exact hsmul w x
  · rintro ⟨hfree, hpd⟩
    refine ⟨fun w p hp => ?_, fun p hp w hw => ?_, fun K hKY hK => ?_⟩
    · exact hsmul w ⟨p, hp⟩ ▸ (w • (⟨p, hp⟩ : Y)).2
    · refine (Subgroup.eq_bot_iff_forall _).1 (hfree ⟨p, hp⟩) w
        (MulAction.mem_stabilizer_iff.2 (Subtype.ext ?_))
      rw [hsmul]
      exact hw
    · have hK' : IsCompact (Subtype.val ⁻¹' K : Set Y) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKY)
      refine (hpd.finite_disjoint_inter_image hK' hK').subset ?_
      rintro w ⟨p, hp, hpK⟩
      refine ⟨w • (⟨p, hKY hp⟩ : Y), ⟨⟨p, hKY hp⟩, hp, rfl⟩, ?_⟩
      show ((w • (⟨p, hKY hp⟩ : Y) : Y) : E × E) ∈ K
      rw [hsmul]
      exact hpK

/-! ### The tube and the square -/

/-- The source's space for an infinite group over `ℂ`: the vectors `x + iy` with `x` in the
interior of the Tits cone of which no translate lies on a complex hyperplane `f e_s = 0`. -/
theorem mem_complement_tube_complex (p : (B → ℝ) × (B → ℝ)) :
    p ∈ M.tubeArrangementComplement ↔
      p.1 ∈ interior M.titsCone ∧ ∀ (w : M.Group) (s : B),
        (M.dualTitsRepresentation w p.1 s : ℂ) + M.dualTitsRepresentation w p.2 s * Complex.I
          ≠ 0 :=
  and_congr_right fun _ =>
    (forall_reflection_iff M.toCoxeterSystem M.dualTitsRepresentation p.1 p.2).trans
      (forall_congr' fun w => forall_congr' fun s => not_congr (by
        rw [M.toCoxeterSystem_simple, dual_simple_eq_self_iff, dual_simple_eq_self_iff]
        simp [Complex.ext_iff]))

/-- The square is the part of the tube over which the imaginary part is in the interior too. -/
theorem mem_square_iff (p : (B → ℝ) × (B → ℝ)) :
    p ∈ M.squareArrangementComplement ↔
      p ∈ M.tubeArrangementComplement ∧ p.2 ∈ interior M.titsCone :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- The square does not tell the two parts apart. -/
theorem swap_mem_square (x y : B → ℝ) (h : (x, y) ∈ M.squareArrangementComplement) :
    (y, x) ∈ M.squareArrangementComplement :=
  ⟨h.2.1, h.1, fun r hr hfix => h.2.2 r hr ⟨hfix.2, hfix.1⟩⟩

/-- A translate of a point with both parts fixed by a simple reflection is outside the tube. -/
theorem translate_not_mem_tube (w : M.Group) (s : B) (f g : B → ℝ) (hf : f s = 0) (hg : g s = 0) :
    (M.dualTitsRepresentation w f, M.dualTitsRepresentation w g) ∉ M.tubeArrangementComplement :=
  fun h => ((mem_complement_tube_complex M _).1 h).2 w⁻¹ s (by simp [hf, hg])

/-- The group maps the interior of the Tits cone to itself. -/
theorem mapsTo_interior_titsCone [Finite B] (w : M.Group) (f : B → ℝ)
    (hf : f ∈ interior M.titsCone) : M.dualTitsRepresentation w f ∈ interior M.titsCone := by
  have hc := LinearMap.continuous_of_finiteDimensional (M.dualTitsRepresentation w⁻¹)
  refine interior_maximal (s := M.titsCone)
    (t := M.dualTitsRepresentation w⁻¹ ⁻¹' interior M.titsCone)
    (fun g hg => ?_) (isOpen_interior.preimage hc) (by simpa using hf)
  simpa using mapsTo_titsCone M w _ (interior_subset hg)

/-- The tube is invariant. -/
theorem complement_titsCone [Finite B] (w : M.Group) (p : (B → ℝ) × (B → ℝ))
    (hp : p ∈ M.tubeArrangementComplement) :
    (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2) ∈
      M.tubeArrangementComplement :=
  (mem_complement_tube_complex M _).2 ⟨mapsTo_interior_titsCone M w _ hp.1, fun v s => by
    simpa [map_mul] using ((mem_complement_tube_complex M p).1 hp).2 (v * w) s⟩

/-- The square is invariant. -/
theorem mapsTo_square [Finite B] (w : M.Group) (p : (B → ℝ) × (B → ℝ))
    (hp : p ∈ M.squareArrangementComplement) :
    (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2) ∈
      M.squareArrangementComplement :=
  (mem_square_iff M _).2 ⟨complement_titsCone M w p ((mem_square_iff M p).1 hp).1,
    mapsTo_interior_titsCone M w _ hp.2.1⟩

/-- With one generator the Tits cone is the whole line and the tube is `ℂ` without the origin. -/
theorem mem_tube_single (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ single.tubeArrangementComplement ↔
      ((p.1 0 : ℝ) : ℂ) + (p.2 0 : ℝ) * Complex.I ≠ 0 := by
  rw [mem_complement_tube_complex, titsCone_single, interior_univ]
  have hneg : ∀ f : Fin 1 → ℝ, single.dualTitsRepresentation (single.simple 0) f 0 = -f 0 :=
    fun f => by
      rw [dualTitsRepresentation_simple_apply]
      norm_num [CoxeterMatrix.geometricCartanMatrix, single]
      ring
  refine ⟨fun h => by simpa using h.2 1 0, fun h => ⟨trivial, fun w s => ?_⟩⟩
  fin_cases s
  rcases eq_one_or_simple w with rfl | rfl
  · simpa using h
  · simp only [Fin.zero_eta, hneg, Complex.ofReal_neg, neg_mul, ← neg_add, ne_eq, neg_eq_zero]
    exact h

/-- A Coxeter matrix on two indices with infinite entry is the infinite dihedral one. -/
theorem eq_infiniteDihedral (M : CoxeterMatrix (Fin 2)) (hM : M.M 0 1 = 0) :
    M = infiniteDihedral :=
  CoxeterMatrix.ext (Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j
    · exact M.diagonal 0
    · exact hM
    · exact (M.symmetric 1 0).trans hM
    · exact M.diagonal 1)

/-- A translate of the point `(1, 1)` by the infinite dihedral group has odd values. -/
theorem exists_odd_infiniteDihedral (w : infiniteDihedral.Group) :
    ∃ m n : ℤ, Odd m ∧ Odd n ∧
      infiniteDihedral.dualTitsRepresentation w ![1, 1] = ![(m : ℝ), (n : ℝ)] := by
  induction w using infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨1, 1, odd_one, odd_one, by simp⟩
  | mul_simple_left w i ih =>
    obtain ⟨m, n, hm, hn, e⟩ := ih
    rw [map_mul, Module.End.mul_apply, e, infiniteDihedral.toCoxeterSystem_simple]
    fin_cases i
    · refine ⟨-m, n + 2 * m, hm.neg, hn.add_even (even_two_mul m), funext fun t => ?_⟩
      rw [dualTitsRepresentation_simple_apply]
      fin_cases t <;> norm_num [CoxeterMatrix.geometricCartanMatrix, infiniteDihedral]; ring
    · refine ⟨m + 2 * n, -n, hm.add_even (even_two_mul n), hn.neg, funext fun t => ?_⟩
      rw [dualTitsRepresentation_simple_apply]
      fin_cases t <;> norm_num [CoxeterMatrix.geometricCartanMatrix, infiniteDihedral]; ring

/-- No translate of `(1, 1)` lies on a mirror of a generator. -/
theorem translate_one_ne_zero (w : infiniteDihedral.Group) (s : Fin 2) :
    infiniteDihedral.dualTitsRepresentation w ![1, 1] s ≠ 0 := by
  obtain ⟨m, n, hm, hn, e⟩ := exists_odd_infiniteDihedral w
  rw [e]
  fin_cases s <;> simp only [ne_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_fin_one, Int.cast_eq_zero] <;>
  rintro rfl
  · simp at hm
  · simp at hn

/-- A real part in the open chamber is allowed with any imaginary part. -/
theorem mem_titsTubeComplement_infiniteDihedral (y : Fin 2 → ℝ) :
    (![1, 1], y) ∈ infiniteDihedral.tubeArrangementComplement := by
  refine (mem_complement_tube_complex _ _).2
    ⟨chamber_subset_interior_titsCone _ fun s => by fin_cases s <;> simp, fun w s h => ?_⟩
  simp [Complex.ext_iff] at h
  exact translate_one_ne_zero w s h.1

/-- The point `(1, 1) + i (1, 1)` is in the square. -/
theorem mem_titsSquareComplement_infiniteDihedral :
    (![1, 1], ![1, 1]) ∈ infiniteDihedral.squareArrangementComplement :=
  (mem_square_iff _ _).2 ⟨mem_titsTubeComplement_infiniteDihedral _,
    chamber_subset_interior_titsCone _ fun s => by fin_cases s <;> simp⟩

/-- For the infinite dihedral group `(1, 1) + i (-1, -1)` is in the tube and not in the
square. -/
theorem not_mem_titsSquareComplement_infiniteDihedral :
    (![1, 1], ![-1, -1]) ∈ infiniteDihedral.tubeArrangementComplement ∧
      (![1, 1], ![-1, -1]) ∉ infiniteDihedral.squareArrangementComplement :=
  ⟨mem_titsTubeComplement_infiniteDihedral _, fun h => by
    have := titsCone_infiniteDihedral_subset (interior_subset h.2.1)
    norm_num at this⟩

/-- A form of sum zero is not in the interior of the cone of the infinite dihedral group. -/
theorem notMem_interior_infiniteDihedral {f : Fin 2 → ℝ} (hf : f 0 + f 1 = 0) :
    f ∉ interior infiniteDihedral.titsCone := fun h0 => by
  have hc : Continuous fun t : ℝ => (fun i => f i + t : Fin 2 → ℝ) :=
    continuous_pi fun _ => continuous_const.add continuous_id
  have hmem := hc.continuousAt.preimage_mem_nhds (x := 0)
    (isOpen_interior.mem_nhds (by simpa using h0))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have ht : (-(ε / 2)) ∈ Metric.ball (0 : ℝ) ε := by simp [abs_of_pos hε, hε]
  have := titsCone_infiniteDihedral_subset (interior_subset (hball ht))
  linarith

/-- The origin is not in the interior of the cone of the infinite dihedral group, so no point
over it is in the tube, though `i (1, -1)` lies on no complexified hyperplane. -/
theorem zero_real_not_mem_titsTubeComplement :
    ∀ M : CoxeterMatrix (Fin 2), M.M 0 1 = 0 →
      ((0 : Fin 2 → ℝ), ![1, -1]) ∉ M.tubeArrangementComplement :=
  fun M hM h => by
  obtain rfl := eq_infiniteDihedral M hM
  exact notMem_interior_infiniteDihedral (by simp) h.1

/-- An imaginary part `(1, -1)` on the edge of the cone keeps a point out of the square. -/
theorem edge_not_mem_square :
    ∀ M : CoxeterMatrix (Fin 2), M.M 0 1 = 0 → ∀ x : Fin 2 → ℝ,
      (x, ![1, -1]) ∉ M.squareArrangementComplement :=
  fun M hM x h => by
  obtain rfl := eq_infiniteDihedral M hM
  exact notMem_interior_infiniteDihedral (by simp) h.2.1

/-- A point whose real part is outside the cone is outside the tube. -/
theorem real_outside_cone_not_mem (y : Fin 2 → ℝ) :
    (![-1, 0], y) ∉ infiniteDihedral.tubeArrangementComplement := fun h =>
  not_mem_titsCone_infiniteDihedral (interior_subset h.1)

end CoxeterMatrix.ArtinOrbitSpaceSanity
