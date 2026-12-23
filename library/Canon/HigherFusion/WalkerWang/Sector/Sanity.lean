/-
Tests for the sectors along the boundary of the half space.
-/
import Canon.HigherFusion.WalkerWang.Sector
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.ToricExchange
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ChargedSector.StringSector
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ExchangeLaws
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.InnerSectors
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SectorIsometry
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SiteOperators
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.TailProjection

/-!
# Tests for the sectors along the boundary

* Cones: the half planes are cones, the forbidden direction is in none, none is a full plane, and
  pushed along their middle they shrink; turned counterclockwise from the south the east is met
  before the west.
* The auxiliary algebra contains every observable and lies in the von Neumann algebra of the
  representation. In the product representation it holds the reflection at the configurations
  that are empty along a tail, which is no observable, and not the projection onto the vacuum.
* Intertwiners compose, adjoints turn them round, and those of the identity to itself are central.
* The identity and conjugations by unitaries of finite volumes are sectors, so is conjugation by
  the reflection at a tail, and sectors compose; a conjugation by a unitary with tails everywhere
  in the forbidden direction is none.
* For embeddings of the semion sites that entangle the edges of each ring about the origin there
  is a charged sector for every forbidden direction: the strong limit of the conjugations with
  the first pieces of a string, its own inverse, with no intertwiner to or from the identity, so
  conjugation by no unitary of the auxiliary algebra.
* For two such conjugations the exchange is `w' w w'* w*` in the product representation, for
  either orientation, and no other element.
* For the toric code on the qubits of the boundary plane the strings of the two kinds give two
  charged sectors, localised in cones of the east and of the west, whose exchange is `-1` when
  one turns counterclockwise and `1` clockwise; in the other order of the two it is `1`.
* An exchange is unique and unitary, intertwines the two products and is natural. Coordinates of
  sectors have a trivial exchange with the vacuum, no two equal sectors, every irreducible sector
  up to a unitary once, symmetric fusion multiplicities, unitary exchange matrices and, for the
  other orientation, the adjoint matrices; the splittings are bases of the intertwiners, `F`
  holds the amplitudes between the two kinds of tree, and the exchange matrices are a braiding of
  the fusion theory, with both hexagon equations; the trivial theory has them in
  the representation of its one state, with the exchange one and not minus one.
-/

namespace HigherFusion.WalkerWang.SectorTest

open Quantum.Lattice

section Cones

/-- The upper half plane, avoiding the downward direction. -/
noncomputable def upperHalf : Cone (-(Real.pi / 2)) where
  apex := (0, 0)
  start := 0
  finish := Real.pi
  lt_start := by linarith [Real.pi_pos]
  start_lt_finish := Real.pi_pos
  finish_lt := by linarith [Real.pi_pos]

/-- The upper half plane holds exactly the sites, of every depth, with a positive second
coordinate. -/
theorem cone_upperHalf (s : Site) : s ∈ upperHalf.sites ↔ 0 < (basePoint s).2.1 := by
  constructor
  · rintro ⟨t, ⟨h₀, h₁⟩, r, hr, -, hy⟩
    have h : (0 : ℝ) < r * Real.sin t := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h₀ h₁)
    have : (0 : ℝ) < ((basePoint s).2.1 : ℝ) := by
      rw [hy]
      simpa [upperHalf] using h
    exact_mod_cast this
  · intro h
    set z : ℂ := ⟨((basePoint s).1 : ℝ), ((basePoint s).2.1 : ℝ)⟩ with hz
    have him : 0 < z.im := show (0 : ℝ) < ((basePoint s).2.1 : ℝ) by exact_mod_cast h
    have hz0 : z ≠ 0 := fun e => by simp [e] at him
    refine ⟨z.arg, ⟨?_, ?_⟩, ‖z‖, norm_pos_iff.2 hz0, ?_, ?_⟩
    · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun e =>
        him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact lt_of_le_of_ne (Complex.arg_le_pi z) fun e => him.ne' (Complex.arg_eq_pi_iff.1 e).2
    · rw [Complex.cos_arg hz0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
      simp [upperHalf, hz]
    · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]
      simp [upperHalf, hz]

/-- Pushed by `2` it holds those with second coordinate above `2`. -/
theorem cone_upperHalf_push (s : Site) :
    s ∈ (upperHalf.push 2).sites → 2 < (basePoint s).2.1 := by
  rintro ⟨t, ⟨h₀, h₁⟩, r, hr, -, hy⟩
  have h : (0 : ℝ) < r * Real.sin t := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h₀ h₁)
  have : (2 : ℝ) < ((basePoint s).2.1 : ℝ) := by
    rw [hy]
    simp [upperHalf, Cone.push]
    linarith
  exact_mod_cast this

/-- No cone is opened by a full turn. -/
theorem cone_lt_full_turn {θ₀ : ℝ} (C : Cone θ₀) : C.finish - C.start < 2 * Real.pi := by
  linarith [C.lt_start, C.finish_lt]

/-- There are sites over every cone, however narrow it is. -/
theorem cone_sites_nonempty {θ₀ : ℝ} (C : Cone θ₀) : C.sites.Nonempty := by
  set m : ℝ := (C.start + C.finish) / 2 with hm
  have hal : 0 < (C.finish - C.start) / 2 := by linarith [C.start_lt_finish]
  obtain ⟨δ, hδ, harg⟩ :=
    Metric.continuousAt_iff.1 (Complex.continuousAt_arg Complex.one_mem_slitPlane) _ hal
  set r : ℝ := 2 / δ + 2 with hr
  have hr0 : 0 < r := by positivity
  set x : ℤ := round (C.apex.1 + r * Real.cos m)
  set y : ℤ := round (C.apex.2 + r * Real.sin m)
  set z : ℂ := ⟨x - C.apex.1, y - C.apex.2⟩ with hz
  set u : ℂ := z / (r * Complex.exp (m * Complex.I)) with hu
  have hne : (r : ℂ) * Complex.exp (m * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)
  have hd : ‖z - r * Complex.exp (m * Complex.I)‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := abs_sub_round (C.apex.1 + r * Real.cos m)
    have h2 := abs_sub_round (C.apex.2 + r * Real.sin m)
    rw [abs_sub_comm] at h1 h2
    simp only [hz, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_sub]
    linarith
  have hu1 : dist u 1 < δ := by
    rw [dist_eq_norm, hu, div_sub_one hne, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_of_nonneg hr0.le, div_lt_iff₀ hr0, hr, mul_add,
      mul_div_cancel₀ _ hδ.ne']
    linarith
  have ha := harg hu1
  rw [dist_eq_norm, Complex.arg_one, sub_zero, Real.norm_eq_abs, abs_lt] at ha
  have hu0 : u ≠ 0 := fun e => by
    have : (1 : ℝ) ≤ ‖z - r * Complex.exp (m * Complex.I)‖ / r := by
      rw [show ‖z - r * Complex.exp (m * Complex.I)‖ / r = ‖u - 1‖ by
        rw [hu, div_sub_one hne, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg hr0.le]]
      simp [e]
    rw [le_div_iff₀ hr0, one_mul] at this
    have : 0 < 2 / δ := by positivity
    linarith
  have hzu : z = ((r * ‖u‖ : ℝ) : ℂ) * Complex.exp (((m + u.arg : ℝ) : ℂ) * Complex.I) := by
    rw [← div_mul_cancel₀ z hne, ← hu]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  refine ⟨Sum.inl (Sum.inl ((x, y, 0), 0)), m + u.arg, ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    r * ‖u‖, mul_pos hr0 (norm_pos_iff.2 hu0), ?_, ?_⟩
  · have := congrArg Complex.re hzu
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hz] at this
    simp only [basePoint] at this ⊢
    linarith
  · have := congrArg Complex.im hzu
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hz] at this
    simp only [basePoint] at this ⊢
    linarith

/-- Far out the forbidden direction lies outside every cone. -/
theorem cone_forbidden (C : Cone 0) : ∃ N, ∀ n ≥ N, axisSite n ∉ C.sites :=
  C.exists_axisSite_notMem

/-- Pushed along its middle a cone stays within itself. -/
theorem cone_push_subset {θ₀ : ℝ} (C : Cone θ₀) {t : ℝ} (ht : 0 ≤ t) :
    (C.push t).sites ⊆ C.sites :=
  C.sites_push_subset ht

/-- Every finite volume lies over a cone, in every direction that is forbidden. -/
theorem cone_cover (θ₀ : ℝ) (X : Finset Site) : ∃ C : Cone θ₀, ↑X ⊆ C.sites :=
  Cone.exists_subset_sites θ₀ X

/-- A site to the right lies in the cone that opens to the right. -/
theorem cone_right (C : Cone (-Real.pi)) (ha : C.apex = (0, 0)) (h₀ : C.start = -(Real.pi / 2))
    (h₁ : C.finish = Real.pi / 2) : (Sum.inl (Sum.inl (((1 : ℤ), 0, 0), 0)) : Site) ∈ C.sites :=
  ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, 1, one_pos,
    by simp [ha, basePoint], by simp [ha, basePoint]⟩

/-- A cone that opens upwards is pushed upwards. -/
theorem cone_push_apex (C : Cone (-(Real.pi / 2))) (h₀ : C.start = 0) (h₁ : C.finish = Real.pi)
    (t : ℝ) : (C.push t).apex = (C.apex.1, C.apex.2 + t) := by
  simp [Cone.push, h₀, h₁]

/-- The site one step to the east of the origin of the boundary plane. -/
def east : Site := Sum.inl (Sum.inl (((1 : ℤ), 0, 0), 0))

/-- The site one step to the west. -/
def west : Site := Sum.inl (Sum.inl (((-1 : ℤ), 0, 0), 0))

/-- Turned counterclockwise from the south the east is met before the west, and clockwise the west
before the east: a cone over the west comes counterclockwise after one over the east, and not
clockwise, and none over the east comes counterclockwise after one over the west. -/
theorem comesAfter_west_east :
    (∃ W E : Cone (-(Real.pi / 2)), W.apex = (0, 0) ∧ E.apex = (0, 0) ∧ west ∈ W.sites ∧
      east ∈ E.sites ∧ W.ComesAfter true E) ∧
    ∀ W E : Cone (-(Real.pi / 2)), W.apex = (0, 0) → E.apex = (0, 0) → west ∈ W.sites →
      east ∈ E.sites → ¬W.ComesAfter false E ∧ ¬E.ComesAfter true W := by
  have hπ := Real.pi_pos
  constructor
  · let W : Cone (-(Real.pi / 2)) := ⟨(0, 0), 3 * Real.pi / 4, 5 * Real.pi / 4, by linarith,
      by linarith, by linarith⟩
    let E : Cone (-(Real.pi / 2)) := ⟨(0, 0), -(Real.pi / 4), Real.pi / 4, by linarith,
      by linarith, by linarith⟩
    refine ⟨W, E, rfl, rfl, ⟨Real.pi, ⟨?_, ?_⟩, 1, one_pos, ?_, ?_⟩,
      ⟨0, ⟨?_, ?_⟩, 1, one_pos, ?_, ?_⟩, rfl, ?_⟩ <;>
    simp [W, E, west, east, basePoint] <;> linarith
  · intro W E hW hE hw he
    obtain ⟨t, ⟨ht₁, ht₂⟩, r, hr, hx, hy⟩ := hw
    obtain ⟨u, ⟨hu₁, hu₂⟩, q, hq, hx', hy'⟩ := he
    simp only [hW, west, basePoint, zero_add, Int.cast_neg, Int.cast_one, Int.cast_zero] at hx hy
    simp only [hE, east, basePoint, zero_add, Int.cast_one, Int.cast_zero] at hx' hy'
    have key : u < t := by
      have hst : Real.sin t = 0 := (mul_eq_zero.1 hy.symm).resolve_left hr.ne'
      have hsu : Real.sin u = 0 := (mul_eq_zero.1 hy'.symm).resolve_left hq.ne'
      have hct : Real.cos t < 0 := by nlinarith
      have hcu : 0 < Real.cos u := by nlinarith
      have ht : Real.pi / 2 < t := by
        by_contra h
        exact absurd hct (not_lt.2 (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by linarith [W.lt_start]) (not_lt.1 h)))
      have hu : u < Real.pi / 2 := by
        by_contra h
        exact absurd hcu (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h)
          (by linarith [E.finish_lt])))
      linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.2
      simp only [Bool.false_eq_true, if_false] at this
      linarith
    · have := h.2
      simp only [if_true] at this
      linarith

end Cones

section General

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (localDim T) ι)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {θ₀ : ℝ}

/-- Every observable is in the auxiliary algebra, and so is the algebra of every cone. -/
theorem auxiliaryAlgebra_contains (a : A) (C : Cone θ₀) :
    π a ∈ auxiliaryAlgebra hι π θ₀ ∧
      ∀ x ∈ regionVonNeumann hι π C.sites, x ∈ auxiliaryAlgebra hι π θ₀ :=
  ⟨apply_mem_auxiliaryAlgebra hι π θ₀ a, fun _ h => mem_auxiliaryAlgebra_of_cone hι π C h⟩

/-- The auxiliary algebra is closed and lies in the von Neumann algebra of the representation. -/
theorem auxiliaryAlgebra_bounds :
    IsClosed (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H)) ∧
      ∀ x ∈ auxiliaryAlgebra hι π θ₀, x ∈ π.generatedVonNeumannAlgebra := by
  refine ⟨StarSubalgebra.isClosed_topologicalClosure _, fun x hx => ?_⟩
  have hle : auxiliaryAlgebra hι π θ₀ ≤
      StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range π) : Set (H →L[ℂ] H)) := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
    · refine Set.iUnion_subset fun C y hy => ?_
      refine StarSubalgebra.centralizer_le ℂ _ _ (StarSubalgebra.centralizer_le ℂ _ _ ?_) hy
      rintro _ ⟨b, rfl⟩
      exact ⟨b.1, rfl⟩
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
  exact hle hx

/-- One is an intertwiner of an endomorphism with itself and composites of intertwiners are
intertwiners. -/
theorem intertwiner_category
    (ρ σ τ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (s t : auxiliaryAlgebra hι π θ₀) (hs : IsIntertwiner hι π ρ σ s)
    (ht : IsIntertwiner hι π σ τ t) :
    IsIntertwiner hι π ρ ρ 1 ∧ IsIntertwiner hι π ρ τ (t * s) :=
  ⟨fun x => by simp, fun x => by rw [mul_assoc, hs x, ← mul_assoc, ht x, mul_assoc]⟩

/-- The adjoint of an intertwiner goes the other way. -/
theorem intertwiner_star
    (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (t : auxiliaryAlgebra hι π θ₀) (ht : IsIntertwiner hι π ρ σ t) :
    IsIntertwiner hι π σ ρ (star t) := fun x => by
  have := congrArg star (ht (star x))
  rw [star_mul, star_mul, map_star, map_star, star_star, star_star] at this
  exact this.symm

/-- Conjugation is intertwined with the identity by its unitary. -/
theorem intertwiner_inner (w : unitary (auxiliaryAlgebra hι π θ₀)) :
    IsIntertwiner hι π (StarAlgHom.id ℂ _) (Unitary.conjStarAlgAut ℂ _ w).toStarAlgHom w :=
  fun x => by
    change (w : auxiliaryAlgebra hι π θ₀) * StarAlgHom.id ℂ _ x = innerEnd hι π w x * w
    rw [innerEnd_apply, mul_assoc, Unitary.coe_star_mul_self, mul_one]
    rfl

/-- The identity is a sector, and so is conjugation by a unitary of a finite volume. -/
theorem sector_examples (w : unitary A) (X : Finset Site) (a : VolumeOp (localDim T) X)
    (hw : (w : A) = ι X a) :
    IsSector hι π (StarAlgHom.id ℂ (auxiliaryAlgebra hι π θ₀)) ∧
      IsSector hι π (innerEnd hι π (auxUnitary hι π θ₀ w)) := by
  obtain ⟨C, -⟩ := Cone.exists_subset_sites θ₀ ∅
  exact ⟨⟨⟨C, isTransporter_one_id hι π C⟩, fun C => ⟨1, isTransporter_one_id hι π C⟩⟩,
    isSector_innerEnd hι π w X a hw⟩

/-- For either orientation there are two cones, one of which comes after the other. -/
theorem comesAfter_exists (θ₀ : ℝ) (ccw : Bool) :
    ∃ C C' : Cone θ₀, C.ComesAfter ccw C' := Cone.exists_comesAfter θ₀ ccw

/-- An exchange of two conjugations can only be `w' w w'* w*`. -/
theorem exchange_inner_eq (ccw : Bool) (w w' : unitary (auxiliaryAlgebra hι π θ₀))
    (ε : auxiliaryAlgebra hι π θ₀)
    (h : IsExchange hι π ccw (innerEnd hι π w) (innerEnd hι π w') ε) :
    ε = (w' : auxiliaryAlgebra hι π θ₀) * w * star (w' : auxiliaryAlgebra hι π θ₀) *
      star (w : auxiliaryAlgebra hι π θ₀) := by
  obtain ⟨E, E', hE⟩ := comesAfter_exists θ₀ ccw
  obtain ⟨N, hN⟩ := h.2.2 E E' hE
  rw [hN N le_rfl _ _ (isTransporter_star_innerEnd hι π _ w)
    (isTransporter_star_innerEnd hι π _ w')]
  simp only [innerEnd_apply, star_mul, star_star, mul_assoc]
  rw [← mul_assoc (star (w' : auxiliaryAlgebra hι π θ₀)) (w' : auxiliaryAlgebra hι π θ₀),
    Unitary.coe_star_mul_self, one_mul,
    ← mul_assoc (star (w : auxiliaryAlgebra hι π θ₀)) (w : auxiliaryAlgebra hι π θ₀),
    Unitary.coe_star_mul_self, one_mul]

/-- Turning the orientation round inverts the exchange and swaps the two sectors. -/
theorem exchange_reverse (ccw : Bool)
    (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (ε : auxiliaryAlgebra hι π θ₀) :
    IsExchange hι π ccw ρ σ ε → IsExchange hι π (!ccw) σ ρ (star ε) := by
  rintro ⟨hρ, hσ, h⟩
  refine ⟨hσ, hρ, fun C C' hC => ?_⟩
  obtain ⟨N, hN⟩ := h C' C ⟨hC.1.symm, by cases ccw <;> simpa using hC.2⟩
  refine ⟨N, fun t ht u v hu hv => ?_⟩
  rw [hN t ht v u hv hu]
  simp only [star_mul, star_star, mul_assoc]

/-- Coordinates have no two equal sectors. -/
theorem coordinates_distinct (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀)
    (h : IsSectorCoordinates hι π ccw R ρ e ε) : Function.Injective ρ := by
  intro a b hab
  by_contra hne
  exact h.one_ne_zero (h.inequivalent a b 1 hne (fun x => by simp [hab]))

/-- In coordinates the exchange with the vacuum is trivial. -/
theorem coordinates_exchange_one (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀)
    (h : IsSectorCoordinates hι π ccw R ρ e ε) (a : M) :
    ε T.one a = 1 ∧ ε a T.one = 1 := by
  have huu : ∀ (b : M) (E : Cone θ₀) u, IsTransporter hι π (ρ b) E u → star u * u = 1 :=
    fun b E u hu => (Unitary.mem_iff.1 hu.1).1
  obtain ⟨E, E', hE⟩ := comesAfter_exists θ₀ ccw
  constructor
  · obtain ⟨N, hN⟩ := (h.isExchange T.one a).2.2 E E' hE
    obtain ⟨v, hv⟩ := (h.isExchange a a).1.transportable (E'.push N)
    rw [hN N le_rfl 1 v (by rw [h.map_one]; exact isTransporter_one_id hι π _) hv, h.map_one]
    simp [huu a _ v hv]
  · obtain ⟨N, hN⟩ := (h.isExchange a T.one).2.2 E E' hE
    obtain ⟨u, hu⟩ := (h.isExchange a a).1.transportable (E.push N)
    rw [hN N le_rfl u 1 hu (by rw [h.map_one]; exact isTransporter_one_id hι π _), h.map_one]
    simp [huu a _ u hu]

/-- Only sectors have an exchange. -/
theorem exchange_isSector (ccw : Bool)
    (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (ε : auxiliaryAlgebra hι π θ₀) (h : IsExchange hι π ccw ρ σ ε) :
    IsSector hι π ρ ∧ IsSector hι π σ := ⟨h.1, h.2.1⟩

/-- The sectors of coordinates are sectors. -/
theorem coordinates_isSector (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε) (a : M) :
    IsSector hι π (ρ a) := (h.isExchange a a).1

/-- Two sectors have one exchange only. -/
theorem exchange_unique (ccw : Bool)
    (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (ε ε' : auxiliaryAlgebra hι π θ₀) (h : IsExchange hι π ccw ρ σ ε)
    (h' : IsExchange hι π ccw ρ σ ε') : ε = ε' := by
  obtain ⟨E, E', hE⟩ := comesAfter_exists θ₀ ccw
  obtain ⟨N, hN⟩ := h.2.2 E E' hE
  obtain ⟨N', hN'⟩ := h'.2.2 E E' hE
  obtain ⟨u, hu⟩ := h.1.transportable (E.push (max N N'))
  obtain ⟨v, hv⟩ := h.2.1.transportable (E'.push (max N N'))
  rw [hN _ (le_max_left _ _) u v hu hv, hN' _ (le_max_right _ _) u v hu hv]

/-- An exchange is unitary. -/
theorem exchange_unitary (ccw : Bool)
    (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (ε : auxiliaryAlgebra hι π θ₀) (h : IsExchange hι π ccw ρ σ ε) :
    ε ∈ unitary (auxiliaryAlgebra hι π θ₀) := h.mem_unitary

/-- An exchange intertwines the products of its two sectors in the two orders. -/
theorem exchange_intertwines (ccw : Bool)
    (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (ε : auxiliaryAlgebra hι π θ₀) (h : IsExchange hι π ccw ρ σ ε) :
    IsIntertwiner hι π (ρ.comp σ) (σ.comp ρ) ε := h.intertwines

/-- Exchanges are natural: an intertwiner of the second sectors passes the first. -/
theorem exchange_natural (ccw : Bool)
    (ρ σ τ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (ε ε' s : auxiliaryAlgebra hι π θ₀) (h : IsExchange hι π ccw ρ σ ε)
    (h' : IsExchange hι π ccw ρ τ ε') (hs : IsIntertwiner hι π σ τ s) :
    ε' * ρ s = s * ε := h.natural h' hs

/-- The composite of two sectors is a sector. -/
theorem sector_comp (ρ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (hρ : IsSector hι π ρ) (hσ : IsSector hι π σ) : IsSector hι π (ρ.comp σ) := by
  have hcomp : ∀ {C : Cone θ₀} {u v}, IsTransporter hι π ρ C u → IsTransporter hι π σ C v →
      IsTransporter hι π (ρ.comp σ) C (u * ρ v) := by
    intro C u v hu hv
    have e : ∀ x, u * ρ x = x * u → v * σ x = x * v → u * ρ v * ρ.comp σ x = x * (u * ρ v) := by
      intro x h1 h2
      rw [StarAlgHom.comp_apply, mul_assoc, ← map_mul, h2, map_mul, ← mul_assoc, h1, mul_assoc]
    exact ⟨mul_mem hu.1 (Unitary.map_mem ρ hv.1),
      fun x a ha hx => e x (hu.2.1 x a ha hx) (hv.2.1 x a ha hx),
      fun C' hd x hx => e x (hu.2.2 C' hd x hx) (hv.2.2 C' hd x hx)⟩
  refine ⟨?_, fun C => ?_⟩
  · obtain ⟨C₁, h1⟩ := hρ.localised
    obtain ⟨C₂, h2⟩ := hσ.localised
    obtain ⟨C, s1, s2⟩ := C₁.exists_supset C₂
    have hw : ∀ {τ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀} {D : Cone θ₀},
        D.sites ⊆ C.sites → IsTransporter hι π τ D 1 → IsTransporter hι π τ C 1 := by
      intro τ D hD hτ
      exact ⟨hτ.1, fun x a ha hx => hτ.2.1 x a (regionAlgebra_mono hι (Set.compl_subset_compl.2 hD)
        ha) hx, fun C' hd x hx => hτ.2.2 C' (hd.mono_right hD) x hx⟩
    refine ⟨C, ?_⟩
    simpa using hcomp (hw s1 h1) (hw s2 h2)
  · obtain ⟨u, hu⟩ := hρ.transportable C
    obtain ⟨v, hv⟩ := hσ.transportable C
    exact ⟨_, hcomp hu hv⟩

/-- In coordinates the fusion multiplicities are symmetric and the exchange matrices unitary. -/
theorem coordinates_braiding (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε) (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V b a c) ∧
      R a b c * (R a b c).conjTranspose = 1 ∧ (R a b c).conjTranspose * R a b c = 1 := by
  have hrow : ∀ a b c, R a b c * (R a b c).conjTranspose = 1 := by
    intro a b c
    ext i j
    have h1 : star (ε a b * e a b c j) * (ε a b * e a b c i) = if j = i then 1 else 0 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star (ε a b)),
        Unitary.star_mul_self_of_mem (exchange_unitary hι π ccw _ _ _ (h.isExchange a b)), one_mul,
        h.orthonormal]
    simp only [h.braiding, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, h.orthonormal, smul_smul, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    rw [← Finset.sum_smul] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    have hinj : ∀ z w : ℂ, z • (1 : auxiliaryAlgebra hι π θ₀) = w • 1 → z = w := fun z w hzw => by
      by_contra hne
      rw [← sub_eq_zero, ← sub_smul] at hzw
      exact h.one_ne_zero ((smul_eq_zero.1 hzw).resolve_left (sub_ne_zero.2 hne))
    refine hinj _ _ ?_
    rw [Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp only [eq_comm (a := i) (b := j)]
    rw [← h1]
  have hle : ∀ a b c, Fintype.card (T.V a b c) ≤ Fintype.card (T.V b a c) := fun a b c => by
    have := congrArg Matrix.rank (hrow a b c)
    rw [Matrix.rank_one] at this
    exact this ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  exact ⟨(hle a b c).antisymm (hle b a c), hrow a b c,
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ ((hle a b c).antisymm (hle b a c))).1 (hrow a b c)⟩

/-- In coordinates the channels of a fusion are orthogonal and so are the trees that first split
into `a` and `q` and then `q`: the matrix `T.F` holds the amplitudes of these trees in the trees
that first split into `p` and `c`. -/
theorem coordinates_amplitude (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε) :
    (∀ a b c c' ψ ψ', c ≠ c' → star (e a b c ψ) * e a b c' ψ' = 0) ∧
    (∀ a b c u (r r' : Σ q, T.V a q u × T.V b c q),
      star (ρ a (e b c r.1 r.2.2) * e a r.1 u r.2.1) * (ρ a (e b c r'.1 r'.2.2) * e a r'.1 u r'.2.1) =
        if r = r' then 1 else 0) ∧
    ∀ a b c u (l : Σ p, T.V a b p × T.V p c u) (r : Σ q, T.V a q u × T.V b c q),
      star (ρ a (e b c r.1 r.2.2) * e a r.1 u r.2.1) * (e a b l.1 l.2.1 * e l.1 c u l.2.2) =
        T.F a b c u l r • 1 := by
  have hne : ∀ a b c c' ψ ψ', c ≠ c' → star (e a b c ψ) * e a b c' ψ' = 0 :=
    fun a b c c' ψ ψ' hc => h.inequivalent c' c _ (Ne.symm hc)
      ((intertwiner_category hι π (ρ c') ((ρ a).comp (ρ b)) (ρ c) (e a b c' ψ') _
        (h.isIntertwiner a b c' ψ') (intertwiner_star hι π _ _ _ (h.isIntertwiner a b c ψ))).2)
  have htree : ∀ a b c u (r r' : Σ q, T.V a q u × T.V b c q),
      star (ρ a (e b c r.1 r.2.2) * e a r.1 u r.2.1) *
        (ρ a (e b c r'.1 r'.2.2) * e a r'.1 u r'.2.1) = if r = r' then 1 else 0 := by
    rintro a b c u ⟨q, g, k⟩ ⟨q', g', k'⟩
    rw [star_mul, ← map_star, mul_assoc, ← mul_assoc (ρ a (star (e b c q k))), ← map_mul]
    rcases eq_or_ne q q' with rfl | hq
    · rw [h.orthonormal]
      rcases eq_or_ne k k' with rfl | hk
      · simp [map_one, one_mul, h.orthonormal]
      · simp [hk]
    · simp [hne _ _ _ _ _ _ hq, hq]
  refine ⟨hne, htree, fun a b c u l r => ?_⟩
  rw [h.assoc, Finset.mul_sum]
  simp only [mul_smul_comm, htree, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- An irreducible sector is carried by a unitary onto exactly one of the sectors of coordinates. -/
theorem coordinates_exhaustive (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε)
    (σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀) (hσ : IsSector hι π σ)
    (hirr : ∀ t, IsIntertwiner hι π σ σ t → ∃ z : ℂ, t = z • 1) :
    ∃! a, ∃ u ∈ unitary (auxiliaryAlgebra hι π θ₀), IsIntertwiner hι π (ρ a) σ u := by
  obtain ⟨n, l, v, hv, horth, hsum⟩ := h.exhaustive σ hσ <|
    Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {1}) <| Submodule.span_le.2 fun t ht => by
      obtain ⟨z, rfl⟩ := hirr t ht
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨i⟩ : Nonempty (Fin n) := not_isEmpty_iff.1 fun hn => h.one_ne_zero <| by
    rw [← hsum, Finset.sum_of_isEmpty]
  have hvv : star (v i) * v i = 1 := by simpa using horth i i
  obtain ⟨z, hz⟩ := hirr _ ((intertwiner_category hι π σ (ρ (l i)) σ _ _
    (intertwiner_star hι π _ _ _ (hv i)) (hv i)).2)
  have hvu : v i * star (v i) = 1 := by
    have e : z • (1 : auxiliaryAlgebra hι π θ₀) = 1 := by
      calc z • (1 : auxiliaryAlgebra hι π θ₀) = star (v i) * (z • 1) * v i := by
            rw [mul_smul_comm, mul_one, smul_mul_assoc, hvv]
        _ = 1 := by rw [← hz, ← mul_assoc, hvv, one_mul, hvv]
    rw [hz, e]
  refine ⟨l i, ⟨v i, Unitary.mem_iff.2 ⟨hvv, hvu⟩, hv i⟩, ?_⟩
  rintro b ⟨w, hwu, hw⟩
  by_contra hb
  have h0 := h.inequivalent b (l i) _ hb
    ((intertwiner_category hι π (ρ b) σ (ρ (l i)) w _ hw (intertwiner_star hι π _ _ _ (hv i))).2)
  refine h.one_ne_zero ?_
  calc (1 : auxiliaryAlgebra hι π θ₀) = v i * (star (v i) * w) * star w := by
        rw [← mul_assoc, hvu, one_mul, Unitary.mul_star_self_of_mem hwu]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- The matrices of coordinates satisfy the hexagon equation. -/
theorem coordinates_hexagon (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε)
    (x y z u p q : M) (i : T.V x y p) (j : T.V p z u) (k : T.V y q u) (l : T.V z x q) :
    ∑ i' : T.V y x p, ∑ m : T.V x z q,
        R x y p i i' * T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * R x z q m l =
      ∑ r : M, ∑ g : T.V x r u, ∑ n : T.V y z r, ∑ g' : T.V r x u,
        T.F x y z u ⟨p, i, j⟩ ⟨r, g, n⟩ * R x r u g g' * T.F y z x u ⟨r, n, g'⟩ ⟨q, k, l⟩ := by
  obtain ⟨hne, htree, hamp⟩ := coordinates_amplitude hι π ccw R ρ e ε h
  have hinj : ∀ a b : ℂ, a • (1 : auxiliaryAlgebra hι π θ₀) = b • 1 → a = b := fun a b hab => by
    by_contra hd
    rw [← sub_eq_zero, ← sub_smul] at hab
    exact h.one_ne_zero ((smul_eq_zero.1 hab).resolve_left (sub_ne_zero.2 hd))
  set t : auxiliaryAlgebra hι π θ₀ := ρ y (e z x q l) * e y q u k
  set X : auxiliaryAlgebra hι π θ₀ := ρ y (ε x z) * ε x y * (e x y p i * e p z u j)
  have hA : star t * X = (∑ r : M, ∑ g : T.V x r u, ∑ n : T.V y z r, ∑ g' : T.V r x u,
      T.F x y z u ⟨p, i, j⟩ ⟨r, g, n⟩ * R x r u g g' * T.F y z x u ⟨r, n, g'⟩ ⟨q, k, l⟩) • 1 := by
    have hs : ∀ r : Σ r, T.V x r u × T.V y z r,
        star t * (ρ y (ε x z) * ε x y * (ρ x (e y z r.1 r.2.2) * e x r.1 u r.2.1)) =
          (∑ g', R x r.1 u r.2.1 g' * T.F y z x u ⟨r.1, r.2.2, g'⟩ ⟨q, k, l⟩) • 1 := by
      rintro ⟨r, g, n⟩
      rw [← mul_assoc (ρ y (ε x z) * ε x y),
        (h.isExchange x y).natural_comp (h.isExchange x z) (h.isExchange x r)
          (h.isIntertwiner y z r n), mul_assoc (e y z r n), h.braiding]
      simp only [Finset.mul_sum, mul_smul_comm, Finset.sum_smul, mul_smul]
      exact Finset.sum_congr rfl fun g' _ =>
        congrArg _ (hamp y z x u ⟨r, n, g'⟩ ⟨q, k, l⟩)
    simp only [X, h.assoc x y z u ⟨p, i, j⟩, Finset.mul_sum, mul_smul_comm, hs, smul_smul,
      ← Finset.sum_smul, Finset.mul_sum]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc]
  have hB : star t * X = (∑ i' : T.V y x p, ∑ m : T.V x z q,
      R x y p i i' * T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * R x z q m l) • 1 := by
    have hs : ∀ r : Σ r, T.V y r u × T.V x z r,
        star t * (ρ y (ε x z) * (ρ y (e x z r.1 r.2.2) * e y r.1 u r.2.1)) =
          ∑ m', R x z r.1 r.2.2 m' •
            if (⟨q, k, l⟩ : Σ r, T.V y r u × T.V z x r) = ⟨r.1, r.2.1, m'⟩ then 1 else 0 := by
      rintro ⟨r, g, m⟩
      rw [← mul_assoc (ρ y (ε x z)), ← map_mul, h.braiding]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Finset.mul_sum, mul_smul_comm]
      exact Finset.sum_congr rfl fun m' _ => congrArg _ (htree y z x u ⟨q, k, l⟩ ⟨r, g, m'⟩)
    have hl : ε x y * (e x y p i * e p z u j) =
        ∑ i', R x y p i i' • ∑ r : Σ r, T.V y r u × T.V x z r,
          T.F y x z u ⟨p, i', j⟩ r • (ρ y (e x z r.1 r.2.2) * e y r.1 u r.2.1) := by
      rw [← mul_assoc, h.braiding, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i' _ => by
        rw [smul_mul_assoc, h.assoc y x z u ⟨p, i', j⟩]
    rw [show X = ρ y (ε x z) * (ε x y * (e x y p i * e p z u j)) from mul_assoc _ _ _, hl]
    simp only [Finset.mul_sum, mul_smul_comm, hs, Finset.smul_sum, smul_smul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q (fun r _ hr => by simp [Ne.symm hr]) (by simp),
      Finset.sum_eq_single k (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single l (fun m' _ hm => by simp [Ne.symm hm]) (by simp), if_pos rfl]
  exact hinj _ _ (hB.symm.trans hA)

/-- The intertwiners from the sector `c` to the product of `a` and `b` are exactly the
combinations of the splittings, each in one way: there are as many independent ones as the fusion
multiplicity. -/
theorem coordinates_fusion_rules (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε) (a b c : M)
    (t : auxiliaryAlgebra hι π θ₀) (ht : IsIntertwiner hι π (ρ c) ((ρ a).comp (ρ b)) t) :
    ∃! z : T.V a b c → ℂ, t = ∑ ψ, z ψ • e a b c ψ := by
  have hi : ∀ c' ψ, IsIntertwiner hι π (ρ c) (ρ c') (star (e a b c' ψ) * t) := fun c' ψ =>
    (intertwiner_category hι π (ρ c) ((ρ a).comp (ρ b)) (ρ c') t _ ht
      (intertwiner_star hι π _ _ _ (h.isIntertwiner a b c' ψ))).2
  choose z hz using fun ψ => h.irreducible c _ (hi c ψ)
  refine ⟨z, ?_, fun w hw => funext fun ψ => ?_⟩
  · calc t = ∑ c', ∑ ψ, e a b c' ψ * (star (e a b c' ψ) * t) := by
          simp only [← mul_assoc, ← Finset.sum_mul, h.complete, one_mul]
      _ = ∑ ψ, z ψ • e a b c ψ := by
        rw [Fintype.sum_eq_single c fun c' hc => Finset.sum_eq_zero fun ψ _ => by
          rw [h.inequivalent c c' _ (Ne.symm hc) (hi c' ψ), mul_zero]]
        exact Finset.sum_congr rfl fun ψ _ => by rw [hz ψ, mul_smul_comm, mul_one]
  · have e1 := hz ψ
    rw [hw] at e1
    simp only [Finset.mul_sum, mul_smul_comm, h.orthonormal, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at e1
    by_contra hne
    rw [← sub_eq_zero, ← sub_smul] at e1
    exact h.one_ne_zero ((smul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hne))

/-- Coordinates for one orientation give coordinates with the adjoint matrices for the other. -/
theorem coordinates_reverse (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε) :
    IsSectorCoordinates hι π (!ccw) (fun a b c => (R b a c).conjTranspose) ρ e
      fun a b => star (ε b a) := by
  refine
    { h with
      isExchange := fun a b => exchange_reverse hι π ccw _ _ _ (h.isExchange b a)
      braiding := fun a b c ψ => ?_ }
  have hu := Unitary.star_mul_self_of_mem (exchange_unitary hι π ccw _ _ _ (h.isExchange b a))
  have h2 := (coordinates_braiding hι π ccw R ρ e ε h b a c).2.2
  have : e a b c ψ = ε b a * ∑ ψ', (R b a c).conjTranspose ψ ψ' • e b a c ψ' := by
    simp only [Finset.mul_sum, mul_smul_comm, h.braiding, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, h2, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  nth_rewrite 1 [this]
  rw [← mul_assoc, hu, one_mul]

/-- Coordinates with the matrices `R` make `R` a braiding of `T`: the associativity of the
sectors is `T.F` itself, as in the two hexagon equations of the fusion theory. -/
theorem coordinates_isBraiding (ccw : Bool) (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    (ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀))
    (e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀)
    (ε : M → M → auxiliaryAlgebra hι π θ₀) (h : IsSectorCoordinates hι π ccw R ρ e ε) :
    ∃ B : T.Braiding, B.R = R :=
  ⟨{ R := R
     R_mul_conjTranspose := fun a b c => (coordinates_braiding hι π ccw R ρ e ε h a b c).2.1
     conjTranspose_mul_R := fun a b c => (coordinates_braiding hι π ccw R ρ e ε h a b c).2.2
     hexagon := coordinates_hexagon hι π ccw R ρ e ε h
     hexagon_clockwise := coordinates_hexagon hι π (!ccw) _ ρ e _
       (coordinates_reverse hι π ccw R ρ e ε h) }, rfl⟩

/-- A sector is the identity, somewhere, on what lies outside some cone. -/
theorem sector_localised (ρ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)
    (h : IsSector hι π ρ) :
    ∃ C : Cone θ₀, ∀ (x : auxiliaryAlgebra hι π θ₀) (a : A), a ∈ hι.regionAlgebra C.sitesᶜ →
      (x : H →L[ℂ] H) = π a → ρ x = x := by
  obtain ⟨C, hC⟩ := h.localised
  exact ⟨C, fun x a ha hx => by simpa using hC.2.1 x a ha hx⟩

end General

section Product

/-- Two states at an edge for the semions and at least one everywhere. -/
theorem localDim_semion_pos (s : Site) : 1 ≤ localDim FusionTheory.semion s := by
  rcases s with e | x
  · exact Fintype.card_pos_iff.2 ⟨(1 : ℤˣ)⟩
  · exact Fintype.card_pos_iff.2
      ⟨⟨FusionTheory.semion.one, 1, 1, FusionTheory.semion.unitL 1⟩⟩

/-- The local dimensions of the semion model. -/
noncomputable abbrev semionDim : Site → ℕ := localDim FusionTheory.semion

/-- The product representation of the semion model. -/
noncomputable abbrev productRep :
    configAlgebra semionDim →⋆ₐ[ℂ] (ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim) :=
  (configAlgebra semionDim).subtype

/-- It represents a quasi-local algebra. -/
theorem semion_quasiLocal : IsQuasiLocalAlgebra semionDim (configEmbed semionDim) :=
  isQuasiLocalAlgebra_configEmbed localDim_semion_pos

/-- The auxiliary algebra of the product representation. -/
noncomputable abbrev productAux (θ₀ : ℝ) :=
  auxiliaryAlgebra semion_quasiLocal productRep θ₀

/-- What moves the identity into a cone commutes with all that lies outside. -/
theorem commutesOff_of_transporter {θ₀ : ℝ} {C : Cone θ₀} {u : productAux θ₀}
    (hu : IsTransporter semion_quasiLocal productRep (StarAlgHom.id ℂ _) C u) :
    CommutesOff C.sites (u : ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim) := by
  intro X hX a
  have h := hu.2.1 ⟨productRep (configEmbed semionDim X a),
    apply_mem_auxiliaryAlgebra semion_quasiLocal productRep θ₀ _⟩ (configEmbed semionDim X a)
    (apply_mem_regionAlgebra semion_quasiLocal X hX a) rfl
  exact congrArg Subtype.val h

/-- In the product representation conjugations have the exchange `w' w w'* w*` in either
orientation. -/
theorem exchange_product {θ₀ : ℝ} (ccw : Bool) (w w' : unitary (productAux θ₀))
    (hw : IsSector semion_quasiLocal productRep (innerEnd semion_quasiLocal productRep w))
    (hw' : IsSector semion_quasiLocal productRep (innerEnd semion_quasiLocal productRep w')) :
    IsExchange semion_quasiLocal productRep ccw (innerEnd semion_quasiLocal productRep w)
      (innerEnd semion_quasiLocal productRep w')
      ((w' : productAux θ₀) * w * star (w' : productAux θ₀) * star (w : productAux θ₀)) := by
  refine ⟨hw, hw', ?_⟩
  rintro C C' ⟨hC, hCC⟩
  refine ⟨0, fun t ht u v hu hv => ?_⟩
  have key : ∀ (E : Cone θ₀) (z : unitary (productAux θ₀)) (y : productAux θ₀),
      IsTransporter semion_quasiLocal productRep (innerEnd semion_quasiLocal productRep z) E y →
        IsTransporter semion_quasiLocal productRep (StarAlgHom.id ℂ _) E (y * z) := by
    intro E z y hy
    have e : ∀ x : productAux θ₀, y * innerEnd semion_quasiLocal productRep z x = x * y →
        y * (z : productAux θ₀) * x = x * (y * z) := by
      intro x hx
      rw [innerEnd_apply, ← mul_assoc, ← mul_assoc] at hx
      have := congrArg (· * (z : productAux θ₀)) hx
      simpa [mul_assoc] using this
    exact ⟨mul_mem hy.1 z.2, fun x a ha hx => e x (hy.2.1 x a ha hx),
      fun C'' hd x hx => e x (hy.2.2 C'' hd x hx)⟩
  have hdis : Disjoint (C.push t).sites (C'.push t).sites := by
    refine Disjoint.mono (C.sites_push_subset ht) (C'.sites_push_subset ht) ?_
    cases ccw
    · exact (Cone.disjoint_sites_of_finish_le_start C' C hC.symm (le_of_lt hCC)).symm
    · exact Cone.disjoint_sites_of_finish_le_start C C' hC (le_of_lt hCC)
  have hu' := key _ w u hu
  have hv' := key _ w' v hv
  have hc : (u * w) * (v * w') = (v * w') * (u * (w : productAux θ₀)) :=
    Subtype.ext (commute_of_commute_off hdis (commutesOff_of_transporter hu')
      (commutesOff_of_transporter hv')).eq
  have hcom : star (u * w) * star (v * w') * (u * w) * (v * w') = 1 := by
    rw [mul_assoc (star (u * w) * star (v * w')), hc, mul_assoc (star (u * w)),
      ← mul_assoc (star (v * w')), Unitary.star_mul_self_of_mem hv'.1, one_mul,
      Unitary.star_mul_self_of_mem hu'.1]
  calc (w' : productAux θ₀) * w * star (w' : productAux θ₀) * star (w : productAux θ₀)
      = w' * w * (star (u * w) * star (v * w') * (u * w) * (v * w')) *
          (star (w' : productAux θ₀) * star (w : productAux θ₀)) := by
        rw [hcom, mul_one, mul_assoc _ (star (w' : productAux θ₀))]
    _ = star (innerEnd semion_quasiLocal productRep w' u) * star v * u *
          innerEnd semion_quasiLocal productRep w v := by
        have e1 : ∀ (z : unitary (productAux θ₀)) (y : productAux θ₀),
            (z : productAux θ₀) * (star (z : productAux θ₀) * y) = y := fun z y => by
          rw [← mul_assoc, Unitary.mul_star_self_of_mem z.2, one_mul]
        simp only [innerEnd_apply, star_mul, star_star, mul_assoc, e1]

/-- An edge has two states. -/
theorem semionDim_axisSite (n : ℕ) : semionDim (axisSite n) = 2 :=
  (Fintype.card_congr (Equiv.refl ℤˣ)).trans Fintype.card_units_int

/-- The phases `1` and `-1` at an edge of the first axis. -/
noncomputable abbrev edgeSign (n : ℕ) : configAlgebra semionDim :=
  signAt (axisSite n) (semionDim_axisSite n)

/-- The phases `1` and `i` there. -/
noncomputable abbrev edgePhase (n : ℕ) : configAlgebra semionDim :=
  phaseAt (axisSite n) (semionDim_axisSite n)

/-- The exchange of the two states there. -/
noncomputable abbrev edgeFlip (n : ℕ) : configAlgebra semionDim :=
  flipAt (axisSite n) (semionDim_axisSite n)

/-- The products of the three observables at an edge. -/
theorem edge_products (n : ℕ) :
    edgeSign n * edgeSign n = 1 ∧ edgeFlip n * edgeFlip n = 1 ∧
      edgeSign n * edgeFlip n = -(edgeFlip n * edgeSign n) ∧
      star (edgePhase n) * edgePhase n = 1 ∧ edgePhase n * star (edgePhase n) = 1 ∧
      star (edgeSign n) = edgeSign n ∧ star (edgeFlip n) = edgeFlip n ∧
      edgePhase n * edgePhase n = edgeSign n ∧
      edgeFlip n * edgePhase n * edgeFlip n = Complex.I • star (edgePhase n) :=
  siteMatrix_products _ _

/-- An operator in the von Neumann algebra of a region commutes with the observables of a
disjoint one. -/
theorem commute_regionVonNeumann {Γ Γ' : Set Site} (hd : Disjoint Γ Γ')
    {x : ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim}
    (hx : x ∈ regionVonNeumann semion_quasiLocal productRep Γ) {b : configAlgebra semionDim}
    (hb : b ∈ semion_quasiLocal.regionAlgebra Γ') : Commute x (productRep b) := by
  have hmem : productRep b ∈ (StarSubalgebra.centralizer ℂ
      (Set.range (productRep.comp (semion_quasiLocal.regionAlgebra Γ).subtype)) :
        StarSubalgebra ℂ _) := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    exact ⟨((commute_of_mem_regionAlgebra semion_quasiLocal hd hc hb).map productRep).eq, by
      have := ((commute_of_mem_regionAlgebra semion_quasiLocal hd (star_mem hc) hb).map
        productRep).eq
      rwa [map_star] at this⟩
  exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ hmem).1).symm

/-- The algebra of the semion model is not zero. -/
local instance nontrivial_semion : Nontrivial (configAlgebra semionDim) :=
  nontrivial_configAlgebra localDim_semion_pos _ (semionDim_axisSite 0)

/-- The two observables at one edge do not commute. -/
theorem edge_not_commute (n : ℕ) : ¬Commute (edgeSign n) (edgeFlip n) :=
  not_commute_signAt_flipAt localDim_semion_pos _ _

/-- The unitary of the flip at an edge. -/
noncomputable def flipUnitary (n : ℕ) : unitary (configAlgebra semionDim) :=
  ⟨edgeFlip n, Unitary.mem_iff.2 ⟨by rw [(edge_products n).2.2.2.2.2.2.1, (edge_products n).2.1],
    by rw [(edge_products n).2.2.2.2.2.2.1, (edge_products n).2.1]⟩⟩

/-- The unitary of the sign at an edge. -/
noncomputable def signUnitary (n : ℕ) : unitary (configAlgebra semionDim) :=
  ⟨edgeSign n, Unitary.mem_iff.2 ⟨by rw [(edge_products n).2.2.2.2.2.1, (edge_products n).1],
    by rw [(edge_products n).2.2.2.2.2.1, (edge_products n).1]⟩⟩

/-- The unitary of the phase at an edge. -/
noncomputable def phaseUnitary (n : ℕ) : unitary (configAlgebra semionDim) :=
  ⟨edgePhase n, Unitary.mem_iff.2 ⟨(edge_products n).2.2.2.1, (edge_products n).2.2.2.2.1⟩⟩

/-- The image of such a unitary in the auxiliary algebra. -/
noncomputable abbrev inAux (θ₀ : ℝ) (w : unitary (configAlgebra semionDim)) :
    unitary (productAux θ₀) :=
  auxUnitary semion_quasiLocal productRep θ₀ w

/-- The observables inside the auxiliary algebra. -/
noncomputable def toAux (θ₀ : ℝ) : configAlgebra semionDim →⋆ₐ[ℂ] productAux θ₀ :=
  productRep.codRestrict _ fun a => apply_mem_auxiliaryAlgebra semion_quasiLocal productRep θ₀ a

/-- Different observables stay different. -/
theorem toAux_injective (θ₀ : ℝ) : Function.Injective (toAux θ₀) :=
  (StarAlgHom.injective_codRestrict productRep _ _).2 Subtype.val_injective

/-- The unitary images are the images. -/
theorem coe_inAux (θ₀ : ℝ) (w : unitary (configAlgebra semionDim)) :
    (inAux θ₀ w : productAux θ₀) = toAux θ₀ w := rfl

/-- The unitaries are the matrices. -/
theorem coe_unitaries (n : ℕ) :
    ((flipUnitary n : configAlgebra semionDim) = edgeFlip n) ∧
      ((signUnitary n : configAlgebra semionDim) = edgeSign n) ∧
      ((phaseUnitary n : configAlgebra semionDim) = edgePhase n) := ⟨rfl, rfl, rfl⟩

/-- The sign at an edge does not intertwine the identity with itself. -/
theorem intertwiner_nonexample (θ₀ : ℝ) :
    ¬IsIntertwiner semion_quasiLocal productRep (StarAlgHom.id ℂ (productAux θ₀))
      (StarAlgHom.id ℂ (productAux θ₀)) (inAux θ₀ (signUnitary 0)) := by
  intro h
  have h0 := h (toAux θ₀ (edgeFlip 0))
  simp only [StarAlgHom.coe_id, id_eq, coe_inAux, coe_unitaries, ← map_mul] at h0
  exact edge_not_commute 0 (toAux_injective θ₀ h0)

/-- The phase at an edge goes from the identity to its conjugation, not back. -/
theorem intertwiner_direction (θ₀ : ℝ) :
    ¬IsIntertwiner semion_quasiLocal productRep
      (innerEnd semion_quasiLocal productRep (inAux θ₀ (phaseUnitary 0)))
      (StarAlgHom.id ℂ (productAux θ₀)) (inAux θ₀ (phaseUnitary 0)) := by
  intro h
  have h0 := h (toAux θ₀ (edgeFlip 0))
  simp only [innerEnd_apply, StarAlgHom.coe_id, id_eq, coe_inAux, coe_unitaries, ← map_star,
    ← map_mul] at h0
  have h' := toAux_injective θ₀ h0
  have hss := (edge_products 0).2.2.2.2.2.2.2.1
  refine edge_not_commute 0 ?_
  calc edgeSign 0 * edgeFlip 0
      = edgePhase 0 * (edgePhase 0 * edgeFlip 0 * star (edgePhase 0)) * edgePhase 0 := by
        rw [mul_assoc, mul_assoc (edgePhase 0 * edgeFlip 0), (edge_products 0).2.2.2.1, mul_one,
          ← mul_assoc, hss]
    _ = edgeFlip 0 * edgeSign 0 := by rw [h', mul_assoc, hss]

/-- The flip and the sign at one edge have the exchange `-1`, and not `1`. -/
theorem exchange_sign (θ₀ : ℝ) (ccw : Bool) :
    IsExchange semion_quasiLocal productRep ccw
        (innerEnd semion_quasiLocal productRep (inAux θ₀ (flipUnitary 0)))
        (innerEnd semion_quasiLocal productRep (inAux θ₀ (signUnitary 0))) (-1) ∧
      ¬IsExchange semion_quasiLocal productRep ccw
        (innerEnd semion_quasiLocal productRep (inAux θ₀ (flipUnitary 0)))
        (innerEnd semion_quasiLocal productRep (inAux θ₀ (signUnitary 0))) 1 := by
  obtain ⟨hz, hx, hzx, -, -, hzs, hxs, -⟩ := edge_products 0
  have hv : edgeSign 0 * edgeFlip 0 * star (edgeSign 0) * star (edgeFlip 0) = -1 := by
    rw [hzs, hxs, hzx, neg_mul, neg_mul, mul_assoc (edgeFlip 0), hz, mul_one, hx]
  have hv' : ((inAux θ₀ (signUnitary 0) : productAux θ₀) * inAux θ₀ (flipUnitary 0) *
      star (inAux θ₀ (signUnitary 0) : productAux θ₀) *
        star (inAux θ₀ (flipUnitary 0) : productAux θ₀)) = -1 := by
    simp only [coe_inAux, coe_unitaries, ← map_star, ← map_mul, hv]
    rw [map_neg, map_one]
  refine ⟨hv' ▸ exchange_product ccw _ _ (isSector_innerEnd semion_quasiLocal productRep _ _ _ rfl)
    (isSector_innerEnd semion_quasiLocal productRep _ _ _ rfl), fun h => ?_⟩
  have h1 := exchange_inner_eq semion_quasiLocal productRep ccw _ _ _ h
  rw [hv', ← map_one (toAux θ₀), ← map_neg] at h1
  have h2 := toAux_injective θ₀ h1
  have h3 : (2 : ℂ) • (1 : configAlgebra semionDim) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h2
  exact one_ne_zero ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- The flip and the phase tell the exchange from its inverse. -/
theorem exchange_phase (θ₀ : ℝ) (ccw : Bool) :
    ¬IsExchange semion_quasiLocal productRep ccw
      (innerEnd semion_quasiLocal productRep (inAux θ₀ (flipUnitary 0)))
      (innerEnd semion_quasiLocal productRep (inAux θ₀ (phaseUnitary 0)))
      (toAux θ₀
        (edgeFlip 0 * edgePhase 0 * star (edgeFlip 0) * star (edgePhase 0))) := by
  intro h
  have h1 := exchange_inner_eq semion_quasiLocal productRep ccw _ _ _ h
  simp only [coe_inAux, coe_unitaries, ← map_star, ← map_mul] at h1
  obtain ⟨hz, hx, -, -, -, hzs, hxs', hss, hxs⟩ := edge_products 0
  have h2 := toAux_injective θ₀ h1
  have hxs'' : edgeFlip 0 * star (edgePhase 0) * edgeFlip 0 = (-Complex.I) • edgePhase 0 := by
    have := congrArg star hxs
    simpa [star_mul, hxs', mul_assoc] using this
  have hL : edgeFlip 0 * edgePhase 0 * star (edgeFlip 0) * star (edgePhase 0) =
      Complex.I • edgeSign 0 := by
    rw [hxs', hxs, smul_mul_assoc, ← star_mul, hss, hzs]
  have hR : edgePhase 0 * edgeFlip 0 * star (edgePhase 0) * star (edgeFlip 0) =
      (-Complex.I) • edgeSign 0 := by
    rw [hxs', mul_assoc, mul_assoc, ← mul_assoc (edgeFlip 0), hxs'', mul_smul_comm, hss]
  rw [hL, hR] at h2
  have h3 : (2 * Complex.I) • edgeSign 0 = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [h2]
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h4 := (smul_eq_zero.1 h3).resolve_left (by simp)
  rw [h4, mul_zero] at hz
  exact zero_ne_one hz

/-- The configuration with the first state everywhere. -/
noncomputable def vacuumConfig : FiniteConfig semionDim :=
  ⟨fun x => ⟨0, localDim_semion_pos x⟩, by simp⟩

open scoped Classical in
/-- The vacuum of the product representation. -/
noncomputable def vacuum : ConfigSpace semionDim :=
  lp.single 2 vacuumConfig 1

open scoped Classical in
/-- The flip at an edge takes the vacuum to a state orthogonal to it. -/
theorem flip_vacuum (n : ℕ) :
    inner ℂ vacuum (productRep (edgeFlip n) vacuum) = (0 : ℂ) ∧
      ‖productRep (edgeFlip n) vacuum‖ = 1 ∧ ‖vacuum‖ = 1 := by
  refine ⟨?_, ?_, by simp [vacuum]⟩
  · rw [vacuum, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    exact (entry_siteMatrix _ _ _ _ _ fun _ _ => rfl).trans (by simp [vacuumConfig, Fin.cast])
  · have hu : star (productRep (edgeFlip n)) * productRep (edgeFlip n) = 1 := by
      rw [← map_star, ← map_mul, (edge_products n).2.2.2.2.2.2.1, (edge_products n).2.1, map_one]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hu]
    simp [vacuum]

/-- Where the forbidden direction is the first axis, the projection onto the vacuum is not in
the auxiliary algebra. -/
theorem auxiliaryAlgebra_proper :
    (innerSL ℂ vacuum).smulRight vacuum ∉ productAux 0 := by
  set P := (innerSL ℂ vacuum).smulRight vacuum with hP
  let S : StarSubalgebra ℂ (ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim) :=
    { carrier := {x | ∃ N : ℕ, ∀ n ≥ N, Commute x (productRep (edgeFlip n))}
      one_mem' := ⟨0, fun n _ => Commute.one_left _⟩
      zero_mem' := ⟨0, fun n _ => Commute.zero_left _⟩
      algebraMap_mem' := fun r => ⟨0, fun n _ => Algebra.commute_algebraMap_left r _⟩
      mul_mem' := fun ⟨N, hN⟩ ⟨K, hK⟩ => ⟨max N K, fun n hn =>
        (hN n (le_of_max_le_left hn)).mul_left (hK n (le_of_max_le_right hn))⟩
      add_mem' := fun ⟨N, hN⟩ ⟨K, hK⟩ => ⟨max N K, fun n hn =>
        (hN n (le_of_max_le_left hn)).add_left (hK n (le_of_max_le_right hn))⟩
      star_mem' := fun ⟨N, hN⟩ => ⟨N, fun n hn => by
        have := (hN n hn).star_star
        rwa [← map_star, (edge_products n).2.2.2.2.2.2.1] at this⟩ }
  intro hmem
  have hle : productAux 0 ≤ S.topologicalClosure := by
    refine StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_le ?_)
    refine Set.iUnion_subset fun C x hx => ?_
    obtain ⟨N, hN⟩ := Cone.exists_axisSite_notMem C
    exact ⟨N, fun n hn => commute_regionVonNeumann
      (Set.disjoint_singleton_right.2 (hN n hn)) hx
      (apply_mem_regionAlgebra semion_quasiLocal {axisSite n} (by simp) _)⟩
  have hcl : P ∈ closure (S : Set (ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim)) := by
    rw [← StarSubalgebra.topologicalClosure_coe]
    exact hle hmem
  obtain ⟨x, ⟨N, hN⟩, hx⟩ := Metric.mem_closure_iff.1 hcl (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hx
  set X := productRep (edgeFlip N) with hX
  obtain ⟨h0, h1, h2⟩ := flip_vacuum N
  have hXn : ‖X‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow, sq, ← CStarRing.norm_star_mul_self, hX, ← map_star, ← map_mul,
      (edge_products N).2.2.2.2.2.2.1, (edge_products N).2.1, map_one]
    exact ContinuousLinearMap.norm_id_le
  have e : (P * X - X * P) vacuum = -(X vacuum) := by
    simp [hP, hX, mul_apply_eq_comp, inner_self_eq_norm_sq_to_K, h2]
    exact Or.inl h0
  have e' : P * X - X * P = (P - x) * X - X * (P - x) := by
    rw [sub_mul, mul_sub, (hN N le_rfl).eq]
    abel
  have hle' : ‖(P * X - X * P) vacuum‖ ≤ ‖P * X - X * P‖ * ‖vacuum‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [e, norm_neg, h1, h2, mul_one, e'] at hle'
  have := (norm_sub_le ((P - x) * X) (X * (P - x))).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  nlinarith [norm_nonneg (P - x), norm_nonneg X]

/-- A unitary observable with tails along the whole forbidden direction gives no sector. -/
theorem sector_nonexample :
    ∃ w : unitary (configAlgebra semionDim),
      ¬IsSector semion_quasiLocal productRep
        (innerEnd semion_quasiLocal productRep (inAux 0 w)) := by
  have hinj : Function.Injective axisSite := fun m n e => by simpa [axisSite] using e
  obtain ⟨h, -, hsa, htail⟩ := exists_tail localDim_semion_pos axisSite hinj semionDim_axisSite ⊤
    (by simp) fun _ => trivial
  obtain ⟨w, hw⟩ := exists_unitary_of_selfAdjoint hsa
  refine ⟨w, fun hsec => ?_⟩
  obtain ⟨C, hC⟩ := hsec.localised
  obtain ⟨N, hN⟩ := Cone.exists_axisSite_notMem C
  have hX : edgeFlip N ∈ semion_quasiLocal.regionAlgebra C.sitesᶜ :=
    apply_mem_regionAlgebra semion_quasiLocal {axisSite N} (by simpa using hN N le_rfl) _
  have h1 := hC.2.1 (toAux 0 (edgeFlip N)) (edgeFlip N) hX rfl
  rw [innerEnd_apply, coe_inAux, ← map_star, ← map_mul, ← map_mul, one_mul, mul_one] at h1
  have h2 := toAux_injective 0 h1
  refine htail N (hw _ ?_)
  calc (w : configAlgebra semionDim) * edgeFlip N
      = (w : configAlgebra semionDim) * edgeFlip N *
          (star (w : configAlgebra semionDim) * w) := by
        rw [Unitary.coe_star_mul_self, mul_one]
    _ = edgeFlip N * w := by rw [← mul_assoc, h2]

/-- The identity has the exchange one with itself. -/
theorem exchange_id :
    IsExchange semion_quasiLocal productRep (θ₀ := 0) true (StarAlgHom.id ℂ _)
      (StarAlgHom.id ℂ _) 1 := by
  have h1 : innerEnd semion_quasiLocal productRep (1 : unitary (productAux 0)) =
      StarAlgHom.id ℂ _ := StarAlgHom.ext fun x => by simp [innerEnd_apply]
  obtain ⟨C, -⟩ := Cone.exists_subset_sites 0 (∅ : Finset Site)
  have hs : IsSector semion_quasiLocal productRep (StarAlgHom.id ℂ (productAux 0)) :=
    ⟨⟨C, isTransporter_one_id semion_quasiLocal productRep C⟩,
      fun E => ⟨1, isTransporter_one_id semion_quasiLocal productRep E⟩⟩
  have := exchange_product true (1 : unitary (productAux 0)) 1 (by rw [h1]; exact hs)
    (by rw [h1]; exact hs)
  rw [h1] at this
  simpa using this

/-- The cone opening to the right from `(-1, 0)`, over the whole first axis. -/
noncomputable def rightCone : Cone (-Real.pi) where
  apex := (-1, 0)
  start := -(Real.pi / 2)
  finish := Real.pi / 2
  lt_start := by linarith [Real.pi_pos]
  start_lt_finish := by linarith [Real.pi_pos]
  finish_lt := by linarith [Real.pi_pos]

/-- The first axis lies over it. -/
theorem axisSite_mem_rightCone (n : ℕ) : axisSite n ∈ rightCone.sites :=
  ⟨0, ⟨by linarith [Real.pi_pos, show rightCone.start = -(Real.pi / 2) from rfl],
    by linarith [Real.pi_pos, show rightCone.finish = Real.pi / 2 from rfl]⟩, n + 1, by positivity,
    by simp [rightCone, basePoint], by simp [rightCone, basePoint]⟩

/-- The reflection at the configurations that are empty along the whole first axis lies in the von
Neumann algebra of a cone over the axis, so in the auxiliary algebra, and is no observable. -/
theorem auxiliaryAlgebra_tail :
    (1 - (2 : ℂ) • tailProjection axisSite) ∈
        regionVonNeumann semion_quasiLocal productRep rightCone.sites ∧
      (1 - (2 : ℂ) • tailProjection axisSite) ∈ productAux (-Real.pi) ∧
      ∀ a, productRep a ≠ 1 - (2 : ℂ) • tailProjection axisSite := by
  have hmem : (1 - (2 : ℂ) • tailProjection axisSite) ∈
      regionVonNeumann semion_quasiLocal productRep rightCone.sites := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_
    have hc : ∀ g, g ∈ (StarSubalgebra.centralizer ℂ (Set.range (productRep.comp
        (semion_quasiLocal.regionAlgebra rightCone.sites).subtype)) : StarSubalgebra ℂ _) →
        Commute (1 - (2 : ℂ) • tailProjection axisSite) g := by
      intro g hg
      refine (Commute.one_left g).sub_left (.smul_left ?_ _)
      refine commute_tailProjection axisSite fun X hX a => ?_
      rw [compl_compl] at hX
      exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hg _ ⟨⟨configEmbed semionDim X a,
        apply_mem_regionAlgebra semion_quasiLocal X
          (hX.trans (Set.range_subset_iff.2 axisSite_mem_rightCone)) a⟩, rfl⟩).1).symm
    exact ⟨(hc g hg).eq.symm, (hc _ (star_mem hg)).eq.symm⟩
  exact ⟨hmem, mem_auxiliaryAlgebra_of_cone semion_quasiLocal productRep rightCone hmem,
    fun a => tailSymmetry_ne localDim_semion_pos axisSite (fun m n e => by simpa [axisSite] using e)
      semionDim_axisSite a⟩

/-- The unitary of that reflection. -/
noncomputable def tailUnitary : unitary (productAux (-Real.pi)) :=
  ⟨⟨_, auxiliaryAlgebra_tail.2.1⟩, Unitary.mem_iff.2
    ⟨Subtype.ext (Unitary.star_mul_self_of_mem (tailSymmetry_mem_unitary axisSite)),
      Subtype.ext (Unitary.mul_star_self_of_mem (tailSymmetry_mem_unitary axisSite))⟩⟩

/-- Conjugation by the reflection is a sector, moved into the cones by unitaries of the auxiliary
algebra that are no observables. -/
theorem sector_tail :
    IsSector semion_quasiLocal productRep
        (innerEnd semion_quasiLocal productRep tailUnitary) ∧
      ∀ a, productRep a ≠ ((tailUnitary : productAux (-Real.pi)) :
        ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim) :=
  ⟨⟨⟨rightCone, isTransporter_one_innerEnd_vonNeumann semion_quasiLocal productRep rightCone
      tailUnitary auxiliaryAlgebra_tail.1⟩,
    fun C => ⟨_, isTransporter_star_innerEnd semion_quasiLocal productRep C tailUnitary⟩⟩,
    auxiliaryAlgebra_tail.2.2⟩

end Product

section Charged

/-- A charged sector. The quasi-local algebra of the semion sites has embeddings of the volumes in
which, for every forbidden direction, a sector is the strong limit of conjugations by unitary
observables of one cone, is its own inverse, and has no intertwiner to or from the identity but
zero: it is conjugation by no unitary of the auxiliary algebra. -/
theorem sector_charged (θ₀ : ℝ) :
    ∃ (ι : ∀ X : Finset Site, VolumeOp semionDim X →⋆ₐ[ℂ] configAlgebra semionDim)
      (hι : IsQuasiLocalAlgebra semionDim ι)
      (ρ : auxiliaryAlgebra hι productRep θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι productRep θ₀),
      IsSector hι productRep ρ ∧ (∀ x, ρ (ρ x) = x) ∧
      (∃ (C : Cone θ₀) (F : ℕ → configAlgebra semionDim),
        (∀ m, F m ∈ hι.regionAlgebra C.sites ∧ F m ∈ unitary (configAlgebra semionDim)) ∧
        ∀ (x : auxiliaryAlgebra hι productRep θ₀) v, Filter.Tendsto
          (fun m => productRep (F m)
            ((x : ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim) (star (productRep (F m)) v)))
          Filter.atTop
          (nhds ((ρ x : ConfigSpace semionDim →L[ℂ] ConfigSpace semionDim) v))) ∧
      (∀ t, IsIntertwiner hι productRep (StarAlgHom.id ℂ _) ρ t → t = 0) ∧
      (∀ t, IsIntertwiner hι productRep ρ (StarAlgHom.id ℂ _) t → t = 0) ∧
      ∀ w ∈ unitary (auxiliaryAlgebra hι productRep θ₀), ∃ x, ρ x ≠ w * x * star w := by
  obtain ⟨ρ, hsec, hinv, hlim, N, hN⟩ :=
    exists_chargedSector localDim_semion_pos localDim_semionTheory_ringSite θ₀
  have hto : ∀ t, IsIntertwiner (isQuasiLocalAlgebra_ringEmbed localDim_semion_pos
      localDim_semionTheory_ringSite) productRep (StarAlgHom.id ℂ _) ρ t → t = 0 := fun t ht =>
    Subtype.ext <| eq_zero_of_sign_anticommute localDim_semionTheory_ringSite (N := N)
      fun n hn v => by
        let x : ringAux localDim_semion_pos localDim_semionTheory_ringSite θ₀ :=
          ⟨ringRep (signAt (hubSite n) (localDim_semionTheory_ringSite _)),
            apply_mem_auxiliaryAlgebra _ _ θ₀ _⟩
        have h := DFunLike.congr_fun (congrArg Subtype.val (ht x)) v
        rw [hN n hn x rfl] at h
        exact h
  refine ⟨_, _, ρ, hsec, hinv, hlim, hto, fun t ht => ?_, fun w hw => ?_⟩
  · simpa using congrArg star (hto _ (intertwiner_star _ _ _ _ t ht))
  · by_contra! hall
    have hw0 : w = 0 := hto w fun x => by
      rw [hall, StarAlgHom.coe_id, id_eq, mul_assoc _ (star w), Unitary.star_mul_self_of_mem hw,
        mul_one]
    have h1 := DFunLike.congr_fun (congrArg Subtype.val (Unitary.star_mul_self_of_mem hw)) vacuum
    have hn := (flip_vacuum 0).2.1
    simp [hw0] at h1
    rw [← h1] at hn
    simp at hn

end Charged

section Trivial

/-- Every site of the trivial theory has one state. -/
theorem localDim_trivial (s : Site) : localDim FusionTheory.trivial s = 1 := by
  unfold localDim
  rw [Fintype.card_eq_one_iff]
  cases s with
  | inl e => exact ⟨(), fun _ => rfl⟩
  | inr x => exact ⟨⟨(), (), (), ()⟩, fun ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ => rfl⟩

open scoped Classical in
/-- Operators on the functions of one configuration are scalars. -/
theorem exists_smul_one {V : Type} [DecidableEq V] {d : V → ℕ} [Subsingleton (FiniteConfig d)]
    (σ₀ : FiniteConfig d) (x : ConfigSpace d →L[ℂ] ConfigSpace d) : ∃ z : ℂ, x = z • 1 := by
  refine ⟨x (lp.single 2 σ₀ 1) σ₀, ContinuousLinearMap.ext fun f => ?_⟩
  have hf : f = f σ₀ • lp.single 2 σ₀ (1 : ℂ) := by
    refine lp.ext (funext fun σ => ?_)
    obtain rfl : σ = σ₀ := Subsingleton.elim _ _
    simp
  refine lp.ext (funext fun σ => ?_)
  obtain rfl : σ = σ₀ := Subsingleton.elim _ _
  conv_lhs => rw [hf, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change f σ * _ = (x (lp.single 2 σ 1) σ) * f σ
  exact mul_comm _ _

/-- Where the auxiliary algebra is scalar, the identity alone gives coordinates of the trivial
theory. -/
theorem coordinates_of_scalar {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (θ₀ : ℝ)
    (hscal : ∀ x : auxiliaryAlgebra hι π θ₀, ∃ z : ℂ, x = z • 1)
    (hne : (1 : auxiliaryAlgebra hι π θ₀) ≠ 0) :
    ∃ ρ e ε, IsSectorCoordinates (θ₀ := θ₀) hι π true (T := FusionTheory.trivial)
      (fun _ _ _ => 1) ρ e ε := by
  have hhom : ∀ (σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀) (x : auxiliaryAlgebra hι π θ₀), σ x = x := fun σ x => by
    obtain ⟨z, rfl⟩ := hscal x
    rw [map_smul, map_one]
  have hid : ∀ (σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀) (C : Cone θ₀), IsTransporter hι π σ C 1 := fun σ C =>
    ⟨one_mem _, fun x _ _ _ => by rw [hhom, one_mul, mul_one],
      fun _ _ x _ => by rw [hhom, one_mul, mul_one]⟩
  obtain ⟨C₀, -⟩ := Cone.exists_subset_sites θ₀ (∅ : Finset Site)
  have hsec : ∀ σ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀, IsSector hι π σ := fun σ =>
    ⟨⟨C₀, hid σ C₀⟩, fun C => ⟨1, hid σ C⟩⟩
  refine ⟨fun _ => StarAlgHom.id ℂ _, fun _ _ _ _ => 1, fun _ _ => 1, ?_⟩
  refine
    { one_ne_zero := hne
      map_one := rfl
      irreducible := fun _ t _ => hscal t
      inequivalent := fun a b _ h => absurd rfl h
      exhaustive := fun σ _ _ => ⟨1, fun _ => (), fun _ => 1, fun _ x => ?_, fun i j => ?_, ?_⟩
      isIntertwiner := fun _ _ _ _ x => ?_
      orthonormal := fun _ _ _ ψ ψ' => ?_
      complete := fun _ _ => ?_
      unitL := fun _ => rfl
      unitR := fun _ => rfl
      assoc := fun a b c u l => ?_
      isExchange := fun _ _ => ⟨hsec _, hsec _, fun C C' _ => ⟨0, fun t _ u v hu hv => ?_⟩⟩
      braiding := fun _ _ _ ψ => ?_ }
  · rw [hhom σ, one_mul, mul_one]; rfl
  · rw [if_pos (Subsingleton.elim i j), star_one, one_mul]
  · rw [Fintype.sum_unique, star_one, one_mul]
  · exact (one_mul _).trans (mul_one _).symm
  · rw [if_pos (show ψ = ψ' from rfl), star_one, one_mul]
  · refine (Fintype.sum_subsingleton (ι := Unit) _ ()).trans ?_
    exact (Fintype.sum_subsingleton (ι := Unit) _ ()).trans (by rw [star_one, one_mul])
  · refine Eq.symm ((Fintype.sum_eq_single (⟨(), (), ()⟩ : Σ q, FusionTheory.trivial.V a q u ×
        FusionTheory.trivial.V b c q) fun r hr => absurd (by
          obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := r
          rfl) hr).trans ?_)
    exact (one_smul ℂ _).trans rfl
  · obtain ⟨z, rfl⟩ := hscal u
    obtain ⟨w, rfl⟩ := hscal v
    have hu1 := (Unitary.mem_iff.1 hu.1).1
    have hv1 := (Unitary.mem_iff.1 hv.1).1
    calc (1 : auxiliaryAlgebra hι π θ₀)
        = (star (z • 1) * (z • 1)) * (star (w • (1 : auxiliaryAlgebra hι π θ₀)) * (w • 1)) := by
          rw [hu1, hv1, mul_one]
      _ = star (z • (1 : auxiliaryAlgebra hι π θ₀)) * star (w • (1 : auxiliaryAlgebra hι π θ₀)) *
          (z • 1) * (w • 1) := by
          simp only [star_smul, star_one, mul_smul_comm, mul_one, smul_smul]
          congr 1
          ring
  · refine ((Fintype.sum_eq_single ψ fun ψ' h => absurd (show ψ' = ψ from rfl) h).trans ?_).symm
    rw [Matrix.one_apply_eq, one_smul, one_mul]

open scoped Classical in
/-- The trivial theory has coordinates in the representation of its one state: the identity
is the only sector. -/
theorem coordinates_trivial (θ₀ : ℝ) :
    ∃ ρ e ε, IsSectorCoordinates (θ₀ := θ₀)
      (isQuasiLocalAlgebra_configEmbed fun s => (localDim_trivial s).ge)
      (configAlgebra (localDim FusionTheory.trivial)).subtype true
      (T := FusionTheory.trivial) (fun _ _ _ => 1) ρ e ε := by
  have hone : ∀ s, Subsingleton (Fin (localDim FusionTheory.trivial s)) := fun s => by
    rw [localDim_trivial]; infer_instance
  have : Subsingleton (FiniteConfig (localDim FusionTheory.trivial)) :=
    ⟨fun σ τ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
  let σ₀ : FiniteConfig (localDim FusionTheory.trivial) :=
    ⟨fun s => ⟨0, (localDim_trivial s).ge⟩, by simp⟩
  refine coordinates_of_scalar _ _ θ₀ (fun x => ?_) fun h => ?_
  · obtain ⟨z, hz⟩ := exists_smul_one σ₀ (x : ConfigSpace _ →L[ℂ] ConfigSpace _)
    exact ⟨z, Subtype.ext hz⟩
  · have h0 := congrArg Subtype.val h
    have h1 := congrArg (fun f : ConfigSpace _ => f σ₀)
      (DFunLike.congr_fun h0 (lp.single 2 σ₀ 1))
    simp at h1

/-- No coordinates of the trivial theory have minus one for the exchange. -/
theorem coordinates_trivial_sign (θ₀ : ℝ) :
    ¬∃ ρ e ε, IsSectorCoordinates (θ₀ := θ₀)
      (isQuasiLocalAlgebra_configEmbed fun s => (localDim_trivial s).ge)
      (configAlgebra (localDim FusionTheory.trivial)).subtype true
      (T := FusionTheory.trivial) (fun _ _ _ => -1) ρ e ε := by
  rintro ⟨ρ, e, ε, h⟩
  have hε := (coordinates_exchange_one _ _ _ _ _ _ _ h FusionTheory.trivial.one).1
  have hb := h.braiding FusionTheory.trivial.one FusionTheory.trivial.one FusionTheory.trivial.one
    (FusionTheory.trivial.unitL _)
  rw [hε, one_mul, Fintype.sum_eq_single (FusionTheory.trivial.unitL _) fun y hy =>
    absurd (show y = FusionTheory.trivial.unitL _ from rfl) hy, h.unitL, Matrix.neg_apply,
    Matrix.one_apply_eq, neg_smul, one_smul] at hb
  have h2 := eq_neg_iff_add_eq_zero.1 hb
  rw [← two_smul ℂ] at h2
  exact h.one_ne_zero ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end Trivial

section Charged

/-- For some representation over the semion sites two charged sectors, each its own inverse, with
transporters into a pair of separated cones that commute with them and with each other, have the
exchange `-1` counterclockwise and `1` clockwise, and `1` counterclockwise in the other order. -/
theorem exchange_charged :
    ∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.semion) X →⋆ₐ[ℂ] A)
      (hι : IsQuasiLocalAlgebra (localDim FusionTheory.semion) ι) (H : Type)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
      (ρ σ : auxiliaryAlgebra hι π (-(Real.pi / 2)) →⋆ₐ[ℂ]
        auxiliaryAlgebra hι π (-(Real.pi / 2))),
      IsSector hι π ρ ∧ IsSector hι π σ ∧
      (∀ t, IsIntertwiner hι π (StarAlgHom.id ℂ _) ρ t → t = 0) ∧
      (∀ t, IsIntertwiner hι π (StarAlgHom.id ℂ _) σ t → t = 0) ∧
      ρ.comp ρ = StarAlgHom.id ℂ _ ∧ σ.comp σ = StarAlgHom.id ℂ _ ∧
      (∃ E W : Cone (-(Real.pi / 2)), E.apex = W.apex ∧ E.finish < W.start ∧
        IsTransporter hι π ρ E 1 ∧ IsTransporter hι π σ W 1 ∧
        ∀ t : ℝ, 0 ≤ t → ∃ u v, IsTransporter hι π ρ (E.push t) u ∧
          IsTransporter hι π σ (W.push t) v ∧ σ u = u ∧ ρ v = v ∧ u * v = v * u) ∧
      IsExchange hι π true ρ σ (-1) ∧ IsExchange hι π false ρ σ 1 ∧
      IsExchange hι π true σ ρ 1 ∧
      (-1 : auxiliaryAlgebra hι π (-(Real.pi / 2))) ≠ 1 :=
  FurtherTheory.WalkerWangExchange.exists_charged_exchange

end Charged

end HigherFusion.WalkerWang.SectorTest
