/-
Tests for the cusp compactification.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.UpperHalfSpace.Sanity
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Canon.Lemmas.FurtherTheory.Hyperbolic.CuspCompactificationCusps
import Canon.Hyperbolic.CuspBasis.Sanity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for parabolic fixed points and the cusp compactification

Values of the Möbius transformations at infinity, which are the boundary values of the isometries of
hyperbolic space; a translation makes `∞` a parabolic fixed point and the trivial group has none;
two points of `H³` are identified exactly in one orbit; an added point lies in the closure of the
manifold and has the horoballs at it as neighbourhoods, whatever the point. In the Picard group the
points `∞` and `0` are parabolic fixed points giving one added point, and `√2`, fixed by a
hyperbolic element, is none.
-/

namespace CuspCompactificationSanity

open Hyperbolic Filter

open scoped MatrixGroups OnePoint

/-- The translation `z ↦ z + w`. -/
def translation (w : ℂ) : SL(2, ℂ) :=
  ⟨!![1, w; 0, 1], by simp⟩

/-- The transformation `z ↦ -1/z`. -/
def inversion : SL(2, ℂ) :=
  ⟨!![0, -1; 1, 0], by simp⟩

/-- Values at infinity of a translation and of `z ↦ -1/z`. -/
theorem moebiusAtInfinity_values (w z : ℂ) :
    moebiusAtInfinity (translation w) ∞ = ∞ ∧
      moebiusAtInfinity (translation w) (z : OnePoint ℂ) = ((z + w : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity inversion ∞ = ((0 : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity inversion ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [moebiusAtInfinity, translation, inversion, OnePoint.smul_infty_eq_ite,
      OnePoint.smul_some_eq_ite, Matrix.SpecialLinearGroup.toGL]

/-- The Möbius transformations at infinity form an action of `SL(2, ℂ)`. -/
theorem moebiusAtInfinity_mul (g h : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity (g * h) p = moebiusAtInfinity g (moebiusAtInfinity h p) ∧
      moebiusAtInfinity 1 p = p := by
  classical
  simp [moebiusAtInfinity, mul_smul]

/-- The transformation at infinity is the boundary value of the isometry of hyperbolic space: when
a point of hyperbolic space tends to the point `p` at infinity, its image tends to the image of
`p`. -/
theorem tendsto_moebius (g : SL(2, ℂ)) (p : OnePoint ℂ) :
    Tendsto (moebius g) (idealNhds p) (idealNhds (moebiusAtInfinity g p)) :=
  tendsto_smul_idealNhds g p

/-- The Möbius transformation determines the matrix up to its sign. -/
theorem moebiusAtInfinity_eq_moebiusAtInfinity_iff (g h : SL(2, ℂ)) :
    moebiusAtInfinity g = moebiusAtInfinity h ↔ g = h ∨ g = -h := by
  constructor
  · intro e
    have := Kleinian.Uniformisation.eq_one_or_eq_neg_one_of_moebiusAtInfinity (g := g * h⁻¹)
      fun p => by
        rw [(moebiusAtInfinity_mul g h⁻¹ p).1, e, ← (moebiusAtInfinity_mul h h⁻¹ p).1,
          mul_inv_cancel, (moebiusAtInfinity_mul 1 1 p).2]
    simpa only [mul_inv_eq_iff_eq_mul, one_mul, neg_one_mul] using this
  · rintro (rfl | rfl)
    · rfl
    · funext p
      rw [← neg_one_mul, (moebiusAtInfinity_mul _ _ p).1, moebiusAtInfinity_neg_one]

/-- A non-trivial translation in the group makes `∞` a parabolic fixed point. -/
theorem isParabolicFixedPoint_infty (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (w : ℂ)
    (hw : w ≠ 0) (h : moebius (translation w) ∈ Γ) : IsParabolicFixedPoint Γ ∞ := by
  refine ⟨translation w, h, ⟨?_, ?_⟩, (moebiusAtInfinity_values w 0).1⟩
  · rintro ⟨c, hc⟩
    have := congrFun (congrFun hc 0) 1
    simp [translation] at this
    exact hw this.symm
  · simp [Matrix.discr_fin_two, translation, Matrix.trace_fin_two]
    norm_num

/-- The trivial group has no parabolic fixed point. -/
theorem not_isParabolicFixedPoint_bot (p : OnePoint ℂ) : ¬ IsParabolicFixedPoint ⊥ p := by
  rintro ⟨g, hg, ⟨hs, -⟩, -⟩
  rw [Subgroup.mem_bot, UpperHalfSpaceSanity.moebius_eq_one_iff] at hg
  rcases hg with rfl | rfl
  · exact hs ⟨1, by simp⟩
  · exact hs ⟨-1, by simp [map_neg]⟩

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The orbit relation is an equivalence. -/
theorem orbitRel_equivalence :
    Equivalence (CuspidalHalfSpace.OrbitRel (Γ := Γ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | p)
    · exact ⟨1, Γ.one_mem, rfl⟩
    · exact ⟨1, by simp, (moebiusAtInfinity_mul 1 1 p.1).2⟩
  · rintro (x | p) (y | q) h
    · obtain ⟨γ, hγ, rfl⟩ := h
      exact ⟨γ⁻¹, Γ.inv_mem hγ, γ.symm_apply_apply x⟩
    · exact h.elim
    · exact h.elim
    · obtain ⟨g, hg, hgp⟩ := h
      refine ⟨g⁻¹, by rw [map_inv]; exact Γ.inv_mem hg, ?_⟩
      rw [← hgp, ← (moebiusAtInfinity_mul _ _ _).1, inv_mul_cancel]
      exact (moebiusAtInfinity_mul 1 1 p.1).2
  · rintro (x | p) (y | q) (z | r) h h'
    · obtain ⟨γ, hγ, rfl⟩ := h
      obtain ⟨δ, hδ, rfl⟩ := h'
      exact ⟨δ * γ, Γ.mul_mem hδ hγ, rfl⟩
    all_goals first
      | exact h.elim
      | exact h'.elim
      | skip
    obtain ⟨g, hg, hgp⟩ := h
    obtain ⟨k, hk, hkq⟩ := h'
    exact ⟨k * g, by rw [map_mul]; exact Γ.mul_mem hk hg,
      by rw [(moebiusAtInfinity_mul _ _ _).1, hgp, hkq]⟩

/-- Two points of hyperbolic space are identified exactly when they lie in one orbit, so away from
the added points the compactification is `H³/Γ`. -/
theorem mk_ofPoint_eq_iff (x y : UpperHalfSpace) :
    CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := Γ) x) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint y) ↔ ∃ γ ∈ Γ, γ x = y :=
  (orbitRel_equivalence (Γ := Γ)).quot_mk_eq_iff _ _

/-- An added point is no point of `H³/Γ`, and two of them are identified exactly when an element
of `Γ` carries one parabolic fixed point to the other: one point for each cusp. -/
theorem mk_ofCusp_eq_iff (x : UpperHalfSpace)
    (p q : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) ≠
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint x) ∧
      (CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) =
          CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) ↔
        ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧ moebiusAtInfinity g p.1 = q.1) :=
  ⟨fun h => ((orbitRel_equivalence (Γ := Γ)).quot_mk_eq_iff _ _).1 h,
    (orbitRel_equivalence (Γ := Γ)).quot_mk_eq_iff _ _⟩

/-- The projection is surjective. -/
theorem mk_surjective : Function.Surjective (CuspCompactification.mk (Γ := Γ)) := by
  rintro ⟨x⟩
  exact ⟨x, rfl⟩

/-- The inclusion of hyperbolic space is continuous and open. -/
theorem ofPoint_continuous_and_open :
    Continuous (CuspidalHalfSpace.ofPoint (Γ := Γ)) ∧
      IsOpenMap (CuspidalHalfSpace.ofPoint (Γ := Γ)) := by
  refine ⟨continuous_generateFrom_iff.2 ?_,
    fun V hV => TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨V, hV, rfl⟩)⟩
  rintro U (⟨V, hV, rfl⟩ | ⟨g, p, -, rfl⟩)
  · have hinj : Function.Injective (CuspidalHalfSpace.ofPoint (Γ := Γ)) :=
      fun a b h => Sum.inl_injective h
    show IsOpen (CuspidalHalfSpace.ofPoint (Γ := Γ) ⁻¹' (CuspidalHalfSpace.ofPoint '' V))
    rwa [hinj.preimage_image]
  · show IsOpen (CuspidalHalfSpace.ofPoint (Γ := Γ) ⁻¹'
      insert (CuspidalHalfSpace.ofCusp p) (CuspidalHalfSpace.ofPoint '' horoball g))
    have : CuspidalHalfSpace.ofPoint (Γ := Γ) ⁻¹' insert (CuspidalHalfSpace.ofCusp p)
        (CuspidalHalfSpace.ofPoint '' horoball g) = horoball g := by
      ext x
      refine ⟨fun hx => ?_, fun hx => Or.inr ⟨x, hx, rfl⟩⟩
      rcases hx with hx | ⟨y, hy, hyx⟩
      · exact nomatch hx
      · rwa [← Sum.inl_injective hyx]
    rw [this]
    have ho : IsOpen {p : UpperHalfSpace | 1 < p.t} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    exact (IsometryEquiv.constSMul g).toHomeomorph.isOpenMap _ ho

/-- A parabolic point at `∞` with an open horoball at it is open, for every height. -/
theorem isOpen_insert_above (hp : IsParabolicFixedPoint Γ ∞) (a : ℂ) (ha : a ≠ 0) :
    IsOpen (insert (CuspidalHalfSpace.ofCusp ⟨∞, hp⟩) (CuspidalHalfSpace.ofPoint (Γ := Γ) ''
      horoball ⟨!![a, 0; 0, a⁻¹], by simp [ha]⟩)) := by
  classical
  exact TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨_, ⟨∞, hp⟩, by
    simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite, Matrix.SpecialLinearGroup.toGL], rfl⟩)

/-- A horoball at `∞` contains all the points that are high enough. -/
theorem exists_height_subset_horoball (g : SL(2, ℂ)) (hg : moebiusAtInfinity g ∞ = ∞) :
    ∃ R : ℝ, ∀ x : UpperHalfSpace, R < x.t → x ∈ horoball g := by
  classical
  have hc : g 1 0 = 0 := by
    have := OnePoint.smul_infty_eq_self_iff.1
      (show Matrix.SpecialLinearGroup.toGL g • (∞ : OnePoint ℂ) = ∞ from hg)
    simpa [Matrix.SpecialLinearGroup.toGL] using this
  refine ⟨1 / Complex.normSq (g 1 1), fun x hx => ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩⟩
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    simpa [hc] using this
  have ht : (g⁻¹ • x).t = x.t / Complex.normSq (g 0 0) := by
    show (poincareExtension g⁻¹ x).t = _
    simp [poincareExtension, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hc]
  show 1 < (g⁻¹ • x).t
  have hn : Complex.normSq (g 0 0) * Complex.normSq (g 1 1) = 1 := by
    rw [← Complex.normSq_mul, hdet, Complex.normSq_one]
  have h1 : 0 < Complex.normSq (g 1 1) := Complex.normSq_pos.2 (right_ne_zero_of_mul_eq_one hdet)
  have h0 : 0 < Complex.normSq (g 0 0) := Complex.normSq_pos.2 (left_ne_zero_of_mul_eq_one hdet)
  rw [ht, lt_div_iff₀ h0, one_mul]
  rw [div_lt_iff₀ h1] at hx
  nlinarith

/-- Every neighbourhood of the added point at `∞` contains all the points that are high enough. -/
theorem exists_height_subset_of_isOpen (hp : IsParabolicFixedPoint Γ ∞)
    {U : Set (CuspidalHalfSpace Γ)} (hU : IsOpen U) (h : CuspidalHalfSpace.ofCusp ⟨∞, hp⟩ ∈ U) :
    ∃ R : ℝ, ∀ x : UpperHalfSpace, R < x.t → CuspidalHalfSpace.ofPoint x ∈ U := by
  induction hU with
  | basic U hU =>
    rcases hU with ⟨V, -, rfl⟩ | ⟨g, p, hg, rfl⟩
    · obtain ⟨v, -, hv⟩ := h
      simp [CuspidalHalfSpace.ofCusp] at hv
    · have hp' : p = ⟨∞, hp⟩ := by
        rcases h with h | ⟨y, -, hy⟩
        · exact (Sum.inr_injective h).symm
        · exact nomatch hy
      obtain ⟨R, hR⟩ := exists_height_subset_horoball g (by rw [hg, hp'])
      exact ⟨R, fun x hx => Or.inr ⟨x, hR x hx, rfl⟩⟩
  | univ => exact ⟨0, fun _ _ => trivial⟩
  | inter U V _ _ ihU ihV =>
    obtain ⟨R, hR⟩ := ihU h.1
    obtain ⟨R', hR'⟩ := ihV h.2
    exact ⟨max R R', fun x hx =>
      ⟨hR x ((le_max_left _ _).trans_lt hx), hR' x ((le_max_right _ _).trans_lt hx)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨U, hU, hU'⟩ := h
    obtain ⟨R, hR⟩ := ih U hU hU'
    exact ⟨R, fun x hx => ⟨U, hU, hR x hx⟩⟩

/-- The added point at `∞` lies in the closure of `H³/Γ`. -/
theorem mk_ofCusp_mem_closure (hp : IsParabolicFixedPoint Γ ∞) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp (Γ := Γ) ⟨∞, hp⟩) ∈
      closure (Set.range fun x => CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) := by
  rw [mem_closure_iff]
  intro U hU h
  obtain ⟨R, hR⟩ := exists_height_subset_of_isOpen hp
    (U := CuspCompactification.mk ⁻¹' U) (hU.preimage continuous_quot_mk) h
  let x : UpperHalfSpace := UpperHalfSpace.mk 0 (max R 0 + 1) (by positivity)
  exact ⟨_, hR x (by simp [x]; linarith [le_max_left R 0]), x, rfl⟩

/-- A point of `H³/Γ` keeps a neighbourhood without added points. -/
theorem isOpen_range_ofPoint :
    IsOpen (Set.range (CuspidalHalfSpace.ofPoint (Γ := Γ))) := by
  simpa using ofPoint_continuous_and_open.2 Set.univ isOpen_univ

/-- Only the parabolic fixed points of the group are adjoined to hyperbolic space. -/
theorem eq_ofPoint_or_ofCusp :
    ∀ {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (x : CuspidalHalfSpace Γ),
      (∃ y, x = CuspidalHalfSpace.ofPoint y) ∨ ∃ p, x = CuspidalHalfSpace.ofCusp p := by
  rintro Γ (y | p)
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨p, rfl⟩

/-- Every neighbourhood of an added point, at `∞` or not, contains the images of all high enough
points under each matrix carrying `∞` to that point. -/
theorem exists_height_subset_of_isOpen_at (g : SL(2, ℂ))
    (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) (hg : moebiusAtInfinity g ∞ = p.1)
    {U : Set (CuspidalHalfSpace Γ)} (hU : IsOpen U) (h : CuspidalHalfSpace.ofCusp p ∈ U) :
    ∃ R : ℝ, ∀ x : UpperHalfSpace, R < x.t → CuspidalHalfSpace.ofPoint (g • x) ∈ U := by
  induction hU with
  | basic U hU =>
    rcases hU with ⟨V, -, rfl⟩ | ⟨g', p', hg', rfl⟩
    · obtain ⟨v, -, hv⟩ := h
      simp [CuspidalHalfSpace.ofCusp] at hv
    · have hp' : p = p' := by
        rcases h with h | ⟨y, -, hy⟩
        · exact Sum.inr_injective h
        · exact nomatch hy
      have hfix : moebiusAtInfinity (g⁻¹ * g') ∞ = ∞ := by
        rw [(moebiusAtInfinity_mul g⁻¹ g' ∞).1, hg', ← hp', ← hg,
          ← (moebiusAtInfinity_mul g⁻¹ g ∞).1, inv_mul_cancel, (moebiusAtInfinity_mul 1 1 ∞).2]
      obtain ⟨R, hR⟩ := exists_height_subset_horoball _ hfix
      refine ⟨R, fun x hx => ?_⟩
      obtain ⟨y, hy, hyx⟩ := hR x hx
      exact Or.inr ⟨g • x, ⟨y, hy, by simp only [← hyx, mul_smul, smul_inv_smul]⟩, rfl⟩
  | univ => exact ⟨0, fun _ _ => trivial⟩
  | inter U V _ _ ihU ihV =>
    obtain ⟨R, hR⟩ := ihU h.1
    obtain ⟨R', hR'⟩ := ihV h.2
    exact ⟨max R R', fun x hx =>
      ⟨hR x ((le_max_left _ _).trans_lt hx), hR' x ((le_max_right _ _).trans_lt hx)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨U, hU, hU'⟩ := h
    obtain ⟨R, hR⟩ := ih U hU hU'
    exact ⟨R, fun x hx => ⟨U, hU, hR x hx⟩⟩

/-! ### The Picard group -/

/-- The Picard group: the isometries of the matrices of determinant one over the Gaussian
integers. -/
noncomputable def picard : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (moebius.comp (Matrix.SpecialLinearGroup.map GaussianInt.toComplex)).range

/-- The parabolic matrix that fixes `0`. -/
def lowerShear : SL(2, ℂ) :=
  ⟨!![1, 0; 1, 1], by simp⟩

/-- The translation by `1`, the shear at `0` and `z ↦ -1/z` are in the Picard group. -/
theorem mem_picard :
    moebius (translation 1) ∈ picard ∧ moebius lowerShear ∈ picard ∧
      moebius inversion ∈ picard := by
  refine ⟨⟨⟨!![1, 1; 0, 1], by simp⟩, ?_⟩, ⟨⟨!![1, 0; 1, 1], by simp⟩, ?_⟩,
    ⟨⟨!![0, -1; 1, 0], by simp⟩, ?_⟩⟩
  all_goals
    refine congrArg moebius (Subtype.ext (Matrix.ext fun i j => ?_))
    show GaussianInt.toComplex _ = _
    fin_cases i <;> fin_cases j <;> simp [translation, lowerShear, inversion]

/-- Example. The Picard group has `∞` as a parabolic fixed point. -/
theorem isParabolicFixedPoint_picard_infty : IsParabolicFixedPoint picard ∞ :=
  isParabolicFixedPoint_infty picard 1 one_ne_zero mem_picard.1

/-- Example. It has `0` as a parabolic fixed point. -/
theorem isParabolicFixedPoint_picard_zero :
    IsParabolicFixedPoint picard ((0 : ℂ) : OnePoint ℂ) := by
  classical
  refine ⟨lowerShear, mem_picard.2.1, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    have := congrFun (congrFun hc 1) 0
    simp [lowerShear] at this
  · simp [Matrix.discr_fin_two, lowerShear, Matrix.trace_fin_two]
    norm_num
  · simp [moebiusAtInfinity, lowerShear, OnePoint.smul_some_eq_ite,
      Matrix.SpecialLinearGroup.toGL]

/-- Value. In the compactification of the Picard orbifold these two points are one cusp. -/
theorem mk_picard_zero_eq_infty :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨_, isParabolicFixedPoint_picard_zero⟩) =
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨_, isParabolicFixedPoint_picard_infty⟩) :=
  (mk_ofCusp_eq_iff (UpperHalfSpace.mk 0 1 one_pos) _ _).2.2
    ⟨inversion, mem_picard.2.2, (moebiusAtInfinity_values 0 0).2.2.2⟩

/-- Non-example. The point `√2`, fixed by the hyperbolic element `(3 z + 4) / (2 z + 3)` of the
Picard group, is no parabolic fixed point of it. -/
theorem not_isParabolicFixedPoint_picard_sqrtTwo :
    ¬ IsParabolicFixedPoint picard (((Real.sqrt 2 : ℝ) : ℂ) : OnePoint ℂ) := by
  classical
  rintro ⟨g, ⟨k, hk⟩, ⟨hs, hdisc⟩, hfix⟩
  have hint : ∀ i j, ∃ z : GaussianInt, g i j = GaussianInt.toComplex z := fun i j => by
    have h1 : moebius ((Matrix.SpecialLinearGroup.map GaussianInt.toComplex k)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, ← hk]
      exact inv_mul_cancel _
    rcases (UpperHalfSpaceSanity.moebius_eq_one_iff _).1 h1 with e | e
    · rw [inv_mul_eq_one] at e
      exact ⟨k i j, by rw [← e]; rfl⟩
    · rw [inv_mul_eq_iff_eq_mul] at e
      exact ⟨-k i j, by rw [e]; simp⟩
  set p : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hsum : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at hdisc
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite] at hfix
  change (if g 1 0 * p + g 1 1 = 0 then (∞ : OnePoint ℂ)
    else (((g 0 0 * p + g 0 1) / (g 1 0 * p + g 1 1) : ℂ) : OnePoint ℂ)) = (p : OnePoint ℂ) at hfix
  split_ifs at hfix with h0
  · simp at hfix
  · have hq : g 0 0 * p + g 0 1 = p * (g 1 0 * p + g 1 1) :=
      (div_eq_iff h0).1 (OnePoint.coe_injective hfix)
    have h2 : 2 * g 1 0 * p = g 0 0 - g 1 1 := by
      have : (2 * g 1 0 * p - (g 0 0 - g 1 1)) ^ 2 = 0 := by
        linear_combination (-4 * g 1 0) * hq + hdisc
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    by_cases hc : g 1 0 = 0
    · have had : g 0 0 = g 1 1 := by linear_combination -h2 + 2 * p * hc
      have hb : g 0 1 = 0 := by linear_combination hq - p * had + p ^ 2 * hc
      refine hs ⟨g 0 0, Matrix.ext fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [hc, hb, had]
    · obtain ⟨c, hzc⟩ := hint 1 0
      obtain ⟨a, hza⟩ := hint 0 0
      obtain ⟨d, hzd⟩ := hint 1 1
      rw [hzc, hza, hzd, ← map_sub] at h2
      have hre := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp [p] at hre him
      simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at hre him
      have hirr : ∀ m n : ℤ, n ≠ 0 → 2 * (n : ℝ) * Real.sqrt 2 ≠ m := fun m n hn h => by
        exact (irrational_sqrt_two.intCast_mul (m := 2 * n) (by omega)).ne_int m
          (by push_cast; linarith)
      rcases em (c.re = 0) with hr | hr
      · have hi : c.im ≠ 0 := fun hi => hc (by rw [hzc, show c = 0 from Zsqrtd.ext hr hi]; simp)
        exact hirr (a.im - d.im) _ hi (by push_cast; linarith)
      · exact hirr (a.re - d.re) _ hr (by push_cast; linarith)

/-- Example. In the compactification of the Picard orbifold the images of `∞` with the horoballs at
it are open, and every neighbourhood of the added point contains one of them: the added point has
the cusp neighbourhoods as a neighbourhood basis. -/
theorem picard_cusp_neighbourhood_basis :
    (∀ g : SL(2, ℂ), moebiusAtInfinity g ∞ = ∞ →
      IsOpen (CuspCompactification.mk '' insert
        (CuspidalHalfSpace.ofCusp ⟨∞, isParabolicFixedPoint_picard_infty⟩)
        (CuspidalHalfSpace.ofPoint (Γ := picard) '' horoball g))) ∧
    ∀ U : Set (CuspCompactification picard), IsOpen U →
      CuspCompactification.mk
        (CuspidalHalfSpace.ofCusp ⟨∞, isParabolicFixedPoint_picard_infty⟩) ∈ U →
      ∃ g : SL(2, ℂ), moebiusAtInfinity g ∞ = ∞ ∧
        CuspCompactification.mk '' insert
          (CuspidalHalfSpace.ofCusp ⟨∞, isParabolicFixedPoint_picard_infty⟩)
          (CuspidalHalfSpace.ofPoint (Γ := picard) '' horoball g) ⊆ U := by
  refine ⟨fun g hg => ?_, fun U hU h => ?_⟩
  · refine CuspCompactification.isOpenMap_mk ?_ _
      (CuspidalHalfSpace.isOpen_insert_horoball g _ hg)
    rintro γ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · obtain ⟨g, hg, hgU⟩ := (CuspidalHalfSpace.isOpen_iff.1
      (hU.preimage CuspCompactification.continuous_mk)).2 _ h
    refine ⟨g, hg, ?_⟩
    rintro _ ⟨_, rfl | ⟨x, hx, rfl⟩, rfl⟩
    · exact h
    · exact hgU hx

/-- Value. For the group generated by the translation by `1` the point `∞` is the one parabolic
fixed point, so one point is adjoined to hyperbolic space. -/
theorem isParabolicFixedPoint_zpowers_iff (p : OnePoint ℂ) :
    IsParabolicFixedPoint (Subgroup.zpowers (moebius (translation 1))) p ↔ p = ∞ := by
  classical
  constructor
  · rintro ⟨g, hg, ⟨hs, -⟩, hfix⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hg
    let T : Multiplicative ℂ →* SL(2, ℂ) :=
      { toFun := fun w => translation w.toAdd
        map_one' := Subtype.ext (by simp [translation, Matrix.one_fin_two])
        map_mul' := fun a b => Subtype.ext (by
          show _ = (translation a.toAdd).1 * (translation b.toAdd).1
          simp [translation, add_comm]) }
    have hT : translation 1 ^ n = translation (n : ℂ) :=
      ((map_zpow T (Multiplicative.ofAdd (1 : ℂ)) n).symm).trans (by
        show translation (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℂ) ^ n)) = _
        simp)
    rw [← map_zpow, hT] at hn
    have e : moebius ((translation (n : ℂ))⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, ← hn, inv_mul_cancel]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      exfalso
      rcases (UpperHalfSpaceSanity.moebius_eq_one_iff _).1 e with e | e
      · rw [inv_mul_eq_one] at e
        subst e
        rw [(moebiusAtInfinity_values _ z).2.1, OnePoint.coe_eq_coe] at hfix
        have hn0 : (n : ℂ) = 0 := by linear_combination hfix
        exact hs ⟨1, by simp [translation, hn0, Matrix.one_fin_two]⟩
      · rw [inv_mul_eq_iff_eq_mul] at e
        have hm : moebiusAtInfinity g (z : OnePoint ℂ) =
            moebiusAtInfinity (translation (n : ℂ)) (z : OnePoint ℂ) := by
          rw [e, (moebiusAtInfinity_mul _ _ _).1, moebiusAtInfinity_neg_one]
        rw [hm, (moebiusAtInfinity_values _ z).2.1, OnePoint.coe_eq_coe] at hfix
        have hn0 : (n : ℂ) = 0 := by linear_combination hfix
        refine hs ⟨-1, ?_⟩
        rw [e, mul_neg_one, Matrix.SpecialLinearGroup.coe_neg]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [translation, hn0]
  · rintro rfl
    exact isParabolicFixedPoint_infty _ 1 one_ne_zero (Subgroup.mem_zpowers _)

/-! ### The orientation-preserving regime -/

/-- For orientation-preserving isometries the added points are the orbits of the action of `Γ` on
horoballs: two parabolic points are identified exactly when some isometry in `Γ` carries a
horoball at the first onto a horoball at the second. -/
theorem mk_ofCusp_eq_iff_image_horoball (hΓ : Γ ≤ orientationPreserving)
    (p q : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) =
        CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) ↔
      ∃ γ ∈ Γ, ∃ A B : SL(2, ℂ), moebiusAtInfinity A ∞ = p.1 ∧ moebiusAtInfinity B ∞ = q.1 ∧
        γ '' horoball A = horoball B :=
  FurtherTheory.mk_ofCusp_eq_mk_ofCusp_iff_image_horoball hΓ p q

/-- The parabolic points see only the orientation-preserving elements of the group, as the
convention says of the default for the other groups. -/
theorem isParabolicFixedPoint_inf_orientationPreserving_iff (p : OnePoint ℂ) :
    IsParabolicFixedPoint (Γ ⊓ orientationPreserving) p ↔ IsParabolicFixedPoint Γ p :=
  ⟨fun ⟨g, hg, h⟩ => ⟨g, hg.1, h⟩, fun ⟨g, hg, h⟩ => ⟨g, ⟨hg, ⟨g, rfl⟩⟩, h⟩⟩

/-- A group without parabolic fixed points, as that of a closed manifold, adds nothing: the
compactification is the orbit space `H³/Γ`, topology included. -/
theorem nonempty_homeomorph_orbitSpace (h : ∀ p, ¬ IsParabolicFixedPoint Γ p) :
    ∃ e : CuspCompactification Γ ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace,
      ∀ x, e (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) = Quotient.mk _ x :=
  ⟨FurtherTheory.cuspCompactificationHomeomorphOrbitSpace h, fun _ => rfl⟩

/-- For a manifold with a basis of `k` cusps the compactification is the manifold, as an open
subspace, and exactly `k` points more, and it is compact and Hausdorff. -/
theorem one_point_for_each_cusp {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : S.IsOriented) {k : ℕ} (B : S.CuspBasis k) :
    Topology.IsOpenEmbedding S.toCompactification ∧
      (∃ c : Fin k → CuspCompactification S.Γ, Function.Injective c ∧
        Set.range c = (Set.range S.toCompactification)ᶜ) ∧
      CompactSpace (CuspCompactification S.Γ) ∧ T2Space (CuspCompactification S.Γ) := by
  obtain ⟨g, a, b, h⟩ := B.isCuspBasis.exists_isCuspCoordinates
  exact ⟨S.isOpenEmbedding_toCompactification hS,
    FurtherTheory.exists_injective_range_eq_compl_toCompactification S hS B,
    FurtherTheory.compactSpace_cuspCompactification S hS B, h.t2Space_cuspCompactification hS⟩

/-- Example. The congruence manifold of level `2 + i` of the Picard group is torsion-free, oriented
and of six cusps; its cusp compactification is a compact Hausdorff space with exactly six points
outside the manifold. -/
theorem picardModel_six_added_points :
    picardModel.Γ ≤ orientationPreserving ∧
    (∃ c : Fin 6 → CuspCompactification picardModel.Γ, Function.Injective c ∧
        Set.range c = (Set.range picardModel.toCompactification)ᶜ) ∧
      CompactSpace (CuspCompactification picardModel.Γ) ∧
      T2Space (CuspCompactification picardModel.Γ) := by
  have hS : picardModel.IsOriented := by
    rintro γ hγ
    obtain ⟨A, -, rfl⟩ := (Picard.mem_isomGamma_iff γ).1 hγ
    exact ⟨_, rfl⟩
  obtain ⟨B⟩ := (nonempty_cuspBasis_picardModel_iff 6).2 rfl
  exact ⟨hS, (one_point_for_each_cusp picardModel hS B).2⟩

/-- Example. The trivial group adds nothing to hyperbolic space. -/
theorem bot_homeomorph :
    Nonempty (CuspCompactification (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) ≃ₜ
      MulAction.orbitRel.Quotient (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
        UpperHalfSpace) :=
  ⟨FurtherTheory.cuspCompactificationHomeomorphOrbitSpace not_isParabolicFixedPoint_bot⟩

/-- The isometries of the matrices of the principal congruence subgroup of level two of the
modular group. -/
noncomputable def levelTwo : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (CongruenceSubgroup.Gamma 2).map
    (moebius.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)))

/-- Value. In level two `∞` and `0` are two cusps: both are parabolic fixed points, and they give
two added points, no element carrying one to the other. -/
theorem levelTwo_zero_ne_infty :
    ∃ (h₁ : IsParabolicFixedPoint levelTwo ∞)
      (h₀ : IsParabolicFixedPoint levelTwo ((0 : ℂ) : OnePoint ℂ)),
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨_, h₁⟩) ≠
        CuspCompactification.mk (CuspidalHalfSpace.ofCusp ⟨_, h₀⟩) := by
  classical
  have h₁ : IsParabolicFixedPoint levelTwo ∞ := by
    refine isParabolicFixedPoint_infty levelTwo 2 two_ne_zero
      ⟨⟨!![1, 2; 0, 1], by simp⟩, ?_, ?_⟩
    · exact CongruenceSubgroup.Gamma_mem.2 (by decide)
    · refine congrArg moebius (Subtype.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> (show (Int.castRingHom ℂ) _ = _; simp [translation])
  have h₀ : IsParabolicFixedPoint levelTwo ((0 : ℂ) : OnePoint ℂ) := by
    refine ⟨⟨!![1, 0; 2, 1], by simp⟩, ⟨⟨!![1, 0; 2, 1], by simp⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact CongruenceSubgroup.Gamma_mem.2 (by decide)
    · refine congrArg moebius (Subtype.ext (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> (show (Int.castRingHom ℂ) _ = _; simp)
    · rintro ⟨c, hc⟩
      have := congrFun (congrFun hc 1) 0
      simp at this
    · simp [Matrix.discr_fin_two, Matrix.trace_fin_two]
      norm_num
    · simp [moebiusAtInfinity, OnePoint.smul_some_eq_ite, Matrix.SpecialLinearGroup.toGL]
  refine ⟨h₁, h₀, fun h => ?_⟩
  obtain ⟨g, ⟨k, hk, hkg⟩, hg⟩ := (mk_ofCusp_eq_iff (UpperHalfSpace.mk 0 1 one_pos) _ _).2.1 h
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma_mem] at hk
  have hodd : ((k 0 0 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    rw [Int.cast_eq_zero] at h0
    simp [h0] at hk
  have h00 : g 0 0 = 0 ↔ ((k 0 0 : ℤ) : ℂ) = 0 := by
    have h1 : moebius ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) k)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, ← hkg]
      exact inv_mul_cancel _
    rcases (UpperHalfSpaceSanity.moebius_eq_one_iff _).1 h1 with e | e
    · rw [inv_mul_eq_one] at e
      subst e
      rfl
    · rw [inv_mul_eq_iff_eq_mul] at e
      subst e
      simp
  rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite] at hg
  change (if g 1 0 = 0 then (∞ : OnePoint ℂ) else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ)) = _ at hg
  split_ifs at hg with hc
  · exact OnePoint.infty_ne_coe _ hg
  · rw [OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left hc] at hg
    exact hodd (h00.1 hg)

end CuspCompactificationSanity
