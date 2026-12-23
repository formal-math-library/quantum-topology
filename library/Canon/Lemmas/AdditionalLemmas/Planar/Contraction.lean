import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.AdditionalLemmas.PinnedSection
import Canon.Lemmas.AdditionalLemmas.Planar.Basic

/-!
# The objects of the space of planar functions

A planar function with one interval in the first coordinate lies above or below its rectangle, and
can be moved to the constant function `1` or `-1` over the unit square.

## Main results

* `AdditionalLemmas.PlanarSimplex.above_or_below`: the two kinds of objects.
* `AdditionalLemmas.exists_planar_section`: planar functions with marks of their vertices.
-/

open CategoryTheory Opposite HigherBord Simplicial HigherCat MonoidalCategory
  CartesianMonoidalCategory FurtherTheory.FusionLoops.HigherCat.Bridge
open scoped ContDiff

namespace AdditionalLemmas

namespace PlanarSimplex

variable {b b' l m : ℕ} (p : PlanarSimplex 0 b l)

/-- A planar function with one interval in the first coordinate lies above or below its
rectangle. -/
theorem above_or_below :
    (∀ s, ∀ x ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s), p.J.b (Fin.last b) s ≤ p.φ s x) ∨
      ∀ s, ∀ x ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s), p.φ s x + 1 ≤ p.J.a 0 s := by
  have key : ∀ s, ∀ x ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s),
      p.J.b (Fin.last b) s ≤ p.φ s x ∨ p.φ s x + 1 ≤ p.J.a 0 s := fun s x hx => by
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := exists_between (a₁ := max (p.J.a 0 s) (p.φ s x))
      (a₂ := min (p.J.b (Fin.last b) s) (p.φ s x + 1))
      (max_lt (lt_min (p.J.a_zero_lt_b_last s) h.2) (lt_min h.1 (lt_add_one _)))
    rw [max_lt_iff] at hy
    rw [lt_min_iff] at hy'
    rcases p.first_cut s (x, y) ⟨hx, hy.1, hy'.1⟩ 0 hx.1.le hx.2.le with h' | h'
    · exact hy.2.not_ge h'
    · exact hy'.2.not_ge h'
  let x (q : ExtSimplex l × Set.Ioo (0 : ℝ) 1) : ℝ :=
    (1 - q.2.1) * p.I.a 0 q.1 + q.2.1 * p.I.b 0 q.1
  have hx : ∀ q, x q ∈ Set.Ioo (p.I.a 0 q.1) (p.I.b 0 q.1) := fun q => by
    have h₁ := mul_pos q.2.2.1 (sub_pos.2 (p.I.lt 0 q.1))
    have h₂ := mul_pos (sub_pos.2 q.2.2.2) (sub_pos.2 (p.I.lt 0 q.1))
    constructor
    · simp only [x]; linarith
    · simp only [x]; linarith
  have hx' : ∀ s, ∀ z ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s), ∃ r, x (s, r) = z := fun s z hz => by
    have h := sub_pos.2 (p.I.lt 0 s)
    refine ⟨⟨(z - p.I.a 0 s) / (p.I.b 0 s - p.I.a 0 s), div_pos (sub_pos.2 hz.1) h,
      (div_lt_one h).2 (sub_lt_sub_right hz.2 _)⟩, ?_⟩
    simp only [x]
    field_simp
    ring
  have hc : Continuous fun q => p.φ q.1 (x q) - p.J.a 0 q.1 := by
    obtain ⟨Φ, hΦ, h⟩ := p.isSmooth
    obtain ⟨A, hA, h₁⟩ := p.I.smooth_a 0
    obtain ⟨B, hB, h₂⟩ := p.I.smooth_b 0
    obtain ⟨C, hC, h₃⟩ := p.J.smooth_a 0
    simp only [x, ← h, ← h₁, ← h₂, ← h₃]
    have hA := hA.continuous
    have hB := hB.continuous
    have hC := hC.continuous
    have hΦ := hΦ.continuous
    fun_prop
  by_contra! h
  obtain ⟨⟨s, z, hz, h₁⟩, s', z', hz', h₂⟩ := h
  obtain ⟨r, rfl⟩ := hx' s z hz
  obtain ⟨r', rfl⟩ := hx' s' z' hz'
  have := ExtSimplex.pathConnectedSpace l
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hc (c := -1 / 2)
    ⟨(s, r), by linarith [(key s _ hz).resolve_left h₁.not_ge]⟩
    ⟨(s', r'), by
      linarith [(key s' _ hz').resolve_right h₂.not_ge, p.J.a_zero_lt_b_last s']⟩
  simp only at hq
  rcases key q.1 _ (hx q) with h | h
  · linarith [p.J.a_zero_lt_b_last q.1]
  · linarith

open scoped Classical in
/-- The sign of an object: `1` above the rectangle and `-1` below it. -/
noncomputable def sign : ℝ :=
  if ∀ s, ∀ x ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s), p.J.b (Fin.last b) s ≤ p.φ s x then 1 else -1

variable {p}

theorem sign_eq_one
    (h : ∀ s, ∀ x ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s), p.J.b (Fin.last b) s ≤ p.φ s x) :
    p.sign = 1 :=
  if_pos h

theorem sign_eq_neg_one
    (h : ∀ s, ∀ x ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s), p.φ s x + 1 ≤ p.J.a 0 s) :
    p.sign = -1 := by
  refine if_neg fun h' => ?_
  obtain ⟨x, hx⟩ := exists_between (p.I.lt 0 (ExtSimplex.vertex 0))
  linarith [h _ x hx, h' _ x hx, p.J.a_zero_lt_b_last (ExtSimplex.vertex 0)]

variable (p)

theorem sign_spatial (f : Fin (m + 1) → Fin (l + 1)) : (p.spatial f).sign = p.sign := by
  rcases p.above_or_below with h | h
  · rw [sign_eq_one h, sign_eq_one fun s => h (ExtSimplex.map f s)]
  · rw [sign_eq_neg_one h, sign_eq_neg_one fun s => h (ExtSimplex.map f s)]

theorem sign_reindex (g : Fin (b' + 1) →o Fin (b + 1)) :
    (p.reindex OrderHom.id g).sign = p.sign := by
  rcases p.above_or_below with h | h
  · rw [sign_eq_one h, sign_eq_one (p := p.reindex OrderHom.id g) fun s x hx =>
      (p.J.b_mono _ _ (Fin.le_last _) s).trans (h s x hx)]
  · rw [sign_eq_neg_one h, sign_eq_neg_one (p := p.reindex OrderHom.id g) fun s x hx =>
      (h s x hx).trans (p.J.a_mono _ _ (Fin.zero_le _) s)]

/-- The constant function of an object with given sign over the unit square. -/
def unit (b l : ℕ) (e : ℝ) (h : e = 1 ∨ e = -1) : PlanarSimplex 0 b l where
  I := IntSimplex.const 0 l 0 1 zero_lt_one
  J := IntSimplex.const b l 0 1 zero_lt_one
  φ _ _ := e
  isSmooth := ⟨fun _ => e, contDiff_const, fun _ _ => rfl⟩
  first_cut s z hz _ _ _ := by
    rcases h with rfl | rfl
    · exact Or.inl hz.2.2.le
    · exact Or.inr (by simpa using hz.2.1.le)
  second_cut s z hz _ _ _ := by
    rcases h with rfl | rfl
    · exact Or.inl hz.2.2.le
    · exact Or.inr (Or.inl (by simpa using hz.2.1.le))

theorem affine_sub_one (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    ExtSimplex.affine (fun j => c j - 1) s = ExtSimplex.affine c s - 1 := by
  simp only [ExtSimplex.affine, mul_sub, mul_one, Finset.sum_sub_distrib, s.2]

/-- The function of an object moved towards the constant function of its sign: first it becomes
constant, then it moves with the rectangle. -/
noncomputable def contractFun (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j - 1) s)) *
    p.φ s ((1 - Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j) s)) * x +
      Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j) s) *
        ((p.I.a 0 s + p.I.b 0 s) / 2)) +
    Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j - 1) s) * p.sign

theorem contractFun_cut (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) {z : ℝ × ℝ}
    (hz : z ∈ planarBox (p.I.contract fun j => 2 * c j - 1) (p.J.contract fun j => 2 * c j - 1) s) :
    z.2 ≤ p.contractFun c s z.1 ∨ p.contractFun c s z.1 + 1 ≤ z.2 := by
  have hl := p.I.lt 0 s
  have h₀ := Real.smoothTransition.nonneg (ExtSimplex.affine (fun j => 2 * c j) s)
  have h₁ := Real.smoothTransition.le_one (ExtSimplex.affine (fun j => 2 * c j) s)
  have k₁ := Real.smoothTransition.le_one (ExtSimplex.affine (fun j => 2 * c j - 1) s)
  obtain ⟨⟨ha, hb⟩, ha', hb'⟩ := hz
  simp only [IntSimplex.contract] at ha hb ha' hb'
  have hx : (1 - Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j) s)) * z.1 +
      Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j) s) *
        ((p.I.a 0 s + p.I.b 0 s) / 2) ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s) := by
    have hm : (p.I.a 0 s + p.I.b 0 s) / 2 ∈ Set.Ioo (p.I.a 0 s) (p.I.b 0 s) :=
      ⟨by linarith, by linarith⟩
    rcases le_total (ExtSimplex.affine (fun j => 2 * c j - 1) s) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h] at ha hb
      exact convex_Ioo _ _ ⟨by linarith, by simpa using hb⟩ hm (sub_nonneg.2 h₁) h₀
        (sub_add_cancel _ _)
    · rw [Real.smoothTransition.one_of_one_le (by linarith [affine_sub_one (fun j => 2 * c j) s])]
      simpa using hm
  rcases p.above_or_below with h | h
  · have := mul_le_mul_of_nonneg_left (h s _ hx) (sub_nonneg.2 k₁)
    left
    rw [contractFun, sign_eq_one h]
    linarith
  · have := mul_le_mul_of_nonneg_left (h s _ hx) (sub_nonneg.2 k₁)
    right
    rw [contractFun, sign_eq_neg_one h]
    linarith

theorem unit_congr {e e' : ℝ} (k : e = e') (h : e = 1 ∨ e = -1) (h' : e' = 1 ∨ e' = -1) :
    unit b l e h = unit b l e' h' := by
  subst k
  rfl

/-- An object moved towards the constant function of its sign. -/
noncomputable def contract (c : Fin (l + 1) → ℝ) : PlanarSimplex 0 b l where
  I := p.I.contract fun j => 2 * c j - 1
  J := p.J.contract fun j => 2 * c j - 1
  φ := p.contractFun c
  isSmooth := by
    obtain ⟨Φ, hΦ, h⟩ := p.isSmooth
    obtain ⟨A, hA, h₁⟩ := p.I.smooth_a 0
    obtain ⟨B, hB, h₂⟩ := p.I.smooth_b 0
    obtain ⟨U, hU, h₃⟩ := (ExtSimplex.isSmooth_affine fun j => 2 * c j).comp_contDiff
      Real.smoothTransition.contDiff
    obtain ⟨V, hV, h₄⟩ := (ExtSimplex.isSmooth_affine fun j => 2 * c j - 1).comp_contDiff
      Real.smoothTransition.contDiff
    refine ⟨fun q => (1 - V q.1) * Φ (q.1, (1 - U q.1) * q.2 + U q.1 * ((A q.1 + B q.1) / 2)) +
      V q.1 * p.sign, ?_, fun s x => ?_⟩
    · fun_prop
    · simp only [h₁, h₂, h₃, h₄, h, contractFun]
  first_cut s z hz _ _ _ := p.contractFun_cut c s hz
  second_cut s z hz _ _ _ := (p.contractFun_cut c s hz).imp_right Or.inl

theorem contract_spatial (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) :
    (p.contract c).spatial f = (p.spatial f).contract (c ∘ f) := by
  refine PlanarSimplex.ext (IntSimplex.contract_spatial _ _ _) (IntSimplex.contract_spatial _ _ _)
    (funext fun s => funext fun x => ?_)
  change p.contractFun c (ExtSimplex.map f s) x = (p.spatial f).contractFun (c ∘ f) s x
  simp only [contractFun, sign_spatial, ExtSimplex.affine_map]
  rfl

theorem contract_reindex (g : Fin (b' + 1) →o Fin (b + 1)) (c : Fin (l + 1) → ℝ) :
    (p.contract c).reindex OrderHom.id g = (p.reindex OrderHom.id g).contract c := by
  refine PlanarSimplex.ext rfl rfl (funext fun s => funext fun x => ?_)
  change p.contractFun c s x = (p.reindex OrderHom.id g).contractFun c s x
  rw [contractFun, contractFun, sign_reindex]
  rfl

theorem contract_zero {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0) : p.contract c = p := by
  have h : ∀ s : ExtSimplex l, Real.smoothTransition
      (ExtSimplex.affine (fun j => 2 * c j - 1) s) = 0 := fun s =>
    Real.smoothTransition.zero_of_nonpos (by simp [ExtSimplex.affine, hc, s.2])
  have h' : ∀ s : ExtSimplex l, Real.smoothTransition
      (ExtSimplex.affine (fun j => 2 * c j) s) = 0 := fun s =>
    Real.smoothTransition.zero_of_nonpos (by simp [ExtSimplex.affine, hc])
  refine PlanarSimplex.ext (IntSimplex.ext ?_ ?_) (IntSimplex.ext ?_ ?_) ?_ <;>
  · funext j s
    simp only [contract, IntSimplex.contract, contractFun, h, h']
    simp

theorem sign_eq : p.sign = 1 ∨ p.sign = -1 :=
  p.above_or_below.imp sign_eq_one sign_eq_neg_one

theorem contract_one {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1) :
    p.contract c = unit b l p.sign p.sign_eq := by
  refine PlanarSimplex.ext (IntSimplex.contract_eq_unit (fun j => by rw [hc]; norm_num) _)
    (IntSimplex.contract_eq_unit (fun j => by rw [hc]; norm_num) _)
    (funext fun s => funext fun x => ?_)
  have h : Real.smoothTransition (ExtSimplex.affine (fun j => 2 * c j - 1) s) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num [ExtSimplex.affine, hc, s.2])
  simp [contract, contractFun, h, unit]

end PlanarSimplex

/-- The objects of the space of planar functions moved towards constant functions. -/
noncomputable def planarContraction (b : SimplexCategoryᵒᵖ) :
    (Δ[1] : SSet.{0}) ⊗ (planarCells _⦋0⦌).obj b ⟶ (planarCells _⦋0⦌).obj b where
  app L := TypeCat.ofHom fun q => PlanarSimplex.contract (b := b.unop.len) (l := L.unop.len) q.2
    fun j => (((SSet.stdSimplex.objEquiv q.1).toOrderHom j : ℕ) : ℝ)
  naturality L L' f := by
    ext q : 3
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (PlanarSimplex.contract_spatial (b := b.unop.len) q.2 f.unop.toOrderHom
      fun j => (((SSet.stdSimplex.objEquiv q.1).toOrderHom j : ℕ) : ℝ)).symm

/-- Planar functions with marks of their vertices. -/
theorem exists_planar_section : ∃ S : planarCells ⟶ pinned planarCells, S ≫ pinnedι _ = 𝟙 _ := by
  refine exists_pinned_section
    { app := fun b => MonoidalClosed.curry (planarContraction b)
      naturality := fun b b' g => ?_ }
    { app := fun b =>
        { app := fun L => ↾fun p => PlanarSimplex.unit 0 0 _
            (PlanarSimplex.sign_eq (b := b.unop.len) (l := L.unop.len) p)
          naturality := fun L L' f => ?_ }
      naturality := fun b b' g => ?_ } (fun b => ?_) (fun b => ?_)
  · refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_right _ _))
    ext L q
    exact (PlanarSimplex.contract_reindex (b := b.unop.len) (l := L.unop.len) q.2
      g.unop.toOrderHom _).symm
  · ext p
    exact PlanarSimplex.unit_congr (PlanarSimplex.sign_spatial (b := b.unop.len) p
      f.unop.toOrderHom) (PlanarSimplex.sign_eq _) (PlanarSimplex.sign_eq _)
  · ext L p
    exact PlanarSimplex.unit_congr (PlanarSimplex.sign_reindex (b := b.unop.len)
      (l := L.unop.len) p g.unop.toOrderHom) (PlanarSimplex.sign_eq _) (PlanarSimplex.sign_eq _)
  · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    ext L p
    exact PlanarSimplex.contract_zero (b := b.unop.len) (l := L.unop.len) p fun j => Nat.cast_zero
  · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    ext L p
    exact PlanarSimplex.contract_one (b := b.unop.len) (l := L.unop.len) p fun j => Nat.cast_one

end AdditionalLemmas
