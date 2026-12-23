/-
Spaces with contractible suspension are acyclic.
-/
import Canon.Lemmas.SingularHomology.AcyclicUnion
import Mathlib.Analysis.Convex.Contractible

/-!
# Spaces with contractible suspension

The double cone on a space `X` is the unreduced suspension: the product of `X` with the unit
interval, with each of the two ends collapsed to a point.  Every point of `X` gives a path from one
tip to the other.

If this family of paths is null-homotopic, the double cone is contractible
(`ComplementaryLemmas.DoubleCone.contractibleSpace`), and then the homology of `X` vanishes in positive
degrees by the Mayer-Vietoris sequence (`ComplementaryLemmas.DoubleCone.isZero_singularHomologyFunctor`).
-/

open scoped unitInterval
open CategoryTheory Limits Set Topology

universe u v w

namespace ComplementaryLemmas

variable (X : Type u)

/-- Points of the cylinder are identified when they lie on the same end. -/
def DoubleCone.setoid : Setoid (X × I) where
  r p q := p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0 ∨ p.2 = 1)
  iseqv :=
    { refl := fun _ => ⟨rfl, .inl rfl⟩
      symm := fun {p q} h => ⟨h.1.symm, by
        rw [← h.1]
        exact h.2.imp_left Eq.symm⟩
      trans := fun {p q r} h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h2 | h2
        · rw [h2, h.1]
          exact h'.2
        · exact .inr h2⟩ }

/-- The double cone on a space, its unreduced suspension. -/
def DoubleCone : Type u :=
  Quotient (DoubleCone.setoid X)

namespace DoubleCone

variable [TopologicalSpace X]

/-- The quotient topology. -/
instance : TopologicalSpace (DoubleCone X) :=
  inferInstanceAs (TopologicalSpace (Quotient (DoubleCone.setoid X)))

variable {X}

/-- The point over `x` at height `t`. -/
def mk (x : X) (t : I) : DoubleCone X :=
  Quotient.mk (setoid X) (x, t)

/-- The projection of the cylinder is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap fun p : X × I => mk p.1 p.2 :=
  isQuotientMap_quotient_mk'

omit [TopologicalSpace X] in
/-- The points at an end agree. -/
theorem mk_eq_mk (x y : X) {t : I} (h : t = 0 ∨ t = 1) : mk x t = mk y t :=
  Quotient.sound ⟨rfl, .inr h⟩

omit [TopologicalSpace X] in
/-- Every point of the double cone lies over a point of the space at some height. -/
theorem exists_mk (p : DoubleCone X) : ∃ x t, mk x t = p := by
  obtain ⟨⟨x, t⟩, rfl⟩ := Quotient.exists_rep p
  exact ⟨x, t, rfl⟩

/-- Maps out of the double cone are maps of the cylinder that are constant on the ends. -/
theorem exists_continuousMap {T : Type*} [TopologicalSpace T] (g : C(X × I, T))
    (h : ∀ x y t, (t = 0 ∨ t = 1) → g (x, t) = g (y, t)) :
    ∃ f : C(DoubleCone X, T), ∀ x t, f (mk x t) = g (x, t) := by
  refine ⟨⟨Quotient.lift g ?_, g.continuous.quotient_lift _⟩, fun x t => rfl⟩
  rintro ⟨x, t⟩ ⟨y, s⟩ ⟨h1, h2⟩
  obtain rfl : t = s := h1
  rcases h2 with h2 | h2
  · obtain rfl : x = y := h2
    rfl
  · exact h x y t h2

/-- The height of a point of the double cone. -/
def height : C(DoubleCone X, I) where
  toFun := Quotient.lift Prod.snd fun _ _ h => h.1
  continuous_toFun := continuous_snd.quotient_lift _

/-- A part of the double cone given by heights that can be slid to an end is contractible. -/
theorem contractibleSpace_preimage [Nonempty X] (κ : C(I × I, I)) (h0 : ∀ t, κ (0, t) = t)
    (hκ : ∀ v t, (t = 0 ∨ t = 1) → κ (v, t) = t) {J : Set I} (hJ : ∀ v, ∀ t ∈ J, κ (v, t) ∈ J)
    {c : I} (hc : c = 0 ∨ c = 1) (hcJ : c ∈ J) (h1 : ∀ t ∈ J, κ (1, t) = c) :
    ContractibleSpace (height (X := X) ⁻¹' J) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨D, hD⟩ := exists_continuousMap (X := X) (T := C(I, DoubleCone X))
    (ContinuousMap.curry ⟨fun p => mk p.1.1 (κ (p.2, p.1.2)),
      isQuotientMap_mk.continuous.comp (by fun_prop : Continuous fun p : (X × I) × I =>
        (p.1.1, κ (p.2, p.1.2)))⟩) (fun x y t ht => by
      ext v
      change mk x (κ (v, t)) = mk y (κ (v, t))
      rw [hκ v t ht]
      exact mk_eq_mk x y ht)
  have hD' : ∀ x t v, D (mk x t) v = mk x (κ (v, t)) := fun x t v => by
    rw [hD]
    rfl
  have hmem : ∀ p ∈ height (X := X) ⁻¹' J, ∀ v, D p v ∈ height (X := X) ⁻¹' J := by
    intro p hp v
    obtain ⟨x, t, rfl⟩ := exists_mk p
    rw [hD']
    exact hJ v t hp
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨mk x₀ c, hcJ⟩,
    ⟨⟨⟨fun q => ⟨D q.2.1 q.1, hmem _ q.2.2 _⟩, by fun_prop⟩, ?_, ?_⟩⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨x, t, rfl⟩ := exists_mk p
    refine Subtype.ext ((hD' x t 0).trans ?_)
    rw [h0]
    rfl
  · rintro ⟨p, hp⟩
    obtain ⟨x, t, rfl⟩ := exists_mk p
    refine Subtype.ext ((hD' x t 1).trans ?_)
    rw [h1 t hp]
    exact mk_eq_mk x x₀ hc

/-- The paths from one tip to the other, depending on a point of the space. -/
def tipPath (x₀ : X) : C(X, Path (mk x₀ 0) (mk x₀ 1)) where
  toFun x :=
    { toFun := fun t => mk x t
      continuous_toFun := isQuotientMap_mk.continuous.comp
        (by fun_prop : Continuous fun t : I => (x, t))
      source' := mk_eq_mk x x₀ (.inl rfl)
      target' := mk_eq_mk x x₀ (.inr rfl) }
  continuous_toFun := Path.continuous_uncurry_iff.1 isQuotientMap_mk.continuous

/-- **Contractible double cones.**  If the family of paths between the tips is null-homotopic, the
double cone is contractible. -/
theorem contractibleSpace {x₀ : X} (h : (tipPath x₀).Nullhomotopic) :
    ContractibleSpace (DoubleCone X) := by
  obtain ⟨γ, ⟨G⟩⟩ := h
  obtain ⟨F, hF⟩ := exists_continuousMap (X := X) (T := C(I, DoubleCone X))
    (ContinuousMap.curry ⟨fun p => G (p.2, p.1.1) p.1.2, continuous_eval.comp
      ((G.continuous.comp (by fun_prop : Continuous fun p : (X × I) × I => (p.2, p.1.1))).prodMk
        (by fun_prop))⟩) (fun x y t ht => by
      ext u
      change G (u, x) t = G (u, y) t
      rcases ht with rfl | rfl
      · rw [(G (u, x)).source, (G (u, y)).source]
      · rw [(G (u, x)).target, (G (u, y)).target])
  have hF' : ∀ x t u, F (mk x t) u = G (u, x) t := fun x t u => by
    rw [hF]
    rfl
  have h1 : (ContinuousMap.id (DoubleCone X)).Homotopic (γ.toContinuousMap.comp height) := by
    refine ⟨⟨⟨fun q => F q.2 q.1, by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
    · obtain ⟨x, t, rfl⟩ := exists_mk p
      refine (hF' x t 0).trans ?_
      rw [G.apply_zero]
      rfl
    · obtain ⟨x, t, rfl⟩ := exists_mk p
      refine (hF' x t 1).trans ?_
      rw [G.apply_one]
      rfl
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  obtain ⟨c, hc⟩ := ((id_nullhomotopic I).comp_left (height (X := X))).comp_right γ.toContinuousMap
  exact (contractible_iff_id_nullhomotopic _).2 ⟨c, h1.trans hc⟩

/-- The double cone without its tips projects to the space. -/
theorem exists_retraction :
    ∃ r : C(height (X := X) ⁻¹' (Ioo 0 1), X), ∀ x t h, r ⟨mk x t, h⟩ = x := by
  have hO : IsOpen (height (X := X) ⁻¹' (Ioo 0 1)) := isOpen_Ioo.preimage height.continuous
  have hr : ∀ (x : X) (t : I), t ∈ Ioo (0 : I) 1 → (Quotient.out (mk x t)).1 = x := by
    intro x t ht
    have h := Quotient.mk_out (s := setoid X) (x, t)
    have h1 : (Quotient.out (mk x t)).2 = t := h.1
    rcases h.2 with h2 | h2 | h2
    · exact h2
    · exact absurd (h1.symm.trans h2) ht.1.ne'
    · exact absurd (h1.symm.trans h2) ht.2.ne
  refine ⟨⟨fun p => (Quotient.out p.1).1, ?_⟩, fun x t h => hr x t h⟩
  rw [(isQuotientMap_mk.restrictPreimage_isOpen hO).continuous_iff]
  refine (continuous_fst.comp continuous_subtype_val).congr ?_
  rintro ⟨⟨x, t⟩, h⟩
  exact (hr x t h).symm

/-- The slide that moves all heights up to `2 / 3` down to `0`. -/
noncomputable def slide : C(I × I, I) where
  toFun p := ⟨p.2 - p.1 * min (p.2 : ℝ) (2 * (1 - p.2)), by
    have h1 := p.1.2
    have h2 := p.2.2
    have h3 : 0 ≤ min (p.2 : ℝ) (2 * (1 - p.2)) := le_min h2.1 (by linarith [h2.2])
    have h4 := min_le_left (p.2 : ℝ) (2 * (1 - p.2))
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  continuous_toFun := by fun_prop

/-- The part of the double cone below two thirds is contractible. -/
theorem contractibleSpace_low [Nonempty X] :
    ContractibleSpace (height (X := X) ⁻¹' {t | (t : ℝ) < 2 / 3}) := by
  refine contractibleSpace_preimage slide (fun t => ?_) (fun v t ht => ?_) (fun v t ht => ?_)
    (c := 0) (.inl rfl) (by norm_num) (fun t ht => ?_)
  · exact Subtype.ext (by simp [slide])
  · refine Subtype.ext ?_
    rcases ht with rfl | rfl <;> simp [slide]
  · change (t : ℝ) - v * min (t : ℝ) (2 * (1 - t)) < 2 / 3
    have ht' : (t : ℝ) < 2 / 3 := ht
    have h3 : 0 ≤ min (t : ℝ) (2 * (1 - t)) := le_min t.2.1 (by linarith [t.2.2])
    nlinarith [v.2.1]
  · have ht' : (t : ℝ) < 2 / 3 := ht
    refine Subtype.ext ?_
    change (t : ℝ) - ((1 : I) : ℝ) * min (t : ℝ) (2 * (1 - t)) = 0
    rw [min_eq_left (by linarith)]
    simp

/-- The part of the double cone above one third is contractible. -/
theorem contractibleSpace_high [Nonempty X] :
    ContractibleSpace (height (X := X) ⁻¹' {t | 1 / 3 < (t : ℝ)}) := by
  refine contractibleSpace_preimage
    ⟨fun p => unitInterval.symm (slide (p.1, unitInterval.symm p.2)), by fun_prop⟩ (fun t => ?_)
    (fun v t ht => ?_) (fun v t ht => ?_) (c := 1) (.inr rfl) (by norm_num) (fun t ht => ?_)
  · exact Subtype.ext (by simp [slide])
  · refine Subtype.ext ?_
    rcases ht with rfl | rfl <;> simp [slide]
  · have ht' : 1 / 3 < (t : ℝ) := ht
    change 1 / 3 < 1 - ((1 - (t : ℝ)) - v * min (1 - (t : ℝ)) (2 * (1 - (1 - (t : ℝ)))))
    have h3 : 0 ≤ min (1 - (t : ℝ)) (2 * (1 - (1 - (t : ℝ)))) :=
      le_min (by linarith [t.2.2]) (by linarith [t.2.1])
    nlinarith [v.2.1]
  · have ht' : 1 / 3 < (t : ℝ) := ht
    refine Subtype.ext ?_
    change 1 - ((1 - (t : ℝ)) - ((1 : I) : ℝ) * min (1 - (t : ℝ)) (2 * (1 - (1 - (t : ℝ))))) = 1
    rw [min_eq_left (by linarith)]
    simp

/-- **Acyclic spaces.**  If the family of paths between the tips of the double cone is
null-homotopic, the homology of the space vanishes in positive degrees. -/
theorem isZero_singularHomologyFunctor {R : Type v} [Ring R] (G : ModuleCat.{max w v} R)
    {X : Type w} [TopologicalSpace X] {x₀ : X} (h : (tipPath x₀).Nullhomotopic) {n : ℕ}
    (hn : n ≠ 0) : IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).obj
        (TopCat.of X)) := by
  let F : TopCat.{w} ⥤ ModuleCat.{max w v} R :=
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G
  have : Nonempty X := ⟨x₀⟩
  have hS := contractibleSpace h
  let A : Set (DoubleCone X) := height ⁻¹' {t | (t : ℝ) < 2 / 3}
  let B : Set (DoubleCone X) := height ⁻¹' {t | 1 / 3 < (t : ℝ)}
  have hA : ContractibleSpace A := contractibleSpace_low
  have hB : ContractibleSpace B := contractibleSpace_high
  have hAo : IsOpen A := (isOpen_lt continuous_subtype_val continuous_const).preimage
    height.continuous
  have hBo : IsOpen B := (isOpen_lt continuous_const continuous_subtype_val).preimage
    height.continuous
  have hAB : interior A ∪ interior B = univ := by
    rw [hAo.interior_eq, hBo.interior_eq]
    refine eq_univ_of_forall fun p => ?_
    rcases lt_or_ge (height p : ℝ) (2 / 3) with h | h
    · exact .inl h
    · exact .inr (lt_of_lt_of_le (by norm_num) h)
  have hz : ∀ (Y : Type w) [TopologicalSpace Y] [ContractibleSpace Y] {m : ℕ}, m ≠ 0 → IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max w v} R) m).obj G).obj
        (TopCat.of Y)) := fun Y _ _ m hm =>
    AlgebraicTopology.isZero_singularHomologyFunctor_of_contractibleSpace G hm Y
  have hbij := SingularHomology.bijective_map_subspaceInclusion_of_bijective G hAB n
    (hz (DoubleCone X) n.succ_ne_zero) (by
      have h1 := ModuleCat.isZero_iff_subsingleton.1 (hz B hn)
      have h2 := ModuleCat.isZero_iff_subsingleton.1 (hz (DoubleCone X) hn)
      exact ⟨fun _ _ _ => h1.elim _ _, fun y => ⟨0, h2.elim _ _⟩⟩)
  have hI : IsZero (F.obj (TopCat.of ↥(A ∩ B))) := by
    have h1 := ModuleCat.isZero_iff_subsingleton.1 (hz A hn)
    exact ModuleCat.isZero_iff_subsingleton.2 hbij.injective.subsingleton
  -- the space is a retract of the part between the heights
  obtain ⟨r, hr⟩ := exists_retraction (X := X)
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : ∀ x : X, mk x t ∈ A ∩ B := fun x =>
    ⟨show (1 / 2 : ℝ) < 2 / 3 by norm_num, show (1 / 3 : ℝ) < 1 / 2 by norm_num⟩
  have hsub : A ∩ B ⊆ height ⁻¹' (Ioo 0 1) := fun p hp =>
    ⟨Subtype.coe_lt_coe.1 (lt_trans (by norm_num) hp.2),
      Subtype.coe_lt_coe.1 (lt_trans hp.1 (by norm_num))⟩
  let s : TopCat.of X ⟶ TopCat.of ↥(A ∩ B) := TopCat.ofHom ⟨fun x => ⟨mk x t, ht x⟩,
    (isQuotientMap_mk.continuous.comp (by fun_prop : Continuous fun x : X => (x, t))).subtype_mk _⟩
  let q : TopCat.of ↥(A ∩ B) ⟶ TopCat.of X := TopCat.ofHom
    (r.comp ⟨inclusion hsub, continuous_inclusion hsub⟩)
  have hsq : s ≫ q = 𝟙 _ := by
    ext x
    exact hr x t _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (TopCat.of X)) = 0
  rw [← F.map_id, ← hsq, F.map_comp, hI.eq_of_tgt (F.map s) 0, zero_comp]

end DoubleCone

end ComplementaryLemmas
