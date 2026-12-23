/-
Tests of the equivariant K-theory of the Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedPointExpansion
import Canon.Lemmas.FurtherNotions.HilbertAction.SmoothCharts
import Canon.FurtherNotions.HilbertAction.KTheory
import Mathlib.Algebra.Category.ModuleCat.Free

/-!
# Tests of the K-theory of the Hilbert schemes

* the points of the open sets are the flags of ideals, and the Hilbert scheme of one point is the
  plane, where `x` and `y` have the degrees `(1, 0)` and `(0, 1)`;
* the structure sheaves are coherent, and the functions on an orbit of the torus, extended by zero,
  are not a coherent sheaf;
* over the Hilbert scheme of no points the K-theory has the characters of representations;
* the localisation theorem: the classes of the skyscraper sheaves at the fixed points are a basis,
  and those of the structure sheaves have the inverse classes of the tangent spaces as coefficients.
-/

noncomputable section

namespace Supplements.HilbertKTheoryTests

open CategoryTheory HilbertKTheory HilbertKTheory.Functions HilbertKTheory.Site MvPolynomial

/-! ### The open sets -/

section Points

variable {M : Finset (Finset (ℕ × ℕ))} {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The monomial `y ^ i * x ^ j` of `A[y, x]`. -/
abbrev cellMonomial (A : Type*) [CommRing A] (b : ℕ × ℕ) : MvPolynomial (Fin 2) A :=
  X 0 ^ b.1 * X 1 ^ b.2

/-- For each `B` in `M` an ideal of `A[y, x]` with the monomials in `B` as a basis of the quotient,
such that larger quotients have smaller ideals. -/
def IsFlag (I : M → Ideal (MvPolynomial (Fin 2) A)) : Prop :=
  (∀ B f, ∃! c : B.1 → A, f - ∑ b, c b • cellMonomial A b ∈ I B) ∧
    ∀ B B' : M, B'.1.card ≤ B.1.card → I B ≤ I B'

/-- **The points of an open set** with values in an algebra are the flags of ideals with its members
as bases: a flag has one point. -/
theorem existsUnique_algHom {I : M → Ideal (MvPolynomial (Fin 2) A)} (hI : IsFlag I) :
    ∃! φ : Functions M →ₐ[ℂ] A,
      ∀ B m, cellMonomial A m - ∑ b, φ (coeff B m b) • cellMonomial A b ∈ I B := by
  obtain ⟨c, hb, hm, hc⟩ := exists_coeff_of_ideals hI.1 hI.2
  refine ⟨lift c hb hm, fun B m => by simp only [lift_coeff]; exact hc B m, fun φ hφ => ?_⟩
  ext B m b
  rw [lift_coeff]
  exact congrFun (((hI.1 B _).unique (hφ B m) (hc B m))) b

/-- Every point comes from a flag. -/
theorem exists_isFlag (φ : Functions M →ₐ[ℂ] A) :
    ∃ I : M → Ideal (MvPolynomial (Fin 2) A), IsFlag I ∧
      ∀ B m, cellMonomial A m - ∑ b, φ (coeff B m b) • cellMonomial A b ∈ I B :=
  have ⟨I, h1, h2, h3⟩ := exists_ideals_of_algHom φ
  ⟨I, ⟨h1, h2⟩, h3⟩

end Points

/-! ### The plane -/

/-- The open set of the Hilbert scheme of one point where `1` is a basis of the quotient. -/
abbrev plane : Finset (Finset (ℕ × ℕ)) := {{0}}

/-- The value of the monomial `m` at the point. -/
def value (m : ℕ × ℕ) : Functions plane :=
  coeff ⟨{0}, Finset.mem_singleton_self _⟩ m ⟨0, Finset.mem_singleton_self _⟩

theorem value_add (m e : ℕ × ℕ) : value (m + e) = value m * value e := by
  rw [value, coeff_add ⟨{0}, Finset.mem_singleton_self _⟩ _ le_rfl, Fintype.sum_unique]
  refine congrArg (_ * coeff _ · _) (zero_add e)

theorem value_zero : value 0 = 1 := by
  have h := coeff_basis (M := plane) ⟨{0}, Finset.mem_singleton_self _⟩
    ⟨0, Finset.mem_singleton_self _⟩ ⟨0, Finset.mem_singleton_self _⟩
  rwa [if_pos rfl] at h

theorem value_eq (m : ℕ × ℕ) : value m = value (0, 1) ^ m.2 * value (1, 0) ^ m.1 := by
  have h (e : ℕ × ℕ) (n : ℕ) : value (n • e) = value e ^ n := by
    induction n with
    | zero => rw [zero_smul, value_zero, pow_zero]
    | succ n ih => rw [succ_nsmul, value_add, ih, pow_succ]
  rw [← h, ← h, ← value_add]
  exact congrArg value (by ext <;> simp)

/-- **The Hilbert scheme of one point is the plane**, with `x` and `y` of the degrees `(1, 0)` and
`(0, 1)`. -/
def planeEquiv : Functions plane ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  .ofAlgHom
    (lift (fun _ m _ => X 0 ^ m.2 * X 1 ^ m.1)
      (by
        rintro ⟨B, hB⟩ ⟨b, hb⟩ ⟨b', hb'⟩
        obtain rfl := Finset.mem_singleton.1 hB
        obtain rfl := Finset.mem_singleton.1 hb
        obtain rfl := Finset.mem_singleton.1 hb'
        simp)
      (by
        rintro ⟨B, hB⟩ ⟨B', hB'⟩ - m e b'
        obtain rfl := Finset.mem_singleton.1 hB
        rw [Fintype.sum_unique]
        simp [show ((default : ({0} : Finset (ℕ × ℕ))) : ℕ × ℕ) = 0 from rfl, pow_add]
        ring))
    (aeval ![value (0, 1), value (1, 0)])
    (by
      ext i
      fin_cases i <;> simp [value])
    (by
      ext ⟨B, hB⟩ m ⟨b, hb⟩
      obtain rfl := Finset.mem_singleton.1 hB
      obtain rfl := Finset.mem_singleton.1 hb
      refine Eq.trans ?_ (value_eq m).symm
      simp)

/-- The functions `x` and `y` have the degrees `(1, 0)` and `(0, 1)`. -/
theorem value_mem_piece :
    value (0, 1) ∈ piece plane (1, 0) ∧ value (1, 0) ∈ piece plane (0, 1) := by
  constructor <;> intro τ <;> rw [value, scale_coeff] <;> simp [degree]

/-! ### Coherent sheaves -/

/-- The structure sheaf is coherent. -/
theorem structureSheaf_isCoherent (s : Finset ℕ) : IsCoherent (structureSheaf s) :=
  isCoherent_structureSheaf s

/-- The values of functions at the point `(1, 1)` of the plane, where all monomials have the value
one. -/
def atOne (A : Site {1}) : Functions A.chart →ₐ[ℂ] ℂ :=
  have hA (B : A.chart) : B.1.card = 1 := Finset.mem_singleton.1 <|
    A.image_card.subset (Finset.mem_image_of_mem _ B.2)
  lift (fun _ _ _ => 1)
    (fun B b b' => (if_pos (Finset.card_le_one_iff.1 (hA B).le b.2 b'.2 |> Subtype.ext)).symm)
    fun B B' _ m e b' => by simp [hA B]

theorem atOne_res {A B : Site {1}} (h : A.chart ⊆ B.chart) (f : Functions A.chart) :
    atOne B (res h f) = atOne A f := by
  refine DFunLike.congr_fun (f := (atOne B).comp (res h)) (algHom_ext fun C m b => ?_) f
  rw [AlgHom.comp_apply, scale_coeff, character_one, map_smul, Units.val_one, one_smul, atOne,
    atOne, lift_coeff, lift_coeff]

/-- The numbers, but zero alone over open sets that meet the axes. -/
def orbitSections (A : Site {1}) : Submodule ℂ ℂ where
  carrier := {c | c ≠ 0 → {{(0, 1)}, {(1, 0)}} ⊆ A.chart}
  add_mem' {a b} ha hb h := by
    by_cases h0 : a = 0
    · exact hb (by simpa [h0] using h)
    · exact ha h0
  zero_mem' h := absurd rfl h
  smul_mem' c a ha h := ha (right_ne_zero_of_mul h)

/-- The functions on the orbit of the point `(1, 1)` under the torus, extended by zero. -/
def orbitFunctor : Site {1} ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (orbitSections A)
  map {A B} f := ModuleCat.ofHom <| (LinearMap.mulLeft ℂ (atOne B (Hom.fn f))).restrict
    fun c hc h => (hc (right_ne_zero_of_mul h)).trans (Hom.le f)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun c => Subtype.ext <| by
    simp [LinearMap.restrict_apply]
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun c => Subtype.ext <| by
    show atOne _ (Hom.fn (f ≫ g)) * c.1 = atOne _ (Hom.fn g) * (atOne _ (Hom.fn f) * c.1)
    rw [comp_fn, map_mul, atOne_res]
    ring

/-- **Sections over smaller open sets are fractions** of those over larger ones, so the extension by
zero is not a coherent sheaf. -/
theorem not_isCoherent_orbitFunctor : ¬ IsCoherent orbitFunctor := fun h => by
  let A : Site {1} := .mk {{0}} rfl 0
  let B : Site {1} := .mk {{0}, {(0, 1)}, {(1, 0)}} rfl 0
  have hAB : A.chart ⊆ B.chart := by decide
  let ρ : A ⟶ B := Hom.mk hAB 1 one_mem_piece
  obtain ⟨v, u, hu, x, hunit, hx⟩ := h.exists_fraction ρ rfl ⟨1, fun _ => by decide⟩
  have hx0 : x.1 = 0 := by_contra fun h =>
    (by decide : ¬ {{(0, 1)}, {(1, 0)}} ⊆ ({{0}} : Finset (Finset (ℕ × ℕ)))) (x.2 h)
  have h1 : atOne (B.up v) 1 * x.1 = atOne B (res hAB u) * 1 := congrArg Subtype.val hx
  rw [hx0, mul_zero, mul_one] at h1
  exact (hunit.map (atOne B)).ne_zero h1.symm

/-! ### The K-theory of a point -/

/-- The Hilbert scheme of no points, with a degree. -/
abbrev point (w : ℤ × ℤ) : Site {0} := .mk {∅} rfl w

theorem eq_algebraMap (f : Functions {∅}) : ∃ c : ℂ, f = algebraMap ℂ _ c := by
  have h : (⊥ : Subalgebra ℂ (Functions {∅})) = ⊤ := eq_top_of_coeff_mem _ <| by
    rintro ⟨B, hB⟩ m ⟨b, hb⟩
    obtain rfl := Finset.mem_singleton.1 hB
    exact absurd hb (Finset.notMem_empty b)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h ▸ Algebra.mem_top : f ∈ ⊥)
  exact ⟨c, hc.symm⟩

theorem fn_eq_zero {v w : ℤ × ℤ} (h : v ≠ w) (f : point v ⟶ point w) : Hom.fn f = 0 := by
  by_contra h0
  obtain ⟨c, hc⟩ := eq_algebraMap (Hom.fn f)
  have h1 : Hom.fn f ∈ piece {∅} 0 := by
    rw [hc, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_piece
  exact h (sub_eq_zero.1 (DirectSum.degree_eq_of_mem_mem _ (Hom.mem f) h1 h0)).symm

variable {F : Site {0} ⥤ ModuleCat.{0} ℂ}

theorem exists_finite (hF : IsCoherent F) : (∀ w, Module.Finite ℂ (F.obj (point w))) ∧
    ∃ t : Finset (ℤ × ℤ), ∀ w ∉ t, Subsingleton (F.obj (point w)) := by
  obtain ⟨n, u, x, hx⟩ := hF.finite (point 0)
  have h (w : ℤ × ℤ) : ∀ y : F.obj (point w), ∃ f : ∀ i, (point 0).up (u i) ⟶ point w,
      y = ∑ i, F.map (f i) (x i) := by
    have e : (point 0).up w = point w := congrArg (Prod.mk _) (zero_add w)
    exact e ▸ hx w
  have h0 (w : ℤ × ℤ) (i : Fin n) (hw : u i ≠ w) (f : (point 0).up (u i) ⟶ point w) :
      F.map f (x i) = 0 := by
    refine hF.isLinear.map_zero ?_ _
    have e : (point 0).up (u i) = point (u i) := congrArg (Prod.mk _) (zero_add _)
    revert f
    rw [e]
    exact fun f => fn_eq_zero hw f
  classical
  refine ⟨fun w => ?_, Finset.univ.image u, fun w hw => ?_⟩
  · have hs : Submodule.span ℂ (Set.range fun i : {i // u i = w} =>
        F.map (homOf (A := (point 0).up (u i)) (B := point w) (subset_refl _) one_mem_piece (by
          show w - (0 + u i) = 0
          rw [i.2, zero_add, sub_self])) (x i)) = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨f, rfl⟩ := h w y
      refine sum_mem fun i _ => ?_
      by_cases hi : u i = w
      · obtain ⟨c, hc⟩ := eq_algebraMap (Hom.fn (f i))
        rw [hF.isLinear.map_smul (c := c) (f := homOf (A := (point 0).up (u i)) (B := point w)
          (subset_refl _) one_mem_piece (by
          show w - (0 + u i) = 0
          rw [hi, zero_add, sub_self])) (by rw [hc, homOf_fn, Algebra.algebraMap_eq_smul_one])]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [h0 w i hi]
        exact zero_mem _
    exact ⟨hs ▸ Submodule.fg_span (Set.finite_range _)⟩
  · refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨f, rfl⟩ := h w y
    exact Finset.sum_eq_zero fun i _ =>
      h0 w i (fun hi => hw (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)) _

variable {K : Type*} [Field K] (q t : K)

/-- The character of a representation of the torus. -/
def char (F : Site {0} ⥤ ModuleCat.{0} ℂ) : K :=
  ∑ᶠ w, Module.finrank ℂ (F.obj (point w)) * (q ^ w.1 * t ^ w.2)⁻¹

theorem isAdditive_char {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) : IsAdditive q t (char q t) where
  eq_add {F G H} hF hG hH f g w h := by
    obtain ⟨hF, s, hs⟩ := exists_finite hF
    obtain ⟨hH, s', hs'⟩ := exists_finite hH
    rw [char, char, char, ← finsum_add_distrib]
    · refine finsum_congr fun v => ?_
      have h1 := h.map_of_exact ((evaluation _ _).obj (point v))
      let S := (ShortComplex.mk f g w).map ((evaluation _ _).obj (point v))
      have : Module.Finite ℂ S.X₁ := hF v
      have : Module.Finite ℂ S.X₃ := hH v
      rw [← add_mul, ← Nat.cast_add]
      exact congrArg (fun n : ℕ => (n : K) * (q ^ v.1 * t ^ v.2)⁻¹)
        (ModuleCat.free_shortExact_finrank_add h1 rfl rfl)
    · refine s.finite_toSet.subset fun w hw => by_contra fun h => hw ?_
      have := hs w h
      simp [Module.finrank_zero_of_subsingleton]
    · refine s'.finite_toSet.subset fun w hw => by_contra fun h => hw ?_
      have := hs' w h
      simp [Module.finrank_zero_of_subsingleton]
  eq_smul {F G} hF hG w i := by
    rw [char, char, smul_eq_mul, mul_finsum]
    refine Eq.trans (finsum_congr fun v => ?_) (finsum_comp_equiv (Equiv.addRight w))
    have h1 : Module.finrank ℂ (G.obj (point v)) = Module.finrank ℂ (F.obj (point (v + w))) :=
      LinearEquiv.finrank_eq (i.app (point v)).toLinearEquiv
    rw [h1, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, zpow_add₀ hq, zpow_add₀ ht]
    have := zpow_ne_zero w.1 hq
    have := zpow_ne_zero w.2 ht
    have := zpow_ne_zero v.1 hq
    have := zpow_ne_zero v.2 ht
    field_simp

/-- **The class of a representation determines its character.** -/
theorem exists_char {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) : ∃ φ : KTheory q t {0} →ₗ[K] K,
    ∀ F : Site {0} ⥤ ModuleCat.{0} ℂ, IsCoherent F → φ (sheafClass q t F) = char q t F :=
  (isAdditive_char hq ht).exists_linearMap

/-- The characters of the torus are the classes of the twists of the trivial representation. -/
theorem exists_char_shift {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) : ∃ φ : KTheory q t {0} →ₗ[K] K,
    ∀ w : ℤ × ℤ, φ (sheafClass q t (shift w ⋙ structureSheaf {0})) = q ^ w.1 * t ^ w.2 := by
  obtain ⟨φ, h⟩ := exists_char hq ht
  refine ⟨φ, fun w => ?_⟩
  rw [h _ ((isCoherent_structureSheaf _).shift w), char, finsum_eq_single _ (-w)]
  · have h1 : Module.finrank ℂ ((shift w ⋙ structureSheaf {0}).obj (point (-w))) = 1 := by
      have : Nontrivial (Functions {∅}) := (FixedFlag.eval (s := {0})
        ⟨{⊥}, by simp, by simp⟩ : Functions {∅} →ₐ[ℂ] ℂ).toRingHom.domain_nontrivial
      refine (finrank_eq_one_iff_of_nonzero' (ofFunction (A := (point (-w)).up w) one_mem_piece
        (neg_add_cancel w)) fun h => one_ne_zero (congrArg Subtype.val h)).2 fun f => ?_
      obtain ⟨c, hc⟩ := eq_algebraMap f.1
      exact ⟨c, Subtype.ext (hc.trans (Algebra.algebraMap_eq_smul_one c)).symm⟩
    rw [h1]
    simp [mul_comm]
  · intro v hv
    have : Subsingleton ((shift w ⋙ structureSheaf {0}).obj (point v)) :=
      subsingleton_of_forall_eq 0 fun f => Subtype.ext <|
        fn_eq_zero (v := 0) (w := v + w) (fun h => hv (eq_neg_of_add_eq_zero_left h.symm))
          (Hom.mk (subset_refl _) f.1 (by rw [sub_zero]; exact f.2))
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]

/-! ### The localisation theorem -/

section Localisation

open FurtherNotions.HilbertAction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- **The localisation theorem**: the classes of the skyscraper sheaves at the fixed points are a
basis of the K-theory. -/
theorem exists_basis (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ b : Module.Basis YoungDiagram K (HilbertKTheory q t), ∀ μ, b μ = fixedPointClass q t μ := by
  refine ⟨.mk (linearIndependent_fixedPointClass hqt) fun x _ => ?_,
    fun μ => Module.Basis.mk_apply _ _ _⟩
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | of d x =>
    have h : Submodule.span K (Set.range fun c : FixedFlag {d} => sheafClass q t c.skyscraper) ≤
        (Submodule.span K (Set.range (fixedPointClass q t))).comap
          (DirectSum.lof K ℕ (fun d => KTheory q t {d}) d) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, rfl⟩
      obtain ⟨ν, rfl⟩ := bijective_diagramFlag.2 c
      exact Submodule.subset_span ⟨_, (lof_skyscraper ν).symm⟩
    rw [span_sheafClass_skyscraper (fun w hw => Prod.ext_iff.2
      (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt hw)) (hqt.ne_zero 0) (hqt.ne_zero 1)] at h
    exact h trivial

/-- **The class of the structure sheaf** has the coefficients `1 / g_μ`, where `g_μ` is the product
over the boxes of `μ` with the arms and legs. -/
theorem sheafClass_structureSheaf (hqt : AlgebraicIndependent ℚ ![q, t]) (d : ℕ) :
    .of (fun d => KTheory q t {d}) d (sheafClass q t (structureSheaf {d})) =
      ∑ μ ∈ YoungDiagram.ofCard d, (∏ b ∈ μ.cells,
        (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (μ.colLen b.2 - b.1)) *
          (1 - q⁻¹ ^ (μ.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1)))⁻¹ •
            fixedPointClass q t μ := by
  rw [← Finset.sum_coe_sort]
  exact (lof_sheafClass_forms hqt d 0).trans (Finset.sum_congr rfl fun μ _ => by
    rw [pow_zero, one_mul]; rfl)

end Localisation
end Supplements.HilbertKTheoryTests

end
