/-
Weighted sums at a truncated variable and the counts of each multiplicity at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles
import Mathlib.RingTheory.AdjoinRoot

/-!
# Weighted sums at a truncated variable

With the value `X` in `F₂[X]/(X ^ (N + 1))` at one point `p` the weighted sums of discs and of
triangles have as their coefficients of `X ^ n`, `n ≤ N`, the counts of multiplicity `n` at `p`.
So the inputs of the weighted identities for every `N` give identities of convolutions of these
counts: triangles with a cycle at one corner are a chain map, and for two cycles with product
zero in every multiplicity the counts of rectangles are a null homotopy of the composite.

## Main definitions

* `FloerAnalysis.Weighted.Truncation N`, `FloerAnalysis.Weighted.truncValue N`: ring and value.
* `FloerAnalysis.Weighted.rectangleLevelCount`: the rigid rectangles of one multiplicity.

## Main results

* `FloerAnalysis.Weighted.truncCoeff_discSum`, `FloerAnalysis.Weighted.truncCoeff_triangleSum`,
  `FloerAnalysis.Weighted.truncCoeff_rectangleSum`: the coefficients.
* `FloerAnalysis.Weighted.convolve_triangle_comm`: the chain map.
* `FloerAnalysis.Weighted.convolve_rectangle_null`: the null homotopy.
-/

open scoped Manifold ContDiff Polynomial
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.Weighted

open Degeneration (Gen exponentOf exponentOf_eq)

/-! ### The truncated variable -/

/-- The ring `F₂[X]/(X ^ (N + 1))`. -/
abbrev Truncation (N : ℕ) : Type := AdjoinRoot ((Polynomial.X : (ZMod 2)[X]) ^ (N + 1))

/-- The class of the variable as the value of one point. -/
def truncValue (N : ℕ) : Fin 1 → Truncation N := fun _ => AdjoinRoot.root _

/-- The coefficient of `X ^ n`. -/
def truncCoeff (N n : ℕ) : Truncation N →ₗ[ZMod 2] ZMod 2 :=
  Polynomial.lcoeff (ZMod 2) n ∘ₗ AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (N + 1))

variable {N n : ℕ}

/-- The coefficient of the class of a polynomial. -/
theorem truncCoeff_mk (hn : n ≤ N) (f : (ZMod 2)[X]) :
    truncCoeff N n (AdjoinRoot.mk _ f) = f.coeff n := by
  rw [truncCoeff, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, Polynomial.lcoeff_apply]
  conv_rhs => rw [← Polynomial.modByMonic_add_div f (Polynomial.X ^ (N + 1))]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- The coefficient of a product. -/
theorem truncCoeff_mul (hn : n ≤ N) (a b : Truncation N) :
    truncCoeff N n (a * b) =
      ∑ i ∈ Finset.range (n + 1), truncCoeff N i a * truncCoeff N (n - i) b := by
  induction a using AdjoinRoot.induction_on with | ih f => ?_
  induction b using AdjoinRoot.induction_on with | ih g => ?_
  rw [← map_mul, truncCoeff_mk hn, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [truncCoeff_mk (by omega), truncCoeff_mk (by omega)]

/-- The coefficient of a power of the variable. -/
theorem truncCoeff_weight (hn : n ≤ N) (e : Fin 1 →₀ ℕ) :
    truncCoeff N n (weight (truncValue N) e) = if e 0 = n then 1 else 0 := by
  rw [weight, Fin.prod_univ_one, truncValue, ← AdjoinRoot.mk_X, ← map_pow, truncCoeff_mk hn,
    Polynomial.coeff_X_pow]
  exact if_congr eq_comm rfl rfl

/-- Finitely many weights that are non-zero leave finitely many points of multiplicity `n`, and
the coefficient of their sum is their number. -/
theorem truncCoeff_finsum_weight {T : Type*} {P : T → ℤ → Prop} (hu : ∀ t, ∃! k, P t k)
    (h0 : ∀ t k, P t k → 0 ≤ k) (hn : n ≤ N)
    (hfin : (support fun t => weight (truncValue N) (exponentOf fun _ => P t)).Finite) :
    Finite {t // P t n} ∧
      truncCoeff N n (∑ᶠ t, weight (truncValue N) (exponentOf fun _ => P t)) =
        (Nat.card {t // P t n} : ZMod 2) := by
  classical
  have he : ∀ t, exponentOf (l := 1) (fun _ => P t) 0 = n ↔ P t n := fun t => by
    obtain ⟨k, hk, hku⟩ := hu t
    rw [exponentOf_eq (n := fun _ => k) fun _ r => ⟨hku r, fun e => e ▸ hk⟩]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rwa [show (n : ℤ) = k by have := h0 t k hk; omega]
    · rw [← hku _ e, Int.toNat_natCast]
  have hsub : ∀ t, P t n → t ∈ hfin.toFinset := fun t ht => by
    rw [Set.Finite.mem_toFinset, mem_support]
    intro hz
    have := truncCoeff_weight hn (exponentOf (l := 1) fun _ => P t)
    rw [hz, map_zero, if_pos ((he t).2 ht)] at this
    exact zero_ne_one this
  have hf : {t | P t (n : ℤ)}.Finite := hfin.subset fun t ht => hfin.mem_toFinset.1 (hsub t ht)
  refine ⟨hf.to_subtype, ?_⟩
  rw [finsum_eq_sum _ hfin, map_sum,
    Finset.sum_congr rfl fun t _ => truncCoeff_weight hn (exponentOf (l := 1) fun _ => P t),
    Finset.sum_boole]
  refine congrArg Nat.cast (Nat.subtype_card _ fun t => ?_).symm
  rw [Finset.mem_filter, he]
  exact ⟨fun h => h.2, fun h => ⟨hsub t h, h⟩⟩

/-- Finitely many weights that are non-zero at every truncation leave finitely many points of
each multiplicity. -/
theorem finite_of_support_weight {T : Type*} {P : T → ℤ → Prop} (hu : ∀ t, ∃! k, P t k)
    (h0 : ∀ t k, P t k → 0 ≤ k)
    (hfin : ∀ N, (support fun t => weight (truncValue N) (exponentOf fun _ => P t)).Finite)
    (k : ℤ) : Finite {t // P t k} := by
  rcases lt_or_ge k 0 with hk | hk
  · have : IsEmpty {t // P t k} := ⟨fun t => hk.not_ge (h0 _ _ t.2)⟩
    infer_instance
  lift k to ℕ using hk
  exact (truncCoeff_finsum_weight hu h0 le_rfl (hfin k)).1

/-- A convolution at a natural number. -/
theorem convolve_natCast {G G' G'' : Type*} (a : G → G' → ℤ → ZMod 2) (b : G' → G'' → ℤ → ZMod 2)
    (x : G) (z : G'') :
    convolve a b x z n =
      ∑ᶠ y, ∑ i ∈ Finset.range (n + 1), a x y i * b y z ((n - i : ℕ) : ℤ) := by
  refine finsum_congr fun y => Finset.sum_bij' (fun k _ => k.toNat) (fun i _ => (i : ℤ))
    (fun k hk => ?_) (fun i hi => ?_) (fun k hk => ?_) (fun i _ => Int.toNat_natCast i)
    fun k hk => ?_
  all_goals simp only [Finset.mem_Icc, Finset.mem_range] at *
  · omega
  · omega
  · exact Int.toNat_of_nonneg hk.1
  · congr 2 <;> omega

/-- The coefficient of a sum of products is a convolution. -/
theorem truncCoeff_sum_mul {G G' G'' H : Type*} [Fintype H] (e : G' ≃ H)
    (a : G → G' → ℤ → ZMod 2) (b : G' → G'' → ℤ → ZMod 2) (x : G) (z : G'') (hn : n ≤ N)
    {A B : H → Truncation N} (hA : ∀ y, ∀ i ≤ N, truncCoeff N i (A (e y)) = a x y i)
    (hB : ∀ y, ∀ i ≤ N, truncCoeff N i (B (e y)) = b y z i) :
    truncCoeff N n (∑ y, A y * B y) = convolve a b x z n := by
  have := Fintype.ofEquiv H e.symm
  rw [convolve_natCast, finsum_eq_sum_of_fintype, map_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => (truncCoeff_mul hn _ _).trans
    (Finset.sum_congr rfl fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [hA y i (by omega), hB y (n - i) (by omega)]

/-! ### The coefficients -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ δ : Fin d → Circle → S} {p : S}
  {J Jab Jbc Jcd Jac Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off each circle of two families is off their curves. -/
theorem mem_offCurves_of_notMem (ha : ∀ k, p ∉ range (α k)) (hb : ∀ k, p ∉ range (β k)) :
    p ∈ offCurves (range ∘ α) (range ∘ β) := fun h =>
  h.elim (fun h => (mem_iUnion.1 h).elim ha) fun h => (mem_iUnion.1 h).elim hb

/-- **The coefficient of a disc sum.** -/
theorem truncCoeff_discSum (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hp : p ∈ offCurves (range ∘ α) (range ∘ β)) (hn : n ≤ N) {x y : Gen α β}
    (hfin : (support (discWeight (truncValue N) α β (fun _ => p) J (x := x) (y := y))).Finite)
    (h0 : ∀ (t : Degeneration.Disc α β J x y) k,
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 k → 0 ≤ k) :
    truncCoeff N n (discSum (truncValue N) α β (fun _ => p) J x y) =
      DiscLevels.count α β p J x y n := by
  obtain ⟨hf, e⟩ := truncCoeff_finsum_weight (T := Degeneration.Disc α β J x y)
    (P := fun t => IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1 hp) h0 hn hfin
  exact e.trans (DiscLevels.levelCount_eq_natCard hα hβ hαβ hp (by omega) hf).symm

/-- **The coefficient of a triangle sum.** -/
theorem truncCoeff_triangleSum (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hp : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k)) (hn : n ≤ N)
    {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (hfin : (support (triangleWeight (truncValue N) α β γ (fun _ => p) K (x := x) (y := y)
      (v := v))).Finite)
    (h0 : ∀ (t : Triangle α β γ K x y v) k, IsTriangleMultiplicity p t.1.1 k → 0 ≤ k) :
    truncCoeff N n (triangleSum (truncValue N) α β γ (fun _ => p) K x y v) =
      triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 y.1 v.1 n := by
  exact ((truncCoeff_finsum_weight (T := Triangle α β γ K x y v)
    (P := fun t => IsTriangleMultiplicity p t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity (fun k => (hp k).1) (fun k => (hp k).2.1)
      (fun k => (hp k).2.2) t.1.1) h0 hn hfin).2).trans
    (MinusTriangle.triangleLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ hp x y v n).symm

variable (α β γ δ p Jr) in
/-- The number modulo two of the rectangles of index minus one and multiplicity `n` at `p`. -/
def rectangleLevelCount (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) (n : ℤ) :
    ZMod 2 :=
  Nat.card {t : Rectangle α β γ δ Jr x y z v // HasRectangleWinding p t.1.1 n}

/-- The counts of rectangles vanish for negative multiplicities. -/
theorem rectangleLevelCount_of_neg
    (h : RectangleEnds (truncValue N) α β γ δ (fun _ => p) Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) {k : ℤ} (hk : k < 0) :
    rectangleLevelCount α β γ δ p Jr x y z v k = 0 := by
  have : IsEmpty {t : Rectangle α β γ δ Jr x y z v // HasRectangleWinding p t.1.1 k} :=
    ⟨fun t => hk.not_ge ((h.rectangles x y z v).2 t.1 0 k t.2)⟩
  simp [rectangleLevelCount]

/-- **The coefficient of a rectangle sum.** -/
theorem truncCoeff_rectangleSum
    (h : RectangleEnds (truncValue N) α β γ δ (fun _ => p) Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    (hn : n ≤ N) (x : Gen α β) (y : Gen β γ) (z : Gen γ δ) (v : Gen α δ) :
    truncCoeff N n (rectangleSum (truncValue N) α β γ δ (fun _ => p) Jr x y z v) =
      rectangleLevelCount α β γ δ p Jr x y z v n :=
  (truncCoeff_finsum_weight (T := Rectangle α β γ δ Jr x y z v)
    (P := fun t => HasRectangleWinding p t.1.1)
    (fun t => existsUnique_hasRectangleWinding (fun k => (h.off 0 k).1) (fun k => (h.off 0 k).2.1)
      (fun k => (h.off 0 k).2.2.1) (fun k => (h.off 0 k).2.2.2) t.1.1)
    (fun t k => (h.rectangles x y z v).2 t 0 k) hn (h.rectangles x y z v).1).2

/-! ### The identities -/

variable (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
include hα hβ hγ hαβ hβγ hαγ

omit hα hβ hγ hαβ hβγ hαγ in
/-- The inputs at every truncation are those of the counts of every multiplicity. -/
theorem TriangleEnds.levelEnds
    (h : ∀ N, TriangleEnds (truncValue N) α β γ (fun _ => p) Jab Jbc Jac K) :
    MinusTriangle.LevelEnds α β γ p Jab Jbc Jac K where
  off := (h 0).off 0
  finite_ab x x' n := finite_of_support_weight (T := Degeneration.Disc α β Jab x x')
    (P := fun t => IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1
      (mem_offCurves_of_notMem (fun j => ((h 0).off 0 j).1) fun j => ((h 0).off 0 j).2.1))
    (fun t => (h 0).nonneg_ab x x' t 0) (fun N => (h N).finite_ab x x') n
  finite_bc y y' n := finite_of_support_weight (T := Degeneration.Disc β γ Jbc y y')
    (P := fun t => IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1
      (mem_offCurves_of_notMem (fun j => ((h 0).off 0 j).2.1) fun j => ((h 0).off 0 j).2.2))
    (fun t => (h 0).nonneg_bc y y' t 0) (fun N => (h N).finite_bc y y') n
  finite_ac v v' n := finite_of_support_weight (T := Degeneration.Disc α γ Jac v v')
    (P := fun t => IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1
      (mem_offCurves_of_notMem (fun j => ((h 0).off 0 j).1) fun j => ((h 0).off 0 j).2.2))
    (fun t => (h 0).nonneg_ac v v' t 0) (fun N => (h N).finite_ac v v') n
  finite x y v n := finite_of_support_weight (T := Triangle α β γ K x y v)
    (P := fun t => IsTriangleMultiplicity p t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity (fun j => ((h 0).off 0 j).1)
      (fun j => ((h 0).off 0 j).2.1) (fun j => ((h 0).off 0 j).2.2) t.1.1)
    (fun t => (h 0).nonneg x y v t 0) (fun N => (h N).finite x y v) n
  nonneg_ab x x' t := (h 0).nonneg_ab x x' t 0
  nonneg_bc y y' t := (h 0).nonneg_bc y y' t 0
  nonneg_ac v v' t := (h 0).nonneg_ac v v' t 0
  nonneg x y v t := (h 0).nonneg x y v t 0
  even x y v ψ hψ := by
    refine (h (triangleExponent α β γ (fun _ : Fin 1 => p) ψ 0)).even x y v ψ hψ fun h0 => ?_
    have := truncCoeff_weight (N := triangleExponent α β γ (fun _ : Fin 1 => p) ψ 0) le_rfl
      (triangleExponent α β γ (fun _ : Fin 1 => p) ψ)
    rw [h0, map_zero, if_pos rfl] at this
    exact zero_ne_one this

/-- **The chain map.**  Triangles with a cycle of every multiplicity at the second corner commute
with the counts of discs. -/
theorem convolve_triangle_comm [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
    (h : ∀ N, TriangleEnds (truncValue N) α β γ (fun _ => p) Jab Jbc Jac K) (θ : Gen β γ)
    (hθ : ∀ y (k : ℤ), DiscLevels.count β γ p Jbc θ y k = 0) :
    convolve (fun x x' : (univ : Set (Gen α β)) => DiscLevels.count α β p Jab x.1 x'.1)
        (fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α γ))) =>
          triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1.1 θ.1 v.1.1) =
      convolve (fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α γ))) =>
          triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1.1 θ.1 v.1.1)
        (fun v v' : (univ : Set (Gen α γ)) => DiscLevels.count α γ p Jac v.1 v'.1) := by
  funext x v k
  have e := (TriangleEnds.levelEnds h).convolve_levelCounts hα hβ hγ hαβ hβγ hαγ x.1 θ v.1 k
  simp only [convolve, hθ, zero_mul, Finset.sum_const_zero, finsum_zero, add_zero] at e ⊢
  exact ((finsum_comp_equiv (Equiv.Set.univ _)).trans e.symm).trans
    (finsum_comp_equiv (Equiv.Set.univ _)).symm

/-- **The null homotopy.**  For two cycles with product zero in every multiplicity the counts of
rectangles are, up to the truncation, a null homotopy of the composite of the two maps. -/
theorem convolve_rectangle_null (hδ : IsCurveFamily δ) (hγδ : Crosses γ δ) (hβδ : Crosses β δ)
    (hαδ : Crosses α δ) [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen γ δ)]
    [Finite (Gen α γ)] [Finite (Gen β δ)] [Finite (Gen α δ)]
    (h : RectangleEnds (truncValue N) α β γ δ (fun _ => p) Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    (θ : Gen β γ) (θ' : Gen γ δ) (hθ : ∀ y (k : ℤ), DiscLevels.count β γ p Jbc θ y k = 0)
    (hθ' : ∀ y (k : ℤ), DiscLevels.count γ δ p Jcd θ' y k = 0)
    (hprod : ∀ (q : Gen β δ) (k : ℤ),
      triangleLevelCount (range ∘ β) (range ∘ γ) (range ∘ δ) p K₃ θ.1 θ'.1 q.1 k = 0)
    (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α δ))) {k : ℤ} (hkN : k ≤ N) :
    (convolve (fun x x' : (univ : Set (Gen α β)) => DiscLevels.count α β p Jab x.1 x'.1)
          (fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α δ))) =>
            rectangleLevelCount α β γ δ p Jr x.1 θ θ' v.1) +
        convolve (fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α δ))) =>
            rectangleLevelCount α β γ δ p Jr x.1 θ θ' v.1)
          (fun v v' : (univ : Set (Gen α δ)) => DiscLevels.count α δ p Jad v.1 v'.1)) x v k =
      convolve (fun (x : (univ : Set (Gen α β))) (r : (univ : Set (Gen α γ))) =>
          triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K₁ x.1.1 θ.1 r.1.1)
        (fun (r : (univ : Set (Gen α γ))) (v : (univ : Set (Gen α δ))) =>
          triangleLevelCount (range ∘ α) (range ∘ γ) (range ∘ δ) p K₂ r.1.1 θ'.1 v.1.1) x v k := by
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen γ δ)
  have := Fintype.ofFinite (Gen α γ)
  have := Fintype.ofFinite (Gen β δ)
  have := Fintype.ofFinite (Gen α δ)
  rcases lt_or_ge k 0 with hk | hk
  · simp only [Pi.add_apply, convolve_of_neg _ _ _ _ hk, add_zero]
  lift k to ℕ using hk
  have hkN' : k ≤ N := by exact_mod_cast hkN
  have ha : ∀ i, p ∉ range (α i) := fun i => (h.off 0 i).1
  have hb : ∀ i, p ∉ range (β i) := fun i => (h.off 0 i).2.1
  have hc : ∀ i, p ∉ range (γ i) := fun i => (h.off 0 i).2.2.1
  have he : ∀ i, p ∉ range (δ i) := fun i => (h.off 0 i).2.2.2
  have e := congrArg (truncCoeff N k)
    (triangleSum_assoc hα hβ hγ hδ hαβ hβγ hγδ hαγ hβδ hαδ h x.1 θ θ' v.1)
  have hz₁ : truncCoeff N k (∑ q, triangleSum (truncValue N) β γ δ (fun _ => p) K₃ θ θ' q *
      triangleSum (truncValue N) α β δ (fun _ => p) K₄ x.1 q v.1) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [truncCoeff_mul hkN']
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [truncCoeff_triangleSum hβ hγ hδ hβγ hγδ hβδ (fun j => ⟨hb j, hc j, he j⟩)
        ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hkN')
        (h.triangles₃ _ _ _).1 fun t => (h.triangles₃ _ _ _).2 t 0, hprod, zero_mul]
  have hz₂ : truncCoeff N k (∑ y', discSum (truncValue N) β γ (fun _ => p) Jbc θ y' *
      rectangleSum (truncValue N) α β γ δ (fun _ => p) Jr x.1 y' θ' v.1) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [truncCoeff_mul hkN']
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [truncCoeff_discSum hβ hγ hβγ (mem_offCurves_of_notMem hb hc)
        ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hkN')
        (h.discs_bc _ _).1 fun t => (h.discs_bc _ _).2 t 0, hθ, zero_mul]
  have hz₃ : truncCoeff N k (∑ z', discSum (truncValue N) γ δ (fun _ => p) Jcd θ' z' *
      rectangleSum (truncValue N) α β γ δ (fun _ => p) Jr x.1 θ z' v.1) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [truncCoeff_mul hkN']
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [truncCoeff_discSum hγ hδ hγδ (mem_offCurves_of_notMem hc he)
        ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hkN')
        (h.discs_cd _ _).1 fun t => (h.discs_cd _ _).2 t 0, hθ', zero_mul]
  simp only [map_add, hz₁, hz₂, hz₃, add_zero] at e
  rw [truncCoeff_sum_mul (Equiv.Set.univ (Gen α γ))
      (fun (x : (univ : Set (Gen α β))) (r : (univ : Set (Gen α γ))) =>
        triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K₁ x.1.1 θ.1 r.1.1)
      (fun (r : (univ : Set (Gen α γ))) (v : (univ : Set (Gen α δ))) =>
        triangleLevelCount (range ∘ α) (range ∘ γ) (range ∘ δ) p K₂ r.1.1 θ'.1 v.1.1) x v hkN'
      (fun r i hi => truncCoeff_triangleSum hα hβ hγ hαβ hβγ hαγ (fun j => ⟨ha j, hb j, hc j⟩) hi
        (h.triangles₁ _ _ _).1 fun t => (h.triangles₁ _ _ _).2 t 0)
      (fun r i hi => truncCoeff_triangleSum hα hγ hδ hαγ hγδ hαδ (fun j => ⟨ha j, hc j, he j⟩) hi
        (h.triangles₂ _ _ _).1 fun t => (h.triangles₂ _ _ _).2 t 0),
    truncCoeff_sum_mul (Equiv.Set.univ (Gen α β))
      (fun x x' : (univ : Set (Gen α β)) => DiscLevels.count α β p Jab x.1 x'.1)
      (fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α δ))) =>
        rectangleLevelCount α β γ δ p Jr x.1 θ θ' v.1) x v hkN'
      (fun x' i hi => truncCoeff_discSum hα hβ hαβ (mem_offCurves_of_notMem ha hb) hi
        (h.discs_ab _ _).1 fun t => (h.discs_ab _ _).2 t 0)
      (fun x' i hi => truncCoeff_rectangleSum h hi _ θ θ' v.1),
    truncCoeff_sum_mul (Equiv.Set.univ (Gen α δ))
      (fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α δ))) =>
        rectangleLevelCount α β γ δ p Jr x.1 θ θ' v.1)
      (fun v v' : (univ : Set (Gen α δ)) => DiscLevels.count α δ p Jad v.1 v'.1) x v hkN'
      (fun v' i hi => truncCoeff_rectangleSum h hi x.1 θ θ' _)
      (fun v' i hi => truncCoeff_discSum hα hδ hαδ (mem_offCurves_of_notMem ha he) hi
        (h.discs_ad _ _).1 fun t => (h.discs_ad _ _).2 t 0)] at e
  exact e.symm

end FloerAnalysis.Weighted
