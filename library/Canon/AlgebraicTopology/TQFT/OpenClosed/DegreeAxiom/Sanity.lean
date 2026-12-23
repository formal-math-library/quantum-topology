import Canon.AlgebraicTopology.TQFT.OpenClosed.DegreeAxiom
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Sanity
import Canon.AlgebraicTopology.TQFT.OpenClosed.PermutationSymmetry.Widening.ReversedPants
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.BulkState
import Canon.Lemmas.ComplementaryLemmas.OpenClosedTFT.OddPairing
import Canon.Lemmas.ComplementaryLemmas.OpenClosedTFT.PlanarAnnuli

/-!
Tests for the degree axiom of open-closed topological field theories: the products of every
theory obey it, the product of a connected surface with one output carries homogeneous states to a
state of the same degree, the two metric surfaces exist and their products vanish off one degree,
and rank-one products on the superplane obey the axiom exactly when their output vectors are even,
no odd input reaches an output, and the metrics do not mix the degrees; a metric may be odd, also
next to an even one and next to a surface with one output, and so may a product with two outputs;
of surfaces in several pieces nothing is asked.  In a theory with an odd boundary metric the map
from boundary to bulk states is odd; products on spheres and discs keep the degree there, too.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.DegreeSanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
  ComplementaryLemmas.OpenClosedTFT
open scoped Manifold ContDiff

variable {L : Type}

/-- A surface which is homeomorphic to a connected space is connected. -/
theorem connectedSpace_of_homeomorph {S : OpenClosedBorderedSurface.{0} L} {X : Type}
    [TopologicalSpace X] [ConnectedSpace X] (h : Nonempty (S.W ≃ₜ X)) : ConnectedSpace S.W :=
  let ⟨f⟩ := h
  f.symm.surjective.connectedSpace f.symm.continuous

/-- The point `x + i y` lies on the pants when it lies in the unit disc and in neither of the two
holes. -/
theorem mk_mem_pants (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ∈ OpenClosedPants.Pants ↔
      x ^ 2 + y ^ 2 ≤ 1 ∧ 1 / 16 ≤ (x - 1 / 2) ^ 2 + y ^ 2 ∧
        1 / 16 ≤ (x + 1 / 2) ^ 2 + y ^ 2 := by
  change ‖(⟨x, y⟩ : ℂ)‖ ≤ 1 ∧ 1 / 4 ≤ ‖(⟨x, y⟩ : ℂ) - 1 / 2‖ ∧ 1 / 4 ≤ ‖(⟨x, y⟩ : ℂ) + 1 / 2‖ ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, ← sq_le_sq₀ (by norm_num) (norm_nonneg _),
    ← sq_le_sq₀ (by norm_num) (norm_nonneg (_ + _)), Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  norm_num
  simp only [sq]

/-- The pants are connected: straight up or straight down, every point reaches the unit circle. -/
theorem isConnected_pants : IsConnected OpenClosedPants.Pants := by
  have hS : range ((↑) : Circle → ℂ) ⊆ OpenClosedPants.Pants :=
    range_subset_iff.2 OpenClosedPants.outer_mem
  refine ⟨⟨1, hS ⟨1, rfl⟩⟩, isPreconnected_of_forall 1 fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (mk_mem_pants z.re z.im).1 hz
  have hx : 0 ≤ 1 - z.re ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hx
  obtain ⟨s, hs, ht⟩ : ∃ s : ℝ, z.re ^ 2 + s ^ 2 = 1 ∧
      ∀ t ∈ uIcc z.im s, z.im ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ s ^ 2 := by
    rcases le_total 0 z.im with h | h
    · refine ⟨√(1 - z.re ^ 2), by linarith, fun t ht => ?_⟩
      rw [uIcc_of_le (Real.le_sqrt_of_sq_le (by linarith))] at ht
      exact ⟨pow_le_pow_left₀ h ht.1 2, pow_le_pow_left₀ (h.trans ht.1) ht.2 2⟩
    · refine ⟨-√(1 - z.re ^ 2), by linarith [neg_sq √(1 - z.re ^ 2)], fun t ht => ?_⟩
      rw [uIcc_of_ge (neg_le.1 (Real.le_sqrt_of_sq_le (by linarith [neg_sq z.im])))] at ht
      constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨(fun t : ℝ => (⟨z.re, t⟩ : ℂ)) '' uIcc z.im s ∪ range ((↑) : Circle → ℂ),
    union_subset ?_ hS, Or.inr ⟨1, rfl⟩, Or.inl ⟨z.im, left_mem_uIcc, rfl⟩,
    IsPreconnected.union ⟨z.re, s⟩ ⟨s, right_mem_uIcc, rfl⟩ ?_
      (isPreconnected_uIcc.image _ ?_) (isPreconnected_range (α := Circle) (by fun_prop))⟩
  · rintro _ ⟨t, h, rfl⟩
    obtain ⟨h5, h6⟩ := ht t h
    exact (mk_mem_pants _ _).2 ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨⟨⟨z.re, s⟩, by
      simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply, ← sq, hs]⟩, rfl⟩
  · exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk_right z.re)).continuousOn

/-- **Every theory obeys the degree axiom.**  The products of an open-closed topological field
theory have degree zero when the surface is connected and has one output, on spheres and discs alone
if some metric is odd, and the metrics have a degree. -/
theorem satisfiesDegreeAxiom_Φ (T : OpenClosedTopologicalFieldTheory.{0} L) :
    SatisfiesDegreeAxiom T.H T.grading fun {_ _ _ _} S {_ _} h => T.Φ S h :=
  ⟨fun _ _ _ _ _ _ h hS ht => T.degree_one h hS ht, fun _ _ _ _ _ h _ => T.degree_metric h⟩

/-- **The map from boundary to bulk states may be odd.**  There are a theory and an annulus with an
incoming open string on one boundary circle, whose other circle is an outgoing closed string, such
that the product of the annulus is odd and not even.  So, if a metric is odd, degree zero cannot be
asked of every connected surface with one output. -/
theorem exists_odd_boundary_to_bulk (c : L) :
    ∃ (T : OpenClosedTopologicalFieldTheory.{0} L) (S : OpenClosedBorderedSurface.{0} L)
      (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => some (c, c)) (fun _ => none) inc out), ConnectedSpace S.W ∧
        HasDegree (fun _ => T.grading (some (c, c))) (fun _ => T.grading none) (T.Φ S h) 1 ∧
        ¬ HasDegree (fun _ => T.grading (some (c, c))) (fun _ => T.grading none) (T.Φ S h) 0 :=
  have : Nonempty L := ⟨c⟩
  ⟨ComplementaryLemmas.Clifford.cliffordTheory L, ComplementaryLemmas.Clifford.bulkStateSurface c, _, _,
    ComplementaryLemmas.Clifford.isEnumeration_bulkStateSurface c,
    ComplementaryLemmas.Clifford.connectedSpace_bulkStateSurface c,
    ComplementaryLemmas.Clifford.hasDegree_bulkStateSurface c,
    ComplementaryLemmas.Clifford.not_hasDegree_bulkStateSurface c⟩

section Consequences

variable {H : Option (L × L) → Type} [∀ s, AddCommGroup (H s)] [∀ s, Module ℂ (H s)]
  {G : ∀ s, SuperVectorSpace ℂ (H s)}
  {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
    IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}

/-- **Even metrics.**  If all metrics are even, the axiom says that every product of a connected
surface with exactly one output has degree zero. -/
theorem satisfiesDegreeAxiom_iff_of_even (hΦ : ¬ HasOddMetric G Φ) :
    SatisfiesDegreeAxiom H G Φ ↔ ∀ (m : ℕ) (a : Fin m → Option (L × L)) (b : Fin 1 → Option (L × L))
      (S : OpenClosedBorderedSurface.{0} L) (inc : Fin m → Fin S.n) (out : Fin 1 → Fin S.n)
      (h : IsEnumeration S a b inc out), ConnectedSpace S.W →
      HasDegree (fun i => G (a i)) (fun j => G (b j)) (Φ S h) 0 :=
  ⟨fun h m a b S inc out he hS => h.1 m a b S inc out he hS (absurd · hΦ),
    fun h => ⟨fun m a b S inc out he hS _ => h m a b S inc out he hS, fun a b S inc out he _ =>
      ⟨0, not_not.1 fun hn => hΦ ⟨a, b, S, inc, out, he, hn⟩⟩⟩⟩

/-- **One output: the degree is kept.**  On a connected surface with one outgoing string boundary,
of the sector `s`, products which obey the axiom carry a tensor of homogeneous states of the
degrees `d i` to a state of the sector `s` whose degree is the sum of the `d i`.  If some metric is
odd, this holds on spheres and discs. -/
theorem SatisfiesDegreeAxiom.state_mem_part (hΦ : SatisfiesDegreeAxiom H G Φ) {m : ℕ}
    {a : Fin m → Option (L × L)} {s : Option (L × L)} {S : OpenClosedBorderedSurface.{0} L}
    [hS : ConnectedSpace S.W] {inc : Fin m → Fin S.n} {out : Fin 1 → Fin S.n}
    (ht : HasOddMetric G Φ → IsTreeLevel S (out 0)) (h : IsEnumeration S a (fun _ => s) inc out)
    {d : Fin m → ZMod 2} {x : ∀ i, H (a i)}
    (hx : ∀ i, x i ∈ (G (a i)).part (d i)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (Φ S h (⨂ₜ[ℂ] i, x i)) ∈
      (G s).part (∑ i, d i) := by
  have h1 := (hΦ.1 m a _ S inc out h hS ht).apply_tprod hx
  rw [add_zero] at h1
  exact subsingletonEquiv_mem_part (fun _ : Fin 1 => G s) h1

/-- **The bulk metric has a degree.**  There is a surface homeomorphic to `circle × [0, 1]`
with two incoming closed string boundaries, and a degree `δ`, such that products which obey the
axiom vanish on two homogeneous bulk states whose degrees do not add up to `δ`. -/
theorem SatisfiesDegreeAxiom.exists_degree_bulk (hΦ : SatisfiesDegreeAxiom H G Φ) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out) (δ : ZMod 2),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
        ∀ (e f : ZMod 2) (x : Fin 2 → H none), x 0 ∈ (G none).part e →
          x 1 ∈ (G none).part f → e + f + δ = 1 → Φ S h (⨂ₜ[ℂ] i, x i) = 0 := by
  obtain ⟨S, inc, out, hS, h⟩ := Sanity.exists_isEnumeration_two_incoming L
  obtain ⟨δ, hδ⟩ := hΦ.2 _ _ S inc out h (connectedSpace_of_homeomorph hS)
  refine ⟨S, inc, out, h, δ, hS, fun e f x hx hy hef => ?_⟩
  have hxy : ∀ i, x i ∈ (G none).part ((![e, f] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h1 := hδ.apply_tprod hxy
  rw [Fin.sum_univ_two, show (![e, f] : Fin 2 → ZMod 2) 0 + (![e, f] : Fin 2 → ZMod 2) 1 + δ = 1
    from hef] at h1
  exact eq_zero_of_mem_tensorPart_one _ h1

/-- **The boundary metrics have a degree.**  For all labels `a` and `b` there is a surface
homeomorphic to the disc `[0, 1] × [0, 1]` with two incoming open string boundaries, the first
from `b` to `a` and the second from `a` to `b`, and a degree `δ`, such that products which obey
the axiom vanish on two homogeneous boundary states whose degrees do not add up to `δ`. -/
theorem SatisfiesDegreeAxiom.exists_degree_boundary (hΦ : SatisfiesDegreeAxiom H G Φ)
    (a b : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
      (h : IsEnumeration S ![some (b, a), some (a, b)] (fun _ => none) inc out) (δ : ZMod 2),
      Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧
        ∀ (e f : ZMod 2) (x : ∀ i, H (![some (b, a), some (a, b)] i)),
          x 0 ∈ (G (some (b, a))).part e → x 1 ∈ (G (some (a, b))).part f → e + f + δ = 1 →
            Φ S h (⨂ₜ[ℂ] i, x i) = 0 := by
  obtain ⟨S, inc, out, h, hS, -⟩ := Sanity.exists_isEnumeration_strip_incoming a b
  obtain ⟨δ, hδ⟩ := hΦ.2 _ _ S inc out h (connectedSpace_of_homeomorph hS)
  refine ⟨S, inc, out, h, δ, hS, fun e f x hx hy hef => ?_⟩
  have hxy : ∀ i, x i ∈ (G (![some (b, a), some (a, b)] i)).part
      ((![e, f] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h1 := hδ.apply_tprod hxy
  rw [Fin.sum_univ_two, show (![e, f] : Fin 2 → ZMod 2) 0 + (![e, f] : Fin 2 → ZMod 2) 1 + δ = 1
    from hef] at h1
  exact eq_zero_of_mem_tensorPart_one _ h1

end Consequences

section RankOne

/-- **Rank-one products on the superplane.**  Every state space is the plane `ℂ × ℂ` with an
even and an odd axis.  A surface with outputs sends `x₁ ⊗ ⋯ ⊗ x_m` to the tensor of the
vectors `e s`, one for each outgoing string boundary of the sector `s`, times the numbers
`(xᵢ).1 + c * (xᵢ).2`; a surface without outputs multiplies the numbers
`(xᵢ).1 + c' s * (xᵢ).2`, where `s` is the sector of the `i`-th incoming string boundary.
These products obey the degree axiom exactly when every vector `e s` is even, the odd inputs do
not reach a nonzero output, and no metric mixes the degrees: the identity cylinder and the
identity half-strips see `e` and `c`, the metric cylinder sees `c' none`, and the metric strip
of the labels `a` and `b` sees `c' (some (a, b))`. -/
theorem satisfiesDegreeAxiom_rankOneProduct_iff (c : ℂ) (e : Option (L × L) → ℂ × ℂ)
    (c' : Option (L × L) → ℂ) :
    SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
        (fun {_ n a b} _ {_ _} _ =>
          rankOneProduct
            (fun i => LinearMap.fst ℂ ℂ ℂ +
              (if n = 0 then c' (a i) else c) • LinearMap.snd ℂ ℂ ℂ)
            fun j => e (b j)) ↔
      (∀ s, (e s).2 = 0) ∧ (∀ s, c * (e s).1 = 0) ∧ ∀ s, c' s = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have key2 : ∀ (a : Fin 2 → Option (L × L)),
        (∃ δ, HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
          (rankOneProduct
            (fun i : Fin 2 => LinearMap.fst ℂ ℂ ℂ +
              (if (0 : ℕ) = 0 then c' (a i) else c) • LinearMap.snd ℂ ℂ ℂ)
            fun _ : Fin 0 => e none) δ) → c' (a 1) = 0 := by
      rintro a ⟨δ, hδ⟩
      have hδ0 : δ = 0 := by
        rcases zmodTwo_eq_zero_or_one δ with h0 | h1
        · exact h0
        · exfalso
          have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 0)
            (x₀ := (1, 0)) (x₁ := (1, 0)) (mem_superPlane_zero.2 rfl)
            (mem_superPlane_zero.2 rfl) (by rw [h1]; decide)
          simp at h
      subst hδ0
      have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 1)
        (x₀ := (1, 0)) (x₁ := (0, 1)) (mem_superPlane_zero.2 rfl) (mem_superPlane_one.2 rfl)
        (by decide)
      simpa using h
    have hc' : ∀ s, c' s = 0 := by
      rintro (_ | ⟨a, b⟩)
      · obtain ⟨S, inc, out, hS, h⟩ := Sanity.exists_isEnumeration_two_incoming L
        exact key2 (fun _ => none)
          (h2 _ (fun _ => none) S inc out h (connectedSpace_of_homeomorph hS))
      · obtain ⟨S, inc, out, h, hS, -⟩ := Sanity.exists_isEnumeration_strip_incoming a b
        exact key2 ![some (b, a), some (a, b)]
          (h2 _ (fun _ => none) S inc out h (connectedSpace_of_homeomorph hS))
    have key1 : ∀ (s : Option (L × L)) (S : OpenClosedBorderedSurface.{0} L)
        (inc out : Fin 1 → Fin S.n) (_ : IsEnumeration S (fun _ => s) (fun _ => s) inc out),
        ConnectedSpace S.W → (e s).2 = 0 ∧ c * (e s).1 = 0 := by
      intro s S inc out h hS
      have hd : HasDegree (fun _ : Fin 1 => superPlane) (fun _ : Fin 1 => superPlane)
          (rankOneProduct
            (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ +
              (if (1 : ℕ) = 0 then c' s else c) • LinearMap.snd ℂ ℂ ℂ)
            fun _ : Fin 1 => e s) 0 :=
        h1 1 (fun _ => s) (fun _ => s) S inc out h hS fun ⟨_, _, _, _, _, _, hn⟩ =>
          (hn (hasDegree_zero_rankOneProduct _ (fun i => by simp [hc']) fun j => j.elim0)).elim
      have ha := smul_mem_of_hasDegree_rankOneProduct _ _ hd (d := 0) (x := (1, 0))
        (mem_superPlane_zero.2 rfl)
      have hb := smul_mem_of_hasDegree_rankOneProduct _ _ hd (d := 1) (x := (0, 1))
        (mem_superPlane_one.2 rfl)
      rw [mem_superPlane_zero] at ha
      rw [mem_superPlane_one] at hb
      exact ⟨by simpa using ha, by simpa using hb⟩
    have key1' : ∀ s, (e s).2 = 0 ∧ c * (e s).1 = 0 := by
      rintro (_ | ⟨a, b⟩)
      · obtain ⟨S, inc, out, -, -, hS, -, -, h⟩ := Sanity.exists_isEnumeration_cylinder L
        exact key1 none S inc out h (connectedSpace_of_homeomorph hS)
      · obtain ⟨S, inc, out, h, hS, -, -⟩ := Sanity.exists_isEnumeration_halfStrip b a
        exact key1 (some (a, b)) S inc out h (connectedSpace_of_homeomorph hS)
    exact ⟨fun s => (key1' s).1, fun s => (key1' s).2, hc'⟩
  · rintro ⟨he, hc, hc'⟩
    refine ⟨fun m a b S inc out h _ _ => ?_, fun a b S inc out h _ => ⟨0, ?_⟩⟩
    · by_cases hc0 : c = 0
      · exact hasDegree_zero_rankOneProduct _ (fun i => by simp [hc0]) fun j => he _
      · have h0 : e (b 0) = 0 :=
          Prod.ext ((mul_eq_zero.1 (hc (b 0))).resolve_left hc0) (he (b 0))
        have hz := rankOneProduct_eq_zero
          (fun i : Fin m => LinearMap.fst ℂ ℂ ℂ +
            (if (1 : ℕ) = 0 then c' (a i) else c) • LinearMap.snd ℂ ℂ ℂ)
          (fun j : Fin 1 => e (b j)) (j := 0) h0
        change HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin 1 => superPlane)
          (rankOneProduct
            (fun i : Fin m => LinearMap.fst ℂ ℂ ℂ +
              (if (1 : ℕ) = 0 then c' (a i) else c) • LinearMap.snd ℂ ℂ ℂ)
            fun j : Fin 1 => e (b j)) 0
        rw [hz]
        exact hasDegree_zero_map 0
    · exact hasDegree_zero_rankOneProduct _ (fun i => by simp [hc']) fun j => j.elim0

end RankOne

section Examples

/-- **Products which obey the axiom and are not those of a theory.**  Send `x₁ ⊗ ⋯ ⊗ x_m` to
the product of the first coordinates times the tensor of the even vectors `(1, 0)`, whatever
the surface: an odd input gives zero, and the output is even. -/
theorem satisfiesDegreeAxiom_fst :
    SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
      (fun {_ _ _ _} _ {_ _} _ =>
        rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) fun _ => ((1, 0) : ℂ × ℂ)) := by
  have key : ∀ m n : ℕ, HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin n => superPlane)
      (rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) fun _ => ((1, 0) : ℂ × ℂ)) 0 := by
    intro m n
    have h := hasDegree_rankOneProduct (m := m) (fun _ : Fin n => ((1, 0) : ℂ × ℂ))
      (d' := fun _ => 0) fun _ => mem_superPlane_zero.2 rfl
    rwa [Finset.sum_const_zero] at h
  exact ⟨fun m _ _ _ _ _ _ _ _ => key m 1, fun _ _ _ _ _ _ _ => ⟨0, key 2 0⟩⟩

/-- **An odd output.**  Products which send the even state `(1, 0)` to the odd state `(0, 1)`
do not obey the axiom: the identity cylinder has one output, and its product must keep the
degree. -/
theorem not_satisfiesDegreeAxiom_odd_output :
    ¬ SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
      (fun {_ _ _ _} _ {_ _} _ =>
        rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) fun _ => ((0, 1) : ℂ × ℂ)) := by
  rintro ⟨h1, -⟩
  obtain ⟨S, inc, out, -, -, hS, -, -, h⟩ := Sanity.exists_isEnumeration_cylinder L
  have hd : HasDegree (fun _ : Fin 1 => superPlane) (fun _ : Fin 1 => superPlane)
      (rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ)
        fun _ : Fin 1 => ((0, 1) : ℂ × ℂ)) 0 :=
    h1 1 _ _ S inc out h (connectedSpace_of_homeomorph hS) fun ⟨_, _, _, _, _, _, hn⟩ =>
      (hn (hasDegree_zero_fst _)).elim
  have ha := smul_mem_of_hasDegree_rankOneProduct _ _ hd (d := 0) (x := (1, 0))
    (mem_superPlane_zero.2 rfl)
  rw [mem_superPlane_zero] at ha
  simp at ha

/-- **The bulk metric alone decides.**  Let every product have the output zero, so that the
products with one output have degree zero, and let a closed input `x` contribute the number
`x.1 + x.2` and an open input `x` the number `x.1`.  The bulk metric vanishes neither on two
even states nor on an even and an odd state: it has no degree, and the axiom fails, although
every boundary metric has degree zero. -/
theorem not_satisfiesDegreeAxiom_mixed_bulk_metric :
    ¬ SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
      (fun {_ _ a _} _ {_ _} _ =>
        rankOneProduct
          (fun i => if a i = none then LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ
            else LinearMap.fst ℂ ℂ ℂ)
          fun _ => 0) := by
  rintro ⟨-, h2⟩
  obtain ⟨S, inc, out, hS, h⟩ := Sanity.exists_isEnumeration_two_incoming L
  obtain ⟨δ, hδ⟩ := h2 _ _ S inc out h (connectedSpace_of_homeomorph hS)
  rcases zmodTwo_eq_zero_or_one δ with h0 | h1
  · have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 1)
      (x₀ := (1, 0)) (x₁ := (0, 1)) (mem_superPlane_zero.2 rfl) (mem_superPlane_one.2 rfl)
      (by rw [h0]; decide)
    simp at h
  · have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 0)
      (x₀ := (1, 0)) (x₁ := (1, 0)) (mem_superPlane_zero.2 rfl) (mem_superPlane_zero.2 rfl)
      (by rw [h1]; decide)
    simp at h

/-- **A boundary metric alone decides.**  The same products with the two kinds of inputs
exchanged: an open input `x` contributes `x.1 + x.2` and a closed one `x.1`.  The boundary
metric of any two labels has no degree, and the axiom fails, although the bulk metric has
degree zero. -/
theorem not_satisfiesDegreeAxiom_mixed_boundary_metric (c d : L) :
    ¬ SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
      (fun {_ _ a _} _ {_ _} _ =>
        rankOneProduct
          (fun i => if a i = none then LinearMap.fst ℂ ℂ ℂ
            else LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
          fun _ => 0) := by
  rintro ⟨-, h3⟩
  obtain ⟨S, inc, out, h, hS, -⟩ := Sanity.exists_isEnumeration_strip_incoming c d
  obtain ⟨δ, hδ⟩ := h3 _ _ S inc out h (connectedSpace_of_homeomorph hS)
  rcases zmodTwo_eq_zero_or_one δ with h0 | h1
  · have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 1)
      (x₀ := (1, 0)) (x₁ := (0, 1)) (mem_superPlane_zero.2 rfl) (mem_superPlane_one.2 rfl)
      (by rw [h0]; decide)
    simp at h
  · have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 0)
      (x₀ := (1, 0)) (x₁ := (1, 0)) (mem_superPlane_zero.2 rfl) (mem_superPlane_zero.2 rfl)
      (by rw [h1]; decide)
    simp at h

/-- The cylinder with one incoming and one outgoing closed string. -/
theorem isEnumeration_identityCylinder (L : Type) :
    IsEnumeration (OpenClosedAnnulus.twoCircles (L := L) ![true, false] fun _ => none)
      (fun _ => none) (fun _ => none) (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → Fin 2) := by
  refine OpenClosedAnnulus.isEnumeration_twoCircles _ _ _ _
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (fun i => ?_) (fun j => ?_) (fun k _ hε => ?_) fun k _ hε => ?_
  · fin_cases i
    exact ⟨rfl, rfl⟩
  · fin_cases j
    exact ⟨rfl, rfl⟩
  · fin_cases k
    exacts [⟨0, rfl⟩, absurd hε (by simp)]
  · fin_cases k
    exacts [absurd hε (by simp), ⟨0, rfl⟩]

/-- **With an odd metric, too, spheres keep the degree.**  Products whose bulk metric
`x ⊗ y ↦ x.1 * y.2` is odd and which send the even state `(1, 0)` to the odd state `(0, 1)` do not
obey the axiom: the product of the identity cylinder must keep the degree. -/
theorem not_satisfiesDegreeAxiom_odd_metric_odd_output (L : Type) :
    ¬ SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
      (fun {_ _ _ _} _ {_ _} _ =>
        rankOneProduct
          (fun i => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ)
          fun _ => ((0, 1) : ℂ × ℂ)) := by
  rintro ⟨h1, -⟩
  have hd := h1 _ _ _ _ _ _ (isEnumeration_identityCylinder L)
    (connectedSpace_of_homeomorph ⟨OpenClosedAnnulus.annulusHomeomorph⟩)
    fun _ => isTreeLevel_twoCircles _ (fun _ => rfl) _
  have ha := smul_mem_of_hasDegree_rankOneProduct _ _ hd (d := 0) (x := (1, 0))
    (mem_superPlane_zero.2 rfl)
  rw [mem_superPlane_zero] at ha
  simp at ha

/-- **A metric may be odd.**  There are products which obey the axiom and whose bulk metric, on
a cylinder with two incoming closed string boundaries, does not have degree zero: the metric
`x ⊗ y ↦ x.1 * y.2` pairs an even state with an odd one. -/
theorem exists_satisfiesDegreeAxiom_odd_metric (L : Type) :
    ∃ Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ × ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ × ℂ),
      SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane) Φ ∧
        ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
          (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
          Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
            ¬ HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
              (Φ S h) 0 := by
  refine ⟨fun {_ _ _ _} _ {_ _} _ =>
    rankOneProduct
      (fun i => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ)
      fun _ => 0, ⟨fun m a b S inc out h _ _ => ?_,
        fun a b S inc out h _ => ⟨1, hasDegree_one_fst_snd _⟩⟩, ?_⟩
  · have hz := rankOneProduct_eq_zero
      (fun i : Fin m => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ)
      (fun _ : Fin 1 => (0 : ℂ × ℂ)) (j := 0) rfl
    change HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin 1 => superPlane)
      (rankOneProduct
        (fun i : Fin m => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ)
        fun _ : Fin 1 => (0 : ℂ × ℂ)) 0
    rw [hz]
    exact hasDegree_zero_map 0
  · obtain ⟨S, inc, out, hS, h⟩ := Sanity.exists_isEnumeration_two_incoming L
    exact ⟨S, inc, out, h, hS, not_hasDegree_zero_fst_snd _⟩

/-- **Exactly one output.**  There are products with even metrics which obey the axiom and whose
product on a connected surface with two outgoing closed string boundaries, the pants with one
incoming and two outgoing circles, is odd: it sends the even state `(1, 0)` to the tensor
`(0, 1) ⊗ (1, 0)` of an odd and an even state.  Degree zero is asked of the products with exactly
one output, not of those with more. -/
theorem exists_satisfiesDegreeAxiom_odd_two_outputs (L : Type) :
    ∃ Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ × ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ × ℂ),
      SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane) Φ ∧
        ¬ HasOddMetric (fun _ => superPlane) Φ ∧
        ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 1 → Fin S.n) (out : Fin 2 → Fin S.n)
          (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
          ConnectedSpace S.W ∧
            HasDegree (fun _ : Fin 1 => superPlane) (fun _ : Fin 2 => superPlane) (Φ S h) 1 ∧
            ¬ HasDegree (fun _ : Fin 1 => superPlane) (fun _ : Fin 2 => superPlane)
              (Φ S h) 0 := by
  have key : ∀ (m n : ℕ), n ≠ 2 →
      HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin n => superPlane)
        (rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ)
          fun j : Fin n => if n = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0)) 0 := by
    intro m n hn
    have h := hasDegree_rankOneProduct (m := m)
      (fun j : Fin n => if n = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0))
      (d' := fun _ => 0) fun j => by
        rw [if_neg fun h => hn h.1]
        exact mem_superPlane_zero.2 rfl
    rwa [Finset.sum_const_zero] at h
  have he : ∀ j : Fin 2,
      (if (2 : ℕ) = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0)) ∈
        superPlane.part ((![1, 0] : Fin 2 → ZMod 2) j) := by
    intro j
    fin_cases j
    · exact mem_superPlane_one.2 (by simp)
    · exact mem_superPlane_zero.2 (by simp)
  have hs : ∑ j, (![1, 0] : Fin 2 → ZMod 2) j = 1 := by
    rw [Fin.sum_univ_two]
    rfl
  refine ⟨fun {_ n _ _} _ {_ _} _ =>
    rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ)
      fun j : Fin n => if n = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0),
    ⟨fun m a b S inc out h _ _ => key m 1 (by decide),
      fun a b S inc out h _ => ⟨0, key 2 0 (by decide)⟩⟩,
    fun ⟨_, _, _, _, _, _, hn⟩ => hn (key 2 0 (by decide)),
    OpenClosedPants.pants L ![true, false, false], (![0] : Fin 1 → Fin 3),
    (![1, 2] : Fin 2 → Fin 3), OpenClosedPants.isEnumeration_pants_reversed,
    have := Subtype.connectedSpace isConnected_pants
    ULift.up_surjective.connectedSpace continuous_uliftUp, ?_, fun h0 => ?_⟩
  · have h := hasDegree_rankOneProduct (m := 1)
      (fun j : Fin 2 => if (2 : ℕ) = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0)) he
    rwa [hs] at h
  · have h1 := HasDegree.apply_tprod h0 (d := fun _ : Fin 1 => 0)
      (x := fun _ : Fin 1 => ((1, 0) : ℂ × ℂ)) fun _ => mem_superPlane_zero.2 rfl
    rw [Finset.sum_const_zero, add_zero] at h1
    change rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ)
        (fun j : Fin 2 => if (2 : ℕ) = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0))
        (⨂ₜ[ℂ] _ : Fin 1, ((1, 0) : ℂ × ℂ)) ∈ tensorPart (fun _ : Fin 2 => superPlane) 0 at h1
    have hp : (∏ _ : Fin 1, LinearMap.fst ℂ ℂ ℂ ((1, 0) : ℂ × ℂ)) = 1 := by simp
    rw [rankOneProduct_tprod, hp, one_smul] at h1
    have h2 := tprod_mem_tensorPart (fun _ : Fin 2 => superPlane) he
    rw [hs] at h2
    have h3 : (⨂ₜ[ℂ] j : Fin 2,
        if (2 : ℕ) = 2 ∧ (j : ℕ) = 0 then ((0, 1) : ℂ × ℂ) else (1, 0)) ∈
        tensorPart (fun _ : Fin 2 => superPlane) 0 ⊓
          tensorPart (fun _ : Fin 2 => superPlane) 1 := ⟨h1, h2⟩
    rw [Sanity.tensorPart_inf, Submodule.mem_bot] at h3
    have h4 := congrArg (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap fun j : Fin 2 =>
        if (j : ℕ) = 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ)) h3
    simp [Fin.prod_univ_two] at h4

/-- **Each metric has its own degree.**  There are products which obey the axiom, whose bulk
metric is odd and whose boundary metrics are even and not zero: every product has the output
zero, the second of two closed inputs contributes its odd coordinate, and every other input
its even coordinate.  The bulk metric `x ⊗ y ↦ x.1 * y.2` has degree one and not degree zero,
and the boundary metric `x ⊗ y ↦ x.1 * y.1` of any two labels has degree zero and not degree
one. -/
theorem exists_satisfiesDegreeAxiom_odd_bulk_even_boundary (L : Type) :
    ∃ Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ × ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ × ℂ),
      SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane) @Φ ∧
        (∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n)
          (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
          Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
            ¬ HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
              (Φ S h) 0) ∧
        ∀ a b : L, ∃ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n)
          (out : Fin 0 → Fin S.n)
          (h : IsEnumeration S ![some (b, a), some (a, b)] (fun _ => none) inc out),
          Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧
            ¬ HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
              (Φ S h) 1 := by
  have hbulk : (fun i : Fin 2 =>
      if (none : Option (L × L)) = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ
      else LinearMap.fst ℂ ℂ ℂ) =
      fun i : Fin 2 => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ := by
    funext i
    fin_cases i <;> simp
  have hbdry : ∀ a b : L, (fun i : Fin 2 =>
      if (![some (b, a), some (a, b)] : Fin 2 → Option (L × L)) i = none ∧ (i : ℕ) ≠ 0 then
        LinearMap.snd ℂ ℂ ℂ
      else LinearMap.fst ℂ ℂ ℂ) = fun _ => LinearMap.fst ℂ ℂ ℂ := by
    intro a b
    funext i
    fin_cases i <;> simp
  refine ⟨fun {_ _ a _} _ {_ _} _ =>
    rankOneProduct
      (fun i => if a i = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ)
      fun _ => 0, ⟨fun m a b S inc out h _ _ => ?_, fun a b S inc out h _ => ?_⟩, ?_, fun a b => ?_⟩
  · have hz := rankOneProduct_eq_zero
      (fun i : Fin m =>
        if a i = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ)
      (fun _ : Fin 1 => (0 : ℂ × ℂ)) (j := 0) rfl
    change HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin 1 => superPlane)
      (rankOneProduct
        (fun i : Fin m =>
          if a i = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ)
        fun _ : Fin 1 => (0 : ℂ × ℂ)) 0
    rw [hz]
    exact hasDegree_zero_map 0
  · change ∃ δ, HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct (fun i : Fin 2 =>
        if a i = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ)
        fun _ : Fin 0 => (0 : ℂ × ℂ)) δ
    by_cases ha : a 1 = none
    · have he : (fun i : Fin 2 =>
          if a i = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ) =
          fun i : Fin 2 =>
            if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ := by
        funext i
        fin_cases i <;> simp [ha]
      rw [he]
      exact ⟨1, hasDegree_one_fst_snd _⟩
    · have he : (fun i : Fin 2 =>
          if a i = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ else LinearMap.fst ℂ ℂ ℂ) =
          fun _ => LinearMap.fst ℂ ℂ ℂ := by
        funext i
        fin_cases i <;> simp [ha]
      rw [he]
      have h0 := hasDegree_rankOneProduct (m := 2) (fun _ : Fin 0 => (0 : ℂ × ℂ))
        (d' := fun _ => 0) fun j => j.elim0
      rw [Finset.sum_const_zero] at h0
      exact ⟨0, h0⟩
  · obtain ⟨S, inc, out, hS, h⟩ := Sanity.exists_isEnumeration_two_incoming L
    refine ⟨S, inc, out, h, hS, fun hd => ?_⟩
    change HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct (fun i : Fin 2 =>
        if (none : Option (L × L)) = none ∧ (i : ℕ) ≠ 0 then LinearMap.snd ℂ ℂ ℂ
        else LinearMap.fst ℂ ℂ ℂ) fun _ : Fin 0 => (0 : ℂ × ℂ)) 0 at hd
    rw [hbulk] at hd
    have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hd (d₀ := 0) (d₁ := 1)
      (x₀ := (1, 0)) (x₁ := (0, 1)) (mem_superPlane_zero.2 rfl) (mem_superPlane_one.2 rfl)
      (by decide)
    simp at h
  · refine ⟨OpenClosedHalfStrip.strip a b ![true, true], (![0, 2] : Fin 2 → Fin 4),
      (Fin.elim0 : Fin 0 → Fin 4), OpenClosedHalfStrip.isEnumeration_strip_incoming a b _,
      OpenClosedHalfStrip.nonempty_homeomorph_square, fun hd => ?_⟩
    change HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct (fun i : Fin 2 =>
        if (![some (b, a), some (a, b)] : Fin 2 → Option (L × L)) i = none ∧ (i : ℕ) ≠ 0 then
          LinearMap.snd ℂ ℂ ℂ
        else LinearMap.fst ℂ ℂ ℂ) fun _ : Fin 0 => (0 : ℂ × ℂ)) 1 at hd
    rw [hbdry] at hd
    have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hd (d₀ := 0) (d₁ := 0)
      (x₀ := (1, 0)) (x₁ := (1, 0)) (mem_superPlane_zero.2 rfl) (mem_superPlane_zero.2 rfl)
      (by decide)
    simp at h

open scoped Classical in
/-- **Metrics are products of connected surfaces.**  Let every product have the output zero, and let
an input `x` contribute the number `x.1` on a connected surface, and the number `x.1 + x.2` on a
surface in several pieces.  These products obey the axiom.  Yet an annulus next to an annulus whose
two boundary circles bear a label has two incoming closed string boundaries and nothing outgoing,
and its product has no degree. -/
theorem exists_satisfiesDegreeAxiom_mixed_pieces (c : L) :
    ∃ Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ × ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ × ℂ),
      SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane) Φ ∧
        ∃ h : IsEnumeration (OpenClosedAnnulus.twoAnnuli (L := L) ![true, true, true, false]
            ![none, none, some c, some c]) (fun _ : Fin 2 => none) (fun _ : Fin 0 => none)
            (![0, 1] : Fin 2 → Fin 4) (Fin.elim0 : Fin 0 → Fin 4),
          ∀ δ, ¬ HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
            (Φ _ h) δ := by
  have hE : IsEnumeration (OpenClosedAnnulus.twoAnnuli (L := L) ![true, true, true, false]
      ![none, none, some c, some c]) (fun _ : Fin 2 => none) (fun _ : Fin 0 => none)
      (![0, 1] : Fin 2 → Fin 4) (Fin.elim0 : Fin 0 → Fin 4) := by
    refine OpenClosedAnnulus.isEnumeration_twoAnnuli _ _ _ _ (by decide) (fun j => j.elim0)
      (fun i => ?_) (fun j => j.elim0) (fun k hk hε => ?_) fun k hk hε => ?_
    · fin_cases i <;> exact ⟨rfl, rfl⟩
    · fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd hk (by simp)
      · exact absurd hk (by simp)
    · fin_cases k
      · exact absurd hε (by simp)
      · exact absurd hε (by simp)
      · exact absurd hk (by simp)
      · exact absurd hk (by simp)
  have hS : ¬ ConnectedSpace (OpenClosedAnnulus.twoAnnuli (L := L) ![true, true, true, false]
      ![none, none, some c, some c]).W := fun hc =>
    OpenClosedAnnulus.not_nonempty_homeomorph_twoAnnuli (L := L) ![true, true, true, false]
      ![none, none, some c, some c] _ ⟨Homeomorph.refl _⟩
  refine ⟨fun {_ _ _ _} S {_ _} _ =>
    rankOneProduct
      (fun _ => if ConnectedSpace S.W then LinearMap.fst ℂ ℂ ℂ
        else LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
      fun _ => 0, ⟨fun m a b S inc out h hc _ => ?_, fun a b S inc out h hc => ⟨0, ?_⟩⟩, hE,
    fun δ hδ => ?_⟩
  · simp only [rankOneProduct_eq_zero _ (fun _ : Fin 1 => (0 : ℂ × ℂ)) (j := 0) rfl]
    exact hasDegree_zero_map 0
  · have h0 := hasDegree_rankOneProduct (m := 2) (fun _ : Fin 0 => (0 : ℂ × ℂ))
      (d' := fun _ => 0) fun j => j.elim0
    simpa [hc] using h0
  · simp only [if_neg hS] at hδ
    rcases zmodTwo_eq_zero_or_one δ with h0 | h1
    · have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 1)
        (x₀ := (1, 0)) (x₁ := (0, 1)) (mem_superPlane_zero.2 rfl) (mem_superPlane_one.2 rfl)
        (by rw [h0]; decide)
      simp at h
    · have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hδ (d₀ := 0) (d₁ := 0)
        (x₀ := (1, 0)) (x₁ := (1, 0)) (mem_superPlane_zero.2 rfl) (mem_superPlane_zero.2 rfl)
        (by rw [h1]; decide)
      simp at h

open scoped Classical in
/-- **An odd metric next to a surface with one output.**  There are products which obey the axiom
and whose bulk metric `x ⊗ y ↦ x.1 * y.2` is odd.  Put next to the cylinder of the metric a cylinder
with one incoming and one outgoing circle.  The product of this surface in two pieces is the metric
times the product of the second cylinder; it has one output, and it does not have degree zero. -/
theorem exists_satisfiesDegreeAxiom_odd_metric_beside_cylinder (L : Type) :
    ∃ Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ × ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ × ℂ),
      SatisfiesDegreeAxiom (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane) Φ ∧
        ∃ (h₁ : IsEnumeration (OpenClosedAnnulus.twoCircles (L := L) ![true, true] ![none, none])
              (fun _ => none) (fun _ => none) (![0, 1] : Fin 2 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2))
          (h₂ : IsEnumeration (OpenClosedAnnulus.twoCircles (L := L) ![true, false] fun _ => none)
            (fun _ => none) (fun _ => none) (![0] : Fin 1 → Fin 2) (![1] : Fin 1 → Fin 2))
          (h : IsEnumeration (OpenClosedAnnulus.twoAnnuli (L := L) ![true, true, true, false]
              fun _ => none) (fun _ => none) (fun _ => none) (![0, 1, 2] : Fin 3 → Fin 4)
            (![3] : Fin 1 → Fin 4)),
          (∀ x : Fin 3 → ℂ × ℂ, Φ _ h (⨂ₜ[ℂ] i, x i) =
            PiTensorProduct.isEmptyEquiv (Fin 0) (Φ _ h₁ (⨂ₜ[ℂ] i, ![x 0, x 1] i)) •
              Φ _ h₂ (⨂ₜ[ℂ] _, x 2)) ∧
            ¬ HasDegree (fun _ : Fin 3 => superPlane) (fun _ : Fin 1 => superPlane)
              (Φ _ h) 0 := by
  have h : IsEnumeration (OpenClosedAnnulus.twoAnnuli (L := L) ![true, true, true, false]
      fun _ => none) (fun _ => none) (fun _ => none) (![0, 1, 2] : Fin 3 → Fin 4)
      (![3] : Fin 1 → Fin 4) := by
    refine OpenClosedAnnulus.isEnumeration_twoAnnuli _ _ _ _ (by decide)
      (Function.injective_of_subsingleton _) (fun i => ?_) (fun j => ?_) (fun k _ hε => ?_)
      fun k _ hε => ?_
    · fin_cases i <;> exact ⟨rfl, rfl⟩
    · fin_cases j
      exact ⟨rfl, rfl⟩
    · fin_cases k
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, absurd hε (by simp)]
    · fin_cases k
      exacts [absurd hε (by simp), absurd hε (by simp), absurd hε (by simp), ⟨0, rfl⟩]
  have hS : ¬ ConnectedSpace (OpenClosedAnnulus.twoAnnuli (L := L) ![true, true, true, false]
      fun _ => none).W := fun hc =>
    OpenClosedAnnulus.not_nonempty_homeomorph_twoAnnuli (L := L) ![true, true, true, false]
      (fun _ => none) _ ⟨Homeomorph.refl _⟩
  refine ⟨fun {_ n _ _} S {_ _} _ =>
    rankOneProduct
      (fun i => if n = 1 ∧ ConnectedSpace S.W ∨ (i : ℕ) ≠ 1 then LinearMap.fst ℂ ℂ ℂ
        else LinearMap.snd ℂ ℂ ℂ)
      fun _ => (1, 0), ⟨fun m a b S inc out h hc _ => ?_, fun a b S inc out h _ => ⟨1, ?_⟩⟩,
    OpenClosedAnnulus.isEnumeration_twoIncoming, isEnumeration_identityCylinder L, h,
    fun x => ?_, fun hd => ?_⟩
  · have h1 := hasDegree_rankOneProduct (m := m) (fun _ : Fin 1 => ((1, 0) : ℂ × ℂ))
      (d' := fun _ => 0) fun _ => mem_superPlane_zero.2 rfl
    simpa [hc] using h1
  · have hf : (fun i : Fin 2 => if (0 : ℕ) = 1 ∧ ConnectedSpace S.W ∨ (i : ℕ) ≠ 1 then
        LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ) =
        fun i : Fin 2 => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ := by
      funext i
      fin_cases i <;> simp
    simp only [hf]
    exact hasDegree_one_fst_snd _
  · simp only [rankOneProduct_tprod]
    simp [hS, Fin.prod_univ_two, Fin.prod_univ_three, smul_smul]
  · have h1 := hd.apply_tprod (d := ![0, 1, 0]) (x := ![(1, 0), (0, 1), (1, 0)]) fun i => by
      fin_cases i
      exacts [mem_superPlane_zero.2 rfl, mem_superPlane_one.2 rfl, mem_superPlane_zero.2 rfl]
    have h2 := subsingletonEquiv_mem_part (fun _ : Fin 1 => superPlane) h1
    rw [show ∑ i, (![0, 1, 0] : Fin 3 → ZMod 2) i + 0 = 1 by decide, mem_superPlane_one] at h2
    simp only [rankOneProduct_tprod] at h2
    simp [hS, Fin.prod_univ_three] at h2

end Examples

end OpenClosedTopologicalFieldTheory.DegreeSanity

end
