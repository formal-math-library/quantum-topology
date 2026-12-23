import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney
import Canon.Topology.VectorBundle.CanonicalQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle


open CategoryTheory Opposite Bundle TopPair
open scoped LinearAlgebra.Projectivization

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

abbrev ComplexProjectiveSpace (k : ℕ) : Type :=
  ℙ ℂ (ℂ^(k + 1))

abbrev ComplexProjectiveSpace.canonicalLineBundle (k : ℕ) : ComplexProjectiveSpace k → Type :=
  Projectivization.Tautological ℂ _

noncomputable instance ComplexProjectiveSpace.canonicalLineBundle.TotalSpace.topologicalSpace
    (k : ℕ) :
    TopologicalSpace (TotalSpace ℂ^1 (ComplexProjectiveSpace.canonicalLineBundle k)) :=
  TopologicalSpace.induced (fun p => (p.proj, p.snd.1)) inferInstance

instance FiberBundle.Prod.euclideanTopologicalSpace {B : Type} (n m : ℕ) (E E' : B → Type)
    [TopologicalSpace (TotalSpace ℂ^n E)] [TopologicalSpace (TotalSpace ℂ^m E')] :
    TopologicalSpace (TotalSpace ℂ^(n + m) (E ×ᵇ E')) :=
  TopologicalSpace.induced
    (fun p => ((⟨p.1, p.2.1⟩ : TotalSpace ℂ^n E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ^m E')))
    inferInstance

/-- The chart `ℂ¹ → S¹ × S¹` of the torus around `(1, 1)`, `z ↦ (exp 2i arctan re z,
exp 2i arctan im z)`: it carries `1`, `i` to the anticlockwise directions of the two factors. -/
noncomputable def Complex.torusChart : C(ℂ^1, Circle × Circle) :=
  ⟨fun z => (Circle.exp (2 * Real.arctan (z 0).re), Circle.exp (2 * Real.arctan (z 0).im)), by
    fun_prop⟩

/-- The chart `Complex.torusChart` takes the value `(1, 1)` only at the origin. -/
theorem Complex.torusChart_ne_one {z : ℂ^1} (hz : z ≠ 0) : Complex.torusChart z ≠ 1 := by
  intro h
  have key : ∀ t : ℝ, Circle.exp (2 * Real.arctan t) = 1 → t = 0 := fun t ht => by
    have ha := Circle.arg_exp (x := 2 * Real.arctan t)
      (by linarith [Real.neg_pi_div_two_lt_arctan t]) (by linarith [Real.arctan_lt_pi_div_two t])
    rw [ht, Circle.coe_one, Complex.arg_one] at ha
    exact Real.arctan_eq_zero_iff.1 (by linarith)
  apply hz
  ext i
  rw [Subsingleton.elim i 0]
  exact Complex.ext (key _ (congrArg Prod.fst h)) (key _ (congrArg Prod.snd h))

/-- The chart `Complex.torusChart` as a map of pairs `(ℂ¹, ℂ¹ ∖ 0) → (S¹ × S¹, S¹ × S¹ ∖ (1, 1))`. -/
noncomputable def Complex.torusChartPair :
    TopPair.ofSubset (X := TopCat.of ℂ^1) {v | v ≠ 0} ⟶
      TopPair.ofSubset (X := TopCat.of (Circle × Circle)) {p | p ≠ 1} :=
  TopPair.ofHom (TopCat.ofHom Complex.torusChart)
    (TopCat.ofHom ⟨fun z => ⟨Complex.torusChart z.1, Complex.torusChart_ne_one z.2⟩,
      (Complex.torusChart.continuous.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

namespace Bundle

/-- The class `w` of `H²(ℂ¹, ℂ¹ ∖ 0)` is the class of the complex orientation in the theory `T`:
when `w` is the restriction along `Complex.torusChart` of a class `v` of the torus relative to the
complement of a point, the absolute class of `v` is the product `pr₁*a · pr₂*a`, for any generator
`a` of `H¹(S¹)`. The sign of `a` drops out, and the two factors come in the order `re`, `im`. -/
def IsComplexOrientationClass (T : OrdinaryCohomologyWithCup.{0} ℤ)
    (w : (T.A ((2 * 1 : ℕ) : ℤ)).obj (op (TopPair.ofSubset (X := TopCat.of ℂ^1) {v | v ≠ 0}))) :
    Prop :=
  ∀ a : (incl.op ⋙ T.A 1).obj (op (TopCat.of Circle)), AddSubgroup.zmultiples a = ⊤ →
    ∀ v : (T.A ((2 * 1 : ℕ) : ℤ)).obj
        (op (TopPair.ofSubset (X := TopCat.of (Circle × Circle)) {p | p ≠ 1})),
      ((T.A _).map Complex.torusChartPair.op).hom v = w →
        ((T.A _).map (TopPair.j _).op).hom v =
          T.mul (TopCat.of (Circle × Circle))
            (show (1 : ℤ) + 1 = ((2 * 1 : ℕ) : ℤ) by norm_num)
            (((incl.op ⋙ T.A 1).map
              (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
                TopCat.of (Circle × Circle) ⟶ TopCat.of Circle).op).hom a)
            (((incl.op ⋙ T.A 1).map
              (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ :
                TopCat.of (Circle × Circle) ⟶ TopCat.of Circle).op).hom a)

/-- Chern classes `c_i(E)` of complex vector bundles in an ordinary cohomology theory with
integral coefficients, as a system: `c_n(E)` of an `n`-plane bundle is the Euler class of its
realification with the canonical complex orientation, the lower classes are those that pull back
to the classes of the canonical `(n-1)`-plane bundle over the nonzero vectors, and the higher
ones vanish. The fibre orientation classes are products of the class of the complex line, which
`IsComplexOrientationClass` fixes.

Not proved here: that the theory `T` has such a system, and that it has only one. A standard treatment proves
both from the Thom class and the Gysin sequence of singular cohomology; here the Thom classes are
part of the system, and the pullback to the nonzero vectors is not shown to be bijective.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.331.
See more: Miller, Lectures on Algebraic Topology
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.332.
See more: Robbin–Salamon, Introduction to Differential Topology; Salamon, Spin Geometry and
Seiberg-Witten Invariants, Theorem 1.28; May, A Concise Course in Algebraic Topology
Convention: a system with the defining properties, as the bijectivity from the Gysin sequence is a theorem; `ω` is positive for the real basis `1, i`; the Euler class of a Whitney sum is the product, which fixes the orientation in higher rank. -/
structure ChernClasses (T : OrdinaryCohomologyWithCup.{0} ℤ) where
  orientationClass (n : ℕ) :
    (T.A ((2 * n : ℕ) : ℤ)).obj (op (TopPair.ofSubset (X := TopCat.of ℂ^n) {v | v ≠ 0}))
  orientationClass_generates (n : ℕ) : AddSubgroup.zmultiples (orientationClass n) = ⊤
  orientationClass_one : IsComplexOrientationClass T (orientationClass 1)
  thomClass (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] :
    (T.A ((2 * n : ℕ) : ℤ)).obj (op (thomPair ℂ^n E))
  chernClass (i n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] :
    (incl.op ⋙ T.A ((2 * i : ℕ) : ℤ)).obj (op (TopCat.of B))
  thomClass_fiber_generates (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] (b : B) :
    AddSubgroup.zmultiples (((T.A _).map (fiberPairIncl ℂ^n E b).op).hom (thomClass n E)) = ⊤
  thomClass_fiber_eq (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] (b : B)
    (e : Trivialization ℂ^n (π ℂ^n E)) [e.IsLinear ℂ] (hb : b ∈ e.baseSet) :
    ((T.A _).map (fiberPairIncl ℂ^n E b).op).hom (thomClass n E) =
      ((T.A _).map (TopPair.ofHom (Y := TopPair.ofSubset (X := TopCat.of ℂ^n) {v | v ≠ 0})
        (TopCat.ofHom ⟨fun x : (fiberPair ℂ^n E b).fst => (e x.1).2,
          (e.continuousOn.comp_continuous continuous_subtype_val fun x =>
            e.mem_source.2 ((Set.mem_singleton_iff.1 x.2).symm ▸ hb)).snd⟩)
        (TopCat.ofHom ⟨fun x => ⟨(e x.1.1).2, by
            obtain ⟨a, ha⟩ := x.2
            have hx : a.1.proj ∈ e.baseSet := by
              have h : x.1.1.proj = b := x.1.2
              rw [← ha] at h
              exact (show a.1.proj = b from h) ▸ hb
            rw [← ha]
            exact (e.continuousLinearEquivAt ℂ _ hx).map_ne_zero_iff.2 a.2⟩,
          continuous_induced_rng.2 (e.continuousOn.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) fun x =>
              e.mem_source.2 ((Set.mem_singleton_iff.1 x.1.2).symm ▸ hb)).snd⟩)
        (by ext; rfl)).op).hom (orientationClass n)
  thomClass_zero {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^0 E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ^0 E] [VectorBundle ℂ ℂ^0 E] :
    ((T.A ((2 * 0 : ℕ) : ℤ)).map (j (thomPair ℂ^0 E)).op).hom (thomClass 0 E) =
      T.one (TopCat.of (TotalSpace ℂ^0 E))
  chernClass_self (n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] :
    chernClass n n E =
      ((T.A _).map (TopPair.incl.map (TopCat.ofHom
        ⟨zeroSection ℂ^n E,
          Trivialization.continuous_zeroSection ℂ⟩)).op).hom
        (((T.A _).map (TopPair.j (thomPair ℂ^n E)).op).hom (thomClass n E))
  chernClass_of_lt (i n : ℕ) (h : n < i) {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] :
    chernClass i n E = 0
  comap_chernClass (i n : ℕ) (h : i ≤ n) {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^(n + 1) E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^(n + 1) E] [VectorBundle ℂ ℂ^(n + 1) E]
    [TopologicalSpace (TotalSpace ℂ^n (canonicalQuotient.Fiber ℂ^(n + 1) E))]
    [FiberBundle ℂ^n (canonicalQuotient.Fiber ℂ^(n + 1) E)]
    [VectorBundle ℂ ℂ^n (canonicalQuotient.Fiber ℂ^(n + 1) E)]
    (hq : Topology.IsQuotientMap fun p : TotalSpace ℂ^(n + 1)
        ((fun v : nonzeroVectors ℂ^(n + 1) E => v.1.proj) *ᵖ E) =>
      (⟨p.proj, canonicalQuotient.mkQ p.proj p.snd⟩ :
        TotalSpace ℂ^n (canonicalQuotient.Fiber ℂ^(n + 1) E))) :
    ((incl.op ⋙ T.A ((2 * i : ℕ) : ℤ)).map (TopCat.ofHom
        ⟨fun v : nonzeroVectors ℂ^(n + 1) E => v.1.proj,
          (FiberBundle.continuous_proj ℂ^(n + 1) E).comp continuous_subtype_val⟩).op).hom
        (chernClass i (n + 1) E) =
      chernClass i n (canonicalQuotient.Fiber ℂ^(n + 1) E)
  chernClass_self_prod (n m : ℕ) {B : Type} [TopologicalSpace B] (E E' : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [TopologicalSpace (TotalSpace ℂ^m E')]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle ℂ^m E'] [VectorBundle ℂ ℂ^m E']
    [FiberBundle ℂ^(n + m) (E ×ᵇ E')] [VectorBundle ℂ ℂ^(n + m) (E ×ᵇ E')] :
    chernClass (n + m) (n + m) (E ×ᵇ E') =
      T.mul (TopCat.of B) (by omega) (chernClass n n E) (chernClass m m E')

end Bundle
