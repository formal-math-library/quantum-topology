import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Surgery along closed braids: the 3-sphere, and necessary conditions

The empty word on no strands closes to the empty link, and surgery along it gives the 3-sphere
with its standard orientation.  A manifold obtained by surgery along a closed braid is not
empty, compact, connected and of dimension 3, and surgery presentations pass to oriented
manifolds related by an orientation-preserving diffeomorphism.

The second part treats the first words with crossings.  The closed braid of one crossing of two
strands is isotopic to the round unknot (a stabilisation of the empty word on one strand), so
the unknot with the framing `1` or `-1` is the framed closure of `σ₀` or `σ₀⁻¹`
(`Braid.isFramedClosure_pos_kink`, `Braid.isFramedClosure_neg_kink`), and surgery along these
words gives the 3-sphere (`Braid.isClosureSurgery_pos_kink_sphere`,
`Braid.isClosureSurgery_neg_kink_sphere`); the left trefoil with the framing `-3` is the framed
closure of `σ₀⁻³`, and with any framing it is not a framed closure of the empty word on one
strand.  Surgery along the empty word on one strand gives `S¹ × S²`
(`Braid.isClosureSurgery_nil_circle_prod_sphere`), which is not obtained along the empty word on
no strands.  Two framed closures of a word with the same naming of the components are isotopic
and have the same framings (`Braid.IsFramedClosure.isotopic`), and the names of the components of a
framed closure are a bijection onto the cycles of the word (`Braid.IsFramedClosure.bijective`).
-/

open scoped Manifold ContDiff

namespace Braid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-! ### Words with crossings -/

section Kinks

open Metric ReshetikhinTuraev

/-- The closed braid of a single crossing of two strands, of either sign, is isotopic to the round
unknot: the word is a stabilisation of the empty word on one strand. -/
theorem exists_isClosedBraidFrom_kink (b : Bool) :
    ∃ (f : Fin 1 → Fin 2)
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom ([(0, b)] : List (Fin (2 - 1) × Bool)) f L₀ ∧ Knot.unknot.IsotopicB L₀ := by
  obtain ⟨L', ⟨f, hf⟩, hiso⟩ :=
    ClosedBraid.isClosedBraid_nil_unknot.exists_isotopic_stabilised (n := 1) ⟨0, by norm_num⟩
      rfl b
  exact ⟨f, L', hf, hiso⟩

/-- The closure of a single crossing of two strands has one component. -/
theorem component_kink_eq (b : Bool) (a a' : Fin 2) :
    Component.mk ([(0, b)] : List (Fin (2 - 1) × Bool)) a = Component.mk [(0, b)] a' := by
  revert b a a'
  decide

/-- The linking matrix of the closure of a single crossing of two strands is the sign of the
crossing. -/
theorem linkingMatrix_kink (b : Bool) (c : Component ([(0, b)] : List (Fin (2 - 1) × Bool))) :
    linkingMatrix ([(0, b)] : List (Fin (2 - 1) × Bool)) c c = if b then 1 else -1 := by
  revert b
  decide

/-- The round unknot with the framing `1` is the framed closure of the word `σ₀` on two strands:
one positive crossing of the component with itself. -/
theorem isFramedClosure_pos_kink :
    IsFramedClosure ([(0, true)] : List (Fin (2 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [(0, true)] 0) := by
  obtain ⟨f, L₀, hf, hiso⟩ := exists_isClosedBraidFrom_kink true
  exact ⟨f, L₀, hf, Knot.Link.isotopic_toSphere_iff.2 hiso, fun c => component_kink_eq _ _ _,
    fun c => (linkingMatrix_kink true _).symm⟩

/-- The round unknot with the framing `-1` is the framed closure of the word `σ₀⁻¹` on two
strands: one negative crossing of the component with itself. -/
theorem isFramedClosure_neg_kink :
    IsFramedClosure ([(0, false)] : List (Fin (2 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [(0, false)] 0) := by
  obtain ⟨f, L₀, hf, hiso⟩ := exists_isClosedBraidFrom_kink false
  exact ⟨f, L₀, hf, Knot.Link.isotopic_toSphere_iff.2 hiso, fun c => component_kink_eq _ _ _,
    fun c => (linkingMatrix_kink false _).symm⟩

/-- The left trefoil with the framing `-3` is the framed closure of the word `σ₀⁻³` on two
strands: the blackboard framing of the diagram with three negative crossings. -/
theorem isFramedClosure_inv_cube_leftTrefoil :
    IsFramedClosure ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))
      (⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [(0, false), (0, false), (0, false)] 0) := by
  obtain ⟨L₀, ⟨f, hf⟩, hiso⟩ := ClosedBraid.exists_isClosedBraid_isotopic_leftTrefoil
  refine ⟨f, L₀, hf, Knot.Link.isotopic_toSphere_iff.2 hiso.symm, fun c => ?_, fun c => ?_⟩
  · show Component.mk _ 0 = Component.mk _ (f c)
    generalize f c = a
    revert a
    decide
  · show (-3 : ℤ) = linkingMatrix _ (Component.mk _ 0) (Component.mk _ 0)
    decide

/-- The left trefoil, with any framing, is not a framed closure of the empty word on one strand,
whose closure is the unknot: the link type matters. -/
theorem not_isFramedClosure_nil_leftTrefoil (k : Fin 1 → ℤ)
    (e : Fin 1 → Component ([] : List (Fin (1 - 1) × Bool))) :
    ¬ IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.leftTrefoil.toSphere, k⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e := by
  rintro ⟨f, L₀, hf, hiso, -, -⟩
  obtain ⟨g, hg⟩ := ClosedBraid.isClosedBraid_nil_unknot
  have hfg : f = g := funext fun c => Subsingleton.elim _ _
  subst hfg
  have h1 : L₀ = Knot.unknot := Knot.Link.ext fun c t => (hf.2 c t).trans (hg.2 c t).symm
  subst h1
  exact Knot.not_isotopic_leftTrefoil_unknot (Knot.Link.isotopic_toSphere_iff.1 hiso)

/-- **The framed closure of a word is unique**: two framed closures of a word, with the same
naming of the components, are isotopic as links with numbered oriented components, and have the
same framings.  The base slots of the components and the representative of the isotopy class do
not matter. -/
theorem IsFramedClosure.isotopic {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : IsFramedClosure w L e) (h' : IsFramedClosure w L' e) :
    L.toLink.IsotopicB L'.toLink ∧ L.framing = L'.framing := by
  obtain ⟨f, L₀, ⟨hf, hL₀⟩, hiso, he, hfr⟩ := h
  obtain ⟨f', L₀', ⟨hf', hL₀'⟩, hiso', he', hfr'⟩ := h'
  refine ⟨?_, funext fun c => (hfr c).trans (hfr' c).symm⟩
  have hsc : ∀ c, (strandPerm w).SameCycle (f c) (f' c) := fun c =>
    (Component.mk_eq_mk_iff w _ _).1 ((he c).symm.trans (he' c))
  have key : L₀.IsotopicB L₀' := by
    choose j hj using hsc
    refine Knot.Link.isotopic_shift
      (fun c => j c * (2 * Real.pi) / Function.minimalPeriod (strandPerm w) (f c)) fun c t => ?_
    have hd : (0 : ℝ) < Function.minimalPeriod (strandPerm w) (f c) := by
      exact_mod_cast ClosedBraid.minimalPeriod_pos (strandPerm w) (f c)
    have hper : Function.minimalPeriod (strandPerm w) (f' c) =
        Function.minimalPeriod (strandPerm w) (f c) :=
      (ClosedBraid.minimalPeriod_eq_of_sameCycle ⟨j c, hj c⟩).symm
    have harg : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) *
        (t + j c * (2 * Real.pi) / Function.minimalPeriod (strandPerm w) (f c)) =
        Function.minimalPeriod (strandPerm w) (f c) * t + j c * (2 * Real.pi) := by
      field_simp
    rw [hL₀', hL₀, hper, harg,
      ClosedBraid.apply_add_int_mul_two_pi _ _ (ClosedBraid.strandPos_add_two_pi w), hj c,
      ClosedBraid.cyl_add_int_mul_two_pi]
  exact hiso.trans ((Knot.Link.isotopic_toSphere_iff.2 key).trans hiso'.symm)

/-- The 3-sphere with its standard orientation is obtained by surgery along the closure of the
word `σ₀` on two strands: the unknot with the framing `1`. -/
theorem isClosureSurgery_pos_kink_sphere :
    IsClosureSurgery ([(0, true)] : List (Fin (2 - 1) × Bool))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  ⟨1, _, _, isFramedClosure_pos_kink, by
    rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    exact Kirby.isSurgery_greatCircle_one⟩

/-- The 3-sphere with its standard orientation is obtained by surgery along the closure of the
word `σ₀⁻¹` on two strands: the unknot with the framing `-1`. -/
theorem isClosureSurgery_neg_kink_sphere :
    IsClosureSurgery ([(0, false)] : List (Fin (2 - 1) × Bool))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  ⟨1, _, _, isFramedClosure_neg_kink, by
    rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
    exact Kirby.isSurgery_greatCircle_neg_one⟩

/-- The product `S¹ × S²`, with any orientation, is obtained by surgery along the closure of the
empty word on one strand: the unknot with the framing `0`. -/
theorem isClosureSurgery_nil_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsClosureSurgery ([] : List (Fin (1 - 1) × Bool))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o := by
  have hcl : IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [] 0) := by
    obtain ⟨f, hf⟩ := ClosedBraid.isClosedBraid_nil_unknot
    refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
      fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
    rw [linkingMatrix_nil]
    rfl
  refine ⟨1, _, _, hcl, ?_⟩
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact Kirby.isSurgery_greatCircle_zero o

/-- The product `S¹ × S²`, which is obtained along the closure of the empty word on one strand,
is not obtained along the closure of the empty word on no strands, which gives the 3-sphere: the
result of the surgery depends on the word. -/
theorem not_isClosureSurgery_nil_zero_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsClosureSurgery ([] : List (Fin (0 - 1) × Bool))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o := by
  rintro ⟨m, L, e, ⟨f, -⟩, hs⟩
  obtain rfl : m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact h
    · exact (f ⟨0, h⟩).elim0
  obtain ⟨-, T, -, φ, -⟩ := hs
  obtain ⟨h0, -⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero (Kirby.attachingMap T)
  obtain ⟨-, T', hT', φ', -⟩ := Kirby.isSurgery_greatCircle_zero o
  exact (Kirby.isEmpty_homeomorph_sphere_boundary_of_sphereLinkingNumber_eq_zero T'
    (hT' 0)).false ((h0.trans φ.symm).trans φ')

end Kinks

end Braid
