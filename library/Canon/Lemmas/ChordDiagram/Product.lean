/-
Values and algebraic identities of the connected sum of chord diagrams.
-/
import Canon.ChordDiagram.Product

/-!
# The connected sum of chord diagrams: values and identities

* `ChordDiagram.Space.connectedSum_of_mk`: the connected sum of the classes of two diagrams is the
  class of the spliced Gauss codes, whichever Gauss codes of the diagrams are taken; in
  particular it does not depend on where the circles are cut.
* The diagram without chords is a unit, the connected sum is associative, commutative for
  diagrams on one circle, connected sums along two circles commute, and orders add.
* The same for the spaces of unframed chord diagrams, through the projection
  `ChordDiagram.Space.toReduced`.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} {R : Type*} [CommRing R]

/-- Two linear maps on the space of chord diagrams that agree on the classes of the diagrams are
equal. -/
theorem Space.hom_ext {N : Type*} [AddCommGroup N] [Module R N] {φ ψ : Space R k →ₗ[R] N}
    (h : ∀ D : OnCircles k, φ (Space.of R D) = ψ (Space.of R D)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Space.mkQ_surjective R x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single D r =>
    have h1 : Space.mkQ R k (single D r) = r • Space.of R D := by
      rw [Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h D]

/-- Two linear maps on the space of unframed chord diagrams that agree on the classes of the
diagrams are equal. -/
theorem ReducedSpace.hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {φ ψ : ReducedSpace R k →ₗ[R] N}
    (h : ∀ D : OnCircles k, φ (ReducedSpace.of R D) = ψ (ReducedSpace.of R D)) : φ = ψ := by
  have h1 : φ.comp (Space.toReduced R k) = ψ.comp (Space.toReduced R k) :=
    Space.hom_ext fun D => h D
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Space.toReduced_surjective R x
  exact LinearMap.congr_fun h1 y

/-- The connected sum of the classes of two chord diagrams is the class of the spliced Gauss
codes, for any Gauss codes of the two diagrams. -/
theorem Space.connectedSum_of_mk (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    Space.connectedSum i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.ofWords R (sumWords i u w) :=
  Space.liftQ₂OrZero_splice_of_mk R injective_two_mul_add_one injective_two_mul
    two_mul_add_one_ne_two_mul i _ (fun _ _ => rfl) hu hw

/-- The connected sum of the classes of two unframed chord diagrams is the class of the spliced
Gauss codes, for any Gauss codes of the two diagrams. -/
theorem ReducedSpace.connectedSum_of_mk (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    ReducedSpace.connectedSum i (ReducedSpace.of R (OnCircles.mk u hu))
        (ReducedSpace.of R (OnCircles.mk w hw))
      = ReducedSpace.ofWords R (sumWords i u w) :=
  ReducedSpace.liftQ₂OrZero_splice_of_mk R injective_two_mul_add_one injective_two_mul
    two_mul_add_one_ne_two_mul i _ (fun _ _ => rfl) hu hw

/-- The spliced code of two Gauss codes is a Gauss code. -/
theorem IsCode.sumWords (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ} (hu : IsCode u)
    (hw : IsCode w) : IsCode (sumWords i u w) :=
  IsCode.spliceWords injective_two_mul_add_one injective_two_mul two_mul_add_one_ne_two_mul i
    hu hw

/-- The connected sum of the classes of two chord diagrams is the class of a chord diagram: the
one with the spliced Gauss code. -/
theorem Space.connectedSum_of_mk_eq_of (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) :
    Space.connectedSum i (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.of R (OnCircles.mk (sumWords i u w) (hu.sumWords i hw)) := by
  rw [Space.connectedSum_of_mk, Space.ofWords_of_isCode]

/-- The projection onto unframed chord diagrams respects connected sums. -/
theorem Space.toReduced_connectedSum (i : Fin k) (a : Space R 1) (x : Space R k) :
    Space.toReduced R k (Space.connectedSum i a x)
      = ReducedSpace.connectedSum i (Space.toReduced R 1 a) (Space.toReduced R k x) := by
  have h1 : ∀ A : OnCircles 1, (Space.toReduced R k).comp (Space.connectedSum i (Space.of R A))
      = (ReducedSpace.connectedSum i (ReducedSpace.of R A)).comp (Space.toReduced R k) := by
    intro A
    refine Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.connectedSum_of_mk,
      Space.toReduced_ofWords, Space.toReduced_of, ReducedSpace.connectedSum_of_mk]
  have h2 : ((Space.toReduced R k).comp ((Space.connectedSum i).flip x))
      = ((ReducedSpace.connectedSum i).flip (Space.toReduced R k x)).comp
          (Space.toReduced R 1) :=
    Space.hom_ext fun A => LinearMap.congr_fun (h1 A) x
  exact LinearMap.congr_fun h2 a

/-- The class of the diagram without chords is a unit for the connected sum. -/
theorem Space.connectedSum_of_empty (i : Fin k) (x : Space R k) :
    Space.connectedSum i (Space.of R (OnCircles.mk (fun _ => []) isCode_empty)) x = x := by
  have h : Space.connectedSum i (Space.of R (OnCircles.mk (fun _ => []) isCode_empty))
      = (LinearMap.id : Space R k →ₗ[R] Space R k) := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [Space.connectedSum_of_mk, LinearMap.id_apply]
    unfold sumWords
    rw [Space.ofWords_spliceWords_nil R _ injective_two_mul, Space.ofWords_of_isCode]
  rw [h, LinearMap.id_apply]

/-- The connected sum is associative: joining `a` to `b` and the result to `x` along the `i`-th
circle is joining `b` to `x` and then `a` to the result. -/
theorem Space.connectedSum_assoc (i : Fin k) (a b : Space R 1) (x : Space R k) :
    Space.connectedSum i (Space.connectedSum 0 a b) x
      = Space.connectedSum i a (Space.connectedSum i b x) := by
  have h3 : ∀ (A B : OnCircles 1) (x : Space R k),
      Space.connectedSum i (Space.connectedSum 0 (Space.of R A) (Space.of R B)) x
        = Space.connectedSum i (Space.of R A) (Space.connectedSum i (Space.of R B) x) := by
    intro A B x
    have h : Space.connectedSum i (Space.connectedSum 0 (Space.of R A) (Space.of R B))
        = (Space.connectedSum i (Space.of R A)).comp (Space.connectedSum i (Space.of R B)) := by
      refine Space.hom_ext fun D => ?_
      obtain ⟨u, hu, rfl⟩ := A.exists_mk
      obtain ⟨v, hv, rfl⟩ := B.exists_mk
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      rw [LinearMap.comp_apply, Space.connectedSum_of_mk_eq_of, Space.connectedSum_of_mk,
        Space.connectedSum_of_mk_eq_of, Space.connectedSum_of_mk]
      exact Space.ofWords_spliceWords_assoc R injective_two_mul_add_one injective_two_mul
        two_mul_add_one_ne_two_mul i u v w
    exact LinearMap.congr_fun h x
  have h2 : ∀ (A : OnCircles 1) (b : Space R 1) (x : Space R k),
      Space.connectedSum i (Space.connectedSum 0 (Space.of R A) b) x
        = Space.connectedSum i (Space.of R A) (Space.connectedSum i b x) := by
    intro A b x
    have h : ((Space.connectedSum i).flip x).comp (Space.connectedSum 0 (Space.of R A))
        = (Space.connectedSum i (Space.of R A)).comp ((Space.connectedSum i).flip x) :=
      Space.hom_ext fun B => h3 A B x
    exact LinearMap.congr_fun h b
  have h1 : ((Space.connectedSum i).flip x).comp ((Space.connectedSum 0).flip b)
      = (Space.connectedSum i).flip (Space.connectedSum i b x) :=
    Space.hom_ext fun A => h2 A b x
  exact LinearMap.congr_fun h1 a

/-- The connected sum of chord diagrams on one circle is commutative. -/
theorem Space.connectedSum_comm (a b : Space R 1) :
    Space.connectedSum 0 a b = Space.connectedSum 0 b a := by
  have h2 : ∀ (A : OnCircles 1) (b : Space R 1),
      Space.connectedSum 0 (Space.of R A) b = Space.connectedSum 0 b (Space.of R A) := by
    intro A b
    have h : Space.connectedSum 0 (Space.of R A)
        = (Space.connectedSum 0).flip (Space.of R A) := by
      refine Space.hom_ext fun B => ?_
      obtain ⟨u, hu, rfl⟩ := A.exists_mk
      obtain ⟨v, hv, rfl⟩ := B.exists_mk
      rw [LinearMap.flip_apply, Space.connectedSum_of_mk, Space.connectedSum_of_mk]
      exact Space.ofWords_spliceWords_comm R injective_two_mul_add_one injective_two_mul
        two_mul_add_one_ne_two_mul u v
    exact LinearMap.congr_fun h b
  have h1 : (Space.connectedSum 0).flip b = Space.connectedSum 0 b :=
    Space.hom_ext fun A => h2 A b
  exact LinearMap.congr_fun h1 a

/-- Connected sums along two different circles commute. -/
theorem Space.connectedSum_connectedSum_of_ne {i j : Fin k} (hij : i ≠ j) (a b : Space R 1)
    (x : Space R k) :
    Space.connectedSum i a (Space.connectedSum j b x)
      = Space.connectedSum j b (Space.connectedSum i a x) := by
  have h3 : ∀ (A B : OnCircles 1) (x : Space R k),
      Space.connectedSum i (Space.of R A) (Space.connectedSum j (Space.of R B) x)
        = Space.connectedSum j (Space.of R B) (Space.connectedSum i (Space.of R A) x) := by
    intro A B x
    have h : (Space.connectedSum i (Space.of R A)).comp (Space.connectedSum j (Space.of R B))
        = (Space.connectedSum j (Space.of R B)).comp (Space.connectedSum i (Space.of R A)) := by
      refine Space.hom_ext fun D => ?_
      obtain ⟨u, hu, rfl⟩ := A.exists_mk
      obtain ⟨v, hv, rfl⟩ := B.exists_mk
      obtain ⟨w, hw, rfl⟩ := D.exists_mk
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.connectedSum_of_mk_eq_of,
        Space.connectedSum_of_mk, Space.connectedSum_of_mk_eq_of, Space.connectedSum_of_mk]
      exact Space.ofWords_spliceWords_spliceWords_of_ne R injective_two_mul_add_one
        injective_two_mul two_mul_add_one_ne_two_mul hij u v w
    exact LinearMap.congr_fun h x
  have h2 : ∀ (A : OnCircles 1) (b : Space R 1) (x : Space R k),
      Space.connectedSum i (Space.of R A) (Space.connectedSum j b x)
        = Space.connectedSum j b (Space.connectedSum i (Space.of R A) x) := by
    intro A b x
    have h : (Space.connectedSum i (Space.of R A)).comp ((Space.connectedSum j).flip x)
        = (Space.connectedSum j).flip (Space.connectedSum i (Space.of R A) x) :=
      Space.hom_ext fun B => h3 A B x
    exact LinearMap.congr_fun h b
  have h1 : (Space.connectedSum i).flip (Space.connectedSum j b x)
      = (Space.connectedSum j b).comp ((Space.connectedSum i).flip x) :=
    Space.hom_ext fun A => h2 A b x
  exact LinearMap.congr_fun h1 a

/-- Connected sums along any two circles commute. -/
theorem Space.connectedSum_connectedSum_comm (i j : Fin k) (a b : Space R 1) (x : Space R k) :
    Space.connectedSum i a (Space.connectedSum j b x)
      = Space.connectedSum j b (Space.connectedSum i a x) := by
  by_cases hij : i = j
  · subst hij
    rw [← Space.connectedSum_assoc, ← Space.connectedSum_assoc, Space.connectedSum_comm]
  · exact Space.connectedSum_connectedSum_of_ne hij a b x

/-- Degrees add under the connected sum. -/
theorem Space.connectedSum_mem_degree (i : Fin k) {p q : ℕ} {a : Space R 1} {x : Space R k}
    (ha : a ∈ Space.degree R 1 p) (hx : x ∈ Space.degree R k q) :
    Space.connectedSum i a x ∈ Space.degree R k (p + q) := by
  have h1 : ∀ A : OnCircles 1, A.order = p → Space.degree R k q
      ≤ (Space.degree R k (p + q)).comap (Space.connectedSum i (Space.of R A)) := by
    intro A hA
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    show Space.connectedSum i (Space.of R A) (Space.of R D) ∈ Space.degree R k (p + q)
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hD' : (OnCircles.mk w hw).order = q := hD
    rw [Space.connectedSum_of_mk_eq_of, ← hA, ← hD',
      ← OnCircles.order_mk_spliceWords i hu hw (hu.sumWords i hw)]
    exact Space.of_mem_degree R _
  have h2 : Space.degree R 1 p
      ≤ (Space.degree R k (p + q)).comap ((Space.connectedSum i).flip x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    exact h1 A hA hx
  exact h2 ha

/-- The diagram without chords has order zero. -/
theorem OnCircles.order_mk_empty :
    (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty).order = 0 := by
  rw [OnCircles.order_mk]
  simp

/-- The class of the diagram without chords has degree zero. -/
theorem Space.of_empty_mem_degree :
    Space.of R (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
      ∈ Space.degree R k 0 := by
  have h := Space.of_mem_degree R (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
  rwa [OnCircles.order_mk_empty] at h

/-- The homogeneous parts of the space of unframed chord diagrams are the images of those of the
space of chord diagrams. -/
theorem ReducedSpace.degree_eq_map (k n : ℕ) :
    ReducedSpace.degree R k n = (Space.degree R k n).map (Space.toReduced R k) := by
  unfold ReducedSpace.degree Space.degree
  rw [Submodule.map_span, Set.image_image]
  rfl

/-- The class of the diagram without chords has degree zero. -/
theorem ReducedSpace.of_empty_mem_degree :
    ReducedSpace.of R (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
      ∈ ReducedSpace.degree R k 0 := by
  have h := ReducedSpace.of_mem_degree R
    (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
  rwa [OnCircles.order_mk_empty] at h

/-- The class of the diagram without chords is a unit for the connected sum of unframed chord
diagrams. -/
theorem ReducedSpace.connectedSum_of_empty (i : Fin k) (x : ReducedSpace R k) :
    ReducedSpace.connectedSum i (ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty)) x
      = x := by
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  rw [← Space.toReduced_of, ← Space.toReduced_connectedSum, Space.connectedSum_of_empty]

/-- The connected sum of unframed chord diagrams is associative. -/
theorem ReducedSpace.connectedSum_assoc (i : Fin k) (a b : ReducedSpace R 1)
    (x : ReducedSpace R k) :
    ReducedSpace.connectedSum i (ReducedSpace.connectedSum 0 a b) x
      = ReducedSpace.connectedSum i a (ReducedSpace.connectedSum i b x) := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  rw [← Space.toReduced_connectedSum, ← Space.toReduced_connectedSum,
    ← Space.toReduced_connectedSum, ← Space.toReduced_connectedSum, Space.connectedSum_assoc]

/-- The connected sum of unframed chord diagrams on one circle is commutative. -/
theorem ReducedSpace.connectedSum_comm (a b : ReducedSpace R 1) :
    ReducedSpace.connectedSum 0 a b = ReducedSpace.connectedSum 0 b a := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
  rw [← Space.toReduced_connectedSum, ← Space.toReduced_connectedSum, Space.connectedSum_comm]

/-- Connected sums of unframed chord diagrams along any two circles commute. -/
theorem ReducedSpace.connectedSum_connectedSum_comm (i j : Fin k) (a b : ReducedSpace R 1)
    (x : ReducedSpace R k) :
    ReducedSpace.connectedSum i a (ReducedSpace.connectedSum j b x)
      = ReducedSpace.connectedSum j b (ReducedSpace.connectedSum i a x) := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective R a
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective R b
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  rw [← Space.toReduced_connectedSum, ← Space.toReduced_connectedSum,
    ← Space.toReduced_connectedSum, ← Space.toReduced_connectedSum,
    Space.connectedSum_connectedSum_comm]

/-- Degrees add under the connected sum of unframed chord diagrams. -/
theorem ReducedSpace.connectedSum_mem_degree (i : Fin k) {p q : ℕ} {a : ReducedSpace R 1}
    {x : ReducedSpace R k} (ha : a ∈ ReducedSpace.degree R 1 p)
    (hx : x ∈ ReducedSpace.degree R k q) :
    ReducedSpace.connectedSum i a x ∈ ReducedSpace.degree R k (p + q) := by
  rw [ReducedSpace.degree_eq_map] at ha hx ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨x, hx, rfl⟩ := hx
  rw [← Space.toReduced_connectedSum]
  exact Submodule.mem_map_of_mem (Space.connectedSum_mem_degree i ha hx)

end ChordDiagram

end
