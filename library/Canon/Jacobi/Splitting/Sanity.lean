import Canon.Jacobi.Splitting
import Canon.Lemmas.Jacobi.SplitCopiesBeside
import Canon.Lemmas.Jacobi.CompletedTerm
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.StrandChords
import Mathlib.Data.Complex.Basic

/-!
# Tests of the splitting map

The splitting map `p` is computed degree by degree. If the term of degree `d` of an element `x`
of the completed space of diagrams on two copies of a skeleton is the class of two diagrams `D`
and `E` placed side by side, `D` on the first copy and `E` on the second, the term of degree `d`
of `p(x)` is `[D] ⊗ [E]`; more generally `p` undoes the map that places two elements side by
side. If that term is the class of a diagram whose graph joins a leg on the first copy to a leg
on the second copy, the term of `p(x)` is zero. The term of degree `d` of `p(x)` is a sum of
tensors `a ⊗ b` with `deg a + deg b = d`.

Over the complex numbers, for one circle: the strut on the first copy goes to `strut ⊗ ∅`, which
is not zero and is not `∅ ⊗ strut`; the strut on the second copy goes to `∅ ⊗ strut`; two
struts, one on each copy, go to `strut ⊗ strut`, in degree two; the chord that joins the two
copies goes to zero. The splitting map is onto the completed tensor square, and the tensor
`∅ ⊗ ∅` is not in the part of total degree one of the tensor square.
-/

namespace Jacobi

namespace SplittingSanity

open TensorProduct TangleDiagram

section General

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- Property. The splitting map is computed degree by degree: the term of degree `d` of `p(x)`
depends only on the term of degree `d` of `x`. -/
theorem splitting_apply_congr
    (x y : GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ))) (d : ℕ)
    (h : (x : ℕ → TangleSpace k (Sum.elim κ κ)) d = (y : ℕ → TangleSpace k (Sum.elim κ κ)) d) :
    (splitting k κ hκ x : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d =
      (splitting k κ hκ y : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d :=
  congrArg (TangleSpace.splitCopies k κ hκ) h

/-- Value. If the term of degree `d` of `x` is the class of two diagrams placed side by side,
`D` on the first copy and `E` on the second, the term of degree `d` of `p(x)` is `[D] ⊗ [E]`. -/
theorem splitting_apply_of_beside
    (x : GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ))) (d : ℕ)
    (D E : TangleDiagram S)
    (h : (x : ℕ → TangleSpace k (Sum.elim κ κ)) d = TangleSpace.of k _ (D.beside E)) :
    (splitting k κ hκ x : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d =
      TangleSpace.of k κ D ⊗ₜ[k] TangleSpace.of k κ E := by
  change TangleSpace.splitCopies k κ hκ ((x : ℕ → TangleSpace k (Sum.elim κ κ)) d) = _
  rw [h, TangleSpace.splitCopies_of, splitClass_beside]

/-- Value. The same for a diagram on the two copies that is identified with two diagrams placed
side by side: the value does not depend on the way in which the diagram is drawn. -/
theorem splitting_apply_of_iso_beside
    (x : GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ))) (d : ℕ)
    (D : TangleDiagram (S ⊕ S)) (D₁ D₂ : TangleDiagram S)
    (hD : Iso (Sum.elim κ κ) D (D₁.beside D₂))
    (h : (x : ℕ → TangleSpace k (Sum.elim κ κ)) d = TangleSpace.of k _ D) :
    (splitting k κ hκ x : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d =
      TangleSpace.of k κ D₁ ⊗ₜ[k] TangleSpace.of k κ D₂ :=
  splitting_apply_of_beside k κ hκ x d D₁ D₂ (h.trans (TangleSpace.of_iso hD).symm)

/-- Value. If the term of degree `d` of `x` is the class of a diagram whose graph joins a leg on
the first copy to a leg on the second copy, the term of degree `d` of `p(x)` is zero. -/
theorem splitting_apply_of_linked
    (x : GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ))) (d : ℕ)
    (D : TangleDiagram (S ⊕ S)) {l l' : D.L} {s s' : S} (hl : l ∈ D.legs (Sum.inl s))
    (hl' : l' ∈ D.legs (Sum.inr s')) (hll' : D.graph.Linked (Sum.inr l) (Sum.inr l'))
    (h : (x : ℕ → TangleSpace k (Sum.elim κ κ)) d = TangleSpace.of k _ D) :
    (splitting k κ hκ x : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d = 0 := by
  classical
  change TangleSpace.splitCopies k κ hκ ((x : ℕ → TangleSpace k (Sum.elim κ κ)) d) = _
  rw [h, TangleSpace.splitCopies_of]
  exact if_pos ⟨l, l', s, s', hl, hl', hll'⟩

/-- Value. The splitting map undoes the placing side by side: if the term of degree `d` of `x`
is `a` on the first copy beside `b` on the second, the term of degree `d` of `p(x)` is
`a ⊗ b`. -/
theorem splitting_apply_beside
    (x : GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ))) (d : ℕ)
    (a b : TangleSpace k κ)
    (h : (x : ℕ → TangleSpace k (Sum.elim κ κ)) d = TangleSpace.beside k κ κ hκ hκ a b) :
    (splitting k κ hκ x : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d = a ⊗ₜ[k] b := by
  change TangleSpace.splitCopies k κ hκ ((x : ℕ → TangleSpace k (Sum.elim κ κ)) d) = _
  rw [h, TangleSpace.splitCopies_beside]

/-- Property. The splitting map keeps the degree: the term of degree `d` of `p(x)` is a sum of
tensors `a ⊗ b` with `a` of degree `i`, `b` of degree `j` and `i + j = d`. -/
theorem splitting_apply_mem_span
    (x : GradedCompletion.space (TangleSpace.degreePart k (Sum.elim κ κ))) (d : ℕ) :
    (splitting k κ hκ x : ℕ → TangleSpace k κ ⊗[k] TangleSpace k κ) d ∈ Submodule.span k
      {t | ∃ (i j : ℕ) (a b : TangleSpace k κ), i + j = d ∧ a ∈ TangleSpace.degreePart k κ i ∧
        b ∈ TangleSpace.degreePart k κ j ∧ a ⊗ₜ[k] b = t} := by
  have h : TangleSpace.tensorDegreePart k κ d ≤ Submodule.span k
      {t | ∃ (i j : ℕ) (a b : TangleSpace k κ), i + j = d ∧ a ∈ TangleSpace.degreePart k κ i ∧
        b ∈ TangleSpace.degreePart k κ j ∧ a ⊗ₜ[k] b = t} := by
    refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b hb => Submodule.subset_span ?_
    exact ⟨p.1, p.2, a, b, Finset.mem_antidiagonal.mp hp, ha, hb, rfl⟩
  exact h ((splitting k κ hκ x).2 d)

/-- Property. A tensor `a ⊗ b` with `a` of degree `i` and `b` of degree `j` is a term of degree
`i + j` of the completed tensor square: the values of the splitting map are all the formal sums
of such tensors. -/
theorem tmul_mem_tensorDegreePart {i j : ℕ} {a b : TangleSpace k κ}
    (ha : a ∈ TangleSpace.degreePart k κ i) (hb : b ∈ TangleSpace.degreePart k κ j) :
    a ⊗ₜ[k] b ∈ TangleSpace.tensorDegreePart k κ (i + j) :=
  TangleSpace.tmul_mem_tensorDegreePart ha hb

/-- Property. The splitting map is onto the completed tensor square: every formal sum of
elements `t_d` of total degree `d` of the tensor square is a value `p(x)`, since `a ⊗ b` is the
image of `a` placed beside `b`. The completed tensor square is no larger than the set of the
values of `p`. -/
theorem splitting_surjective : Function.Surjective (splitting k κ hκ) := by
  intro y
  choose x hx hxy using fun d => TangleSpace.tensorDegreePart_le_map_splitCopies hκ d (y.2 d)
  exact ⟨⟨x, hx⟩, Subtype.ext (funext hxy)⟩

end General

section Examples

/-! ### One circle, over the complex numbers -/

/-- Example. Over the complex numbers and for one circle, the strut on the first copy goes to
`strut ⊗ ∅`. -/
theorem circle_strut_beside_empty :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strut.beside (TangleDiagram.empty Unit))) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 1 =
      TangleSpace.of ℂ _ SmallDiagram.strut ⊗ₜ[ℂ] TangleSpace.of ℂ _ (TangleDiagram.empty Unit) :=
  splitting_apply_of_beside ℂ _ _ _ 1 _ _
    (TangleSpace.termOf_apply_degree ℂ _ (SmallDiagram.strut.beside (TangleDiagram.empty Unit)))

/-- Example. The image of the strut on the first copy is not zero. -/
theorem circle_strut_beside_empty_ne_zero :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strut.beside (TangleDiagram.empty Unit))) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 1 ≠ 0 := by
  rw [circle_strut_beside_empty]
  exact SmallDiagram.of_strut_tmul_of_empty_ne_zero ℂ _

/-- Non-example. The image of the strut on the first copy is not `∅ ⊗ strut`: the first factor
belongs to the first copy. -/
theorem circle_strut_beside_empty_ne :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strut.beside (TangleDiagram.empty Unit))) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 1 ≠
      TangleSpace.of ℂ _ (TangleDiagram.empty Unit) ⊗ₜ[ℂ] TangleSpace.of ℂ _ SmallDiagram.strut := by
  rw [circle_strut_beside_empty]
  exact SmallDiagram.of_strut_tmul_of_empty_ne_of_empty_tmul_of_strut ℂ _

/-- Example. The terms of the other degrees of the image of the strut on the first copy are
zero: the term of degree zero is. -/
theorem circle_strut_beside_empty_zero :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strut.beside (TangleDiagram.empty Unit))) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 0 = 0 := by
  exact (congrArg (TangleSpace.splitCopies ℂ _ _) (TangleSpace.termOf_apply_of_ne ℂ _
    (SmallDiagram.strut.beside (TangleDiagram.empty Unit)) (d := 0) (by decide))).trans
    (map_zero _)

/-- Example. The strut on the second copy goes to `∅ ⊗ strut`. -/
theorem circle_empty_beside_strut :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ ((TangleDiagram.empty Unit).beside SmallDiagram.strut)) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 1 =
      TangleSpace.of ℂ _ (TangleDiagram.empty Unit) ⊗ₜ[ℂ] TangleSpace.of ℂ _ SmallDiagram.strut :=
  splitting_apply_of_beside ℂ _ _ _ 1 _ _
    (TangleSpace.termOf_apply_degree ℂ _ ((TangleDiagram.empty Unit).beside SmallDiagram.strut))

/-- Example. Two struts, one on each copy, go to `strut ⊗ strut`, in degree two. -/
theorem circle_strut_beside_strut :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strut.beside SmallDiagram.strut)) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 2 =
      TangleSpace.of ℂ _ SmallDiagram.strut ⊗ₜ[ℂ] TangleSpace.of ℂ _ SmallDiagram.strut :=
  splitting_apply_of_beside ℂ _ _ _ 2 _ _
    (TangleSpace.termOf_apply_degree ℂ _ (SmallDiagram.strut.beside SmallDiagram.strut))

/-- Example. The image of two struts, one on each copy, is not zero. -/
theorem circle_strut_beside_strut_ne_zero :
    (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strut.beside SmallDiagram.strut)) :
        ℕ → TangleSpace ℂ (fun _ : Unit => SiteKind.circle) ⊗[ℂ]
          TangleSpace ℂ (fun _ : Unit => SiteKind.circle)) 2 ≠ 0 := by
  rw [circle_strut_beside_strut]
  exact SmallDiagram.of_strut_tmul_of_strut_ne_zero ℂ _

/-- Example. The chord with one end on the first copy of the circle and the other end on the
second copy goes to zero. -/
theorem circle_chord_between_copies :
    splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)
      (TangleSpace.termOf ℂ _ (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr ()))) = 0 := by
  refine Subtype.ext (funext fun d => ?_)
  by_cases hd : d = 1
  · subst hd
    have h0 : (0 : Fin 2) ∈
        (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr () : Unit ⊕ Unit)).legs (Sum.inl ()) := by
      change (0 : Fin 2) ∈ (if (Sum.inl () : Unit ⊕ Unit) = Sum.inl () then [(0 : Fin 2)] else [])
        ++ (if (Sum.inl () : Unit ⊕ Unit) = Sum.inr () then [(1 : Fin 2)] else [])
      simp
    have h1 : (1 : Fin 2) ∈
        (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr () : Unit ⊕ Unit)).legs (Sum.inr ()) := by
      change (1 : Fin 2) ∈ (if (Sum.inr () : Unit ⊕ Unit) = Sum.inl () then [(0 : Fin 2)] else [])
        ++ (if (Sum.inr () : Unit ⊕ Unit) = Sum.inr () then [(1 : Fin 2)] else [])
      simp
    exact splitting_apply_of_linked ℂ _ _ _ 1
      (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr ())) h0 h1
      (Diagram.linked_pair SmallDiagram.chordGraph (Sum.inr 0))
      (TangleSpace.termOf_apply_degree ℂ _ (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr ())))
  · exact (congrArg (TangleSpace.splitCopies ℂ _ _) (TangleSpace.termOf_apply_of_ne ℂ _
      (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr ())) hd)).trans (map_zero _)

/-- Non-example. The splitting map is not injective: the chord between the two copies of the
circle is not zero in the completed space of diagrams. -/
theorem circle_chord_between_copies_ne_zero :
    TangleSpace.termOf ℂ (Sum.elim (fun _ : Unit => SiteKind.circle) fun _ : Unit => SiteKind.circle)
      (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr ())) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : GradedCompletion.space (TangleSpace.degreePart ℂ
    (Sum.elim (fun _ : Unit => SiteKind.circle) fun _ : Unit => SiteKind.circle)) => x.1 1) h
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℂ _
    (SmallDiagram.strandChord (Sum.inl ()) (Sum.inr ())) rfl
    ((TangleSpace.termOf_apply_degree ℂ _ _).symm.trans h1)

/-- Example. Over the complex numbers and for one circle the splitting map is onto the completed
tensor square. -/
theorem circle_splitting_surjective :
    Function.Surjective
      (splitting ℂ (fun _ : Unit => SiteKind.circle) (fun _ h => SiteKind.noConfusion h)) :=
  splitting_surjective ℂ _ _

/-- Non-example. For one circle the tensor `∅ ⊗ ∅`, of total degree zero, is not in the part of
total degree one of the tensor square: the parts of the different total degrees are independent,
and the completed tensor square is their product. -/
theorem circle_empty_tmul_empty_notMem_tensorDegreePart_one :
    TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit) ⊗ₜ[ℂ]
        TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) (TangleDiagram.empty Unit) ∉
      TangleSpace.tensorDegreePart ℂ (fun _ : Unit => SiteKind.circle) 1 := by
  intro h
  have hv : ∀ n, n ≠ 0 → ∀ a ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle) n,
      TangleSpace.vertexFree ℂ (fun _ : Unit => SiteKind.circle) 0 a = 0 := by
    intro n hn a ha
    have hle : TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.circle) n ≤
        LinearMap.ker (TangleSpace.vertexFree ℂ (fun _ : Unit => SiteKind.circle) 0) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, TangleSpace.vertexFree_of, if_neg]
      rintro ⟨hV, hL⟩
      apply hn
      rw [← hD]
      unfold TangleDiagram.degree
      rw [hV, hL]
    exact LinearMap.mem_ker.mp (hle ha)
  have hker : TangleSpace.tensorDegreePart ℂ (fun _ : Unit => SiteKind.circle) 1 ≤
      LinearMap.ker (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
        (TangleSpace.vertexFree ℂ (fun _ : Unit => SiteKind.circle) 0)
        (TangleSpace.vertexFree ℂ (fun _ : Unit => SiteKind.circle) 0))) := by
    refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b hb => ?_
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases h1 : p.1 = 0
    · rw [hv p.2 (by omega) b hb, mul_zero]
    · rw [hv p.1 h1 a ha, zero_mul]
  have h1 := LinearMap.mem_ker.mp (hker h)
  rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, TangleSpace.vertexFree_of,
    if_pos (⟨rfl, rfl⟩ : Fintype.card (TangleDiagram.empty Unit).V = 0 ∧
      Fintype.card (TangleDiagram.empty Unit).L = 0),
    LinearMap.mul_apply', mul_one] at h1
  exact one_ne_zero h1

end Examples

end SplittingSanity

end Jacobi
