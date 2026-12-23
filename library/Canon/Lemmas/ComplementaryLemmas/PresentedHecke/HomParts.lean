import Canon.RepresentationTheory.Soergel.Diagrammatic.Karoubi

/-!
# Homogeneous parts of morphisms

In a linear category with a grading of its morphisms, every morphism is the sum of its homogeneous
parts. A submodule spanned by homogeneous morphisms contains the parts of its elements.

## Main definitions

* `ComplementaryLemmas.HomGrading.homPart`: the part of degree `i` of a morphism.
* `ComplementaryLemmas.HomGrading.IsGraded`: a submodule is spanned by homogeneous morphisms.
-/

noncomputable section

open CategoryTheory

namespace ComplementaryLemmas.HomGrading

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  (G : LinearHomGrading k C) {X Y Z : C}

open Classical in
/-- The part of degree `i` of a morphism. -/
def homPart (X Y : C) (i : ℤ) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) :=
  letI := (G.isInternal X Y).chooseDecomposition
  (G.deg X Y i).subtype ∘ₗ DirectSum.component k ℤ _ i ∘ₗ
    (DirectSum.decomposeLinearEquiv (G.deg X Y)).toLinearMap

/-- The part of degree `i` has degree `i`. -/
theorem homPart_mem (i : ℤ) (f : X ⟶ Y) : homPart G X Y i f ∈ G.deg X Y i :=
  Subtype.coe_prop _

/-- A morphism of degree `i` is its own part of degree `i`. -/
theorem homPart_of_mem {i : ℤ} {f : X ⟶ Y} (hf : f ∈ G.deg X Y i) : homPart G X Y i f = f := by
  classical
  let := (G.isInternal X Y).chooseDecomposition
  exact DirectSum.decompose_of_mem_same _ hf

/-- A morphism of degree `j` has no parts of other degrees. -/
theorem homPart_of_mem_ne {i j : ℤ} {f : X ⟶ Y} (hf : f ∈ G.deg X Y j) (hij : j ≠ i) :
    homPart G X Y i f = 0 := by
  classical
  let := (G.isInternal X Y).chooseDecomposition
  exact DirectSum.decompose_of_mem_ne _ hf hij

/-- A morphism of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem {i j : ℤ} {f : X ⟶ Y} (hi : f ∈ G.deg X Y i) (hj : f ∈ G.deg X Y j)
    (hij : j ≠ i) : f = 0 := by
  rw [← homPart_of_mem G hi, homPart_of_mem_ne G hj hij]

/-- A submodule that contains all homogeneous morphisms contains all morphisms. -/
theorem mem_of_forall_deg {N : Submodule k (X ⟶ Y)} (hN : ∀ i, G.deg X Y i ≤ N) (f : X ⟶ Y) :
    f ∈ N :=
  ((G.isInternal X Y).submodule_iSup_eq_top.ge.trans (iSup_le hN)) trivial

/-- A submodule is graded if it is spanned by homogeneous morphisms. -/
def IsGraded (N : Submodule k (X ⟶ Y)) : Prop :=
  N ≤ Submodule.span k {f | f ∈ N ∧ ∃ i, f ∈ G.deg X Y i}

/-- A graded submodule contains the parts of its elements. -/
theorem IsGraded.homPart_mem {N : Submodule k (X ⟶ Y)} (hN : IsGraded G N) {f : X ⟶ Y}
    (hf : f ∈ N) (i : ℤ) : homPart G X Y i f ∈ N := by
  refine (Submodule.span_le (p := N.comap (homPart G X Y i))).2 ?_ (hN hf)
  rintro g ⟨hg, j, hj⟩
  by_cases hij : j = i
  · subst hij
    exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (homPart_of_mem G hj) hg)
  · exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (homPart_of_mem_ne G hj hij) N.zero_mem)

/-- The sum of two graded submodules is graded. -/
theorem IsGraded.sup {N N' : Submodule k (X ⟶ Y)} (hN : IsGraded G N) (hN' : IsGraded G N') :
    IsGraded G (N ⊔ N') :=
  sup_le (hN.trans (Submodule.span_mono fun _ hf => ⟨(le_sup_left : N ≤ N ⊔ N') hf.1, hf.2⟩))
    (hN'.trans (Submodule.span_mono fun _ hf => ⟨(le_sup_right : N' ≤ N ⊔ N') hf.1, hf.2⟩))

/-- Composites of arbitrary morphisms are combinations of composites of homogeneous ones. -/
theorem comp_mem_of_forall_deg {N : Submodule k (X ⟶ Z)}
    (hN : ∀ i j, ∀ f ∈ G.deg X Y i, ∀ g ∈ G.deg Y Z j, f ≫ g ∈ N) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g ∈ N := by
  refine mem_of_forall_deg G (N := N.comap (Linear.leftComp k Z f)) (fun j g hg => ?_) g
  refine mem_of_forall_deg G (N := N.comap (Linear.rightComp k X g)) (fun i f hf => ?_) f
  exact hN i j f hf g hg

end ComplementaryLemmas.HomGrading
