/-
Tests for the grading of a presented 2-category by degrees of its generators.
-/
import Canon.Bicategory.Presented.Graded
import Canon.Lemmas.Bicategory.PresentedCharacter

/-!
# Tests for the grading of a presented 2-category

* The class of a generator has the degree given to the generator, the class of a diagram has the
  sum of the degrees of its generators, and a scalar has degree zero.
* A non-zero 2-morphism has at most one degree; without relations the class of a generator has
  no other degree than the given one, over a non-trivial ring.
-/

namespace PresentedBicategory.Sanity

universe u₁ u₂ u₃ u₄

open CategoryTheory Bicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

/-- The class of a single layer has the degree of its generator. -/
theorem cell_ι_mem_deg (gdeg : G → ℤ)
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b) (l : Layer L G)
    (hl : IsDiag act reg dom cod a.as f.1 g.1 [l]) :
    cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl) ∈ (grading gdeg hR).deg f g (gdeg l.2.1) :=
  mk_mem_grading_deg gdeg hR _ (ι_mem_homogeneousPart l)

/-- The class of a diagram has the sum of the degrees of its generators. -/
theorem cell_prod_mem_deg (gdeg : G → ℤ)
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b) (d : List (Layer L G))
    (hd : IsDiag act reg dom cod a.as f.1 g.1 d) :
    cell f g (d.map (FreeAlgebra.ι k)).prod (prod_mem_cells hd) ∈
      (grading gdeg hR).deg f g (d.map fun l => gdeg l.2.1).sum :=
  mk_mem_grading_deg gdeg hR _ (prod_mem_homogeneousPart d)

/-- A scalar multiple of a homogeneous 2-morphism is homogeneous of the same degree. -/
theorem smul_mem_deg (gdeg : G → ℤ)
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (hη : η ∈ (grading gdeg hR).deg f g n) (r : k) : r • η ∈ (grading gdeg hR).deg f g n := by
  obtain ⟨m, hm, hmn, rfl⟩ := (mem_grading_deg_iff gdeg hR).1 hη
  exact mk_mem_grading_deg gdeg hR (Submodule.smul_mem _ r hm) (Submodule.smul_mem _ r hmn)

/-- A 2-morphism that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_deg_of_mem_deg (gdeg : G → ℤ)
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} {m n : ℤ} (hmn : m ≠ n)
    {η : f ⟶ g} (hm : η ∈ (grading gdeg hR).deg f g m) (hn : η ∈ (grading gdeg hR).deg f g n) :
    η = 0 :=
  AddSubgroup.disjoint_def.1
    (((grading gdeg hR).isInternal f g).addSubgroup_iSupIndep.pairwiseDisjoint hmn) hm hn

/-- Without relations and over a non-trivial ring, the class of a single layer has no other
degree than that of its generator. -/
theorem cell_ι_notMem_deg_of_empty [Nontrivial k] (gdeg : G → ℤ)
    {a b : PresentedBicategory k act reg dom cod fun _ _ _ => ∅} (f g : a ⟶ b) (l : Layer L G)
    (hl : IsDiag act reg dom cod a.as f.1 g.1 [l]) {n : ℤ} (hn : n ≠ gdeg l.2.1) :
    cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl) ∉
      (grading gdeg (fun _ _ _ _ h => h.elim)).deg f g n := by
  intro h
  have h0 := eq_zero_of_mem_deg_of_mem_deg gdeg _ hn h (cell_ι_mem_deg gdeg _ f g l hl)
  have hR : ∀ (b : X) (x y : List L) (ρ : PreCell k L G), ρ ∈ (∅ : Set (PreCell k L G)) →
      ρ ∈ cells k act reg dom cod b x y → Supported act Set.univ b x →
      Supported act Set.univ b y → charHom act dom cod Set.univ (fun _ => (1 : k)) b ρ = 0 :=
    fun _ _ _ _ h => h.elim
  have h1 := character_cell_ι hR (supported_univ _ _) (supported_univ _ _) hl
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

end PresentedBicategory.Sanity
