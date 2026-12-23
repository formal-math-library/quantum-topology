import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ClosedLocal

/-!
# The twisted product of two closed subfunctors

If `A` and `B` are closed subfunctors of `Gr` and `B` is stable under the arc group, then
`A ×̃ B` consists of the points `p` whose first projection `a` lies in `A` and with `g⁻¹ m(p)` in
`B` for the local lifts `g` of `a`; it is a closed subfunctor of `Gr ×̃ Gr`.

## Main results

* `AlgebraicGeometry.mem_twistedSubfunctor_iff`: the description by covers.
* `AlgebraicGeometry.mem_twistedSubfunctor_iff_lift`: the description by lifts.
* `AlgebraicGeometry.isClosedSubfunctor_twistedSubfunctor`: closedness.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A point of `A ×̃ B` is one that on some covering is the class of a pair over `A` and `B`. -/
theorem mem_twistedSubfunctor_iff {A B : Subfunctor (loopQuotient k H)} {R : CommAlgCat.{u} k}
    {p : (twistedSquare k H).obj R} :
    p ∈ (twistedSubfunctor A B).obj R ↔
      ∃ S : Sieve (op R), S ∈ affineFppfTopology (CommRingCat.of k) (op R) ∧
        ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → ∃ g x : LoopGroup k H T,
          loopQuotientPoint k H T g ∈ A.obj T ∧ loopQuotientPoint k H T x ∈ B.obj T ∧
            (twistedSquare k H).map φ p = twistedSquarePoint k H T g x :=
  ⟨fun h => ⟨_, h, fun _ _ hφ => hφ⟩, fun ⟨_, hS, h⟩ =>
    (affineFppfTopology (CommRingCat.of k)).superset_covering
      (fun Y f hf => h Y.unop f.unop hf) hS⟩

variable {B : Subfunctor (loopQuotient k H)}

/-- For an arc-stable closed `B` the condition `g⁻¹ y ∈ B` depends only on the class of `g`. -/
theorem loopSMul_inv_mem_of_eq (hBc : IsClosedSubfunctor B)
    (hB : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R),
      y ∈ B.obj R → loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ B.obj R)
    {R : CommAlgCat.{u} k} {g g' : LoopGroup k H R}
    (h : loopQuotientPoint k H R g = loopQuotientPoint k H R g')
    {y : (loopQuotient k H).obj R} (hy : loopSMul g⁻¹ y ∈ B.obj R) :
    loopSMul g'⁻¹ y ∈ B.obj R := by
  obtain ⟨S, hS, hS'⟩ := exists_cover_of_loopQuotientPoint_eq h
  refine hBc.mem_of_locally hS fun T φ hφ => ?_
  obtain ⟨a, ha⟩ := hS' T φ hφ
  have ha' : loopBaseChange φ g' = loopBaseChange φ g * ArcGroup.toLoopGroup k H T a := ha
  have := hB T a⁻¹ _ (B.map φ hy)
  rw [loopSMul_baseChange, map_inv, map_inv] at this
  rw [loopSMul_baseChange, map_inv, ha', mul_inv_rev, ← loopSMul_mul]
  exact this

variable {A : Subfunctor (loopQuotient k H)}

/-- The first projection of a point of `A ×̃ B` lies in `A`. -/
theorem twistedFst_mem (hA : IsClosedSubfunctor A) {R : CommAlgCat.{u} k}
    {p : (twistedSquare k H).obj R} (hp : p ∈ (twistedSubfunctor A B).obj R) :
    (twistedFst k H).app R p ∈ A.obj R := by
  obtain ⟨S, hS, h⟩ := mem_twistedSubfunctor_iff.1 hp
  refine hA.mem_of_locally hS fun T φ hφ => ?_
  obtain ⟨g, x, hg, -, e⟩ := h T φ hφ
  rw [← NatTrans.naturality_apply, e, twistedFst_point]
  exact hg

/-- At every lift `g` of the first projection of a point `p` of `A ×̃ B`, `g⁻¹ m(p)` lies in
`B`. -/
theorem loopSMul_inv_convolutionMul_mem (hBc : IsClosedSubfunctor B)
    (hB : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R),
      y ∈ B.obj R → loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ B.obj R)
    {R : CommAlgCat.{u} k} {p : (twistedSquare k H).obj R}
    (hp : p ∈ (twistedSubfunctor A B).obj R) {g : LoopGroup k H R}
    (hg : (twistedFst k H).app R p = loopQuotientPoint k H R g) :
    loopSMul g⁻¹ ((convolutionMul k H).app R p) ∈ B.obj R := by
  obtain ⟨S, hS, h⟩ := mem_twistedSubfunctor_iff.1 hp
  refine hBc.mem_of_locally hS fun T φ hφ => ?_
  obtain ⟨g', x, -, hx, e⟩ := h T φ hφ
  have h₁ : loopQuotientPoint k H T g' = loopQuotientPoint k H T (loopBaseChange φ g) := by
    rw [← loopQuotientPoint_baseChange, ← hg, ← NatTrans.naturality_apply, e, twistedFst_point]
  have h₂ : loopSMul g'⁻¹ ((loopQuotient k H).map φ ((convolutionMul k H).app R p)) ∈
      B.obj T := by
    rw [← NatTrans.naturality_apply, e, convolutionMul_point, loopSMul_point,
      inv_mul_cancel_left]
    exact hx
  rw [loopSMul_baseChange, map_inv]
  exact loopSMul_inv_mem_of_eq hBc hB h₁ h₂

/-- A point with first projection in `A` and a good lift lies in `A ×̃ B`. -/
theorem mem_twistedSubfunctor_of_lift {R : CommAlgCat.{u} k} {p : (twistedSquare k H).obj R}
    {g : LoopGroup k H R} (hg : (twistedFst k H).app R p = loopQuotientPoint k H R g)
    (hgA : (twistedFst k H).app R p ∈ A.obj R)
    (hgB : loopSMul g⁻¹ ((convolutionMul k H).app R p) ∈ B.obj R) :
    p ∈ (twistedSubfunctor A B).obj R := by
  obtain ⟨S, hS, h⟩ := exists_cover_loopQuotientPoint
    (loopSMul g⁻¹ ((convolutionMul k H).app R p))
  refine mem_twistedSubfunctor_iff.2 ⟨S, hS, fun T φ hφ => ?_⟩
  obtain ⟨x, hx⟩ := h T φ hφ
  refine ⟨loopBaseChange φ g, x, ?_, hx ▸ B.map φ hgB, twistedSquare_ext ?_ ?_⟩
  · rw [← loopQuotientPoint_baseChange]
    exact A.map φ (hg ▸ hgA)
  · rw [twistedFst_point, NatTrans.naturality_apply, hg, loopQuotientPoint_baseChange]
  · rw [convolutionMul_point, NatTrans.naturality_apply]
    rw [loopSMul_baseChange, map_inv] at hx
    rw [← loopSMul_point, ← hx, loopSMul_mul, mul_inv_cancel, loopSMul_one]

/-- Membership of `A ×̃ B` is fppf local. -/
theorem mem_twistedSubfunctor_of_locally {R : CommAlgCat.{u} k}
    {p : (twistedSquare k H).obj R} {S : Sieve (op R)}
    (hS : S ∈ affineFppfTopology (CommRingCat.of k) (op R))
    (h : ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op →
      (twistedSquare k H).map φ p ∈ (twistedSubfunctor A B).obj T) :
    p ∈ (twistedSubfunctor A B).obj R := by
  refine (affineFppfTopology (CommRingCat.of k)).transitive hS _ fun Y f hf => ?_
  rw [Subfunctor.sieveOfSection]
  exact (affineFppfTopology (CommRingCat.of k)).superset_covering
    (fun Z e he => by
      simp only [Sieve.pullback_apply] at he ⊢
      exact (Functor.map_comp_apply (twistedSquareSheaf k H).obj _ _ _).symm ▸ he)
    (h Y.unop f.unop hf)

/-- For closed `A` and an arc-stable closed `B`, the twisted product `A ×̃ B` is closed in
`Gr ×̃ Gr`. -/
theorem isClosedSubfunctor_twistedSubfunctor (hA : IsClosedSubfunctor A)
    (hBc : IsClosedSubfunctor B)
    (hB : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R),
      y ∈ B.obj R → loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ B.obj R) :
    IsClosedSubfunctor (twistedSubfunctor A B) := by
  refine isClosedSubfunctor_of_locally
    (fun R p S hS h => mem_twistedSubfunctor_of_locally hS h) fun R p => ?_
  obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint ((twistedFst k H).app R p)
  refine ⟨S, hS, fun T φ hφ => ?_⟩
  obtain ⟨g, hg⟩ := hS' T φ hφ
  rw [← NatTrans.naturality_apply] at hg
  obtain ⟨I, hI⟩ := hA T ((twistedFst k H).app T ((twistedSquare k H).map φ p))
  obtain ⟨J, hJ⟩ := hBc T
    (loopSMul g⁻¹ ((convolutionMul k H).app T ((twistedSquare k H).map φ p)))
  refine ⟨I ⊔ J, fun U ψ => ?_⟩
  have hg' : (twistedFst k H).app U ((twistedSquare k H).map ψ ((twistedSquare k H).map φ p)) =
      loopQuotientPoint k H U (loopBaseChange ψ g) := by
    rw [NatTrans.naturality_apply, hg, loopQuotientPoint_baseChange]
  have hm : (loopQuotient k H).map ψ
      (loopSMul g⁻¹ ((convolutionMul k H).app T ((twistedSquare k H).map φ p))) =
      loopSMul (loopBaseChange ψ g)⁻¹
        ((convolutionMul k H).app U ((twistedSquare k H).map ψ ((twistedSquare k H).map φ p))) := by
    rw [NatTrans.naturality_apply (convolutionMul k H) ψ, loopSMul_baseChange, map_inv]
  constructor
  · intro h a ha
    have h₁ : (loopQuotient k H).map ψ
        ((twistedFst k H).app T ((twistedSquare k H).map φ p)) ∈ A.obj U := by
      rw [← NatTrans.naturality_apply]
      exact twistedFst_mem hA h
    have h₂ := loopSMul_inv_convolutionMul_mem hBc hB h hg'
    rw [← hm] at h₂
    exact (sup_le (c := RingHom.ker ψ.hom.toRingHom) ((hI U ψ).1 h₁) ((hJ U ψ).1 h₂)) ha
  · intro h
    refine mem_twistedSubfunctor_of_lift hg' ?_ ?_
    · rw [NatTrans.naturality_apply]
      exact (hI U ψ).2 fun a ha => h a (Ideal.mem_sup_left ha)
    · rw [← hm]
      exact (hJ U ψ).2 fun a ha => h a (Ideal.mem_sup_right ha)

/-- For a closed `A` and an arc-stable closed `B`, a point lies in `A ×̃ B` exactly if its first
projection `a` lies in `A` and `g⁻¹ m(p)` lies in `B` for all lifts `g` of the base changes of
`a`. -/
theorem mem_twistedSubfunctor_iff_lift (hA : IsClosedSubfunctor A) (hBc : IsClosedSubfunctor B)
    (hB : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (y : (loopQuotient k H).obj R),
      y ∈ B.obj R → loopSMul (ArcGroup.toLoopGroup k H R a) y ∈ B.obj R)
    {R : CommAlgCat.{u} k} {p : (twistedSquare k H).obj R} :
    p ∈ (twistedSubfunctor A B).obj R ↔
      (twistedFst k H).app R p ∈ A.obj R ∧
      ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T) (g : LoopGroup k H T),
        (loopQuotient k H).map φ ((twistedFst k H).app R p) = loopQuotientPoint k H T g →
        loopSMul g⁻¹ ((loopQuotient k H).map φ ((convolutionMul k H).app R p)) ∈ B.obj T := by
  refine ⟨fun h => ⟨twistedFst_mem hA h, fun T φ g hg => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · rw [← NatTrans.naturality_apply] at hg ⊢
    exact loopSMul_inv_convolutionMul_mem hBc hB ((twistedSubfunctor A B).map φ h) hg
  · obtain ⟨S, hS, hS'⟩ := exists_cover_loopQuotientPoint ((twistedFst k H).app R p)
    refine mem_twistedSubfunctor_of_locally hS fun T φ hφ => ?_
    obtain ⟨g, hg⟩ := hS' T φ hφ
    refine mem_twistedSubfunctor_of_lift (g := g) ?_ ?_ ?_
    · rw [NatTrans.naturality_apply, hg]
    · rw [NatTrans.naturality_apply]
      exact A.map φ h₁
    · rw [NatTrans.naturality_apply]
      exact h₂ T φ g hg

end AlgebraicGeometry
