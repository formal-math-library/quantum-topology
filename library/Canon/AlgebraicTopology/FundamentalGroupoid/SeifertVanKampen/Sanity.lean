import Canon.AlgebraicTopology.FundamentalGroupoid.SeifertVanKampen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

open CategoryTheory

noncomputable section

namespace FundamentalGroup.Concat.Sanity

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Every element of `π₁(A, a)` is a class `[p]`. -/
private theorem exists_mk {A : Type*} [TopologicalSpace A] {a : A} (g : Concat A a) :
    ∃ p : Path a a, mk p = g :=
  ⟨Quotient.out (s := Path.Homotopic.setoid a a) g.unop,
    congrArg MulOpposite.op (Quotient.out_eq (s := Path.Homotopic.setoid a a) g.unop)⟩

/-- `φ_*[p] = [φ ∘ p]`. -/
private theorem map_mk' {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (φ : C(A, B))
    {a : A} (p : Path a a) : map φ rfl (mk p) = mk (p.map φ.continuous) :=
  MulOpposite.unop_injective <| (FundamentalGroup.mapOfEq_apply φ rfl _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- `Φ ∘ of_α = j_α`: on the factor `α`, `Φ` is the map induced by the inclusion `A α ↪ X`.
Catches an extension of the wrong family of homomorphisms.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem coprodIHom_of {ι : Type*} (A : ι → Set X) (x₀ : X) (hx : ∀ α, x₀ ∈ A α) (α : ι)
    (p : Path (⟨x₀, hx α⟩ : A α) ⟨x₀, hx α⟩) :
    coprodIHom A x₀ hx (Monoid.CoprodI.of (M := fun α => Concat (A α) ⟨x₀, hx α⟩) (mk p)) =
      mk (p.map continuous_subtype_val) := by
  rw [coprodIHom, Monoid.CoprodI.lift_of]
  exact map_mk' ⟨Subtype.val, continuous_subtype_val⟩ p

/-- Degenerate case: for an empty cover `Φ` is the trivial homomorphism.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem coprodIHom_pEmpty (A : PEmpty.{1} → Set X) (x₀ : X) (hx : ∀ α, x₀ ∈ A α)
    (g : Monoid.CoprodI fun α => Concat (A α) ⟨x₀, hx α⟩) : coprodIHom A x₀ hx g = 1 :=
  DFunLike.congr_fun (Monoid.CoprodI.ext_hom _ 1 fun i => i.elim) g

/-- For `α = β` the two maps out of `A α ∩ A α` coincide, so the generators of `N` with
`α = β` are trivial.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem interHomLeft_self {ι : Type*} (A : ι → Set X) (x₀ : X) (hx : ∀ α, x₀ ∈ A α) (α : ι) :
    interHomLeft A x₀ hx α α = interHomRight A x₀ hx α α :=
  rfl

/-- `j_α ∘ i_{αβ} = j_β ∘ i_{βα}`: both are the map induced by `A α ∩ A β ↪ X`. Catches
`i_{αβ}`, `i_{βα}` induced by maps other than the inclusions.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem coprodIHom_of_interHomLeft {ι : Type*} (A : ι → Set X) (x₀ : X) (hx : ∀ α, x₀ ∈ A α)
    (α β : ι) (ω : Concat (A α ∩ A β : Set X) ⟨x₀, hx α, hx β⟩) :
    coprodIHom A x₀ hx (Monoid.CoprodI.of (M := fun α => Concat (A α) ⟨x₀, hx α⟩)
        (interHomLeft A x₀ hx α β ω)) =
      coprodIHom A x₀ hx (Monoid.CoprodI.of (M := fun α => Concat (A α) ⟨x₀, hx α⟩)
        (interHomRight A x₀ hx α β ω)) := by
  obtain ⟨p, rfl⟩ := exists_mk ω
  have hL : interHomLeft A x₀ hx α β (mk p) =
      mk (p.map (ContinuousMap.inclusion Set.inter_subset_left).continuous) := map_mk' _ p
  have hR : interHomRight A x₀ hx α β (mk p) =
      mk (p.map (ContinuousMap.inclusion Set.inter_subset_right).continuous) := map_mk' _ p
  rw [hL, hR]
  exact (coprodIHom_of A x₀ hx α _).trans (coprodIHom_of A x₀ hx β
    (p.map (ContinuousMap.inclusion Set.inter_subset_right).continuous :
      Path (⟨x₀, hx β⟩ : A β) ⟨x₀, hx β⟩)).symm

/-- `N ≤ ker Φ`, the easy half of Hatcher 1.20(2), which holds without any hypothesis on the
cover. Catches an `N` built from the wrong pair of maps or with the wrong inverse.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem vanKampenKernel_le_ker {ι : Type*} (A : ι → Set X) (x₀ : X) (hx : ∀ α, x₀ ∈ A α) :
    vanKampenKernel A x₀ hx ≤ MonoidHom.ker (coprodIHom A x₀ hx) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨α, β, ω, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, coprodIHom_of_interHomLeft,
    mul_inv_cancel]

/-- `N` is a normal subgroup, so the quotient `(∗_α π₁(A_α))/N` is a group.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem vanKampenKernel_normal {ι : Type*} (A : ι → Set X) (x₀ : X) (hx : ∀ α, x₀ ∈ A α) :
    (vanKampenKernel A x₀ hx).Normal :=
  Subgroup.normalClosure_normal

/-- The diagonal generators (`α = β`) lie in `N` and are trivial.
Catalogue: ht-thm-seifert-van-kampen-theorem. -/
theorem one_mem_vanKampenKernel_self {ι : Type*} (A : ι → Set X) (x₀ : X)
    (hx : ∀ α, x₀ ∈ A α) (α : ι) (ω : Concat (A α ∩ A α : Set X) ⟨x₀, hx α, hx α⟩) :
    Monoid.CoprodI.of (M := fun α => Concat (A α) ⟨x₀, hx α⟩) (interHomLeft A x₀ hx α α ω) *
      (Monoid.CoprodI.of (M := fun α => Concat (A α) ⟨x₀, hx α⟩)
        (interHomRight A x₀ hx α α ω))⁻¹ = 1 := by
  rw [interHomLeft_self, mul_inv_cancel]

/-- The diagram sends an inclusion `U ⊆ V` to `[p] ↦ [U ↪ V ∘ p]`.
Catalogue: ht-thm-seifert-van-kampen-theorem-4. -/
theorem coverDiagram_map_mk (O : Set (Set X)) (x : X) (hx : ∀ U ∈ O, x ∈ U) {U V : O}
    (f : U ⟶ V) (p : Path (⟨x, hx U.1 U.2⟩ : U.1) ⟨x, hx U.1 U.2⟩) :
    ((coverDiagram O x hx).map f).hom (mk p) =
      mk (p.map (ContinuousMap.inclusion (leOfHom f)).continuous) :=
  map_mk' _ p

/-- Degenerate case: the value of the diagram at `{x}` is trivial.
Catalogue: ht-thm-seifert-van-kampen-theorem-4. -/
theorem subsingleton_coverDiagram_obj_singleton (O : Set (Set X)) (x : X)
    (hx : ∀ U ∈ O, x ∈ U) (h : {x} ∈ O) :
    Subsingleton ((coverDiagram O x hx).obj ⟨{x}, h⟩) := by
  change Subsingleton (Concat (({x} : Set X)) ⟨x, hx {x} h⟩)
  infer_instance

/-- The leg at `U` sends `[p]` to `[U ↪ X ∘ p]`.
Catalogue: ht-thm-seifert-van-kampen-theorem-4. -/
theorem coverCocone_ι_app_mk (O : Set (Set X)) (x : X) (hx : ∀ U ∈ O, x ∈ U) (U : O)
    (p : Path (⟨x, hx U.1 U.2⟩ : U.1) ⟨x, hx U.1 U.2⟩) :
    ((coverCocone O x hx).ι.app U).hom (mk p) = mk (p.map continuous_subtype_val) :=
  map_mk' _ p

/-- If `X` itself belongs to `O`, the leg at `X` is a bijection `π₁(X, x) → π₁(X, x)` (the
trivial cover case of May's theorem). Catches a cocone with the wrong vertex or legs.
Catalogue: ht-thm-seifert-van-kampen-theorem-4. -/
theorem bijective_coverCocone_ι_app_univ (O : Set (Set X)) (x : X) (hx : ∀ U ∈ O, x ∈ U)
    (h : Set.univ ∈ O) : Function.Bijective ((coverCocone O x hx).ι.app ⟨Set.univ, h⟩).hom := by
  let ψ : C(X, (Set.univ : Set X)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  refine Function.bijective_iff_has_inverse.2 ⟨map ψ rfl, fun g => ?_, fun g => ?_⟩
  · obtain ⟨p, rfl⟩ := exists_mk g
    rw [coverCocone_ι_app_mk, map_mk']
    rfl
  · obtain ⟨p, rfl⟩ := exists_mk g
    rw [map_mk', coverCocone_ι_app_mk]
    rfl

end FundamentalGroup.Concat.Sanity

namespace WedgeOfCircles.Sanity

universe u

variable {ι : Type u}

/-- The relation only ever identifies a circle point with the extra point.
Catalogue: ht-cor-fundamental-group-of-a-wedge-of-circles-is-free. -/
theorem rel_iff (a b : Unit ⊕ (Σ _ : ι, Circle)) :
    Rel ι a b ↔ b = .inl () ∧ ∃ α, a = .inr ⟨α, 1⟩ := by
  constructor
  · rintro ⟨α⟩
    exact ⟨rfl, α, rfl⟩
  · rintro ⟨rfl, α, rfl⟩
    exact Rel.basepoint α

/-- The circles are wedged at `1`.
Catalogue: ht-cor-fundamental-group-of-a-wedge-of-circles-is-free. -/
theorem incl_one (α : ι) : incl ι α 1 = basepoint ι :=
  Quot.sound (Rel.basepoint α)

/-- Degenerate case: the empty wedge is a point.
Catalogue: ht-cor-fundamental-group-of-a-wedge-of-circles-is-free. -/
theorem subsingleton_pEmpty : Subsingleton (WedgeOfCircles PEmpty.{u + 1}) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | mk a =>
  induction b using Quot.ind with | mk b =>
  rcases a with ⟨⟨⟩⟩ | ⟨⟨⟩, _⟩
  rcases b with ⟨⟨⟩⟩ | ⟨⟨⟩, _⟩
  rfl

open scoped Classical in
/-- A function on `Unit ⊕ Σ α, S¹` that is invariant under the identification: it forgets
exactly the points `1` of the circles. -/
private def collapse : Unit ⊕ (Σ _ : ι, Circle) → Option (Σ _ : ι, Circle)
  | .inl () => none
  | .inr ⟨α, z⟩ => if z = 1 then none else some ⟨α, z⟩

private theorem collapse_rel (a b : Unit ⊕ (Σ _ : ι, Circle)) (h : Rel ι a b) :
    collapse a = collapse b := by
  cases h
  simp [collapse]

private theorem collapse_eq {a b : Unit ⊕ (Σ _ : ι, Circle)}
    (h : (Quot.mk _ a : WedgeOfCircles ι) = Quot.mk _ b) : collapse a = collapse b :=
  congrArg (Quot.lift collapse collapse_rel) h

/-- Only the basepoints are identified: each circle embeds. Catches an over-coarse relation.
Catalogue: ht-cor-fundamental-group-of-a-wedge-of-circles-is-free. -/
theorem incl_injective (α : ι) : Function.Injective (incl ι α) := by
  intro z w h
  have := collapse_eq (ι := ι) h
  simp only [collapse] at this
  by_cases hz : z = 1 <;> by_cases hw : w = 1 <;> simp_all

/-- Distinct circles meet only at the wedge point. Catches a wedge that merges the circles.
Catalogue: ht-cor-fundamental-group-of-a-wedge-of-circles-is-free. -/
theorem eq_of_incl_eq {α β : ι} {z w : Circle} (hz : z ≠ 1) (h : incl ι α z = incl ι β w) :
    α = β := by
  have := collapse_eq (ι := ι) h
  simp only [collapse, if_neg hz] at this
  by_cases hw : w = 1
  · simp [hw] at this
  · simp only [if_neg hw, Option.some.injEq, Sigma.mk.injEq] at this
    exact this.1

/-- A non-basepoint of a circle is not the wedge point.
Catalogue: ht-cor-fundamental-group-of-a-wedge-of-circles-is-free. -/
theorem incl_ne_basepoint (α : ι) {z : Circle} (hz : z ≠ 1) : incl ι α z ≠ basepoint ι := by
  intro h
  have := collapse_eq (ι := ι) h
  simp [collapse, hz] at this

end WedgeOfCircles.Sanity

namespace StandardLink.Sanity

/-- Catalogue: ht-ex-fundamental-group-of-the-complement-of-an-unknotted-circle-i. -/
theorem one_mem_unknot : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ unknot := by
  simp [unknot]

/-- The centre of the circle is not on it.
Catalogue: ht-ex-fundamental-group-of-the-complement-of-an-unknotted-circle-i. -/
theorem zero_not_mem_unknot : ((0, 0, 0) : ℝ × ℝ × ℝ) ∉ unknot := by
  simp [unknot]

/-- The meridian `s ↦ (1 + cos 2πs / 2, 0, sin 2πs / 2)` of the Statements file avoids the
circle, so it is a loop in the complement.
Catalogue: ht-ex-fundamental-group-of-the-complement-of-an-unknotted-circle-i. -/
theorem meridian_not_mem_unknot (s : ℝ) :
    ((1 + Real.cos (2 * Real.pi * s) / 2, 0, Real.sin (2 * Real.pi * s) / 2) : ℝ × ℝ × ℝ) ∉
      unknot := by
  rintro ⟨h1, h2⟩
  have hs : Real.sin (2 * Real.pi * s) = 0 := by simpa using h2
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  simp only [hs] at hsc h1
  nlinarith

/-- Catalogue: ht-ex-fundamental-group-of-the-complement-of-two-unlinked-circles-2. -/
theorem mem_unlink_second : ((3, 1, 0) : ℝ × ℝ × ℝ) ∈ unlink := by
  right
  norm_num

/-- Catalogue: ht-ex-fundamental-group-of-the-complement-of-two-unlinked-circles-2. -/
theorem mem_unlink_second' : ((2, 0, 0) : ℝ × ℝ × ℝ) ∈ unlink := by
  right
  norm_num

/-- The two components of the unlink are disjoint.
Catalogue: ht-ex-fundamental-group-of-the-complement-of-two-unlinked-circles-2. -/
theorem unlink_components_disjoint (p : ℝ × ℝ × ℝ) (hp : p ∈ unknot) :
    ¬ ((p.1 - 3) ^ 2 + p.2.1 ^ 2 = 1 ∧ p.2.2 = 0) := by
  rintro ⟨h, -⟩
  obtain ⟨h1, -⟩ := hp
  nlinarith

/-- The second circle passes through the centre of the first, so it pierces the first
circle's disc.
Catalogue: ht-ex-fundamental-group-of-the-complement-of-the-hopf-link-is-free. -/
theorem zero_mem_hopfLink : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ hopfLink := by
  right
  norm_num

/-- The second circle also meets the plane `z = 0` at `(2, 0, 0)`, outside the first disc.
Catalogue: ht-ex-fundamental-group-of-the-complement-of-the-hopf-link-is-free. -/
theorem two_mem_hopfLink : ((2, 0, 0) : ℝ × ℝ × ℝ) ∈ hopfLink := by
  right
  norm_num

/-- The two components of the Hopf link are disjoint.
Catalogue: ht-ex-fundamental-group-of-the-complement-of-the-hopf-link-is-free. -/
theorem hopfLink_components_disjoint (p : ℝ × ℝ × ℝ) (hp : p ∈ unknot) :
    ¬ ((p.1 - 1) ^ 2 + p.2.2 ^ 2 = 1 ∧ p.2.1 = 0) := by
  rintro ⟨h, hy⟩
  obtain ⟨h1, hz⟩ := hp
  rw [hz] at h
  rw [hy] at h1
  nlinarith

end StandardLink.Sanity

end
