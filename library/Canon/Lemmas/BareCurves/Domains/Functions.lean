/-
Functions with simple poles on surfaces with changed coordinates.
-/
import Canon.Lemmas.BareCurves.Domains.Nodes
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Functions
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Existence.EventuallyDetNeZero

/-!
# Functions under changes of coordinates

A function with many simple poles on a compact Riemann surface is the limit of such functions for
the changed complex structures, when the change becomes small.

## Main results

* `BareCurves.exists_generic_function`
-/

open Filter Module RiemannSurface Set StableMappingClass.Moduli Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

open CoordinateChange (small)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The dimension of the functions with many simple poles does not change. -/
theorem finrank_polarFunctions_le (c : CoordinateChange X) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {b : κ × Bool → X} (hb : Function.Injective b) {p : ι → X} (hp : Function.Injective p)
    (hbp : ∀ q, b q ∉ range p) (hmany : ∀ x,
      2 * finrank ℂ (holomorphicOneForms X) + 1 + 2 * Fintype.card κ ≤
        (range p ∩ connectedComponent x).ncard) :
    finrank ℂ (polarFunctions (fun k => (b (k, false), b (k, true))) p) ≤
      finrank ℂ (polarFunctions (fun k => (c.toSurface (b (k, false)), c.toSurface (b (k, true))))
        (c.toSurface ∘ p)) := by
  have h1 := finrank_polarFunctions_eq_of_hasSharpSeries
    (node := fun k => (b (k, false), b (k, true))) hasSharpSeries hp (by
      convert hb using 1
      ext ⟨k, _ | _⟩ <;> rfl) (fun k => ⟨hbp _, hbp _⟩) fun x => by exact_mod_cast hmany x
  have h2 := le_finrank_polarFunctions
    (node := fun k => (c.toSurface (b (k, false)), c.toSurface (b (k, true))))
    (c.toSurface.injective.comp hp)
  have h3 : finrank ℂ (holomorphicOneForms c.Surface) = finrank ℂ (holomorphicOneForms X) := by
    rw [finrank_holomorphicOneForms_eq_finsum_genus, finrank_holomorphicOneForms_eq_finsum_genus]
    rfl
  have h4 : Nat.card (ConnectedComponents c.Surface) = Nat.card (ConnectedComponents X) := rfl
  omega

/-- **Functions persist.**  There is a function with simple poles, unramified at the points of a
given finite set, that is the limit of functions for the changed complex structures, uniformly on
compact sets off finitely many other points. -/
theorem exists_generic_function {τ : X → X} (hτ : Function.Involutive τ) (A : Finset X) :
    ∃ (P Q : Finset X) (F : X → ℂ) (G : ∀ c : CoordinateChange X, c.Surface → ℂ),
      P ⊆ Q ∧ Disjoint Q A ∧ (∀ x, τ x ∈ P ↔ x ∈ P) ∧ (∀ x, τ x ∈ Q ↔ x ∈ Q) ∧
      (∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) ∧
      (∀ p ∈ P, order F p = ((-1 : ℤ) : WithTop ℤ)) ∧
      (∀ x ∈ A, order (fun y => F y - F x) x = ((1 : ℤ) : WithTop ℤ)) ∧
      (∀ c : CoordinateChange X, ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G c) (c.toSurface x)) ∧
      ∀ K, IsCompact K → Disjoint K (Q : Set X) →
        TendstoUniformlyOn (fun c x => G c (c.toSurface x)) F (small X) K := by
  classical
  cases isEmpty_or_nonempty X
  · exact ⟨∅, ∅, fun _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp,
      fun x => isEmptyElim x, by simp, fun x => isEmptyElim x, fun _ x => isEmptyElim x,
      fun K _ _ => Metric.tendstoUniformlyOn_iff.2 fun ε hε => by simp [hε]⟩
  have hmem (B : Finset X) (x : X) : τ x ∈ B ∪ B.image τ ↔ x ∈ B ∪ B.image τ := by
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      exacts [Or.inr ⟨τ x, h, hτ x⟩, Or.inl (hτ.injective h ▸ hy)]
    · rintro (h | ⟨y, hy, rfl⟩)
      exacts [Or.inr ⟨x, h, rfl⟩, Or.inl ((hτ y).symm ▸ hy)]
  have hdis {B C : Finset X} (h : Disjoint B (C ∪ C.image τ)) : Disjoint (B ∪ B.image τ) C := by
    refine Finset.disjoint_left.2 fun x hx hxC => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.disjoint_left.1 h hx (Finset.mem_union_left _ hxC)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.disjoint_left.1 h hy
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨τ y, hxC, hτ y⟩))
  obtain ⟨κ, _, b, hb, hbA, hconn⟩ := exists_connected_gluing (A ∪ A.image τ)
  set B : Finset X := Finset.univ.image b
  set S := A ∪ B
  set g := finrank ℂ (holomorphicOneForms X)
  obtain ⟨P₀, hP₀, hmany⟩ := exists_finset_ncard_component (S ∪ S.image τ)
    (2 * g + 1 + S.card + 2 + 2 * Fintype.card κ)
  set P := P₀ ∪ P₀.image τ
  have hPS : Disjoint P S := hdis hP₀
  have hmany' (x : X) : 2 * g + 1 + S.card + 2 + 2 * Fintype.card κ ≤
      ((P : Set X) ∩ connectedComponent x).ncard := (hmany x).trans (ncard_le_ncard
    (inter_subset_inter_left _ (Finset.coe_subset.2 Finset.subset_union_left))
    (P.finite_toSet.inter_of_left _))
  obtain ⟨F, hF, hFP, hFS, -⟩ := StableMappingClass.Moduli.exists_generic_function
    (hasSharpSeries (X := X)) P S hPS fun x => by
      have := hmany' x
      omega
  have hr : range (Subtype.val : P → X) = P := Subtype.range_coe
  have hbS (q : κ × Bool) : b q ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ q))
  have hbP (q : κ × Bool) : b q ∉ range (Subtype.val : P → X) := fun h =>
    Finset.disjoint_right.1 hPS (hbS q) (by rwa [hr] at h)
  set node : κ → X × X := fun k => (b (k, false), b (k, true))
  have hFm : F ∈ polarFunctions node (Subtype.val : P → X) := by
    have h1 := mem_polarFunctions_of_order (G := F) (p := (Subtype.val : P → X))
      (fun x hx => hF x fun h => hx (hr.symm ▸ h)) (fun j => (hFP j j.2).1) fun j => (hFP j j.2).2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun k => (hFS _ (hbS _)).1.trans (hFS _ (hbS _)).1.symm⟩
  have : Nonempty P := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨p, hp, -⟩ := nonempty_of_ncard_ne_zero (s := (P : Set X) ∩ connectedComponent x)
      (by have := hmany' x; omega)
    exact ⟨⟨p, hp⟩⟩
  have : FiniteDimensional ℂ (polarFunctions (κ := Empty) Empty.elim (Subtype.val : P → X)) :=
    (finrank_polarFunctions_unglued_eq (p := (Subtype.val : P → X))).1
  have : FiniteDimensional ℂ (polarFunctions node (Subtype.val : P → X)) :=
    Submodule.finiteDimensional_of_le polarFunctions_le_unglued
  have H := CoordinateChange.isCurveLimit hb hconn
  obtain ⟨C⟩ := H.nonempty_poleCoordinates (p := (Subtype.val : P → X)) Subtype.val_injective
    fun j ⟨q, hq⟩ => hbP q ⟨j, hq.symm⟩
  obtain ⟨G, hG, hGF, -⟩ := C.exists_tendsto H isPoleFamily_comp (Eventually.of_forall fun c =>
    finrank_polarFunctions_le c hb Subtype.val_injective hbP fun x => by
      rw [hr]
      have := hmany' x
      omega) hFm
  refine ⟨P, P ∪ (B ∪ B.image τ), F, G, Finset.subset_union_left, ?_, hmem P₀, fun x => ?_, hF,
    fun p hp => (hFP p hp).1, fun x hx => (hFS x (Finset.mem_union_left _ hx)).2,
    fun c x hx => ?_, fun K hK hKQ => hGF K hK (hKQ.mono_right ?_)⟩
  · refine Finset.disjoint_union_left.2 ⟨hPS.mono_right Finset.subset_union_left, hdis ?_⟩
    refine Finset.disjoint_left.2 fun x hx => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact hbA q
  · rw [Finset.mem_union, Finset.mem_union (s := P), hmem P₀, hmem B]
  · refine ((hG c).1 (c.toSurface x) ?_).mdifferentiableAt
      ((finite_range _).isClosed.isOpen_compl.mem_nhds ?_) <;>
    · rintro ⟨j, hj⟩
      exact hx (c.toSurface.injective hj ▸ j.2)
  · rw [hr]
    rintro x (⟨q, rfl⟩ | hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem b (Finset.mem_univ q)))
    · exact Finset.mem_union_left _ hx

end BareCurves

end
