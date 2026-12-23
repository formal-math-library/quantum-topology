/-
Universal framed families cover the stack of bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Product

/-!
# The atlas of the stack of bundles

Universal framed families for all twists and all numbers of sections give jointly surjective
smooth morphisms from schemes locally of finite type to the stack of bundles.

## Main results

* `ClassicalLanglands.BunG.exists_span`: joint surjectivity.
* `ClassicalLanglands.BunG.exists_atlas_family`: the family of the atlas.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)
open ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}

/-- **Joint surjectivity**: every point of a test scheme lifts to a bundle with a map to some
universal framed family. -/
theorem exists_span (hc : FDComod.IsComatrix (k := k) c)
    (F : ∀ (m : ℤ) (a : ℕ), UniversalFrames C.toTwoChartCurve c m a)
    (M : ∀ m a (i : (F m a).ι), Model ((F m a).U i))
    (t : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) (s : t.base.left) :
    ∃ (m : ℤ) (a : ℕ) (i : (F m a).ι) (z : Bun X _) (_ : z ⟶ (M m a i).obj) (g : z ⟶ t),
      s ∈ Set.range g.base.left := by
  obtain ⟨_, j, hj⟩ := exists_algebra_hom (S := t.base) (t.base.left.fromSpecResidueField s)
  obtain ⟨T, M', v, hv⟩ := exists_model_hom C t j
  obtain ⟨m₀, hm₀⟩ := T.exists_surjective_cech hc
  obtain ⟨S, hS, hfr⟩ := T.exists_localFrame (m := m₀ + 1) hc (hm₀ _ (le_add_of_nonneg_right zero_le_one))
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ S, g ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (Ideal.mem_bot.1
      ((hS ▸ Ideal.span_le.2 fun x hx ↦ Ideal.mem_bot.2 (h x hx) : ⊤ ≤ (⊥ : Ideal _))
        (Submodule.mem_top (x := 1))))
  obtain ⟨a, ha⟩ := hfr g hg
  obtain ⟨w, hw⟩ := ha _ (AlgHom.id k _) T (Hom.id T) (isUnit_iff_ne_zero.2 hg0)
  obtain ⟨g', hg', hcov⟩ := (F (m₀ + 1) a).cover _ T w
    (hm₀ _ (le_of_eq (add_sub_cancel_right m₀ 1).symm)) hw
  obtain ⟨i, hi⟩ : ∃ i, g' i ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (Ideal.mem_bot.1 ((hg' ▸ Ideal.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact Ideal.mem_bot.2 (h x)) : ⊤ ≤ (⊥ : Ideal _)) (Submodule.mem_top (x := 1))))
  obtain ⟨ψ, h', -⟩ := (hcov i _ (AlgHom.id k _) T (Hom.id T)).1 (isUnit_iff_ne_zero.2 hi)
  refine ⟨m₀ + 1, a, i, M'.obj, (M (m₀ + 1) a i).map M' h', v,
    ⟨⊥, Ideal.isPrime_bot (α := t.base.left.residueField s)⟩, ?_⟩
  rw [hv, hj]
  exact Scheme.fromSpecResidueField_apply s _

omit [IsAlgClosed k] in
/-- The base of a model of a finitely presented family is locally of finite type. -/
theorem locallyOfFiniteType_model {B : Type u} [CommRing B] [Algebra k B]
    [Algebra.FinitePresentation k B] {T : TwoChartTorsor H C.toTwoChartCurve B} (M : Model T) :
    AlgebraicGeometry.LocallyOfFiniteType M.obj.base.hom :=
  (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- **The atlas**: universal framed families give a jointly surjective family of smooth morphisms
from schemes locally of finite type, each smooth of a relative dimension `a²`. -/
theorem exists_atlas_family (hc : FDComod.IsComatrix (k := k) c)
    (hF : ∀ (m : ℤ) (a : ℕ), Nonempty (UniversalFrames C.toTwoChartCurve c m a)) :
    ∃ (F : ∀ (m : ℤ) (a : ℕ), UniversalFrames C.toTwoChartCurve c m a)
      (M : ∀ m a (i : (F m a).ι), Model ((F m a).U i)),
      (∀ m a i, (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
        (@SmoothOfRelativeDimension (a ^ 2)) (M m a i).obj) ∧
      (∀ m a i, AlgebraicGeometry.LocallyOfFiniteType (M m a i).obj.base.hom) ∧
      ∀ (t : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) (s : t.base.left),
        ∃ (x : (m : ULift.{u} ℤ) × (a : ULift.{u} ℕ) × (F m.down a.down).ι) (z : Bun X _)
          (_ : z ⟶ (M x.1.down x.2.1.down x.2.2).obj) (g : z ⟶ t),
          s ∈ Set.range g.base.left := by
  let F := fun m a ↦ (hF m a).some
  let M := fun m a i ↦ (nonempty_model ((F m a).U i)).some
  refine ⟨F, M, fun m a i ↦ (F m a).isSchematicAt hc _, fun m a i ↦ ?_, fun t s ↦ ?_⟩
  · have := (F m a).finitePresentation i
    exact locallyOfFiniteType_model _
  · obtain ⟨m, a, i, z, f, g, h⟩ := exists_span hc F M t s
    exact ⟨⟨⟨m⟩, ⟨a⟩, i⟩, z, f, g, h⟩

end ClassicalLanglands.BunG
