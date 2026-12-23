import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.PoincareBundle
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalLifting
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalModel

/-!
# Universality of a family attaining every bundle in `Pic⁰` once

Over an algebraically closed field of characteristic zero an additive family `(B, P)` of bundles
in `Pic⁰` of an abelian variety `A`, with `B` an abelian variety of the same dimension, which
attains every bundle in `Pic⁰` over exactly one rational point is universal: every rigidified
family over every scheme is induced from it exactly once.

## Main results

* `AlgebraicGeometry.isDualAbelianVariety_of_forall_point`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits

noncomputable section

namespace AlgebraicGeometry

open Scheme (LineClass)
open Scheme.LineClass Scheme.Modules ClassicalLanglands DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] {P : RigidifiedLineBundle η[A] B}

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- **Universality**: a family attaining every bundle in `Pic⁰` at exactly one rational point is
the dual abelian variety. -/
theorem isDualAbelianVariety_of_forall_point (hpic : HasPicZeroFibres P.bundle.1)
    (hT : P.IsTensorLaw) (hzero : ∀ y : 𝟙_ _ ⟶ B, along (A ◁ y) P.lineClass = 1 → y = 1)
    {g : ℕ} (hg : topologicalKrullDim A.left = g) (hB : topologicalKrullDim B.left = g)
    (hpts : ∀ L : RigidifiedLineBundle η[A] (𝟙_ (Over (Spec (CommRingCat.of k)))),
      IsPicZero A L.bundle.1 → ∃ b : 𝟙_ _ ⟶ B, along (A ◁ b) P.lineClass = L.lineClass) :
    IsDualAbelianVariety A B P where
  hasPicZeroFibres := hpic
  universal T L hL := by
    have : IsProper A.hom := IsAbelianVariety.toIsProper
    have : IsProper B.hom := IsAbelianVariety.toIsProper
    have : IsIntegral A.left := IsAbelianVariety.isIntegral A
    have huniq : ∀ {f f' : T ⟶ B},
        (P.pullback f).Isomorphic L → (P.pullback f').Isomorphic L → f = f' :=
      fun ⟨e, _⟩ ⟨e', _⟩ ↦ hT.eq_of_along_eq hzero (mk_eq_mk_iff.2 ⟨e ≪≫ e'.symm⟩)
    obtain ⟨f, hf⟩ := exists_along_eq_of_locally hT hzero L.lineClass
        L.along_sectionAlong_lineClass fun y ↦ by
      obtain ⟨W, hW, hyW, -⟩ :=
        exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : T.left.Opens) from trivial)
      let i : Over.mk (Spec.map (affineOpenStructureMap T.hom W)) ⟶ T := affineOpenPoint hW
      obtain ⟨C, φ, ρ, hρ, L₀, hφ, hL₀, hpt⟩ :=
        exists_finiteType_model _ (L.pullback i) (hL.pullback i)
      obtain ⟨f, hf⟩ := exists_along_eq_of_model hpic hT hzero hg hB hpts hρ hφ L₀ hpt
      let e : Over.mk (W.ι ≫ T.hom) ⟶ Over.mk (Spec.map (affineOpenStructureMap T.hom W)) :=
        Over.homMk hW.isoSpec.hom (by
          simp only [Over.mk_hom, ← fromSpec_comp_eq_specMap T.hom hW, ← Category.assoc,
            IsAffineOpen.isoSpec_hom_fromSpec])
      have he : e ≫ i = openInclusion W :=
        Over.OverMorphism.ext (IsAffineOpen.isoSpec_hom_fromSpec hW)
      refine ⟨W, hyW, e ≫ f, ?_⟩
      rw [MonoidalCategory.whiskerLeft_comp, ← along_along, hf, hL₀]
      change along (A ◁ e) (along (A ◁ i) L.lineClass) = _
      rw [along_along, ← MonoidalCategory.whiskerLeft_comp, he]
    obtain ⟨φ⟩ := mk_eq_mk_iff.1 (show LineClass.mk _ (P.pullback f).bundle.2 =
      LineClass.mk _ L.bundle.2 from hf)
    have hiso : (P.pullback f).Isomorphic L :=
      RigidifiedLineBundle.isomorphic_of_iso (surjective_app_snd_of_isIntegral η[A]) φ
    exact ⟨f, hiso, fun f' hf' ↦ huniq hf' hiso⟩

end AlgebraicGeometry
