import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced

/-!
# Arrows of Borel bundles lift to the induced bundles

An arrow of families of torsors lifts in one way to the families induced along a homomorphism. So
forgetting the induced torsors of families of `B`-torsors is fully faithful.

## Main statements

* `AlgebraicGeometry.SchemeTorsor.existsUnique_bun_lift`.
* `HopfAlgebra.BorelTorus.existsUnique_bunInduced_lift`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {C : Over B}

/-- An arrow of families lifts to the families induced along a homomorphism, in one way. -/
theorem existsUnique_bun_lift (π : G ⟶ G') {a b : Bun C G}
    {T : SchemeTorsor G' (C ⊗ a.base)} {T' : SchemeTorsor G' (C ⊗ b.base)}
    (t : a.torsor.tot ⟶ T.tot) (ht_proj : t ≫ T.proj = a.torsor.proj)
    (ht : a.torsor.act ≫ t = lift (fst a.torsor.tot G ≫ t) (snd _ _ ≫ π) ≫ T.act)
    (t' : b.torsor.tot ⟶ T'.tot) (ht'_proj : t' ≫ T'.proj = b.torsor.proj)
    (ht' : b.torsor.act ≫ t' = lift (fst b.torsor.tot G ≫ t') (snd _ _ ≫ π) ≫ T'.act)
    (φ : a ⟶ b) :
    ∃! ψ : (⟨a.base, T⟩ : Bun C G') ⟶ ⟨b.base, T'⟩,
      ψ.base = φ.base ∧ φ.map.hom ≫ t' = t ≫ ψ.map.hom := by
  obtain ⟨θ, ⟨h1, h2, h3⟩, huniq⟩ := existsUnique_induced_desc π t ht_proj ht
    (q := C ◁ φ.base) (φ.map.hom ≫ t')
    (by rw [Category.assoc, ht'_proj, φ.map.isPullback.w]) (by
      rw [← Category.assoc, φ.map.act_hom, Category.assoc, ht', comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc, Category.assoc])
  refine ⟨⟨φ.base, ⟨θ, isPullback_of_equivariant θ h2 h3, h3⟩⟩, ⟨rfl, h1.symm⟩, ?_⟩
  rintro ⟨c, ψ⟩ ⟨hc, hψ⟩
  subst hc
  exact Bun.Hom.ext' rfl (huniq ψ.hom ⟨hψ.symm, ψ.isPullback.w, ψ.act_hom⟩)

end AlgebraicGeometry.SchemeTorsor

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} {C : Over (Spec (CommRingCat.of k))}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hinj hr

/-- An arrow of `B`-bundles lifts in one way to the bundles with their induced bundles. -/
theorem existsUnique_bunInduced_lift {a b : P.BunInduced C} (φ : a.bundle ⟶ b.bundle) :
    ∃! f : a ⟶ b, f.bundle = φ := by
  have ha := ((inducesTorusTorsor_iff hinj hr).1 a.inducesTorus).2
  have hb := ((inducesTorusTorsor_iff hinj hr).1 b.inducesTorus).2
  obtain ⟨ψT, ⟨hT1, hT2⟩, huT⟩ := SchemeTorsor.existsUnique_bun_lift (borelProjection r)
    a.toTorus (a.inducesTorus.comp_proj.trans (Category.comp_id _)) ha
    b.toTorus (b.inducesTorus.comp_proj.trans (Category.comp_id _)) hb φ
  obtain ⟨ψG, ⟨hG1, hG2⟩, huG⟩ := SchemeTorsor.existsUnique_bun_lift P.borelInclusion
    a.toGroup (a.inducesGroup.comp_proj.trans (Category.comp_id _)) a.inducesGroup.equivariant
    b.toGroup (b.inducesGroup.comp_proj.trans (Category.comp_id _)) b.inducesGroup.equivariant φ
  refine ⟨⟨φ, ψT, ψG, hT1, hG1, hT2, hG2⟩, rfl, ?_⟩
  rintro ⟨φ', ψT', ψG', hT1', hG1', hT2', hG2'⟩ rfl
  exact BunInduced.Hom.ext rfl (huT ψT' ⟨hT1', hT2'⟩) (huG ψG' ⟨hG1', hG2'⟩)

end HopfAlgebra.BorelTorus
