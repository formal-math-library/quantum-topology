import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Factor

/-!
# Exceptional inverse images are determined by finite and étale maps

A quasi-finite ring map of finite type is a finite map `g` followed by an étale map `h`. Hence every
system of exceptional inverse images has the value `M ↦ C ⊗ Hom(B, M)` on it.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas.UpperShriek

variable {A B C : CommRingCat.{u}}

theorem quasiFinite_of_etale {f : A ⟶ B} (h : f.hom.Etale) : f.hom.QuasiFinite := by
  let := f.hom.toAlgebra
  have : Algebra.Etale A B := h
  exact (inferInstance : Algebra.QuasiFinite A B)

theorem finiteType_of_etale {f : A ⟶ B} (h : f.hom.Etale) : f.hom.FiniteType := by
  let := f.hom.toAlgebra
  have : Algebra.Etale A B := h
  exact (inferInstance : Algebra.FiniteType A B)

theorem isNoetherianRing_of_finite [IsNoetherianRing A] {f : A ⟶ B} (h : f.hom.Finite) :
    IsNoetherianRing B := by
  let := f.hom.toAlgebra
  have : Module.Finite A B := h
  exact IsNoetherianRing.of_finite A B

/-- On a finite map followed by an étale map an exceptional inverse image is the coextension of
scalars followed by the extension of scalars. -/
def functorCompIso (sh : CommRingCat.UpperShriek.{u}) [IsNoetherianRing A] [IsNoetherianRing B]
    (g : A ⟶ B) (h : B ⟶ C) (hg : g.hom.Finite) (hh : h.hom.Etale) (hq : (g ≫ h).hom.QuasiFinite)
    (ht : (g ≫ h).hom.FiniteType) : sh.functor (g ≫ h) hq ht ≅
      ModuleCat.coextendScalars g.hom ⋙ ModuleCat.extendScalars h.hom :=
  sh.compIso g h (.of_finite hg) (.of_finite hg) (quasiFinite_of_etale hh)
      (finiteType_of_etale hh) ≪≫
    Functor.isoWhiskerRight (sh.finiteIso g _ _ hg) _ ≪≫
      Functor.isoWhiskerLeft _ (sh.etaleIso h _ _ hh)

/-- Every quasi-finite `f` of finite type is a finite `g` followed by an étale `h`, so `f^! M` is
`C ⊗ Hom(B, M)` for every system of exceptional inverse images. -/
theorem exists_functor_iso [IsNoetherianRing A] (f : A ⟶ C) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) : ∃ (B : CommRingCat.{u}) (g : A ⟶ B) (h : B ⟶ C), g.hom.Finite ∧
      h.hom.Etale ∧ g ≫ h = f ∧ ∀ sh : CommRingCat.UpperShriek.{u}, Nonempty (sh.functor f hq ht ≅
        ModuleCat.coextendScalars g.hom ⋙ ModuleCat.extendScalars h.hom) := by
  obtain ⟨B, g, h, hg, hh, rfl⟩ := exists_finite_etale f hq ht
  have := isNoetherianRing_of_finite hg
  exact ⟨B, g, h, hg, hh, rfl, fun sh => ⟨functorCompIso sh g h hg hh hq ht⟩⟩

/-- Two systems of exceptional inverse images agree on every map. -/
theorem nonempty_functor_iso [IsNoetherianRing A] (sh sh' : CommRingCat.UpperShriek.{u}) (f : A ⟶ B)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) :
    Nonempty (sh.functor f hq ht ≅ sh'.functor f hq ht) := by
  obtain ⟨_, _, _, _, _, _, h⟩ := exists_functor_iso f hq ht
  exact ⟨(h sh).some ≪≫ (h sh').some.symm⟩

end ComplementaryLemmas.UpperShriek
