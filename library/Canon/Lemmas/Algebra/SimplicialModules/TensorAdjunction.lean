import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.AdjointFibrant
import Canon.Lemmas.Algebra.SimplicialModules.ConstantReplacement
import Canon.Lemmas.Algebra.SimplicialModules.TensorComplex
import Canon.Lemmas.InfinityCat.DerivedRectification.Functor

/-!
# The right adjoint of tensoring with a flat complex, on replacements

Complexes of simplicial modules have a replacement by K-injective complexes of injective modules
that turns total quasi-isomorphisms into quasi-isomorphisms, and the right adjoint of tensoring
with a levelwise flat complex keeps quasi-isomorphisms between such complexes.

## Main results

* `SimplicialDifferential.exists_replacement_rightAdjoint_tensorWith`.
-/

universe u

open CategoryTheory

/-- Let a left adjoint `T` on complexes in a Grothendieck abelian category keep monomorphisms, and
let the class `W` of maps hold the quasi-isomorphisms and have a replacement `t` that turns its maps
into those.  Then the right adjoint of `T` has a derived functor for `W`. -/
theorem ChainComplex.exists_replacement_rightAdjoint {P : Type*} [Category.{u} P] [Abelian P]
    [IsGrothendieckAbelian.{u} P] {T r : ChainComplex P ℤ ⥤ ChainComplex P ℤ} (adj : T ⊣ r)
    [T.PreservesMonomorphisms] {W : MorphismProperty (ChainComplex P ℤ)}
    [W.IsStableUnderComposition]
    (hW : HomologicalComplex.quasiIso P (ComplexShape.down ℤ) ≤ W)
    {D : ChainComplex P ℤ ⥤ ChainComplex P ℤ} (t : 𝟭 _ ⟶ D) (ht : ∀ K, W (t.app K))
    (hD : ∀ {K L : ChainComplex P ℤ} {f : K ⟶ L}, W f → QuasiIso (D.map f))
    (htD : ∀ K, QuasiIso (t.app (D.obj K))) :
    ∃ (C : ChainComplex P ℤ ⥤ ChainComplex P ℤ) (c : 𝟭 _ ⟶ C), (∀ K, W (c.app K)) ∧
      (∀ ⦃K L : ChainComplex P ℤ⦄ (f : K ⟶ L), W f → W (r.map (C.map f))) ∧
        ∀ K, W (r.map (c.app (C.obj K))) := by
  let := HasDerivedCategory.standard P
  let e := ChainComplex.cochainComplexEquivalence P
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution P
  let adj' : e.inverse ⋙ T ⋙ e.functor ⊣ e.inverse ⋙ r ⋙ e.functor :=
    Adjunction.ofNatIsoRight (e.symm.toAdjunction.comp (adj.comp e.toAdjunction))
      (Functor.associator _ _ _)
  have hr : ∀ {I J : CochainComplex P ℤ}, I.IsKInjective → J.IsKInjective →
      (∀ n, Injective (I.X n)) → (∀ n, Injective (J.X n)) →
      ∀ f : e.inverse.obj I ⟶ e.inverse.obj J, QuasiIso f → QuasiIso (r.map f) := by
    intro I J hI hJ hI' hJ' f hf
    obtain ⟨g, rfl⟩ := e.inverse.map_surjective f
    have : QuasiIso g := (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.counitIso.app I)
      (e.counitIso.app J) (e.counitIso.hom.naturality g).symm)).1
        ((InfinityCat.quasiIso_cochainComplexEquivalence_functor_map_iff _).2 hf)
    exact (InfinityCat.quasiIso_cochainComplexEquivalence_functor_map_iff _).1
      (CochainComplex.quasiIso_map_rightAdjoint adj' hI' hJ' g)
  let S : ChainComplex P ℤ ⥤ ChainComplex P ℤ := e.functor ⋙ R ⋙ e.inverse
  let ρ : 𝟭 (ChainComplex P ℤ) ⟶ S :=
    e.unitIso.hom ≫ Functor.whiskerRight (Functor.whiskerLeft e.functor η) e.inverse
  have hρ : ∀ K, QuasiIso (ρ.app K) := fun K => by
    have := (hR (e.functor.obj K)).2.1
    have := InfinityCat.DerivedRectification.quasiIso_inverse_map (η.app (e.functor.obj K))
    exact inferInstanceAs (QuasiIso (e.unitIso.hom.app K ≫ e.inverse.map (η.app (e.functor.obj K))))
  have hS : ∀ ⦃K L : ChainComplex P ℤ⦄ (f : K ⟶ L), QuasiIso f → QuasiIso (S.map f) :=
    fun K L f _ => by
      have := hρ K
      have := hρ L
      have h : QuasiIso (ρ.app K ≫ S.map f) := by
        rw [← ρ.naturality f]
        exact inferInstanceAs (QuasiIso (f ≫ ρ.app L))
      exact quasiIso_of_comp_left (ρ.app K) (S.map f)
  have hr' : ∀ {K L : ChainComplex P ℤ} (f : S.obj K ⟶ S.obj L), QuasiIso f → W (r.map f) :=
    fun {K L} f hf => hW _ (hr (hR (e.functor.obj K)).2.2.1 (hR (e.functor.obj L)).2.2.1
      (hR (e.functor.obj K)).2.2.2 (hR (e.functor.obj L)).2.2.2 f hf)
  refine ⟨D ⋙ S, t ≫ Functor.whiskerLeft D ρ, fun K => W.comp_mem _ _ (ht K) (hW _ (hρ _)),
    fun K L f hf => hr' _ (hS _ (hD hf)), fun K => hr' _ ?_⟩
  -- the replacement does not change a complex that is quasi-isomorphic to one of its values
  have h₁ := htD K
  have h₂ := hD (hW _ (hρ (D.obj K)))
  have h : QuasiIso (ρ.app (D.obj K) ≫ t.app (S.obj (D.obj K))) := by
    rw [show ρ.app (D.obj K) ≫ t.app (S.obj (D.obj K)) = _ from t.naturality (ρ.app (D.obj K))]
    exact inferInstanceAs (QuasiIso (t.app (D.obj K) ≫ D.map (ρ.app (D.obj K))))
  have := hρ (D.obj K)
  have := quasiIso_of_comp_left (ρ.app (D.obj K)) (t.app (S.obj (D.obj K)))
  have := hρ (D.obj (S.obj (D.obj K)))
  exact inferInstanceAs (QuasiIso (t.app (S.obj (D.obj K)) ≫ ρ.app (D.obj (S.obj (D.obj K)))))

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}} {M : ModuleComplex A}
  {r : ModuleComplex A ⥤ ModuleComplex A}

/-- **The right adjoint of tensoring with a flat complex has a derived functor.** -/
theorem exists_replacement_rightAdjoint_tensorWith
    (hM : ∀ q n, Module.Flat (A.obj n) ((M.X q).obj n)) (adj : tensorWith M ⊣ r) :
    ∃ (C : ModuleComplex A ⥤ ModuleComplex A) (c : 𝟭 _ ⟶ C),
      (∀ K, totalQuasiIsos A (c.app K)) ∧
        (∀ ⦃K L : ModuleComplex A⦄ (f : K ⟶ L), totalQuasiIsos A f →
          totalQuasiIsos A (r.map (C.map f))) ∧
        ∀ K, totalQuasiIsos A (r.map (c.app (C.obj K))) := by
  have : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  have := preservesMonomorphisms_tensorWith M hM
  exact ChainComplex.exists_replacement_rightAdjoint adj quasiIso_le_totalQuasiIsos
    (toCotensorTotal A) totalQuasiIsos_toCotensorTotal quasiIso_cotensorTotal_map
    quasiIso_toCotensorTotal_cotensorTotal

end SimplicialDifferential
