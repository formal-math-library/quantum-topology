/-
Generators of ind-completions of finite semisimple categories and the rank of a morphism.
-/
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The rank of a morphism at a generator

The ind-completion of a finite semisimple category has a compact object `g` out of which the
morphisms detect zero, and a morphism whose composites with the morphisms out of `g` span a space
of dimension `n` factors through `n` morphisms out of `g`. So `n` measures morphisms.

* `BraidedDualizability.ThreeCells.exists_generator`: the object.
* `BraidedDualizability.ThreeCells.exists_sum_of_generator`: the factorisation.
* `BraidedDualizability.ThreeCells.natTrans_eq_zero_of_generator`: natural transformations out of
  cocontinuous functors are detected at `g`.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory CategoryTheory.Limits

universe w v u v' u'

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [Canon.IsIndFiniteSemisimple k M]

include k

/-- A compact object out of which morphisms detect zero, and which has every simple object as a
retract. -/
theorem exists_generator : ∃ g : M, IsFinitelyPresentable.{v} g ∧
    (∀ S : M, Simple S → ∃ (i : S ⟶ g) (p : g ⟶ S), i ≫ p = 𝟙 S) ∧
      ∀ {X Y : M} (f : X ⟶ Y), (∀ h : g ⟶ X, h ≫ f = 0) → f = 0 := by
  classical
  have := Canon.IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := M)
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (Canon.SimpleClass M)
  let R : ULift.{v} (Fin n) → M := fun i => (σ.symm i.down).rep
  have hg : IsFinitelyPresentable.{v} (∐ R) :=
    Canon.isFinitelyPresentable_of_cofan (coproductIsCoproduct R) fun i =>
      Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ inferInstance
  have hS : ∀ S : M, Simple S → ∃ (i : S ⟶ ∐ R) (p : ∐ R ⟶ S), i ≫ p = 𝟙 S := by
    intro S hS
    obtain ⟨e⟩ : Nonempty (R ⟨σ (Canon.SimpleClass.mk S)⟩ ≅ S) := by
      simpa [R] using Canon.IsIndFiniteSemisimple.nonempty_iso_rep S
    exact ⟨e.inv ≫ Sigma.ι R _, Canon.cofanProj (coproductIsCoproduct R) _ ≫ e.hom, by
      rw [Category.assoc]
      erw [← Category.assoc (Sigma.ι R _), Canon.inj_cofanProj_self]
      simp⟩
  refine ⟨∐ R, hg, hS, fun {X Y} f hf => ?_⟩
  obtain ⟨ι, s, c, hs, ⟨hc⟩, ⟨a⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  rw [← cancel_epi a.hom, comp_zero]
  refine Cofan.IsColimit.hom_ext hc _ _ fun j => ?_
  obtain ⟨i, p, hip⟩ := hS (s j) (hs j)
  rw [comp_zero, ← Category.id_comp (c.inj j ≫ a.hom ≫ f), ← hip]
  simp only [Category.assoc]
  rw [show p ≫ c.inj j ≫ a.hom ≫ f = (p ≫ c.inj j ≫ a.hom) ≫ f by simp, hf, comp_zero]

/-- A morphism whose composites with the morphisms out of a detecting object form a space of
dimension `n` is a sum of `n` morphisms factoring through it. -/
theorem exists_sum_of_generator {g : M}
    (hg : ∀ {X Y : M} (f : X ⟶ Y), (∀ h : g ⟶ X, h ≫ f = 0) → f = 0) {W W' : M} (f : W ⟶ W')
    [FiniteDimensional k (LinearMap.range (Linear.rightComp k g f))] :
    ∃ (a : Fin (Module.finrank k (LinearMap.range (Linear.rightComp k g f))) → (W ⟶ g))
      (p : Fin (Module.finrank k (LinearMap.range (Linear.rightComp k g f))) → (g ⟶ W')),
      f = ∑ i, a i ≫ p i := by
  let R := LinearMap.range (Linear.rightComp k g f)
  let b := Module.finBasis k R
  have := Abelian.hasFiniteBiproducts (C := M)
  let d : (⨁ fun _ : Fin (Module.finrank k R) => g) ⟶ W' := biproduct.desc fun i => (b i : g ⟶ W')
  have := Canon.IsIndFiniteSemisimple.projective k (Abelian.image d)
  let σ : Abelian.image d ⟶ _ := Projective.factorThru (𝟙 _) (Abelian.factorThruImage d)
  have hσ : σ ≫ Abelian.factorThruImage d = 𝟙 _ := Projective.factorThru_comp _ _
  obtain ⟨r, hr⟩ := Canon.IsIndFiniteSemisimple.exists_retraction_of_mono k (Abelian.image.ι d)
  let s := r ≫ σ
  have hs : d ≫ s ≫ d = d := by
    conv_rhs => rw [← Abelian.image.fac d]
    conv_lhs => rw [← Abelian.image.fac d]
    simp only [s, Category.assoc, reassoc_of% hσ, reassoc_of% hr]
  have hf : f ≫ (𝟙 W' - s ≫ d) = 0 := hg _ fun h => by
    obtain ⟨l, hl⟩ : ∃ l : g ⟶ ⨁ fun _ : Fin (Module.finrank k R) => g, h ≫ f = l ≫ d := by
      let y : R := ⟨h ≫ f, h, rfl⟩
      refine ⟨biproduct.lift fun i => b.repr y i • 𝟙 g, ?_⟩
      rw [biproduct.lift_desc]
      simp only [Linear.smul_comp, Category.id_comp]
      have hy := congrArg Subtype.val (b.sum_repr y)
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at hy
      exact hy.symm
    rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, hl, Category.assoc, hs, sub_self]
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hf
  refine ⟨fun i => f ≫ s ≫ biproduct.π _ i, fun i => (b i : g ⟶ W'), ?_⟩
  have hd : d = ∑ i, biproduct.π _ i ≫ (b i : g ⟶ W') := by simp [d, biproduct.desc_eq]
  conv_lhs => rw [hf, hd]
  simp only [Preadditive.comp_sum, Category.assoc]
  rfl

/-- A natural transformation out of a cocontinuous functor vanishes if it vanishes at an object
that has every simple object as a retract. -/
theorem natTrans_eq_zero_of_generator {E : Type u'} [Category.{v} E] [Preadditive E] {g : M}
    (hg : ∀ S : M, Simple S → ∃ (i : S ⟶ g) (p : g ⟶ S), i ≫ p = 𝟙 S) {F G : M ⥤ E}
    [PreservesColimitsOfSize.{v, v} F] (t : F ⟶ G) (ht : t.app g = 0) : t = 0 := by
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨ι, s, c, hs, ⟨hc⟩, ⟨a⟩⟩ :=
    Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  refine (cancel_epi (F.map a.hom)).1 ?_
  rw [t.naturality]
  change _ = F.map a.hom ≫ 0
  rw [comp_zero]
  refine (isColimitOfPreserves F hc).hom_ext fun j => ?_
  obtain ⟨i, p, hip⟩ := hg (s j.as) (hs j.as)
  change F.map (c.ι.app j) ≫ t.app c.pt ≫ G.map a.hom = F.map (c.ι.app j) ≫ 0
  rw [comp_zero]
  erw [t.naturality_assoc]
  have : t.app (s j.as) = 0 := by
    rw [← Category.id_comp (t.app (s j.as)), ← F.map_id, ← hip, F.map_comp, Category.assoc,
      t.naturality, ht, zero_comp, comp_zero]
  erw [this]
  exact zero_comp

end BraidedDualizability.ThreeCells
