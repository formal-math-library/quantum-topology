import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.TensorCat.BimoduleBalanced

/-!
# Modules with a free generator along a monoidal functor

Let `ι : G ⥤ E` be monoidal, `m` an object of a left `E`-module `M` with `c ↦ ι c ⊙ₗ m` an
equivalence, and `n` an object of a module `N`. The functor sending `ι c ⊙ₗ m` to `ι c ⊙ₗ n`
commutes with the action through `ι`.

* `BraidedDualizability.LevelOne.exists_linearity_of_generators`: the isomorphisms and their laws.
-/

universe v u

namespace BraidedDualizability.LevelOne

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.OplaxLeftLinear Functor.LaxLeftLinear

open scoped MonoidalLeftAction

variable {E G M N : Type u} [Category.{v} E] [MonoidalCategory E] [Category.{v} G]
  [MonoidalCategory G] [Category.{v} M] [MonoidalLeftAction E M] [Category.{v} N]
  [MonoidalLeftAction E N] (ι : G ⥤ E) [ι.Monoidal]

/-- The functor `c ↦ ι c ⊙ₗ m`. -/
abbrev throughGenerator (m : M) : G ⥤ M :=
  ι ⋙ MonoidalLeftAction.actionRight E m

/-- The functor `c ↦ ι c ⊙ₗ m` is a module functor. -/
@[instance_reducible]
def throughGeneratorLinear (m : M) :
    letI := Canon.restrictLeftAction ι M
    (throughGenerator ι m).LeftLinear G :=
  letI := Canon.restrictLeftAction ι M
  TensorCat.leftLinearOfLineator (throughGenerator ι m)
    (fun c c' =>
      { hom := δ ι c c' ⊵ₗ m ≫ (αₗ (ι.obj c) (ι.obj c') m).hom
        inv := (αₗ (ι.obj c) (ι.obj c') m).inv ≫ μ ι c c' ⊵ₗ m
        hom_inv_id := by
          change (δ ι c c' ⊵ₗ m ≫ (αₗ (ι.obj c) (ι.obj c') m).hom) ≫
            (αₗ (ι.obj c) (ι.obj c') m).inv ≫ μ ι c c' ⊵ₗ m = 𝟙 (ι.obj (c ⊗ c') ⊙ₗ m)
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft,
            Functor.Monoidal.δ_μ, MonoidalLeftAction.id_actionHomLeft]
        inv_hom_id := by
          change ((αₗ (ι.obj c) (ι.obj c') m).inv ≫ μ ι c c' ⊵ₗ m) ≫ δ ι c c' ⊵ₗ m ≫
            (αₗ (ι.obj c) (ι.obj c') m).hom = 𝟙 (ι.obj c ⊙ₗ ι.obj c' ⊙ₗ m)
          rw [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.μ_δ,
            MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id] })
    (fun {c c'} f x => by
      change ι.map (f ▷ x) ⊵ₗ m ≫ δ ι c' x ⊵ₗ m ≫ _ = (_ ≫ _) ≫ ι.map f ⊵ₗ _
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← δ_natural_left,
        MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.whiskerRight_actionHomLeft]
      simp)
    (fun c {x x'} f => by
      change ι.map (c ◁ f) ⊵ₗ m ≫ δ ι c x' ⊵ₗ m ≫ _ = (_ ≫ _) ≫ ι.obj c ⊴ₗ ι.map f ⊵ₗ m
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← δ_natural_right,
        MonoidalLeftAction.comp_actionHomLeft_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft]
      simp)
    (fun c c' x => by
      change (δ ι (c ⊗ c') x ⊵ₗ m ≫ _) ≫ δ ι c c' ⊵ₗ (ι.obj x ⊙ₗ m) ≫ _ =
        ι.map (α_ c c' x).hom ⊵ₗ m ≫ (δ ι c (c' ⊗ x) ⊵ₗ m ≫ _) ≫
          ι.obj c ⊴ₗ (δ ι c' x ⊵ₗ m ≫ _)
      have h := congrArg (fun u => u ⊵ₗ m) (Functor.OplaxMonoidal.associativity ι c c' x)
      simp only [MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.whiskerRight_actionHomLeft,
        MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc] at h
      have h' := congrArg (· ≫ (αₗ (ι.obj c) (ι.obj c' ⊗ ι.obj x) m).hom ≫
        ι.obj c ⊴ₗ (αₗ (ι.obj c') (ι.obj x) m).hom) h
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        MonoidalLeftAction.associator_actionHom] at h'
      simp only [Category.assoc]
      exact h'.trans (congrArg (fun u => _ ≫ _ ≫ _ ≫ u)
        (MonoidalLeftAction.actionHomRight_comp _ _ _).symm))
    (fun x => by
      change (δ ι (𝟙_ G) x ⊵ₗ m ≫ _) ≫ η ι ⊵ₗ _ ≫ (λₗ _).hom = ι.map (λ_ x).hom ⊵ₗ m
      rw [Functor.Monoidal.map_leftUnitor]
      simp only [MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom,
        Category.assoc, Iso.inv_hom_id_assoc])

/-- **The functor carrying a generator to an object commutes with the action.** -/
theorem exists_linearity_of_generators (m : M) (n : N)
    [(throughGenerator ι m).IsEquivalence] :
    ∃ φ : ∀ c x, ((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj (ι.obj c ⊙ₗ x) ≅
        ι.obj c ⊙ₗ ((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj x,
      (∀ {c c' : G} (f : c ⟶ c') (x : M),
        ((throughGenerator ι m).inv ⋙ throughGenerator ι n).map (ι.map f ⊵ₗ x) ≫ (φ c' x).hom =
          (φ c x).hom ≫
            ι.map f ⊵ₗ ((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj x) ∧
      (∀ (c : G) {x x' : M} (g : x ⟶ x'),
        ((throughGenerator ι m).inv ⋙ throughGenerator ι n).map (ι.obj c ⊴ₗ g) ≫ (φ c x').hom =
          (φ c x).hom ≫
            ι.obj c ⊴ₗ ((throughGenerator ι m).inv ⋙ throughGenerator ι n).map g) ∧
      (∀ c c' x, (φ (c ⊗ c') x).hom ≫
          δ ι c c' ⊵ₗ ((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj x ≫
          (αₗ (ι.obj c) (ι.obj c')
            (((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj x)).hom =
        ((throughGenerator ι m).inv ⋙ throughGenerator ι n).map
            (δ ι c c' ⊵ₗ x ≫ (αₗ (ι.obj c) (ι.obj c') x).hom) ≫
          (φ c (ι.obj c' ⊙ₗ x)).hom ≫ ι.obj c ⊴ₗ (φ c' x).hom) ∧
      ∀ x, (φ (𝟙_ G) x).hom ≫
          η ι ⊵ₗ ((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj x ≫
          (λₗ (((throughGenerator ι m).inv ⋙ throughGenerator ι n).obj x)).hom =
        ((throughGenerator ι m).inv ⋙ throughGenerator ι n).map (η ι ⊵ₗ x ≫ (λₗ x).hom) := by
  let A₁ := Canon.restrictLeftAction ι M
  let A₂ := Canon.restrictLeftAction ι N
  let _ : (throughGenerator ι m).asEquivalence.functor.LeftLinear G := throughGeneratorLinear ι m
  let _ : (throughGenerator ι m).inv.LeftLinear G :=
    TensorCat.inverseLeftLinear (throughGenerator ι m).asEquivalence
  let _ : (throughGenerator ι n).LeftLinear G := throughGeneratorLinear ι n
  let H := (throughGenerator ι m).inv
  let Φ := throughGenerator ι n
  refine ⟨fun c x => Φ.mapIso (Functor.LeftLinear.μₗIso H c x).symm ≪≫
    (Functor.LeftLinear.μₗIso Φ c (H.obj x)).symm, fun {c c'} f x => ?_, fun c {x x'} g => ?_,
    fun c c' x => ?_, fun x => ?_⟩
  · change Φ.map (H.map (f ⊵ₗ x)) ≫ Φ.map (δₗ H c' x) ≫ δₗ Φ c' (H.obj x) =
      (Φ.map (δₗ H c x) ≫ δₗ Φ c (H.obj x)) ≫ f ⊵ₗ Φ.obj (H.obj x)
    rw [← Φ.map_comp_assoc, δₗ_naturality_left, Φ.map_comp_assoc, δₗ_naturality_left,
      Category.assoc]
  · change Φ.map (H.map (c ⊴ₗ g)) ≫ Φ.map (δₗ H c x') ≫ δₗ Φ c (H.obj x') =
      (Φ.map (δₗ H c x) ≫ δₗ Φ c (H.obj x)) ≫ c ⊴ₗ Φ.map (H.map g)
    rw [← Φ.map_comp_assoc, δₗ_naturality_right, Φ.map_comp_assoc, δₗ_naturality_right,
      Category.assoc]
  · change (Φ.map (δₗ H (c ⊗ c') x) ≫ δₗ Φ (c ⊗ c') (H.obj x)) ≫ (αₗ c c' (Φ.obj (H.obj x))).hom =
      Φ.map (H.map (αₗ c c' x).hom) ≫ (Φ.map (δₗ H c (c' ⊙ₗ x)) ≫ δₗ Φ c (H.obj (c' ⊙ₗ x))) ≫
        c ⊴ₗ (Φ.map (δₗ H c' x) ≫ δₗ Φ c' (H.obj x))
    rw [Category.assoc, δₗ_associativity, ← Φ.map_comp_assoc, δₗ_associativity]
    simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% (δₗ_naturality_right Φ c (δₗ H c' x))]
  · change (Φ.map (δₗ H (𝟙_ G) x) ≫ δₗ Φ (𝟙_ G) (H.obj x)) ≫ (λₗ (Φ.obj (H.obj x))).hom =
      Φ.map (H.map (λₗ x).hom)
    rw [Category.assoc, δₗ_unitality_hom, ← Φ.map_comp, δₗ_unitality_hom]

end BraidedDualizability.LevelOne
