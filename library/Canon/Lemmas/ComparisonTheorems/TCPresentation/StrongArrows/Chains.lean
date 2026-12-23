/-
Algebras of strong maps as chains of maps between algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.CoCartesian
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Families

/-!
# Algebras of strong maps as maps between algebras

An algebra of strong maps from `K` to `B` is a map from `K` to the algebras in `B`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.StrongArrows.toChains`: the map from `K` to the algebras.
* `ComparisonTheorems.TCPresentation.StrongArrows.toChains_evalVertex`: its values at the vertices.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

/-- A map from `K` to maps of algebras over the pointed finite sets, whose values at the vertices
come from `A`, is a family of strong maps. -/
theorem exists_strongFamily {A B D K N O T : SSet.{u}} {d : A ⟶ B} [Mono d] {p : B ⟶ NFin.{u}}
    (v₀ : K _⦋0⦌) {g : K ⊗ T ⟶ (ihom O).obj ((ihom D).obj B ⊗ N)} {t : D ⊗ O ⟶ NFin.{u}}
    (hg : family g ≫ (ihom _).map p = t ≫ MonoidalClosed.curry (snd (K ⊗ T) NFin.{u}))
    {c : K _⦋0⦌ → (T ⟶ (ihom O).obj ((ihom D).obj A ⊗ N))}
    (hc : ∀ v, lift (SSet.const v) (𝟙 T) ≫ g = c v ≫ (ihom O).map ((ihom D).map d ▷ N)) :
    ∃ h : T ⊗ (D ⊗ O) ⟶ (strongMaps d p K : SSet.{u}),
      strongMaps.family h = (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (family g) ∧
      h ≫ strongMaps.proj d p v₀ = snd _ _ ≫ t ∧
      ∀ v, h ≫ strongMaps.eval d p v = MonoidalClosed.uncurry (family (c v)) := by
  refine strongMaps.exists_hom v₀ _ _ ?_ _ fun v => ?_
  · rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, hg,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd]
    rfl
  · rw [← uncurry_family_comp_map, ← hc, uncurry_family_comp, ← Category.assoc]
    exact congrArg (· ≫ _) rfl

/-- A family of strong maps belongs to a power if its values at the vertices do. -/
theorem exists_strongPower {A B K O : SSet.{u}} {d : A ⟶ B} [Mono d] {p : B ⟶ NFin.{u}}
    {q : A ⟶ NFin.{u}} (hq : d ≫ p = q) (hp : IsCoCartesianFibration p)
    (hd : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌) {n : ℕ}
    {k : SegalGamma} {F : gammaUnder.{u}.obj (op k) ⊗ O ⟶ (strongMaps d p K : SSet.{u})}
    {t : O ⟶ NDelta.{u} n}
    (hF : F ≫ strongMaps.proj d p v₀ = gammaUnder.{u}.obj (op k) ◁ t ≫ gammaBase.{u} n k)
    (h : ∀ v, ∃ c, c ≫ (deltaPower q n k).ι =
      lift (MonoidalClosed.curry (F ≫ strongMaps.eval d p v)) t) :
    ∃ M, M ≫ (deltaPower (strongMaps.proj d p v₀) n k).ι = lift (MonoidalClosed.curry F) t := by
  subst hq
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  refine exists_hom_deltaPower hF fun o e =>
    strongMaps.isCoCartesianEdge_proj hp hd v₀ fun v => ?_
  obtain ⟨c, hc⟩ := h v
  exact isCoCartesianEdge_of_comp_ι hc o e

variable {A B K T : SSet.{u}} {d : A ⟶ B} {p : B ⟶ NFin.{u}} {v₀ : K _⦋0⦌} {n : ℕ}
  {k : SegalGamma} {I : Fin n → SimplexCategory}
  (R : ((ihom (NDelta.over.{u} I)).obj
    (deltaPower (strongMaps.proj d p v₀) n k : SSet.{u})).Subcomplex)

/-- The algebras of strong maps from `K` to `B`, as maps from `K` to the algebras in `B`. -/
noncomputable def toChains : (R : SSet.{u}) ⟶ (ihom K).obj ((ihom (NDelta.over.{u} I)).obj
    ((ihom (gammaUnder.{u}.obj (op k))).obj B ⊗ NDelta.{u} n)) :=
  MonoidalClosed.curry (ofFamily (MonoidalClosed.curry ((α_ _ _ _).hom ≫
    strongMaps.family (MonoidalClosed.uncurry (family (powerMaps R))))) (NDelta.overProj.{u} I))

variable {R}

/-- The chains of a family of algebras. -/
theorem comp_toChains (f : T ⟶ (R : SSet.{u})) :
    f ≫ toChains R = MonoidalClosed.curry (ofFamily (MonoidalClosed.curry ((α_ _ _ _).hom ≫
      strongMaps.family (MonoidalClosed.uncurry (family (f ≫ powerMaps R)))))
        (NDelta.overProj.{u} I)) := by
  rw [toChains, ← MonoidalClosed.curry_natural_left, comp_ofFamily_curry, uncurry_family_comp f,
    strongMaps.family_precomp, MonoidalCategory.associator_naturality_middle_assoc]

/-- The chains of algebras lie over the power of the base. -/
theorem curry_family_map
    (hR : R ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (strongMaps.proj d p v₀) n k)) :
    MonoidalClosed.curry ((α_ _ _ _).hom ≫
        strongMaps.family (MonoidalClosed.uncurry (family (powerMaps R)))) ≫ (ihom _).map p =
      (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k) ≫
        MonoidalClosed.curry (snd (K ⊗ (R : SSet.{u})) NFin.{u}) := by
  have h := family_comp_powerMaps_map hR (𝟙 _)
  rw [Category.id_comp] at h
  rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, Category.assoc,
    strongMaps.family_comp _ v₀, ← MonoidalClosed.uncurry_natural_right, h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  simp

/-- The value of the chains at a vertex is the value of the strong maps there. -/
theorem toChains_evalVertex [Mono d]
    (hR : R ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (strongMaps.proj d p v₀) n k))
    (v : K _⦋0⦌) : toChains R ≫ evalVertex _ v = powerMaps R ≫ (ihom (NDelta.over.{u} I)).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (strongMaps.eval d p v ≫ d) ▷ NDelta.{u} n) := by
  have h := ofFamily_family (powerMaps R) (NDelta.overProj.{u} I) (by
    have := uncurry_comp_powerMaps hR (𝟙 _)
    rwa [Category.id_comp] at this)
  rw [← MonoidalClosed.curry_uncurry (family (powerMaps R))] at h
  rw [comp_evalVertex, toChains, MonoidalClosed.uncurry_curry, comp_ofFamily_curry]
  refine Eq.trans ?_ ((ofFamily_curry_comp _ _ _).trans (congrArg (· ≫ _) h))
  refine congrArg (fun z => ofFamily (MonoidalClosed.curry z) _) ?_
  rw [← strongMaps.const_family, ← Category.assoc]
  exact congrArg (· ≫ _) rfl

end ComparisonTheorems.TCPresentation.StrongArrows
