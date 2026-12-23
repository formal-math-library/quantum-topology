import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Maps of fibres along cocartesian arrows

Let `ι` and `κ` be models of the fibres of `π` over `R` and `S`, and `e`, `e'` arrows between
them over `f : R ⟶ S`, the first strongly cocartesian.  A map `g` of the sources in the first
fibre has exactly one map of the targets in the second that makes a square with it.  With
transport along `f`, given as a functor with natural strongly cocartesian arrows, that map is the
transport of `g` between the comparisons, so it is additive when transport is.

## Main definitions and results

* `CategoryTheory.Functor.IsFibreModel.squareMap`: the map of the targets.
* `CategoryTheory.Functor.IsFibreModel.squareMap_squareMap`: squares compose.
* `CategoryTheory.Functor.IsFibreModel.exists_comparison`: comparison with transport.
* `CategoryTheory.Functor.IsFibreModel.squareMap_eq`: the map through transport.
* `CategoryTheory.Functor.IsFibreModel.squareMap_add`: additivity.
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace CategoryTheory.Functor.IsFibreModel

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {π : 𝒳 ⥤ 𝒮}
  {R S : 𝒮} {A : Type u₃} [Category.{v₃} A] {ι : A ⥤ 𝒳} {B : Type u₄}
  [Category.{v₄} B] {κ : B ⥤ 𝒳} (hι : π.IsFibreModel R ι) (hκ : π.IsFibreModel S κ)
  {a a' : A} {b b' : B} (e : ι.obj a ⟶ κ.obj b) (e' : ι.obj a' ⟶ κ.obj b')

include hι hκ in
/-- A map of the sources has one map of the targets completing the square. -/
theorem existsUnique_square (f : R ⟶ S) [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
    (g : a ⟶ a') : ∃! g' : b ⟶ b', ι.map g ≫ e' = e ≫ κ.map g' := by
  have := hι.isHomLift g
  obtain ⟨g', hg'⟩ := hκ.exists_map_eq
    (Functor.IsCocartesian.map π f e (ι.map g ≫ e')) inferInstance
  have hfac : e ≫ κ.map g' = ι.map g ≫ e' := by rw [hg', Functor.IsCocartesian.fac]
  refine ⟨g', hfac.symm, fun g'' h => hκ.map_injective ?_⟩
  have := hκ.isHomLift g'
  have := hκ.isHomLift g''
  exact Functor.IsCocartesian.ext π f e _ _ (h.symm.trans hfac.symm)

/-- The map of the targets of two arrows over `f` given by a map of their sources. -/
noncomputable def squareMap (f : R ⟶ S) [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
    (g : a ⟶ a') : b ⟶ b' :=
  (hι.existsUnique_square hκ e e' f g).choose

/-- The square commutes. -/
theorem map_comp_eq (f : R ⟶ S) [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
    (g : a ⟶ a') :
    ι.map g ≫ e' = e ≫ κ.map (hι.squareMap hκ e e' f g) :=
  (hι.existsUnique_square hκ e e' f g).choose_spec.1

/-- The square determines the map of the targets. -/
theorem squareMap_eq_of_square (f : R ⟶ S) [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
    {g : a ⟶ a'} {g' : b ⟶ b'} (h : ι.map g ≫ e' = e ≫ κ.map g') :
    hι.squareMap hκ e e' f g = g' :=
  ((hι.existsUnique_square hκ e e' f g).choose_spec.2 g' h).symm

/-- The map of a composite, through a further strongly cocartesian arrow in the middle. -/
theorem squareMap_comp (f : R ⟶ S) [π.IsStronglyCocartesian f e] {a'' : A} {b'' : B}
    (e'' : ι.obj a'' ⟶ κ.obj b'') [π.IsStronglyCocartesian f e'] [π.IsHomLift f e'']
    (g : a ⟶ a') (g' : a' ⟶ a'') :
    hι.squareMap hκ e e'' f (g ≫ g') =
      hι.squareMap hκ e e' f g ≫ hι.squareMap hκ e' e'' f g' :=
  hι.squareMap_eq_of_square hκ e e'' f (by
    rw [Functor.map_comp, Category.assoc, hι.map_comp_eq hκ e' e'' f g',
      ← Category.assoc, hι.map_comp_eq hκ e e' f g, Category.assoc, Functor.map_comp])

/-- Squares over composable morphisms compose. -/
theorem squareMap_squareMap (f : R ⟶ S) [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
    {T : 𝒮} {f' : S ⟶ T} {f'' : R ⟶ T}
    {C : Type u₅} [Category.{v₅} C] {ν : C ⥤ 𝒳} (hν : π.IsFibreModel T ν) {c c' : C}
    (d : κ.obj b ⟶ ν.obj c) (d' : κ.obj b' ⟶ ν.obj c') [π.IsStronglyCocartesian f' d]
    [π.IsHomLift f' d'] (h : ι.obj a ⟶ ν.obj c) (h' : ι.obj a' ⟶ ν.obj c')
    [π.IsStronglyCocartesian f'' h] [π.IsHomLift f'' h'] (he : e ≫ d = h) (he' : e' ≫ d' = h')
    (g : a ⟶ a') :
    hι.squareMap hν h h' f'' g =
      hκ.squareMap hν d d' f' (hι.squareMap hκ e e' f g) :=
  hι.squareMap_eq_of_square hν h h' f'' (by
    rw [← he', ← Category.assoc, hι.map_comp_eq hκ e e' f g, Category.assoc,
      hκ.map_comp_eq hν d d' f', ← Category.assoc, he])

variable (f : R ⟶ S) {G : A ⥤ B} (τ : ∀ y, ι.obj y ⟶ κ.obj (G.obj y))
  [∀ y, π.IsStronglyCocartesian f (τ y)]
  (hτ : ∀ {y y' : A} (m : y ⟶ y'), ι.map m ≫ τ y' = τ y ≫ κ.map (G.map m))

include hκ in
/-- A strongly cocartesian arrow out of `a` is the one of transport followed by an
isomorphism. -/
theorem exists_comparison [π.IsStronglyCocartesian f e] :
    ∃ c : G.obj a ≅ b, τ a ≫ κ.map c.hom = e := by
  let i := Functor.IsCocartesian.codomainUniqueUpToIso π f (τ a) e
  obtain ⟨m, hm⟩ := hκ.exists_map_eq i.hom
    (inferInstanceAs (π.IsHomLift (𝟙 S) (Functor.IsCocartesian.map π f (τ a) e)))
  obtain ⟨n, hn⟩ := hκ.exists_map_eq i.inv
    (inferInstanceAs (π.IsHomLift (𝟙 S) (Functor.IsCocartesian.map π f e (τ a))))
  refine ⟨⟨m, n, hκ.map_injective ?_, hκ.map_injective ?_⟩, ?_⟩
  · rw [Functor.map_comp, hm, hn, i.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hn, hm, i.inv_hom_id, CategoryTheory.Functor.map_id]
  · rw [hm]
    exact Functor.IsCocartesian.fac π f (τ a) e

omit [∀ y, π.IsStronglyCocartesian f (τ y)] in
include hτ in
/-- The map of the targets is the transport between two comparisons. -/
theorem squareMap_eq [π.IsStronglyCocartesian f e] [π.IsHomLift f e'] (c : G.obj a ≅ b)
    (hc : τ a ≫ κ.map c.hom = e) (d : G.obj a' ⟶ b')
    (hd : τ a' ≫ κ.map d = e') (g : a ⟶ a') :
    hι.squareMap hκ e e' f g = c.inv ≫ G.map g ≫ d :=
  hι.squareMap_eq_of_square hκ e e' f (by
    rw [← hd, ← Category.assoc, hτ, ← hc, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, Iso.hom_inv_id_assoc])

include hτ in
/-- The map of the targets is additive in the map of the sources if transport is. -/
theorem squareMap_add [π.IsStronglyCocartesian f e] [π.IsHomLift f e']
    [Preadditive A] [Preadditive B] [G.Additive] (g g' : a ⟶ a') :
    hι.squareMap hκ e e' f (g + g') =
      hι.squareMap hκ e e' f g + hι.squareMap hκ e e' f g' := by
  obtain ⟨c, hc⟩ := hκ.exists_comparison e f τ
  obtain ⟨d, hd⟩ := hκ.exists_map_eq (Functor.IsCocartesian.map π f (τ a') e') inferInstance
  have hd' : τ a' ≫ κ.map d = e' := by rw [hd, Functor.IsCocartesian.fac]
  simp only [hι.squareMap_eq hκ e e' f τ hτ c hc d hd', G.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

end CategoryTheory.Functor.IsFibreModel
