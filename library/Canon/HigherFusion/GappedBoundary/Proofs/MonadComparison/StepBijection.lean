import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellComposites
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WitnessPaths

/-!
# Whiskering a class and composing it with a fixed one

Over a cell with two segments followed by one with two steps, the isomorphism of a class at the
whole is, between fixed isomorphisms, the image of that at the free step under "whisker, then
compose". So where this functor is fully faithful up to a natural endomorphism, the free class is
determined by the whole up to that endomorphism, and exists.

## Main results

* `HigherFusion.existsUnique_iso_map_comp`
* `HigherFusion.exists_whiskerComp_pairIso`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

/-- **Isomorphisms through a functor fully faithful up to a natural endomorphism.** If every map
between values is, preceded by `ε`, the image of exactly one map, every isomorphism between
conjugated values is, preceded by `ε`, that of exactly one isomorphism. -/
theorem existsUnique_iso_map_comp {C E : Type*} [Category C] [Category E] (G : C ⥤ E)
    (ε : 𝟭 E ⟶ 𝟭 E)
    (hG : ∀ (X Y : C) (g : G.obj X ⟶ G.obj Y),
      ∃! f : X ⟶ Y, ε.app (G.obj X) ≫ G.map f = ε.app (G.obj X) ≫ g)
    {P P' : C} {Q Q' : E} (k : Q ≅ G.obj P) (k' : G.obj P' ≅ Q') (g : Q ≅ Q') :
    ∃! θ : P ≅ P', ε.app Q ≫ k.hom ≫ G.map θ.hom ≫ k'.hom = ε.app Q ≫ g.hom := by
  have nat : ∀ {A B : E} (f : A ⟶ B), f ≫ ε.app B = ε.app A ≫ f := fun f => ε.naturality f
  let g' : G.obj P ⟶ G.obj P' := k.inv ≫ g.hom ≫ k'.inv
  let g'' : G.obj P' ⟶ G.obj P := k'.hom ≫ g.inv ≫ k.hom
  have key : ∀ f : P ⟶ P', ε.app Q ≫ k.hom ≫ G.map f ≫ k'.hom = ε.app Q ≫ g.hom ↔
      ε.app (G.obj P) ≫ G.map f = ε.app (G.obj P) ≫ g' := fun f => by
    rw [← cancel_epi k.hom, ← cancel_mono k'.hom]
    have r : ∀ u : G.obj P ⟶ Q', k.hom ≫ ε.app (G.obj P) ≫ u = ε.app Q ≫ k.hom ≫ u :=
      fun u => by rw [← Category.assoc, nat, Category.assoc]
    simp only [g', Category.assoc, r]
    simp
  obtain ⟨f, hf, huf⟩ := hG _ _ g'
  obtain ⟨f', hf', -⟩ := hG _ _ g''
  have one : ∀ {A B : C} (u : A ⟶ B) (v : B ⟶ A) (a : G.obj A ⟶ G.obj B) (b : G.obj B ⟶ G.obj A),
      a ≫ b = 𝟙 _ → ε.app _ ≫ G.map u = ε.app _ ≫ a → ε.app _ ≫ G.map v = ε.app _ ≫ b →
        u ≫ v = 𝟙 A := fun u v a b hab hu hv => by
    obtain ⟨w, -, hw⟩ := hG _ _ (𝟙 (G.obj _))
    refine (hw _ ?_).trans (hw _ ?_).symm
    · beta_reduce
      rw [G.map_comp, ← Category.assoc, hu, ← nat a, Category.assoc, hv, ← Category.assoc, nat a,
        Category.assoc, hab]
    · beta_reduce
      rw [G.map_id]
  refine ⟨⟨f, f', one f f' g' g'' (by simp [g', g'']) hf hf',
    one f' f g'' g' (by simp [g', g'']) hf' hf⟩, (key f).2 hf, fun θ hθ => ?_⟩
  exact Iso.ext (huf _ ((key _).1 hθ))

/-- A functor of two variables at a pair of maps, with the second variable last. -/
theorem map_mkHom_eq_sectL_comp {A B E : Type*} [Category A] [Category B] [Category E]
    (F : A × B ⥤ E) {a a' : A} {b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    F.map (Prod.mkHom f g) = (Prod.sectL A b ⋙ F).map f ≫ F.map (Prod.mkHom (𝟙 a') g) := by
  refine Eq.trans ?_ (F.map_comp _ _)
  exact congrArg F.map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)

section TwoSteps

variable {A B D K E : Type*} [Category A] [Category B] [Category D] [Category K] [Category E]

/-- Whiskering with a fixed value, then composing with a fixed value. -/
abbrev whiskerThen (Φ : A × B ⥤ D) (Ψ : D × K ⥤ E) (b : B) (d : K) : A ⥤ E :=
  (Prod.sectL A b ⋙ Φ) ⋙ Prod.sectL D d ⋙ Ψ

/-- Composites whose second factors are fixed isomorphisms factor through `whiskerThen`. -/
theorem exists_eq_map_whiskerThen (Φ : A × B ⥤ D) (Ψ : D × K ⥤ E) {a a' : A} {b b' : B}
    {t t' : D} {d d' : K} {u u' : E} (i : Φ.obj (a, b) ≅ t) (i' : Φ.obj (a', b') ≅ t')
    (j : Ψ.obj (t, d) ≅ u) (j' : Ψ.obj (t', d') ≅ u') (φ : b ≅ b') (χ : d ≅ d') :
    ∃ (k : u ≅ (whiskerThen Φ Ψ b d).obj a) (k' : (whiskerThen Φ Ψ b d).obj a' ≅ u'),
      ∀ (f : a ⟶ a') (g : t ⟶ t') (l : u ⟶ u'),
        g = i.inv ≫ Φ.map (Prod.mkHom f φ.hom) ≫ i'.hom →
          l = j.inv ≫ Ψ.map (Prod.mkHom g χ.hom) ≫ j'.hom →
            l = k.hom ≫ (whiskerThen Φ Ψ b d).map f ≫ k'.hom := by
  let R := Prod.sectL D d ⋙ Ψ
  refine ⟨j.symm ≪≫ R.mapIso i.symm,
    R.mapIso (Φ.mapIso ((Iso.refl a').prod φ) ≪≫ i') ≪≫ Ψ.mapIso ((Iso.refl t').prod χ) ≪≫ j',
    fun f g l hg hl => ?_⟩
  have key : ∀ {x₀ x₁ x₂ x₃ x₄ : D} {y₁ y₂ : E} (p : x₀ ⟶ x₁) (q : x₁ ⟶ x₂) (r : x₂ ⟶ x₃)
      (s : x₃ ⟶ x₄) (v : u ⟶ R.obj x₀) (m : R.obj x₄ ⟶ y₁) (n : y₁ ⟶ y₂),
      v ≫ (R.map (p ≫ (q ≫ r) ≫ s) ≫ m) ≫ n =
        (v ≫ R.map p) ≫ R.map q ≫ R.map (r ≫ s) ≫ m ≫ n :=
    fun p q r s v m n => by simp only [Functor.map_comp, Category.assoc]
  rw [hl, hg, map_mkHom_eq_sectL_comp, map_mkHom_eq_sectL_comp Φ]
  exact (key i.inv _ _ i'.hom j.inv _ j'.hom).trans (by
    simp only [Iso.trans_hom, Functor.mapIso_hom]; rfl)

end TwoSteps

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

-- Values on charts and arrow spaces agree only after unfolding the charts.
set_option maxHeartbeats 1000000 in
/-- **Whisker, then compose.** With classes fixed over the second segment and over the second
step, the isomorphism at the whole is the image of that at the free step between fixed
isomorphisms. -/
theorem exists_whiskerComp_pairIso (hX : ∀ k, SSet.KanComplex (X.obj k)) {x y z : X.Obj}
    (hxy : IsCompleteNFoldSegal (arrowsSpan x y).space)
    (hyz : IsCompleteNFoldSegal (arrowsSpan y z).space)
    (hxz : IsCompleteNFoldSegal (arrowsSpan x z).space)
    (hxyz : IsCompleteNFoldSegal (compsSpan x y z).space)
    (W : S.obj (op (biIndex 2 1))) (hW : IsOver μ ![x, y, z] W)
    (V : S.obj (op (biIndex 1 2))) (hV : IsOver μ ![x, z] V)
    {w₀ w₁ w₂ w₃ w₄ : S.obj (op (biIndex 1 1))}
    (d₀ : S.map (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op W = w₀)
    (d₁ : S.map (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op W = w₁)
    (d₂ : S.map (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op W = w₂)
    (f₂ : S.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op V = w₂)
    (f₃ : S.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op V = w₃)
    (f₄ : S.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op V = w₄)
    (h₀ : IsOver μ ![x, y] w₀) (h₁ : IsOver μ ![y, z] w₁) (h₂ : IsOver μ ![x, z] w₂)
    (h₃ : IsOver μ ![x, z] w₃) (h₄ : IsOver μ ![x, z] w₄)
    {p q : (compsSpan x y z).space.Obj}
    (hp : IsRow μ (compsSpan x y z) (S.map (biHom (K := biIndex 2 1) (𝟙 ⦋2⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op W) p)
    (hq : IsRow μ (compsSpan x y z) (S.map (biHom (K := biIndex 2 1) (𝟙 ⦋2⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op W) q)
    {A A' : (arrowsSpan x y).space.Obj} {B B' : (arrowsSpan y z).space.Obj}
    {E E' U : (arrowsSpan x z).space.Obj}
    (eA : objMap (compFirstMap x y z).spaceMap p = A)
    (eA' : objMap (compFirstMap x y z).spaceMap q = A')
    (eB : objMap (compSecondMap x y z).spaceMap p = B)
    (eB' : objMap (compSecondMap x y z).spaceMap q = B')
    (eE : objMap (compCompositeMap x y z).spaceMap p = E)
    (eE' : objMap (compCompositeMap x y z).spaceMap q = E')
    (hA : IsRow μ (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₀) A)
    (hA' : IsRow μ (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₀) A')
    (hB : IsRow μ (arrowsSpan y z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₁) B)
    (hB' : IsRow μ (arrowsSpan y z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₁) B')
    (hE : IsRow μ (arrowsSpan x z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₂) E)
    (hE' : IsRow μ (arrowsSpan x z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₂) E')
    (hE₃ : IsRow μ (arrowsSpan x z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₃) E')
    (hU : IsRow μ (arrowsSpan x z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₃) U)
    (hE₄ : IsRow μ (arrowsSpan x z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₄) E)
    (hU₄ : IsRow μ (arrowsSpan x z) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₄) U)
    (Φ : hoCat ((arrowsSpan x y).space.homSpace A A') ×
      hoCat ((arrowsSpan y z).space.homSpace B B') ⥤ hoCat ((arrowsSpan x z).space.homSpace E E'))
    (e : (hoCat.map (homSpaceMapOfEq (compFirstMap x y z).spaceMap eA eA')).prod'
      (hoCat.map (homSpaceMapOfEq (compSecondMap x y z).spaceMap eB eB')) ⋙ Φ ≅
        hoCat.map (homSpaceMapOfEq (compCompositeMap x y z).spaceMap eE eE'))
    (Ψ : hoCat ((arrowsSpan x z).space.homSpace E E') ×
      hoCat ((arrowsSpan x z).space.homSpace E' U) ⥤ hoCat ((arrowsSpan x z).space.homSpace E U))
    (e' : (hoCat.map ((arrowsSpan x z).space.compFirst E E' U)).prod'
      (hoCat.map ((arrowsSpan x z).space.compSecond E E' U)) ⋙ Ψ ≅
        hoCat.map ((arrowsSpan x z).space.compComposite E E' U))
    {c₁ c₃ : (cellClasses μ μ' h).obj (op (biIndex 1 1))}
    (hc₁ : (cellClassesπ μ μ' h).app _ c₁ = w₁) (hc₃ : (cellClassesπ μ μ' h).app _ c₃ = w₃) :
    ∃ (k : hoCat.mk (pairSelf μ μ' h (arrowsSpan x z) w₄ h₄ E U hE₄ hU₄) ≅
        (whiskerThen Φ Ψ (hoCat.mk (pairSelf μ μ' h (arrowsSpan y z) w₁ h₁ B B' hB hB'))
          (hoCat.mk (pairSelf μ μ' h (arrowsSpan x z) w₃ h₃ E' U hE₃ hU))).obj
            (hoCat.mk (pairSelf μ μ' h (arrowsSpan x y) w₀ h₀ A A' hA hA')))
      (k' : (whiskerThen Φ Ψ (hoCat.mk (pairSelf μ μ' h (arrowsSpan y z) w₁ h₁ B B' hB hB'))
          (hoCat.mk (pairSelf μ μ' h (arrowsSpan x z) w₃ h₃ E' U hE₃ hU))).obj
            (hoCat.mk (pairOther μ μ' h (arrowsSpan x y) w₀ h₀ A A' hA hA')) ≅
        hoCat.mk (pairOther μ μ' h (arrowsSpan x z) w₄ h₄ E U hE₄ hU₄)),
      ∀ (cW : (cellClasses μ μ' h).obj (op (biIndex 2 1)))
        (_ : (cellClassesπ μ μ' h).app _ cW = W)
        (cV : (cellClasses μ μ' h).obj (op (biIndex 1 2)))
        (_ : (cellClassesπ μ μ' h).app _ cV = V)
        (c₀ c₄ : (cellClasses μ μ' h).obj (op (biIndex 1 1)))
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op cW = c₀)
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op cW = c₁)
        (_ : (cellClasses μ μ' h).map
            (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op cV =
          (cellClasses μ μ' h).map (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op cW)
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op cV = c₃)
        (_ : (cellClasses μ μ' h).map
          (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op cV = c₄)
        (hc₀ : (cellClassesπ μ μ' h).app _ c₀ = w₀) (hc₄ : (cellClassesπ μ μ' h).app _ c₄ = w₄),
        (pairIso μ μ' h _ w₄ h₄ E U hE₄ hU₄ hxz c₄ hc₄).hom =
          k.hom ≫ (whiskerThen Φ Ψ
            (hoCat.mk (pairSelf μ μ' h (arrowsSpan y z) w₁ h₁ B B' hB hB'))
            (hoCat.mk (pairSelf μ μ' h (arrowsSpan x z) w₃ h₃ E' U hE₃ hU))).map
              (pairIso μ μ' h (arrowsSpan x y) w₀ h₀ A A' hA hA' hxy c₀ hc₀).hom ≫ k'.hom := by
  refine (exists_comap_pairIso μ μ' h (compFirstMap x y z) (compSecondMap x y z)
    (compCompositeMap x y z) hX hxyz hxy hyz hxz W hW p q hp hq d₀ d₁ d₂ h₀ h₁ h₂ eA eA' eB eB'
    eE eE' hA hA' hB hB' hE hE' Φ e).elim fun i H => H.elim fun i' keyΦ => ?_
  refine (exists_vcomp_pairIso μ μ' h hX hxz V hV f₂ f₃ f₄ h₂ h₃ h₄ hE hE' hE₃ hU hE₄ hU₄ Ψ
    e').elim fun j H => H.elim fun j' keyΨ => ?_
  refine (exists_eq_map_whiskerThen Φ Ψ i i' j j'
    (pairIso μ μ' h (arrowsSpan y z) w₁ h₁ B B' hB hB' hyz c₁ hc₁)
    (pairIso μ μ' h (arrowsSpan x z) w₃ h₃ E' U hE₃ hU hxz c₃ hc₃)).imp
    fun k H => H.imp fun k' key cW hcW cV hcV c₀ c₄ g₀ g₁ g₂ g₃ g₄ hc₀ hc₄ => ?_
  exact key _ _ _ (keyΦ cW hcW c₀ c₁ _ g₀ g₁ rfl hc₀ hc₁ (fillerClassesπ_map d₂ hcW))
    (keyΨ cV hcV _ c₃ c₄ g₂ g₃ g₄ (fillerClassesπ_map d₂ hcW) hc₃ hc₄)

end HigherFusion
