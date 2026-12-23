import Canon.CobordismGeneral.Algebras.Proofs.AdjointComponents
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints

/-!
# Pseudofunctors into the homotopy bicategory of a marked space

Functors from the categories of morphisms of a bicategory to the categories of edges of a marked
space, with comparisons of units and composites that are natural in both variables, form a
pseudofunctor as soon as the associators and unitors can be read in simplices: each associator
in some simplex over the three morphisms, each unitor in some simplex with a degenerate side.
Such a pseudofunctor with local equivalences identifies the existence of adjoints on both sides.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.MarkedComparison`
* `CobordismLurie.HomotopyBicategory.MarkedComparison.pseudofunctor`
* `CobordismLurie.HomotopyBicategory.MarkedComparison.exists_leftAdjoint_iff`,
  `exists_rightAdjoint_iff`
* `CobordismLurie.HomotopyBicategory.MarkedComparison.exists_isAdjointPair_left_of_π₀_iff`,
  `exists_isAdjointPair_right_of_π₀_iff`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart HigherCat.AdmitsAdjoints

namespace CobordismLurie.HomotopyBicategory

open scoped Bicategory

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S}

/-- Functors on morphisms into the edges of a marked space with comparisons of units and
composites that are natural and read associators and unitors in simplices. -/
structure MarkedComparison (B : Type u) [Bicategory.{u, u} B] (h : IsMarked σ) where
  /-- The mark of an object. -/
  obj : B → MarkedBicat h
  /-- The functors on morphisms. -/
  hom (a b : B) : (a ⟶ b) ⥤ MarkedArr h (obj a) (obj b)
  /-- The comparison of units. -/
  unit (a : B) : (hom a a).obj (𝟙 a) ≅ idArr (obj a)
  /-- The comparison of composites. -/
  comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (hom a c).obj (f ≫ g) ≅ compArr ((hom a b).obj f) ((hom b c).obj g)
  /-- The comparison of composites is natural in the second morphism. -/
  comp_left {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (ψ : g ⟶ g') :
    (hom a c).map (f ◁ ψ) ≫ (comp f g').hom =
      (comp f g).hom ≫ horCell (𝟙 ((hom a b).obj f).point) ((hom b c).map ψ)
  /-- The comparison of composites is natural in the first morphism. -/
  comp_right {a b c : B} {f f' : a ⟶ b} (φ : f ⟶ f') (g : b ⟶ c) :
    (hom a c).map (φ ▷ g) ≫ (comp f' g).hom =
      (comp f g).hom ≫ horCell ((hom a b).map φ) (𝟙 ((hom b c).obj g).point)
  /-- Over some simplex the two bracketings are joined by the associator. -/
  associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    ∃ (N : ℕ) (ω : levelPoint W N) (i j l m : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)
      (hlm : l ≤ m) (α : h.isPinned.Cell (edgeOf W ω i j) ((hom a b).obj f).edge)
      (β : h.isPinned.Cell (edgeOf W ω j l) ((hom b c).obj g).edge)
      (γ : h.isPinned.Cell (edgeOf W ω l m) ((hom c d).obj k).edge)
      (θ : h.isPinned.Cell (edgeOf W ω i m) ((hom a d).obj ((f ≫ g) ≫ k)).edge), IsIso θ ∧
      θ ≫ (comp (f ≫ g) k).hom ≫ horCell (comp f g).hom (𝟙 ((hom c d).obj k).point) =
        bracket (hij.trans hjl) hlm (bracket hij hjl α β) γ ∧
      θ ≫ (hom a d).map (Bicategory.associator f g k).hom ≫ (comp f (g ≫ k)).hom ≫
          horCell (𝟙 ((hom a b).obj f).point) (comp g k).hom =
        bracket hij (hjl.trans hlm) α (bracket hjl hlm β γ)
  /-- Over some simplex the bracketing with a left unit is the left unitor. -/
  leftUnitor {a b : B} (f : a ⟶ b) :
    ∃ (N : ℕ) (ω : levelPoint W N) (i l : Fin (N + 1)) (hil : i ≤ l)
      (hi : markAt σ ω i = (obj a).mark)
      (θ : h.isPinned.Cell (edgeOf W ω i l) ((hom a b).obj (𝟙 a ≫ f)).edge), IsIso θ ∧
      θ ≫ (comp (𝟙 a) f).hom ≫ horCell (unit a).hom (𝟙 ((hom a b).obj f).point) =
        bracket le_rfl hil (unitCell ω i hi) (θ ≫ (hom a b).map (Bicategory.leftUnitor f).hom)
  /-- Over some simplex the bracketing with a right unit is the right unitor. -/
  rightUnitor {a b : B} (f : a ⟶ b) :
    ∃ (N : ℕ) (ω : levelPoint W N) (i l : Fin (N + 1)) (hil : i ≤ l)
      (hl : markAt σ ω l = (obj b).mark)
      (θ : h.isPinned.Cell (edgeOf W ω i l) ((hom a b).obj (f ≫ 𝟙 b)).edge), IsIso θ ∧
      θ ≫ (comp f (𝟙 b)).hom ≫ horCell (𝟙 ((hom a b).obj f).point) (unit b).hom =
        bracket hil le_rfl (θ ≫ (hom a b).map (Bicategory.rightUnitor f).hom) (unitCell ω l hl)

namespace MarkedComparison

variable {h : IsMarked σ} {B : Type u} [Bicategory.{u, u} B] (M : MarkedComparison B h)

/-- The comparison turns associators into associators. -/
theorem map_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    (M.comp (f ≫ g) k).hom ≫ horCell (M.comp f g).hom (𝟙 ((M.hom c d).obj k).point) ≫
        (assocIso ((M.hom a b).obj f) ((M.hom b c).obj g) ((M.hom c d).obj k)).hom =
      (M.hom a d).map (α_ f g k).hom ≫ (M.comp f (g ≫ k)).hom ≫
        horCell (𝟙 ((M.hom a b).obj f).point) (M.comp g k).hom := by
  obtain ⟨N, ω, i, j, l, m, hij, hjl, hlm, α, β, γ, θ, _, h₁, h₂⟩ := M.associator f g k
  rw [← cancel_epi θ]
  refine Eq.trans ?_ h₂.symm
  rw [← bracket_bracket_associator, ← h₁]
  simp only [Category.assoc]
  rfl

/-- The comparison turns left unitors into left unitors. -/
theorem map_leftUnitor {a b : B} (f : a ⟶ b) :
    (M.comp (𝟙 a) f).hom ≫ horCell (M.unit a).hom (𝟙 ((M.hom a b).obj f).point) ≫
        (leftUnitorIso ((M.hom a b).obj f)).hom = (M.hom a b).map (λ_ f).hom := by
  obtain ⟨N, ω, i, l, hil, hi, θ, _, e⟩ := M.leftUnitor f
  rw [← cancel_epi θ]
  conv_rhs => rw [← bracket_leftUnitor hil hi (θ ≫ (M.hom a b).map (λ_ f).hom), ← e]
  simp only [Category.assoc]
  rfl

/-- The comparison turns right unitors into right unitors. -/
theorem map_rightUnitor {a b : B} (f : a ⟶ b) :
    (M.comp f (𝟙 b)).hom ≫ horCell (𝟙 ((M.hom a b).obj f).point) (M.unit b).hom ≫
        (rightUnitorIso ((M.hom a b).obj f)).hom = (M.hom a b).map (ρ_ f).hom := by
  obtain ⟨N, ω, i, l, hil, hl, θ, _, e⟩ := M.rightUnitor f
  rw [← cancel_epi θ]
  conv_rhs => rw [← bracket_rightUnitor hil hl (θ ≫ (M.hom a b).map (ρ_ f).hom), ← e]
  simp only [Category.assoc]
  rfl

/-- The edge of a morphism, as a morphism of the bicategory of edges. -/
noncomputable abbrev edge {a b : B} (f : a ⟶ b) : M.obj a ⟶ M.obj b := (M.hom a b).obj f

/-- The comparison of associators, solved for the image of the associator. -/
theorem map_associator_eq {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    (M.hom a d).map (α_ f g k).hom = (M.comp (f ≫ g) k).hom ≫ (M.comp f g).hom ▷ M.edge k ≫
      (α_ (M.edge f) (M.edge g) (M.edge k)).hom ≫ M.edge f ◁ (M.comp g k).inv ≫
      (M.comp f (g ≫ k)).inv := by
  have e : (M.comp (f ≫ g) k).hom ≫ (M.comp f g).hom ▷ M.edge k ≫
      (α_ (M.edge f) (M.edge g) (M.edge k)).hom =
      (M.hom a d).map (α_ f g k).hom ≫ (M.comp f (g ≫ k)).hom ≫ M.edge f ◁ (M.comp g k).hom :=
    M.map_associator f g k
  let F : M.obj a ⟶ M.obj b := M.edge f
  let Z : M.edge (g ≫ k) ≅ M.edge g ≫ M.edge k := M.comp g k
  let Q : M.edge (f ≫ g ≫ k) ≅ F ≫ M.edge (g ≫ k) := M.comp f (g ≫ k)
  have hZ : F ◁ Z.hom ≫ F ◁ Z.inv = 𝟙 (F ≫ M.edge (g ≫ k)) :=
    (Bicategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (F ◁ ·) Z.hom_inv_id).trans (Bicategory.whiskerLeft_id _ _))
  calc
    (M.hom a d).map (α_ f g k).hom = ((M.hom a d).map (α_ f g k).hom ≫ Q.hom ≫ F ◁ Z.hom) ≫
        F ◁ Z.inv ≫ Q.inv := by
      rw [Category.assoc, Category.assoc, reassoc_of% hZ, Iso.hom_inv_id, Category.comp_id]
    _ = ((M.comp (f ≫ g) k).hom ≫ (M.comp f g).hom ▷ M.edge k ≫
        (α_ (M.edge f) (M.edge g) (M.edge k)).hom) ≫ F ◁ Z.inv ≫ Q.inv :=
      congrArg (· ≫ _) e.symm
    _ = _ := (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

/-- The pseudofunctor of a comparison. -/
noncomputable def pseudofunctor : Pseudofunctor B (MarkedBicat h) where
  obj := M.obj
  map {a b} f := (M.hom a b).obj f
  map₂ {a b} _ _ φ := (M.hom a b).map φ
  map₂_id {a b} f := (M.hom a b).map_id f
  map₂_comp {a b} _ _ _ φ ψ := (M.hom a b).map_comp φ ψ
  mapId := M.unit
  mapComp f g := M.comp f g
  map₂_whisker_left {a b c} f g g' ψ := by
    have e := M.comp_left f ψ
    rw [← Iso.eq_comp_inv] at e
    exact e.trans (Category.assoc _ _ _)
  map₂_whisker_right {a b c} f f' φ g := by
    have e := M.comp_right φ g
    rw [← Iso.eq_comp_inv] at e
    exact e.trans (Category.assoc _ _ _)
  map₂_associator f g k := M.map_associator_eq f g k
  map₂_left_unitor f := (M.map_leftUnitor f).symm
  map₂_right_unitor f := (M.map_rightUnitor f).symm

variable [∀ a b : B, (M.hom a b).IsEquivalence]

instance (a b : B) : (M.pseudofunctor.mapFunctor a b).IsEquivalence :=
  inferInstanceAs (M.hom a b).IsEquivalence

/-- A morphism has a left adjoint exactly when its edge has one. -/
theorem exists_leftAdjoint_iff {a b : B} (g : b ⟶ a) :
    (∃ l : M.obj a ⟶ M.obj b, Nonempty (Bicategory.Adjunction l ((M.hom b a).obj g))) ↔
      ∃ l : a ⟶ b, Nonempty (Bicategory.Adjunction l g) :=
  exists_leftAdjoint_map_iff M.pseudofunctor

/-- A morphism has a right adjoint exactly when its edge has one. -/
theorem exists_rightAdjoint_iff {a b : B} (f : a ⟶ b) :
    (∃ r : M.obj b ⟶ M.obj a, Nonempty (Bicategory.Adjunction ((M.hom a b).obj f) r)) ↔
      ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r) :=
  exists_rightAdjoint_map_iff M.pseudofunctor

end MarkedComparison

section Pair

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

namespace MarkedComparison

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {B : Type u} [Bicategory.{u, u} B] (M : MarkedComparison B (isMarked_pinned hrows hcols))
  [∀ a b : B, (M.hom a b).IsEquivalence]
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

include hc₁ hc₂ in
/-- An edge in the component of the image of a morphism has a left adjoint exactly when the
morphism has one. -/
theorem exists_isAdjointPair_left_of_π₀_iff {a b : B} (f : a ⟶ b) {e : levelPoint Y 1}
    (he : SSet.π₀.mk e = SSet.π₀.mk (mapPoint (pinnedι Y) (MarkedArr.edge ((M.hom a b).obj f)))) :
    (∃ l, IsAdjointPair Y l e) ↔ ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f) := by
  refine Iff.trans ?_ ((exists_isAdjointPair_left_iff (hrows := hrows) (hcols := hcols) hc₁ hc₂
    (M.edge f)).trans (M.exists_leftAdjoint_iff f))
  exact ⟨CobordismGeneral.Algebras.exists_isAdjointPair_left_of_π₀_eq (𝟙 Y) hc₁ he,
    CobordismGeneral.Algebras.exists_isAdjointPair_left_of_π₀_eq (𝟙 Y) hc₁ he.symm⟩

include hc₁ hc₂ in
/-- An edge in the component of the image of a morphism has a right adjoint exactly when the
morphism has one. -/
theorem exists_isAdjointPair_right_of_π₀_iff {a b : B} (f : a ⟶ b) {e : levelPoint Y 1}
    (he : SSet.π₀.mk e = SSet.π₀.mk (mapPoint (pinnedι Y) (MarkedArr.edge ((M.hom a b).obj f)))) :
    (∃ r, IsAdjointPair Y e r) ↔ ∃ r : b ⟶ a, Nonempty (Bicategory.Adjunction f r) := by
  refine Iff.trans ?_ ((exists_isAdjointPair_right_iff (hrows := hrows) (hcols := hcols) hc₁ hc₂
    (M.edge f)).trans (M.exists_rightAdjoint_iff f))
  exact ⟨CobordismGeneral.Algebras.exists_isAdjointPair_right_of_π₀_eq (𝟙 Y) hc₁ he,
    CobordismGeneral.Algebras.exists_isAdjointPair_right_of_π₀_eq (𝟙 Y) hc₁ he.symm⟩

end MarkedComparison

end Pair

end CobordismLurie.HomotopyBicategory
