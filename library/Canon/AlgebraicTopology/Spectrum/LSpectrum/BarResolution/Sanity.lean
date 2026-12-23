import Canon.AlgebraicTopology.Spectrum.LSpectrum.BarResolution
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Comma.Arrow

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.Monad.TwoSidedBar

variable {C : Type u} [Category.{v} C] {T : Monad C} {X : T.Algebra}
  (B : T.TwoSidedBar X T.toRightModule)

/-- `d₀ s₋₁ = 1` on `B_q(S, S, R)` (left unit law of the monad). -/
theorem extraDegeneracy_δ_zero (q : ℕ) :
    B.extraDegeneracy q ≫ B.toSimplicialObject.δ 0 = 𝟙 _ := by
  rw [extraDegeneracy, B.δ_eq]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, T.left_unit_assoc, Iso.hom_inv_id]

/-- `s₋₁` is compatible with the augmentation, `d₁ s₋₁ = η_R ε` on `B₀ = S R`. -/
theorem extraDegeneracy_δ_one :
    B.extraDegeneracy 0 ≫ B.toSimplicialObject.δ 1 =
      B.augmentation ≫ T.η.app X.A ≫ (B.iso 0).inv := by
  rw [B.δ_eq, extraDegeneracy, augmentation]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  exact congrArg ((B.iso 0).hom ≫ ·) (T.η.naturality_assoc X.a (B.iso 0).inv).symm

/-- `ε η_R = 1`, so `R` is a retract of `B₀(S, S, R)` (the bottom of the contraction). -/
theorem η_augmentation : T.η.app X.A ≫ (B.iso 0).inv ≫ B.augmentation = 𝟙 X.A := by
  rw [augmentation]
  erw [Iso.inv_hom_id_assoc]
  exact X.unit

/-- The augmentation coequalizes `d₀, d₁ : B₁ ⟶ B₀` (associativity of the action `ξ`). -/
theorem δ_augmentation :
    B.toSimplicialObject.δ 0 ≫ B.augmentation = B.toSimplicialObject.δ 1 ≫ B.augmentation := by
  rw [B.δ_eq, B.δ_eq, augmentation]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg ((B.iso 1).hom ≫ ·) X.assoc

/-- The augmentation `ε = ξ` takes the same value on every vertex of every simplex (the
compatibility Mathlib's `SimplicialObject.augment` asks for).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.1.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, bar
construction B(Ψ,C,X), after (8.5); Ramero, ∞-Categories and Homotopical Algebra.
Catalogue: ht-def-two-sided-monadic-bar-construction. -/
theorem map_augmentation (i : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ i) :
    B.toSimplicialObject.map g₁.op ≫ B.augmentation =
      B.toSimplicialObject.map g₂.op ≫ B.augmentation := by
  have key (a b : Fin (i.len + 1)) (hab : a ≤ b) :
      B.toSimplicialObject.map (SimplexCategory.const ⦋0⦌ i a).op ≫ B.augmentation =
        B.toSimplicialObject.map (SimplexCategory.const ⦋0⦌ i b).op ≫ B.augmentation := by
    rw [show SimplexCategory.const ⦋0⦌ i a =
        SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe a b hab from
          SimplexCategory.Hom.ext_zero_left _ _,
      show SimplexCategory.const ⦋0⦌ i b =
        SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe a b hab from
          SimplexCategory.Hom.ext_zero_left _ _,
      op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) B.δ_augmentation.symm
  rw [SimplexCategory.eq_const_of_zero g₁, SimplexCategory.eq_const_of_zero g₂]
  rcases le_total (g₁.toOrderHom 0) (g₂.toOrderHom 0) with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

/-- For `F = T` acting on itself, the face `dᵢ` of `B_*(T, T, X)` is the tail face
`Tᵏ⁺² X ⟶ Tᵏ⁺¹ X`.
See more: May, The geometry of iterated loop spaces, Construction 9.6.
Catalogue: ht-def-two-sided-monadic-bar-construction. -/
theorem barFace_eq (n : ℕ) (i : Fin (n + 2)) :
    T.barFace X T.toRightModule n i = T.barTailFace X (n + 1) i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- `B_*(T, T, X)` augmented by `ε = ξ` is a resolution of `X`: `s' = η_X` and
`s = s₋₁ = η_{B_q}` form an extra degeneracy (Mathlib's), at every level. -/
def augmentedExtraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy
      (B.toSimplicialObject.augment X.A B.augmentation B.map_augmentation) where
  s' := T.η.app X.A ≫ (B.iso 0).inv
  s := B.extraDegeneracy
  s'_comp_ε := by
    rw [SimplicialObject.augment_hom_zero]
    exact (Category.assoc _ _ _).trans B.η_augmentation
  s₀_comp_δ₁ := by
    rw [SimplicialObject.augment_hom_zero]
    exact B.extraDegeneracy_δ_one
  s_comp_δ₀ := B.extraDegeneracy_δ_zero
  s_comp_δ n i := by
    change B.extraDegeneracy (n + 1) ≫ B.toSimplicialObject.δ i.succ =
      B.toSimplicialObject.δ i ≫ B.extraDegeneracy n
    rw [extraDegeneracy, extraDegeneracy, B.δ_eq, B.δ_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [barFace_eq, barFace_eq]
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (T.η.naturality_assoc (T.barTailFace X (n + 1) i) _).symm
  s_comp_σ n i := by
    change B.extraDegeneracy n ≫ B.toSimplicialObject.σ i.succ =
      B.toSimplicialObject.σ i ≫ B.extraDegeneracy (n + 1)
    rw [extraDegeneracy, extraDegeneracy, B.σ_eq, B.σ_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (T.η.naturality_assoc (T.map (T.barTailDegeneracy X n i)) _).symm

end CategoryTheory.Monad.TwoSidedBar

namespace CategoryTheory.SimplicialObject

/-- `E_•` constant at the arrow `∅ ⟶ ∗`, a pair `(∗, ∅)` with its subobject. -/
abbrev emptyPair : Arrow (Type) := Arrow.mk (TypeCat.ofHom fun x : PEmpty => x.elim :
  PEmpty ⟶ PUnit)

/-- Degenerate case: a constant `E_•` realized as itself, every point inclusion the identity,
arises pointwise. -/
theorem arisesPointwise_const :
    ArisesPointwise Arrow.rightFunc ((Functor.const _).obj emptyPair) emptyPair
      (fun _ _ => 𝟙 _) := by
  intro F f
  refine ⟨fun ⟨g, hg⟩ _ _ => ⟨g, hg.trans (Category.id_comp f).symm⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := h 0 (Classical.arbitrary _)
  exact ⟨g, hg.trans (Category.id_comp f)⟩

/-- Non-instance: giving the realization the larger structure `(∗, ∗)` (not generated by the
pointwise `(∗, ∅)`) does not arise pointwise: `1 : ∗ ⟶ ∗` is pointwise a map of pairs
`(∗, ∅) ⟶ (∗, ∅)` but not a map `(∗, ∗) ⟶ (∗, ∅)`. -/
theorem not_arisesPointwise_full :
    ¬ ArisesPointwise Arrow.rightFunc ((Functor.const _).obj emptyPair) (Arrow.mk (𝟙 PUnit))
      (fun _ _ => 𝟙 _) := by
  intro h
  obtain ⟨g, _⟩ :=
    (h emptyPair (𝟙 _)).2 fun _ _ => ⟨𝟙 _, ConcreteCategory.hom_ext _ _ fun _ => rfl⟩
  exact (g.left PUnit.unit).elim

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Comonad

variable {D : Type u} [Category.{v} D] {G : Comonad D}

/-- `Gᵏ 1 = 1`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, B_q(Ψ,C,X)
and (8.5).
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
theorem barObjMap_id (X : D) (k : ℕ) : G.barObjMap (𝟙 X) k = 𝟙 _ := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg G.map ih).trans (G.map_id _)

/-- `Gᵏ (f ≫ g) = Gᵏ f ≫ Gᵏ g`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, B_q(Ψ,C,X)
and (8.5).
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
theorem barObjMap_comp {X X' X'' : D} (f : X ⟶ X') (g : X' ⟶ X'') (k : ℕ) :
    G.barObjMap (f ≫ g) k = G.barObjMap f k ≫ G.barObjMap g k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg G.map ih).trans (G.map_comp _ _)

/-- The map of bar resolutions over the identity of `X` is the identity. -/
theorem BarResolution.map_id {X : D} (B : G.BarResolution X) : B.map B (𝟙 X) = 𝟙 _ := by
  ext n
  simp only [BarResolution.map, barObjMap_id, Category.id_comp, Iso.hom_inv_id,
    NatTrans.id_app]

/-- The map of bar resolutions over `f ≫ g` is the composite of the maps over `f` and `g`. -/
theorem BarResolution.map_comp {X X' X'' : D} (B : G.BarResolution X)
    (B' : G.BarResolution X') (B'' : G.BarResolution X'') (f : X ⟶ X') (g : X' ⟶ X'') :
    B.map B'' (f ≫ g) = B.map B' f ≫ B'.map B'' g := by
  ext n
  simp only [BarResolution.map, barObjMap_comp, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_assoc]

end CategoryTheory.Comonad

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C]

/-- The degenerate realization of simplicial objects, evaluation at level `0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, B_q(Ψ,C,X)
and (8.5).
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
abbrev evalZero (C : Type u) [Category.{v} C] : SimplicialObject C ⥤ C :=
  (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋0⦌)

/-- At level `0`, the realized levelwise structure maps are the structure map of `E₀`. -/
theorem evalZero_map_counit {T : Monad C} (E : SimplicialObject T.Algebra) :
    (evalZero C).map (((SimplicialObject.whiskering _ _).map
      (Functor.whiskerRight T.adj.counit T.forget)).app E) = (E _⦋0⦌).a := by
  simp only [SimplicialObject.whiskering, adj_counit]
  rfl

/-- The degenerate lift to simplicial `T`-algebras, evaluation at level `0`, with the
identity comparison `κ = 1` (the carrier is inhabited).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, B_q(Ψ,C,X)
and (8.5).
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
def AlgebraRealization.levelZero (T : Monad C) : T.AlgebraRealization (evalZero C) (𝟙 _) where
  η_κ _ := by
    erw [NatTrans.id_app, Category.comp_id]
    exact (Category.id_comp _).symm
  μ_κ _ := by
    erw [NatTrans.id_app, NatTrans.id_app, T.map_id, Category.comp_id, Category.id_comp,
      Category.id_comp]
    rfl
  functor := evalZero T.Algebra
  iso := Iso.refl _
  a_eq E := by
    erw [T.map_id, Category.id_comp, Category.id_comp, Category.comp_id, evalZero_map_counit]
    rfl

/-- The degenerate lift for the identity monad on types, realization at level `0`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, B_q(Ψ,C,X)
and (8.5).
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
def AlgebraRealization.levelZeroId :
    (Monad.id (Type u)).AlgebraRealization (evalZero (Type u)) (𝟙 _) :=
  AlgebraRealization.levelZero _

/-- Degenerate case, structure map: realizing at level `0` with the identity comparison `κ = 1`,
the structure map of `UR` is carried by `UR ≅ B₀(T, T, R) ≅ T R` to the multiplication `μ_R`. -/
theorem AlgebraRealization.barResolution_a_eq {T : Monad C}
    (L : T.AlgebraRealization (evalZero C) (𝟙 _)) {R : T.Algebra} (B : T.adj.BarResolution R) :
    (L.barResolution B).a ≫ (L.iso.app B.toAugmented.left).hom ≫ (B.iso 0).hom.f =
      T.map ((L.iso.app B.toAugmented.left).hom ≫ (B.iso 0).hom.f) ≫ T.μ.app R.A := by
  have hE : (L.functor.obj B.toAugmented.left).a =
      (T.map (L.iso.app _).hom ≫ (B.toAugmented.left _⦋0⦌).a) ≫ (L.iso.app _).inv := by
    have h := L.a_eq B.toAugmented.left
    erw [NatTrans.id_app, Category.id_comp, evalZero_map_counit] at h
    exact h.trans (Category.assoc _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (B.iso 0).hom.f) ((Iso.eq_comp_inv _).1 hE)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (T.map (L.iso.app _).hom ≫ ·) (B.iso 0).hom.h.symm).trans
          (T.map_comp_assoc _ _ _).symm)))

/-- Degenerate case: realizing at level `0` with the identity comparison `κ = 1`, `UR` is the
free `T`-algebra `T R`, as `T`-algebras (not only on underlying objects). -/
theorem AlgebraRealization.nonempty_barResolution_iso_free {T : Monad C}
    (L : T.AlgebraRealization (evalZero C) (𝟙 _)) {R : T.Algebra} (B : T.adj.BarResolution R) :
    Nonempty (L.barResolution B ≅ T.free.obj R.A) :=
  ⟨Algebra.isoMk (L.iso.app B.toAugmented.left ≪≫ T.forget.mapIso (B.iso 0))
    (L.barResolution_a_eq B).symm⟩

/-- The level-`0` lift exists, and for it `UR ≅ T R` as `T`-algebras. -/
theorem AlgebraRealization.levelZero_barResolution_iso_free (T : Monad C) {R : T.Algebra}
    (B : T.adj.BarResolution R) :
    Nonempty ((AlgebraRealization.levelZero T).barResolution B ≅ T.free.obj R.A) :=
  (AlgebraRealization.levelZero T).nonempty_barResolution_iso_free B

/-- At the level-`0` lift with `κ = 1`, the structure map of `UR` is carried by
`UR ≅ B₀(T, T, R) ≅ T R` to the multiplication `μ_R`. -/
theorem AlgebraRealization.levelZero_barResolution_a_eq (T : Monad C) {R : T.Algebra}
    (B : T.adj.BarResolution R) :
    ((AlgebraRealization.levelZero T).barResolution B).a ≫
        ((AlgebraRealization.levelZero T).iso.app B.toAugmented.left).hom ≫ (B.iso 0).hom.f =
      T.map (((AlgebraRealization.levelZero T).iso.app B.toAugmented.left).hom ≫
        (B.iso 0).hom.f) ≫ T.μ.app R.A :=
  (AlgebraRealization.levelZero T).barResolution_a_eq B

/-- `U` preserves identities: `U 1_R = 1_{UR}` (for the same bar resolution `B` of `R`). -/
theorem AlgebraRealization.barResolutionMap_id {T : Monad C} {real : SimplicialObject C ⥤ C}
    {κ : ((SimplicialObject.whiskering _ _).obj T.forget ⋙ real) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ real}
    (L : T.AlgebraRealization real κ) {R : T.Algebra} (B : T.adj.BarResolution R) :
    L.barResolutionMap (𝟙 R) B B = 𝟙 _ :=
  (congrArg L.functor.map B.map_id).trans (L.functor.map_id _)

/-- `U` preserves composition: `U (f ≫ g) = U f ≫ U g`. -/
theorem AlgebraRealization.barResolutionMap_comp {T : Monad C}
    {real : SimplicialObject C ⥤ C}
    {κ : ((SimplicialObject.whiskering _ _).obj T.forget ⋙ real) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ real}
    (L : T.AlgebraRealization real κ) {R R' R'' : T.Algebra} (f : R ⟶ R') (g : R' ⟶ R'')
    (B : T.adj.BarResolution R) (B' : T.adj.BarResolution R')
    (B'' : T.adj.BarResolution R'') :
    L.barResolutionMap (f ≫ g) B B'' = L.barResolutionMap f B B' ≫ L.barResolutionMap g B' B'' :=
  (congrArg L.functor.map (B.map_comp B' B'' f g)).trans (L.functor.map_comp _ _)

/-- The carrier pins the structure: two lifts of the same realization `real` with the same
comparison `κ` give `UR`'s that are isomorphic as `T`-algebras (by the identity on `real`). -/
theorem AlgebraRealization.nonempty_barResolution_iso {T : Monad C}
    {real : SimplicialObject C ⥤ C}
    {κ : ((SimplicialObject.whiskering _ _).obj T.forget ⋙ real) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ real}
    (L L' : T.AlgebraRealization real κ) {R : T.Algebra} (B : T.adj.BarResolution R) :
    Nonempty (L.barResolution B ≅ L'.barResolution B) := by
  have key {A A' P Q : C} (i : A ≅ Q) (i' : A' ≅ Q) (Y₁ : T.obj Q ⟶ P) (Y₂ : P ⟶ Q)
      (a : T.obj A ⟶ A) (a' : T.obj A' ⟶ A') (ha : a = T.map i.hom ≫ Y₁ ≫ Y₂ ≫ i.inv)
      (ha' : a' = T.map i'.hom ≫ Y₁ ≫ Y₂ ≫ i'.inv) :
      T.map (i ≪≫ i'.symm).hom ≫ a' = a ≫ (i ≪≫ i'.symm).hom := by
    subst ha ha'
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← T.map_comp_assoc i'.inv, Iso.inv_hom_id, T.map_id, Category.id_comp]
  let E := B.toAugmented.left
  exact ⟨Algebra.isoMk (L.iso.app E ≪≫ (L'.iso.app E).symm)
    (key (L.iso.app E) (L'.iso.app E) (κ.app E)
      (real.map (((SimplicialObject.whiskering _ _).map
        (Functor.whiskerRight T.adj.counit T.forget)).app E) :
          real.obj (E ⋙ T.forget ⋙ T.toFunctor) ⟶ real.obj (E ⋙ T.forget))
      _ _ (L.a_eq E) (L'.a_eq E))⟩

/-- Degenerate case: realizing pairs at level `0` with the identity comparison `κ = 1`,
`(UR; UM)` is the free `S[1]`-algebra on `(R; M)`. -/
theorem PairMonad.nonempty_barResolution_iso_free {D : Type u} [Category.{v} D]
    {S : Monad C} (P : S.PairMonad D)
    (L : P.toMonad.AlgebraRealization (evalZero (C × D)) (𝟙 _)) {RM : P.toMonad.Algebra}
    (B : P.toMonad.adj.BarResolution RM) :
    Nonempty (P.barResolution L B ≅ P.toMonad.free.obj RM.A) :=
  L.nonempty_barResolution_iso_free B

/-- Degenerate case, second coordinate: with `κ = 1`, the action on `UM` is carried by
`(UR; UM) ≅ S[1](R; M)` to the second coordinate of the multiplication of `S[1]` (the free
action on `(R; M)`). -/
theorem PairMonad.barResolution_a_snd {D : Type u} [Category.{v} D] {S : Monad C}
    (P : S.PairMonad D) (L : P.toMonad.AlgebraRealization (evalZero (C × D)) (𝟙 _))
    {RM : P.toMonad.Algebra} (B : P.toMonad.adj.BarResolution RM) :
    (P.barResolution L B).a.2 ≫ ((L.iso.app B.toAugmented.left).hom ≫ (B.iso 0).hom.f).2 =
      (P.toMonad.map ((L.iso.app B.toAugmented.left).hom ≫ (B.iso 0).hom.f)).2 ≫
        (P.toMonad.μ.app RM.A).2 :=
  (Prod.ext_iff.1 (L.barResolution_a_eq B)).2

/-- At the level-`0` lift of pairs with `κ = 1`, `(UR; UM)` is the free `S[1]`-algebra on
`(R; M)`. -/
theorem PairMonad.levelZero_barResolution_iso_free {D : Type u} [Category.{v} D]
    {S : Monad C} (P : S.PairMonad D) {RM : P.toMonad.Algebra}
    (B : P.toMonad.adj.BarResolution RM) :
    Nonempty (P.barResolution (AlgebraRealization.levelZero P.toMonad) B ≅
      P.toMonad.free.obj RM.A) :=
  P.nonempty_barResolution_iso_free (AlgebraRealization.levelZero P.toMonad) B

/-- At the level-`0` lift of pairs with `κ = 1`, the action on `UM` is carried by
`(UR; UM) ≅ S[1](R; M)` to the second coordinate of the multiplication of `S[1]`. -/
theorem PairMonad.levelZero_barResolution_a_snd {D : Type u} [Category.{v} D] {S : Monad C}
    (P : S.PairMonad D) {RM : P.toMonad.Algebra} (B : P.toMonad.adj.BarResolution RM) :
    (P.barResolution (AlgebraRealization.levelZero P.toMonad) B).a.2 ≫
        (((AlgebraRealization.levelZero P.toMonad).iso.app B.toAugmented.left).hom ≫
          (B.iso 0).hom.f).2 =
      (P.toMonad.map (((AlgebraRealization.levelZero P.toMonad).iso.app
          B.toAugmented.left).hom ≫ (B.iso 0).hom.f)).2 ≫ (P.toMonad.μ.app RM.A).2 :=
  P.barResolution_a_snd (AlgebraRealization.levelZero P.toMonad) B

/-- `U` on pairs preserves identities. -/
theorem PairMonad.barResolutionMap_id {D : Type u} [Category.{v} D] {S : Monad C}
    (P : S.PairMonad D) {real : SimplicialObject (C × D) ⥤ C × D}
    {κ : ((SimplicialObject.whiskering _ _).obj P.toMonad.forget ⋙ real) ⋙ P.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P.toMonad.forget ⋙ P.toMonad.toFunctor) ⋙ real}
    (L : P.toMonad.AlgebraRealization real κ) {RM : P.toMonad.Algebra}
    (B : P.toMonad.adj.BarResolution RM) :
    P.barResolutionMap L (𝟙 RM) B B = 𝟙 _ :=
  L.barResolutionMap_id B

/-- `U` on pairs preserves composition. -/
theorem PairMonad.barResolutionMap_comp {D : Type u} [Category.{v} D] {S : Monad C}
    (P : S.PairMonad D) {real : SimplicialObject (C × D) ⥤ C × D}
    {κ : ((SimplicialObject.whiskering _ _).obj P.toMonad.forget ⋙ real) ⋙ P.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P.toMonad.forget ⋙ P.toMonad.toFunctor) ⋙ real}
    (L : P.toMonad.AlgebraRealization real κ) {RM RM' RM'' : P.toMonad.Algebra}
    (f : RM ⟶ RM') (g : RM' ⟶ RM'') (B : P.toMonad.adj.BarResolution RM)
    (B' : P.toMonad.adj.BarResolution RM') (B'' : P.toMonad.adj.BarResolution RM'') :
    P.barResolutionMap L (f ≫ g) B B'' =
      P.barResolutionMap L f B B' ≫ P.barResolutionMap L g B' B'' :=
  L.barResolutionMap_comp f g B B' B''

end CategoryTheory.Monad

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (𝕃 : LinearIsometriesMonad.{u, v} U)

/-- Every weak equivalence of `𝕃`-spectra (on underlying spectra) becomes invertible in
`hS[𝕃]`. -/
theorem LSpectrum.isIso_Q_map {M N : LSpectrum 𝕃} (f : M ⟶ N)
    (hf : Spectrum.IsWeakEquivalence f.f) : IsIso ((LSpectrum.weakEquivalences 𝕃).Q.map f) :=
  MorphismProperty.Q_inverts _ _ hf

/-- Identities are weak equivalences of `𝕃`-spectra (the class is not empty). -/
theorem LSpectrum.id_mem_weakEquivalences (M : LSpectrum 𝕃) :
    LSpectrum.weakEquivalences 𝕃 (𝟙 M) := fun _ _ _ =>
  Function.bijective_iff_has_inverse.2 ⟨id, fun y => Quotient.inductionOn' y fun _ => rfl,
    fun y => Quotient.inductionOn' y fun _ => rfl⟩

/-- Weak equivalences of `𝕃`-spectra contain the identities and are closed under composition
(functoriality of `π_k` at each level). -/
theorem LSpectrum.weakEquivalences_isMultiplicative :
    (LSpectrum.weakEquivalences 𝕃).IsMultiplicative where
  id_mem M := LSpectrum.id_mem_weakEquivalences 𝕃 M
  comp_mem f g hf hg V k x := by
    have e : Prespectrum.Hom.mapHomotopyGroup (f ≫ g).f.hom V (Fin k) x _ rfl =
        Prespectrum.Hom.mapHomotopyGroup g.f.hom V (Fin k) _ _ rfl ∘
          Prespectrum.Hom.mapHomotopyGroup f.f.hom V (Fin k) x _ rfl :=
      funext fun q => Quotient.inductionOn q fun _ => rfl
    exact e ▸ (hg V k _).comp (hf V k x)

end CoordinateFree
