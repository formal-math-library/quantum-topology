/-
Products of families along a continuous functor of two variables.
-/
import Canon.InfinityCat.FinPointedSmash
import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveMember
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# Products of families

A continuous functor of two variables that keeps embeddings disjoint in each of them takes two
families to the family of the values at the pairs of their members, numbered lexicographically.
This is a map of operadic nerves over the smash product of pointed finite sets.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.PairingData`: the functor of two variables.
* `FieldTheoryResults.DefectTriple.PairingData.famHom`: the product of two morphisms of families.
* `FieldTheoryResults.DefectTriple.PairingData.nerveProd`: the map of operadic nerves, with
  `FieldTheoryResults.DefectTriple.PairingData.nerveProd_comp_proj`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.OperadicNerve ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {D : Type (u + 1)} [Category.{u} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  {E : Type (u + 1)} [Category.{u} E] [∀ X Y : E, TopologicalSpace (X ⟶ Y)]

/-- A continuous functor of two variables that takes injective maps to injective ones and keeps
disjointness in each variable. -/
structure PairingData (U : C ⥤ Type u) (U' : D ⥤ Type u) (W : E ⥤ Type u) where
  /-- The value at two objects. -/
  obj : C → D → E
  /-- The value at two morphisms. -/
  map : ∀ {a a' : C} {b b' : D}, (a ⟶ a') → (b ⟶ b') → (obj a b ⟶ obj a' b')
  /-- Identities go to the identity. -/
  map_id : ∀ (a : C) (b : D), map (𝟙 a) (𝟙 b) = 𝟙 (obj a b)
  /-- Composites go to composites. -/
  map_comp : ∀ {a a' a'' : C} {b b' b'' : D} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b''), map (f ≫ f') (g ≫ g') = map f g ≫ map f' g'
  /-- The value is continuous. -/
  continuous_map : ∀ (a a' : C) (b b' : D),
    Continuous fun p : (a ⟶ a') × (b ⟶ b') => map p.1 p.2
  /-- Injective maps go to injective maps. -/
  injective_map : ∀ {a a' : C} {b b' : D} (f : a ⟶ a') (g : b ⟶ b'),
    Function.Injective (U.map f) → Function.Injective (U'.map g) →
      Function.Injective (W.map (map f g))
  /-- Disjointness in either variable gives disjointness. -/
  disjoint_map : ∀ {a₁ a₂ a' : C} {b₁ b₂ b' : D} (f₁ : a₁ ⟶ a') (f₂ : a₂ ⟶ a') (g₁ : b₁ ⟶ b')
    (g₂ : b₂ ⟶ b'), (Disjoint (Set.range (U.map f₁)) (Set.range (U.map f₂)) ∨
      Disjoint (Set.range (U'.map g₁)) (Set.range (U'.map g₂))) →
      Disjoint (Set.range (W.map (map f₁ g₁))) (Set.range (W.map (map f₂ g₂)))

namespace PairingData

variable {U : C ⥤ Type u} {U' : D ⥤ Type u} {W : E ⥤ Type u}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {hE : ∀ X Y Z : E, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (P : PairingData U U' W)

/-- The value at the members with two numbers. -/
abbrev member (X : Fam U hC) (Y : Fam U' hD) (q : Fin X.1 × Fin Y.1) : E :=
  P.obj (X.2 q.1) (Y.2 q.2)

/-- The family of the values at the pairs of members. -/
def famObj (X : Fam U hC) (Y : Fam U' hD) : Fam W hE :=
  ⟨X.1 * Y.1, fun z => P.member X Y (finProdFinEquiv.symm z)⟩

variable {X X' X'' : Fam U hC} {Y Y' Y'' : Fam U' hD}

/-- The value at the components of a pair of members. -/
def slot (F : X ⟶ X') (G : Y ⟶ Y') (q : Fin X.1 × Fin Y.1) :
    PUnit.{u + 1} ⊕ (Σ z' : Fin (X'.1 * Y'.1),
      (P.member X Y q ⟶ (P.famObj (hE := hE) X' Y').2 z')) :=
  match F.1 q.1, G.1 q.2 with
  | Sum.inr r, Sum.inr s => Sum.inr ⟨finProdFinEquiv (r.1, s.1), P.map r.2 s.2 ≫
      eqToHom (congrArg (P.member X' Y') (finProdFinEquiv.symm_apply_apply (r.1, s.1)).symm)⟩
  | _, _ => Sum.inl PUnit.unit

/-- The value at two kept members. -/
theorem slot_of_eq {F : X ⟶ X'} {G : Y ⟶ Y'} {q : Fin X.1 × Fin Y.1} {j : Fin X'.1}
    {b : Fin Y'.1} {f : X.2 q.1 ⟶ X'.2 j} {g : Y.2 q.2 ⟶ Y'.2 b}
    (hF : F.1 q.1 = Sum.inr ⟨j, f⟩) (hG : G.1 q.2 = Sum.inr ⟨b, g⟩) :
    P.slot (hE := hE) F G q = Sum.inr ⟨finProdFinEquiv (j, b), P.map f g ≫
      eqToHom (congrArg (P.member X' Y') (finProdFinEquiv.symm_apply_apply (j, b)).symm)⟩ := by
  simp [slot, hF, hG]

/-- The components of a kept pair. -/
theorem exists_of_slot_eq_inr {F : X ⟶ X'} {G : Y ⟶ Y'} {q : Fin X.1 × Fin Y.1}
    {z' : Fin (X'.1 * Y'.1)} {φ : P.member X Y q ⟶ (P.famObj (hE := hE) X' Y').2 z'}
    (h : P.slot (hE := hE) F G q = Sum.inr ⟨z', φ⟩) :
    ∃ (j : Fin X'.1) (b : Fin Y'.1) (f : X.2 q.1 ⟶ X'.2 j) (g : Y.2 q.2 ⟶ Y'.2 b)
      (hz : (j, b) = finProdFinEquiv.symm z'), F.1 q.1 = Sum.inr ⟨j, f⟩ ∧
        G.1 q.2 = Sum.inr ⟨b, g⟩ ∧ φ = P.map f g ≫ eqToHom (congrArg (P.member X' Y') hz) := by
  rcases hF : F.1 q.1 with u | ⟨j, f⟩
  · simp [slot, hF] at h
  · rcases hG : G.1 q.2 with u | ⟨b, g⟩
    · simp [slot, hF, hG] at h
    · rw [P.slot_of_eq hF hG] at h
      obtain ⟨rfl, hφ⟩ := Sigma.mk.inj (Sum.inr.inj h)
      exact ⟨j, b, f, g, (finProdFinEquiv.symm_apply_apply (j, b)).symm, rfl, rfl,
        (eq_of_heq hφ).symm⟩

omit [∀ X Y : E, TopologicalSpace (X ⟶ Y)] in
/-- The underlying map of a morphism followed by a transport is injective if that of the
morphism is. -/
theorem injective_comp_eqToHom {a b b' : E} {φ : a ⟶ b} (h : b = b')
    (hφ : Function.Injective (W.map φ)) : Function.Injective (W.map (φ ≫ eqToHom h)) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id]

omit [∀ X Y : E, TopologicalSpace (X ⟶ Y)] in
/-- Transporting two disjoint morphisms keeps them disjoint. -/
theorem disjoint_comp_eqToHom {a₁ a₂ b b' : E} {φ₁ : a₁ ⟶ b} {φ₂ : a₂ ⟶ b} (h : b = b')
    (hd : Disjoint (Set.range (W.map φ₁)) (Set.range (W.map φ₂))) :
    Disjoint (Set.range (W.map (φ₁ ≫ eqToHom h))) (Set.range (W.map (φ₂ ≫ eqToHom h))) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id, Category.comp_id]

/-- The product of two morphisms of families. -/
def famHom (F : X ⟶ X') (G : Y ⟶ Y') : P.famObj (hE := hE) X Y ⟶ P.famObj X' Y' :=
  ⟨fun z => P.slot F G (finProdFinEquiv.symm z), fun z z' φ h => by
    obtain ⟨j, b, f, g, hz, hF, hG, rfl⟩ := P.exists_of_slot_eq_inr h
    exact injective_comp_eqToHom _ (P.injective_map f g (F.2.1 _ _ f hF) (G.2.1 _ _ g hG)),
  fun z₁ z₂ z' φ₁ φ₂ hne h₁ h₂ => by
    obtain ⟨j, b, f₁, g₁, hz, hF₁, hG₁, rfl⟩ := P.exists_of_slot_eq_inr h₁
    obtain ⟨j', b', f₂, g₂, hz', hF₂, hG₂, rfl⟩ := P.exists_of_slot_eq_inr h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hz'.trans hz.symm)
    refine disjoint_comp_eqToHom (congrArg (P.member X' Y') hz) (P.disjoint_map f₁ f₂ g₁ g₂ ?_)
    by_cases hi : (finProdFinEquiv.symm z₁).1 = (finProdFinEquiv.symm z₂).1
    · refine Or.inr (G.2.2 _ _ _ g₁ g₂ (fun ha => hne ?_) hG₁ hG₂)
      exact finProdFinEquiv.symm.injective (Prod.ext hi ha)
    · exact Or.inl (F.2.2 _ _ _ f₁ f₂ hi hF₁ hF₂)⟩

/-- Composing a kept pair with a product. -/
theorem compComponent_inr_slot {Z Z' : Fam U hC} {T T' : Fam U' hD}
    {q : Fin Z'.1 × Fin T'.1} {z' : Fin (Z'.1 * T'.1)} (hz : q = finProdFinEquiv.symm z')
    (H : Z' ⟶ X'') (K : T' ⟶ Y'') {z : Fin (Z.1 * T.1)}
    (φ : (P.famObj (hE := hE) Z T).2 z ⟶ P.member Z' T' q) :
    Fam.compComponent (Sum.inr ⟨z', φ ≫ eqToHom (congrArg (P.member Z' T') hz)⟩ :
        Fam.Component (P.famObj (hE := hE) Z T) (P.famObj Z' T') z) (P.famHom H K).1 =
      (Sum.map id (Sigma.map id fun _ ψ => φ ≫ ψ) (P.slot (hE := hE) H K q) :
        Fam.Component (P.famObj (hE := hE) Z T) (P.famObj X'' Y'') z) := by
  subst hz
  rcases hq : P.slot (hE := hE) H K (finProdFinEquiv.symm z') with u | ⟨w, ψ⟩
  · simp [Fam.compComponent, famHom, hq]
    rfl
  · simp [Fam.compComponent, famHom, hq]
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg (φ ≫ ·) (Category.id_comp ψ))))

/-- The product of the identities is the identity. -/
theorem famHom_id (X : Fam U hC) (Y : Fam U' hD) :
    P.famHom (hE := hE) (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  refine Subtype.ext (funext fun z => ?_)
  change P.slot (hE := hE) (𝟙 X) (𝟙 Y) (finProdFinEquiv.symm z) = _
  rw [P.slot_of_eq (F := 𝟙 X) (G := 𝟙 Y) (q := finProdFinEquiv.symm z) rfl rfl]
  have key : ∀ (q : Fin X.1 × Fin Y.1) (z : Fin (X.1 * Y.1)) (hz : finProdFinEquiv q = z)
      (hq : q = finProdFinEquiv.symm z),
      (Sum.inr ⟨finProdFinEquiv q, P.map (𝟙 (X.2 q.1)) (𝟙 (Y.2 q.2)) ≫ eqToHom
          (congrArg (P.member X Y) (finProdFinEquiv.symm_apply_apply q).symm)⟩ :
        PUnit.{u + 1} ⊕ (Σ z' : Fin (X.1 * Y.1), (P.member X Y q ⟶ (P.famObj (hE := hE) X Y).2 z'))) =
        Sum.inr ⟨z, eqToHom (congrArg (P.member X Y) hq)⟩ := by
    intro q z hz hq
    subst hz
    simp [P.map_id]
  exact key _ z (finProdFinEquiv.apply_symm_apply z) rfl

/-- The product of composites is the composite of the products. -/
theorem famHom_comp (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') :
    P.famHom (hE := hE) (F ≫ F') (G ≫ G') = P.famHom F G ≫ P.famHom F' G' := by
  refine Subtype.ext (funext fun z => ?_)
  change P.slot (F ≫ F') (G ≫ G') (finProdFinEquiv.symm z) =
    Fam.compComponent (X := P.famObj (hE := hE) X Y) (Y := P.famObj X' Y') (Z := P.famObj X'' Y'')
      (i := z) (P.slot F G (finProdFinEquiv.symm z)) (P.famHom F' G').1
  rcases hF : F.1 (finProdFinEquiv.symm z).1 with u | ⟨j, f⟩
  · have h : (F ≫ F').1 (finProdFinEquiv.symm z).1 = Sum.inl PUnit.unit :=
      congrArg (Fam.compComponent · F'.1) hF
    simp [slot, hF, h, Fam.compComponent]
    rfl
  · rcases hG : G.1 (finProdFinEquiv.symm z).2 with u | ⟨b, g⟩
    · have h : (G ≫ G').1 (finProdFinEquiv.symm z).2 = Sum.inl PUnit.unit :=
        congrArg (Fam.compComponent · G'.1) hG
      rcases hF'' : (F ≫ F').1 (finProdFinEquiv.symm z).1 with u' | p <;>
        simp [slot, hF, hG, h, hF'', Fam.compComponent] <;> rfl
    · rw [P.slot_of_eq hF hG]
      refine Eq.trans ?_ (P.compComponent_inr_slot (finProdFinEquiv.symm_apply_apply (j, b)).symm
        F' G' (P.map f g)).symm
      have h₁ : (F ≫ F').1 (finProdFinEquiv.symm z).1 =
          Fam.compComponent (Sum.inr ⟨j, f⟩) F'.1 := congrArg (Fam.compComponent · F'.1) hF
      have h₂ : (G ≫ G').1 (finProdFinEquiv.symm z).2 =
          Fam.compComponent (Sum.inr ⟨b, g⟩) G'.1 := congrArg (Fam.compComponent · G'.1) hG
      rcases hF' : F'.1 j with u | ⟨j', f'⟩
      · rw [Fam.compComponent_inr_of_eq_inl f hF'] at h₁
        simp [slot, hF', h₁]
        rfl
      · rw [Fam.compComponent_inr_of_eq_inr f hF'] at h₁
        rcases hG' : G'.1 b with u | ⟨b', g'⟩
        · rw [Fam.compComponent_inr_of_eq_inl g hG'] at h₂
          simp [slot, hF', hG', h₁, h₂]
          rfl
        · rw [Fam.compComponent_inr_of_eq_inr g hG'] at h₂
          rw [P.slot_of_eq h₁ h₂, P.slot_of_eq hF' hG']
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
            ((congrArg (· ≫ _) (P.map_comp f f' g g')).trans (Category.assoc _ _ _))))

/-- The product of morphisms of families is continuous. -/
theorem continuous_famHom (X X' : Fam U hC) (Y Y' : Fam U' hD) :
    Continuous fun p : (X ⟶ X') × (Y ⟶ Y') => P.famHom (hE := hE) p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
  let q := finProdFinEquiv.symm z
  let val : Fam.Component Y Y' q.2 × Fam.Component X X' q.1 →
      Fam.Component (P.famObj (hE := hE) X Y) (P.famObj X' Y') z := fun c =>
    match c.2, c.1 with
    | Sum.inr r, Sum.inr s => Sum.inr ⟨finProdFinEquiv (r.1, s.1), P.map r.2 s.2 ≫
        eqToHom (congrArg (P.member X' Y') (finProdFinEquiv.symm_apply_apply (r.1, s.1)).symm)⟩
    | _, _ => Sum.inl PUnit.unit
  have hval : Continuous val := by
    refine ProdSumDom.continuous_prod_sum ?_ (ProdSumDom.continuous_prod_sigma fun j => ?_)
    · exact continuous_inl.comp continuous_const
    · have h : Continuous fun p : (X.2 q.1 ⟶ X'.2 j) × Fam.Component Y Y' q.2 =>
          val (p.2, Sum.inr ⟨j, p.1⟩) := by
        refine ProdSumDom.continuous_prod_sum ?_ (ProdSumDom.continuous_prod_sigma fun b => ?_)
        · exact continuous_inl.comp continuous_const
        · exact continuous_inr.comp ((continuous_sigmaMk
              (σ := fun w => P.member X Y q ⟶ (P.famObj (hE := hE) X' Y').2 w)
              (i := finProdFinEquiv (j, b))).comp
            ((hE (P.member X Y q) (P.member X' Y' (j, b))
              ((P.famObj (hE := hE) X' Y').2 (finProdFinEquiv (j, b)))).comp
              ((P.continuous_map _ _ _ _).prodMk (continuous_const (y := eqToHom
                (congrArg (P.member X' Y') (finProdFinEquiv.symm_apply_apply (j, b)).symm))))))
      exact h.comp continuous_swap
  exact hval.comp (((continuous_apply q.2).comp
    (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_apply q.1).comp (continuous_subtype_val.comp continuous_fst)))

/-- The index map of a product is the smash product of the index maps. -/
theorem index_famHom (F : X ⟶ X') (G : Y ⟶ Y') (z : Fin (X.1 * Y.1)) :
    Fam.Hom.index (P.famHom (hE := hE) F G) z =
      (Fam.Hom.index F (finProdFinEquiv.symm z).1).bind fun x =>
        (Fam.Hom.index G (finProdFinEquiv.symm z).2).map fun y => finProdFinEquiv (x, y) := by
  change Sum.elim _ _ (P.slot F G (finProdFinEquiv.symm z)) = _
  rcases hF : F.1 (finProdFinEquiv.symm z).1 with u | ⟨j, f⟩
  · simp [slot, hF, Fam.Hom.index]
    rfl
  · rcases hG : G.1 (finProdFinEquiv.symm z).2 with u | ⟨b, g⟩ <;>
      simp [slot, hF, hG, Fam.Hom.index] <;> rfl

/-! ### The map of operadic nerves -/

/-- The products over a simplex of paths. -/
def prodPath {d : SimplexCategoryᵒᵖ} {S S' : Fam U hC} {T T' : Fam U' hD}
    (s : (SimplicialCategory.sHom S S').obj d) (t : (SimplicialCategory.sHom T T').obj d) :
    (SimplicialCategory.sHom (P.famObj (hE := hE) S T) (P.famObj S' T')).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (P.famObj (hE := hE) S T ⟶ P.famObj S' T')) d).symm
    ⟨fun x => P.famHom (Fam.simplexMap s x) (Fam.simplexMap t x),
      (P.continuous_famHom S S' T T').comp
        ((Fam.simplexMap s).continuous.prodMk (Fam.simplexMap t).continuous)⟩

/-- The family of morphisms of a product. -/
theorem simplexMap_prodPath {d : SimplexCategoryᵒᵖ} {S S' : Fam U hC} {T T' : Fam U' hD}
    (s : (SimplicialCategory.sHom S S').obj d) (t : (SimplicialCategory.sHom T T').obj d)
    (x : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Fam.simplexMap (P.prodPath (hE := hE) s t) x =
      P.famHom (Fam.simplexMap s x) (Fam.simplexMap t x) :=
  DFunLike.congr_fun ((TopCat.toSSetObjEquiv _ d).apply_symm_apply _) x

/-- The family of morphisms of a face of a simplex. -/
theorem simplexMap_map {S S' : Fam U hC} {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (s : (SimplicialCategory.sHom S S').obj d) (x : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    Fam.simplexMap ((SimplicialCategory.sHom S S').map g s) x =
      Fam.simplexMap s (stdSimplex.map g.unop x) :=
  rfl

/-- Products commute with faces. -/
theorem prodPath_map {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') {S S' : Fam U hC} {T T' : Fam U' hD}
    (s : (SimplicialCategory.sHom S S').obj d) (t : (SimplicialCategory.sHom T T').obj d) :
    P.prodPath (hE := hE) ((SimplicialCategory.sHom S S').map g s)
        ((SimplicialCategory.sHom T T').map g t) =
      (SimplicialCategory.sHom _ _).map g (P.prodPath (hE := hE) s t) := by
  refine Fam.simplexMap_injective (ContinuousMap.ext fun x => ?_)
  rw [P.simplexMap_prodPath, simplexMap_map, simplexMap_map, simplexMap_map,
    P.simplexMap_prodPath]

/-- Products of simplices of morphisms, as a map of simplicial sets. -/
def homProd (S S' : Fam U hC) (T T' : Fam U' hD) :
    SimplicialCategory.sHom S S' ⊗ SimplicialCategory.sHom T T' ⟶
      SimplicialCategory.sHom (P.famObj (hE := hE) S T) (P.famObj S' T') where
  app d := ↾fun p => P.prodPath p.1 p.2
  naturality d d' g := by
    ext p
    exact P.prodPath_map g p.1 p.2

variable {J : Type u} [LinearOrder J]
  (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC))
  (T : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U' hD))

/-- The product of two simplices of the operadic nerves. -/
def prodSimplex : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam W hE) where
  obj i := P.famObj (S.obj i) (T.obj i)
  map i j := lift (S.map i j) (T.map i j) ≫ P.homProd _ _ _ _
  map_id i := by
    ext d ⟨⟩
    refine Fam.simplexMap_injective (ContinuousMap.ext fun x => ?_)
    have hS := congrArg (fun φ => Fam.simplexMap (φ.app d PUnit.unit) x) (S.map_id i)
    have hT := congrArg (fun φ => Fam.simplexMap (φ.app d PUnit.unit) x) (T.map_id i)
    exact ((P.simplexMap_prodPath _ _ x).trans (congrArg₂ P.famHom (hS.trans rfl)
      (hT.trans rfl))).trans ((P.famHom_id _ _).trans rfl)
  map_comp i j k := by
    ext d ⟨e, e'⟩
    refine Fam.simplexMap_injective (ContinuousMap.ext fun x => ?_)
    have hS := congrArg (fun φ => Fam.simplexMap (φ.app d (e, e')) x) (S.map_comp i j k)
    have hT := congrArg (fun φ => Fam.simplexMap (φ.app d (e, e')) x) (T.map_comp i j k)
    refine ((P.simplexMap_prodPath _ _ x).trans
      (congrArg₂ P.famHom (hS.trans (Fam.simplexMap_sComp _ _ x))
        (hT.trans (Fam.simplexMap_sComp _ _ x)))).trans ?_
    refine (P.famHom_comp _ _ _ _).trans ?_
    exact ((congrArg₂ (· ≫ ·) (P.simplexMap_prodPath _ _ x).symm
      (P.simplexMap_prodPath _ _ x).symm).trans (Fam.simplexMap_sComp _ _ x).symm).trans rfl

omit [LinearOrder J] in
/-- The product of operadic nerves. -/
def nerveProd : OperadicNerve U hC ⊗ OperadicNerve U' hD ⟶ OperadicNerve W hE where
  app Δ := ↾fun p => P.prodSimplex p.1 p.2
  naturality Δ Δ' g := by
    ext p
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
    ext d e
    rfl

omit [LinearOrder J] in
/-- **The product lies over the smash product of pointed finite sets.** -/
theorem nerveProd_comp_proj :
    P.nerveProd ≫ OperadicNerve.proj W hE =
      smashProj (OperadicNerve.proj U hC) (OperadicNerve.proj U' hD) := by
  ext Δ ⟨S, T⟩
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq (funext fun z => ?_)
  change Fam.Hom.index ((CoherentNerve.underlying (P.prodSimplex S T)).map
    (CoherentNerve.edgePath _ _ _)) z = _
  rw [CoherentNerve.underlying_map, Fam.homEquiv'_symm_eq]
  change Fam.Hom.index (P.famHom _ _) z = _
  refine (P.index_famHom _ _ z).trans ?_
  change _ = ((Fam.Hom.index ((CoherentNerve.underlying S).map (CoherentNerve.edgePath _ _ _)))
      (finProdFinEquiv.symm z).1).bind fun x =>
    ((Fam.Hom.index ((CoherentNerve.underlying T).map (CoherentNerve.edgePath _ _ _)))
      (finProdFinEquiv.symm z).2).map fun y => finProdFinEquiv (x, y)
  exact congrArg₂ (fun a b => (Fam.Hom.index a (finProdFinEquiv.symm z).1).bind fun x =>
      (Fam.Hom.index b (finProdFinEquiv.symm z).2).map fun y => finProdFinEquiv (x, y))
    ((CoherentNerve.underlying_map S _).trans (Fam.homEquiv'_symm_eq _)).symm
    ((CoherentNerve.underlying_map T _).trans (Fam.homEquiv'_symm_eq _)).symm

end PairingData

end FieldTheoryResults.DefectTriple
