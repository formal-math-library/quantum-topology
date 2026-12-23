import Canon.AlgebraicTopology.SimplicialSet.Cone.Sanity
import Canon.Lemmas.InfinityCat.CardinalFiltered

/-!
# The join with a point is the cone written out by hand

`SSet.rightCone K = K ⋆ Δ⁰` is defined through the join of augmented presheaves, a left Kan
extension along the ordinal sum, whereas `InfinityCat.rightCone K` lists its simplices: a simplex
of `K` on an initial segment of the vertices, the later vertices lying at the cone point. Both
corepresent the functor that sends a simplicial set `Z` to the natural families of simplices of
`Z` of one dimension more over the simplices of `K`, ending at a common vertex, so they are
isomorphic: `SSet.ExplicitCone.rightConeIso`.
-/

namespace SSet.ExplicitCone

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open AugmentedSimplexCategory MonoidalCategory.ExternalProduct
open SSet.ConeSanity InfinityCat.ConeSimplex

section OrdinalSum

variable {X Y : SimplexCategory}

/-- The ordinal sum of `θ` with the identity of `⦋0⦌` acts as `θ` on the vertices of the first
summand. -/
theorem tensorHomOf_id_castSucc (θ : Y ⟶ X) (a : Fin (Y.len + 1)) :
    (tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom (Fin.castSucc a : Fin (Y.len + 0 + 1 + 1)) =
      (Fin.castSucc (θ.toOrderHom a) : Fin (X.len + 0 + 1 + 1)) := by
  simp only [Nat.add_zero, tensorHomOf, Nat.succ_eq_add_one, eqToHom_refl, Nat.add_eq,
    SimplexCategory.mkHom, Nat.reduceAdd, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq,
    Category.comp_id, Category.id_comp, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  exact Fin.addCases_left (motive := fun _ => Fin (X.len + 1 + 1)) a

/-- The ordinal sum of `θ` with the identity of `⦋0⦌` sends the last vertex to the last
vertex. -/
theorem tensorHomOf_id_last (θ : Y ⟶ X) :
    (tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom (Fin.last (Y.len + 0 + 1)) = Fin.last (X.len + 0 + 1) := by
  simp only [Nat.add_zero, tensorHomOf, Nat.succ_eq_add_one, eqToHom_refl, Nat.add_eq,
    SimplexCategory.mkHom, Nat.reduceAdd, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq,
    Category.comp_id, Category.id_comp, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  exact Fin.addCases_right (motive := fun _ => Fin (X.len + 1 + 1)) (0 : Fin 1)

/-- The ordinal sum of `θ` with the identity of `⦋0⦌` is the map `snoc θ` that extends `θ` by
one further vertex. -/
theorem tensorHomOf_id_eq_snoc (θ : Y ⟶ X) :
    (tensorHomOf θ (𝟙 ⦋0⦌) : tensorObjOf Y ⦋0⦌ ⟶ tensorObjOf X ⦋0⦌) = InfinityCat.snoc θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  induction a using Fin.lastCases with
  | last => exact (tensorHomOf_id_last θ).trans (InfinityCat.snoc_last θ).symm
  | cast b => exact (tensorHomOf_id_castSucc θ b).trans (InfinityCat.snoc_castSucc θ b).symm

/-- The ordinal sum of the map from the empty ordinal to `X` with the identity of `⦋0⦌` picks
the last vertex. -/
theorem star_whiskerRight (g : WithInitial.star ⟶ WithInitial.of X) :
    (g ▷ WithInitial.of ⦋0⦌ : WithInitial.of ⦋0⦌ ⟶ WithInitial.of (tensorObjOf X ⦋0⦌)) =
      (SimplexCategory.const ⦋0⦌ (SimplexCategory.mk (X.len + 1)) (Fin.last (X.len + 1)) :
        ⦋0⦌ ⟶ SimplexCategory.mk (X.len + 1)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  change (SimplexCategory.Hom.toOrderHom
    (AugmentedSimplexCategory.tensorHom g (𝟙 (WithInitial.of ⦋0⦌)))) a = _
  fin_cases a
  rfl

/-- Keeping all vertices but the last and sending the last vertex to the further vertex, then
collapsing the last two vertices, is the identity. -/
theorem attach_comp_snoc_σ :
    InfinityCat.attach (X := SimplexCategory.mk (X.len + 1)) (Fin.last X.len).castSucc ≫
      InfinityCat.snoc (SimplexCategory.σ (Fin.last X.len)) = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  change (InfinityCat.snoc (SimplexCategory.σ (Fin.last X.len))).toOrderHom
    (if a ≤ (Fin.last X.len).castSucc then a.castSucc else Fin.last (X.len + 1 + 1)) = a
  induction a using Fin.lastCases with
  | last =>
    rw [if_neg (not_le.2 (Fin.castSucc_lt_last _))]
    exact InfinityCat.snoc_last _
  | cast b =>
    rw [if_pos (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last b)), InfinityCat.snoc_castSucc]
    exact congrArg Fin.castSucc Fin.predAbove_last_castSucc

end OrdinalSum

section Join

/-- The trivial augmentation of a simplicial set as a presheaf on the augmented simplex category,
as a functor. Its value on `K` is `SSet.ConeSanity.aug K`. -/
noncomputable abbrev augFunctor : SSet.{0} ⥤ (AugmentedSimplexCategoryᵒᵖ ⥤ Type) :=
  SimplicialObject.trivAugmentation Type ⋙ equivAugmentedSimplicialObject.inverse

/-- The functor that the cone on `K` corepresents: a simplicial set `Z` goes to the natural
transformations from `K`, trivially augmented, to the presheaf `a ↦ Z (a ⊕ ⦋0⦌)` that forgets
the last vertex. -/
noncomputable abbrev coneFunctor (K : SSet.{0}) : SSet.{0} ⥤ Type :=
  augFunctor ⋙ (Functor.whiskeringLeft _ _ Type).obj
    (tensorRight (op (WithInitial.of ⦋0⦌) : AugmentedSimplexCategoryᵒᵖ)) ⋙
      coyoneda.obj (op (aug K))

/-- Maps out of a dropped augmentation, read as maps to a trivial augmentation, are natural in
the target. -/
theorem dropHomEquiv_comp (A : SimplicialObject.Augmented Type) {Z Z' : SSet.{0}}
    (f : SimplicialObject.Augmented.drop.obj A ⟶ Z) (g : Z ⟶ Z') :
    dropHomEquiv A Z' (f ≫ g) =
      dropHomEquiv A Z f ≫ (SimplicialObject.trivAugmentation Type).map g :=
  Comma.hom_ext _ _ rfl (terminal.hom_ext _ _)

/-- Maps out of a join, read as maps out of the external product, are natural in the target. -/
theorem joinHomEquiv_comp (K L : SSet.{0}) {Z Z' : SSet.{0}} (f : join.obj (K, L) ⟶ Z)
    (g : Z ⟶ Z') :
    joinHomEquiv K L Z' (f ≫ g) =
      joinHomEquiv K L Z f ≫ Functor.whiskerLeft (tensor _) (augFunctor.map g) := by
  rw [joinHomEquiv, joinHomEquiv]
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    dropHomEquiv_comp, Adjunction.homEquiv_naturality_right]
  rfl

/-- The join `K ⋆ Δ⁰` corepresents `coneFunctor K`. -/
noncomputable def rightConeCorep (K : SSet.{0}) :
    (coneFunctor K).CorepresentableBy (rightCone K) where
  homEquiv {Z} := (joinHomEquiv K Δ[0] Z).trans <| (((externalProductBifunctor _ _ Type).mapIso
    (Iso.prod (Iso.refl _) augStdSimplexZero')).homCongr (Iso.refl _)).trans
      (rightYonedaEquiv _ _ _)
  homEquiv_comp g f := by
    change rightYonedaEquiv _ _ _ (Iso.homCongr _ _ (joinHomEquiv K Δ[0] _ (f ≫ g))) = _
    erw [joinHomEquiv_comp]
    rfl

end Join

section Explicit

variable {X Y : SimplexCategory} (K : SSet.{0})

/-- The simplex of the cone that a simplex of `K` spans with the cone
point. -/
def coneOver (σ : K.obj (op X)) :
    (InfinityCat.rightCone K).obj (op (SimplexCategory.mk (X.len + 1))) :=
  some ⟨((Fin.last X.len).castSucc, K.map (SimplexCategory.σ (Fin.last X.len)).op σ),
    isConstantAfter_σ_last K (n := X.len) σ⟩

/-- The simplex over the restriction of `σ` along `θ` is the restriction of the simplex over
`σ` along `snoc θ`. -/
theorem coneOver_map (θ : Y ⟶ X) (σ : K.obj (op X)) :
    coneOver K (K.map θ.op σ) =
      (InfinityCat.rightCone K).map (InfinityCat.snoc θ).op (coneOver K σ) := by
  have hθ := InfinityCat.snoc_castSucc θ
  have hl := InfinityCat.snoc_last θ
  have h0 : (InfinityCat.snoc θ).toOrderHom 0 ≤ (Fin.last X.len).castSucc := by
    rw [← Fin.castSucc_zero, hθ]
    exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
  have hc : cut (InfinityCat.snoc θ) (Fin.last X.len).castSucc = (Fin.last Y.len).castSucc := by
    refine le_antisymm (Fin.le_castSucc_iff.2 ?_) ((le_cut_iff h0).2 ?_)
    · rw [Fin.succ_last]
      refine Fin.lt_last_iff_ne_last.2 fun h => ?_
      have h1 := (le_cut_iff h0).1 (le_refl (cut (InfinityCat.snoc θ) (Fin.last X.len).castSucc))
      rw [h, hl] at h1
      exact absurd h1 (not_le.2 (Fin.castSucc_lt_last _))
    · rw [hθ]
      exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
  have h : (clamp (X := SimplexCategory.mk (Y.len + 1)) (Fin.last Y.len).castSucc ≫
      InfinityCat.snoc θ) ≫ SimplexCategory.σ (Fin.last X.len) =
        SimplexCategory.σ (Fin.last Y.len) ≫ θ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    change (Fin.last X.len).predAbove ((InfinityCat.snoc θ).toOrderHom
      (min a (Fin.last Y.len).castSucc)) = θ.toOrderHom ((Fin.last Y.len).predAbove a)
    induction a using Fin.lastCases with
    | last =>
      rw [min_eq_right (Fin.castSucc_lt_last _).le, hθ, Fin.predAbove_last_castSucc,
        Fin.predAbove_right_last]
    | cast b =>
      rw [min_eq_left (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last b)), hθ,
        Fin.predAbove_last_castSucc, Fin.predAbove_last_castSucc]
  refine ((InfinityCat.ConeSimplex.map_some_of_le K (InfinityCat.snoc θ)
    ⟨((Fin.last X.len).castSucc, K.map (SimplexCategory.σ (Fin.last X.len)).op σ),
      isConstantAfter_σ_last K (n := X.len) σ⟩ h0).trans
        (congrArg some (Subtype.ext (Prod.ext hc ?_)))).symm
  change K.map (clamp (cut (InfinityCat.snoc θ) (Fin.last X.len).castSucc) ≫
    InfinityCat.snoc θ).op (K.map (SimplexCategory.σ (Fin.last X.len)).op σ) =
      K.map (SimplexCategory.σ (Fin.last Y.len)).op (K.map θ.op σ)
  rw [hc, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

/-- The last vertex of the simplex over `σ` is the cone point. -/
theorem coneOver_last (σ : K.obj (op X)) :
    (InfinityCat.rightCone K).map (SimplexCategory.const ⦋0⦌ (SimplexCategory.mk (X.len + 1))
      (Fin.last (X.len + 1))).op (coneOver K σ) = InfinityCat.rightCone.apex K :=
  InfinityCat.ConeSimplex.map_some_of_not_le K _
    ⟨((Fin.last X.len).castSucc, K.map (SimplexCategory.σ (Fin.last X.len)).op σ),
      isConstantAfter_σ_last K (n := X.len) σ⟩ (not_le.2 (Fin.castSucc_lt_last _))

/-- The simplices over the simplices of `K`, with the cone point, as a natural family in the
cone written out by hand. -/
def coneTrans : aug K ⟶ tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug (InfinityCat.rightCone K) where
  app a := match a with
    | op (WithInitial.of X) => ↾fun (σ : K.obj (op X)) => coneOver K σ
    | op WithInitial.star => ↾fun _ => InfinityCat.rightCone.apex K
  naturality a b f := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    rcases a with X | _ <;> rcases b with Y | _
    · ext σ
      change coneOver K (K.map (show Y ⟶ X from f.unop).op σ) =
        (InfinityCat.rightCone K).map (tensorHomOf (show Y ⟶ X from f.unop) (𝟙 ⦋0⦌)).op
          (coneOver K σ)
      rw [tensorHomOf_id_eq_snoc]
      exact coneOver_map K _ σ
    · ext σ
      change InfinityCat.rightCone.apex K =
        (InfinityCat.rightCone K).map (show ⦋0⦌ ⟶ SimplexCategory.mk (X.len + 1) from
          f.unop ▷ WithInitial.of ⦋0⦌).op (coneOver K σ)
      rw [star_whiskerRight]
      exact (coneOver_last K σ).symm
    · exact (show PEmpty from f.unop).elim
    · ext x
      rfl

variable {K}

/-- Every simplex of the cone that does not lie at the cone point is a restriction of the simplex
over a simplex of `K`. -/
theorem some_eq_map_attach
    (s : {s : Fin (X.len + 1) × K.obj (op X) // IsConstantAfter K s.1 s.2}) :
    (some s : InfinityCat.ConeSimplex K X) =
      (InfinityCat.rightCone K).map (InfinityCat.attach s.1.1).op (coneOver K s.1.2) := by
  obtain ⟨⟨i, τ⟩, h⟩ := s
  have h0 : (InfinityCat.attach i).toOrderHom 0 ≤ (Fin.last X.len).castSucc := by
    change (if (0 : Fin (X.len + 1)) ≤ i then (0 : Fin (X.len + 1)).castSucc
      else Fin.last (X.len + 1)) ≤ _
    rw [if_pos (Fin.zero_le i)]
    exact Fin.castSucc_le_castSucc_iff.2 (Fin.zero_le _)
  have hle : ∀ a : Fin (X.len + 1),
      (InfinityCat.attach i).toOrderHom a ≤ (Fin.last X.len).castSucc ↔ a ≤ i := by
    intro a
    change (if a ≤ i then a.castSucc else Fin.last (X.len + 1)) ≤ _ ↔ _
    by_cases ha : a ≤ i
    · rw [if_pos ha]
      exact iff_of_true (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a)) ha
    · rw [if_neg ha]
      exact iff_of_false (not_le.2 (Fin.castSucc_lt_last _)) ha
  have hc : cut (InfinityCat.attach i) (Fin.last X.len).castSucc = i :=
    le_antisymm ((hle _).1 ((le_cut_iff h0).1 le_rfl)) ((le_cut_iff h0).2 ((hle i).2 le_rfl))
  have hcomp : (clamp i ≫ InfinityCat.attach i) ≫ SimplexCategory.σ (Fin.last X.len) =
      clamp i := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    change (Fin.last X.len).predAbove (if min a i ≤ i then (min a i).castSucc
      else Fin.last (X.len + 1)) = min a i
    rw [if_pos (min_le_right a i), Fin.predAbove_last_castSucc]
  refine (Eq.trans ?_ (InfinityCat.ConeSimplex.map_some_of_le K (InfinityCat.attach i)
    ⟨((Fin.last X.len).castSucc, K.map (SimplexCategory.σ (Fin.last X.len)).op τ),
      isConstantAfter_σ_last K (n := X.len) τ⟩ h0).symm)
  refine congrArg some (Subtype.ext (Prod.ext hc.symm ?_))
  change τ = K.map (clamp (cut (InfinityCat.attach i) (Fin.last X.len).castSucc) ≫
    InfinityCat.attach i).op (K.map (SimplexCategory.σ (Fin.last X.len)).op τ)
  rw [hc, ← Functor.map_comp_apply, ← op_comp, hcomp]
  exact h.symm

variable {Z : SSet.{0}}

/-- The point of the trivial augmentation of `K`. -/
noncomputable abbrev augPt : (aug K).obj (op WithInitial.star) :=
  Types.terminalIso.inv PUnit.unit

/-- A map out of the cone written out by hand is determined by its values on the simplices over
the simplices of `K` and on the cone point. -/
theorem coneFunctor_map_injective :
    Function.Injective fun q : InfinityCat.rightCone K ⟶ Z =>
      (coneFunctor K).map q (coneTrans K) := by
  intro q q' h
  have h1 : ∀ (X : SimplexCategory) (σ : K.obj (op X)),
      q.app _ (coneOver K σ) = q'.app _ (coneOver K σ) := fun X σ =>
    congrArg (fun τ : aug K ⟶ tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug Z =>
      τ.app (op (WithInitial.of X)) σ) h
  have h2 : q.app _ (InfinityCat.rightCone.apex K) = q'.app _ (InfinityCat.rightCone.apex K) :=
    congrArg (fun τ : aug K ⟶ tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug Z =>
      τ.app (op WithInitial.star) augPt) h
  ext n s
  rcases s with _ | s
  · have e : (none : InfinityCat.ConeSimplex K n.unop) =
        (InfinityCat.rightCone K).map (n.unop.const ⦋0⦌ 0).op (InfinityCat.rightCone.apex K) := rfl
    change q.app n none = q'.app n none
    rw [e, NatTrans.naturality_apply, NatTrans.naturality_apply, h2]
  · change q.app n (some s) = q'.app n (some s)
    rw [some_eq_map_attach s, NatTrans.naturality_apply, NatTrans.naturality_apply, h1]

variable (τ : aug K ⟶ tensorRight (op (WithInitial.of ⦋0⦌)) ⋙ aug Z)

/-- The simplex of `Z` that the family `τ` puts over a simplex of `K`. -/
def famSimplex (σ : K.obj (op X)) : Z.obj (op (SimplexCategory.mk (X.len + 1))) :=
  τ.app (op (WithInitial.of X)) σ

/-- The vertex of `Z` that the family `τ` puts at the cone point. -/
noncomputable def famPoint : Z.obj (op ⦋0⦌) :=
  τ.app (op WithInitial.star) augPt

/-- The family `τ` is compatible with restriction along `θ`, extended by one further vertex. -/
theorem famSimplex_map (θ : Y ⟶ X) (σ : K.obj (op X)) :
    famSimplex τ (K.map θ.op σ) = Z.map (InfinityCat.snoc θ).op (famSimplex τ σ) := by
  have h := NatTrans.naturality_apply τ
    (show op (WithInitial.of X) ⟶ op (WithInitial.of Y) from
      (show WithInitial.of Y ⟶ WithInitial.of X from θ).op) σ
  rw [← tensorHomOf_id_eq_snoc]
  exact h

/-- The last vertex of every simplex of the family `τ` is its vertex at the cone point. -/
theorem famSimplex_last (σ : K.obj (op X)) :
    Z.map (SimplexCategory.const ⦋0⦌ (SimplexCategory.mk (X.len + 1)) (Fin.last (X.len + 1))).op
      (famSimplex τ σ) = famPoint τ := by
  have h := NatTrans.naturality_apply τ
    (show op (WithInitial.of X) ⟶ op WithInitial.star from
      (WithInitial.starInitial.to (WithInitial.of X)).op) σ
  rw [← star_whiskerRight (WithInitial.starInitial.to (WithInitial.of X))]
  exact h.symm.trans (congrArg (τ.app (op WithInitial.star)) (terminal_subsingleton.elim _ _))

/-- The map out of the cone written out by hand that a natural family of simplices gives. -/
noncomputable def coneDesc : InfinityCat.rightCone K ⟶ Z where
  app n := ↾fun s : InfinityCat.ConeSimplex K n.unop =>
    s.elim (Z.map (n.unop.const ⦋0⦌ 0).op (famPoint τ)) fun t =>
      Z.map (InfinityCat.attach t.1.1).op (famSimplex τ t.1.2)
  naturality m n f := by
    ext s
    rcases s with _ | s
    · change Z.map (n.unop.const ⦋0⦌ 0).op (famPoint τ) =
        Z.map f (Z.map (m.unop.const ⦋0⦌ 0).op (famPoint τ))
      rw [← Functor.map_comp_apply]
      rfl
    · by_cases h0 : f.unop.toOrderHom 0 ≤ s.1.1
      · change (InfinityCat.ConeSimplex.map K f.unop (some s)).elim _ _ =
          Z.map f.unop.op (Z.map (InfinityCat.attach s.1.1).op (famSimplex τ s.1.2))
        rw [InfinityCat.ConeSimplex.map_some_of_le K f.unop s h0]
        change Z.map (InfinityCat.attach (cut f.unop s.1.1)).op
          (famSimplex τ (K.map (clamp (cut f.unop s.1.1) ≫ f.unop).op s.1.2)) = _
        rw [famSimplex_map τ, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
          ← op_comp, InfinityCat.attach_comp_snoc f.unop h0]
      · change (InfinityCat.ConeSimplex.map K f.unop (some s)).elim _ _ =
          Z.map f.unop.op (Z.map (InfinityCat.attach s.1.1).op (famSimplex τ s.1.2))
        rw [InfinityCat.ConeSimplex.map_some_of_not_le K f.unop s h0, ← Functor.map_comp_apply,
          ← op_comp, InfinityCat.comp_attach_of_not_le f.unop h0, op_comp, Functor.map_comp_apply,
          famSimplex_last τ]
        rfl

/-- The map given by a natural family takes the values of the family on the simplices over the
simplices of `K` and on the cone point. -/
theorem coneFunctor_map_coneDesc : (coneFunctor K).map (coneDesc τ) (coneTrans K) = τ := by
  refine NatTrans.ext (funext fun a => ?_)
  obtain ⟨a⟩ := a
  rcases a with X | _
  · ext (x : K.obj (op X))
    change Z.map (InfinityCat.attach (X := SimplexCategory.mk (X.len + 1))
      (Fin.last X.len).castSucc).op
        (famSimplex τ (K.map (SimplexCategory.σ (Fin.last X.len)).op x)) = famSimplex τ x
    rw [famSimplex_map τ, ← Functor.map_comp_apply, ← op_comp, attach_comp_snoc_σ, op_id,
      Functor.map_id_apply]
  · ext x
    change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (famPoint τ) = τ.app (op WithInitial.star) x
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    exact congrArg (τ.app (op WithInitial.star)) (terminal_subsingleton.elim _ _)

variable (K) in
/-- The cone written out explicitly corepresents `coneFunctor K`. -/
noncomputable def explicitConeCorep :
    (coneFunctor K).CorepresentableBy (InfinityCat.rightCone K) where
  homEquiv {Z} := Equiv.ofBijective _
    ⟨coneFunctor_map_injective, fun τ => ⟨coneDesc τ, coneFunctor_map_coneDesc τ⟩⟩
  homEquiv_comp g f := by
    change (coneFunctor K).map (f ≫ g) (coneTrans K) =
      (coneFunctor K).map g ((coneFunctor K).map f (coneTrans K))
    rw [Functor.map_comp_apply]

variable (K) in
/-- The join `K ⋆ Δ⁰` of a simplicial set with a point is isomorphic to the cone on `K` written
out by hand. -/
noncomputable def rightConeIso : rightCone K ≅ InfinityCat.rightCone K :=
  (rightConeCorep K).uniqueUpToIso (explicitConeCorep K)

end Explicit

end SSet.ExplicitCone
