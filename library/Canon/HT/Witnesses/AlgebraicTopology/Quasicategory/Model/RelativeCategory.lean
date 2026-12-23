import Canon.AlgebraicTopology.Quasicategory.Model.RelativeCategory
import Canon.AlgebraicTopology.Quasicategory.Model.RelativeCategory.Sanity
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet Localization.Construction MorphismProperty


namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Model.RelativeCategory

section Nerve

variable {C : Type u} [Category.{v} C]

theorem isomorphisms_isInvertedOnNerve {B : SSet.{max u v}} [B.Quasicategory]
    (g : nerve C ⟶ B) : (isomorphisms C).IsInvertedOnNerve g := by
  intro X Y f (hf : IsIso f)
  have c₁ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f)) (Edge.id _) := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)).some
  have c₂ : Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f) (Edge.id _) := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)).some
  exact edge_isIso_of_invStruct ((⟨nerve.edgeMk (inv f), c₁, c₂⟩ : Edge.InvStruct _).map g)

theorem exists_diagramVertex_eq {K X : SSet.{u}} (x : ((ihom K).obj X) _⦋0⦌) :
    ∃ g : K ⟶ X, diagramVertex g = x := by
  refine ⟨lift (𝟙 K) (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x), ?_⟩
  have h : fst K Δ[0] ≫ lift (𝟙 K) (SSet.const (SSet.yonedaEquiv (𝟙 Δ[0]))) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [diagramVertex, ← Category.assoc, h, Category.id_comp,
    MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

theorem isCategoricalEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCategoricalEquivalence f := fun A => by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨⟨eHomWhiskerLeft SSet A (inv f), by simp [← eHomWhiskerLeft_comp],
      by simp [← eHomWhiskerLeft_comp]⟩⟩
  exact (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

variable (C) in
theorem isomorphisms_isRelativeNerve_id : (isomorphisms C).IsRelativeNerve (𝟙 (nerve C)) where
  quasicategory := inferInstance
  universal B _ := by
    have h : Subcomplex.range ((MonoidalClosed.pre (𝟙 (nerve C))).app B) ≤
        (isomorphisms C).invertingFunctors B := by
      intro k σ _ i
      obtain ⟨g, hg⟩ := exists_diagramVertex_eq
        (((ihom (nerve C)).obj B).map (SimplexCategory.const ⦋0⦌ k.unop i).op σ)
      exact ⟨g, isomorphisms_isInvertedOnNerve g, hg.symm⟩
    refine ⟨h, ?_⟩
    have : IsIso (Subcomplex.lift _ h) := by
      have e : Subcomplex.lift _ h ≫ Subcomplex.ι _ = 𝟙 _ := by
        rw [Subcomplex.lift_ι, MonoidalClosed.pre_id, NatTrans.id_app]
      refine ⟨⟨Subcomplex.ι _, e, ?_⟩⟩
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, e, Category.comp_id, Category.id_comp]
    exact isCategoricalEquivalence_of_isIso _

end Nerve

theorem fin_two_isomorphisms_isRelativeNerve :
    (isomorphisms (Fin 2)).IsRelativeNerve (𝟙 (nerve (Fin 2))) :=
  isomorphisms_isRelativeNerve_id (Fin 2)

theorem codiscrete_top_eq_isomorphisms :
    (⊤ : MorphismProperty (Codiscrete Bool)) = isomorphisms (Codiscrete Bool) := by
  ext X Y f
  exact iff_of_true trivial ⟨⟨(), rfl, rfl⟩⟩

theorem walkingIsoRelNerve :
    (⊤ : MorphismProperty (Codiscrete Bool)).IsRelativeNerve (𝟙 (nerve (Codiscrete Bool))) := by
  rw [codiscrete_top_eq_isomorphisms]
  exact isomorphisms_isRelativeNerve_id _

section Hammock

variable {D : Type u} [Category.{v} D] [Quiver.IsThin D] (W : MorphismProperty D)

theorem zigzags_eq_forward (hW : ∀ ⦃a b : D⦄ (w : a ⟶ b), W w → a = b) {x y : W.Zigzags}
    (σ : x ⟶ y) : ∃ f : x.as.obj ⟶ y.as.obj,
      σ = (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W f) := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => ?_
  induction p using Paths.induction with
  | id =>
    exact ⟨𝟙 _, (CategoryTheory.Quotient.sound _ (ZigzagRel.id _)).symm⟩
  | @comp a b c p q ih =>
    obtain ⟨f, hf⟩ := ih
    rcases q with g | ⟨w, hw⟩
    · refine ⟨f ≫ g, ?_⟩
      rw [Functor.map_comp, hf]
      exact ((CategoryTheory.Quotient.sound _ (ZigzagRel.comp f g)).trans
        (Functor.map_comp _ _ _)).symm
    · obtain ⟨b⟩ := b
      obtain ⟨c⟩ := c
      obtain rfl : c = b := hW w hw
      obtain rfl : w = 𝟙 _ := Subsingleton.elim _ _
      refine ⟨f, ?_⟩
      rw [Functor.map_comp, hf]
      refine (congrArg (_ ≫ ·) (CategoryTheory.Quotient.sound _ (ZigzagRel.invId _ hw))).trans ?_
      exact Category.comp_id _

theorem zigzags_subsingleton (hW : ∀ ⦃a b : D⦄ (w : a ⟶ b), W w → a = b)
    (x y : W.Zigzags) : Subsingleton (x ⟶ y) := by
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨f, hf⟩ := zigzags_eq_forward W hW σ
  obtain ⟨g, hg⟩ := zigzags_eq_forward W hW τ
  rw [hf, hg, Subsingleton.elim f g]

end Hammock

theorem kanComplex_of_subsingleton (Z : SSet.{u}) (hZ : ∀ k, Subsingleton (Z.obj k)) :
    KanComplex Z := by
  rw [KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h : i = 0
    exacts [⟨1, h ▸ by simp⟩, ⟨0, Ne.symm h⟩]
  refine ⟨yonedaEquiv.symm (Z.map (SimplexCategory.σ (Fin.last n)).op (yonedaEquiv (f j hj))),
    fun j' hj' => yonedaEquiv.injective (Subsingleton.elim _ _)⟩

theorem isWeakEquivalence_id (X : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 X) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact .refl g⟩,
    fun h h' hh => by simpa only [Category.id_comp] using hh⟩

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

theorem hammockDiagrams_isThin (W : MorphismProperty C) (J : Type) [SmallCategory J] :
    Quiver.IsThin (W.hammockDiagrams J).FullSubcategory := fun _ _ =>
  ⟨fun _ _ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩

theorem hammockWeq_identities_eq (J : Type) [SmallCategory J]
    ⦃a b : ((identities C).hammockDiagrams J).FullSubcategory⦄ (w : a ⟶ b)
    (hw : (identities C).hammockWeq J w) : a = b := by
  have hobj : ∀ j, a.obj.obj j = b.obj.obj j := fun j => by
    obtain ⟨i, hi⟩ := (ofHoms_iff _ _).1 (hw j)
    exact (congrArg Arrow.left hi).trans (congrArg Arrow.right hi).symm
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain rfl : a = b := CategoryTheory.Functor.ext hobj (fun _ _ _ => Subsingleton.elim _ _)
  rfl

theorem hammockLocalization_identities_subsingleton (X Y : C) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((identities C).hammockLocalization X Y).obj k) := by
  have := hammockDiagrams_isThin (identities C) (SimplexCategory.toCat.obj k.unop)
  exact zigzags_subsingleton _ (hammockWeq_identities_eq _) _ _

def finTwoHammockFibrantReplacement : (identities (Fin 2)).HammockFibrantReplacement where
  carrier := (identities (Fin 2)).HammockLocalization
  functor := EnrichedFunctor.id SSet _
  isDwyerKanEquivalence :=
    { essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩
      isWeakEquivalence _ _ := isWeakEquivalence_id _ }
  kanComplex X Y :=
    kanComplex_of_subsingleton _ (hammockLocalization_identities_subsingleton X.obj Y.obj)



section WalkingWeq

abbrev topFinTwo : MorphismProperty (Fin 2) := ⊤

def capRow {J : Type} (a D : J → Fin 2) (j : J) : Fin 2 := if a j = 0 then D j else 1

theorem le_capRow {J : Type} (a D : J → Fin 2) (j : J) : D j ≤ capRow a D j := by
  unfold capRow
  split_ifs
  exacts [le_rfl, Fin.le_last _]

variable {J : Type} [SmallCategory J] (a : J → Fin 2)

abbrev CapMono : Prop := ∀ ⦃i j : J⦄, (i ⟶ j) → a i ≤ a j

theorem capRow_mono (ha : CapMono a) {D : J → Fin 2} {i j : J} (hD : D i ≤ D j)
    (f : i ⟶ j) :
    capRow a D i ≤ capRow a D j := by
  have h := ha f
  unfold capRow
  split_ifs with hi hj hj
  · exact hD
  · exact Fin.le_last _
  · exact absurd (le_antisymm (hj ▸ h) (Fin.zero_le _)) hi
  · exact le_rfl

def capDiagram (ha : CapMono a) (D : J ⥤ Fin 2) : J ⥤ Fin 2 where
  obj := capRow a D.obj
  map f := homOfLE (capRow_mono a ha (leOfHom (D.map f)) f)

def capMorphism (ha : CapMono a) :
    LocalizerMorphism (topFinTwo.hammockWeq J) (topFinTwo.hammockWeq J) where
  functor :=
    { obj D := ⟨capDiagram a ha D.obj, fun _ _ _ => trivial⟩
      map {D D'} η := ObjectProperty.homMk
        { app j := homOfLE (by
            unfold capDiagram capRow
            dsimp only
            split_ifs
            exacts [leOfHom (η.hom.app j), le_rfl]) } }
  map _ _ _ _ _ := trivial

def toCap (ha : CapMono a) (D : (topFinTwo.hammockDiagrams J).FullSubcategory) :
    D ⟶ (capMorphism a ha).functor.obj D :=
  ObjectProperty.homMk { app j := homOfLE (le_capRow a D.obj.obj j) }

instance (J : Type) [SmallCategory J] :
    Quiver.IsThin (topFinTwo.hammockDiagrams J).FullSubcategory :=
  hammockDiagrams_isThin topFinTwo J

abbrev constCol (J : Type) [SmallCategory J] (x : Fin 2) :
    (topFinTwo.hammockDiagrams J).FullSubcategory :=
  ⟨(Functor.const J).obj x, fun _ _ _ => trivial⟩

def capHammock (ha : CapMono a) (x y : Fin 2)
    (σ : topFinTwo.hammockConst J x ⟶ topFinTwo.hammockConst J y) :
    topFinTwo.hammockConst J x ⟶ topFinTwo.hammockConst J y :=
  (CategoryTheory.Quotient.functor (ZigzagRel _)).map (ψ₁ _ (toCap a ha (constCol J x))) ≫
    (capMorphism a ha).zigzags.map σ ≫
    (CategoryTheory.Quotient.functor (ZigzagRel _)).map
      (ψ₂ _ (toCap a ha (constCol J y)) fun _ => trivial)

theorem restrict_capMorphism {J' : Type} [SmallCategory J'] (ha : CapMono a) (e : J' ⥤ J)
    {A B : (topFinTwo.hammockWeq J).Zigzags} (σ : A ⟶ B) :
    (topFinTwo.hammockRestrict e).zigzags.map ((capMorphism a ha).zigzags.map σ) =
      (capMorphism (fun j => a (e.obj j)) (fun _ _ f => ha (e.map f))).zigzags.map
        ((topFinTwo.hammockRestrict e).zigzags.map σ) := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => ?_
  induction p using Paths.induction with
  | id => rfl
  | comp p q ih =>
    rw [Functor.map_comp]
    refine ((capMorphism a ha).zigzags ⋙ (topFinTwo.hammockRestrict e).zigzags).map_comp _ _
      |>.trans ?_
    erw [ih, Functor.map_comp (topFinTwo.hammockRestrict e).zigzags, Functor.map_comp]
    congr 1
    rcases q with q | q <;> rfl

theorem capMorphism_zero {A B : (topFinTwo.hammockWeq J).Zigzags} (σ : A ⟶ B) :
    (capMorphism (fun _ : J => 0) (fun _ _ _ => le_rfl)).zigzags.map σ = σ := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => ?_
  induction p using Paths.induction with
  | id => rfl
  | comp p q ih =>
    rw [Functor.map_comp]
    refine (Functor.map_comp _ _ _).trans ?_
    erw [ih]
    congr 1
    rcases q with q | q <;> rfl

theorem capMorphism_one {A B : (topFinTwo.hammockWeq J).Zigzags} (σ : A ⟶ B) :
    (capMorphism (fun _ : J => 1) (fun _ _ _ => le_rfl)).zigzags.map σ =
      (𝟙 (topFinTwo.hammockConst J 1) : _ ⟶ _) := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => ?_
  induction p using Paths.induction with
  | id => rfl
  | comp p q ih =>
    rw [Functor.map_comp]
    refine (Functor.map_comp _ _ _).trans ?_
    erw [ih, Category.id_comp]
    rcases q with q | ⟨q, hq⟩
    · exact (congrArg (fun g : constCol J 1 ⟶ constCol J 1 =>
        (CategoryTheory.Quotient.functor (ZigzagRel (topFinTwo.hammockWeq J))).map
          (ψ₁ (topFinTwo.hammockWeq J) g)) (Subsingleton.elim _ _)).trans
        (CategoryTheory.Quotient.sound _ (ZigzagRel.id _))
    · exact (congrArg (fun g : constCol J 1 ⟶ constCol J 1 =>
        (CategoryTheory.Quotient.functor (ZigzagRel (topFinTwo.hammockWeq J))).map
          (ψ₂ (topFinTwo.hammockWeq J) g fun _ => trivial)) (Subsingleton.elim _ (𝟙 _))).trans
        (CategoryTheory.Quotient.sound _ (ZigzagRel.invId _ fun _ => trivial))

variable (J) in
def oneHammock (x y : Fin 2) : topFinTwo.hammockConst J x ⟶ topFinTwo.hammockConst J y :=
  (CategoryTheory.Quotient.functor (ZigzagRel _)).map
      (ψ₁ _ (ObjectProperty.homMk { app _ := homOfLE (Fin.le_last x) } :
        constCol J x ⟶ constCol J 1)) ≫
    (CategoryTheory.Quotient.functor (ZigzagRel _)).map
      (ψ₂ _ (ObjectProperty.homMk { app _ := homOfLE (Fin.le_last y) } :
        constCol J y ⟶ constCol J 1) fun _ => trivial)

theorem capHammock_zero (x y : Fin 2)
    (σ : topFinTwo.hammockConst J x ⟶ topFinTwo.hammockConst J y) :
    capHammock (fun _ : J => 0) (fun _ _ _ => le_rfl) x y σ = σ := by
  unfold capHammock
  erw [capMorphism_zero]
  have h₁ : toCap (fun _ : J => 0) (fun _ _ _ => le_rfl) (constCol J x) = 𝟙 (constCol J x) :=
    Subsingleton.elim _ _
  have h₂ : toCap (fun _ : J => 0) (fun _ _ _ => le_rfl) (constCol J y) = 𝟙 (constCol J y) :=
    Subsingleton.elim _ _
  erw [h₁, h₂, CategoryTheory.Quotient.sound _ (ZigzagRel.id _),
    CategoryTheory.Quotient.sound _ (ZigzagRel.invId _ fun _ => trivial)]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem capHammock_one (x y : Fin 2)
    (σ : topFinTwo.hammockConst J x ⟶ topFinTwo.hammockConst J y) :
    capHammock (fun _ : J => 1) (fun _ _ _ => le_rfl) x y σ = oneHammock J x y := by
  unfold capHammock
  erw [capMorphism_one, Category.id_comp]
  rfl

theorem restrict_capHammock {J' : Type} [SmallCategory J'] (ha : CapMono a) (e : J' ⥤ J)
    (x y : Fin 2) (σ : topFinTwo.hammockConst J x ⟶ topFinTwo.hammockConst J y) :
    (topFinTwo.hammockRestrict e).zigzags.map (capHammock a ha x y σ) =
      capHammock (fun j => a (e.obj j)) (fun _ _ f => ha (e.map f)) x y
        ((topFinTwo.hammockRestrict e).zigzags.map σ) := by
  unfold capHammock
  refine (Functor.map_comp _ _ _).trans ?_
  erw [Functor.map_comp, restrict_capMorphism]
  rfl

theorem restrict_oneHammock {J' : Type} [SmallCategory J'] (e : J' ⥤ J) (x y : Fin 2) :
    (topFinTwo.hammockRestrict e).zigzags.map (oneHammock J x y) = oneHammock J' x y := by
  unfold oneHammock
  exact Functor.map_comp _ _ _

end WalkingWeq

section Contraction

abbrev homSpace (x y : Fin 2) : SSet.{0} := topFinTwo.hammockLocalization x y

def rowOf {k : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{0}).obj k) :
    SimplexCategory.toCat.obj k.unop → Fin 2 :=
  fun j => (stdSimplex.asOrderHom α).toFun j

theorem rowOf_mono {k : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{0}).obj k) :
    CapMono (rowOf α) :=
  fun _ _ f => (stdSimplex.asOrderHom α).monotone (leOfHom f)

def contractionApp (x y : Fin 2) {k : SimplexCategoryᵒᵖ} (σ : (homSpace x y).obj k)
    (α : (Δ[1] : SSet.{0}).obj k) : (homSpace x y).obj k :=
  capHammock (rowOf α) (rowOf_mono α) x y σ

theorem rowOf_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (α : (Δ[1] : SSet.{0}).obj k)
    (j : SimplexCategory.toCat.obj k'.unop) :
    rowOf ((Δ[1] : SSet.{0}).map θ α) j =
      rowOf α ((SimplexCategory.toCat.map θ.unop).toFunctor.obj j) :=
  rfl

theorem contractionApp_naturality (x y : Fin 2) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (σ : (homSpace x y).obj k) (α : (Δ[1] : SSet.{0}).obj k) :
    (homSpace x y).map θ (contractionApp x y σ α) =
      contractionApp x y ((homSpace x y).map θ σ) ((Δ[1] : SSet.{0}).map θ α) := by
  have h := restrict_capHammock (rowOf α) (rowOf_mono α)
    (SimplexCategory.toCat.map θ.unop).toFunctor x y σ
  have e : rowOf ((Δ[1] : SSet.{0}).map θ α) =
      fun j => rowOf α ((SimplexCategory.toCat.map θ.unop).toFunctor.obj j) :=
    funext (rowOf_map θ α)
  unfold contractionApp
  generalize rowOf_mono ((Δ[1] : SSet.{0}).map θ α) = hm
  revert hm
  rw [e]
  intro hm
  exact h

noncomputable def contraction (x y : Fin 2) : homSpace x y ⊗ Δ[1] ⟶ homSpace x y where
  app k := TypeCat.ofHom fun p => contractionApp x y p.1 p.2
  naturality k k' θ := by
    ext p
    exact (contractionApp_naturality x y θ p.1 p.2).symm

def oneMap (x y : Fin 2) : 𝟙_ SSet.{0} ⟶ homSpace x y where
  app k := TypeCat.ofHom fun _ => oneHammock (SimplexCategory.toCat.obj k.unop) x y
  naturality k k' θ := by
    ext
    exact (restrict_oneHammock (SimplexCategory.toCat.map θ.unop).toFunctor x y).symm

noncomputable def contractionHomotopy (x y : Fin 2) :
    SSet.Homotopy (𝟙 (homSpace x y)) (toUnit _ ≫ oneMap x y) where
  h := contraction x y
  h₀ := by
    ext k σ
    exact capHammock_zero x y σ
  h₁ := by
    ext k σ
    exact capHammock_one x y σ
  rel := by
    ext k ⟨⟨_, h⟩, _⟩
    simp at h

end Contraction

noncomputable def homotopyPrecomp {X Y K : SSet.{u}} (c : Y ⟶ X) {g g' : X ⟶ K}
    (H : SSet.Homotopy g g') : SSet.Homotopy (c ≫ g) (c ≫ g') where
  h := c ▷ _ ≫ H.h
  h₀ := by
    change ι₀ ≫ c ▷ _ ≫ H.h = c ≫ g
    rw [ι₀_comp_assoc, SSet.Homotopy.h₀]
  h₁ := by
    change ι₁ ≫ c ▷ _ ≫ H.h = c ≫ g'
    rw [ι₁_comp_assoc, SSet.Homotopy.h₁]
  rel := by
    ext k ⟨⟨_, h⟩, _⟩
    simp at h

noncomputable def homotopyPostcomp {X K K' : SSet.{u}} {g g' : X ⟶ K}
    (H : SSet.Homotopy g g') (c : K ⟶ K') : SSet.Homotopy (g ≫ c) (g' ≫ c) where
  h := H.h ≫ c
  h₀ := by
    change ι₀ ≫ H.h ≫ c = g ≫ c
    rw [← Category.assoc, SSet.Homotopy.h₀]
  h₁ := by
    change ι₁ ≫ H.h ≫ c = g' ≫ c
    rw [← Category.assoc, SSet.Homotopy.h₁]
  rel := by
    ext k ⟨⟨_, h⟩, _⟩
    simp at h

theorem eqvGen_precomp {X Y K : SSet.{u}} (c : Y ⟶ X) {g g' : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K => Nonempty (SSet.Homotopy a b)) g g') :
    Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (SSet.Homotopy a b)) (c ≫ g) (c ≫ g') := by
  induction h with
  | rel _ _ hab => exact .rel _ _ ⟨homotopyPrecomp c hab.some⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem isWeakEquivalence_toUnit_homSpace (x y : Fin 2) :
    SSet.IsWeakEquivalence (toUnit (homSpace x y)) := by
  intro K _
  have hc : oneMap x y ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  refine ⟨fun g => ⟨oneMap x y ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · refine .symm _ _ (.rel _ _ ⟨?_⟩)
    have H := homotopyPostcomp (contractionHomotopy x y) g
    rwa [Category.id_comp, Category.assoc] at H
  · have H := eqvGen_precomp (oneMap x y) hh
    rwa [← Category.assoc, hc, Category.id_comp, ← Category.assoc, hc, Category.id_comp] at H

structure ChaoticPair : Type where
  pt : Fin 2

instance : Category.{0} ChaoticPair where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

noncomputable instance : SimplicialCategory ChaoticPair where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _
  homEquiv :=
    { toFun _ := 𝟙 _
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv _ := toUnit_unique _ _ }
  homEquiv_id _ := toUnit_unique _ _
  homEquiv_comp _ _ := toUnit_unique _ _

theorem unit_subsingleton (k : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{0}).obj k) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (toUnit_unique _ _)⟩

noncomputable def walkingWeqReplacement :
    (⊤ : MorphismProperty (Fin 2)).HammockFibrantReplacement where
  carrier := ChaoticPair
  functor :=
    { obj X := ⟨X.obj⟩
      map _ _ := toUnit _
      map_id _ := toUnit_unique _ _
      map_comp _ _ _ := toUnit_unique _ _ }
  isDwyerKanEquivalence :=
    { essSurj := ⟨fun Y => ⟨⟨ChaoticPair.pt Y⟩, ⟨Iso.refl _⟩⟩⟩
      isWeakEquivalence X Y := isWeakEquivalence_toUnit_homSpace X.obj Y.obj }
  kanComplex _ _ := kanComplex_of_subsingleton _ unit_subsingleton

section WalkingWeqNerve

def finTwoToPoint : nerve (Fin 2) ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _

theorem quasicategory_point : Quasicategory (Δ[0] : SSet.{0}) where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

theorem point_subsingleton (k : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{0}).obj k) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

theorem point_edge_invStruct {x y : (Δ[0] : SSet.{0}) _⦋0⦌} (e : Edge x y) :
    Nonempty e.InvStruct := by
  obtain rfl : x = y := (point_subsingleton _).elim _ _
  obtain rfl : e = Edge.id x := Edge.ext ((point_subsingleton _).elim _ _)
  exact ⟨Edge.InvStruct.invStructId x⟩

theorem finTwoToPoint_comp_isInvertedOnNerve {B : SSet.{0}} [B.Quasicategory]
    (g : (Δ[0] : SSet.{0}) ⟶ B) :
    (⊤ : MorphismProperty (Fin 2)).IsInvertedOnNerve (finTwoToPoint ≫ g) := fun _ _ f _ =>
  edge_isIso_of_invStruct ((point_edge_invStruct ((nerve.edgeMk f).map finTwoToPoint)).some.map g)

theorem range_pre_finTwoToPoint_le (B : SSet.{0}) [B.Quasicategory] :
    Subcomplex.range ((MonoidalClosed.pre finTwoToPoint).app B) ≤
      (⊤ : MorphismProperty (Fin 2)).invertingFunctors B := by
  intro k σ hσ i
  obtain ⟨τ, hτ⟩ := hσ
  obtain ⟨g, hg⟩ := exists_diagramVertex_eq
    (((ihom (Δ[0] : SSet.{0})).obj B).map (SimplexCategory.const ⦋0⦌ k.unop i).op τ)
  refine ⟨finTwoToPoint ≫ g, finTwoToPoint_comp_isInvertedOnNerve g, ?_⟩
  rw [← pre_app_diagramVertex, hg, ← hτ]
  have h := NatTrans.naturality_apply ((MonoidalClosed.pre finTwoToPoint).app B)
    (SimplexCategory.const ⦋0⦌ k.unop i).op τ
  exact h.symm

theorem walkingWeq_isRelativeNerve_of
    (h : ∀ (B : SSet.{0}) [B.Quasicategory],
      IsCategoricalEquivalence (Subcomplex.lift _ (range_pre_finTwoToPoint_le B))) :
    (⊤ : MorphismProperty (Fin 2)).IsRelativeNerve finTwoToPoint where
  quasicategory := quasicategory_point
  universal B _ := ⟨range_pre_finTwoToPoint_le B, h B⟩

end WalkingWeqNerve

end HT.Witnesses.AlgebraicTopology.Quasicategory.Model.RelativeCategory
