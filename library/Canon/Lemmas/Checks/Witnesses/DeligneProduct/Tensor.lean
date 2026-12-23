import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal.Sanity
import Canon.Lemmas.DeligneMonoidal.BoxDense

/-!
# The Deligne product is unique as a homomorphism of bicategories

Two Deligne products `C ⊠ D` and `C ⊠' D` on the bicategory of finite semisimple linear categories
are equivalent, by an equivalence that takes `x ⊠ y` to `x ⊠' y`.  These equivalences are natural in
`C` and `D`: they form a transformation between the two tensor homomorphisms.  Its naturality
squares are the isomorphisms of pure tensors, so the tensor product of 2-cells, its unit constraint
and the tensorator are determined by their values on pure tensors.

## Main definitions and results

* `Checks.DeligneProduct.comparison`: the transformation.
* `Checks.DeligneProduct.exists_transformation`: it exists, and its components are equivalences.
-/

universe w v u

open CategoryTheory Bicategory TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Checks.DeligneProduct

open FinSemisimpleLinCat

variable {k : Type w} [Field k] {S S' : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}
  (B : DeligneBox S) (B' : DeligneBox S') {C C' D D' : FinSemisimpleLinCat.{w, v, u} k}

private theorem exists_comparisonAt (C D : FinSemisimpleLinCat.{w, v, u} k) :
    ∃ e : S.tensorObj C D ⟶ S'.tensorObj C D, e.functor.IsEquivalence ∧
      Nonempty (B.box C D ⋙ e.functor ≅ B'.box C D) := by
  obtain ⟨F, _, _, h⟩ := B.exists_equivalence B' C D
  exact ⟨⟨F.functor⟩, inferInstance, h⟩

/-- The equivalence from one Deligne product of two categories to another. -/
def comparisonAt (C D : FinSemisimpleLinCat.{w, v, u} k) : S.tensorObj C D ⟶ S'.tensorObj C D :=
  (exists_comparisonAt B B' C D).choose

instance (C D : FinSemisimpleLinCat.{w, v, u} k) : (comparisonAt B B' C D).functor.IsEquivalence :=
  (exists_comparisonAt B B' C D).choose_spec.1

/-- It takes pure tensors to pure tensors. -/
def comparisonPure (C D : FinSemisimpleLinCat.{w, v, u} k) :
    B.box C D ⋙ (comparisonAt B B' C D).functor ≅ B'.box C D :=
  (exists_comparisonAt B B' C D).choose_spec.2.some

/-- The naturality square of the equivalences. -/
def comparisonSquare (F : C ⟶ C') (G : D ⟶ D') :
    S.tensorHom F G ≫ comparisonAt B B' C' D' ≅ comparisonAt B B' C D ≫ S'.tensorHom F G :=
  Hom.isoMk ((B.isDeligneProduct C D).isLinearDense.liftIso
    (F := (S.tensorHom F G ≫ comparisonAt B B' C' D').functor)
    (G := (comparisonAt B B' C D ≫ S'.tensorHom F G).functor)
    (Functor.isoWhiskerRight (B.boxMap F G) (comparisonAt B B' C' D').functor ≪≫
      Functor.isoWhiskerLeft (F.functor.prod G.functor) (comparisonPure B B' C' D') ≪≫
      (B'.boxMap F G).symm ≪≫
      (Functor.isoWhiskerRight (comparisonPure B B' C D) (S'.tensorHom F G).functor).symm))

/-- Its components at pure tensors. -/
theorem comparisonSquare_pure (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D) :
    NatTrans.app (comparisonSquare B B' F G).hom (B.pure x y) =
      (comparisonAt B B' C' D').functor.map (B.mapPure F G x y).hom ≫
        (comparisonPure B B' C' D').hom.app (F.functor.obj x, G.functor.obj y) ≫
        (B'.mapPure F G x y).inv ≫
        (S'.tensorHom F G).functor.map ((comparisonPure B B' C D).inv.app (x, y)) :=
  (B.isDeligneProduct C D).isLinearDense.lift_app _ (x, y)

/-- The isomorphisms of pure tensors are natural in the two 1-cells. -/
theorem pureHom_mapPure_inv {F F₁ : C ⟶ C'} {G G₁ : D ⟶ D'} (η : F ⟶ F₁) (θ : G ⟶ G₁) (x : C)
    (y : D) :
    B.pureHom (NatTrans.app η x) (NatTrans.app θ y) ≫ (B.mapPure F₁ G₁ x y).inv =
      (B.mapPure F G x y).inv ≫ NatTrans.app (S.tensor.map₂ (η ×ₘ θ)) (B.pure x y) :=
  ((Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (B.boxMap_map₂ η θ x y)).trans
    (Category.assoc _ _ _))).symm

/-- The naturality squares are natural in the two 1-cells. -/
theorem comparisonSquare_naturality {F F₁ : C ⟶ C'} {G G₁ : D ⟶ D'} (η : F ⟶ F₁) (θ : G ⟶ G₁) :
    S.tensor.map₂ (η ×ₘ θ) ▷ comparisonAt B B' C' D' ≫ (comparisonSquare B B' F₁ G₁).hom =
      (comparisonSquare B B' F G).hom ≫ comparisonAt B B' C D ◁ S'.tensor.map₂ (η ×ₘ θ) :=
  B.hom₂_ext_pure fun x y => by
    change (comparisonAt B B' C' D').functor.map
        (NatTrans.app (S.tensor.map₂ (η ×ₘ θ)) (B.pure x y)) ≫
      NatTrans.app (comparisonSquare B B' F₁ G₁).hom (B.pure x y) =
        NatTrans.app (comparisonSquare B B' F G).hom (B.pure x y) ≫
          NatTrans.app (S'.tensor.map₂ (η ×ₘ θ)) ((comparisonAt B B' C D).functor.obj (B.pure x y))
    have h₁ := (comparisonPure B B' C' D').hom.naturality
      (NatTrans.app η x ×ₘ NatTrans.app θ y :
        (F.functor.obj x, G.functor.obj y) ⟶ (F₁.functor.obj x, G₁.functor.obj y))
    have h₂ := NatTrans.naturality
      (S'.tensor.map₂ (η ×ₘ θ) : S'.tensorHom F G ⟶ S'.tensorHom F₁ G₁)
      ((comparisonPure B B' C D).inv.app (x, y))
    have h₃ := pureHom_mapPure_inv B' η θ x y
    rw [comparisonSquare_pure, comparisonSquare_pure, ← Functor.map_comp_assoc]
    refine (congrArg (fun t => (comparisonAt B B' C' D').functor.map t ≫ _)
      (B.boxMap_map₂ η θ x y)).trans ?_
    rw [Functor.map_comp_assoc]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₃).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)))))))

/-- The naturality square of two identities. -/
theorem comparisonSquare_id (C D : FinSemisimpleLinCat.{w, v, u} k) :
    (comparisonSquare B B' (𝟙 C) (𝟙 D)).hom ≫ comparisonAt B B' C D ◁ (S'.tensorIdIso C D).hom =
      (S.tensorIdIso C D).hom ▷ comparisonAt B B' C D ≫ (λ_ (comparisonAt B B' C D)).hom ≫
        (ρ_ (comparisonAt B B' C D)).inv :=
  B.hom₂_ext_pure fun x y => by
    change NatTrans.app (comparisonSquare B B' (𝟙 C) (𝟙 D)).hom (B.pure x y) ≫
      NatTrans.app (S'.tensorIdIso C D).hom ((comparisonAt B B' C D).functor.obj (B.pure x y)) =
        (comparisonAt B B' C D).functor.map (NatTrans.app (S.tensorIdIso C D).hom (B.pure x y)) ≫
          𝟙 _ ≫ 𝟙 _
    have h₁ := NatTrans.naturality (S'.tensorIdIso C D).hom
      ((comparisonPure B B' C D).inv.app (x, y))
    rw [comparisonSquare_pure]
    simp only [Category.assoc]
    refine Eq.trans (congrArg (_ ≫ _ ≫ _ ≫ ·) h₁) ?_
    rw [B.boxMap_id, B'.boxMap_id]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((B'.mapPure (𝟙 C) (𝟙 D) x y).inv_hom_id_assoc
      _)).trans (((comparisonPure B B' C D).app (x, y)).hom_inv_id.trans
        (Category.id_comp _).symm))

/-- The pasting of the isomorphisms of pure tensors for two composites. -/
private theorem paste {E : Type*} [Category* E] {a a₁ a₂ b c c₁ d d₀ d' z y y₁ : E} {p : a ⟶ b}
    {q : b ⟶ c} {r : c ⟶ d} {s : d ⟶ d'} {t : d' ⟶ z} {p₁ : a ⟶ a₁} {p₂ : a₁ ⟶ a₂} {p₃ : a₂ ⟶ b}
    {t₀ : d ⟶ d₀} {s₀ : d₀ ⟶ z} {r₁ : c ⟶ c₁} {r₂ : c₁ ⟶ d₀} {n : a₁ ⟶ y} {m : y ⟶ z} {m₁ : y ⟶ y₁}
    {m₂ : y₁ ⟶ c₁} {n₀ : a₂ ⟶ y₁} {l : c₁ ⟶ y₁} (hp : p = p₁ ≫ p₂ ≫ p₃) (hs : s ≫ t = t₀ ≫ s₀)
    (hr : r ≫ t₀ = r₁ ≫ r₂) (hm : m = m₁ ≫ m₂ ≫ r₂ ≫ s₀) (hn : n ≫ m₁ = p₂ ≫ n₀)
    (hn₀ : n₀ = p₃ ≫ q ≫ r₁ ≫ l) (hl : l ≫ m₂ = 𝟙 _) :
    (p ≫ q ≫ r ≫ s) ≫ t = p₁ ≫ 𝟙 _ ≫ n ≫ 𝟙 _ ≫ m ≫ 𝟙 _ := by
  simp only [Category.assoc, Category.id_comp, Category.comp_id, hs, reassoc_of% hr, hm,
    reassoc_of% hn, hn₀, reassoc_of% hl, hp]

/-- The naturality square of two composites. -/
theorem comparisonSquare_comp {C'' D'' : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ C')
    (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'') :
    (comparisonSquare B B' (F ≫ F') (G ≫ G')).hom ≫
        comparisonAt B B' C D ◁ (S'.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom =
      (S.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom ▷ comparisonAt B B' C'' D'' ≫ (α_ _ _ _).hom ≫
        S.tensorHom F G ◁ (comparisonSquare B B' F' G').hom ≫ (α_ _ _ _).inv ≫
        (comparisonSquare B B' F G).hom ▷ S'.tensorHom F' G' ≫ (α_ _ _ _).hom :=
  B.hom₂_ext_pure fun x y => by
    have h := B.boxMap_comp F F' G G' x y
    have h' := B'.boxMap_comp F F' G G' x y
    change NatTrans.app (comparisonSquare B B' (F ≫ F') (G ≫ G')).hom (B.pure x y) ≫
      NatTrans.app (S'.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom
        ((comparisonAt B B' C D).functor.obj (B.pure x y)) =
      (comparisonAt B B' C'' D'').functor.map
          (NatTrans.app (S.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom (B.pure x y)) ≫ 𝟙 _ ≫
        NatTrans.app (comparisonSquare B B' F' G').hom
          ((S.tensorHom F G).functor.obj (B.pure x y)) ≫
        𝟙 _ ≫ (S'.tensorHom F' G').functor.map
          (NatTrans.app (comparisonSquare B B' F G).hom (B.pure x y)) ≫ 𝟙 _
    rw [comparisonSquare_pure]
    refine paste (p₂ := (comparisonAt B B' C'' D'').functor.map ((S.tensorHom F' G').functor.map
        (B.mapPure F G x y).hom))
      (p₃ := (comparisonAt B B' C'' D'').functor.map
        (B.mapPure F' G' (F.functor.obj x) (G.functor.obj y)).hom)
      (t₀ := NatTrans.app (S'.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom (B'.pure x y))
      (r₁ := (B'.mapPure F' G' (F.functor.obj x) (G.functor.obj y)).inv)
      (r₂ := (S'.tensorHom F' G').functor.map (B'.mapPure F G x y).inv)
      (s₀ := (S'.tensorHom F' G').functor.map ((S'.tensorHom F G).functor.map
        ((comparisonPure B B' C D).inv.app (x, y))))
      (m₁ := (S'.tensorHom F' G').functor.map ((comparisonAt B B' C' D').functor.map
        (B.mapPure F G x y).hom))
      (m₂ := (S'.tensorHom F' G').functor.map
        ((comparisonPure B B' C' D').hom.app (F.functor.obj x, G.functor.obj y)))
      (n₀ := NatTrans.app (comparisonSquare B B' F' G').hom
        (B.pure (F.functor.obj x) (G.functor.obj y)))
      (l := (S'.tensorHom F' G').functor.map
        ((comparisonPure B B' C' D').inv.app (F.functor.obj x, G.functor.obj y)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h₁ := (Iso.inv_comp_eq (appIso (S.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')) (B.pure x y))).1 h
      exact (congrArg (comparisonAt B B' C'' D'').functor.map h₁).trans
        ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)))
    · exact NatTrans.naturality (S'.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom
        ((comparisonPure B B' C D).inv.app (x, y))
    · exact congrArg Iso.inv (Iso.ext h' :
        (appIso (S'.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')) (B'.pure x y)).symm ≪≫
            B'.mapPure (F ≫ F') (G ≫ G') x y =
          (S'.tensorHom F' G').functor.mapIso (B'.mapPure F G x y) ≪≫
            B'.mapPure F' G' (F.functor.obj x) (G.functor.obj y))
    · rw [comparisonSquare_pure, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    · exact (NatTrans.naturality (comparisonSquare B B' F' G').hom (B.mapPure F G x y).hom).symm
    · exact comparisonSquare_pure B B' F' G' _ _
    · exact ((S'.tensorHom F' G').functor.map_comp _ _).symm.trans ((congrArg _
        ((comparisonPure B B' C' D').app (F.functor.obj x, G.functor.obj y)).inv_hom_id).trans
        (CategoryTheory.Functor.map_id _ _))

/-- The equivalences of two Deligne products form a transformation of the tensor homomorphisms. -/
def comparison : S.tensor ⟶ S'.tensor where
  app X := comparisonAt B B' X.1 X.2
  naturality f := comparisonSquare B B' f.1 f.2
  naturality_naturality η := comparisonSquare_naturality B B' η.1 η.2
  naturality_id X := comparisonSquare_id B B' X.1 X.2
  naturality_comp f g := comparisonSquare_comp B B' f.1 g.1 f.2 g.2

include B B' in
/-- **The Deligne product is unique**: between the tensor homomorphisms of two Deligne products
there is a transformation that consists of equivalences and takes pure tensors to pure tensors. -/
theorem exists_transformation : ∃ e : S.tensor ⟶ S'.tensor,
    ∀ C D : FinSemisimpleLinCat.{w, v, u} k, (e.app (C, D)).functor.IsEquivalence ∧
      Nonempty (B.box C D ⋙ (e.app (C, D)).functor ≅ B'.box C D) :=
  ⟨comparison B B', fun C D => ⟨inferInstanceAs (comparisonAt B B' C D).functor.IsEquivalence,
    ⟨comparisonPure B B' C D⟩⟩⟩

end Checks.DeligneProduct

end
