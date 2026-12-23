import Canon.TensorCat.TC.Presentation.Rex

/-!
# 1-cells of `Rex_k` that are read on equivalent categories

Let the products of some finite families of categories be equivalent to other categories, and let
1-cells between the families be read as functors between these.  Then isomorphisms between
composites of the functors give 2-cells, and coherence of the isomorphisms gives coherence of the
2-cells.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.compCell`: the 2-cell from a composite of 1-cells.
* `ComparisonTheorems.TCPresentation.Points.compCell_assoc`, `compCell_id_left`, `compCell_id_right`,
  `compCell_naturality`: coherence.
-/

universe w v u

noncomputable section

open CategoryTheory Bicategory

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [CommRing k]

section Transport

variable {P₀ P₁ P₂ P₃ : Type u} [Category.{v} P₀] [Category.{v} P₁] [Category.{v} P₂]
  [Category.{v} P₃] {X₀ X₁ X₂ X₃ : RexOp.{w} k} {s₀ : P₀ ⥤ X₀.total} [s₀.IsEquivalence]
  {s₁ : P₁ ⥤ X₁.total} {s₂ : P₂ ⥤ X₂.total} {s₃ : P₃ ⥤ X₃.total}

/-- 2-cells are equal if they agree on the values of an equivalence. -/
theorem hom₂_ext_of_equivalence (s₀ : P₀ ⥤ X₀.total) [s₀.IsEquivalence] {f g : X₀ ⟶ X₁}
    {η θ : f ⟶ g} (h : ∀ x, η.natTrans.app (s₀.obj x) = θ.natTrans.app (s₀.obj x)) : η = θ :=
  RexOp.hom₂_ext (((Functor.whiskeringLeft _ _ _).obj s₀).map_injective
    (NatTrans.ext (funext h)))

section

variable {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {h : X₀ ⟶ X₂} {F : P₀ ⥤ P₁} {G : P₁ ⥤ P₂} {H : P₀ ⥤ P₂}
    (εf : s₀ ⋙ f.functor ≅ F ⋙ s₁) (εg : s₁ ⋙ g.functor ≅ G ⋙ s₂) (εh : s₀ ⋙ h.functor ≅ H ⋙ s₂)
    (c : F ⋙ G ≅ H) (hi : f.index ≫ g.index = h.index)

/-- The 2-cell from a composite of 1-cells that is read as a given isomorphism of functors. -/
def compCell : f ≫ g ≅ h :=
  RexOp.isoMk (((Functor.whiskeringLeft _ _ _).obj s₀).preimageIso
    ((Functor.associator s₀ f.functor g.functor).symm ≪≫ Functor.isoWhiskerRight εf g.functor ≪≫
      Functor.associator F s₁ g.functor ≪≫ Functor.isoWhiskerLeft F εg ≪≫
        (Functor.associator F G s₂).symm ≪≫ Functor.isoWhiskerRight c s₂ ≪≫ εh.symm)) hi

/-- The components of the 2-cell from a composite of 1-cells. -/
theorem compCell_hom_app (x : P₀) : (compCell εf εg εh c hi).hom.natTrans.app (s₀.obj x) =
    g.functor.map (εf.hom.app x) ≫ εg.hom.app (F.obj x) ≫ s₂.map (c.hom.app x) ≫ εh.inv.app x := by
  refine (congrArg (fun η => NatTrans.app η x)
    (((Functor.whiskeringLeft _ _ _).obj s₀).map_preimage _)).trans ?_
  simp

end

/-- A computation with composites of morphisms. -/
theorem assoc_aux {C : Type*} [Category C] {A B D E G H H' I J K L O : C} {a₁ : A ⟶ B} {a₂ : B ⟶ D}
    {a₃ : D ⟶ E} {a₄ : E ⟶ G} {a₅ : G ⟶ E} {a₆ : E ⟶ H} {a₇ : H ⟶ I} {a₈ : I ⟶ J} {p : A ⟶ G}
    {p' : B ⟶ G} {p'' : D ⟶ G} {κ : A ⟶ K} {κ' : B ⟶ L} {b₁ : K ⟶ L} {b₂ : L ⟶ O} {b₃ : O ⟶ I}
    {b₄ : D ⟶ H'} {b₅ : H' ⟶ O} {b₆ : O ⟶ L} {d : H' ⟶ H} (hp : p = a₁ ≫ p') (hp' : p' = a₂ ≫ p'')
    (hp'' : p'' = a₃ ≫ a₄) (hκ : κ' = a₂ ≫ b₄ ≫ b₅ ≫ b₆) (n₁ : a₁ ≫ κ' = κ ≫ b₁)
    (n₂ : a₃ ≫ a₆ = b₄ ≫ d) (n₃ : a₄ ≫ a₅ = 𝟙 _) (n₄ : b₆ ≫ b₂ = 𝟙 _) (n₅ : d ≫ a₇ = b₅ ≫ b₃) :
    p ≫ a₅ ≫ a₆ ≫ a₇ ≫ a₈ = κ ≫ b₁ ≫ b₂ ≫ b₃ ≫ a₈ := by
  subst hp hp' hp'' hκ
  simp only [Category.assoc]
  rw [reassoc_of% n₃, reassoc_of% n₂, reassoc_of% n₅, ← reassoc_of% n₁, reassoc_of% n₄]

/-- The 2-cells from composites of 1-cells are associative. -/
theorem compCell_assoc {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂} {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂}
    {f₁₃ : X₁ ⟶ X₃} {f₀₃ : X₀ ⟶ X₃} [s₁.IsEquivalence] {F₀₁ : P₀ ⥤ P₁} {F₁₂ : P₁ ⥤ P₂}
    {F₂₃ : P₂ ⥤ P₃} {F₀₂ : P₀ ⥤ P₂} {F₁₃ : P₁ ⥤ P₃} {F₀₃ : P₀ ⥤ P₃}
    (ε₀₁ : s₀ ⋙ f₀₁.functor ≅ F₀₁ ⋙ s₁) (ε₁₂ : s₁ ⋙ f₁₂.functor ≅ F₁₂ ⋙ s₂)
    (ε₂₃ : s₂ ⋙ f₂₃.functor ≅ F₂₃ ⋙ s₃) (ε₀₂ : s₀ ⋙ f₀₂.functor ≅ F₀₂ ⋙ s₂)
    (ε₁₃ : s₁ ⋙ f₁₃.functor ≅ F₁₃ ⋙ s₃) (ε₀₃ : s₀ ⋙ f₀₃.functor ≅ F₀₃ ⋙ s₃)
    (c₀₁₂ : F₀₁ ⋙ F₁₂ ≅ F₀₂) (c₁₂₃ : F₁₂ ⋙ F₂₃ ≅ F₁₃) (c₀₂₃ : F₀₂ ⋙ F₂₃ ≅ F₀₃)
    (c₀₁₃ : F₀₁ ⋙ F₁₃ ≅ F₀₃) (h₀₁₂ : f₀₁.index ≫ f₁₂.index = f₀₂.index)
    (h₁₂₃ : f₁₂.index ≫ f₂₃.index = f₁₃.index) (h₀₂₃ : f₀₂.index ≫ f₂₃.index = f₀₃.index)
    (h₀₁₃ : f₀₁.index ≫ f₁₃.index = f₀₃.index)
    (hc : ∀ x, F₂₃.map (c₀₁₂.hom.app x) ≫ c₀₂₃.hom.app x =
      c₁₂₃.hom.app (F₀₁.obj x) ≫ c₀₁₃.hom.app x) :
    (compCell ε₀₁ ε₁₂ ε₀₂ c₀₁₂ h₀₁₂).hom ▷ f₂₃ ≫ (compCell ε₀₂ ε₂₃ ε₀₃ c₀₂₃ h₀₂₃).hom =
      (α_ f₀₁ f₁₂ f₂₃).hom ≫ f₀₁ ◁ (compCell ε₁₂ ε₂₃ ε₁₃ c₁₂₃ h₁₂₃).hom ≫
        (compCell ε₀₁ ε₁₃ ε₀₃ c₀₁₃ h₀₁₃).hom := by
  refine hom₂_ext_of_equivalence s₀ fun x => ?_
  change f₂₃.functor.map ((compCell ε₀₁ ε₁₂ ε₀₂ c₀₁₂ h₀₁₂).hom.natTrans.app (s₀.obj x)) ≫
      (compCell ε₀₂ ε₂₃ ε₀₃ c₀₂₃ h₀₂₃).hom.natTrans.app (s₀.obj x) =
    𝟙 _ ≫ (compCell ε₁₂ ε₂₃ ε₁₃ c₁₂₃ h₁₂₃).hom.natTrans.app (f₀₁.functor.obj (s₀.obj x)) ≫
      (compCell ε₀₁ ε₁₃ ε₀₃ c₀₁₃ h₀₁₃).hom.natTrans.app (s₀.obj x)
  rw [compCell_hom_app, compCell_hom_app, compCell_hom_app, Category.id_comp]
  exact assoc_aux (f₂₃.functor.map_comp _ _) (f₂₃.functor.map_comp _ _) (f₂₃.functor.map_comp _ _)
    (compCell_hom_app ε₁₂ ε₂₃ ε₁₃ c₁₂₃ h₁₂₃ (F₀₁.obj x))
    ((compCell ε₁₂ ε₂₃ ε₁₃ c₁₂₃ h₁₂₃).hom.natTrans.naturality (ε₀₁.hom.app x))
    (ε₂₃.hom.naturality (c₀₁₂.hom.app x))
    ((f₂₃.functor.map_comp _ _).symm.trans ((congrArg f₂₃.functor.map
      (ε₀₂.inv_hom_id_app x)).trans (f₂₃.functor.map_id _)))
    (ε₁₃.inv_hom_id_app (F₀₁.obj x))
    ((s₃.map_comp _ _).symm.trans ((congrArg s₃.map (hc x)).trans (s₃.map_comp _ _)))

/-- A computation with composites of morphisms. -/
theorem unit_aux {C : Type*} [Category C] {A B D E : C} {p : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E}
    {e : A ⟶ E} {e' : E ⟶ A} {d : E ⟶ D} (n : p ≫ b = e ≫ d) (hd : d ≫ c = 𝟙 _)
    (he : e ≫ e' = 𝟙 _) :
    p ≫ b ≫ c ≫ e' = 𝟙 _ := by
  rw [reassoc_of% n, reassoc_of% hd, he]

/-- The 2-cell from the composite of an identity and a 1-cell is the left unitor. -/
theorem compCell_id_left {f : X₀ ⟶ X₀} {g : X₀ ⟶ X₁} {F : P₀ ⥤ P₀} {G : P₀ ⥤ P₁}
    (εf : s₀ ⋙ f.functor ≅ F ⋙ s₀) (εg : s₀ ⋙ g.functor ≅ G ⋙ s₁) (c : F ⋙ G ≅ G)
    (hi : f.index ≫ g.index = g.index) (hf : f = 𝟙 X₀) (ι : ∀ x, x ⟶ F.obj x)
    (hε : ∀ x, εf.hom.app x = eqToHom (by rw [hf]; rfl) ≫ s₀.map (ι x))
    (hc : ∀ x, G.map (ι x) ≫ c.hom.app x = 𝟙 _) (H : f ≫ g = 𝟙 X₀ ≫ g) :
    (compCell εf εg εg c hi).hom = eqToHom H ≫ (λ_ g).hom := by
  subst hf
  refine hom₂_ext_of_equivalence s₀ fun x => ?_
  have h : (eqToHom H ≫ (λ_ g).hom).natTrans.app (s₀.obj x) = 𝟙 _ := Category.id_comp (𝟙 _)
  rw [compCell_hom_app, h, hε]
  refine unit_aux (d := s₁.map (G.map (ι x))) ?_
    ((s₁.map_comp _ _).symm.trans ((congrArg s₁.map (hc x)).trans (s₁.map_id _)))
    (εg.hom_inv_id_app x)
  exact (congrArg (fun u => g.functor.map u ≫ _) (Category.id_comp _)).trans
    (εg.hom.naturality (ι x))

/-- The 2-cell from the composite of a 1-cell and an identity is the right unitor. -/
theorem compCell_id_right {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₁} {F : P₀ ⥤ P₁} {G : P₁ ⥤ P₁}
    (εf : s₀ ⋙ f.functor ≅ F ⋙ s₁) (εg : s₁ ⋙ g.functor ≅ G ⋙ s₁) (c : F ⋙ G ≅ F)
    (hi : f.index ≫ g.index = f.index) (hg : g = 𝟙 X₁) (ι : ∀ x, x ⟶ G.obj x)
    (hε : ∀ x, εg.hom.app x = eqToHom (by rw [hg]; rfl) ≫ s₁.map (ι x))
    (hc : ∀ x, ι (F.obj x) ≫ c.hom.app x = 𝟙 _) (H : f ≫ g = f ≫ 𝟙 X₁) :
    (compCell εf εg εf c hi).hom = eqToHom H ≫ (ρ_ f).hom := by
  subst hg
  refine hom₂_ext_of_equivalence s₀ fun x => ?_
  have h : (eqToHom H ≫ (ρ_ f).hom).natTrans.app (s₀.obj x) = 𝟙 _ := Category.id_comp (𝟙 _)
  rw [compCell_hom_app, h, hε]
  exact unit_aux (congrArg (_ ≫ ·) (Category.id_comp _))
    ((s₁.map_comp _ _).symm.trans ((congrArg s₁.map (hc x)).trans (s₁.map_id _)))
    (εf.hom_inv_id_app x)

/-- A computation with composites of morphisms. -/
theorem naturality_aux {C : Type*} [Category C] {A B D E G H I J K L O Q R : C} {m₁ : A ⟶ B}
    {m₂ : B ⟶ D} {m₃ : D ⟶ E} {m₄ : E ⟶ G} {m₅ : G ⟶ H} {m₆ : H ⟶ I} {u₁ : B ⟶ J} {u₂ : J ⟶ E}
    {v₁ : A ⟶ K} {v₂ : K ⟶ J} {w₁ : J ⟶ L} {w₂ : L ⟶ G} {z₁ : K ⟶ O} {z₂ : O ⟶ L} {y₁ : O ⟶ Q}
    {y₂ : Q ⟶ H} {t₁ : Q ⟶ R} {t₂ : R ⟶ I} (n₁ : m₂ ≫ m₃ = u₁ ≫ u₂) (n₂ : m₁ ≫ u₁ = v₁ ≫ v₂)
    (n₃ : u₂ ≫ m₄ = w₁ ≫ w₂) (n₄ : v₂ ≫ w₁ = z₁ ≫ z₂) (n₅ : (z₂ ≫ w₂) ≫ m₅ = y₁ ≫ y₂)
    (n₆ : y₂ ≫ m₆ = t₁ ≫ t₂) :
    (m₁ ≫ m₂) ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆ = (v₁ ≫ z₁ ≫ y₁ ≫ t₁) ≫ t₂ := by
  rw [Category.assoc] at n₅
  simp only [Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% n₃, reassoc_of% n₄, reassoc_of% n₅, n₆]

/-- The 2-cells from composites of 1-cells are natural. -/
theorem compCell_naturality {f f' : X₀ ⟶ X₁} {g g' : X₁ ⟶ X₂} {h h' : X₀ ⟶ X₂} {F F' : P₀ ⥤ P₁}
    {G G' : P₁ ⥤ P₂} {H H' : P₀ ⥤ P₂} {εf : s₀ ⋙ f.functor ≅ F ⋙ s₁} {εg : s₁ ⋙ g.functor ≅ G ⋙ s₂}
    {εh : s₀ ⋙ h.functor ≅ H ⋙ s₂} {c : F ⋙ G ≅ H} {hi : f.index ≫ g.index = h.index}
    {εf' : s₀ ⋙ f'.functor ≅ F' ⋙ s₁} {εg' : s₁ ⋙ g'.functor ≅ G' ⋙ s₂}
    {εh' : s₀ ⋙ h'.functor ≅ H' ⋙ s₂} {c' : F' ⋙ G' ≅ H'} {hi' : f'.index ≫ g'.index = h'.index}
    {a : f ⟶ f'} {b : g ⟶ g'} {d : h ⟶ h'} {A : F ⟶ F'} {B : G ⟶ G'} {D : H ⟶ H'}
    (ha : ∀ x, a.natTrans.app (s₀.obj x) ≫ εf'.hom.app x = εf.hom.app x ≫ s₁.map (A.app x))
    (hb : ∀ x, b.natTrans.app (s₁.obj x) ≫ εg'.hom.app x = εg.hom.app x ≫ s₂.map (B.app x))
    (hd : ∀ x, d.natTrans.app (s₀.obj x) ≫ εh'.hom.app x = εh.hom.app x ≫ s₂.map (D.app x))
    (hc : ∀ x, (G.map (A.app x) ≫ B.app (F'.obj x)) ≫ c'.hom.app x = c.hom.app x ≫ D.app x) :
    (a ▷ g ≫ f' ◁ b) ≫ (compCell εf' εg' εh' c' hi').hom = (compCell εf εg εh c hi).hom ≫ d := by
  refine hom₂_ext_of_equivalence s₀ fun x => ?_
  change (g.functor.map (a.natTrans.app (s₀.obj x)) ≫ b.natTrans.app (f'.functor.obj (s₀.obj x))) ≫
      (compCell εf' εg' εh' c' hi').hom.natTrans.app (s₀.obj x) =
    (compCell εf εg εh c hi).hom.natTrans.app (s₀.obj x) ≫ d.natTrans.app (s₀.obj x)
  rw [compCell_hom_app, compCell_hom_app]
  exact naturality_aux (b.natTrans.naturality (εf'.hom.app x)).symm
    ((g.functor.map_comp _ _).symm.trans ((congrArg g.functor.map (ha x)).trans
      (g.functor.map_comp _ _)))
    (hb (F'.obj x)) (εg.hom.naturality (A.app x))
    (((congrArg (· ≫ _) (s₂.map_comp _ _)).symm.trans (s₂.map_comp _ _).symm).trans
      ((congrArg s₂.map (hc x)).trans (s₂.map_comp _ _)))
    ((Iso.comp_inv_eq (εh'.app x)).2 ((Category.assoc _ _ _).trans
      ((Iso.inv_comp_eq (εh.app x)).2 (hd x))).symm)

end Transport

end ComparisonTheorems.TCPresentation.Points
