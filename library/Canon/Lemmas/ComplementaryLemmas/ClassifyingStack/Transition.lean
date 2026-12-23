import Canon.Lemmas.ComplementaryLemmas.ClassifyingStack.Sections

/-!
# Transitions of a descent datum of torsors

Let `f i : X i ⟶ S` be a family of maps and `D` a descent datum of torsors for it: a torsor over
each `X i`, with isomorphisms where two of them meet. This file rewrites `D` as a presheaf on all
objects over the `X i`, with all maps over `S` between them.

## Main definitions

* `ComplementaryLemmas.SheafTorsor.transition D g`: the map from the sections over `U` to those over `V`
  that belongs to a map `g : V ⟶ U` over `S`, where `U` lies over `X i` and `V` over `X j`.

## Main results

* `ComplementaryLemmas.SheafTorsor.transition_comp`: transitions are functorial.
* `ComplementaryLemmas.SheafTorsor.transition_map_map`: over one member they are restrictions of sections.
* `ComplementaryLemmas.SheafTorsor.transition_naturality`, `ComplementaryLemmas.SheafTorsor.comm_of_transition`:
  morphisms of descent data are those that commute with transitions.
* `ComplementaryLemmas.SheafTorsor.transition_ofObj`: the transitions of a torsor over `S`.
-/

noncomputable section

universe t w v u

open CategoryTheory Bicategory Opposite CategoryTheory.PresheafOfGroups Pseudofunctor

namespace ComplementaryLemmas.SheafTorsor

attribute [local instance] groupoid mulActionSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}} {S : C}
  {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S} (D : (pseudofunctor J 𝒢).DescentData f)

/-- The restriction of sections of a descent datum along a map over `S` from an object over `X j` to
one over `X i`. -/
def transition {i j : ι} {U : Over (X i)} {V : Over (X j)}
    (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U) :
    (torsor (D.obj i)).obj.obj (op U) ⟶ (torsor (D.obj j)).obj.obj (op V) :=
  (torsor (D.obj i)).obj.map
      (Over.homMk g.left : (Over.map (g.left ≫ U.hom)).obj (Over.mk (𝟙 V.left)) ⟶ U).op ≫
    evaluation (D.hom (V.hom ≫ f j) (g.left ≫ U.hom) V.hom
      ((Category.assoc _ _ _).trans (Over.w g)) rfl) (Over.mk (𝟙 V.left)) ≫
    (torsor (D.obj j)).obj.map
      (Over.homMk (𝟙 V.left) : V ⟶ (Over.map V.hom).obj (Over.mk (𝟙 V.left))).op

/-- A comparison isomorphism of a descent datum between two restrictions is a transition. -/
theorem map_evaluation_map {Y : C} (q : Y ⟶ S) {i j : ι} (f₁ : Y ⟶ X i) (f₂ : Y ⟶ X j)
    (h₁ : f₁ ≫ f i = q) (h₂ : f₂ ≫ f j = q) (W : Over Y) {U : Over (X i)} {V : Over (X j)}
    (a : (Over.map f₁).obj W ⟶ U) (b : V ⟶ (Over.map f₂).obj W)
    (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U) (hg : b.left ≫ a.left = g.left) :
    (torsor (D.obj i)).obj.map a.op ≫ evaluation (D.hom q f₁ f₂ h₁ h₂) W ≫
      (torsor (D.obj j)).obj.map b.op = transition D g := by
  have ha : a.left ≫ U.hom = W.hom ≫ f₁ := Over.w a
  have hb : b.left ≫ W.hom ≫ f₂ = V.hom := Over.w b
  have h := D.pullHom_hom (b.left ≫ W.hom) q (V.hom ≫ f j) (by rw [← hb]; simp [h₂]) f₁ f₂ h₁ h₂
    (g.left ≫ U.hom) V.hom (by rw [← hg]; simp [ha]) (by rw [← hb]; simp)
  let W' : Over Y := (Over.map (b.left ≫ W.hom)).obj (Over.mk (𝟙 V.left))
  let b' : W' ⟶ W := Over.homMk b.left
  have hn := evaluation_naturality (D.hom q f₁ f₂ h₁ h₂) b'
  have h₃ : b = (Over.homMk (𝟙 V.left) : V ⟶ (Over.map f₂).obj W') ≫ (Over.map f₂).map b' := by
    ext
    simp [b']
  have h₄ := congrArg (fun c ↦ (torsor (D.obj j)).obj.map c.op) h₃
  rw [op_comp, Functor.map_comp] at h₄
  rw [transition, ← h, evaluation_pullHom, h₄, ← reassoc_of% hn]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, ← op_comp, Category.assoc]
  refine congrArg₂ _ (congrArg _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_)))
    (congrArg₂ _ rfl (congrArg _ (Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_))))
  · exact hg.trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

variable {i j k : ι} {U : Over (X i)} {V : Over (X j)} {W : Over (X k)}

/-- A transition followed by a restriction. -/
theorem transition_map (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U) {V' : Over (X j)}
    (b : V' ⟶ V) : transition D g ≫ (torsor (D.obj j)).obj.map b.op =
      transition D ((Over.map (f j)).map b ≫ g) := by
  rw [← map_evaluation_map D (V.hom ≫ f j) (g.left ≫ U.hom) V.hom
    ((Category.assoc _ _ _).trans (Over.w g)) rfl (Over.mk (𝟙 V.left)) (Over.homMk g.left)
    (b ≫ Over.homMk (𝟙 V.left)) ((Over.map (f j)).map b ≫ g), transition]
  · simp only [Category.assoc, op_comp, Functor.map_comp]
  · simp

/-- Transitions are functorial. -/
theorem transition_comp (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U)
    (h : (Over.map (f k)).obj W ⟶ (Over.map (f j)).obj V) :
    transition D (h ≫ g) = transition D g ≫ transition D h := by
  have hg : g.left ≫ U.hom ≫ f i = V.hom ≫ f j := Over.w g
  have hh : h.left ≫ V.hom ≫ f j = W.hom ≫ f k := Over.w h
  let T := Over.mk (𝟙 W.left)
  let f₁ := h.left ≫ g.left ≫ U.hom
  let f₂ := h.left ≫ V.hom
  have h₁ : f₁ ≫ f i = W.hom ≫ f k := by simp [f₁, hg, hh]
  have h₂ : f₂ ≫ f j = W.hom ≫ f k := by simp [f₂, hh]
  let a : (Over.map f₁).obj T ⟶ U := Over.homMk (h.left ≫ g.left)
  let b : (Over.map f₂).obj T ⟶ V := Over.homMk h.left
  let c : W ⟶ (Over.map W.hom).obj T := Over.homMk (𝟙 W.left)
  have h₃ := map_evaluation_map D (W.hom ≫ f k) f₁ f₂ h₁ h₂ T a (𝟙 _) ((Over.map (f j)).map b ≫ g)
    (Category.id_comp _)
  rw [← map_evaluation_map D (W.hom ≫ f k) f₂ W.hom h₂ rfl T b c h (Category.id_comp _),
    ← map_evaluation_map D (W.hom ≫ f k) f₁ W.hom h₁ rfl T a c (h ≫ g) (Category.id_comp _),
    ← Category.assoc (transition D g), transition_map, ← h₃,
    ← D.hom_comp _ f₁ f₂ W.hom h₁ h₂ rfl, evaluation_comp, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  simp only [Category.assoc]

/-- Over one member of the family the transitions are the restrictions of sections. -/
theorem transition_map_map {U' : Over (X i)} (b : U' ⟶ U) :
    transition D ((Over.map (f i)).map b) = (torsor (D.obj i)).obj.map b.op := by
  let a : (Over.map U'.hom).obj (Over.mk (𝟙 U'.left)) ⟶ U := Over.homMk b.left
  let c : U' ⟶ (Over.map U'.hom).obj (Over.mk (𝟙 U'.left)) := Over.homMk (𝟙 U'.left)
  have h : b = c ≫ a := Over.OverMorphism.ext (Category.id_comp b.left).symm
  rw [← map_evaluation_map D (U'.hom ≫ f i) U'.hom U'.hom rfl rfl (Over.mk (𝟙 U'.left)) a c _
    (Category.id_comp _), D.hom_self _ _ rfl, evaluation_id, Category.id_comp, ← Functor.map_comp,
    ← op_comp, ← h]

/-- The transition along an identity. -/
theorem transition_id (U : Over (X i)) : transition D (𝟙 ((Over.map (f i)).obj U)) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_id, transition_map_map, op_id, CategoryTheory.Functor.map_id]

/-- Transitions are equivariant. -/
theorem transition_smul (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U)
    (γ : 𝒢.obj (op U.left)) (x : (torsor (D.obj i)).obj.obj (op U)) :
    transition D g (γ • x) =
      (show 𝒢.obj (op V.left) from 𝒢.map (Quiver.Hom.op g.left) γ) • transition D g x := by
  rw [transition, types_comp_apply, types_comp_apply, map_smul_sections]
  refine (congrArg _ (evaluation_smul _ _ _ _)).trans ((map_smul_sections _ _ _).trans ?_)
  exact congrArg₂ _ (ConcreteCategory.congr_hom (𝒢.map_id _) _) rfl

/-- Morphisms of descent data commute with transitions. -/
theorem transition_naturality {D D' : (pseudofunctor J 𝒢).DescentData f} (φ : D ⟶ D')
    (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U) :
    transition D g ≫ sectionMap (φ.hom j) V = sectionMap (φ.hom i) U ≫ transition D' g := by
  let T := Over.mk (𝟙 V.left)
  have hg : (g.left ≫ U.hom) ≫ f i = V.hom ≫ f j := (Category.assoc _ _ _).trans (Over.w g)
  have h : sectionMap (φ.hom i) ((Over.map (g.left ≫ U.hom)).obj T) ≫
      evaluation (D'.hom (V.hom ≫ f j) (g.left ≫ U.hom) V.hom hg rfl) T =
        evaluation (D.hom (V.hom ≫ f j) (g.left ≫ U.hom) V.hom hg rfl) T ≫
          sectionMap (φ.hom j) ((Over.map V.hom).obj T) :=
    congrArg (fun e ↦ evaluation e T) (φ.comm (V.hom ≫ f j) (g.left ≫ U.hom) V.hom hg rfl)
  rw [transition, transition, Category.assoc, Category.assoc, sectionMap_naturality,
    ← reassoc_of% h, ← reassoc_of% sectionMap_naturality]

/-- Morphisms of torsors that commute with transitions are a morphism of descent data. -/
theorem comm_of_transition {D D' : (pseudofunctor J 𝒢).DescentData f}
    (φ : ∀ i, D.obj i ⟶ D'.obj i)
    (h : ∀ {i j : ι} {U : Over (X i)} {V : Over (X j)}
      (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U),
      transition D g ≫ sectionMap (φ j) V = sectionMap (φ i) U ≫ transition D' g)
    {Y : C} (q : Y ⟶ S) (f₁ : Y ⟶ X i) (f₂ : Y ⟶ X j) (h₁ : f₁ ≫ f i = q) (h₂ : f₂ ≫ f j = q) :
    ((pseudofunctor J 𝒢).map f₁.op.toLoc).toFunctor.map (φ i) ≫ D'.hom q f₁ f₂ h₁ h₂ =
      D.hom q f₁ f₂ h₁ h₂ ≫ ((pseudofunctor J 𝒢).map f₂.op.toLoc).toFunctor.map (φ j) := by
  refine hom_ext fun W x ↦ ?_
  let g : (Over.map (f j)).obj ((Over.map f₂).obj W) ⟶ (Over.map (f i)).obj ((Over.map f₁).obj W) :=
    Over.homMk (𝟙 W.left) (by simp [h₁, h₂])
  have h₃ (D : (pseudofunctor J 𝒢).DescentData f) :
      evaluation (D.hom q f₁ f₂ h₁ h₂) W = transition D g := by
    rw [← map_evaluation_map D q f₁ f₂ h₁ h₂ W (𝟙 _) (𝟙 _) g (Category.id_comp _), op_id, op_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  have h₄ := h g
  rw [← h₃, ← h₃] at h₄
  exact (ConcreteCategory.congr_hom h₄ x).symm

/-- The transitions of the descent datum of a torsor over `S` are its restrictions of sections. -/
theorem transition_ofObj (P : (pseudofunctor J 𝒢).obj (.mk (op S)))
    (g : (Over.map (f j)).obj V ⟶ (Over.map (f i)).obj U)
    (x : (torsor P).obj.obj (op ((Over.map (f i)).obj U))) :
    transition (DescentData.ofObj P) g x = (torsor P).obj.map g.op x := by
  let T := Over.mk (𝟙 V.left)
  let q := V.hom ≫ f j
  have hg : (g.left ≫ U.hom) ≫ f i = q := (Category.assoc _ _ _).trans (Over.w g)
  let a : (Over.map (g.left ≫ U.hom)).obj T ⟶ U := Over.homMk g.left
  let b : V ⟶ (Over.map V.hom).obj T := Over.homMk (𝟙 V.left)
  let c : (Over.map q).obj T ⟶ (Over.map (f i)).obj ((Over.map (g.left ≫ U.hom)).obj T) :=
    Over.homMk (𝟙 V.left)
  let d : (Over.map (f j)).obj ((Over.map V.hom).obj T) ⟶ (Over.map q).obj T :=
    Over.homMk (𝟙 V.left)
  have h : ((Over.map (f j)).map b ≫ d ≫ c) ≫ (Over.map (f i)).map a = g :=
    Over.OverMorphism.ext (by simp [a, b, c, d, T])
  have h' : transition (DescentData.ofObj P) g x =
      ((torsor P).obj.map ((Over.map (f i)).map a).op ≫ ((torsor P).obj.map c.op ≫
        (torsor P).obj.map d.op) ≫ (torsor P).obj.map ((Over.map (f j)).map b).op) x :=
    congrArg₂ (fun k l ↦ ((torsor P).obj.map ((Over.map (f i)).map a).op ≫ (k ≫ l) ≫
      (torsor P).obj.map ((Over.map (f j)).map b).op) x)
      (mapComp'_inv_app (f i) (g.left ≫ U.hom) q hg P T) (mapComp'_hom_app (f j) V.hom q rfl P T)
  refine h'.trans ?_
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    ← op_comp]
  exact congrArg (fun k ↦ (torsor P).obj.map (Quiver.Hom.op k) x) h

end ComplementaryLemmas.SheafTorsor
