/-
Displayed categories of diagrams of categories that are functorial up to isomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexFamilies

/-!
# Displayed categories of diagrams of categories

Categories over the maps `⟨m⟩ ⟶ ⟨k⟩` of finite pointed sets, with functors that compose up to
coherent isomorphisms, give a category displayed over the finite pointed sets under `⟨m⟩`: a
morphism from `x` to `y` over `g` is a morphism to `y` from the object to which `g` moves `x`.
The isomorphisms are coherent at once when the functors and their composites are known by their
restrictions to a category of generators.

## Main definitions

* `FurtherProofs.CatC.PushDiagram m`: diagrams of categories over the finite pointed sets under
  `⟨m⟩`.
* `FurtherProofs.CatC.PushDiagram.displayed`: their displayed categories.
* `FurtherProofs.CatC.Steps m G`: categories with generators and functors that are known by them.
* `FurtherProofs.CatC.Steps.pushDiagram`: their diagrams.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC

/-- A diagram of categories over the finite pointed sets under `⟨m⟩`, functorial up to coherent
isomorphisms. -/
structure PushDiagram (m : SegalGamma) where
  /-- The category over a map. -/
  Fam : ∀ {k : SegalGamma}, (m ⟶ k) → Type
  [category : ∀ {k : SegalGamma} (r : m ⟶ k), Category.{0} (Fam r)]
  /-- The functors that move objects. -/
  push : ∀ {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l), Fam r ⥤ Fam (r ≫ g)
  /-- Identities move objects to isomorphic ones. -/
  pushId : ∀ {k : SegalGamma} (r : m ⟶ k), (push (𝟙 k) : Fam r ⥤ Fam r) ≅ 𝟭 (Fam r)
  /-- Composites move objects as their factors do. -/
  pushComp : ∀ {k k' k'' : SegalGamma} (r : m ⟶ k) (g : k ⟶ k') (g' : k' ⟶ k''),
    (push (g ≫ g') : Fam r ⥤ Fam (r ≫ g ≫ g')) ≅ push g ⋙ push (r := r ≫ g) g'
  id_comp : ∀ {k k' : SegalGamma} {r : m ⟶ k} (g : k ⟶ k') (x : Fam r),
    ((pushComp r (𝟙 k) g).hom.app x : (push g).obj x ⟶ _) ≫ (push g).map ((pushId r).hom.app x) =
      𝟙 _
  comp_id : ∀ {k k' : SegalGamma} {r : m ⟶ k} (g : k ⟶ k') (x : Fam r),
    ((pushComp r g (𝟙 k')).hom.app x : (push g).obj x ⟶ _) ≫
      (pushId (r ≫ g)).hom.app ((push g).obj x) = 𝟙 _
  assoc : ∀ {k k' k'' k₃ : SegalGamma} {r : m ⟶ k} (g : k ⟶ k') (g' : k' ⟶ k'') (g'' : k'' ⟶ k₃)
    (x : Fam r), ((pushComp r (g ≫ g') g'').hom.app x : (push (g ≫ g' ≫ g'')).obj x ⟶ _) ≫
        (push (r := r ≫ g ≫ g') g'').map ((pushComp r g g').hom.app x) =
      (pushComp r g (g' ≫ g'')).hom.app x ≫
        (pushComp (r ≫ g) g' g'').hom.app ((push g).obj x)

instance {m : SegalGamma} (D : PushDiagram m) {k : SegalGamma} (r : m ⟶ k) : Category (D.Fam r) :=
  D.category r

namespace PushDiagram

variable {m : SegalGamma} (D : PushDiagram m) [∀ s : m ⟶ (1 : ℕ), Preadditive (D.Fam s)]
  [∀ s : m ⟶ (1 : ℕ), Linear ℂ (D.Fam s)]

/-- The displayed category of a diagram of categories that are linear over the maps to `⟨1⟩`. -/
def displayed : Displayed m (Fin 1) where
  Ob _ _ r := D.Fam r
  Hom _ _ _ r g x y := (D.push (r := r) g).obj x ⟶ y
  id {_ _ r} x := (D.pushId r).hom.app x
  comp {_ _ _ _ _ _ _ _ r g g' x _ _} a b :=
    (D.pushComp r g g').hom.app x ≫ (D.push (r := r ≫ g) g').map a ≫ b
  scal {_ r} x z := z • (D.pushId r).hom.app x
  id_comp {_ _ _ _ _ _ g x _} a := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) (D.id_comp g x)).trans (Category.id_comp a))
  comp_id {_ _ _ _ _ r g x _} a := (congrArg ((D.pushComp r g (𝟙 _)).hom.app x ≫ ·)
    ((D.pushId (r ≫ g)).hom.naturality a)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a) (D.comp_id g x)).trans (Category.id_comp a)))
  assoc {_ _ _ _ _ _ _ _ _ _ _ r g g' g'' x y _ _} a b c := by
    have key : ∀ {C E : Type} [Category.{0} C] [Category.{0} E] (T : C ⥤ E) {p t u v : E}
        {q r s z : C} {c₁ : p ⟶ T.obj q} {c₂ : q ⟶ r} {c₃ : p ⟶ t} {c₄ : t ⟶ T.obj r} (a' : r ⟶ s)
        (b' : s ⟶ z) {a₃ : t ⟶ u} {c₅ : u ⟶ T.obj s} (c : T.obj z ⟶ v), c₁ ≫ T.map c₂ = c₃ ≫ c₄ →
        a₃ ≫ c₅ = c₄ ≫ T.map a' →
          c₁ ≫ T.map (c₂ ≫ a' ≫ b') ≫ c = c₃ ≫ a₃ ≫ c₅ ≫ T.map b' ≫ c := by
      intro C E _ _ T p t u v q r s z c₁ c₂ c₃ c₄ a' b' a₃ c₅ c h h'
      rw [T.map_comp, T.map_comp, Category.assoc, Category.assoc, reassoc_of% h, reassoc_of% h']
    exact key (D.push (r := r ≫ g ≫ g') g'') ((D.push (r := r ≫ g) g').map a) b c
      (D.assoc g g' g'' x) ((D.pushComp (r ≫ g) g' g'').hom.naturality a)

end PushDiagram

/-- Categories over the maps `⟨m⟩ ⟶ ⟨k⟩` with a category of generators and functors between them
that are known by their restrictions to the generators. -/
structure Steps (m : SegalGamma) (G : Type) [Category.{0} G] where
  /-- The category over a map. -/
  Fam : ∀ {k : SegalGamma}, (m ⟶ k) → Type
  [category : ∀ {k : SegalGamma} (r : m ⟶ k), Category.{0} (Fam r)]
  /-- The generators. -/
  gen : ∀ {k : SegalGamma} (r : m ⟶ k), G ⥤ Fam r
  /-- The functors over a map. -/
  IsStep : ∀ {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l), (Fam r ⥤ Fam (r ≫ g)) → Prop
  isStep_id : ∀ {k : SegalGamma} (r : m ⟶ k), IsStep (𝟙 k) (𝟭 (Fam r))
  isStep_comp : ∀ {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {T : Fam r ⥤ Fam (r ≫ g)} {T' : Fam (r ≫ g) ⥤ Fam (r ≫ g ≫ g')}, IsStep g T →
      IsStep (r := r ≫ g) g' T' → IsStep (g ≫ g') (T ⋙ T')
  /-- Transformations are known at the generators. -/
  existsUnique : ∀ {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {T T' : Fam r ⥤ Fam (r ≫ g)},
    IsStep g T → IsStep g T' → ∀ η : gen r ⋙ T ⟶ gen r ⋙ T',
      ∃! θ : T ⟶ T', Functor.whiskerLeft (gen r) θ = η
  /-- There is a functor over every map that keeps the generators. -/
  exists_isStep : ∀ {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l),
    ∃ T : Fam r ⥤ Fam (r ≫ g), IsStep g T ∧ Nonempty (gen r ⋙ T ≅ gen (r ≫ g))

instance {m : SegalGamma} {G : Type} [Category.{0} G] (S : Steps m G) {k : SegalGamma} (r : m ⟶ k) :
    Category (S.Fam r) :=
  S.category r

namespace Steps

variable {m : SegalGamma} {G : Type} [Category.{0} G] (S : Steps m G)

variable {S} in
theorem hom_ext {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {T T' : S.Fam r ⥤ S.Fam (r ≫ g)}
    (hT : S.IsStep g T) (hT' : S.IsStep g T') {θ θ' : T ⟶ T'}
    (h : ∀ a, θ.app ((S.gen r).obj a) = θ'.app ((S.gen r).obj a)) : θ = θ' :=
  (S.existsUnique hT hT' (Functor.whiskerLeft (S.gen r) θ')).unique
    (NatTrans.ext (funext h)) rfl

variable {S} in
theorem exists_iso {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {T T' : S.Fam r ⥤ S.Fam (r ≫ g)}
    (hT : S.IsStep g T) (hT' : S.IsStep g T') (η : S.gen r ⋙ T ≅ S.gen r ⋙ T') :
    ∃ θ : T ≅ T', ∀ a, θ.hom.app ((S.gen r).obj a) = η.hom.app a := by
  obtain ⟨θ, hθ, -⟩ := S.existsUnique hT hT' η.hom
  obtain ⟨θ', hθ', -⟩ := S.existsUnique hT' hT η.inv
  have h a : θ.app ((S.gen r).obj a) = η.hom.app a := congrArg (fun t => t.app a) hθ
  have h' a : θ'.app ((S.gen r).obj a) = η.inv.app a := congrArg (fun t => t.app a) hθ'
  exact ⟨⟨θ, θ', hom_ext hT hT fun a => by simp [h, h'], hom_ext hT' hT' fun a => by
    simp [h, h']⟩, h⟩

/-- The chosen functor over a map. -/
noncomputable def push {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) : S.Fam r ⥤ S.Fam (r ≫ g) :=
  (S.exists_isStep r g).choose

theorem isStep_push {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) : S.IsStep g (S.push r g) :=
  (S.exists_isStep r g).choose_spec.1

/-- It keeps the generators. -/
noncomputable def pushGen {k l : SegalGamma} (r : m ⟶ k) (g : k ⟶ l) :
    S.gen r ⋙ S.push r g ≅ S.gen (r ≫ g) :=
  (S.exists_isStep r g).choose_spec.2.some

theorem exists_pushId {k : SegalGamma} (r : m ⟶ k) :
    ∃ θ : (S.push r (𝟙 k) : S.Fam r ⥤ S.Fam r) ≅ 𝟭 (S.Fam r),
      ∀ a, θ.hom.app ((S.gen r).obj a) = (S.pushGen r (𝟙 k)).hom.app a :=
  exists_iso (S.isStep_push r (𝟙 k)) (S.isStep_id r) (S.pushGen r (𝟙 k))

theorem exists_pushComp {k k' k'' : SegalGamma} (r : m ⟶ k) (g : k ⟶ k') (g' : k' ⟶ k'') :
    ∃ θ : S.push r (g ≫ g') ≅ S.push r g ⋙ S.push (r ≫ g) g',
      ∀ a, θ.hom.app ((S.gen r).obj a) = (S.pushGen r (g ≫ g')).hom.app a ≫
        (S.pushGen (r ≫ g) g').inv.app a ≫ (S.push (r ≫ g) g').map ((S.pushGen r g).inv.app a) :=
  exists_iso (S.isStep_push r (g ≫ g')) (S.isStep_comp (S.isStep_push r g) (S.isStep_push _ g'))
    (S.pushGen r (g ≫ g') ≪≫ (S.pushGen (r ≫ g) g').symm ≪≫
      Functor.isoWhiskerRight (S.pushGen r g).symm (S.push (r ≫ g) g'))

/-- The diagram of the chosen functors. -/
noncomputable def pushDiagram : PushDiagram m where
  Fam := S.Fam
  push {_ _ r} g := S.push r g
  pushId r := (S.exists_pushId r).choose
  pushComp r g g' := (S.exists_pushComp r g g').choose
  id_comp {k k' r} g x := by
    let ι := (S.exists_pushId r).choose
    let c := (S.exists_pushComp r (𝟙 k) g).choose
    refine congrArg (fun t => t.app x) (hom_ext (S.isStep_push r g) (S.isStep_push r g)
      (θ := c.hom ≫ Functor.whiskerRight ι.hom (S.push r g)) (θ' := 𝟙 _) fun a => ?_)
    have key {C E : Type} [Category.{0} C] [Category.{0} E] (T : C ⥤ E) {p : E} {q r : C}
        (u : T.obj q ≅ p) (v : r ≅ q) : (u.hom ≫ u.inv ≫ T.map v.inv) ≫ T.map v.hom = 𝟙 _ := by
      simp
    exact (congrArg₂ (fun u v => u ≫ (S.push r g).map v)
      ((S.exists_pushComp r (𝟙 k) g).choose_spec a) ((S.exists_pushId r).choose_spec a)).trans
        (key (S.push r g) ((S.pushGen r g).app a) ((S.pushGen r (𝟙 k)).app a))
  comp_id {k k' r} g x := by
    let ι := (S.exists_pushId (r ≫ g)).choose
    let c := (S.exists_pushComp r g (𝟙 k')).choose
    refine congrArg (fun t => t.app x) (hom_ext (S.isStep_push r g) (S.isStep_push r g)
      (θ := c.hom ≫ Functor.whiskerLeft (S.push r g) ι.hom) (θ' := 𝟙 _) fun a => ?_)
    have key {E : Type} [Category.{0} E] {p q t t' : E} (u : p ≅ q) (v : t ≅ q) {w : t ⟶ t'}
        {i : t' ⟶ p} {i' : t ⟶ q} (h : w ≫ i = i' ≫ u.inv) (h' : i' = v.hom) :
        (u.hom ≫ v.inv ≫ w) ≫ i = 𝟙 _ := by
      simp [h, h']
    exact (congrArg (· ≫ ι.hom.app _) ((S.exists_pushComp r g (𝟙 k')).choose_spec a)).trans
      (key ((S.pushGen r g).app a) ((S.pushGen (r ≫ g) (𝟙 k')).app a)
        (ι.hom.naturality ((S.pushGen r g).inv.app a)) ((S.exists_pushId (r ≫ g)).choose_spec a))
  assoc {k k' k'' k₃ r} g g' g'' x := by
    let c := (S.exists_pushComp r (g ≫ g') g'').choose
    let d := (S.exists_pushComp r g g').choose
    let c' := (S.exists_pushComp r g (g' ≫ g'')).choose
    let d' := (S.exists_pushComp (r ≫ g) g' g'').choose
    refine congrArg (fun t => t.app x) (hom_ext (S.isStep_push r (g ≫ g' ≫ g''))
      (S.isStep_comp (S.isStep_push r g) (S.isStep_comp (S.isStep_push _ g') (S.isStep_push _ g'')))
      (θ := c.hom ≫ Functor.whiskerRight d.hom (S.push (r ≫ g ≫ g') g''))
      (θ' := c'.hom ≫ Functor.whiskerLeft (S.push r g) d'.hom) fun a => ?_)
    have key {C E : Type} [Category.{0} C] [Category.{0} E] (T : C ⥤ E) {p n z z' : E}
        {n' v w w' : C} (P : p ≅ n) (U : T.obj n' ≅ n) (V : v ≅ n') (W : w ≅ n') {e : w ⟶ w'}
        (Z : z ≅ n) {i : z ⟶ z'} {j : z' ⟶ T.obj w'} {j' : z ⟶ T.obj w}
        (h : i ≫ j = j' ≫ T.map e) (h' : j' = Z.hom ≫ U.inv ≫ T.map W.inv) :
        (P.hom ≫ U.inv ≫ T.map V.inv) ≫ T.map (V.hom ≫ W.inv ≫ e) =
          (P.hom ≫ Z.inv ≫ i) ≫ j := by
      simp [h, h']
    exact (congrArg₂ (fun u v => u ≫ (S.push (r ≫ g ≫ g') g'').map v)
      ((S.exists_pushComp r (g ≫ g') g'').choose_spec a)
      ((S.exists_pushComp r g g').choose_spec a)).trans ((key (S.push (r ≫ g ≫ g') g'')
        ((S.pushGen r (g ≫ g' ≫ g'')).app a) ((S.pushGen (r ≫ g ≫ g') g'').app a)
        ((S.pushGen r (g ≫ g')).app a) ((S.pushGen (r ≫ g) g').app a)
        ((S.pushGen (r ≫ g) (g' ≫ g'')).app a) (d'.hom.naturality ((S.pushGen r g).inv.app a))
        ((S.exists_pushComp (r ≫ g) g' g'').choose_spec a)).trans
          (congrArg (· ≫ d'.hom.app _) ((S.exists_pushComp r g (g' ≫ g'')).choose_spec a)).symm)

end Steps

end FurtherProofs.CatC
