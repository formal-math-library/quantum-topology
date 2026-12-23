import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHom

/-!
# Strings of morphisms of level diagrams

A string over a preorder of points is a pseudofunctor out of it into level diagrams, their
morphisms and icons. A morphism of strings with the same vertices is a compatible family of icons,
and strings with different vertices have no morphisms between them. Strings are restricted
strictly along maps of subsets and along monotone maps in both variables.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

universe w

noncomputable section

open CategoryTheory

namespace Canon

variable {k : Type w} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R R' : Type} [Preorder R] [Preorder R']

namespace LevelHom

/-- The component of an icon at a cell. -/
abbrev Icon.cellApp {L L' : LevelData k m P} {F G : LevelHom L L'} (η : F ⟶ G) (S : Fin m → Bool)
    {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    ((F.hom S).app i j h).obj X ⟶ ((G.hom S).app i j h).obj X :=
  ((η.app S).app i j h).app X

theorem hom_ext_cell {L L' : LevelData k m P} {F G : LevelHom L L'} {η θ : F ⟶ G}
    (w : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h),
      Icon.cellApp η S h X = Icon.cellApp θ S h X) : η = θ := by
  ext S : 1
  ext i j h X
  exact w S h X

section Equality

variable {L L' M M' : LevelData k m P}

/-- Morphisms with equal ends and equal components are equal. -/
theorem heq_of_components (e : L = M) (e' : L' = M') {F : LevelHom L L'} {G : LevelHom M M'}
    (hom : ∀ S, HEq (F.hom S) (G.hom S))
    (ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j),
      HEq (F.ν s h) (G.ν s h))
    (one : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j),
      HEq (F.oneIso hS h) (G.oneIso hS h)) : HEq F G := by
  subst e e'
  obtain ⟨F₁, F₂, F₃⟩ := F
  obtain ⟨G₁, G₂, G₃⟩ := G
  obtain rfl : F₁ = G₁ := funext fun S ↦ eq_of_heq (hom S)
  obtain rfl : @F₂ = @G₂ :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun s ↦ funext fun _ ↦ funext fun _ ↦
      funext fun h ↦ eq_of_heq (ν s h)
  obtain rfl : @F₃ = @G₃ :=
    funext fun _ ↦ funext fun hS ↦ funext fun _ ↦ funext fun _ ↦ funext fun h ↦
      eq_of_heq (one hS h)
  rfl

/-- Icons with equal ends and equal components are equal. -/
theorem icon_heq_of_app (eL : L = M) (eL' : L' = M') {F G : LevelHom L L'} {F' G' : LevelHom M M'}
    (hF : HEq F F') (hG : HEq G G') {η : F ⟶ G} {θ : F' ⟶ G'}
    (w : ∀ S, HEq (η.app S) (θ.app S)) : HEq η θ := by
  subst eL eL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (LevelHom.hom_ext fun S ↦ eq_of_heq (w S))

/-- The restriction of a morphism of collages along the identity is the morphism. -/
theorem _root_.Canon.CollageHom.heq_restrict_id {B B' : Collage k P} (F : CollageHom B B') :
    HEq (F.restrict OrderHom.id) F := HEq.rfl

/-- The restriction of a morphism along identities is the morphism. -/
theorem heq_pullback_id (F : LevelHom L L') :
    HEq (F.pullback (ColourMap.id m) OrderHom.id) F :=
  heq_of_components (LevelData.pullback_id L) (LevelData.pullback_id L')
    (fun S ↦ (F.hom S).heq_restrict_id) (fun _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

/-- The restriction of an icon along identities is the icon. -/
theorem heq_pullbackFunctor_map_id {F G : LevelHom L L'} (η : F ⟶ G) :
    HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id).map η) η :=
  icon_heq_of_app (LevelData.pullback_id L) (LevelData.pullback_id L') (heq_pullback_id F)
    (heq_pullback_id G) fun _ ↦ HEq.rfl

variable (φ : ColourMap m' m) (f : Q →o P)

/-- The restriction of a comparison with a composite. -/
def pullbackCompIso {L'' : LevelData k m P} {F : LevelHom L L'} {G : LevelHom L' L''}
    {H : LevelHom L L''} (τ : F.comp G ≅ H) :
    (F.pullback φ f).comp (G.pullback φ f) ≅ H.pullback φ f :=
  (pullbackFunctor φ f).mapIso τ

/-- The restriction of a comparison with an identity. -/
def pullbackIdIso {F : LevelHom L L} (ι : LevelHom.id L ≅ F) :
    LevelHom.id (L.pullback φ f) ≅ F.pullback φ f :=
  (pullbackFunctor φ f).mapIso ι

variable {m'' : ℕ} {Q' : Type} [Preorder Q'] (ψ : ColourMap m'' m') (f' : Q' →o Q)

/-- Restriction of morphisms is functorial. -/
theorem heq_pullback_comp (F : LevelHom L L') :
    HEq (F.pullback (ψ.comp φ) (f.comp f')) ((F.pullback φ f).pullback ψ f') :=
  heq_of_components (LevelData.pullback_comp L φ f ψ f') (LevelData.pullback_comp L' φ f ψ f')
    (fun _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl) fun _ _ _ _ ↦ HEq.rfl

/-- Restriction of icons is functorial. -/
theorem heq_pullbackFunctor_map_comp {F G : LevelHom L L'} (η : F ⟶ G) :
    HEq ((pullbackFunctor (ψ.comp φ) (f.comp f')).map η)
      ((pullbackFunctor ψ f').map ((pullbackFunctor φ f).map η)) :=
  icon_heq_of_app (LevelData.pullback_comp L φ f ψ f') (LevelData.pullback_comp L' φ f ψ f')
    (heq_pullback_comp φ f ψ f' F) (heq_pullback_comp φ f ψ f' G) fun _ ↦ HEq.rfl

end Equality

/-- Composition of morphisms is associative, by an icon with identity components. -/
def assocIso {L₁ L₂ L₃ L₄ : LevelData k m P} (F : LevelHom L₁ L₂) (G : LevelHom L₂ L₃)
    (H : LevelHom L₃ L₄) : (F.comp G).comp H ≅ F.comp (G.comp H) where
  hom :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).hom
          μ_comm := by simp [LevelHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, CollageHom.comp] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, CollageHom.comp]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, CollageHom.comp] }
  inv :=
    { app := fun S ↦
        { app := fun i j h ↦ (Functor.associator _ _ _).inv
          μ_comm := by simp [LevelHom.comp, CollageHom.comp, Collage.mulLeft, Collage.mulRight]
          ε_comm := by simp [LevelHom.comp, CollageHom.comp] }
      ν_comm := by
        intro T U W s i j h X Y
        simp [LevelHom.comp, CollageHom.comp]
      oneIso_comm := by
        intro S hS i j h
        simp [LevelHom.comp, CollageHom.comp] }
  hom_inv_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _
  inv_hom_id := hom_ext_cell fun _ _ _ _ _ ↦ Category.comp_id _

end LevelHom

/-- A string over `R` with given vertices: a pseudofunctor out of `R`. -/
structure LevelString (V : R → LevelData k m P) where
  /-- The edges. -/
  map : ∀ {β γ : R}, β ≤ γ → LevelHom (V β) (V γ)
  /-- The comparison with identities. -/
  idIso : ∀ β, LevelHom.id (V β) ≅ map (le_refl β)
  /-- The comparison with composites. -/
  compIso : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (map h).comp (map h') ≅ map (h.trans h')
  /-- Composites are associative. -/
  assoc : ∀ {β γ δ ε : R} (h : β ≤ γ) (h' : γ ≤ δ) (h'' : δ ≤ ε) (S : Fin m → Bool) {i j : P}
    (e : i ≤ j) (X : ((V β).collage S).Cell i j e),
    (((map h'').hom S).app i j e).map (LevelHom.Icon.cellApp (compIso h h').hom S e X) ≫
        LevelHom.Icon.cellApp (compIso (h.trans h') h'').hom S e X =
      LevelHom.Icon.cellApp (compIso h' h'').hom S e ((((map h).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (compIso h (h'.trans h'')).hom S e X
  /-- Identities are units on the left. -/
  id_comp : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {i j : P} (e : i ≤ j)
    (X : ((V β).collage S).Cell i j e),
    (((map h).hom S).app i j e).map (LevelHom.Icon.cellApp (idIso β).hom S e X) ≫
        LevelHom.Icon.cellApp (compIso (le_refl β) h).hom S e X =
      𝟙 ((((map h).hom S).app i j e).obj X)
  /-- Identities are units on the right. -/
  comp_id : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) {i j : P} (e : i ≤ j)
    (X : ((V β).collage S).Cell i j e),
    LevelHom.Icon.cellApp (idIso γ).hom S e ((((map h).hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp (compIso h (le_refl γ)).hom S e X =
      𝟙 ((((map h).hom S).app i j e).obj X)

namespace LevelString

variable {V : R → LevelData k m P}

/-- A morphism of strings with the same vertices. -/
@[ext]
structure Icon (x y : LevelString V) where
  /-- The icon at an edge. -/
  app : ∀ {β γ : R} (h : β ≤ γ), x.map h ⟶ y.map h
  /-- It commutes with the comparisons of identities. -/
  idIso_comm : ∀ β, (x.idIso β).hom ≫ app (le_refl β) = (y.idIso β).hom
  /-- It commutes with the comparisons of composites. -/
  compIso_comm : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
    (x.compIso h h').hom ≫ app (h.trans h') =
      LevelHom.hcomp (app h) (app h') ≫ (y.compIso h h').hom

instance category : Category (LevelString V) where
  Hom := Icon
  id x :=
    { app := fun h ↦ 𝟙 (x.map h)
      idIso_comm := fun β ↦ Category.comp_id _
      compIso_comm := fun h h' ↦ LevelHom.hom_ext_cell fun S i j e X ↦ by
        change _ ≫ 𝟙 _ = (𝟙 _ ≫ ((x.map h').hom S |>.app i j e).map (𝟙 _)) ≫ _
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp] }
  comp {x y z} η θ :=
    { app := fun h ↦ η.app h ≫ θ.app h
      idIso_comm := fun β ↦ by rw [reassoc_of% (η.idIso_comm β), θ.idIso_comm]
      compIso_comm := fun {β γ δ} h h' ↦ by
        rw [reassoc_of% (η.compIso_comm h h'), θ.compIso_comm h h', ← Category.assoc]
        congr 1
        refine LevelHom.hom_ext_cell fun S i j e X ↦ ?_
        change (_ ≫ ((y.map h').hom S |>.app i j e).map _) ≫ _ ≫
            ((z.map h').hom S |>.app i j e).map _ =
          (_ ≫ _) ≫ ((z.map h').hom S |>.app i j e).map (_ ≫ _)
        have n := ((θ.app h').app S |>.app i j e).naturality (LevelHom.Icon.cellApp (η.app h) S e X)
        erw [Functor.map_comp, Category.assoc, reassoc_of% n, Category.assoc] }
  id_comp η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.id_comp (η.app h))
  comp_id η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Category.comp_id (η.app h))
  assoc η θ ζ := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦
    Category.assoc (η.app h) (θ.app h) (ζ.app h))

theorem hom_ext {x y : LevelString V} {η θ : x ⟶ y}
    (w : ∀ {β γ : R} (h : β ≤ γ), η.app h = θ.app h) : η = θ :=
  Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ w h)

/-- Restriction along a map of subsets and monotone maps in both variables. -/
def pullback (x : LevelString V) (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    LevelString fun β ↦ (V (g β)).pullback φ f where
  map h := (x.map (g.monotone h)).pullback φ f
  idIso β := LevelHom.pullbackIdIso φ f (x.idIso (g β))
  compIso h h' := LevelHom.pullbackCompIso φ f (x.compIso (g.monotone h) (g.monotone h'))
  assoc h h' h'' S _ _ e :=
    x.assoc (g.monotone h) (g.monotone h') (g.monotone h'') (φ.toFun S) (f.monotone e)
  id_comp h S _ _ e := x.id_comp (g.monotone h) (φ.toFun S) (f.monotone e)
  comp_id h S _ _ e := x.comp_id (g.monotone h) (φ.toFun S) (f.monotone e)

/-- Restriction of a morphism of strings. -/
def pullbackHom (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) {x y : LevelString V}
    (η : x ⟶ y) : x.pullback φ f g ⟶ y.pullback φ f g where
  app h := (LevelHom.pullbackFunctor φ f).map (η.app (g.monotone h))
  idIso_comm β := congrArg (LevelHom.pullbackFunctor φ f).map (η.idIso_comm (g β))
  compIso_comm h h' :=
    congrArg (LevelHom.pullbackFunctor φ f).map (η.compIso_comm (g.monotone h) (g.monotone h'))

/-- Restriction of strings, as a functor. -/
def pullbackFunctor (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    LevelString V ⥤ LevelString fun β ↦ (V (g β)).pullback φ f where
  obj x := x.pullback φ f g
  map η := pullbackHom φ f g η
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- Icons between equal strings with equal components are equal. -/
theorem heq_of_app {V' : R → LevelData k m P} (eV : V = V') {x y : LevelString V}
    {x' y' : LevelString V'} (hx : HEq x x') (hy : HEq y y') {η : x ⟶ y} {θ : x' ⟶ y'}
    (w : ∀ {β γ : R} (h : β ≤ γ), HEq (η.app h) (θ.app h)) : HEq η θ := by
  subst eV
  cases eq_of_heq hx
  cases eq_of_heq hy
  exact heq_of_eq (hom_ext fun h ↦ eq_of_heq (w h))

/-- Strings with equal edges and comparisons are equal. -/
theorem heq_of_comparisons {V' : R → LevelData k m P} (hV : V = V') {x : LevelString V}
    {y : LevelString V'} (hm : ∀ {β γ : R} (h : β ≤ γ), HEq (x.map h) (y.map h))
    (hi : ∀ β, HEq (x.idIso β).hom (y.idIso β).hom)
    (hc : ∀ {β γ δ : R} (h : β ≤ γ) (h' : γ ≤ δ),
      HEq (x.compIso h h').hom (y.compIso h h').hom) : HEq x y := by
  subst hV
  obtain ⟨M, I, K, _, _, _⟩ := x
  obtain ⟨M', I', K', _, _, _⟩ := y
  obtain rfl : @M = @M' := funext fun β ↦ funext fun γ ↦ funext fun h ↦ eq_of_heq (hm h)
  obtain rfl : I = I' := funext fun β ↦ Iso.ext (eq_of_heq (hi β))
  obtain rfl : @K = @K' := funext fun β ↦ funext fun γ ↦ funext fun δ ↦ funext fun h ↦
    funext fun h' ↦ Iso.ext (eq_of_heq (hc h h'))
  rfl

/-- Restriction of a string along a map of points. -/
def reindex (g : R' →o R) (x : LevelString V) : LevelString fun β ↦ V (g β) where
  map h := x.map (g.monotone h)
  idIso β := x.idIso (g β)
  compIso h h' := x.compIso (g.monotone h) (g.monotone h')
  assoc h h' h'' := x.assoc (g.monotone h) (g.monotone h') (g.monotone h'')
  id_comp h := x.id_comp (g.monotone h)
  comp_id h := x.comp_id (g.monotone h)

/-- Restriction of a morphism of strings along a map of points. -/
def reindexHom (g : R' →o R) {x y : LevelString V} (η : x ⟶ y) : reindex g x ⟶ reindex g y where
  app h := η.app (g.monotone h)
  idIso_comm β := η.idIso_comm (g β)
  compIso_comm h h' := η.compIso_comm (g.monotone h) (g.monotone h')

/-- Restriction of strings along a map of points, as a functor. -/
def reindexFunctor (g : R' →o R) : LevelString V ⥤ LevelString fun β ↦ V (g β) where
  obj := reindex g
  map := @reindexHom _ _ _ _ _ _ _ _ _ _ g
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- Restriction along the identity does nothing to strings. -/
theorem reindex_id (x : LevelString V) : reindex OrderHom.id x = x := by
  cases x
  rfl

/-- Restriction along identities and a map of points is restriction along the latter. -/
theorem heq_pullback_id (x : LevelString V) (g : R' →o R) :
    HEq (x.pullback (ColourMap.id m) (OrderHom.id : P →o P) g) (reindex g x) :=
  heq_of_comparisons (funext fun _ ↦ LevelData.pullback_id _) (fun _ ↦ LevelHom.heq_pullback_id _)
    (fun _ ↦ LevelHom.heq_pullbackFunctor_map_id _) fun _ _ ↦ LevelHom.heq_pullbackFunctor_map_id _

/-- On morphisms, restriction along identities and a map of points is that along the latter. -/
theorem heq_pullbackFunctor_map_id {x y : LevelString V} (η : x ⟶ y) (g : R' →o R) :
    HEq ((pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P) g).map η)
      ((reindexFunctor g).map η) :=
  heq_of_app (funext fun _ ↦ LevelData.pullback_id _) (heq_pullback_id x g) (heq_pullback_id y g)
    fun _ ↦ LevelHom.heq_pullbackFunctor_map_id _

/-- The restriction of a string along identities is the string. -/
theorem heq_pullback_id_id (x : LevelString V) :
    HEq (x.pullback (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R)) x :=
  (heq_pullback_id x OrderHom.id).trans (heq_of_eq (reindex_id x))

/-- The restriction of a morphism of strings along identities is the morphism. -/
theorem heq_pullbackFunctor_map_id_id {x y : LevelString V} (η : x ⟶ y) :
    HEq ((pullbackFunctor (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R)).map η)
      η :=
  heq_of_app (funext fun _ ↦ LevelData.pullback_id _) (heq_pullback_id_id x) (heq_pullback_id_id y)
    fun _ ↦ LevelHom.heq_pullbackFunctor_map_id _

variable {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R''] (φ : ColourMap m' m) (f : Q →o P)
  (g : R' →o R) (ψ : ColourMap m'' m') (f' : Q' →o Q) (g' : R'' →o R')

/-- Restriction of strings is functorial. -/
theorem heq_pullback_comp (x : LevelString V) :
    HEq (x.pullback (ψ.comp φ) (f.comp f') (g.comp g')) ((x.pullback φ f g).pullback ψ f' g') :=
  heq_of_comparisons (funext fun _ ↦ LevelData.pullback_comp _ φ f ψ f')
    (fun _ ↦ LevelHom.heq_pullback_comp φ f ψ f' _)
    (fun _ ↦ LevelHom.heq_pullbackFunctor_map_comp φ f ψ f' _)
    fun _ _ ↦ LevelHom.heq_pullbackFunctor_map_comp φ f ψ f' _

/-- Restriction of morphisms of strings is functorial. -/
theorem heq_pullbackFunctor_map_comp {x y : LevelString V} (η : x ⟶ y) :
    HEq ((pullbackFunctor (ψ.comp φ) (f.comp f') (g.comp g')).map η)
      ((pullbackFunctor ψ f' g').map ((pullbackFunctor φ f g).map η)) :=
  heq_of_app (funext fun _ ↦ LevelData.pullback_comp _ φ f ψ f') (heq_pullback_comp φ f g ψ f' g' x)
    (heq_pullback_comp φ f g ψ f' g' y) fun _ ↦ LevelHom.heq_pullbackFunctor_map_comp φ f ψ f' _

end LevelString

end Canon

end
