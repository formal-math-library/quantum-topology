import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Diagram
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelString
import Mathlib.CategoryTheory.Sigma.Basic

/-!
# The diagram of categories of strings of level diagrams

At `(⟨m⟩, [a], [b])` are the strings of length `b` of level-`m` diagrams on `[a]` that satisfy a
given condition, stable under restriction, such as being diagrams of the Morita 3-category. Finite
pointed sets act by preimages of subsets, so that the diagram is strictly functorial.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Section 3, Construction 3.1 and Variant 3.4 (after Segal,
1974).
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k]

@[ext]
theorem ColourMap.ext {m m' : ℕ} {φ ψ : ColourMap m m'} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- The preimage of subsets along a map of finite pointed sets. -/
def SegalGamma.colour {γ γ' : SegalGamma} (f : γ ⟶ γ') : ColourMap γ'.card γ.card where
  toFun S i := (f.toFun i).elim false S
  map_sum {T U W} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j
  map_empty {S} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j

theorem SegalGamma.colour_comp {γ γ' γ'' : SegalGamma} (f : γ ⟶ γ') (g : γ' ⟶ γ'') :
    SegalGamma.colour (f ≫ g) = (SegalGamma.colour g).comp (SegalGamma.colour f) := by
  ext S i
  change ((f.toFun i).bind g.toFun).elim false S =
    (f.toFun i).elim false fun j ↦ (g.toFun j).elim false S
  cases f.toFun i <;> rfl

/-- A condition on level diagrams that restriction preserves. -/
structure LevelCondition (k : Type w) [Field k] where
  /-- The condition. -/
  holds : ∀ {m : ℕ} {P : Type} [Preorder P], LevelData k m P → Prop
  /-- It is preserved by restriction. -/
  pullback : ∀ {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {L : LevelData k m P}
    (φ : ColourMap m' m) (f : Q →o P), holds L → holds (L.pullback φ f)

variable {C : LevelCondition k} {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q]
  [Preorder R] [Preorder R']

variable (C m P) in
/-- The level diagrams satisfying a condition. -/
def LevelCondition.Obj : Type w :=
  { L : LevelData k m P // C.holds L }

/-- Restriction of a level diagram satisfying a condition. -/
def LevelCondition.Obj.pullback (L : C.Obj m P) (φ : ColourMap m' m) (f : Q →o P) : C.Obj m' Q :=
  ⟨L.1.pullback φ f, C.pullback φ f L.2⟩

variable (C) in
/-- The strings over `R` with given vertices. -/
abbrev LevelCondition.StringsWith (V : R → C.Obj m P) : Type w :=
  LevelString fun β ↦ (V β).1

variable (C m P R) in
/-- The strings over `R`, with any vertices. -/
abbrev LevelCondition.StringCat : Type w :=
  Σ V : R → C.Obj m P, C.StringsWith V

namespace LevelCondition

instance stringCatCategory : Category.{w} (C.StringCat m P R) :=
  CategoryTheory.Sigma.sigma

/-- The inclusion of the strings with given vertices. -/
abbrev stringIncl (V : R → C.Obj m P) : C.StringsWith V ⥤ C.StringCat m P R :=
  CategoryTheory.Sigma.incl (C := fun W : R → C.Obj m P ↦ C.StringsWith W) V

/-- Functors out of strings are equal when they agree on those with given vertices. -/
theorem stringCat_functor_ext {E : Type w} [Category.{w} E] {F G : C.StringCat m P R ⥤ E}
    (h : ∀ V, C.stringIncl V ⋙ F = C.stringIncl V ⋙ G) : F = G := by
  refine CategoryTheory.Functor.hext (fun ⟨V, x⟩ ↦ Functor.congr_obj (h V) x) ?_
  rintro ⟨V, x⟩ ⟨V', y⟩ ⟨η⟩
  exact congr_arg_heq (fun F : C.StringsWith V ⥤ E ↦ F.map η) (h V)

/-- Restriction of strings with given vertices, as strings with any vertices. -/
def restrictFibre (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (V : R → C.Obj m P) :
    C.StringsWith V ⥤ C.StringCat m' Q R' :=
  LevelString.pullbackFunctor φ f g ⋙ C.stringIncl fun β ↦ (V (g β)).pullback φ f

/-- Restriction of strings. -/
def restrictStrings (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    C.StringCat m P R ⥤ C.StringCat m' Q R' :=
  CategoryTheory.Sigma.desc (restrictFibre φ f g)

/-- On strings with given vertices, restriction is that of these strings. -/
theorem stringIncl_comp_restrictStrings (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R)
    (V : R → C.Obj m P) :
    C.stringIncl V ⋙ restrictStrings φ f g = restrictFibre (C := C) φ f g V :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Equal functors to strings with given vertices are equal as functors to all strings. -/
theorem comp_stringIncl_congr {A : Type w} [Category.{w} A] {W W' : R → C.Obj m P} (hW : W = W')
    {F : A ⥤ C.StringsWith W} {G : A ⥤ C.StringsWith W'} (h : ∀ x, HEq (F.obj x) (G.obj x))
    (h' : ∀ {x y : A} (u : x ⟶ y), HEq (F.map u) (G.map u)) :
    F ⋙ C.stringIncl W = G ⋙ C.stringIncl W' := by
  subst hW
  exact congrArg (· ⋙ C.stringIncl W)
    (CategoryTheory.Functor.hext (fun x ↦ eq_of_heq (h x)) fun _ _ u ↦ h' u)

/-- The restriction of a diagram along identities is the diagram. -/
theorem Obj.pullback_id (L : C.Obj m P) : L.pullback (ColourMap.id m) OrderHom.id = L :=
  Subtype.ext (a1 := L.pullback (ColourMap.id m) OrderHom.id) (LevelData.pullback_id L.1)

/-- Restriction of diagrams is functorial. -/
theorem Obj.pullback_comp {m'' : ℕ} {Q' : Type} [Preorder Q'] (L : C.Obj m P) (φ : ColourMap m' m)
    (f : Q →o P) (ψ : ColourMap m'' m') (f' : Q' →o Q) :
    L.pullback (ψ.comp φ) (f.comp f') = (L.pullback φ f).pullback ψ f' :=
  Subtype.ext (a1 := L.pullback (ψ.comp φ) (f.comp f')) (LevelData.pullback_comp L.1 φ f ψ f')

theorem restrictStrings_id :
    restrictStrings (C := C) (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R) =
      𝟭 _ := by
  refine stringCat_functor_ext fun V ↦ ?_
  rw [stringIncl_comp_restrictStrings]
  exact comp_stringIncl_congr (A := C.StringsWith V)
    (W := fun β ↦ (V β).pullback (ColourMap.id m) OrderHom.id) (W' := V)
    (F := LevelString.pullbackFunctor (ColourMap.id m) OrderHom.id OrderHom.id)
    (G := 𝟭 (C.StringsWith V)) (funext fun β ↦ (V β).pullback_id)
    (fun x ↦ LevelString.heq_pullback_id_id x)
    fun {x y} (u : x ⟶ y) ↦ LevelString.heq_pullbackFunctor_map_id_id u

theorem restrictStrings_comp {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R'']
    (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (ψ : ColourMap m'' m') (f' : Q' →o Q)
    (g' : R'' →o R') :
    restrictStrings (C := C) (ψ.comp φ) (f.comp f') (g.comp g') =
      restrictStrings (C := C) φ f g ⋙ restrictStrings (C := C) ψ f' g' := by
  refine stringCat_functor_ext fun V ↦ ?_
  have h : C.stringIncl V ⋙ restrictStrings (C := C) φ f g ⋙ restrictStrings (C := C) ψ f' g' =
      (LevelString.pullbackFunctor φ f g ⋙ LevelString.pullbackFunctor ψ f' g') ⋙
        C.stringIncl fun β ↦ ((V (g (g' β))).pullback φ f).pullback ψ f' :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  rw [stringIncl_comp_restrictStrings, h]
  exact comp_stringIncl_congr (A := C.StringsWith V)
    (W := fun β ↦ (V (g (g' β))).pullback (ψ.comp φ) (f.comp f'))
    (W' := fun β ↦ ((V (g (g' β))).pullback φ f).pullback ψ f')
    (F := LevelString.pullbackFunctor (ψ.comp φ) (f.comp f') (g.comp g'))
    (G := LevelString.pullbackFunctor φ f g ⋙ LevelString.pullbackFunctor ψ f' g')
    (funext fun β ↦ (V (g (g' β))).pullback_comp φ f ψ f')
    (fun x ↦ LevelString.heq_pullback_comp φ f g ψ f' g' x)
    fun {x y} (u : x ⟶ y) ↦ LevelString.heq_pullbackFunctor_map_comp φ f g ψ f' g' u

variable (C) in
/-- The diagram of categories of strings of level diagrams satisfying a condition. -/
def stringDiagram : TensorMoritaDiagram.{w} where
  obj X := Cat.of (C.StringCat X.1.card (Fin (X.2.1.unop.len + 1)) (Fin (X.2.2.unop.len + 1)))
  map u := (restrictStrings (C := C) (SegalGamma.colour u.1) u.2.1.unop.toOrderHom
    u.2.2.unop.toOrderHom).toCatHom
  map_id X := by
    refine Cat.Hom.ext ?_
    exact restrictStrings_id
  map_comp u v := by
    refine Cat.Hom.ext ?_
    refine Eq.trans ?_ (restrictStrings_comp (SegalGamma.colour u.1) u.2.1.unop.toOrderHom
      u.2.2.unop.toOrderHom (SegalGamma.colour v.1) v.2.1.unop.toOrderHom v.2.2.unop.toOrderHom)
    exact congrArg (fun φ ↦ restrictStrings (C := C) φ
      (u.2.1.unop.toOrderHom.comp v.2.1.unop.toOrderHom)
      (u.2.2.unop.toOrderHom.comp v.2.2.unop.toOrderHom)) (SegalGamma.colour_comp u.1 v.1)

end LevelCondition

end Canon

end
