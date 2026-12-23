import Canon.AlgebraicTopology.Theta.EkMonoidal
import Canon.AlgebraicTopology.Theta.SegalSheaf
import Canon.AlgebraicTopology.Operad.LittleCubes

universe u w w'

open CategoryTheory Limits Opposite Function

namespace CategoryTheory.Theta

variable {n : ℕ}

variable (n) in
/-- Pointed maps whose underlying map is a levelwise (presheaf) weak equivalence, not a Segal- or
univalence-local one; the localization at these is the homotopy category of all pointed
presheaves on Θ_n.
See more: Ayala–Francis, The cobordism hypothesis, equations (17)-(18), §4.4, p. 29.
Catalogue: qt-con-groupoid-completion. -/
abbrev pointedWeakEquivalences : MorphismProperty (PointedPresheaf.{u} n) :=
  (levelwiseWeakEquivalences n).inverseImage (CategoryOfElements.π _)

/-- A pointed space `(X, x)` as a pointed presheaf: the constant presheaf at `X`, pointed at `x`.
Object part only: the functor `Spaces^{∗/} → PointedPresheaf n` on morphisms is not defined
here. The constant presheaf is a univalent Segal sheaf for every space `X`
(`DeloopingFurtherChecks.isUnivalentSegalSheaf_const`).
See more: Ayala–Francis, The cobordism hypothesis, equations (17)-(18), §4.4, p. 29.
Catalogue: qt-con-groupoid-completion. -/
abbrev constPointed (X : TopCat.{u}) (x : X) : PointedPresheaf.{u} n :=
  ⟨(Functor.const _).obj X, x⟩

/-- The pointed flag `j ↦ (C_{j+k}, x_j)` of a flagged (∞,n+k)-category `C_0 → ⋯ → C_{n+k}`
pointed by `x ∈ C_0(c_0)`, with `x_j` the image of `x` in `C_{j+k}`.
See more: Ayala–Francis, The cobordism hypothesis, equation (15), §4.2, p. 27.
Catalogue: qt-def-flagged-looping-functor-omega-k-on-pointed-flagged-n-k-categ. -/
def pointedShiftedFlag (k : ℕ) (C : ObjectProperty.FullSubcategory (IsFlagged.{u} (n := n + k)))
    (x : objects (C.obj.obj 0).obj) : Fin (n + 1) ⥤ PointedPresheaf.{u} (n + k) :=
  let D := C.obj ⋙ ObjectProperty.ι _
  let i (j : Fin (n + 1)) : Fin (n + k + 1) := ⟨j + k, by omega⟩
  have key {a b c : Fin (n + k + 1)} (f : a ⟶ b) (g : b ⟶ c) (y) :
      (D.map g).app (op (cell _ 0 (Nat.zero_le _))) ((D.map f).app _ y) =
        (D.map (f ≫ g)).app _ y := by rw [D.map_comp]; rfl
  { obj j := ⟨D.obj (i j), (D.map (homOfLE (Fin.zero_le (i j)))).app _ x⟩
    map {j j'} f := ⟨D.map (homOfLE (Fin.mk_le_mk.2 (by have := leOfHom f; omega))), key _ _ x⟩
    map_id _ := CategoryOfElements.ext _ _ _ (D.map_id _)
    map_comp _ _ := CategoryOfElements.ext _ _ _ (D.map_comp _ _) }

/-- The flag `Ω^k C_k → ⋯ → Ω^k C_{n+k}` of presheaves beneath the flagged looping
`Ω^k C = kEnd_C(1)` of a pointed flagged (∞,n+k)-category. This is not the whole notion of the
source: the E_k-monoidal structure, which makes `Ω^k C` an E_k-algebra in flagged
(∞,n)-categories, is left out, and it is not proved that the flag is a flagged (∞,n)-category.
No statement of the library uses it.
See more: Ayala–Francis, The cobordism hypothesis, equation (15), §4.2, p. 27.
Catalogue: qt-def-flagged-looping-functor-omega-k-on-pointed-flagged-n-k-categ. -/
def flaggedLooping (k : ℕ) (C : ObjectProperty.FullSubcategory (IsFlagged.{u} (n := n + k)))
    (x : objects (C.obj.obj 0).obj) : Fin (n + 1) ⥤ (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  pointedShiftedFlag k C x ⋙ iteratedLoopingFunctor k

variable (n) in
/-- Pointed flagged (∞,n)-categories `fCat_n^{∗/}`: pairs `(C, x)` of a flagged (∞,n)-category
`C_0 → ⋯ → C_n` and `x ∈ C_0(c_0)`, with the flagged maps `α` such that `α x = y`; the category
of elements of `C ↦ C_0(c_0)`.
See more: Ayala–Francis, The cobordism hypothesis, equation (15), §4.2, p. 27.
Catalogue: qt-def-flagged-looping-functor-omega-k-on-pointed-flagged-n-k-categ. -/
abbrev PointedFlaggedInftyNCategory :=
  (ObjectProperty.ι (IsFlagged.{u} (n := n)) ⋙ (evaluation _ _).obj 0 ⋙ ObjectProperty.ι _ ⋙
    (evaluation (Theta n)ᵒᵖ TopCat.{u}).obj (op (cell n 0 (Nat.zero_le n))) ⋙
      forget TopCat).Elements

/-- The pointed flag `pointedShiftedFlag` on pointed flagged maps: `α : (C, x) → (D, y)` acts on
level `j` by its component `α_{j+k} : (C_{j+k}, x_j) → (D_{j+k}, y_j)`.
See more: Ayala–Francis, The cobordism hypothesis, equation (15), §4.2, p. 27.
Catalogue: qt-def-flagged-looping-functor-omega-k-on-pointed-flagged-n-k-categ. -/
def pointedShiftedFlagFunctor (k : ℕ) :
    PointedFlaggedInftyNCategory.{u} (n + k) ⥤ Fin (n + 1) ⥤ PointedPresheaf.{u} (n + k) where
  obj P := pointedShiftedFlag k P.1 P.2
  map {P Q} f :=
    let α := Functor.whiskerRight ((ObjectProperty.ι _).map f.1) (ObjectProperty.ι _)
    have key (a : Fin (n + k + 1)) :
        (α.app a).app (op (cell _ 0 (Nat.zero_le _)))
          (((P.1.obj ⋙ ObjectProperty.ι _).map (homOfLE (Fin.zero_le a))).app _ P.2) =
        ((Q.1.obj ⋙ ObjectProperty.ι _).map (homOfLE (Fin.zero_le a))).app _ Q.2 := by
      rw [← f.2]
      exact congrArg (fun β => β.app (op (cell _ 0 (Nat.zero_le _))) P.2)
        (α.naturality (homOfLE (Fin.zero_le a)))
    { app _ := ⟨α.app _, key _⟩
      naturality _ _ _ := CategoryOfElements.ext _ _ _ (α.naturality _) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `fCat_{n+k}^{∗/} → Fun([n], PShv(Θ_n))` beneath the flagged looping functor (15),
with object part `flaggedLooping`: a pointed flagged map `α` acts on level `j` by
`iteratedLoopingMap k α_{j+k}`. The functor of the source goes to E_k-algebras in flagged
(∞,n)-categories; here the E_k-monoidal structures are left out, and it is not proved that the
values are flagged (∞,n)-categories. No statement of the library uses it.
See more: Ayala–Francis, The cobordism hypothesis, equation (15), §4.2, p. 27.
Catalogue: qt-def-flagged-looping-functor-omega-k-on-pointed-flagged-n-k-categ. -/
def flaggedLoopingFunctor (k : ℕ) :
    PointedFlaggedInftyNCategory.{u} (n + k) ⥤ Fin (n + 1) ⥤ (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  pointedShiftedFlagFunctor k ⋙ (Functor.whiskeringRight _ _ _).obj (iteratedLoopingFunctor k)

/-- The delooping `B_k A` of an E_k-monoidal (∞,n)-category, a pointed (∞,n+k)-category.
See more: Ayala–Francis, The cobordism hypothesis, equation (12), §3.4, p. 24.
Catalogue: qt-con-delooping-adjunction. -/
abbrev EkMonoidalStructure.delooping {k : ℕ} {A : (Theta n)ᵒᵖ ⥤ TopCat.{u}}
    (s : EkMonoidalStructure k A) : PointedPresheaf.{u} (n + k) :=
  ⟨s.deloop, s.basepoint⟩

/-- An E_k-monoidal structure on `Ω^k C` of a pointed presheaf `(C, x)` on `Θ_{n+k}`: an
E_k-structure whose delooping maps to `(C, x)` by a pointed map `ε : B_k Ω^k C → C` (a counit
only when `IsDeloopingCounit` holds) that is a weak equivalence on `Ω^k`, inverse to the
identification `Ω^k C ≃ Ω^k B_k Ω^k C`.

This differs from the source, which defines one structure on `Ω^k C`, by factorization homology of
`C` over vari-framed (n+k)-manifolds. Here a structure is chosen data: that a pointed
(∞,n+k)-category has one, and that two of them are equivalent, is not proved, and `C` may be any
presheaf of spaces. No statement of the library uses it.
See more: Ayala–Francis, The cobordism hypothesis, Remark 3.18, p. 24.
Catalogue: qt-con-ek-monoidal-structure-on-the-k-fold-delooping-omega-k-c. -/
structure LoopingEkStructure (k : ℕ) (C : (Theta (n + k))ᵒᵖ ⥤ TopCat.{u}) (x : objects C)
    extends EkMonoidalStructure k (iteratedLooping k C x) where
  /-- The map `ε : B_k Ω^k C → C`, a counit only when `IsDeloopingCounit` holds. -/
  toBase : toEkMonoidalStructure.delooping ⟶ (⟨C, x⟩ : PointedPresheaf.{u} (n + k))
  /-- `Ω^k ε` is a levelwise weak equivalence. -/
  loop_weq : levelwiseWeakEquivalences n (iteratedLoopingMap k toBase)
  /-- `Ω^k ε` inverts the identification `Ω^k C ≃ Ω^k B_k Ω^k C`. -/
  iso_hom_comp : iso.hom ≫ (levelwiseWeakEquivalences n).Q.map (iteratedLoopingMap k toBase) = 𝟙 _

/-- The universal property of a counit of `B_k ⊣ Ω^k : Alg_{E_k}(Cat_n) ⇄ Cat_{n+k}^{∗/}` at
`(C, x)`: every pointed map in the homotopy category from the delooping of an E_k-monoidal
(∞,n)-category to `(C, x)` factors uniquely through `ε : B_k Ω^k C → C`.

This is only one part of the adjunction of the source: the functors `B_k` and `Ω^k`, the full
faithfulness of `B_k` and its essential image do not occur, the homotopy category is that of all
pointed presheaves on `Θ_{n+k}`, not of (∞,n+k)-categories, and `k` may be `0`. No statement of the
library uses it.
See more: Ayala–Francis, The cobordism hypothesis, equation (12), §3.4, p. 24.
Catalogue: qt-con-delooping-adjunction. -/
def LoopingEkStructure.IsDeloopingCounit {k : ℕ} {C : (Theta (n + k))ᵒᵖ ⥤ TopCat.{u}}
    {x : objects C} (t : LoopingEkStructure k C x) : Prop :=
  ∀ (A : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (s : EkMonoidalStructure k A),
    Bijective fun g : (pointedWeakEquivalences (n + k)).Q.obj s.delooping ⟶
      (pointedWeakEquivalences (n + k)).Q.obj t.delooping =>
        g ≫ (pointedWeakEquivalences (n + k)).Q.map t.toBase

end CategoryTheory.Theta

namespace Operad

/-- `Disk^fr_k ≃ E_k`, modelled by rectilinear embeddings `⊔_I ℝ^k ↪ ℝ^k`: the little `k`-cubes
operad, arity recording the functor `Disk^fr_k → Fin_∗` of connected components.
See more: Ayala–Francis, The cobordism hypothesis, Remark 3.18, p. 24, unnumbered.
Catalogue: qt-def-disk-operad. -/
abbrev framedDisks (k : ℕ) : Operad.{0} := littleCubes k

/-- The restriction `f^* θ` of a `D`-algebra along an operad map `f : C → D`.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def Algebra.comap {C D : Operad.{u}} (f : C.Hom D) {X : Type w} [TopologicalSpace X] {x₀ : X}
    (θ : D.Algebra X x₀) : C.Algebra X x₀ where
  act c y := θ.act (f.app _ c) y
  continuous_act m := (θ.continuous_act m).comp
    (((f.app m).continuous.comp continuous_fst).prodMk continuous_snd)
  act_zero := (congrArg (θ.act · Fin.elim0) (Subsingleton.elim _ _)).trans θ.act_zero
  act_one y := by rw [f.map_one]; exact θ.act_one y
  act_comp js c d y := by rw [f.map_comp]; exact θ.act_comp js _ _ y
  act_relabel e c y := by rw [f.map_relabel]; exact θ.act_relabel e _ y

/-- A morphism of `C`-algebras `(X, x₀, θ) → (Y, y₀, θ')`: a continuous map `f` with
`f (θ(c; y)) = θ'(c; f ∘ y)` (it preserves the units, `θ₀(∗) = x₀`).
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
structure Algebra.Hom {C : Operad.{u}} {X : Type w} [TopologicalSpace X] {x₀ : X}
    {Y : Type w'} [TopologicalSpace Y] {y₀ : Y} (θ : C.Algebra X x₀) (θ' : C.Algebra Y y₀)
    extends C(X, Y) where
  /-- `f` commutes with the actions. -/
  map_act : ∀ {j : ℕ} (c : C.ops j) (y : Fin j → X),
    toFun (θ.act c y) = θ'.act c (toFun ∘ y)

/-- The identity morphism of a `C`-algebra.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def Algebra.Hom.id {C : Operad.{u}} {X : Type w} [TopologicalSpace X] {x₀ : X}
    (θ : C.Algebra X x₀) : θ.Hom θ where
  toContinuousMap := ContinuousMap.id X
  map_act _ _ := rfl

/-- The composite `g ∘ f` of morphisms of `C`-algebras.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def Algebra.Hom.comp {C : Operad.{u}} {X : Type w} [TopologicalSpace X] {x₀ : X}
    {Y : Type w'} [TopologicalSpace Y] {y₀ : Y} {Z : Type*} [TopologicalSpace Z] {z₀ : Z}
    {θ : C.Algebra X x₀} {θ' : C.Algebra Y y₀} {θ'' : C.Algebra Z z₀}
    (g : θ'.Hom θ'') (f : θ.Hom θ') : θ.Hom θ'' where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  map_act c y := (congrArg g.toFun (f.map_act c y)).trans (g.map_act c _)

/-- The restriction `φ^* f : φ^* θ → φ^* θ'` of a morphism of `D`-algebras along an operad map
`φ : C → D`, the same continuous map.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def Algebra.Hom.comap {C D : Operad.{u}} (φ : C.Hom D) {X : Type w} [TopologicalSpace X]
    {x₀ : X} {Y : Type w'} [TopologicalSpace Y] {y₀ : Y} {θ : D.Algebra X x₀}
    {θ' : D.Algebra Y y₀} (f : θ.Hom θ') : (θ.comap φ).Hom (θ'.comap φ) where
  toContinuousMap := f.toContinuousMap
  map_act c y := f.map_act (φ.app _ c) y

/-- The category `Alg_C(Spaces)` of `C`-algebras: a based space with a `C`-algebra structure.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
structure AlgebraCat (C : Operad.{u}) : Type (max u (w + 1)) where
  /-- The underlying space. -/
  carrier : Type w
  /-- The topology of the underlying space. -/
  [top : TopologicalSpace carrier]
  /-- The unit. -/
  base : carrier
  /-- The `C`-algebra structure. -/
  alg : C.Algebra carrier base

attribute [instance] AlgebraCat.top

/-- `Alg_C(Spaces)` is a category, with the morphisms of `C`-algebras.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
instance AlgebraCat.instCategory (C : Operad.{u}) : Category.{w} (AlgebraCat.{u, w} C) where
  Hom A B := A.alg.Hom B.alg
  id A := Algebra.Hom.id A.alg
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A section of `Alg_{E_•}(Spaces) → ℕ`: E_k-algebras `A_k` with E_k-algebra maps
`A_k → A_{k+1}|_{E_k}`, restriction along the stabilisation `E_k → E_{k+1}`.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
structure CompatibleEkAlgebras where
  /-- The underlying space of `A_k`. -/
  space : ℕ → Type u
  /-- The topology of `A_k`. -/
  [top : ∀ k, TopologicalSpace (space k)]
  /-- The unit of `A_k`. -/
  base : ∀ k, space k
  /-- The E_k-algebra structure of `A_k`. -/
  alg : ∀ k, (littleCubes k).Algebra (space k) (base k)
  /-- The structure maps `A_k → A_{k+1}`. -/
  map : ∀ k, C(space k, space (k + 1))
  /-- The structure maps are E_k-algebra maps `A_k → A_{k+1}|_{E_k}`. -/
  map_act : ∀ k {j : ℕ} (c : (littleCubes k).ops j) (y : Fin j → space k),
    map k ((alg k).act c y) = (alg (k + 1)).act ((littleCubesStabilize k).app j c) (map k ∘ y)

attribute [instance] CompatibleEkAlgebras.top

/-- A Cartesian section: every structure map `A_k → A_{k+1}|_{E_k}` is an equivalence.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def CompatibleEkAlgebras.IsCartesian (A : CompatibleEkAlgebras.{u}) : Prop :=
  ∀ k, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom (A.map k)))

/-- A morphism of sections `A → B`: E_k-algebra maps `f_k : A_k → B_k` commuting with the
structure maps, `B.map k ∘ f_k = f_{k+1} ∘ A.map k`.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
structure CompatibleEkAlgebras.Hom (A B : CompatibleEkAlgebras.{u}) where
  /-- The E_k-algebra maps `f_k : A_k → B_k`. -/
  app : ∀ k, (A.alg k).Hom (B.alg k)
  /-- `f` commutes with the structure maps. -/
  comm : ∀ k, (B.map k).comp (app k).toContinuousMap =
    (app (k + 1)).toContinuousMap.comp (A.map k)

/-- Sections of `Alg_{E_•}(Spaces) → ℕ` form a category, composition levelwise.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
instance CompatibleEkAlgebras.instCategory : Category.{u} CompatibleEkAlgebras.{u} where
  Hom := CompatibleEkAlgebras.Hom
  id A := ⟨fun k => Algebra.Hom.id (A.alg k), fun _ => rfl⟩
  comp f g := ⟨fun k => (g.app k).comp (f.app k), fun k => ContinuousMap.ext fun x =>
    (DFunLike.congr_fun (g.comm k) ((f.app k).toContinuousMap x)).trans
      (congrArg (g.app (k + 1)).toContinuousMap (DFunLike.congr_fun (f.comm k) x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The functor (14) `Alg_Com(Spaces) → Γ(Alg_{E_•} → ℕ)` on objects: an E_∞-algebra restricted
along each `E_k → E_∞`, with identity structure maps.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def Algebra.toCompatibleEkAlgebras {X : Type u} [TopologicalSpace X] {x₀ : X}
    (θ : littleCubesInfty.Algebra X x₀) : CompatibleEkAlgebras.{u} where
  space _ := X
  base _ := x₀
  alg k := θ.comap (littleCubesInftyIncl k)
  map _ := ContinuousMap.id X
  map_act k j c y := congrArg (θ.act · y) (littleCubesColimit.ι_stabilize k j c).symm

/-- The functor (14) on morphisms: a map of E_∞-algebras restricted along each `E_k → E_∞`.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def Algebra.Hom.toCompatibleEkAlgebras {X : Type u} [TopologicalSpace X] {x₀ : X}
    {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {θ : littleCubesInfty.Algebra X x₀}
    {θ' : littleCubesInfty.Algebra Y y₀} (f : θ.Hom θ') :
    θ.toCompatibleEkAlgebras ⟶ θ'.toCompatibleEkAlgebras :=
  CompatibleEkAlgebras.Hom.mk (fun k => f.comap (littleCubesInftyIncl k)) fun _ => rfl

/-- The functor (14) `Alg_Com(Spaces) → Γ(Alg_{E_•} → ℕ)`, `Com` modelled by `E_∞`: on objects
`Algebra.toCompatibleEkAlgebras`, on morphisms `Algebra.Hom.toCompatibleEkAlgebras`.
See more: Ayala–Francis, The cobordism hypothesis, equation (14), §4.1, p. 26.
Catalogue: qt-con-fully-faithful-embedding-of-commutative-algebras-into-compat. -/
def compatibleEkAlgebrasFunctor :
    AlgebraCat.{0, u} littleCubesInfty ⥤ CompatibleEkAlgebras.{u} where
  obj A := A.alg.toCompatibleEkAlgebras
  map f := Algebra.Hom.toCompatibleEkAlgebras f
  map_id _ := rfl
  map_comp _ _ := rfl

end Operad
