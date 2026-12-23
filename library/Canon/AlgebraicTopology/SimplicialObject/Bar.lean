import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.PathCategory.Basic


universe v u

open CategoryTheory Limits Opposite MonoidalCategory TypeCat MonObj

namespace CategoryTheory

namespace Comonad

variable {D : Type u} [Category.{v} D] (G : Comonad D) (X : D)

def barObj : ℕ → D
  | 0 => X
  | n + 1 => G.obj (barObj n)

def barFace : (k : ℕ) → Fin (k + 1) → (G.barObj X (k + 1) ⟶ G.barObj X k)
  | k, ⟨0, _⟩ => G.ε.app (G.barObj X k)
  | k + 1, ⟨i + 1, h⟩ => G.map (barFace k ⟨i, by omega⟩)
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

def barDegeneracy : (k : ℕ) → Fin (k + 1) → (G.barObj X (k + 1) ⟶ G.barObj X (k + 2))
  | k, ⟨0, _⟩ => G.δ.app (G.barObj X k)
  | k + 1, ⟨j + 1, h⟩ => G.map (barDegeneracy k ⟨j, by omega⟩)
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

open Simplicial in
structure BarResolution where
  toAugmented : SimplicialObject.Augmented D
  iso (n : ℕ) : toAugmented.left _⦋n⦌ ≅ G.barObj X (n + 1)
  isoRight : toAugmented.right ≅ X
  δ_eq (n : ℕ) (i : Fin (n + 2)) :
    toAugmented.left.δ i = (iso (n + 1)).hom ≫ G.barFace X (n + 1) i ≫ (iso n).inv
  σ_eq (n : ℕ) (i : Fin (n + 1)) :
    toAugmented.left.σ i = (iso n).hom ≫ G.barDegeneracy X n i ≫ (iso (n + 1)).inv
  hom_eq : toAugmented.hom.app (op ⦋0⦌) = (iso 0).hom ≫ G.barFace X 0 0 ≫ isoRight.inv

end Comonad

abbrev Adjunction.BarResolution {C : Type*} [Category* C] {D : Type u} [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : D) : Type _ :=
  adj.toComonad.BarResolution X

end CategoryTheory

namespace Action

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (X : Action TopCat.{u} G)

def groupBarLevel (n : ℕ) : Action TopCat.{u} G where
  V := TopCat.of ((Fin (n + 1) → G) × X.V)
  ρ :=
    { toFun g := TopCat.ofHom
        ⟨fun p => (fun i => g * p.1 i, TopCat.Hom.hom (X.ρ g) p.2),
          ((continuous_of_discreteTopology (f := fun q : Fin (n + 1) → G => fun i => g * q i)).comp
            continuous_fst).prodMk ((TopCat.Hom.hom (X.ρ g)).continuous.comp continuous_snd)⟩
      map_one' := TopCat.ext fun p =>
        Prod.ext (funext fun i => one_mul (p.1 i)) (by rw [map_one]; rfl)
      map_mul' g h := TopCat.ext fun p =>
        Prod.ext (funext fun i => mul_assoc g h (p.1 i)) (by rw [map_mul]; rfl) }

def groupBar : SimplicialObject.Augmented (Action TopCat.{u} G) where
  left :=
    { obj n := groupBarLevel G X n.unop.len
      map f :=
        { hom := TopCat.ofHom ⟨fun p => (p.1 ∘ f.unop.toOrderHom, p.2),
            ((continuous_of_discreteTopology
              (f := fun q : Fin _ → G => q ∘ f.unop.toOrderHom)).comp continuous_fst).prodMk
              continuous_snd⟩
          comm _ := rfl }
      map_id _ := rfl
      map_comp _ _ := rfl }
  right := X
  hom :=
    { app _ := { hom := TopCat.ofHom ⟨fun p => p.2, continuous_snd⟩, comm _ := rfl }
      naturality _ _ _ := rfl }

noncomputable def groupBarRealization : Action TopCat.{u} G :=
  (SimplicialObject.geometricRealization.mapAction G).obj
    { V := (groupBar G X).left ⋙ Action.forget TopCat G
      ρ :=
        { toFun g :=
            { app n := ((groupBar G X).left.obj n).ρ g
              naturality _ _ f := (((groupBar G X).left.map f).comm g).symm }
          map_one' := NatTrans.ext (funext fun n => ((groupBar G X).left.obj n).ρ.map_one)
          map_mul' g h :=
            NatTrans.ext (funext fun n => ((groupBar G X).left.obj n).ρ.map_mul g h) } }

noncomputable def groupBarAugmentation : groupBarRealization G X ⟶ X where
  hom := coend.desc (fun n => CartesianMonoidalCategory.fst _ _ ≫
      ((groupBar G X).hom.app (op n)).hom) (by
    intro i j f
    refine (CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _).symm
    exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
      (congrArg Action.Hom.hom ((groupBar G X).hom.naturality f.op)))
  comm g := by
    refine coend.hom_ext fun n => ?_
    change coend.ι _ n ≫ coend.map _ ≫ _ = _
    erw [coend.ι_map_assoc, coend.ι_desc]
    erw [coend.ι_desc_assoc]
    refine (CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _).trans ?_
    exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (((groupBar G X).hom.app (op n)).comm g)

end Action

namespace CategoryTheory

/-- A *right `M`-object* of a monoidal category `C`, for a monoid object `M` of `C` with unit
`η : 𝟙_ C ⟶ M` and multiplication `μ : M ⊗ M ⟶ M`: an object `Y` of `C` with a morphism
`smul : Y ⊗ M ⟶ Y` (the `λ` of the source) which is unital, `(Y ◁ η) ≫ smul = (ρ_ Y).hom`, and
associative, `(Y ◁ μ) ≫ smul = (α_ Y M M).inv ≫ (smul ▷ M) ≫ smul`. With the unit and
associativity isomorphisms suppressed, these are `λ ∘ (1 ⊗ η) = 1` and
`λ ∘ (1 ⊗ μ) = λ ∘ (λ ⊗ 1)`. The left `M`-objects are Mathlib's `ModObj M X`.
See more: may-geometry-iterated-loop-spaces p.53 -/
class RightModObj {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) [MonObj M]
    (Y : C) where
  /-- The action `Y ⊗ M ⟶ Y`. -/
  smul : Y ⊗ M ⟶ Y
  /-- The unit of `M` acts as the identity. -/
  smul_one (Y) : Y ◁ η ≫ smul = (ρ_ Y).hom := by cat_disch
  /-- Acting by a product is acting twice. -/
  smul_mul (Y) : Y ◁ μ ≫ smul = (α_ Y M M).inv ≫ smul ▷ M ≫ smul := by cat_disch

namespace MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y G X : C) [MonObj G] [ModObj G X]

/-- The object `G^{⊗ q} ⊗ X = G ⊗ (G ⊗ (⋯ ⊗ (G ⊗ X)))`, with `q` copies of `G`, bracketed to the
right. -/
def barTail : ℕ → C
  | 0 => X
  | q + 1 => G ⊗ barTail q

/-- The `k + 1` face maps `G^{⊗ (k + 1)} ⊗ X ⟶ G^{⊗ k} ⊗ X`: for `i < k` the `i`-th multiplies the
`(i + 1)`-st and `(i + 2)`-nd copies of `G`, and the `k`-th lets the last copy of `G` act on `X`. -/
def barTailFace : (k : ℕ) → Fin (k + 1) → (barTail G X (k + 1) ⟶ barTail G X k)
  | 0, ⟨0, _⟩ => γ[G, X]
  | k + 1, ⟨0, _⟩ => (α_ G G (barTail G X k)).inv ≫ μ ▷ barTail G X k
  | k + 1, ⟨i + 1, h⟩ => G ◁ barTailFace k ⟨i, by omega⟩
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The `k + 1` degeneracy maps `G^{⊗ k} ⊗ X ⟶ G^{⊗ (k + 1)} ⊗ X`: the `j`-th inserts the unit of
`G` as a new copy of `G` after the first `j` copies. -/
def barTailDegeneracy : (k : ℕ) → Fin (k + 1) → (barTail G X k ⟶ barTail G X (k + 1))
  | k, ⟨0, _⟩ => (λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k
  | k + 1, ⟨j + 1, h⟩ => G ◁ barTailDegeneracy k ⟨j, by omega⟩
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

end MonObj

namespace GraphOn

variable {S : Type u}

abbrev quiver (G : GraphOn.{u} S) : Quiver.{u} S := ⟨fun s t => G (s, t)⟩

def freeCat (G : GraphOn.{u} S) : CategoryOn.{u} S :=
  letI := G.quiver
  ⟨(inferInstance : Category.{u} (Paths S))⟩

end GraphOn

namespace CategoryOn

variable {S : Type u}

def forget : CategoryOn.{u} S ⥤ GraphOn.{u} S where
  obj C p := @Quiver.Hom C.Obj _ p.1 p.2
  map F _ := ↾fun f => F.map f
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryOn

namespace GraphOn

variable {S : Type u}

def freeHomEquiv (G : GraphOn.{u} S) (C : CategoryOn.{u} S) :
    (freeCat G ⟶ C) ≃ (G ⟶ CategoryOn.forget.obj C) where
  toFun Φ p := ↾fun e => Φ.map (@Quiver.Hom.toPath S G.quiver _ _ e)
  invFun φ :=
    letI := G.quiver
    let ψ : S ⥤q C.Obj := ⟨id, fun {s t} (e : G (s, t)) => φ (s, t) e⟩
    { map p := (Paths.lift ψ).map p
      map_id _ := rfl
      map_comp f g := (Paths.lift ψ).map_comp f g }
  left_inv Φ := by
    let _ := G.quiver
    refine CategoryOn.Hom.ext ?_
    funext s t p
    induction (p : Quiver.Path s t) with
    | nil => exact (Φ.map_id s).symm
    | cons q e ih => exact (congrArg (· ≫ _) ih).trans (Φ.map_comp q e.toPath).symm
  right_inv φ := by ext p e; exact Category.id_comp _

def free : GraphOn.{u} S ⥤ CategoryOn.{u} S :=
  Adjunction.leftAdjointOfEquiv (G := CategoryOn.forget) freeHomEquiv fun _ _ _ _ _ => rfl

def freeAdjunction : free (S := S) ⊣ CategoryOn.forget :=
  Adjunction.adjunctionOfEquivLeft _ _

abbrev FreeBarResolution (I : CategoryOn.{u} S) : Type _ := freeAdjunction.BarResolution I

def trivial (S : Type u) : GraphOn.{u} S := fun p => ULift.{u} (PLift (p.1 = p.2))

end GraphOn

abbrev PointedGraphOn (S : Type u) : Type (u + 1) := Under (GraphOn.trivial.{u} S)

namespace PointedGraphOn

variable {S : Type u}

def forget : CategoryOn.{u} S ⥤ PointedGraphOn S where
  obj C := Under.mk (Y := CategoryOn.forget.obj C) fun p =>
    ↾fun x => (eqToHom x.down.down : @Quiver.Hom C.Obj _ _ _)
  map F := Under.homMk (CategoryOn.forget.map F) (by
    ext ⟨s, t⟩ ⟨⟨h⟩⟩; cases h; exact F.map_id s)

def nonBase (P : PointedGraphOn S) : GraphOn.{u} S :=
  fun p => {e : P.right p // ¬ ∃ h : p.1 = p.2, P.hom p ⟨⟨h⟩⟩ = e}

open scoped Classical in
noncomputable def freeHomEquiv (P : PointedGraphOn S) (C : CategoryOn.{u} S) :
    (GraphOn.freeCat P.nonBase ⟶ C) ≃ (P ⟶ forget.obj C) where
  toFun Φ := Under.homMk (fun p => ↾fun e => if h : ∃ h : p.1 = p.2, P.hom p ⟨⟨h⟩⟩ = e
      then (eqToHom h.1 : @Quiver.Hom C.Obj _ _ _) else
      Φ.map (@Quiver.Hom.toPath S P.nonBase.quiver _ _ ⟨e, h⟩))
    (by ext p ⟨⟨h⟩⟩; exact dif_pos ⟨h, rfl⟩)
  invFun ψ := (GraphOn.freeHomEquiv _ C).symm fun p => ↾fun e => ψ.right p e.1
  left_inv Φ := (Equiv.symm_apply_eq _).2 (by ext p e; exact dif_neg e.2)
  right_inv ψ := by
    ext p e
    by_cases hb : ∃ h : p.1 = p.2, P.hom p ⟨⟨h⟩⟩ = e
    · obtain ⟨h, rfl⟩ := hb
      exact (dif_pos ⟨h, rfl⟩).trans (congrArg (fun f => f ⟨⟨h⟩⟩) (congrFun (Under.w ψ) p)).symm
    · exact (dif_neg hb).trans (Category.id_comp _)

noncomputable def free : PointedGraphOn S ⥤ CategoryOn.{u} S :=
  Adjunction.leftAdjointOfEquiv (G := forget) freeHomEquiv fun P C C' g h => by
    classical
    ext ⟨s, t⟩ e
    show dite _ _ _ = g.map (dite _ _ _)
    split_ifs with hb
    · obtain ⟨h₀, _⟩ := hb
      change s = t at h₀
      subst h₀
      exact (g.map_id s).symm
    · rfl

noncomputable def freeAdjunction : free (S := S) ⊣ forget :=
  Adjunction.adjunctionOfEquivLeft _ _

abbrev FreeBarResolution (I : CategoryOn.{u} S) : Type _ := freeAdjunction.BarResolution I

end PointedGraphOn

end CategoryTheory
