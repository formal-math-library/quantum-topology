import Canon.HigherCat.LoopGamma
import Canon.HigherCat.UnivalentTower
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.ExtensionHom
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# Spaces of arrows and truncations

A map from an (n+1)-uple simplicial space to a truncation induces maps on the spaces of arrows, to
the truncations of the spaces of arrows. They are levelwise weak equivalences when the map is one,
and natural.

## Main definitions

* `ComplementaryLemmas.truncationPt`, `ComplementaryLemmas.ofTruncationPt`: the objects of a truncation are those
  of the (n+1)-uple simplicial space itself.
* `ComplementaryLemmas.homSpaceToTruncation`: the induced map on spaces of arrows.

## Main results

* `ComplementaryLemmas.isWeakEquivalence_homSpaceToTruncation`
* `ComplementaryLemmas.homSpaceToTruncation_comp`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  NUpleSimplicialSpace

namespace ComplementaryLemmas

/-- Putting a simplex in front of a multi-index and `⦋0⦌` behind it can be done in either order. -/
theorem consFunctor_comp_appendZeroFunctor (n : ℕ) :
    consFunctor n ⋙ appendZeroFunctor (n + 1) 1 =
      (𝟭 SimplexCategory).prod (appendZeroFunctor n 1) ⋙ consFunctor (n + 1) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    refine (congrArg (consFunctor n ⋙ ·) (appendZeroFunctor_comp_eval_last (n + 1))).trans ?_
    refine Eq.trans ?_ (congrArg (CategoryTheory.Prod.snd SimplexCategory _ ⋙ ·)
      (appendZeroFunctor_comp_eval_last n)).symm
    rfl
  | cast j =>
    refine (congrArg (consFunctor n ⋙ ·) (appendZeroFunctor_comp_eval_castSucc (n + 1) j)).trans ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact (congrArg (CategoryTheory.Prod.snd SimplexCategory _ ⋙ ·)
        (appendZeroFunctor_comp_eval_castSucc n j)).symm

/-- The identification of the two orders. -/
def consAppend (n : ℕ) : (𝟭 SimplexCategory).prod (appendZeroFunctor n 1) ⋙ consFunctor (n + 1) ⟶
    consFunctor n ⋙ appendZeroFunctor (n + 1) 1 :=
  eqToHom (consFunctor_comp_appendZeroFunctor n).symm

instance (n : ℕ) : IsIso (consAppend n) := by
  unfold consAppend
  infer_instance

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {Z : NUpleSimplicialSpace.{u} (n + 1 + 1)}

/-- A map to a truncation, row by row. -/
def rowToTruncation (f : X ⟶ (truncation (n + 1) 1).obj Z) (a : SimplexCategory) :
    X.curry.obj (op a) ⟶ (truncation n 1).obj (Z.curry.obj (op a)) where
  app k := f.app (op ((consFunctor n).obj (a, k.unop))) ≫ Z.map ((consAppend n).app (a, k.unop)).op
  naturality k k' φ := by
    have h1 := f.naturality ((consFunctor n).map ((𝟙 a, φ.unop) : ((a, k'.unop) :
      SimplexCategory × (Fin n → SimplexCategory)) ⟶ (a, k.unop))).op
    have h2 := (consAppend n).naturality ((𝟙 a, φ.unop) : ((a, k'.unop) :
      SimplexCategory × (Fin n → SimplexCategory)) ⟶ (a, k.unop))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
    exact congrArg Quiver.Hom.op h2.symm

theorem rowToTruncation_naturality (f : X ⟶ (truncation (n + 1) 1).obj Z) {a b : SimplexCategory}
    (φ : a ⟶ b) : X.curry.map φ.op ≫ rowToTruncation f a =
      rowToTruncation f b ≫ (truncation n 1).map (Z.curry.map φ.op) := by
  ext k : 2
  have h1 := f.naturality ((consFunctor n).map ((φ, 𝟙 k.unop) : ((a, k.unop) :
    SimplexCategory × (Fin n → SimplexCategory)) ⟶ (b, k.unop))).op
  have h2 := (consAppend n).naturality ((φ, 𝟙 k.unop) : ((a, k.unop) :
    SimplexCategory × (Fin n → SimplexCategory)) ⟶ (b, k.unop))
  have h3 : ((𝟭 SimplexCategory).prod (appendZeroFunctor n 1)).map ((φ, 𝟙 k.unop) : ((a, k.unop) :
      SimplexCategory × (Fin n → SimplexCategory)) ⟶ (b, k.unop)) =
      ((φ, 𝟙 _) : ((a, (appendZeroFunctor n 1).obj k.unop) : SimplexCategory × _) ⟶ (b, _)) :=
    congrArg (Prod.mk φ) ((appendZeroFunctor n 1).map_id _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (Z.map_comp _ _).symm.trans ((congrArg Z.map ?_).trans (Z.map_comp _ _))
  refine congrArg Quiver.Hom.op (h2.symm.trans ?_)
  exact congrArg (fun t => (consFunctor (n + 1)).map t ≫ _) h3

/-- An object of `Z`, as an object of the truncation of `Z`. -/
abbrev truncationPt {m : ℕ} {Z : NUpleSimplicialSpace.{u} (m + 1)} (x : Z.Obj) :
    ((truncation m 1).obj Z).Obj :=
  (Z.map (toZero ((appendZeroFunctor m 1).obj (zeroIndex m))).op).app (op ⦋0⦌) x

theorem objPoint_comp_rowToTruncation (f : X ⟶ (truncation (n + 1) 1).obj Z) {x : X.Obj}
    {x' : Z.Obj} (hx : objMap f x = truncationPt x') :
    X.objPoint x ≫ rowToTruncation f ⦋0⦌ =
      Functor.whiskerLeft (appendZeroFunctor n 1).op (Z.objPoint x') := by
  ext k : 2
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  have h1 := congrArg (fun t => t.app (op ⦋0⦌) x)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op)
  refine (congrArg ((Z.map ((consAppend n).app (⦋0⦌, k.unop)).op).app (op ⦋0⦌)) (h1.trans
    (congrArg (((appendZeroFunctor (n + 1) 1).op ⋙ Z).map
      (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op |>.app (op ⦋0⦌)) hx))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (Z.map (Quiver.Hom.op t)).app (op ⦋0⦌) x')
    (hom_zeroIndex_ext ((consAppend n).app (⦋0⦌, k.unop) ≫ (appendZeroFunctor (n + 1) 1).map
      (toZero ((consFunctor n).obj (⦋0⦌, k.unop))) ≫ toZero _) (toZero _)))
  rw [op_comp, op_comp, Z.map_comp, Z.map_comp]
  rfl

theorem whiskerLeft_lift {K K' : Type*} [Category K] [Category K'] (G : K' ⥤ K)
    {F A B : K ⥤ SSet.{u}} (a : F ⟶ A) (b : F ⟶ B) :
    Functor.whiskerLeft G (lift a b) =
      lift (Functor.whiskerLeft G a) (Functor.whiskerLeft G b) :=
  NatTrans.ext (funext fun k => lift_app_comp G a b k)

/-- A map to a truncation, on pairs of objects of a row. -/
noncomputable def pairToTruncation (f : X ⟶ (truncation (n + 1) 1).obj Z) :
    X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌) ⟶
      (appendZeroFunctor n 1).op ⋙ (Z.curry.obj (op ⦋0⦌) ⊗ Z.curry.obj (op ⦋0⦌)) :=
  rowToTruncation f ⦋0⦌ ⊗ₘ rowToTruncation f ⦋0⦌

/-- The source and the target of an arrow of `X`, level by level. -/
noncomputable abbrev ends {m : ℕ} (X : NUpleSimplicialSpace.{u} (m + 1)) :
    X.curry.obj (op ⦋1⦌) ⟶ X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌) :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- A map to a truncation respects sources and targets. -/
theorem ends_comp_pairToTruncation (f : X ⟶ (truncation (n + 1) 1).obj Z) :
    ends X ≫ pairToTruncation f =
      rowToTruncation f ⦋1⦌ ≫ Functor.whiskerLeft (appendZeroFunctor n 1).op (ends Z) := by
  refine Eq.trans ?_ (congrArg (rowToTruncation f ⦋1⦌ ≫ ·) (whiskerLeft_lift _ _ _)).symm
  refine (lift_map _ _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
  exact congrArg₂ lift (rowToTruncation_naturality f _) (rowToTruncation_naturality f _)

/-- A map to a truncation respects the degenerate images of two objects. -/
theorem lift_objPoint_comp_pairToTruncation (f : X ⟶ (truncation (n + 1) 1).obj Z) {x y : X.Obj}
    {x' y' : Z.Obj} (hx : objMap f x = truncationPt x') (hy : objMap f y = truncationPt y') :
    lift (X.objPoint x) (X.objPoint y) ≫ pairToTruncation f =
      Functor.whiskerLeft (appendZeroFunctor n 1).op (lift (Z.objPoint x') (Z.objPoint y')) := by
  refine (lift_map _ _ _ _).trans (Eq.trans ?_
    (whiskerLeft_lift (appendZeroFunctor n 1).op (Z.objPoint x') (Z.objPoint y')).symm)
  exact congrArg₂ lift (objPoint_comp_rowToTruncation f hx) (objPoint_comp_rowToTruncation f hy)

/-- The map induced on the spaces of arrows by a map to a truncation. -/
noncomputable def homSpaceToTruncation (f : X ⟶ (truncation (n + 1) 1).obj Z) {x y : X.Obj}
    {x' y' : Z.Obj} (hx : objMap f x = truncationPt x') (hy : objMap f y = truncationPt y') :
    X.homSpace x y ⟶ (truncation n 1).obj (Z.homSpace x' y') :=
  hoPullbackFunctor.map (F' := (appendZeroFunctor n 1).op ⋙ Z.curry.obj (op ⦋1⦌))
    (G' := (appendZeroFunctor n 1).op ⋙ (Functor.const _).obj Δ[0])
    (f' := Functor.whiskerLeft (appendZeroFunctor n 1).op (ends Z))
    (g' := Functor.whiskerLeft (appendZeroFunctor n 1).op (lift (Z.objPoint x') (Z.objPoint y')))
    (rowToTruncation f ⦋1⦌) (𝟙 _) (pairToTruncation f) (ends_comp_pairToTruncation f)
    (by
      refine Eq.trans ?_ (Category.id_comp _).symm
      exact lift_objPoint_comp_pairToTruncation f hx hy)

theorem isWeakEquivalence_rowToTruncation {f : X ⟶ (truncation (n + 1) 1).obj Z}
    (hf : ∀ k, IsWeakEquivalence (f.app (op k))) (a : SimplexCategory)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((rowToTruncation f a).app k) := by
  have : IsIso ((consAppend n).app (a, k.unop)) := inferInstance
  have : IsIso ((consAppend n).app (a, k.unop)).op := inferInstance
  exact (hf _).comp (@isWeakEquivalence_of_isIso _ _ _
    (CategoryTheory.Functor.map_isIso Z ((consAppend n).app (a, k.unop)).op))

/-- A levelwise weak equivalence to a truncation induces levelwise weak equivalences of the spaces
of arrows. -/
theorem isWeakEquivalence_homSpaceToTruncation {f : X ⟶ (truncation (n + 1) 1).obj Z}
    (hf : ∀ k, IsWeakEquivalence (f.app (op k))) (kX : ∀ k, SSet.KanComplex (X.obj k))
    (kZ : ∀ k, SSet.KanComplex (Z.obj k)) {x y : X.Obj} {x' y' : Z.Obj}
    (hx : objMap f x = truncationPt x') (hy : objMap f y = truncationPt y')
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceToTruncation f hx hy).app k) := by
  have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌)).obj k) := kX _
  have : SSet.KanComplex ((X.curry.obj (op ⦋1⦌)).obj k) := kX _
  have : SSet.KanComplex (((truncation n 1).obj (Z.curry.obj (op ⦋0⦌))).obj k) := kZ _
  have : SSet.KanComplex (((truncation n 1).obj (Z.curry.obj (op ⦋1⦌))).obj k) := kZ _
  have : SSet.KanComplex (((appendZeroFunctor n 1).op ⋙ Z.curry.obj (op ⦋1⦌)).obj k) := kZ _
  have hX₂ : SSet.KanComplex ((X.curry.obj (op ⦋0⦌)).obj k ⊗ (X.curry.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor ((X.curry.obj (op ⦋0⦌)).obj k) ((X.curry.obj (op ⦋0⦌)).obj k)
  have hZ₂ : SSet.KanComplex (((truncation n 1).obj (Z.curry.obj (op ⦋0⦌))).obj k ⊗
      ((truncation n 1).obj (Z.curry.obj (op ⦋0⦌))).obj k) :=
    kanComplex_tensor (((truncation n 1).obj (Z.curry.obj (op ⦋0⦌))).obj k)
      (((truncation n 1).obj (Z.curry.obj (op ⦋0⦌))).obj k)
  have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)).obj k) := hX₂
  have : SSet.KanComplex (((appendZeroFunctor n 1).op ⋙
      (Z.curry.obj (op ⦋0⦌) ⊗ Z.curry.obj (op ⦋0⦌))).obj k) := hZ₂
  have := kanComplex_stdSimplex_zero.{u}
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
    (Δ[0] : SSet.{u})).obj k) := this
  have : SSet.KanComplex (((appendZeroFunctor n 1).op ⋙
    (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})).obj k) := this
  have h0 := isWeakEquivalence_rowToTruncation hf ⦋0⦌ k
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_rowToTruncation hf ⦋1⦌ k) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex h0 h0)
    (NatTrans.congr_app (ends_comp_pairToTruncation f) k)
    (NatTrans.congr_app ((lift_objPoint_comp_pairToTruncation f hx hy).trans
      (Category.id_comp _).symm) k)

/-! ### Objects of a truncation -/

theorem appendZeroFunctor_obj_zeroIndex (m : ℕ) :
    (appendZeroFunctor m 1).obj (zeroIndex m) = zeroIndex (m + 1) := by
  funext j
  induction j using Fin.lastCases with
  | last => exact appendZeroFunctor_obj_last m _
  | cast j => exact appendZeroFunctor_obj_castSucc m _ j

/-- An object of the truncation of `Z`, as an object of `Z`. -/
def ofTruncationPt {m : ℕ} {Z : NUpleSimplicialSpace.{u} (m + 1)}
    (x : ((truncation m 1).obj Z).Obj) : Z.Obj :=
  (Z.map (eqToHom (appendZeroFunctor_obj_zeroIndex m).symm).op).app (op ⦋0⦌) x

theorem truncationPt_ofTruncationPt {m : ℕ} {Z : NUpleSimplicialSpace.{u} (m + 1)}
    (x : ((truncation m 1).obj Z).Obj) : truncationPt (ofTruncationPt x) = x := by
  have h : toZero ((appendZeroFunctor m 1).obj (zeroIndex m)) ≫
      eqToHom (appendZeroFunctor_obj_zeroIndex m).symm = 𝟙 _ := by
    rw [← cancel_mono (eqToHom (appendZeroFunctor_obj_zeroIndex m))]
    exact hom_zeroIndex_ext _ _
  have h2 := congrArg (fun t => (Z.map (Quiver.Hom.op t)).app (op ⦋0⦌) x) h
  rw [op_comp, Z.map_comp, op_id, Z.map_id] at h2
  exact h2


/-! ### Naturality -/

section Naturality

variable {X' : NUpleSimplicialSpace.{u} (n + 1)} {Z' : NUpleSimplicialSpace.{u} (n + 1 + 1)}
  {f : X ⟶ (truncation (n + 1) 1).obj Z} {f' : X' ⟶ (truncation (n + 1) 1).obj Z'}
  {φ : X ⟶ X'} {ψ : Z ⟶ Z'}

theorem rowToTruncation_comp_curryMap (h : f ≫ (truncation (n + 1) 1).map ψ = φ ≫ f')
    (a : SimplexCategory) : rowToTruncation f a ≫ (truncation n 1).map ((curryMap ψ).app (op a)) =
      (curryMap φ).app (op a) ≫ rowToTruncation f' a := by
  ext k : 2
  have h1 := NatTrans.congr_app h (op ((consFunctor n).obj (a, k.unop)))
  have h2 := ψ.naturality ((consAppend n).app (a, k.unop)).op
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  exact Category.assoc _ _ _

/-- Two ways to compose maps of homotopy fibre products agree if they do on the three corners. -/
theorem hoPullback_map_comp_eq {A B C A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : SSet.{u}} {f : A ⟶ C}
    {g : B ⟶ C} {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂} {f₃ : A₃ ⟶ C₃}
    {g₃ : B₃ ⟶ C₃} {α : A ⟶ A₁} {β : B ⟶ B₁} {γ : C ⟶ C₁} {α' : A₁ ⟶ A₃} {β' : B₁ ⟶ B₃}
    {γ' : C₁ ⟶ C₃} {δ : A ⟶ A₂} {ε : B ⟶ B₂} {ζ : C ⟶ C₂} {δ' : A₂ ⟶ A₃} {ε' : B₂ ⟶ B₃}
    {ζ' : C₂ ⟶ C₃} (h₁ : f ≫ γ = α ≫ f₁) (h₂ : g ≫ γ = β ≫ g₁) (h₃ : f₁ ≫ γ' = α' ≫ f₃)
    (h₄ : g₁ ≫ γ' = β' ≫ g₃) (h₅ : f ≫ ζ = δ ≫ f₂) (h₆ : g ≫ ζ = ε ≫ g₂)
    (h₇ : f₂ ≫ ζ' = δ' ≫ f₃) (h₈ : g₂ ≫ ζ' = ε' ≫ g₃) (hα : α ≫ α' = δ ≫ δ')
    (hβ : β ≫ β' = ε ≫ ε') (hγ : γ ≫ γ' = ζ ≫ ζ') :
    hoPullback.map α β γ h₁ h₂ ≫ hoPullback.map α' β' γ' h₃ h₄ =
      hoPullback.map δ ε ζ h₅ h₆ ≫ hoPullback.map δ' ε' ζ' h₇ h₈ := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  congr 1

theorem pairToTruncation_comp (h : f ≫ (truncation (n + 1) 1).map ψ = φ ≫ f') :
    pairToTruncation f ≫ Functor.whiskerLeft (appendZeroFunctor n 1).op
        ((curryMap ψ).app (op ⦋0⦌) ⊗ₘ (curryMap ψ).app (op ⦋0⦌)) =
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) ≫ pairToTruncation f' := by
  have h0 := rowToTruncation_comp_curryMap h ⦋0⦌
  refine (MonoidalCategory.tensorHom_comp_tensorHom (rowToTruncation f ⦋0⦌) (rowToTruncation f ⦋0⦌)
    ((truncation n 1).map ((curryMap ψ).app (op ⦋0⦌)))
    ((truncation n 1).map ((curryMap ψ).app (op ⦋0⦌)))).trans (Eq.trans ?_
    (MonoidalCategory.tensorHom_comp_tensorHom ((curryMap φ).app (op ⦋0⦌))
      ((curryMap φ).app (op ⦋0⦌)) (rowToTruncation f' ⦋0⦌) (rowToTruncation f' ⦋0⦌)).symm)
  exact congrArg₂ MonoidalCategory.tensorHom h0 h0

theorem ends_comp_curryMap {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 1)} (ψ : Y ⟶ Y') :
    ends Y ≫ ((curryMap ψ).app (op ⦋0⦌) ⊗ₘ (curryMap ψ).app (op ⦋0⦌)) =
      (curryMap ψ).app (op ⦋1⦌) ≫ ends Y' := by
  ext : 1 <;> simp

theorem lift_objPoint_comp_curryMap {m : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (m + 1)} (ψ : Y ⟶ Y')
    {z w : Y.Obj} {z' w' : Y'.Obj} (hz : objMap ψ z = z') (hw : objMap ψ w = w') :
    lift (Y.objPoint z) (Y.objPoint w) ≫
        ((curryMap ψ).app (op ⦋0⦌) ⊗ₘ (curryMap ψ).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (Y'.objPoint z') (Y'.objPoint w') := by
  subst hz hw
  ext : 1 <;> simp [objPoint_comp_curryMap]

/-- The maps induced on spaces of arrows by maps to truncations are natural. -/
theorem homSpaceToTruncation_comp (h : f ≫ (truncation (n + 1) 1).map ψ = φ ≫ f')
    {x y : X.Obj} {z w : Z.Obj} {x' y' : X'.Obj} {z' w' : Z'.Obj}
    (hx : objMap f x = truncationPt z) (hy : objMap f y = truncationPt w)
    (hφx : objMap φ x = x') (hφy : objMap φ y = y') (hψz : objMap ψ z = z')
    (hψw : objMap ψ w = w') (hx' : objMap f' x' = truncationPt z')
    (hy' : objMap f' y' = truncationPt w') :
    homSpaceToTruncation f hx hy ≫ (truncation n 1).map (homSpaceMapOfEq ψ hψz hψw) =
      homSpaceMapOfEq φ hφx hφy ≫ homSpaceToTruncation f' hx' hy' := by
  ext k : 2
  exact hoPullback_map_comp_eq (NatTrans.congr_app (ends_comp_pairToTruncation f) k)
    (NatTrans.congr_app ((lift_objPoint_comp_pairToTruncation f hx hy).trans
      (Category.id_comp _).symm) k)
    (NatTrans.congr_app (ends_comp_curryMap ψ) ((appendZeroFunctor n 1).op.obj k))
    (NatTrans.congr_app (lift_objPoint_comp_curryMap ψ hψz hψw)
      ((appendZeroFunctor n 1).op.obj k))
    (NatTrans.congr_app (ends_comp_curryMap φ) k)
    (NatTrans.congr_app (lift_objPoint_comp_curryMap φ hφx hφy) k)
    (NatTrans.congr_app (ends_comp_pairToTruncation f') k)
    (NatTrans.congr_app ((lift_objPoint_comp_pairToTruncation f' hx' hy').trans
      (Category.id_comp _).symm) k)
    (NatTrans.congr_app (rowToTruncation_comp_curryMap h ⦋1⦌) k) rfl
    (NatTrans.congr_app (pairToTruncation_comp h) k)

end Naturality

end ComplementaryLemmas
