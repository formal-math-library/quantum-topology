import Canon.CobordismLurie.DualPartRec
import Canon.CobordismLurie.DualPartRec.Witnesses.DiscreteTargets
import Canon.CobordismLurie.RecursiveAdjoints.Sanity
import Canon.HigherCat.FullyDualizableCategory.Sanity

/-!
# The part with duals of an ordered group

A partially ordered abelian group, as a symmetric monoidal 2-category with identity 2-morphisms,
has as its part with duals the group with equalities only: a functor from a category with duals
sends a 1-morphism, which has an adjoint, to an inequality that also holds backwards.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace CobordismLurie.DualPartRecWitnesses

variable {M : Type} [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- The levels of an ordered monoid with identity 2-morphisms are discrete. -/
theorem hasDiscreteLevels_orderedGammaExt : HasDiscreteLevels (orderedGammaExt M) :=
  fun d => ⟨Fin ((d.2.unop 0).len + 1) →o MonoidChain M d.1, rfl⟩

/-- The identity, from the monoid with equalities only. -/
def forgetOrder (M : Type) [CommMonoid M] : DiscreteOrder M →* M where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of the monoid with equalities only. -/
def discreteIncl (M : Type) [CommMonoid M] [PartialOrder M] [MulLeftMono M] :
    orderedGammaExt (DiscreteOrder M) ⟶ orderedGammaExt M :=
  Functor.whiskerRight (orderedGamma.map (forgetOrder M) fun _ _ h => le_of_eq (congrArg _ h))
    ((Functor.whiskeringLeft _ _ _).obj (initFunctor 1).op)

/-- The multi-index of a 1-morphism. -/
abbrev arrowIndex : (Fin 2 → SimplexCategory)ᵒᵖ :=
  op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A functor from a category with duals sends a 1-morphism to an inequality that also holds
backwards. -/
theorem le_of_arrow {hD : IsSymmetricMonoidalComplete D} (hd : HasDualsRec D hD)
    (T : D ⟶ orderedGammaExt M) (e : ((D.obj (1 : ℕ)).obj arrowIndex) _⦋0⦌) :
    (show Fin 2 →o MonoidChain M 1 from
        ((T.app (1 : ℕ)).app arrowIndex).app (op ⦋0⦌) e) 1 ≤
      (show Fin 2 →o MonoidChain M 1 from
        ((T.app (1 : ℕ)).app arrowIndex).app (op ⦋0⦌) e) 0 := by
  let X := D.obj (1 : ℕ)
  let θ : Fin 2 → (zeroIndex 2 ⟶ unop arrowIndex) := fun v =>
    Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) fun _ => SimplexCategory.const ⦋0⦌ _ 0
  let a : X.Obj := (X.map (θ 0).op).app (op ⦋0⦌) e
  let b : X.Obj := (X.map (θ 1).op).app (op ⦋0⦌) e
  have hθ : ∀ v : Fin 2, toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) ≫ θ v =
      (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (zeroIndex 1)) :
        ((⦋0⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 1)) := fun v => by
    funext j
    induction j using Fin.cases with
    | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  have hz : ∀ v : Fin 2, X.objZero ((X.map (θ v).op).app (op ⦋0⦌) e) =
      (X.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (zeroIndex 1)) :
        ((⦋0⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex 1))).op).app
          (op ⦋0⦌) e :=
    fun v => by
      rw [← hθ v, op_comp, Functor.map_comp]
      rfl
  let f : (X.homSpace a b).Obj := mapSpace.point X.zeroSlice e (hz 0).symm (hz 1).symm
  obtain ⟨⟨g, -⟩, -⟩ := hd.2 1 Nat.one_pos (by decide)
    (⟨a⟩ : HomotopyBicategory X _) ⟨b⟩ (HomotopyBicategory.homMk f)
  have hle := le_of_homSpace_extension_orderSpace (P := MonoidChain M 1)
    (objMap (homSpaceMap (T.app (1 : ℕ)) b a) (HomotopyBicategory.Hom.arrow g))
  have hab : ∀ v : Fin 2, objMap (T.app (1 : ℕ)) ((X.map (θ v).op).app (op ⦋0⦌) e) =
      (((orderedGammaExt M).obj (1 : ℕ)).map (θ v).op).app (op ⦋0⦌)
        (((T.app (1 : ℕ)).app arrowIndex).app (op ⦋0⦌) e) := fun v =>
    congrArg (fun t => t.app (op ⦋0⦌) e) ((T.app (1 : ℕ)).naturality (θ v).op)
  rw [hab 0, hab 1] at hle
  exact hle

variable {hD : IsSymmetricMonoidalComplete D} (hd : HasDualsRec D hD)

include hd in
/-- The values of a functor from a category with duals are constant chains. -/
theorem val_const {K : SSet.{0}} {φ : CFam D (orderedGammaExt M) K} (hφ : φ.IsCoherent)
    (v : K _⦋0⦌) (d : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ)
    (y : ((Functor.uncurry.obj D).obj d) _⦋0⦌) (l : Fin ((d.2.unop 0).len + 1)) :
    (show Fin ((d.2.unop 0).len + 1) →o MonoidChain M d.1 from
        (φ.evalAt d (y, pt d)).app (op ⦋0⦌) v) l =
      (show Fin ((d.2.unop 0).len + 1) →o MonoidChain M d.1 from
        (φ.evalAt d (y, pt d)).app (op ⦋0⦌) v) 0 := by
  obtain ⟨m, k⟩ := d
  let c : Fin ((k.unop 0).len + 1) →o MonoidChain M m :=
    (φ.evalAt (m, k) (y, pt _)).app (op ⦋0⦌) v
  refine le_antisymm (α := Fin ((show ℕ from m) + 1) → Fin ((show ℕ from m) + 1) → M) ?_
    (c.monotone (Fin.zero_le l))
    |> Subtype.ext
  refine MonoidChain.le_of_steps_le (M := M) fun β => ?_
  let θ : unop arrowIndex ⟶ k.unop :=
    Fin.cases (SimplexCategory.mkOfLe 0 l (Fin.zero_le l)) fun j =>
      SimplexCategory.const ⦋0⦌ (k.unop j.succ) 0
  let γ : @Quiver.Hom (SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) _ (m, k)
      ((1 : ℕ), arrowIndex) :=
    ((SegalGamma.segalMorphism m β : @Quiver.Hom SegalGamma _ m (1 : ℕ)), θ.op)
  let T : D ⟶ orderedGammaExt M := Functor.fullyFaithfulUncurry.preimage
    (strictPart hasDiscreteLevels_orderedGammaExt hφ v)
  have h := le_of_arrow hd T (((Functor.uncurry.obj D).map γ).app (op ⦋0⦌) y)
  have hT := (strictValue_app φ v ((1 : ℕ), arrowIndex)
    (((Functor.uncurry.obj D).map γ).app (op ⦋0⦌) y)).trans
    (val_map hasDiscreteLevels_orderedGammaExt hφ v γ y)
  have h0 := congrArg (fun w : Fin 2 →o MonoidChain M 1 => w 0) hT
  have h1 := congrArg (fun w : Fin 2 →o MonoidChain M 1 => w 1) hT
  have h' := (h1.symm.le.trans (h.trans h0.le)) 0 1
  exact (MonoidChain.push_segalMorphism β (c l)).symm.le.trans
    (h'.trans (MonoidChain.push_segalMorphism β (c 0)).le)

/-- A chain as a chain for equalities only. -/
def toDiscreteChain {m : ℕ} (c : MonoidChain M m) : MonoidChain (DiscreteOrder M) m :=
  ⟨c.1, c.2⟩

/-- The inclusion is injective in every level. -/
theorem mono_discreteIncl (d : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ) :
    Mono ((Functor.uncurry.map (discreteIncl M)).app d) :=
  ⟨fun _ _ h => discrete_hom_ext (S := Fin ((d.2.unop 0).len + 1) →o
      MonoidChain (DiscreteOrder M) d.1) fun x => OrderHom.ext _ _ (funext fun l => by
    have e := congrArg (fun w : Fin ((d.2.unop 0).len + 1) →o MonoidChain M d.1 => (w l).1)
      (congrArg (fun a => a.app (op ⦋0⦌) x) h)
    exact Subtype.ext e)⟩

include hd in
/-- Functors from a category with duals into the ordered monoid factor uniquely through the
equalities. -/
theorem isIso_postcomp_discreteIncl :
    IsIso ((funPostcomp D (discreteIncl M)).app (op (zeroIndex 2))) :=
  isIso_postcomp_of_values hasDiscreteLevels_orderedGammaExt _ mono_discreteIncl
    (fun d => discrete.map (↾fun (c : Fin ((d.2.unop 0).len + 1) →o MonoidChain M d.1) =>
      OrderHom.const _ (toDiscreteChain (c 0))))
    fun _ _ hφ v d y => OrderHom.ext _ _ (funext fun l => Subtype.ext (by
      exact congrArg Subtype.val (val_const hd hφ v d y l).symm))

/-- The group with equalities only is the part with duals of a partially ordered abelian group. -/
theorem isDualPartRec_discreteIncl (hgrp : ∀ x : M, IsUnit x) :
    IsDualPartRec (discreteIncl M) := by
  refine ⟨⟨_, hasDualsRec_orderedGammaExt_of_eq (M := DiscreteOrder M) (fun _ _ h => h) hgrp⟩,
    fun D hD hd => ?_⟩
  have := isIso_postcomp_discreteIncl (M := M) hd
  exact isWeakEquivalence_of_isIso _

end CobordismLurie.DualPartRecWitnesses
