import Canon.CobordismLurie.FunctorMaps
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Functors into targets with discrete levels

A coherent functor into a target with discrete levels is given by its values at vertices, which
form a strict natural transformation; when they lie in a levelwise injective part, composition
with the inclusion of the part is bijective on such functors.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie.DualPartRecWitnesses

variable {n : ℕ} {D G G' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- All levels of all values are discrete. -/
def HasDiscreteLevels (G : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : Prop :=
  ∀ d, ∃ S : Type, (Functor.uncurry.obj G).obj d = discrete.obj S

/-- Maps into a discrete level are determined at vertices. -/
theorem HasDiscreteLevels.hom_ext (hG : HasDiscreteLevels G) {X : SSet.{0}}
    {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {f g : X ⟶ (Functor.uncurry.obj G).obj d}
    (h : ∀ x, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  obtain ⟨S, hS⟩ := hG d
  generalize (Functor.uncurry.obj G).obj d = Z at f g h hS
  subst hS
  exact discrete_hom_ext h

/-- A map from a product with a connected factor into a discrete level is constant along it. -/
theorem HasDiscreteLevels.tensor_left_eq (hG : HasDiscreteLevels G) {C K : SSet.{0}}
    [C.IsPreconnected] {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    (Φ : C ⊗ K ⟶ (Functor.uncurry.obj G).obj d) (c : C _⦋0⦌) :
    Φ = snd C K ≫ lift (SSet.const c) (𝟙 K) ≫ Φ := by
  obtain ⟨S, hS⟩ := hG d
  generalize (Functor.uncurry.obj G).obj d = Z at Φ hS
  subst hS
  exact discrete_tensor_left_eq Φ c

/-- A discrete level has only constant paths. -/
theorem HasDiscreteLevels.hasConstantPaths (hG : HasDiscreteLevels G)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((Functor.uncurry.obj G).obj d) := by
  obtain ⟨S, hS⟩ := hG d
  rw [hS]
  exact hasConstantPaths_discrete S

/-- A constant map takes its value at a vertex. -/
theorem const_app₀ {X Y : SSet.{0}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const (X := X) y).app (op ⦋0⦌) x = y := by
  change Y.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The source diagram of a functor out of `D`. -/
abbrev Src (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.uncurry.obj D ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))

/-- Coherent families from `D` at the zero cell to `G`. -/
abbrev CFam (D G : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (K : SSet.{0}) :=
  CoherentFamily (Src D) (Functor.uncurry.obj G) K

/-- A vertex of a member of a family takes the value of the family at the end of its chain. -/
theorem app_eq_evalAt (hG : HasDiscreteLevels G) {K : SSet.{0}} {φ : CFam D G K}
    (hφ : φ.IsCoherent) (k : ℕ)
    (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) k)
    (x : (Src D).obj σ.left _⦋0⦌) (t : Δ[k] _⦋0⦌) (v : K _⦋0⦌) :
    (φ k σ).app (op ⦋0⦌) (x, t, v) =
      (φ.evalAt σ.right (((Src D).map σ.hom).app _ x)).app (op ⦋0⦌) v := by
  have e : lift (SSet.const x) (𝟙 (Δ[k] ⊗ K)) ≫ φ k σ =
      snd Δ[k] K ≫ φ.evalAt σ.right (((Src D).map σ.hom).app _ x) := by
    refine (hG.tensor_left_eq _ ((SSet.stdSimplex.map
      (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k))).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))).trans ?_
    exact congrArg (fun s => snd Δ[k] K ≫ s) (hφ.lift_const_last σ x)
  refine Eq.trans ?_ (congrArg (fun g => g.app (op ⦋0⦌) (t, v)) e)
  refine congrArg (fun w => (φ k σ).app (op ⦋0⦌) (w, t, v)) ?_
  exact (const_app₀ (X := Δ[k] ⊗ K) (Y := (Src D).obj σ.left) x (t, v)).symm

/-- The cell of the zero multi-index over `d`. -/
def pt (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ((CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)).obj d) _⦋0⦌ :=
  ULift.up (Quot.mk _ (toZero d.2.unop))

/-- That cell is the only one. -/
theorem pt_eq (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (q : ((CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)).obj d) _⦋0⦌) : q = pt d := by
  obtain ⟨q⟩ := q
  induction q using Quot.ind with | _ f
  exact congrArg (fun g => ULift.up (Quot.mk _ g)) (funext fun _ => Subsingleton.elim _ _)

/-- The values of a family are strictly natural. -/
theorem val_map (hG : HasDiscreteLevels G) {K : SSet.{0}} {φ : CFam D G K}
    (hφ : φ.IsCoherent) (v : K _⦋0⦌)
    {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    (y : ((Functor.uncurry.obj D).obj d) _⦋0⦌) :
    (φ.evalAt d' (((Functor.uncurry.obj D).map g).app _ y, pt d')).app (op ⦋0⦌) v =
      ((Functor.uncurry.obj G).map g).app (op ⦋0⦌)
        ((φ.evalAt d (y, pt d)).app (op ⦋0⦌) v) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) v)
    (hφ.evalAt_map g (hG.hasConstantPaths d') ((y, pt d) : (Src D).obj d _⦋0⦌))
  refine Eq.trans ?_ h
  refine congrArg (fun z => (φ.evalAt d' z).app (op ⦋0⦌) v) (Prod.ext rfl ?_)
  exact (pt_eq d' _).symm

/-- The values at a parameter, as a map of levels. -/
noncomputable def strictValue {K : SSet.{0}} (φ : CFam D G K) (v : K _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.obj D).obj d ⟶ (Functor.uncurry.obj G).obj d :=
  lift (lift (𝟙 _) (SSet.const (pt d)))
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (SSet.const v)) ≫
    φ 0 (ComposableArrows.mk₀ d)

/-- Its value at a vertex is the value of the family. -/
theorem strictValue_app {K : SSet.{0}} (φ : CFam D G K) (v : K _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (y : ((Functor.uncurry.obj D).obj d) _⦋0⦌) :
    (strictValue φ v d).app (op ⦋0⦌) y = (φ.evalAt d (y, pt d)).app (op ⦋0⦌) v := by
  simp only [strictValue, CoherentFamily.evalAt]
  refine congrArg (fun w => (φ 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) w) ?_
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change y = ((SSet.const (X := K) (Y := (Src D).obj d) (y, pt d)).app (op ⦋0⦌) v).1
    exact (congrArg Prod.fst (const_app₀ (X := K) (Y := (Src D).obj d) (y, pt d) v)).symm
  · change (SSet.const (X := (Functor.uncurry.obj D).obj d) (pt d)).app (op ⦋0⦌) y =
      ((SSet.const (X := K) (Y := (Src D).obj d) (y, pt d)).app (op ⦋0⦌) v).2
    exact (const_app₀ _ _).trans
      (congrArg Prod.snd (const_app₀ (X := K) (Y := (Src D).obj d) (y, pt d) v)).symm
  · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  · exact const_app₀ v y

/-- The values at a parameter form a strict natural transformation. -/
noncomputable def strictPart (hG : HasDiscreteLevels G) {K : SSet.{0}} {φ : CFam D G K}
    (hφ : φ.IsCoherent) (v : K _⦋0⦌) :
    Functor.uncurry.obj D ⟶ Functor.uncurry.obj G where
  app d := strictValue φ v d
  naturality d d' g := hG.hom_ext fun y => by
    change (strictValue φ v d').app (op ⦋0⦌)
      (((Functor.uncurry.obj D).map g).app (op ⦋0⦌) y) =
      ((Functor.uncurry.obj G).map g).app (op ⦋0⦌) ((strictValue φ v d).app (op ⦋0⦌) y)
    rw [strictValue_app, strictValue_app]
    exact val_map hG hφ v g y

/-- When the values of all functors lie in a levelwise injective part, composition with its
inclusion is an isomorphism of spaces of functors. -/
theorem isIso_postcomp_of_values (hG : HasDiscreteLevels G) (i : G' ⟶ G)
    (hi : ∀ d, Mono ((Functor.uncurry.map i).app d))
    (r : ∀ d, (Functor.uncurry.obj G).obj d ⟶ (Functor.uncurry.obj G').obj d)
    (hr : ∀ (K : SSet.{0}) (φ : CFam D G K), φ.IsCoherent → ∀ (v : K _⦋0⦌) d
      (y : ((Functor.uncurry.obj D).obj d) _⦋0⦌),
        (r d ≫ (Functor.uncurry.map i).app d).app (op ⦋0⦌)
            ((φ.evalAt d (y, pt d)).app (op ⦋0⦌) v) =
          (φ.evalAt d (y, pt d)).app (op ⦋0⦌) v) :
    IsIso ((funPostcomp D i).app (op (zeroIndex n))) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun Δ => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro a b e
    refine Subtype.ext (funext fun k => funext fun σ => ?_)
    have := hi σ.right
    exact (cancel_mono ((Functor.uncurry.map i).app σ.right)).1
      (congrFun (congrFun (congrArg Subtype.val e) k) σ)
  · intro b
    have hb : ∀ k σ, (b.1 k σ ≫ r σ.right) ≫ (Functor.uncurry.map i).app σ.right =
        b.1 k σ :=
      fun k σ => by
      refine hG.hom_ext fun z => ?_
      obtain ⟨x, t, v⟩ := z
      have hx : ((Src D).map σ.hom).app (op ⦋0⦌) x =
          ((((Src D).map σ.hom).app (op ⦋0⦌) x).1, pt σ.right) := Prod.ext rfl (pt_eq _ _)
      have e := (app_eq_evalAt hG b.2 k σ x t v).trans
        (congrArg (fun p => (b.1.evalAt σ.right p).app (op ⦋0⦌) v) hx)
      show (r σ.right ≫ (Functor.uncurry.map i).app σ.right).app (op ⦋0⦌)
        ((b.1 k σ).app (op ⦋0⦌) (x, t, v)) = _
      rw [e]
      exact hr _ _ b.2 v σ.right _
    refine ⟨⟨fun k σ => b.1 k σ ≫ r σ.right, fun l k θ σ => ?_⟩,
      Subtype.ext (funext fun k => funext fun σ => hb k σ)⟩
    have := hi σ.right
    let U := Functor.uncurry.map i
    let τ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) l :=
      (nerve _).map θ.op σ
    let g : τ.right ⟶ σ.right :=
      σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l))))
    have e : ((b.1 l τ ≫ r τ.right) ≫ (Functor.uncurry.obj G').map g) ≫ U.app σ.right =
        b.1 l τ ≫ (Functor.uncurry.obj G).map g :=
      (Category.assoc _ _ _).trans ((congrArg ((b.1 l τ ≫ r τ.right) ≫ ·)
        (U.naturality g)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (Functor.uncurry.obj G).map g) (hb l τ))))
    apply (cancel_mono (U.app σ.right)).1
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((b.2 l k θ σ).trans
      ((congrArg (_ ≫ ·) (hb k σ)).symm.trans (Category.assoc _ _ _).symm)))

end CobordismLurie.DualPartRecWitnesses
