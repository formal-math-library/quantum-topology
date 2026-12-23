import Canon.HigherCat.UnderlyingGroupoid
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# The universal property of the underlying `∞`-groupoid

The space of objects `X.core` of an n-uple simplicial space `X` is characterised, up to
equivalence, by the property that a functor from an `∞`-groupoid to `X` factors through it. This
file proves that property on the level of spaces of functors: for an essentially constant `A`,
composition with the inclusion of the constant diagram at `X.core` is a weak homotopy equivalence
between the spaces of homotopy coherent natural transformations out of `A`.

For a constant diagram at a simplicial set `A` and an index category with an initial object `c`,
a coherent transformation `φ` into `G` is determined up to homotopy by its component
`A ⟶ G(c)`: the homotopy puts the arrow `c ⟶ d₀` in front of a chain `d₀ ⟶ ⋯ ⟶ dₙ`.

## Main results

* `Checks.HigherCatDuals.isWeakEquivalence_postcomp_coreInclusion_const`: the property for
  constant diagrams.
* `Checks.HigherCatDuals.isWeakEquivalence_postcomp_coreInclusion`: the property for essentially
  constant ones.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

universe u

namespace Checks.HigherCatDuals

/-! ### Coherent transformations out of a constant diagram -/

section ConstantSource

variable {D : Type} [SmallCategory D] {c : D} (hc : Limits.IsInitial c) {A : SSet.{u}}
  {G : D ⥤ SSet.{u}} {K L : SSet.{u}}

/-- The component at an object `c` of a family out of the constant diagram at `A`. -/
def constComponent (c : D) (φ : CoherentFamily ((Functor.const D).obj A) G K) :
    A ⊗ K ⟶ G.obj c :=
  (A ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
    φ 0 (ComposableArrows.mk₀ c)

/-- The strict family out of the constant diagram at `A` with a given component at the initial
object. -/
def constFamily (g : A ⊗ K ⟶ G.obj c) : CoherentFamily ((Functor.const D).obj A) G K :=
  fun n σ => (A ◁ snd Δ[n] K) ≫ g ≫ G.map (hc.to σ.right)

/-- The contraction of a family onto the strict family of its component at the initial object:
the arrow `c ⟶ d₀` is put in front of the chain `d₀ ⟶ ⋯ ⟶ dₙ`. -/
def constContract (φ : CoherentFamily ((Functor.const D).obj A) G K) (u : K ⟶ Δ[1]) :
    CoherentFamily ((Functor.const D).obj A) G K :=
  fun n σ => (A ◁ simplexConeLift n u) ≫ φ (n + 1) (σ.precomp (hc.to σ.left))

/-- The strict family of a component is coherent. -/
theorem constFamily_isCoherent (g : A ⊗ K ⟶ G.obj c) : (constFamily hc g).IsCoherent := by
  intro k n θ σ
  change 𝟙 A ▷ (Δ[k] ⊗ K) ≫ ((A ◁ snd Δ[k] K) ≫ g ≫ G.map (hc.to _)) ≫ G.map _ =
    A ◁ (SSet.stdSimplex.map θ ▷ K) ≫ (A ◁ snd Δ[n] K) ≫ g ≫ G.map (hc.to _)
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerRight_snd, Category.assoc, Category.assoc]
  exact congrArg (fun t => A ◁ snd Δ[k] K ≫ g ≫ t)
    ((G.map_comp _ _).symm.trans (congrArg G.map (hc.hom_ext _ _)))

/-- The strict family is natural in the parameter object. -/
theorem constFamily_comap (κ : L ⟶ K) (g : A ⊗ K ⟶ G.obj c) :
    (constFamily hc g).comap κ = constFamily hc (G := G) ((A ◁ κ) ≫ g) := by
  funext n σ
  change A ◁ (Δ[n] ◁ κ) ≫ (A ◁ snd Δ[n] K) ≫ g ≫ G.map _ =
    (A ◁ snd Δ[n] L) ≫ ((A ◁ κ) ≫ g) ≫ G.map _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd,
    MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]

/-- The component at an object is natural in the parameter object. -/
theorem constComponent_comap (κ : L ⟶ K) (φ : CoherentFamily ((Functor.const D).obj A) G K) :
    constComponent c (φ.comap κ) = (A ◁ κ) ≫ constComponent c φ := by
  change (A ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 L)) ≫
      A ◁ (Δ[0] ◁ κ) ≫ φ 0 (ComposableArrows.mk₀ c) =
    (A ◁ κ) ≫ (A ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
      φ 0 (ComposableArrows.mk₀ c)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]

/-- The contraction is natural in the parameter object. -/
theorem constContract_comap (κ : L ⟶ K) (φ : CoherentFamily ((Functor.const D).obj A) G K)
    (u : K ⟶ Δ[1]) :
    (constContract hc φ u).comap κ = constContract hc (φ.comap κ) (κ ≫ u) := by
  funext n σ
  change A ◁ (Δ[n] ◁ κ) ≫ (A ◁ simplexConeLift n u) ≫ φ (n + 1) _ =
    (A ◁ simplexConeLift n (κ ≫ u)) ≫ A ◁ (Δ[n + 1] ◁ κ) ≫ φ (n + 1) _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_simplexConeLift,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The contraction of a coherent family is coherent. -/
theorem constContract_isCoherent {φ : CoherentFamily ((Functor.const D).obj A) G K}
    (h : φ.IsCoherent) (u : K ⟶ Δ[1]) : (constContract hc φ u).IsCoherent := by
  intro k n θ σ
  have key := h.eq_of_eq (shiftHom θ) (σ.precomp (hc.to σ.left))
    (nerve_map_shiftHom_precomp θ σ (hc.to σ.left)) (𝟙 c)
    (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))
    (Category.comp_id (𝟙 c)).symm (Category.id_comp _).symm
  change 𝟙 A ▷ (Δ[k] ⊗ K) ≫ (A ◁ simplexConeLift k u ≫ φ (k + 1)
      (ComposableArrows.precomp (n := k) ((nerve D).map θ.op σ) (hc.to _))) ≫
        G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) =
    A ◁ (SSet.stdSimplex.map θ ▷ K) ≫ (A ◁ simplexConeLift n u) ≫
      φ (n + 1) (σ.precomp (hc.to σ.left))
  have e : hc.to σ.left ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) =
      hc.to ((nerve D).map θ.op σ).left := hc.hom_ext _ _
  change 𝟙 A ▷ (Δ[k + 1] ⊗ K) ≫ φ (k + 1) (ComposableArrows.precomp (n := k)
      ((nerve D).map θ.op σ) (hc.to σ.left ≫ σ.map _)) ≫
        G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) =
    A ◁ (SSet.stdSimplex.map (shiftHom θ) ▷ K) ≫ φ (n + 1) (σ.precomp (hc.to σ.left)) at key
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at key ⊢
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_simplexConeLift,
    MonoidalCategory.whiskerLeft_comp_assoc, ← key, Category.assoc]
  exact congrArg (fun t => A ◁ simplexConeLift k u ≫ φ (k + 1) (ComposableArrows.precomp (n := k)
    ((nerve D).map θ.op σ) t) ≫ G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))))
      e.symm

/-- At the end `0` of the interval, the contraction of a coherent family is the strict family of its
component at the initial object. -/
theorem constContract_const_zero {φ : CoherentFamily ((Functor.const D).obj A) G K}
    (h : φ.IsCoherent) :
    constContract hc φ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      constFamily hc (constComponent c φ) := by
  funext n σ
  have key := h.eq_of_eq (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) (σ.precomp (hc.to σ.left))
    (τ := ComposableArrows.mk₀ c) (ComposableArrows.ext₀ rfl) (𝟙 c) (hc.to σ.right)
    (Category.comp_id (𝟙 c)).symm (hc.hom_ext _ _)
  change 𝟙 A ▷ (Δ[0] ⊗ K) ≫ φ 0 (ComposableArrows.mk₀ c) ≫ G.map (hc.to σ.right) =
    A ◁ (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ▷ K) ≫
      φ (n + 1) (σ.precomp (hc.to σ.left)) at key
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at key
  change (A ◁ simplexConeLift n _) ≫ φ (n + 1) (σ.precomp (hc.to σ.left)) = (A ◁ snd Δ[n] K) ≫
    ((A ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
      φ 0 (ComposableArrows.mk₀ c)) ≫ G.map (hc.to σ.right)
  rw [simplexConeLift_const_zero, MonoidalCategory.whiskerLeft_comp_assoc, ← key, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, comp_lift, SSet.comp_const, Category.comp_id]
  rfl

/-- At the end `1` of the interval, the contraction of a coherent family is the family. -/
theorem constContract_const_one {φ : CoherentFamily ((Functor.const D).obj A) G K}
    (h : φ.IsCoherent) :
    constContract hc φ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = φ := by
  funext n σ
  have key := h.eq_of_eq (SimplexCategory.δ (0 : Fin (n + 2))) (σ.precomp (hc.to σ.left))
    (τ := σ) rfl (hc.to σ.left) (𝟙 _) (Category.comp_id _).symm
    ((Category.id_comp _).trans (σ.map_id _)).symm
  change 𝟙 A ▷ (Δ[n] ⊗ K) ≫ φ n σ ≫ G.map (𝟙 σ.right) =
    A ◁ (SSet.stdSimplex.map (SimplexCategory.δ 0) ▷ K) ≫
      φ (n + 1) (σ.precomp (hc.to σ.left)) at key
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, G.map_id, Category.comp_id] at key
  change (A ◁ simplexConeLift n _) ≫ φ (n + 1) (σ.precomp (hc.to σ.left)) = φ n σ
  rw [simplexConeLift_const_one, key]

/-- The contraction of coherent transformations out of a constant diagram, as a map from the
cylinder. -/
def coherentNatConstContraction (A : SSet.{u}) (G : D ⥤ SSet.{u}) :
    coherentNat ((Functor.const D).obj A) G ⊗ Δ[1] ⟶ coherentNat ((Functor.const D).obj A) G where
  app Δ := ↾fun x => ⟨constContract hc x.1.1 (SSet.yonedaEquiv.symm x.2),
    constContract_isCoherent hc x.1.2 _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    change constContract hc (x.1.1.comap (SSet.stdSimplex.map f.unop))
        (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map f x.2)) =
      (constContract hc x.1.1 (SSet.yonedaEquiv.symm x.2)).comap (SSet.stdSimplex.map f.unop)
    rw [constContract_comap, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- A map of `coherentNat (const A) G` to itself that replaces a transformation by the strict
transformation of its component at the initial object is homotopic to the identity. -/
theorem homotopyClass_eq_id (f : coherentNat ((Functor.const D).obj A) G ⟶
      coherentNat ((Functor.const D).obj A) G)
    (hf : ∀ (Δ : SimplexCategoryᵒᵖ) (φ : (coherentNat ((Functor.const D).obj A) G).obj Δ),
      (f.app Δ φ).1 = constFamily hc (constComponent c φ.1)) :
    HomotopyClass.mk f = HomotopyClass.mk (𝟙 _) := by
  refine HomotopyClass.mk_eq_of_homotopy ?_
  exact
    { h := coherentNatConstContraction hc A G
      h₀ := by
        ext Δ φ
        refine Subtype.ext ?_
        change constContract hc φ.1 (SSet.yonedaEquiv.symm
            ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app Δ φ)) = (f.app Δ φ).1
        rw [yonedaEquiv_symm_const_app, constContract_const_zero hc φ.2, hf]
      h₁ := by
        ext Δ φ
        refine Subtype.ext ?_
        change constContract hc φ.1 (SSet.yonedaEquiv.symm
            ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)).app Δ φ)) = φ.1
        rw [yonedaEquiv_symm_const_app, constContract_const_one hc φ.2]
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

include hc in
/-- A natural transformation that is an isomorphism at the initial object induces a weak homotopy
equivalence between the spaces of coherent transformations out of a constant diagram. -/
theorem isWeakEquivalence_postcomp_const {G' : D ⥤ SSet.{u}} (A : SSet.{u}) (β : G ⟶ G')
    [IsIso (β.app c)] : IsWeakEquivalence (coherentNat.postcomp ((Functor.const D).obj A) β) := by
  let q : coherentNat ((Functor.const D).obj A) G' ⟶ coherentNat ((Functor.const D).obj A) G :=
    { app := fun Δ => ↾fun φ => ⟨constFamily hc (constComponent c φ.1 ≫ inv (β.app c)),
        constFamily_isCoherent hc _⟩
      naturality := fun Δ Δ' f => by
        refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
        change constFamily hc (constComponent c (φ.1.comap (SSet.stdSimplex.map f.unop)) ≫
            inv (β.app c)) =
          (constFamily hc (constComponent c φ.1 ≫ inv (β.app c))).comap
            (SSet.stdSimplex.map f.unop)
        rw [constComponent_comap, constFamily_comap, Category.assoc] }
  refine isWeakEquivalence_of_homotopyInverse _ q ?_ ?_
  · refine homotopyClass_eq_id hc _ fun Δ φ => ?_
    change constFamily hc ((constComponent c φ.1 ≫ β.app c) ≫ inv (β.app c)) = _
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · refine homotopyClass_eq_id hc _ fun Δ φ => ?_
    funext n σ
    change ((A ◁ snd _ _) ≫ (constComponent c φ.1 ≫ inv (β.app c)) ≫ G.map (hc.to σ.right)) ≫
      β.app σ.right = (A ◁ snd _ _) ≫ constComponent c φ.1 ≫ G'.map (hc.to σ.right)
    rw [Category.assoc, Category.assoc, Category.assoc, β.naturality, IsIso.inv_hom_id_assoc]

end ConstantSource

/-! ### The underlying `∞`-groupoid -/

variable {n : ℕ}

/-- The multi-index `(0, …, 0)` is initial in the index category of n-uple simplicial spaces. -/
def isInitialZeroIndex (n : ℕ) : Limits.IsInitial (op (zeroIndex n)) :=
  Limits.initialOpOfTerminal (Limits.IsTerminal.ofUniqueHom (fun k => toZero k)
    fun _ _ => funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **Universal property of the underlying `∞`-groupoid**, for a constant source: maps from a
constant n-uple simplicial space to `X` factor through the constant n-uple simplicial space at
the space of objects of `X`, on the level of spaces of homotopy coherent maps. -/
theorem isWeakEquivalence_postcomp_coreInclusion_const (A : SSet.{u})
    (X : NUpleSimplicialSpace.{u} n) :
    IsWeakEquivalence (coherentNat.postcomp (NUpleSimplicialSpace.const n A)
      (NUpleSimplicialSpace.coreInclusion X)) := by
  have h : (NUpleSimplicialSpace.coreInclusion X).app (op (zeroIndex n)) = 𝟙 _ :=
    (congrArg X.map (Quiver.Hom.unop_inj (funext fun _ =>
      SimplexCategory.isTerminalZero.hom_ext _ _))).trans (X.map_id _)
  have : IsIso ((NUpleSimplicialSpace.coreInclusion X).app (op (zeroIndex n))) := by
    rw [h]
    exact IsIso.id _
  exact isWeakEquivalence_postcomp_const (isInitialZeroIndex n) A _

/-- **Universal property of the underlying `∞`-groupoid**: for an n-uple simplicial space `X`
with Kan levels and an essentially constant `A`, a model of an `∞`-groupoid, composition with the
inclusion of the constant n-uple simplicial space at the space of objects `X.core` is a weak
homotopy equivalence from the space of maps `A ⟶ X.core` to the space of maps `A ⟶ X`. -/
theorem isWeakEquivalence_postcomp_coreInclusion (A X : NUpleSimplicialSpace.{u} n)
    (hA : IsEssentiallyConstant A) (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    IsWeakEquivalence (coherentNat.postcomp A (NUpleSimplicialSpace.coreInclusion X)) := by
  have hα : ∀ k, IsWeakEquivalence ((NUpleSimplicialSpace.coreInclusion A).app k) := fun k => hA _
  have h₁ := HigherFusion.coherentNat.isWeakEquivalence_precomp
    (NUpleSimplicialSpace.coreInclusion A) hα hX
  have h₂ := HigherFusion.coherentNat.isWeakEquivalence_precomp (G := NUpleSimplicialSpace.const n
    X.core) (NUpleSimplicialSpace.coreInclusion A) hα fun _ => hX _
  refine IsWeakEquivalence.of_comp_right h₁ ?_
  rw [coherentNat.precomp_postcomp]
  exact h₂.comp (isWeakEquivalence_postcomp_coreInclusion_const A.core X)

end Checks.HigherCatDuals
