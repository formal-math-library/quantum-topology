import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.CarrierCylinders
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Projection
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Diagram

/-!
# The shape of maps with fixed vertices

Maps out of `Δ[k]` to little cubes with fixed values at the vertices lie in the core, and each
simplex of them lies over a single chain of maps of pointed sets: a simplex of isomorphisms of
chains whose components are identities is degenerate.  So they are labelled by chains.

## Main definitions

* `FactorizationHomology.ChainLevels.fixedToCore`: maps with fixed vertices in the core.
* `FactorizationHomology.ChainLevels.fixedLabel`: their chains.

## Main results

* `FactorizationHomology.ChainLevels.fixedLabel_eq_iff`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CategoryTheory.ComposableArrows

variable {C : Type} [Category.{0} C] {k : ℕ}

/-- A map of chains by identities is an identity. -/
theorem exists_eq_eqToHom {A B : ComposableArrows C k} (η : A ⟶ B)
    (h : ∀ r, ∃ e : A.obj r = B.obj r, η.app r = eqToHom e) : ∃ e : A = B, η = eqToHom e := by
  choose e he using h
  have hAB : A = B := by
    refine CategoryTheory.Functor.ext e fun r r' f => ?_
    have hn := η.naturality f
    rw [he, he] at hn
    rw [← reassoc_of% hn, eqToHom_trans, eqToHom_refl, Category.comp_id]
  subst hAB
  exact ⟨rfl, NatTrans.ext (funext fun r => he r)⟩

end CategoryTheory.ComposableArrows

namespace FactorizationHomology.ChainLevels

variable {n k : ℕ}

/-- The maps with the values of a chain of pointed sets at the vertices lie in the core. -/
theorem chainsAt_le_core (v : Fin (k + 1) → (LittleCubesOperad n) _⦋0⦌) :
    chainsAt (LittleCubesOperad n) v ≤
      InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) := by
  intro l σ hσ e
  rw [isInvertibleEdge_iff_isEquivalenceEdge, isEquivalenceEdge_iff_evalVertex]
  intro r
  obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((LittleCubesOperad n).σ 0 (v r))) ?_
    (isEquivalenceEdge_σ _)
  show (LittleCubesOperad n).σ 0 (v r) =
    (Canon.evalVertex (SSet.stdSimplex.obj₀Equiv.symm r) _).app (op ⦋1⦌)
      (((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)).map e.op σ)
  rw [NatTrans.naturality_apply, hσ r, ← Functor.map_comp_apply]
  exact congrArg (fun g => (LittleCubesOperad n).map g (v r))
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- Maps with fixed vertices, in the classifying diagram. -/
def fixedToCore (v : Fin (k + 1) → (LittleCubesOperad n) _⦋0⦌) :
    (chainsAt (LittleCubesOperad n) v : SSet.{0}) ⟶
      (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0}) :=
  Subcomplex.homOfLE (chainsAt_le_core v)

variable {v : Fin (k + 1) → (LittleCubesOperad n) _⦋0⦌}

variable (v) in
/-- The isomorphisms of chains under a simplex of maps with fixed vertices. -/
def fixedShape {l : ℕ} (σ : (chainsAt (LittleCubesOperad n) v : SSet.{0}) _⦋l⦌) :
    ComposableArrows (Core (ComposableArrows FinPtd.{0} k)) l :=
  (LittleCubesOperad.coreProjection n k).app (op ⦋l⦌) ((fixedToCore v).app (op ⦋l⦌) σ)

/-- The simplex under a simplex of maps is that of its isomorphisms of chains. -/
theorem toCore_fixedShape {l : ℕ} (σ : (chainsAt (LittleCubesOperad n) v : SSet.{0}) _⦋l⦌) :
    ((InfinityCat.NerveChains.toCore FinPtd.{0} k).app (op ⦋l⦌) (fixedShape v σ)).1 =
      ((ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n)).app (op ⦋l⦌) σ.1 := by
  have h : LittleCubesOperad.coreProjection n k ≫ InfinityCat.NerveChains.toCore FinPtd.{0} k =
      InfinityCat.coreMap ((ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  generalize hp : LittleCubesOperad.coreProjection n k = p at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋l⦌))
    ((fixedToCore v).app (op ⦋l⦌) σ)
  rw [NatTrans.comp_app_apply] at h'
  rw [fixedShape, hp]
  exact (congrArg Subtype.val h').trans rfl

/-- With fixed vertices the components of the isomorphisms of chains are identities. -/
theorem exists_app_eq_eqToHom {l : ℕ} (σ : (chainsAt (LittleCubesOperad n) v : SSet.{0}) _⦋l⦌)
    {a b : Fin (l + 1)} (g : a ⟶ b) (r : Fin (k + 1)) :
    ∃ e, ((fixedShape v σ).map g).iso.hom.app r = eqToHom e := by
  let F := fixedShape v σ
  let e : (⦋1⦌ : SimplexCategory) ⟶ ⦋l⦌ := SimplexCategory.mkOfLe a b (leOfHom g)
  let r₀ : (Δ[k] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm r
  have h₁ := InfinityCat.NerveChains.evalVertex_app_map (X := nerve FinPtd.{0})
    (((ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n)).app (op ⦋l⦌) σ.1) e r₀
  have h₂ : uncurry (SSet.yonedaEquiv.symm
      (((ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n)).app (op ⦋l⦌) σ.1)) = _ :=
    (congrArg (fun z => uncurry (SSet.yonedaEquiv.symm z)) (toCore_fixedShape σ).symm).trans
      (InfinityCat.NerveChains.toCore_app F)
  have h₁' := h₁.trans (congrArg
    (fun G : (Δ[k] : SSet.{0}) ⊗ Δ[l] ⟶ nerve FinPtd.{0} => G.app (op ⦋1⦌)
      (((SSet.const r₀ : (Δ[l] : SSet.{0}) ⟶ Δ[k]).app _ (SSet.stdSimplex.objEquiv.symm e),
        SSet.stdSimplex.objEquiv.symm e) :
          (Δ[k] : SSet.{0}) _⦋1⦌ × (Δ[l] : SSet.{0}) _⦋1⦌)) h₂)
  let P : ComposableArrows FinPtd.{0} 0 := (LittleCubesOperad.proj n).app (op ⦋0⦌) (v r)
  let K : Fin 2 ⥤ Fin 1 := (SimplexCategory.toCat.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).toFunctor
  have h₃ : (Canon.evalVertex r₀ (nerve FinPtd.{0})).app (op ⦋1⦌)
      (((ihom (Δ[k] : SSet.{0})).obj (nerve FinPtd.{0})).map e.op
        (((ihom (Δ[k] : SSet.{0})).map (LittleCubesOperad.proj n)).app (op ⦋l⦌) σ.1)) =
      (K ⋙ P : ComposableArrows FinPtd.{0} 1) := by
    refine (NatTrans.naturality_apply (Canon.evalVertex r₀ (nerve FinPtd.{0})) e.op _).trans ?_
    refine (congrArg ((nerve FinPtd.{0}).map e.op) ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.ihom_map_evalVertex (P := (Δ[k] : SSet.{0})) (LittleCubesOperad.proj n) r₀) _)
        σ.1).trans (congrArg ((LittleCubesOperad.proj n).app (op ⦋l⦌)) (σ.2 r)))).trans ?_
    refine (congrArg ((nerve FinPtd.{0}).map e.op) (NatTrans.naturality_apply
      (LittleCubesOperad.proj n) (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0).op (v r))).trans ?_
    rfl
  have h₄ := CategoryTheory.Functor.congr_hom (h₁'.symm.trans h₃) (homOfLE (Fin.zero_le (1 : Fin 2)))
  have h₅ : (F.obj a).of.map (homOfLE le_rfl) ≫ (F.map g).iso.hom.app r =
      eqToHom (CategoryTheory.Functor.congr_obj (h₁'.symm.trans h₃) 0) ≫
        P.map (K.map (homOfLE (Fin.zero_le (1 : Fin 2)))) ≫
          eqToHom (CategoryTheory.Functor.congr_obj (h₁'.symm.trans h₃) 1).symm := h₄
  have h₆ : P.map (K.map (homOfLE (Fin.zero_le (1 : Fin 2)))) = 𝟙 _ := P.map_id 0
  have h₇ : (F.map g).iso.hom.app r = (F.obj a).of.map (homOfLE le_rfl) ≫ (F.map g).iso.hom.app r :=
    (((congrArg (· ≫ (F.map g).iso.hom.app r) ((F.obj a).of.map_id r))).trans
      (Category.id_comp _)).symm
  exact ⟨_, h₇.trans (h₅.trans ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) h₆).trans
    (Category.id_comp _))).trans (eqToHom_trans _ _)))⟩

/-- With fixed vertices the isomorphisms of chains are identities. -/
theorem fixedShape_eq_const {l : ℕ} (σ : (chainsAt (LittleCubesOperad n) v : SSet.{0}) _⦋l⦌) :
    fixedShape v σ = (Functor.const _).obj ((fixedShape v σ).obj 0) := by
  have key : ∀ {a b : Fin (l + 1)} (g : a ⟶ b), ∃ e : (fixedShape v σ).obj a = (fixedShape v σ).obj b,
      (fixedShape v σ).map g = eqToHom e := fun {a b} g => by
    obtain ⟨e, he⟩ := ComposableArrows.exists_eq_eqToHom ((fixedShape v σ).map g).iso.hom
      fun r => exists_app_eq_eqToHom σ g r
    refine ⟨congrArg Core.mk e, (Core.inclusion _).map_injective ?_⟩
    rw [eqToHom_map]
    exact he
  choose e he using @key
  refine CategoryTheory.Functor.ext (fun a => (e (homOfLE (Fin.zero_le a))).symm) fun a b g => ?_
  simp [he g]

variable (v) in
/-- The chain of maps of pointed sets under maps with fixed vertices. -/
def fixedLabel : (chainsAt (LittleCubesOperad n) v : SSet.{0}) ⟶
    Canon.discreteSSet (ComposableArrows FinPtd.{0} k) where
  app l := ↾fun σ => ((fixedShape v (l := l.unop.len) σ).obj 0).of
  naturality l l' φ := ConcreteCategory.hom_ext _ _ fun σ => by
    show ((fixedShape v (l := l'.unop.len) ((chainsAt (LittleCubesOperad n) v).toSSet.map φ σ)).obj 0).of =
      ((fixedShape v (l := l.unop.len) σ).obj 0).of
    have h : fixedShape v (l := l'.unop.len) ((chainsAt (LittleCubesOperad n) v).toSSet.map φ σ) =
        (nerve (Core (ComposableArrows FinPtd.{0} k))).map φ (fixedShape v (l := l.unop.len) σ) := by
      show (LittleCubesOperad.coreProjection n k).app l' ((fixedToCore v).app l' _) = _
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      rfl
    rw [h]
    exact congrArg Core.of (CategoryTheory.Functor.congr_obj
      (fixedShape_eq_const (l := l.unop.len) σ) (φ.unop.toOrderHom 0))

/-- Maps with fixed vertices have a chain as label exactly when they lie over its object. -/
theorem fixedLabel_eq_iff {l : SimplexCategoryᵒᵖ}
    (σ : (chainsAt (LittleCubesOperad n) v : SSet.{0}).obj l) (x : ComposableArrows FinPtd.{0} k) :
    ((fixedLabel v).app l σ : ComposableArrows FinPtd.{0} k) = x ↔
      (LittleCubesOperad.coreProjection n k).app l ((fixedToCore v).app l σ) =
        (nerve (Core (ComposableArrows FinPtd.{0} k))).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (SSet.groupoidNerveVertex ⟨x⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (fixedShape_eq_const (l := l.unop.len) σ).trans ?_
    rw [show (fixedShape v (l := l.unop.len) σ).obj 0 = ⟨x⟩ from congrArg Core.mk h]
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
      simp
      rfl
  · exact congrArg Core.of (CategoryTheory.Functor.congr_obj h 0)

end FactorizationHomology.ChainLevels

end
