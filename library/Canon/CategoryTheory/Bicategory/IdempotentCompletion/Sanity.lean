import Canon.CategoryTheory.Bicategory.IdempotentCompletion
import Canon.CategoryTheory.Bicategory.Monad.RelativeComposite.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the idempotent completion of a bicategory

The composite and the coherence isomorphisms are computed on the projections from the composites
of the underlying 1-morphisms. The bicategory is compared with the one it completes: identity
monads give an equivalence on each hom category compatible with composition, and every object is
equivalent to an identity monad when separable monads are separably split. Rational vector
spaces give an example in which relative composition is smaller than composition.
-/

namespace CategoryTheory.Bicategory.IdempotentCompletionSanity

open MonadBimod IdempotentCompletion RelativeCompositeSanity

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

section Structure

variable {P Q R S : SeparableMonad B}

/-- A 1-morphism of the completion from `P` to `Q` has an underlying 1-morphism from the object
of `P` to the object of `Q`. -/
theorem nonempty_hom_obj (P Q : SeparableMonad B) (h : Nonempty (P ⟶ Q)) :
    Nonempty (P.obj ⟶ Q.obj) :=
  h.map fun M => M.X

/-- A composite in the completion is isomorphic to every relative composite of the same pair,
for every section of the monad in the middle. -/
theorem nonempty_comp_iso (M : P ⟶ Q) (N : Q ⟶ R) {Δ : SeparabilitySection Q.p}
    {K : MonadBimod P.p R.p} (C : RelativeComposite Δ M N K) : Nonempty (M ≫ N ≅ K) :=
  ⟨isoOfComposites (rel M N) C⟩

/-- Whiskering on the first side is the whiskering of `B` seen through the projections. -/
theorem π_whiskerLeft (M : P ⟶ Q) {N N' : Q ⟶ R} (g : N ⟶ N') :
    (rel M N).π ≫ (M ◁ g).hom = M.X ◁ g.hom ≫ (rel M N').π :=
  π_whiskerLeftHom M g

/-- Whiskering on the second side is the whiskering of `B` seen through the projections. -/
theorem π_whiskerRight {M M' : P ⟶ Q} (f : M ⟶ M') (N : Q ⟶ R) :
    (rel M N).π ≫ (f ▷ N).hom = f.hom ▷ N.X ≫ (rel M' N).π :=
  π_whiskerRightHom f N

/-- The associator is the associator of `B` seen through the projections. -/
theorem π_associator (M : P ⟶ Q) (N : Q ⟶ R) (O : R ⟶ S) :
    (rel M N).π ▷ O.X ≫ (rel (M ≫ N) O).π ≫ (α_ M N O).hom.hom =
      (α_ M.X N.X O.X).hom ≫ M.X ◁ (rel N O).π ≫ (rel M (N ≫ O)).π :=
  π_assocHom M N O

/-- The left unitor compares the chosen composite with the bimodule itself, a relative composite
whose projection is the action. -/
theorem leftUnitor_hom_eq (M : P ⟶ Q) :
    (λ_ M).hom = (isoOfComposites (rel (regular P.p) M) (leftUnitComposite P.sep M)).hom :=
  MonadBimod.Hom.ext rfl

/-- The right unitor compares the chosen composite with the bimodule itself, a relative composite
whose projection is the action. -/
theorem rightUnitor_hom_eq (M : P ⟶ Q) :
    (ρ_ M).hom = (isoOfComposites (rel M (regular Q.p)) (rightUnitComposite Q.sep M)).hom :=
  MonadBimod.Hom.ext rfl

/-- The left unitor is the action seen through the projection. -/
theorem π_leftUnitor (M : P ⟶ Q) : (rel (regular P.p) M).π ≫ (λ_ M).hom.hom = M.actDom :=
  π_leftUnitorHom M

/-- The right unitor is the action seen through the projection. -/
theorem π_rightUnitor (M : P ⟶ Q) : (rel M (regular Q.p)).π ≫ (ρ_ M).hom.hom = M.actCod :=
  π_rightUnitorHom M

end Structure

section Inclusion

open SeparableMonad

variable {a b c : B}

/-- The functor from a hom category of `B` to that of the completion between identity monads. -/
def inclusionFunctor (a b : B) : (a ⟶ b) ⥤ (trivial a ⟶ trivial b) where
  obj f := ofHom f
  map η := ofHomMap η
  map_id _ := MonadBimod.Hom.ext rfl
  map_comp _ _ := MonadBimod.Hom.ext rfl

/-- Between identity monads the completion has the same hom category as `B`. -/
theorem isEquivalence_inclusionFunctor (a b : B) : (inclusionFunctor a b).IsEquivalence := by
  have : (inclusionFunctor a b).Faithful := ⟨fun h => congrArg MonadBimod.Hom.hom h⟩
  have : (inclusionFunctor a b).Full := ⟨fun θ => ⟨θ.hom, MonadBimod.Hom.ext rfl⟩⟩
  have : (inclusionFunctor a b).EssSurj := ⟨fun M => by
    have hd : M.actDom = (λ_ M.X).hom := by
      have h : (λ_ M.X).inv ≫ 𝟙 (𝟙 a) ▷ M.X ≫ M.actDom = 𝟙 M.X := M.one_actDom
      rw [id_whiskerRight, Category.id_comp, Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    have hc : M.actCod = (ρ_ M.X).hom := by
      have h : (ρ_ M.X).inv ≫ M.X ◁ 𝟙 (𝟙 b) ≫ M.actCod = 𝟙 M.X := M.actCod_one
      rw [whiskerLeft_id, Category.id_comp, Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    exact ⟨M.X, ⟨MonadBimod.isoMk
      { hom := 𝟙 M.X
        commDom := by
          change (λ_ M.X).hom ≫ 𝟙 M.X = 𝟙 a ◁ 𝟙 M.X ≫ M.actDom
          rw [hd, whiskerLeft_id, Category.id_comp, Category.comp_id]
        commCod := by
          change (ρ_ M.X).hom ≫ 𝟙 M.X = 𝟙 M.X ▷ 𝟙 b ≫ M.actCod
          rw [hc, id_whiskerRight, Category.id_comp, Category.comp_id] }
      (𝟙 M.X) (Category.id_comp _) (Category.id_comp _)⟩⟩⟩
  exact {}

/-- Between identity monads composition in the completion is composition in `B`. -/
theorem nonempty_comp_ofHom_iso (f : a ⟶ b) (g : b ⟶ c) :
    Nonempty ((inclusionFunctor a c).obj (f ≫ g) ≅
      (inclusionFunctor a b).obj f ≫ (inclusionFunctor b c).obj g) :=
  ⟨isoOfComposites (compComposite (trivial b).sep f g)
    (rel (P := trivial a) (Q := trivial b) (R := trivial c) (ofHom f) (ofHom g))⟩

end Inclusion

section Split

open SeparableMonad

variable {P : SeparableMonad B} {b : B} {l : P.obj ⟶ b} {r : b ⟶ P.obj}
  (S : MonadSplitting P.p l r)

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- The multiplication of a split monad, moved to the adjunction: it applies the counit to the
middle of `l ≫ r ≫ l ≫ r`. -/
theorem mul_ψ_inv (S : MonadSplitting P.p l r) :
    monadMul P.p ≫ S.ψ.inv = S.ψ.inv ▷ P.p ≫ (l ≫ r) ◁ S.ψ.inv ≫ (α_ l r (l ≫ r)).hom ≫
      l ◁ (α_ r l r).inv ≫ l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom := by
  rw [← cancel_mono S.ψ.hom]
  simp only [Category.assoc, S.ψ.inv_hom_id, Category.comp_id]
  rw [S.mul_ψ, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- The unit of a split monad, moved to the adjunction. -/
theorem unit_ψ_inv (S : MonadSplitting P.p l r) : monadUnit P.p ≫ S.ψ.inv = S.adj.unit := by
  rw [← S.unit_ψ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The 1-morphism `r` of a splitting as a bimodule from the identity monad to the monad. -/
@[reducible]
def fromTrivial : trivial b ⟶ P where
  X := r
  actDom := (λ_ r).hom
  one_actDom := by change (λ_ r).inv ≫ 𝟙 (𝟙 b) ▷ r ≫ (λ_ r).hom = 𝟙 r; bicategory
  mul_actDom := by
    change (λ_ (𝟙 b)).hom ▷ r ≫ (λ_ r).hom = (α_ _ _ _).hom ≫ 𝟙 b ◁ (λ_ r).hom ≫ (λ_ r).hom
    bicategory
  actCod := r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom
  actCod_one := by
    rw [← whiskerLeft_comp_assoc, unit_ψ_inv S]
    calc (ρ_ r).inv ≫ r ◁ S.adj.unit ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom
        = (ρ_ r).inv ≫ rightZigzag S.adj.unit S.adj.counit ≫ (λ_ r).hom := by
          rw [rightZigzag]; bicategory
      _ = 𝟙 r := by rw [S.adj.right_triangle]; simp
  actCod_assoc := by
    calc r ◁ monadMul P.p ≫ r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom
        = r ◁ (monadMul P.p ≫ S.ψ.inv) ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = r ◁ (S.ψ.inv ▷ P.p) ≫ r ◁ ((l ≫ r) ◁ S.ψ.inv) ≫
            𝟙 _ ⊗≫ ((r ≫ l) ◁ S.adj.counit ≫ S.adj.counit ▷ 𝟙 b) ▷ r ⊗≫ 𝟙 r := by
          rw [mul_ψ_inv S]; bicategory
      _ = r ◁ (S.ψ.inv ▷ P.p) ≫ r ◁ ((l ≫ r) ◁ S.ψ.inv) ≫
            𝟙 _ ⊗≫ (S.adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ S.adj.counit) ▷ r ⊗≫ 𝟙 r := by
          rw [whisker_exchange]
      _ = r ◁ (S.ψ.inv ▷ P.p) ⊗≫ ((r ≫ l ≫ r) ◁ S.ψ.inv ≫
            ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ (l ≫ r)) ⊗≫
            S.adj.counit ▷ r ⊗≫ 𝟙 r := by bicategory
      _ = r ◁ (S.ψ.inv ▷ P.p) ⊗≫
            (((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ P.p ≫ r ◁ S.ψ.inv) ⊗≫
            S.adj.counit ▷ r ⊗≫ 𝟙 r := by rw [whisker_exchange]
      _ = _ := by bicategory
  middle_assoc := by
    change (λ_ r).hom ▷ P.p ≫ _ = (α_ _ _ _).hom ≫ 𝟙 b ◁ _ ≫ (λ_ r).hom
    rw [leftUnitor_naturality]
    bicategory

/-- The 1-morphism `l` of a splitting as a bimodule from the monad to the identity monad. -/
@[reducible]
def toTrivial : P ⟶ trivial b where
  X := l
  actDom := S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom
  one_actDom := by
    rw [← comp_whiskerRight_assoc, unit_ψ_inv S]
    calc (λ_ l).inv ≫ S.adj.unit ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom
        = (λ_ l).inv ≫ leftZigzag S.adj.unit S.adj.counit ≫ (ρ_ l).hom := by
          rw [leftZigzag]; bicategory
      _ = 𝟙 l := by rw [S.adj.left_triangle]; simp
  mul_actDom := by
    calc monadMul P.p ▷ l ≫ S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom
        = (monadMul P.p ≫ S.ψ.inv) ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom := by
          rw [comp_whiskerRight, Category.assoc]
      _ = (S.ψ.inv ▷ P.p) ▷ l ≫ ((l ≫ r) ◁ S.ψ.inv) ▷ l ≫
            𝟙 _ ⊗≫ l ◁ (S.adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ S.adj.counit) ⊗≫ 𝟙 l := by
          rw [mul_ψ_inv S]; bicategory
      _ = (S.ψ.inv ▷ P.p) ▷ l ≫ ((l ≫ r) ◁ S.ψ.inv) ▷ l ≫
            𝟙 _ ⊗≫ l ◁ ((r ≫ l) ◁ S.adj.counit ≫ S.adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 l := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (S.ψ.inv ▷ (P.p ≫ l) ≫
            (l ≫ r) ◁ (S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom)) ⊗≫
            l ◁ S.adj.counit ⊗≫ 𝟙 l := by bicategory
      _ = 𝟙 _ ⊗≫ (P.p ◁ (S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom) ≫
            S.ψ.inv ▷ l) ⊗≫ l ◁ S.adj.counit ⊗≫ 𝟙 l := by rw [whisker_exchange]
      _ = _ := by bicategory
  actCod := (ρ_ l).hom
  actCod_one := by change (ρ_ l).inv ≫ l ◁ 𝟙 (𝟙 b) ≫ (ρ_ l).hom = 𝟙 l; bicategory
  actCod_assoc := by
    change l ◁ (λ_ (𝟙 b)).hom ≫ (ρ_ l).hom = (α_ _ _ _).inv ≫ (ρ_ l).hom ▷ 𝟙 b ≫ (ρ_ l).hom
    bicategory
  middle_assoc := by
    change _ ▷ 𝟙 b ≫ (ρ_ l).hom = (α_ _ _ _).hom ≫ P.p ◁ (ρ_ l).hom ≫ _
    rw [rightUnitor_naturality]
    bicategory

/-- The monad is the relative composite of the two bimodules over the identity monad. -/
noncomputable def splitUnitIso : toTrivial S ≫ fromTrivial S ≅ 𝟙 P :=
  MonadBimod.isoMk ((rel (toTrivial S) (fromTrivial S)).ιHom ≫
      { hom := S.ψ.hom
        commDom := by
          change ((α_ P.p l r).inv ≫
              (S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom) ▷ r) ≫ S.ψ.hom =
            P.p ◁ S.ψ.hom ≫ monadMul P.p
          calc _ = S.ψ.inv ▷ (l ≫ r) ≫ ((α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫
                l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom) := by bicategory
            _ = _ := by
              rw [S.mul_ψ, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
                Category.id_comp]
        commCod := by
          change ((α_ l r P.p).hom ≫
              l ◁ (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom)) ≫ S.ψ.hom =
            S.ψ.hom ▷ P.p ≫ monadMul P.p
          calc _ = (l ≫ r) ◁ S.ψ.inv ≫ ((α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫
                l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom) := by bicategory
            _ = _ := by
              rw [S.mul_ψ, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
                whiskerLeft_id, Category.id_comp] })
    (S.ψ.inv ≫ (rel (toTrivial S) (fromTrivial S)).π)
    (by
      change ((rel (toTrivial S) (fromTrivial S)).ι ≫ S.ψ.hom) ≫
        S.ψ.inv ≫ (rel (toTrivial S) (fromTrivial S)).π = _
      rw [Category.assoc, Iso.hom_inv_id_assoc, (rel (toTrivial S) (fromTrivial S)).ι_π]
      rfl)
    (by
      have h : (rel (toTrivial S) (fromTrivial S)).π ≫ (rel (toTrivial S) (fromTrivial S)).ι =
          𝟙 (l ≫ r) :=
        (rel (toTrivial S) (fromTrivial S)).π_ι.trans
          (MonadBimodSanity.relIdem_id _ (toTrivial S).toMonadLMod (fromTrivial S).toMonadRMod)
      change (S.ψ.inv ≫ (rel (toTrivial S) (fromTrivial S)).π) ≫
        (rel (toTrivial S) (fromTrivial S)).ι ≫ S.ψ.hom = _
      rw [Category.assoc, reassoc_of% h, Iso.inv_hom_id]
      rfl)

/-- When the counit has a section, the two bimodules compose over the monad to the identity. -/
noncomputable def splitCounitIso (φ : 𝟙 b ⟶ r ≫ l) (hφ : φ ≫ S.adj.counit = 𝟙 (𝟙 b)) :
    fromTrivial S ≫ toTrivial S ≅ 𝟙 (trivial b) :=
  have hε : (α_ r P.p l).inv ≫ (fromTrivial S).actCod ▷ l ≫ S.adj.counit =
      r ◁ (toTrivial S).actDom ≫ S.adj.counit := by
    calc _ = 𝟙 _ ⊗≫ r ◁ S.ψ.inv ▷ l ⊗≫
          (S.adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ S.adj.counit) ⊗≫ 𝟙 _ := by
          simp only [fromTrivial]; bicategory
      _ = 𝟙 _ ⊗≫ r ◁ S.ψ.inv ▷ l ⊗≫
          ((r ≫ l) ◁ S.adj.counit ≫ S.adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by simp only [toTrivial]; bicategory
  MonadBimod.isoMk ((rel (fromTrivial S) (toTrivial S)).ιHom ≫
      { hom := S.adj.counit
        commDom := by
          change ((α_ (𝟙 b) r l).inv ≫ (λ_ r).hom ▷ l) ≫ S.adj.counit =
            𝟙 b ◁ S.adj.counit ≫ (λ_ (𝟙 b)).hom
          rw [← leftUnitor_comp, leftUnitor_naturality]
        commCod := by
          change ((α_ r l (𝟙 b)).hom ≫ r ◁ (ρ_ l).hom) ≫ S.adj.counit =
            S.adj.counit ▷ 𝟙 b ≫ (λ_ (𝟙 b)).hom
          rw [← rightUnitor_comp, unitors_equal, rightUnitor_naturality] })
    (φ ≫ (rel (fromTrivial S) (toTrivial S)).π)
    (by
      have bal : (α_ r P.p l).inv ≫
          (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ l ≫
            (rel (fromTrivial S) (toTrivial S)).π =
          r ◁ (S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom) ≫
            (rel (fromTrivial S) (toTrivial S)).π :=
        (rel (fromTrivial S) (toTrivial S)).balanced
      have bal' : S.adj.counit ▷ (r ≫ l) ≫ (λ_ (r ≫ l)).hom ≫
            (rel (fromTrivial S) (toTrivial S)).π =
          (r ≫ l) ◁ S.adj.counit ≫ (ρ_ (r ≫ l)).hom ≫
            (rel (fromTrivial S) (toTrivial S)).π := by
        calc _ = (α_ r l (r ≫ l)).hom ≫ r ◁ (α_ l r l).inv ≫
              r ◁ (S.ψ.hom ≫ S.ψ.inv) ▷ l ≫ (α_ r (l ≫ r) l).inv ≫
              ((α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ l ≫
                (rel (fromTrivial S) (toTrivial S)).π := by
              rw [Iso.hom_inv_id]; bicategory
          _ = (α_ r l (r ≫ l)).hom ≫ r ◁ (α_ l r l).inv ≫ r ◁ S.ψ.hom ▷ l ≫
              ((α_ r P.p l).inv ≫
                (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫ S.adj.counit ▷ r ≫ (λ_ r).hom) ▷ l ≫
                (rel (fromTrivial S) (toTrivial S)).π) := by bicategory
          _ = (α_ r l (r ≫ l)).hom ≫ r ◁ (α_ l r l).inv ≫
              r ◁ (S.ψ.hom ≫ S.ψ.inv) ▷ l ≫
              r ◁ ((α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom) ≫
                (rel (fromTrivial S) (toTrivial S)).π := by
              rw [bal]; bicategory
          _ = _ := by rw [Iso.hom_inv_id]; bicategory
      have key : S.adj.counit ≫ φ ≫ (rel (fromTrivial S) (toTrivial S)).π =
          (rel (fromTrivial S) (toTrivial S)).π := by
        calc _ = (ρ_ (r ≫ l)).inv ≫ (S.adj.counit ▷ 𝟙 b ≫ 𝟙 b ◁ φ) ≫ (λ_ (r ≫ l)).hom ≫
              (rel (fromTrivial S) (toTrivial S)).π := by bicategory
          _ = (ρ_ (r ≫ l)).inv ≫ (r ≫ l) ◁ φ ≫ (S.adj.counit ▷ (r ≫ l) ≫
              (λ_ (r ≫ l)).hom ≫ (rel (fromTrivial S) (toTrivial S)).π) := by
              rw [← whisker_exchange]; simp only [Category.assoc]
          _ = (ρ_ (r ≫ l)).inv ≫ (r ≫ l) ◁ (φ ≫ S.adj.counit) ≫ (ρ_ (r ≫ l)).hom ≫
              (rel (fromTrivial S) (toTrivial S)).π := by
              rw [bal', whiskerLeft_comp_assoc]
          _ = _ := by rw [hφ]; bicategory
      change ((rel (fromTrivial S) (toTrivial S)).ι ≫ S.adj.counit) ≫
        φ ≫ (rel (fromTrivial S) (toTrivial S)).π = _
      rw [Category.assoc, key, (rel (fromTrivial S) (toTrivial S)).ι_π]
      rfl)
    (by
      have h : relIdem P.sep (fromTrivial S).toMonadLMod (toTrivial S).toMonadRMod ≫
          S.adj.counit = S.adj.counit := relIdem_comp_eq_self _ _ _ _ hε
      change (φ ≫ (rel (fromTrivial S) (toTrivial S)).π) ≫
        (rel (fromTrivial S) (toTrivial S)).ι ≫ S.adj.counit = _
      rw [Category.assoc, reassoc_of% (rel (fromTrivial S) (toTrivial S)).π_ι, h, hφ]
      rfl)

/-- Every object whose monad has a separable splitting is equivalent to an identity monad. -/
theorem nonempty_equivalence_trivial
    (hS : IsSplitEpi S.adj.counit) : Nonempty (Equivalence P (trivial b)) := by
  obtain ⟨⟨φ⟩⟩ := hS
  exact ⟨Equivalence.mkOfAdjointifyCounit (splitUnitIso S).symm
    (splitCounitIso S φ.section_ φ.id)⟩

/-- The completion of an idempotent complete bicategory adds no objects: when every separable
monad has a separable splitting, every object of the completion is equivalent to the identity
monad of an object of `B`. Together with `isEquivalence_inclusionFunctor` and
`nonempty_comp_ofHom_iso` this compares the completion with `B`. -/
theorem exists_equivalence_trivial
    (h : ∀ P : SeparableMonad B, ∃ (b : B) (l : P.obj ⟶ b) (r : b ⟶ P.obj)
      (S : MonadSplitting P.p l r), IsSplitEpi S.adj.counit)
    (P : SeparableMonad B) : ∃ b : B, Nonempty (Equivalence P (trivial b)) := by
  obtain ⟨b, l, r, S, hS⟩ := h P
  exact ⟨b, nonempty_equivalence_trivial S hS⟩

end Split

section Vect

open MonadBimodSanity TensorProduct

attribute [local instance] prodAlgMonad

/-- Idempotent linear maps split, so the delooping of rational vector spaces is locally
idempotent complete. -/
theorem isIdempotentComplete_vect (a b : MonoidalSingleObj (ModuleCat.{0} ℚ)) :
    IsIdempotentComplete (a ⟶ b) :=
  inferInstanceAs (IsIdempotentComplete (ModuleCat.{0} ℚ))

attribute [local instance] isIdempotentComplete_vect

/-- Instance of the source's kind: the algebra `ℚ × ℚ` is an object of the completion of the
delooping of rational vector spaces, and composing its identity with itself gives it back. -/
theorem nonempty_id_comp_id_prodAlg :
    Nonempty (𝟙 prodAlgSeparableMonad ≫ 𝟙 prodAlgSeparableMonad ≅ regular prodAlg) :=
  nonempty_comp_iso (P := prodAlgSeparableMonad) (Q := prodAlgSeparableMonad)
    (R := prodAlgSeparableMonad) (regular prodAlg) (regular prodAlg) (regularComposite prodAlgSep)

/-- A linear isomorphism from an invertible map of bimodules over `ℚ × ℚ`. -/
noncomputable def linearEquivOfIso {M N : MonadBimod prodAlg prodAlg} (e : M ≅ N) :
    (id (α := ModuleCat.{0} ℚ) M.X).carrier ≃ₗ[ℚ] (id (α := ModuleCat.{0} ℚ) N.X).carrier :=
  (Iso.toLinearEquiv (X := (id (α := ModuleCat.{0} ℚ) M.X))
    (Y := (id (α := ModuleCat.{0} ℚ) N.X))
    ⟨e.hom.hom, e.inv.hom, congrArg MonadBimod.Hom.hom e.hom_inv_id,
      congrArg MonadBimod.Hom.hom e.inv_hom_id⟩)

/-- Composition in the completion is not composition in `B`: for `ℚ × ℚ` the composite of the
identity with itself is two-dimensional, not the four-dimensional tensor product over `ℚ`. -/
theorem not_nonempty_id_comp_id_iso_composite :
    ¬ Nonempty (𝟙 prodAlgSeparableMonad ≫ 𝟙 prodAlgSeparableMonad ≅
      (regular prodAlg).composite (regular prodAlg)) := by
  rintro ⟨e⟩
  obtain ⟨e'⟩ := nonempty_id_comp_id_prodAlg
  have h := (linearEquivOfIso (e'.symm ≪≫ e)).finrank_eq
  have h4 : Module.finrank ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = 4 := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self]
  have h2 : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  exact absurd ((h2.symm.trans h).trans h4) (by norm_num)

/-- Multiplication by an element of `ℚ × ℚ`, as a map of bimodules from the algebra to itself. -/
noncomputable def mulBy (c : ℚ × ℚ) : regular prodAlg ⟶ regular prodAlg where
  hom := ModuleCat.ofHom ((LinearMap.mul ℚ (ℚ × ℚ)).flip c)
  commDom := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change a * b * c = a * (b * c)
    exact mul_assoc a b c
  commCod := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change a * b * c = a * c * b
    exact mul_right_comm a b c

/-- Multiplication by `c` sends `1` to `c`. -/
theorem lin_mulBy_one (c : ℚ × ℚ) : lin (mulBy c).hom (1 : ℚ × ℚ) = c :=
  one_mul c

/-- The endomorphisms of the identity of `ℚ × ℚ` in the completion are the multiplications by
elements of the algebra, so they contain two idempotents besides the identity, whereas the
identity of the underlying object of `B` has only the endomorphisms `ℚ`. -/
theorem exists_idempotent_endomorphisms_id :
    ∃ e f : 𝟙 prodAlgSeparableMonad ⟶ 𝟙 prodAlgSeparableMonad,
      e ≫ e = e ∧ f ≫ f = f ∧ e ≠ f ∧ e ≠ 𝟙 _ ∧ f ≠ 𝟙 _ := by
  have value {c d : ℚ × ℚ} (h : mulBy c = mulBy d) : c = d :=
    (lin_mulBy_one c).symm.trans
      ((congrArg (fun g => lin (MonadBimod.Hom.hom g) (1 : ℚ × ℚ)) h).trans (lin_mulBy_one d))
  have hmul (c : ℚ × ℚ) (hc : c * c = c) : mulBy c ≫ mulBy c = mulBy c :=
    MonadBimod.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun a => by
      change a * c * c = a * c
      rw [mul_assoc, hc]))
  have hone : mulBy 1 = 𝟙 (regular prodAlg) :=
    MonadBimod.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun a => mul_one a))
  refine ⟨mulBy (1, 0), mulBy (0, 1), hmul _ (by simp), hmul _ (by simp),
    fun h => by simpa using value h, fun h => ?_, fun h => ?_⟩
  · simpa using value (h.trans hone.symm)
  · simpa using value (h.trans hone.symm)

/-- The monad is visible in the completion: there is a separable monad whose identity has two
idempotent endomorphisms besides the identity, though the identity of the underlying object has
at most one. -/
theorem exists_id_with_more_endomorphisms :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, IsIdempotentComplete (a ⟶ b))
      (P : SeparableMonad B),
      (∃ e f : 𝟙 P ⟶ 𝟙 P, e ≫ e = e ∧ f ≫ f = f ∧ e ≠ f ∧ e ≠ 𝟙 _ ∧ f ≠ 𝟙 _) ∧
        ∀ e f : 𝟙 P.obj ⟶ 𝟙 P.obj, e ≫ e = e → f ≫ f = f → e ≠ 𝟙 _ → f ≠ 𝟙 _ → e = f := by
  refine ⟨MonoidalSingleObj (ModuleCat.{0} ℚ), inferInstance, isIdempotentComplete_vect,
    prodAlgSeparableMonad, exists_idempotent_endomorphisms_id, fun e f he hf he1 hf1 => ?_⟩
  let v (g : 𝟙 vec ⟶ 𝟙 vec) : ℚ →ₗ[ℚ] ℚ := ModuleCat.Hom.hom g
  have inj {g g' : 𝟙 vec ⟶ 𝟙 vec} (h : v g 1 = v g' 1) : g = g' :=
    ModuleCat.hom_ext (LinearMap.ext_ring h)
  have zero {g : 𝟙 vec ⟶ 𝟙 vec} (hg : g ≫ g = g) (h1 : g ≠ 𝟙 _) : v g 1 = 0 := by
    have h : v g 1 * v g 1 = v g 1 := by
      have := congrArg (fun k => v k 1) hg
      change v g (v g 1) = v g 1 at this
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      exact this
    by_contra h0
    exact h1 (inj (mul_left_cancel₀ h0 (h.trans (mul_one _).symm)))
  exact inj ((zero he he1).trans (zero hf hf1).symm)

end Vect

end CategoryTheory.Bicategory.IdempotentCompletionSanity
