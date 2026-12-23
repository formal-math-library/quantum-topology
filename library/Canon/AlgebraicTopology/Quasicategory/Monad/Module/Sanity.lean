import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Category.Ring.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

namespace MonadModuleSanity

/-- `homOfVertex` of a restricted functor is the restriction. -/
theorem homOfVertex_pre_app {A B C : SSet.{u}} (g : A ⟶ B) (x : ((ihom B).obj C) _⦋0⦌) :
    homOfVertex (((pre g).app C).app _ x) = g ≫ homOfVertex x := by
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre,
    uncurry_eq]
  simp only [lift_whiskerLeft_assoc, lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp,
    Category.comp_id]
  congr 2

/-- `homOfVertex` of the vertex named by a functor is that functor. -/
theorem homOfVertex_yonedaEquiv_curry_fst {A C : SSet.{u}} (G : A ⟶ C) :
    homOfVertex (yonedaEquiv (curry (fst A Δ[0] ≫ G))) = G := by
  rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A constant map takes every vertex to its value. -/
theorem const_app_zero' {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  simp only [const_app, Fin.isValue, SimplexCategory.const_eq_id, op_id,
    CategoryTheory.Functor.map_id, id_apply, TypeCat.ofHom_apply]

/-- `(const y, 𝟙)` takes a vertex `x` to `(y, x)`. -/
theorem lift_const_app {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (lift (const y) (𝟙 X)).app _ x = ((y, x) : (Y ⊗ X) _⦋0⦌) :=
  Prod.ext (const_app_zero' y x) rfl

/-- A trivial fibration to the point has a vertex (lift against `∅ ⟶ Δ[0]`). -/
theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty (Y _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- A map of simplicial sets induces maps of mapping spaces. -/
def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) : IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  apply pullback.map_isIso

/-- Initial vertices are invariant under isomorphism. -/
theorem isHomInitial_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  have hw := h w
  rw [show toUnit (homSpace Q (e.hom.app _ v) (e.hom.app _ w)) =
    inv (homSpaceMap e.hom v w) ≫ toUnit _ from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) hw

/-- A simplicial set with no vertices has no simplices. -/
instance isEmpty_obj_of_isEmpty_zero (X : SSet.{u}) [IsEmpty (X _⦋0⦌)] (n : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj n) :=
  ⟨fun x => isEmptyElim (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩

/-- A map out of a simplicial set with no simplices. -/
def fromIsEmpty (X Y : SSet.{u}) [∀ n, IsEmpty (X.obj n)] : X ⟶ Y where
  app _ := ↾fun x => isEmptyElim x
  naturality _ _ _ := by ext x; exact isEmptyElim x

/-- Maps out of a simplicial set with no simplices agree. -/
theorem ext_of_isEmpty {X Y : SSet.{u}} [∀ n, IsEmpty (X.obj n)] (f g : X ⟶ Y) : f = g := by
  ext n x
  exact isEmptyElim x

instance isEmpty_tensor_left (X Y : SSet.{u}) [∀ n, IsEmpty (X.obj n)] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((X ⊗ Y).obj n) :=
  ⟨fun x => isEmptyElim (show X.obj n from x.1)⟩

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor {Y Z : SSet.{u}} (hY : IsTerminal Y) (hZ : IsTerminal Z) :
    IsTerminal (Y ⊗ Z) :=
  IsTerminal.ofUniqueHom (fun T => lift (hY.from T) (hZ.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hY.hom_ext _ _) (hZ.hom_ext _ _))

/-- `Fun(K, Z)` is terminal for `K` with no vertices. -/
def isTerminalIhomOfIsEmpty (K Z : SSet.{u}) [IsEmpty (K _⦋0⦌)] : IsTerminal ((ihom K).obj Z) :=
  IsTerminal.ofUniqueHom (fun T => curry (fromIsEmpty (K ⊗ T) Z))
    (fun _ _ => uncurry_injective (ext_of_isEmpty _ _))

/-- The restriction to `Assoc^⊗` is precomposition with `Assoc^⊗ ↪ LM^⊗`: the restricted
functor, followed by `C_a^⊗ → C^⊗`, is `Assoc^⊗ → LM^⊗ → C^⊗`. -/
theorem toHom_leftModuleRestriction_comp_fst {C : SSet.{u}} (q : C ⟶ lmNerve.{u})
    (v : (leftModuleObjects q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((leftModuleRestriction q).app _ v) ≫ pullback.fst q assToLM =
      assToLM ≫ relativeFunctorSpace.toHom v.1 := by
  have hv : v.1 = (leftModuleObjects q).ι.app _ v := rfl
  rw [hv, relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex]
  simp only [← yonedaEquiv_symm_comp, Category.assoc]
  have key : ∀ {X : SSet.{u}} (g : X ⟶ (ihom lmNerve.{u}).obj C),
      uncurry (g ≫ (pre assToLM).app C) = assToLM ▷ X ≫ uncurry g := fun g => by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
      ← uncurry_eq]
  have key3 : ∀ {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
      (c : Z ⟶ (ihom lmNerve.{u}).obj C),
      uncurry (a ≫ b ≫ c ≫ (pre assToLM).app C) = assToLM ▷ X ≫ uncurry (a ≫ b ≫ c) :=
    fun a b c => by rw [← key]; simp only [Category.assoc]
  rw [leftModuleRestriction, pullback.lift_fst, uncurry_natural_left, uncurry_curry,
    Category.assoc, pullback.lift_fst, ← uncurry_natural_left, key3, ← Category.assoc,
    lift_whiskerRight, ← Category.assoc assToLM, comp_lift, Category.id_comp,
    Category.comp_id assToLM]
  congr 2

end MonadModuleSanity

open MonadModuleSanity

/-- Every left `T`-module has underlying algebra `T`: restriction along `Assoc^⊗ ↪ LM^⊗` is constant
at `T` on `LMod_T(C)`. Catches `LMod(C)` (modules over all algebras) in place of the fibre.
Catalogue: qt-not-category-of-modules-over-a-monad-lmod-t-c. -/
theorem LeftTensoredMonad.modules_restrict {C : SSet.{u}} (T : LeftTensoredMonad C) :
    (pullback.fst _ _ : T.modules ⟶ _) ≫ leftModuleRestriction T.q = const T.monad.1 :=
  pullback.condition.trans (comp_const _ _)

/-- Non-instance: an empty ∞-operad carries no monad presentation (the monad `T` is a section of
`M_a^⊗ ⟶ Assoc^⊗`, so `M^⊗` has a vertex over `⟨1⟩`).
Catalogue: qt-not-category-of-modules-over-a-monad-lmod-t-c. -/
theorem LeftTensoredMonad.nonempty_total {C : SSet.{u}} (T : LeftTensoredMonad C) :
    Nonempty (T.total _⦋0⦌) :=
  ⟨(pullback.fst T.q assToLM).app _ ((relativeFunctorSpace.toHom T.monad.1).app _ (assVertex 1))⟩

/-- Evaluation of a left `T`-module at the algebra colour `a = ⟨1⟩` is `T`'s underlying object.
Catches the fibre taken over the wrong colour or the wrong algebra.
Catalogue: qt-not-category-of-modules-over-a-monad-lmod-t-c. -/
theorem LeftTensoredMonad.eval_algebraColour {C : SSet.{u}} (T : LeftTensoredMonad C)
    (v : T.modules _⦋0⦌) :
    (relativeFunctorSpace.toHom ((pullback.fst _ _ : T.modules ⟶ _).app _ v).1).app _
        (assToLM.app _ (assVertex 1)) =
      (pullback.fst T.q assToLM).app _
        ((relativeFunctorSpace.toHom T.monad.1).app _ (assVertex 1)) := by
  have h := congrArg (fun φ => φ.app _ v) T.modules_restrict
  simp only [NatTrans.comp_app_apply, const_app_zero'] at h
  have h2 := toHom_leftModuleRestriction_comp_fst T.q ((pullback.fst _ _ : T.modules ⟶ _).app _ v)
  rw [h] at h2
  exact (congrArg (fun φ => φ.app _ (assVertex 1)) h2).symm

section Free

variable {O O' V : SSet.{u}} {f : O ⟶ O'} {pO' : O' ⟶ finPointedNerve.{u}}
  {q : V ⟶ finPointedNerve.{u}} [(operadAlgebras (f ≫ pO') q : SSet.{u}).Quasicategory]
  [(operadAlgebras pO' q : SSet.{u}).Quasicategory]

/-- The free functor is a LEFT adjoint of restriction. Catches the cofree (right adjoint) functor.
Catalogue: qt-con-free-algebra-functor. -/
theorem FreeAlgebraFunctor.isLeftAdjoint (F : FreeAlgebraFunctor f pO' q) :
    Nonempty (Bicategory.Adjunction F.free (ObjectProperty.homMk F.restrict)) :=
  ⟨F.adj⟩

/-- The restriction is determined by `f` (it is precomposition with `f`): any two free algebra
functors along `f` have the same right adjoint. Catches a restriction left as free data.
Catalogue: qt-con-free-algebra-functor. -/
theorem FreeAlgebraFunctor.restrict_eq (F G : FreeAlgebraFunctor f pO' q) :
    F.restrict = G.restrict :=
  (cancel_mono (operadAlgebras (f ≫ pO') q).ι).1 (F.restrict_ι.trans G.restrict_ι.symm)

end Free

/-- Restriction along `𝟙 : O'^⊗ ⟶ O'^⊗` leaves the underlying functor `O'^⊗ ⟶ V^⊗` of an algebra
unchanged (restriction is precomposition with `f`). Catches restriction along a different map.
Catalogue: qt-con-free-algebra-functor. -/
theorem FreeAlgebraFunctor.restrict_id {O' V : SSet.{u}} {pO' : O' ⟶ finPointedNerve.{u}}
    {q : V ⟶ finPointedNerve.{u}} [(operadAlgebras (𝟙 O' ≫ pO') q : SSet.{u}).Quasicategory]
    [(operadAlgebras pO' q : SSet.{u}).Quasicategory] (F : FreeAlgebraFunctor (𝟙 O') pO' q) :
    F.restrict ≫ (operadAlgebras (𝟙 O' ≫ pO') q).ι ≫ pullback.fst _ _ =
      (operadAlgebras pO' q).ι ≫ pullback.fst _ _ := by
  rw [reassoc_of% F.restrict_ι, relativeFunctorSpace.precomp, pullback.lift_fst, pre_id,
    NatTrans.id_app, Category.comp_id]

/-- Agreement with the library's colimits: `X ⊗ A` is the apex of a colimit (not limit) cocone
of the constant diagram at `A`. Catches the cotensor `A^X`.
Catalogue: qt-con-tensoring-of-commutative-algebras-over-spaces. -/
theorem IsSpaceTensor.exists_colimitCocone {V : SSet.{u}} {q : V ⟶ finPointedNerve.{u}}
    {X : SSet.{u}} [X.KanComplex] {A s : (commAlgebraObjects q) _⦋0⦌} (h : IsSpaceTensor q X A s) :
    ∃ c : (coconeSpace (const (X := X) A)) _⦋0⦌, coconeApex c = s ∧ IsColimitCocone c :=
  h

/-- Uniqueness: two tensors `X ⊗ A` are joined by an edge in each direction (both are initial
cocones). Catches the colimit condition dropped (any cocone apex).
Catalogue: qt-con-tensoring-of-commutative-algebras-over-spaces. -/
theorem IsSpaceTensor.exists_edges {V : SSet.{u}} {q : V ⟶ finPointedNerve.{u}}
    {X : SSet.{u}} [X.KanComplex] {A s s' : (commAlgebraObjects q) _⦋0⦌} (h : IsSpaceTensor q X A s)
    (h' : IsSpaceTensor q X A s') :
    (∃ e : (commAlgebraObjects q) _⦋1⦌,
        (commAlgebraObjects q).δ 1 e = s ∧ (commAlgebraObjects q).δ 0 e = s') ∧
      ∃ e : (commAlgebraObjects q) _⦋1⦌,
        (commAlgebraObjects q).δ 1 e = s' ∧ (commAlgebraObjects q).δ 0 e = s := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', rfl, hc'⟩ := h'
  have key : ∀ {a b : (coconeSpace (const (X := X) A)) _⦋0⦌}, IsColimitCocone a →
      ∃ e : (commAlgebraObjects q) _⦋1⦌, (commAlgebraObjects q).δ 1 e = coconeApex a ∧
        (commAlgebraObjects q).δ 0 e = coconeApex b := fun {a b} ha => by
    obtain ⟨w⟩ := nonempty_of_trivialFibrations (ha b)
    obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace w
    exact ⟨(pullback.snd _ _ : coconeSpace (const (X := X) A) ⟶ commAlgebraObjects q).app _ e,
      by rw [coconeApex, ← h1, δ_naturality_apply], by rw [coconeApex, ← h0, δ_naturality_apply]⟩
  exact ⟨key hc, key hc'⟩

/-- Degenerate case: for `X` with no vertices, `s ≃ ∅ ⊗ A` iff `s` is initial in `CAlg(V)`.
Catches a cone (limit) convention, under which `∅ ⊗ A` would be final.
Catalogue: qt-con-tensoring-of-commutative-algebras-over-spaces. -/
theorem isSpaceTensor_iff_isHomInitial_of_isEmpty {V : SSet.{u}} (q : V ⟶ finPointedNerve.{u})
    (X : SSet.{u}) [X.KanComplex] [IsEmpty (X _⦋0⦌)] (A s : (commAlgebraObjects q) _⦋0⦌) :
    IsSpaceTensor q X A s ↔ IsHomInitial (commAlgebraObjects q) s := by
  have : IsIso (pullback.snd _ _ : coconeSpace (const (X := X) A) ⟶ _) := by
    have : IsIso (lift ((ihom X).map ((commAlgebraObjects q).evVertex 0))
        ((ihom X).map ((commAlgebraObjects q).evVertex 1))) :=
      isIso_of_isTerminal (isTerminalIhomOfIsEmpty _ _)
        (isTerminalTensor (isTerminalIhomOfIsEmpty _ _) (isTerminalIhomOfIsEmpty _ _)) _
    infer_instance
  let e := asIso (pullback.snd _ _ : coconeSpace (const (X := X) A) ⟶ _)
  constructor
  · rintro ⟨c, rfl, hc⟩
    exact isHomInitial_of_iso e hc
  · intro hs
    refine ⟨e.inv.app _ s, ?_, ?_⟩
    · exact e.inv_hom_id_app_apply _ s
    · have := isHomInitial_of_iso e.symm hs
      exact this

section Fiber

variable {P M : SSet.{u}} {uP : P ⟶ M} {a : M _⦋0⦌} {ε : Augmentation uP a}

/-- The corners of the fibre square at `B` are `ideal B` at `(0, 0)`, `uP(B)` at `(0, 1)` and
`A` at `(1, 1)`: the square is taken in `M` over the given augmentation `ε_B : uP(B) → A`. Catches
the fibre read at another corner and an augmentation not from `uP` to `A`.
Catalogue: qt-con-the-fiber-functor-f-sp-calg-a-mod-a. -/
theorem AugmentationIdealFiberSquare.corners (I : AugmentationIdealFiberSquare uP a ε)
    (B : P _⦋0⦌) :
    I.square.app _ (B, fiberSquareVertex 0 0) = I.ideal.app _ B ∧
      I.square.app _ (B, fiberSquareVertex 0 1) = uP.app _ B ∧
      I.square.app _ (B, fiberSquareVertex 1 1) = a := by
  have h₀ := congrArg (fun φ => φ.app _ B) I.square_fiber
  have h₁ := congrArg (fun φ => φ.app _ (B, stdSimplex.obj₀Equiv.symm 0)) I.square_augmentation
  have h₂ := congrArg (fun φ => φ.app _ (B, stdSimplex.obj₀Equiv.symm 1)) I.square_augmentation
  have e₀ := congrArg (fun φ => φ.app _ B) ε.hom_zero
  have e₁ := congrArg (fun φ => φ.app _ B) ε.hom_one
  simp only [NatTrans.comp_app_apply, const_app_zero'] at h₀ h₁ h₂ e₀ e₁
  exact ⟨h₀, h₁.trans e₀, h₂.trans e₁⟩

/-- Agreement with the source: `F'(X)` is the fibre in `M` of the augmentation `ε` at `Ω^∞X` (the
`(0, 0)` entry of `X`): the corner of a pullback square in `M` over `ε_{Ω^∞X}` with a zero corner.
Catches an off-diagonal (final) or shifted entry read in place of `Ω^∞`.
Catalogue: qt-con-the-fiber-functor-f-sp-calg-a-mod-a. -/
theorem AugmentationIdealFiberSquare.fiberFunctor_isFiber
    (I : AugmentationIdealFiberSquare uP a ε)
    (E : (stabilization P : SSet.{u}) _⦋0⦌) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ M, σ.app _ (fiberSquareVertex 0 0) = I.fiberFunctor.app _ E ∧
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
        lift (const ((stabilizationOmegaInfty P).app _ E)) (𝟙 Δ[1]) ≫ ε.hom ∧
      IsZeroVertex M (σ.app _ (fiberSquareVertex 1 0)) ∧
      IsPullbackSquareOf M (squareTriangle σ 0) (squareTriangle σ 1) := by
  refine ⟨lift (const ((stabilizationOmegaInfty P).app _ E)) (𝟙 _) ≫ I.square, ?_, ?_, ?_,
    I.isPullback _⟩
  · rw [NatTrans.comp_app_apply, lift_const_app]
    exact (I.corners ((stabilizationOmegaInfty P).app _ E)).1
  · rw [← I.square_augmentation, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [NatTrans.comp_app_apply, lift_const_app]
    exact I.isZero_corner ((stabilizationOmegaInfty P).app _ E)

/-- `F'(X)` is the first corner of a pullback square in `M` with a zero corner. -/
theorem AugmentationIdealFiberSquare.exists_pullback_fiberFunctor
    (I : AugmentationIdealFiberSquare uP a ε) (E : (stabilization P : SSet.{u}) _⦋0⦌) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ M, IsPullbackSquareOf M (squareTriangle σ 0) (squareTriangle σ 1) ∧
      IsZeroVertex M (σ.app _ (fiberSquareVertex 1 0)) ∧
      σ.app _ (fiberSquareVertex 0 0) = I.fiberFunctor.app _ E := by
  obtain ⟨σ, h₀, -, hz, hp⟩ := I.fiberFunctor_isFiber E
  exact ⟨σ, hp, hz, h₀⟩

end Fiber

private lemma of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (Opposite.op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- Every object `(X, F)` of `Alg_{O'/O''}(C)^⊗` has `F` carrying inert edges of `O'^⊗` to inert
edges of `C^⊗` (an algebra, not an arbitrary functor). Catches the inert condition dropped.
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
theorem relativeAlgebraOperad.inert {O O' O'' C : SSet.{u}} {B : O' ⊗ O ⟶ O''} {q : C ⟶ O''}
    {pO' : O' ⟶ finPointedNerve.{u}} {pO'' : O'' ⟶ finPointedNerve.{u}}
    (v : (relativeAlgebraOperad B q pO' pO'' : SSet.{u}) _⦋0⦌) (e : O' _⦋1⦌)
    (he : IsInertOver pO' e) :
    IsInertOver (q ≫ pO'')
      ((mapOfVertex ((pullback.fst _ _ : relativeAlgebraFamily B q ⟶ _).app _ v.1)).app _ e) :=
  of_mem_largestWith v.2 e he

/-- The fibre over `X ∈ O^⊗` consists of functors over `B(-, X)`: the `O''`-image of the functor
of an object is `curry B` of its image in `O^⊗`. Catches the bifunctor's factors swapped.
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
theorem relativeAlgebraOperad.over {O O' O'' C : SSet.{u}} {B : O' ⊗ O ⟶ O''} {q : C ⟶ O''}
    (pO' : O' ⟶ finPointedNerve.{u}) (pO'' : O'' ⟶ finPointedNerve.{u}) :
    (relativeAlgebraOperad B q pO' pO'').ι ≫ pullback.fst _ _ ≫ (ihom O').map q =
      relativeAlgebraOperad.proj B q pO' pO'' ≫ curry B := by
  rw [pullback.condition, relativeAlgebraOperad.proj, Category.assoc]

/-- Degenerate case: over an `O^⊗` with no vertices, `Alg_{O'/O''}(C)^⊗` has no objects.
Catches a family not fibred over `O^⊗`.
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
theorem relativeAlgebraOperad.isEmpty {O O' O'' C : SSet.{u}} (B : O' ⊗ O ⟶ O'') (q : C ⟶ O'')
    (pO' : O' ⟶ finPointedNerve.{u}) (pO'' : O'' ⟶ finPointedNerve.{u}) [IsEmpty (O _⦋0⦌)] :
    IsEmpty ((relativeAlgebraOperad B q pO' pO'' : SSet.{u}) _⦋0⦌) :=
  ⟨fun x => isEmptyElim ((relativeAlgebraOperad.proj B q pO' pO'').app _ x)⟩

/-- Converse membership: an object `(F, X)` of the family whose `F` carries inert edges to inert
edges lies in `Alg_{O'/O''}(C)^⊗`. Catches a strengthened predicate (too few objects).
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
theorem relativeAlgebraOperad.mem {O O' O'' C : SSet.{u}} {B : O' ⊗ O ⟶ O''} {q : C ⟶ O''}
    {pO' : O' ⟶ finPointedNerve.{u}} {pO'' : O'' ⟶ finPointedNerve.{u}}
    (v : (relativeAlgebraFamily B q) _⦋0⦌) (hv : ∀ e : O' _⦋1⦌, IsInertOver pO' e →
      IsInertOver (q ≫ pO'')
        ((mapOfVertex ((pullback.fst _ _ : relativeAlgebraFamily B q ⟶ _).app _ v)).app _ e)) :
    v ∈ (relativeAlgebraOperad B q pO' pO'').obj (Opposite.op ⦋0⦌) := by
  simp only [relativeAlgebraOperad, Subcomplex.largestWith, Subfunctor.sSup_obj,
    Set.sSup_eq_sUnion, Set.mem_sUnion]
  refine ⟨_, ⟨Subcomplex.ofSimplex v, fun s hs => ?_, rfl⟩, Subcomplex.mem_ofSimplex_obj v⟩
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
  exact hv

section Pushforward

variable {C : SSet.{u}} {q : C ⟶ lmNerve.{u}} (A : LeftTensorAction q)

/-- Degenerate case: if `α(m) = n` nothing is tensored on and `α_! = id`.
Catalogue: qt-con-explicit-formula-for-the-pushforward-functor-along-a-morphis. -/
theorem LeftTensorAction.pushforward_top (c : Fin 1 → (lmAlgebraFiber q) _⦋0⦌) :
    A.pushforward (m := 0) (n := 1) ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ c = 𝟙 _ :=
  rfl

/-- `α(m) = 0`, `n = 2`: `α_!(M) = C_1 ⊗ (C_2 ⊗ M)`, `C_2` acting first. Catches the factors in
the opposite order and the range `C_{α(m)+2}, …` (off by one).
Catalogue: qt-con-explicit-formula-for-the-pushforward-functor-along-a-morphis. -/
theorem LeftTensorAction.pushforward_bottom (c : Fin 2 → (lmAlgebraFiber q) _⦋0⦌) :
    A.pushforward (m := 0) (n := 2) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ c =
      A.tensorLeft (c 1) ≫ A.tensorLeft (c 0) ≫ 𝟙 _ :=
  rfl

/-- `α(m) = 1`, `n = 2`: only `C_2` acts, `α_! = C_2 ⊗ -`. Catches `C_1, …, C_{α(m)}` used in
place of `C_{α(m)+1}, …, C_n`.
Catalogue: qt-con-explicit-formula-for-the-pushforward-functor-along-a-morphis. -/
theorem LeftTensorAction.pushforward_mid (c : Fin 2 → (lmAlgebraFiber q) _⦋0⦌) :
    A.pushforward (m := 0) (n := 2) ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ c =
      A.tensorLeft (c 1) ≫ 𝟙 _ :=
  rfl

end Pushforward

namespace MonadModuleSanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The map out of the empty simplicial set. -/
abbrev fromEmpty (X : SSet.{u}) : emptySSet.{u} ⟶ X := fromIsEmpty _ X

/-- A simplicial set with no simplices is a quasi-category (no horns to fill). -/
instance quasicategory_of_isEmpty (X : SSet.{u}) [∀ n, IsEmpty (X.obj n)] : X.Quasicategory :=
  ⟨fun _ i σ₀ _ _ => isEmptyElim (σ₀.app _ (horn.face i 0 (by rintro rfl; omega)))⟩

instance isEmpty_fiber_fromEmpty {S : SSet.{u}} (s : S _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((fiber (fromEmpty S) s).obj n) :=
  ⟨fun x => isEmptyElim ((pullback.fst _ _ : fiber (fromEmpty S) s ⟶ _).app n x)⟩

/-- `Fun(O, V)` has no simplices when `O` has a vertex and `V` has none. -/
theorem isEmpty_ihom {O V : SSet.{u}} (o : O _⦋0⦌) [∀ n, IsEmpty (V.obj n)]
    (n : SimplexCategoryᵒᵖ) : IsEmpty (((ihom O).obj V).obj n) := by
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  exact ⟨fun x => isEmptyElim ((uncurry (yonedaEquiv.symm x)).app _
    (show (O ⊗ Δ[n]) _⦋0⦌ from (o, stdSimplex.obj₀Equiv.symm 0)))⟩

/-- `Alg_{Comm}(∅) = ∅` (there is no functor `N(Fin∗) ⟶ ∅`). -/
instance isEmpty_operadAlgebras (p : finPointedNerve.{u} ⟶ finPointedNerve.{u})
    (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((operadAlgebras p (fromEmpty finPointedNerve.{u}) : SSet.{u}).obj n) :=
  ⟨fun x => (isEmpty_ihom (finStarVertex 0) n).false
    (((operadAlgebras p _).ι ≫ pullback.fst _ _).app n x)⟩

/-- Degenerate witness: the free algebra functor along `𝟙 : Comm^⊗ ⟶ Comm^⊗` valued in the empty
`V = ∅ ⟶ N(Fin∗)`: both algebra ∞-categories are empty, `free = restrict = 𝟙`. -/
def freeAlgebraFunctorEmpty :
    FreeAlgebraFunctor (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})
      (fromEmpty finPointedNerve.{u}) where
  restrict := 𝟙 _
  restrict_ι := ext_of_isEmpty _ _
  free := 𝟙 _
  adj := Bicategory.Adjunction.id _

/-- Degenerate witness: the augmentation ideal on the empty `P = ∅`, valued in `M = Δ[0]`, with
the empty augmentation. -/
def augmentationIdealEmpty :
    AugmentationIdealFiberSquare (fromEmpty Δ[0]) (stdSimplex.obj₀Equiv.{u}.symm 0)
      ⟨fromIsEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _⟩ where
  ideal := fromEmpty _
  square := fromIsEmpty _ _
  square_fiber := ext_of_isEmpty _ _
  square_augmentation := ext_of_isEmpty _ _
  isZero_corner B := isEmptyElim B
  isPullback B := isEmptyElim B

/-- Degenerate witness: the action of the empty left-tensoring `∅ ⟶ LM^⊗` (`C_a = C_m = ∅`). -/
def leftTensorActionEmpty : LeftTensorAction (fromEmpty lmNerve.{u}) where
  pair := fromIsEmpty _ _
  act := fromIsEmpty _ _
  transport_fst := ⟨fromIsEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _,
    fun a => isEmptyElim a⟩
  transport_snd := ⟨fromIsEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _,
    fun a => isEmptyElim a⟩
  transport_act := ⟨fromIsEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _, ext_of_isEmpty _ _,
    fun a => isEmptyElim a⟩

section Slice

variable {C : Type (u + 1)} [Category.{u} C] (A : C)

/-- Padding a morphism with identities. -/
theorem comp_id_eq_id_comp_comp_id {X Y : C} (f : X ⟶ Y) : f ≫ 𝟙 Y = 𝟙 X ≫ f ≫ 𝟙 Y := by
  simp only [Category.comp_id, Category.id_comp]

/-- Padding a morphism with identities. -/
theorem id_comp_eq_id_comp_comp_id {X Y : C} (f : X ⟶ Y) : 𝟙 X ≫ f = 𝟙 X ≫ f ≫ 𝟙 Y := by
  simp only [Category.comp_id]

/-- Each `B ∈ C_{/A}` gives its augmentation arrow `B.hom : B → A`. -/
def augmentationArrows : Over A ⥤ ComposableArrows C 1 where
  obj B := ComposableArrows.mk₁ B.hom
  map {X Y} f := ComposableArrows.homMk₁ f.left (𝟙 A)
    (show X.hom ≫ 𝟙 A = f.left ≫ Y.hom from (Category.comp_id _).trans (Over.w f).symm)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl (Category.id_comp _).symm

/-- The functor `C_{/A} × [1] ⥤ C`, `(B, 0) ↦ B`, `(B, 1) ↦ A`, `(B, 0 ≤ 1) ↦ B.hom`. -/
def augmentationFunctor : Over A × Fin 2 ⥤ C :=
  Functor.uncurry.obj (augmentationArrows A)

/-- The nerve of `augmentationFunctor`, a map `N(C_{/A}) × Δ¹ ⟶ N(C)`. -/
def augmentationHom : nerve (Over A) ⊗ Δ[1] ⟶ nerve C where
  app _ := ↾fun x =>
    x.1.prod' (stdSimplex.objEquiv x.2).toOrderHom.monotone.functor ⋙ augmentationFunctor A
  naturality _ _ _ := rfl

/-- The augmentation of the slice `C_{/A}`, read on nerves: the transformation from the forgetful
functor `C_{/A} → C` to the constant functor at `A` whose component at `B` is `B.hom : B → A`. -/
def augmentationOver :
    Augmentation (nerveMap (Over.forget A)) (ComposableArrows.mk₀ A) where
  hom := augmentationHom A
  hom_zero := by
    ext m x
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    exact comp_id_eq_id_comp_comp_id _
  hom_one := by
    ext m x
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
    exact comp_id_eq_id_comp_comp_id _

/-- Non-degeneracy: the edge of `augmentationOver` at `B` is the augmentation `B.hom` itself
(for `CRing_{/ℤ}`, `ℤ[x] → ℤ`, `x ↦ 0`, for instance, which is not an identity). -/
theorem augmentationOver_edge (B : Over A) :
    (augmentationOver A).hom.app (Opposite.op ⦋1⦌)
        (show (nerve (Over A) ⊗ Δ[1]) _⦋1⦌ from
          (ComposableArrows.mk₁ (𝟙 B), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      ComposableArrows.mk₁ B.hom := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact id_comp_eq_id_comp_comp_id B.hom

end Slice

/-- The augmentation `B → ℤ` of commutative rings over `ℤ`: the discrete shadow of the
augmentation of `CAlg_{/A}` (Lurie, Higher Algebra, §7.3.4) at `A = ℤ`, on the nerve of the slice
`CRing_{/ℤ}`, from the forgetful functor to `CRing` to the constant functor at `ℤ`. -/
def commRingAugmentation :
    Augmentation (nerveMap (Over.forget (CommRingCat.of ℤ)))
      (ComposableArrows.mk₀ (CommRingCat.of ℤ)) :=
  augmentationOver (CommRingCat.of ℤ)

end MonadModuleSanity

end SSet

/-- The identity `A → A` satisfies (∗).
Catalogue: qt-def-condition-on-a-ring-homomorphism-centrality-preserving. -/
theorem RingHom.isCentralityPreserving_id (A : Type*) [Ring A] :
    (RingHom.id A).IsCentralityPreserving := by
  rw [RingHom.IsCentralityPreserving, RingHom.coe_id, Set.range_id, Set.centralizer_univ]

/-- Characterisation: (∗) implies `φ(Z(A)) ⊆ Z(B)`.
Catalogue: qt-def-condition-on-a-ring-homomorphism-centrality-preserving. -/
theorem RingHom.IsCentralityPreserving.map_center {A B : Type*} [Ring A] [Ring B] {φ : A →+* B}
    (h : φ.IsCentralityPreserving) {z : A} (hz : z ∈ Set.center A) : φ z ∈ Set.center B := by
  rw [← h, Set.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  rw [← map_mul, ← map_mul, (Semigroup.mem_center_iff.mp hz a)]

/-- Non-instance: the unit `ℤ → M₂(ℤ)` fails (∗): every matrix commutes with the scalars, but
`E₁₂` is not central. Catches (∗) weakened to `φ(Z(A)) ⊆ Z(B)` or to `Z(B) ⊆ Z(φ)`.
Catalogue: qt-def-condition-on-a-ring-homomorphism-centrality-preserving. -/
theorem RingHom.not_isCentralityPreserving_intCast :
    ¬ (Int.castRingHom (Matrix (Fin 2) (Fin 2) ℤ)).IsCentralityPreserving := by
  intro h
  have hb : !![(0 : ℤ), 1; 0, 0] ∈ Set.center (Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [← h, Set.mem_centralizer_iff]
    rintro _ ⟨n, rfl⟩
    exact Int.cast_comm n _
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0)
    (Semigroup.mem_center_iff.mp hb !![0, 0; 1, 0])
  simp only [Fin.isValue, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, zero_smul, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, one_smul,
    Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, zero_add, zero_ne_one] at this
