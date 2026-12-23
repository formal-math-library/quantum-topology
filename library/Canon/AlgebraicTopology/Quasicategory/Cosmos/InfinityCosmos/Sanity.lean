import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe v u

open CategoryTheory MonoidalCategory Limits Simplicial SimplicialCategory Opposite
  HomotopicalAlgebra InfinityCosmos

namespace InfinityCosmosSanity

/-- The empty simplicial set, the bottom subcomplex of `Δ⁰`. -/
abbrev emptySSet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet

/-- The empty simplicial set has no simplices. -/
theorem emptySSet_false {n : SimplexCategoryᵒᵖ} (x : emptySSet.{u}.obj n) : False := by
  obtain ⟨_, h⟩ := x
  simp at h

/-- The inclusion `∅ ⟶ Δ⁰`. -/
abbrev emptyToPoint : emptySSet.{u} ⟶ Δ[0] := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι

/-- The vertex of `Δ⁰`. -/
noncomputable abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- The exponential `K^∅` is terminal: `∅ × L` has no simplices. -/
def isTerminalIhomEmpty (K : SSet.{u}) : IsTerminal ((ihom emptySSet.{u}).obj K) :=
  IsTerminal.ofUniqueHom
    (fun L ↦ MonoidalClosed.curry
      { app _ := ↾fun x ↦ (emptySSet_false x.1).elim
        naturality _ _ _ := by ext x; exact (emptySSet_false x.1).elim })
    fun _ _ ↦ MonoidalClosed.uncurry_injective (by ext _ x; exact (emptySSet_false x.1).elim)

open SSet.modelCategoryQuillen in
/-- Being a Kan complex is invariant under isomorphism. -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.KanComplex X] :
    SSet.KanComplex Y :=
  have : Fibration e.inv := ⟨by rw [fibrations_eq]; exact MorphismProperty.rlp_of_isIso _ _⟩
  isFibrant_of_fibration e.inv

open SSet.modelCategoryQuillen in
/-- A terminal simplicial set is a Kan complex. -/
theorem kanComplex_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) : SSet.KanComplex T := by
  have : IsIso (terminal.from T) := isIso_of_isTerminal hT terminalIsTerminal _
  infer_instance

/-- Being a quasi-category is invariant under isomorphism. -/
theorem quasicategory_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory X] :
    SSet.Quasicategory Y :=
  ⟨fun _ _ σ₀ h0 hn ↦ by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling' (σ₀ ≫ e.inv) h0 hn
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩⟩

/-- `Δ[1]`, the nerve of `[1]`, is a quasi-category. -/
instance : SSet.Quasicategory (Δ[1] : SSet.{u}) :=
  quasicategory_of_iso (SSet.stdSimplex.isoNerve 1).symm

/-- The point `𝟙_ SSet` is a Kan complex. -/
instance : SSet.KanComplex (𝟙_ SSet.{u}) :=
  kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit

/-- The point as a quasi-category. -/
abbrev qUnit : SSet.QCat.{u} := ⟨𝟙_ SSet, inferInstance⟩

/-- `Δ[1]` is not a Kan complex: the horn `Λ[2, 0]` with faces `0 → 1` and `0 → 0` has no
filler. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  rw [SSet.KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = SSet.stdSimplex.δ 1 ≫ 𝟙 Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : SSet.horn.IsCompatible f := by
    refine (SSet.horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Degenerate case: an enriched limit of an empty diagram has every functor space `Fun(X, t)`
terminal (not merely one vertex). Catalogue: ht-def-simplicially-enriched-limit. -/
theorem isTerminal_sHom_of_isEnrichedLimit {J : Type*} [Category J] [IsEmpty J] {F : J ⥤ C}
    (c : Cone F) (h : IsEnrichedLimit c) (X : C) : Nonempty (IsTerminal (sHom X c.pt)) :=
  ⟨isLimitEquivIsTerminalOfIsEmpty _ _ (h.isLimit_eCoyoneda X).some⟩

/-- Degenerate case: the cotensor `A^∅` by the empty simplicial set is an enriched terminal
object, every `Fun(X, A^∅) ≅ Fun(X, A)^∅` being terminal.
Catalogue: ht-def-cotensor-power-object-simplicially-enriched-limit. -/
theorem isTerminal_sHom_cotensor_empty {A : C} (P : SimplicialCategory.Cotensor emptySSet.{v} A)
    (X : C) : Nonempty (IsTerminal (sHom X P.obj)) :=
  ⟨(isTerminalIhomEmpty _).ofIso (P.homIso X).symm⟩

/-- Degenerate case: the cotensor by the point `𝟙_ SSet` has the functor spaces of `A`.
Catalogue: ht-def-cotensor-power-object-simplicially-enriched-limit. -/
theorem nonempty_sHom_cotensor_unit_iso {A : C} (P : SimplicialCategory.Cotensor (𝟙_ SSet.{v}) A)
    (X : C) : Nonempty (sHom X P.obj ≅ sHom X A) :=
  ⟨P.homIso X ≪≫ (MonoidalClosed.unitNatIso.app (sHom X A)).symm⟩

/-- Degenerate case: identities are equivalences. Catalogue:
ht-def-equivalence-of-categories-in-an-cosmos. -/
theorem isEquivalence_id (A : C) : IsEquivalence (𝟙 A) := fun X =>
  ⟨𝟙 _, by simp only [eHomWhiskerLeft_id, Category.comp_id]; exact ⟨Iso.refl _⟩,
    by simp only [eHomWhiskerLeft_id, Category.comp_id]; exact ⟨Iso.refl _⟩⟩

/-- Non-instance: with no isofibrations, an identity (an equivalence) is not a trivial fibration.
Catalogue: ht-def-trivial-fibration-in-an-cosmos. -/
theorem not_isTrivialFibration_id_of_fibrations_eq_bot [CategoryWithFibrations C]
    (h : fibrations C = ⊥) (A : C) : ¬ IsTrivialFibration (𝟙 A) := by
  intro hA
  have := hA.1.mem
  rw [h] at this
  exact this

/-- Non-instance: `K≃` inherits the isofibrations of `C`; when `C` has none, no identity of `K≃`
is an isofibration. Catalogue: ht-con-cosmos-of-discrete-categories. -/
theorem not_fibration_id_discreteObject_of_fibrations_eq_bot [CategoryWithFibrations C]
    (h : fibrations C = ⊥) (A : DiscreteObject C) : ¬ Fibration (𝟙 A) := by
  intro hA
  have : fibrations C (𝟙 A.obj) := hA.mem
  rw [h] at this
  exact this

/-- Characterisation: in a cartesian closed ∞-cosmos `Fun(A, B) ≅ Fun(1, B^A)`: the functor space
is the underlying quasi-category of the exponential. Catalogue: ht-def-cartesian-closed-cosmos. -/
theorem nonempty_sHom_iso_sHom_unit_ihom [CategoryWithFibrations C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] [IsCartesianClosed C] (A B : C) :
    Nonempty (sHom A B ≅ sHom (𝟙_ C) ((ihom A).obj B)) := by
  let h := ((IsCartesianClosed.isEnrichedLimit_prod A ((ihom A).obj B)).isLimit_eCoyoneda
    (A ⊗ 𝟙_ C)).some
  have := IsCartesianClosed.isIso_uncurry A (𝟙_ C) B h
  refine ⟨?_ ≪≫ (asIso (tensorLeftSHom A h ≫
    eHomWhiskerLeft SSet (A ⊗ 𝟙_ C) ((ihom.ev A).app B))).symm⟩
  exact
    { hom := eHomWhiskerRight SSet (ρ_ A).hom B
      inv := eHomWhiskerRight SSet (ρ_ A).inv B
      hom_inv_id := by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]
      inv_hom_id := by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id]; rfl }

/-- `(K^co)^co = K`, `Fun_{co co}(A, B) ≅ Fun(A, B)` as `(−)^op` is an involution.
Catalogue: ht-def-dual-opposite-cosmos. -/
theorem nonempty_sHom_co_co_iso (A B : C) :
    Nonempty (sHom (C := Co (Co C)) A B ≅ sHom A B) :=
  ⟨SSet.opFunctorCompOpFunctorIso.app (sHom A B)⟩

/-- Edges reverse in `K^co`: the target `d⁰` of an edge of `Fun_co(A, B)` is its source `d¹` in
`Fun(A, B)`. Catalogue: ht-def-dual-opposite-cosmos. -/
theorem co_δ_zero {A B : C} (e : (sHom (C := Co C) A B) _⦋1⦌) :
    SSet.opObjEquiv (X := sHom A B) ((sHom (C := Co C) A B).δ 0 e) =
      (sHom A B).δ 1 (SSet.opObjEquiv (X := sHom A B) e) := by
  have h := SSet.op_δ (sHom A B) 0 e
  exact congrArg SSet.opObjEquiv h

section TensorLeft

open CartesianMonoidalCategory

variable [CartesianMonoidalCategory C]

/-- The first component of `A × −` on functor spaces is the constant vertex `fst`. -/
theorem tensorLeftSHom_fst (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) (fst A Z) =
      toUnit _ ≫ eHomEquiv SSet (fst A X) :=
  h.fac _ ⟨.left⟩

/-- The second component of `A × −` on functor spaces is precomposition with `snd`. -/
theorem tensorLeftSHom_snd (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) (snd A Z) =
      eHomWhiskerRight SSet (snd A X) Z :=
  h.fac _ ⟨.right⟩

/-- `A × −` on functor spaces is the unique map with the two components above. -/
theorem tensorLeftSHom_eq (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z))))
    (m : sHom X Z ⟶ sHom (A ⊗ X) (A ⊗ Z))
    (h₁ : m ≫ eHomWhiskerLeft SSet (A ⊗ X) (fst A Z) = toUnit _ ≫ eHomEquiv SSet (fst A X))
    (h₂ : m ≫ eHomWhiskerLeft SSet (A ⊗ X) (snd A Z) = eHomWhiskerRight SSet (snd A X) Z) :
    tensorLeftSHom A h = m := by
  symm
  apply h.hom_ext
  rintro ⟨⟨⟩⟩
  · exact h₁.trans (tensorLeftSHom_fst A h).symm
  · exact h₂.trans (tensorLeftSHom_snd A h).symm

omit [CartesianMonoidalCategory C] in
/-- Post-whiskering the vertex `g` of `Fun(X, Y)` by `h` gives the vertex `g ≫ h`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Y' : C} (g : X ⟶ Y) (h : Y ⟶ Y') :
    eHomEquiv SSet g ≫ eHomWhiskerLeft SSet X h = eHomEquiv SSet (g ≫ h) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, tensorHom_def', unitors_inv_equal]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

omit [CartesianMonoidalCategory C] in
/-- Pre-whiskering the vertex `g` of `Fun(X', Y)` by `f` gives the vertex `f ≫ g`. -/
theorem eHomEquiv_comp_eHomWhiskerRight {X X' Y : C} (f : X ⟶ X') (g : X' ⟶ Y) :
    eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Y = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]

/-- `A × −` on functor spaces sends the vertex `g` to the vertex `A × g`. -/
theorem eHomEquiv_comp_tensorLeftSHom (A : C) {X Z : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z))))
    (g : X ⟶ Z) :
    eHomEquiv SSet g ≫ tensorLeftSHom A h = eHomEquiv SSet (A ◁ g) := by
  apply h.hom_ext
  rintro ⟨⟨⟩⟩
  · have key : (eHomEquiv SSet g ≫ tensorLeftSHom A h) ≫ eHomWhiskerLeft SSet (A ⊗ X) (fst A Z) =
        eHomEquiv SSet (A ◁ g) ≫ eHomWhiskerLeft SSet (A ⊗ X) (fst A Z) := by
      rw [Category.assoc, tensorLeftSHom_fst, eHomEquiv_comp_eHomWhiskerLeft, whiskerLeft_fst,
        ← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _), Category.id_comp]
    exact key
  · have key : (eHomEquiv SSet g ≫ tensorLeftSHom A h) ≫ eHomWhiskerLeft SSet (A ⊗ X) (snd A Z) =
        eHomEquiv SSet (A ◁ g) ≫ eHomWhiskerLeft SSet (A ⊗ X) (snd A Z) := by
      rw [Category.assoc, tensorLeftSHom_snd, eHomEquiv_comp_eHomWhiskerLeft,
        eHomEquiv_comp_eHomWhiskerRight, whiskerLeft_snd]
    exact key

/-- Characterisation: the canonical map `Fun(X, Y^A) ⟶ Fun(A × X, Y)` of the enriched two-variable
adjunction acts on vertices by `uncurry` (so its inverse, in a cartesian closed ∞-cosmos, acts by
`curry`). Catalogue: ht-def-cartesian-closed-cosmos. -/
theorem eHomEquiv_comp_uncurry [MonoidalClosed C] (A : C) {X Y : C}
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone
      (BinaryFan.mk (fst A ((ihom A).obj Y)) (snd A ((ihom A).obj Y)))))
    (g : X ⟶ (ihom A).obj Y) :
    eHomEquiv SSet g ≫ tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) ((ihom.ev A).app Y) =
      eHomEquiv SSet (MonoidalClosed.uncurry g) := by
  rw [← Category.assoc, eHomEquiv_comp_tensorLeftSHom, eHomEquiv_comp_eHomWhiskerLeft,
    MonoidalClosed.uncurry_eq]

end TensorLeft

end General

section SSet

/-- Test (empty product): in `sSet`, `Δ⁰` with the empty cone is a simplicially enriched limit,
`sSet(X, Δ⁰) ≅ Δ⁰`. Catalogue: ht-def-simplicially-enriched-limit. -/
theorem isEnrichedLimit_asEmptyCone_stdSimplex_zero :
    IsEnrichedLimit (asEmptyCone (Δ[0] : SSet.{u})) where
  isLimit := ⟨(isLimitEquivIsTerminalOfIsEmpty _ _).symm SSet.stdSimplex.isTerminalObj₀⟩
  isLimit_eCoyoneda X := ⟨(isLimitEquivIsTerminalOfIsEmpty _ _).symm
    (IsTerminal.ofUniqueHom
      (fun K => (MonoidalClosed.curry (SSet.stdSimplex.isTerminalObj₀.from (X ⊗ K)) :
        K ⟶ (ihom X).obj Δ[0]))
      (fun K (_ : K ⟶ (ihom X).obj Δ[0]) =>
        MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))⟩

/-- Non-instance: `∅ ⟶ Δ⁰` is not an equivalence of `sSet`: `Fun(Δ⁰, ∅)` has no vertex.
Catalogue: ht-def-equivalence-of-categories-in-an-cosmos. -/
theorem not_isEquivalence_emptyToPoint : ¬ IsEquivalence emptyToPoint.{u} := by
  intro h
  obtain ⟨g, -, -⟩ := h Δ[0]
  exact emptySSet_false (((homEquiv' (C := SSet.{u}) Δ[0] emptySSet).symm
    (g.app (op ⦋0⦌) (homEquiv' (C := SSet.{u}) Δ[0] Δ[0] (𝟙 _)))).app (op ⦋0⦌) pt)

/-- Non-instance: `∅ ⟶ Δ⁰` is not a trivial fibration, whatever the isofibrations.
Catalogue: ht-def-trivial-fibration-in-an-cosmos. -/
theorem not_isTrivialFibration_emptyToPoint [CategoryWithFibrations SSet.{u}] :
    ¬ IsTrivialFibration emptyToPoint.{u} :=
  fun h => not_isEquivalence_emptyToPoint h.2

/-- In `𝒬𝒞𝑎𝑡` the discrete ∞-categories are exactly the Kan complexes (in particular the
discrete simplicial sets): `Fun(X, E) = E^X` is Kan when `E` is, and `Fun(1, E) ≅ E`.
Catalogue: ht-def-discrete-category. -/
theorem isDiscrete_qCat_iff (E : SSet.QCat.{u}) : IsDiscrete E ↔ SSet.KanComplex E.obj := by
  refine ⟨fun h ↦ ?_, fun h X ↦ inferInstanceAs (SSet.KanComplex ((ihom X.obj).obj E.obj))⟩
  have : SSet.KanComplex ((ihom (𝟙_ SSet.{u})).obj E.obj) := h qUnit
  exact kanComplex_of_iso (MonoidalClosed.unitNatIso.app E.obj).symm

/-- Non-instance: the quasi-category `Δ[1]` is not discrete in `𝒬𝒞𝑎𝑡`: `Fun(1, Δ[1]) ≅ Δ[1]` is
not a Kan complex. Catalogue: ht-def-discrete-category. -/
theorem not_isDiscrete_stdSimplex_one :
    ¬ IsDiscrete (C := SSet.QCat.{u}) ⟨Δ[1], inferInstance⟩ := fun h ↦
  not_kanComplex_stdSimplex_one ((isDiscrete_qCat_iff _).1 h)

/-- Characterisation: every object of `𝒬𝒞𝑎𝑡≃` is a Kan complex.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
theorem kanComplex_of_discreteObject_qCat (A : DiscreteObject SSet.QCat.{u}) :
    SSet.KanComplex A.obj.obj :=
  (isDiscrete_qCat_iff _).1 A.property

/-- Instance: every Kan complex is an object of `𝒬𝒞𝑎𝑡≃`.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
theorem exists_discreteObject_qCat (E : SSet.{u}) [SSet.KanComplex E] :
    ∃ A : DiscreteObject SSet.QCat.{u}, A.obj.obj = E :=
  ⟨⟨⟨E, inferInstance⟩, (isDiscrete_qCat_iff _).2 inferInstance⟩, rfl⟩

/-- Non-instance: `Δ[1]` is not an object of `𝒬𝒞𝑎𝑡≃`.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
theorem not_exists_discreteObject_qCat_stdSimplex_one :
    ¬ ∃ A : DiscreteObject SSet.QCat.{u}, A.obj.obj = Δ[1] := by
  rintro ⟨A, hA⟩
  exact not_kanComplex_stdSimplex_one (hA ▸ kanComplex_of_discreteObject_qCat A)

end SSet

section Inhabitants

/-- In `sSet` the enriched representable `Fun(X, −)` is the internal hom functor `(−)^X`. -/
theorem eCoyoneda_sSet_eq_ihom (X : SSet.{u}) : eCoyoneda SSet.{u} X = ihom X := rfl

/-- The vertex of `Fun(A, B)` attached to `f : A ⟶ B` is the name `curry' f` of `f`. -/
theorem eHomEquiv_sSet {A B : SSet.{u}} (f : A ⟶ B) :
    eHomEquiv SSet.{u} f = MonoidalClosed.curry' f := rfl

/-- Every limit cone in `sSet` is a simplicially enriched limit: `Fun(X, −) = (−)^X` is a right
adjoint, so it preserves limits. Catalogue: ht-def-simplicially-enriched-limit. -/
theorem isEnrichedLimit_sSet {J : Type} [SmallCategory J] {F : J ⥤ SSet.{u}} (c : Cone F)
    (hc : IsLimit c) : IsEnrichedLimit c where
  isLimit := ⟨hc⟩
  isLimit_eCoyoneda X := ⟨isLimitOfPreserves (ihom X) hc⟩

/-- In `sSet` the enriched restriction `Fun(B, Y) ⟶ Fun(A, Y)` along `i` is `MonoidalClosed.pre`. -/
theorem eHomWhiskerRight_eq_pre {A B : SSet.{u}} (i : A ⟶ B) (Y : SSet.{u}) :
    eHomWhiskerRight SSet.{u} i Y = (MonoidalClosed.pre i).app Y := by
  ext n x
  apply Functor.functorHom_ext
  intro m t
  ext a
  change (x.app m t) (i.app m a) = (x.app m (t ≫ 𝟙 m)) (i.app m a)
  rw [Category.comp_id]

open CartesianMonoidalCategory MonoidalClosed

/-- `A × −` followed by evaluation is internal uncurrying. -/
theorem curry_comp_ihom_map_ev (A X Y : SSet.{u}) :
    (curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app ((ihom A).obj Y)) :
      (ihom X).obj ((ihom A).obj Y) ⟶ _) ≫ (ihom (A ⊗ X)).map ((ihom.ev A).app Y) =
      ihomUncurry A X Y := by
  rw [← curry_natural_right, ihomUncurry, Category.assoc]

/-- The map `A × − : (ihom X).obj Z ⟶ (ihom (A × X)).obj (A × Z)` has the two components of
`tensorLeftSHom`. -/
theorem curry_tensorLeft_comp_fst_snd (A X Z : SSet.{u}) :
    (curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app Z) : (ihom X).obj Z ⟶ _) ≫
        (ihom (A ⊗ X)).map (fst A Z) = toUnit ((ihom X).obj Z) ≫ curry' (fst A X) ∧
      (curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app Z) : (ihom X).obj Z ⟶ _) ≫
        (ihom (A ⊗ X)).map (snd A Z) = (pre (snd A X)).app Z := by
  refine ⟨?_, ?_⟩
  · rw [← curry_natural_right, curry', ← curry_natural_left]
    congr 1
  · rw [← curry_natural_right]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre]
    have : (α_ A X ((ihom X).obj Z)).hom ≫ snd A _ = snd A X ▷ _ := by
      ext <;> simp
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, this]

/-- In `sSet`, `A × −` on functor spaces is the map `g ↦ A × g` of internal homs. -/
theorem tensorLeftSHom_sSet (A X Z : SSet.{u})
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h = (curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app Z) :
      (ihom X).obj Z ⟶ (ihom (A ⊗ X)).obj (A ⊗ Z)) := by
  apply tensorLeftSHom_eq
  · exact (curry_tensorLeft_comp_fst_snd A X Z).1
  · exact (curry_tensorLeft_comp_fst_snd A X Z).2.trans (eHomWhiskerRight_eq_pre _ _).symm

open SSet.modelCategoryQuillen in
/-- Non-model witness of the hypothesis form (`sSet` is not an ∞-cosmos: `Fun(A, B) = B^A` need
not be a quasi-category): `sSet`, with `Fun(A, B) = B^A`, the cartesian product, the internal hom
and the Kan fibrations, satisfies the clauses of Definition 1.2.23: the binary products are
simplicially enriched, `Fun(X, Y^A) ⟶ Fun(A × X, Y)` is internal uncurrying, an isomorphism, and
`(−)^A` preserves Kan fibrations (Mathlib's pushout-product theorem for anodyne extensions).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.23.
See more: Riehl, Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.4.10.
Catalogue: ht-def-cartesian-closed-cosmos. -/
theorem sSet_isCartesianClosed : IsCartesianClosed SSet.{u} where
  isEnrichedLimit_prod A B :=
    isEnrichedLimit_sSet _ (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B)
  isIso_uncurry A X Y h := by
    rw [tensorLeftSHom_sSet]
    change IsIso ((curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app ((ihom A).obj Y)) :
      (ihom X).obj ((ihom A).obj Y) ⟶ _) ≫ (ihom (A ⊗ X)).map ((ihom.ev A).app Y))
    rw [curry_comp_ihom_map_ev]
    exact (ihomCurryIso A X Y).isIso_inv
  fibration_ihom _ _ _ _ _ := inferInstance

section KanModel

open SSet.modelCategoryQuillen

/-- Kan complexes are closed under limits of discrete diagrams (products): a horn in the limit is
filled componentwise. -/
theorem kanComplex_of_isLimit {J : Type*} {F : Discrete J ⥤ SSet.{u}} (c : Cone F)
    (hc : IsLimit c) (hF : ∀ j, SSet.KanComplex (F.obj j)) : SSet.KanComplex c.pt := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {t _} _ ↦ ?_⟩
  have (j : Discrete J) := (hF j).hornFilling (t ≫ c.π.app j)
  let σ : Cone F := ⟨Δ[n + 1], Discrete.natTrans fun j ↦ (this j).choose⟩
  refine ⟨⟨{ l := hc.lift σ, fac_left := hc.hom_ext fun j ↦ ?_, fac_right := by subsingleton }⟩⟩
  rw [Category.assoc, hc.fac]
  exact ((this j).choose_spec).symm

/-- The property of being a Kan complex. -/
abbrev isKan : ObjectProperty SSet.{u} := fun Y ↦ SSet.KanComplex Y

/-- `𝒦𝑎𝑛`: the full simplicial subcategory of `sSet` on the Kan complexes. -/
abbrev KanCat : Type (u + 1) := isKan.{u}.FullSubcategory

instance (J : Type) : isKan.{u}.IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le _ := fun ⟨h⟩ ↦ kanComplex_of_isLimit _ h.isLimit h.prop_diag_obj

/-- `𝒦𝑎𝑛` is closed under exponentials, with the internal hom and evaluation of `sSet`. -/
instance : MonoidalClosed KanCat.{u} where
  closed X :=
    { rightAdj := isKan.lift (isKan.ι ⋙ ihom X.obj) fun Y ↦
        have : SSet.KanComplex Y.obj := Y.property
        inferInstanceAs (SSet.KanComplex ((ihom X.obj).obj Y.obj))
      adj :=
        { unit := { app Y := ObjectProperty.homMk ((ihom.coev X.obj).app Y.obj) }
          counit := { app Y := ObjectProperty.homMk ((ihom.ev X.obj).app Y.obj) } } }

/-- The isofibrations of `𝒦𝑎𝑛` are the Kan fibrations. -/
instance : CategoryWithFibrations KanCat.{u} :=
  ⟨(fibrations SSet.{u}).inverseImage (ObjectProperty.ι _)⟩

/-- In `𝒦𝑎𝑛`, `A × −` on functor spaces is the map `g ↦ A × g` of internal homs. -/
theorem tensorLeftSHom_kanCat (A X Z : KanCat.{u})
    (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A Z) (snd A Z)))) :
    tensorLeftSHom A h =
      (curry ((α_ A.obj X.obj _).hom ≫ A.obj ◁ (ihom.ev X.obj).app Z.obj) :
        (ihom X.obj).obj Z.obj ⟶ (ihom (A.obj ⊗ X.obj)).obj (A.obj ⊗ Z.obj)) := by
  apply tensorLeftSHom_eq
  · exact (curry_tensorLeft_comp_fst_snd A.obj X.obj Z.obj).1
  · exact (curry_tensorLeft_comp_fst_snd A.obj X.obj Z.obj).2.trans
      (eHomWhiskerRight_eq_pre _ _).symm

/-- MODEL: the ∞-cosmos `𝒦𝑎𝑛` of Kan complexes, with the Kan fibrations, is cartesian closed
(Riehl–Verity, after Definition 1.2.23: the ∞-cosmoi of quasi-categories, categories and Kan
complexes are cartesian closed). Its products are those of `sSet`, hence simplicially enriched;
`Fun(X, Y^A) ⟶ Fun(A × X, Y)` is internal uncurrying; `(−)^A` preserves Kan fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.2.23.
See more: Riehl, Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.4.10 and the paragraph after it.
Catalogue: ht-def-cartesian-closed-cosmos. -/
theorem kanCat_isCartesianClosed : IsCartesianClosed KanCat.{u} where
  isEnrichedLimit_prod A B :=
    { isLimit := ⟨tensorProductIsBinaryProduct A B⟩
      isLimit_eCoyoneda X := ⟨(isLimitMapConeBinaryFanEquiv (eCoyoneda SSet.{u} X) _ _).symm
        ((isLimitMapConeBinaryFanEquiv (ihom X.obj) _ _)
          (isLimitOfPreserves (ihom X.obj) (tensorProductIsBinaryProduct A.obj B.obj)))⟩ }
  isIso_uncurry A X Y h := by
    rw [tensorLeftSHom_kanCat]
    change IsIso ((curry ((α_ A.obj X.obj _).hom ≫ A.obj ◁ (ihom.ev X.obj).app
      ((ihom A.obj).obj Y.obj)) : (ihom X.obj).obj ((ihom A.obj).obj Y.obj) ⟶ _) ≫
      (ihom (A.obj ⊗ X.obj)).map ((ihom.ev A.obj).app Y.obj))
    rw [curry_comp_ihom_map_ev]
    exact (ihomCurryIso A.obj X.obj Y.obj).isIso_inv
  fibration_ihom A Y Z p hp := by
    have : Fibration p.hom := ⟨hp.mem⟩
    exact ⟨(inferInstance : Fibration ((ihom A.obj).map p.hom)).mem⟩

/-- In the cartesian closed ∞-cosmos `𝒦𝑎𝑛`, the functor space `Fun(A, B)` is the
exponential simplicial set `B^A`. Catalogue: ht-def-cartesian-closed-cosmos. -/
theorem nonempty_sHom_iso_ihom_kanCat (A B : KanCat.{u}) :
    Nonempty (sHom A B ≅ ((ihom A).obj B).obj) :=
  ⟨Iso.refl _⟩

end KanModel

open CartesianMonoidalCategory

/-- The one-object, one-morphism category (the degenerate parameter). -/
def PtCat : Type := Discrete PUnit.{1}

instance : Category.{0} PtCat := inferInstanceAs (Category (Discrete PUnit.{1}))

/-- The unique morphism of `PtCat`. -/
def ptHom (X Y : PtCat) : X ⟶ Y := Discrete.eqToHom (Subsingleton.elim (α := PUnit) _ _)

instance (X Y : PtCat) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton (Discrete.mk PUnit.unit ⟶ Discrete.mk PUnit.unit))

instance : EnrichedCategory SSet.{0} PtCat where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- Every functor space of `PtCat` is the point, terminal. -/
def ptIsTerminal_eHom (X Y : PtCat) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

instance : SimplicialCategory PtCat where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ ptHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ (ptIsTerminal_eHom _ _).hom_ext _ _⟩
  homEquiv_id _ := (ptIsTerminal_eHom _ _).hom_ext _ _
  homEquiv_comp _ _ := (ptIsTerminal_eHom _ _).hom_ext _ _

/-- Every map of `PtCat` is an isofibration. -/
instance : CategoryWithFibrations PtCat := ⟨⊤⟩

/-- A cone in `sSet` with terminal apex over a diagram of terminal objects is a limit cone. -/
def isLimitOfTerminal {J : Type*} [Category J] {F : J ⥤ SSet.{0}} (c : Cone F)
    (hc : IsTerminal c.pt) (hF : ∀ j, IsTerminal (F.obj j)) : IsLimit c where
  lift s := hc.from s.pt
  fac _ j := (hF j).hom_ext _ _
  uniq _ _ _ := hc.hom_ext _ _

/-- Every cone in `PtCat` is a simplicially enriched limit: all functor spaces are the point. -/
theorem ptIsEnrichedLimit {J : Type*} [Category J] {F : J ⥤ PtCat} (c : Cone F) :
    IsEnrichedLimit c where
  isLimit := ⟨{ lift _ := ptHom _ _
                fac _ _ := Subsingleton.elim _ _
                uniq _ _ _ := Subsingleton.elim _ _ }⟩
  isLimit_eCoyoneda X :=
    ⟨isLimitOfTerminal _ (ptIsTerminal_eHom X c.pt) fun j ↦ ptIsTerminal_eHom X (F.obj j)⟩

/-- The cone with apex the unique object of `PtCat`. -/
def ptCone {J : Type*} [Category J] (F : J ⥤ PtCat) : Cone F :=
  ⟨⟨⟨⟩⟩, ⟨fun _ ↦ ptHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Cotensors `A^U = A` in `PtCat`. -/
def ptCotensor (U : SSet.{0}) (A : PtCat) : EnrichedCotensor SSet.{0} U A where
  obj := A
  counit := toUnit _
  isIso_comparison X := isIso_of_isTerminal (ptIsTerminal_eHom X A)
    (IsTerminal.isTerminalObj (ihom U) _ (ptIsTerminal_eHom X A)) _

/-- The point is a quasi-category: every horn extends to the terminal simplicial set. -/
instance : SSet.Quasicategory (𝟙_ SSet.{0}) :=
  ⟨fun _ _ _ _ _ ↦ ⟨toUnit _, toUnit_unique _ _⟩⟩

/-- Degenerate case: every object of the terminal ∞-cosmos `PtCat` is discrete, its functor
spaces being the point. Catalogue: ht-def-discrete-category. -/
theorem isDiscrete_ptCat (A : PtCat) : IsDiscrete A := fun _ ↦
  inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))

/-- Degenerate case: `PtCat≃` contains the unique object of `PtCat`.
Catalogue: ht-con-cosmos-of-discrete-categories. -/
theorem exists_discreteObject_ptCat (A : PtCat) : ∃ B : DiscreteObject PtCat, B.obj = A :=
  ⟨⟨A, isDiscrete_ptCat A⟩, rfl⟩

end Inhabitants

end InfinityCosmosSanity
