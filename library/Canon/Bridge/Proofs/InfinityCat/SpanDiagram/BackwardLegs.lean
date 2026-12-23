import Canon.Bridge.Proofs.InfinityCat.PrLTensor.DiagramLift
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Lemmas.InfinityCat.PiAdjunction
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations
import Canon.Lemmas.InfinityCat.SpanDiagram.Values

/-!
# Backward legs of tuples have multilinear right adjoints

Let a functor on tuples be, through the inert maps, the product of presentable infinity-categories
at the entries.  If the map of every entry of a map of tuples that is invertible on positions
corresponds to a left adjoint whose right adjoint preserves colimits, then the functor of the map
has a right adjoint, the product of these right adjoints, a multilinear morphism of families.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2; Ben-Zvi–Francis–Nadler, Proposition 3.10.

## Main results

* `InfinityCat.PointedTuple.exists_multilinear_rightAdjoint`
-/

universe t v w u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.PointedTuple

variable {C : Type t} [Category.{v} C] {F : PointedTuple C ⥤ SSet.{u}}
  (V : C → PresentableObj.{w, u})
  (ev : ∀ Y : C, F.obj ((constant 1).obj (op Y)) ⟶ (V Y).carrier)

/-- **A map of tuples that is invertible on positions has a multilinear right adjoint** if the
maps of its entries have right adjoints that preserve colimits. -/
theorem exists_multilinear_rightAdjoint (hF : ∀ X, Quasicategory (F.obj X))
    (hψ : ∀ X : PointedTuple C,
      IsEquivalence (piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)))
    {X Y : PointedTuple C} (b : X ⟶ Y) (hb : IsIso (toFinPtd.map b))
    (hex : HasTerminalArrows (F.map b))
    (hadj : ∀ i j (h : b.index i = some j),
      ∃ (φ : (⟨(V (X.obj i)).carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨(V (Y.obj j)).carrier, inferInstance⟩)
        (γ : (⟨(V (Y.obj j)).carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨(V (X.obj i)).carrier, inferInstance⟩),
        Nonempty (InfinityCat.Adjunction φ γ) ∧ SSet.PreservesSmallColimits.{w} γ.hom ∧
          AreNaturallyEquivalent (F.map ((constant 1).map (b.map i j h).op) ≫ ev (Y.obj j))
            (ev (X.obj i) ≫ φ.hom)) :
    ∃ (G : F.obj Y ⟶ F.obj X) (ε : F.obj Y ⊗ Δ[1] ⟶ F.obj Y)
      (o : PresentableFamily.toCatFamily ⟨Y.index.card, fun j => V (Y.obj j)⟩ ⟶
        PresentableFamily.toCatFamily ⟨X.index.card, fun i => V (X.obj i)⟩),
      ι₀ ≫ ε = G ≫ F.map b ∧ ι₁ ≫ ε = 𝟙 _ ∧
        (∀ d, IsTerminalArrow (F.map b) (G.app _ d) (homotopyTrace ε d)) ∧
        PresentableFamily.IsMultilinear.{w} o ∧
        (∀ i, (b.index i).bind (CatFamily.index o) = some i) ∧
        AreNaturallyEquivalent (G ≫ piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i))
          ((piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j)) ≫ CatFamily.productHom o) := by
  obtain ⟨β, hbβ, hβb⟩ := hb
  have hl : ∀ i, (b.index i).bind β = some i := congrFun hbβ
  have hr : ∀ j, (β j).bind b.index = some j := congrFun hβb
  have hσ : ∀ i, ∃ j, b.index i = some j ∧ β j = some i := fun i =>
    Option.bind_eq_some_iff.1 (hl i)
  choose σ hσ hσ' using hσ
  have hu : ∀ i i', b.index i' = some (σ i) → i' = i := fun i i' h => by
    have e := hl i'
    rw [h] at e
    exact (Option.some.inj ((hσ' i).symm.trans e)).symm
  have hs : ∀ j, ∃ i, σ i = j := fun j => by
    obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 (hr j)
    exact ⟨i, Option.some.inj ((hσ i).symm.trans hi)⟩
  choose τ hτ using hs
  choose φ γ hφγ hγ hφ using fun i => hadj i (σ i) (hσ i)
  obtain ⟨o, ho, hoi, hop⟩ := PresentableFamily.exists_isMultilinear_of_bijective
    (fun j => V (Y.obj j)) (fun i => V (X.obj i)) β σ hσ'
    (fun i j h => by
      obtain ⟨i', rfl⟩ : ∃ i', σ i' = j := ⟨τ j, hτ j⟩
      rw [Option.some.inj ((hσ' i').symm.trans h)])
    (fun i => (γ i).hom) hγ
  subst hoi
  have hP := PresentableFamily.productHom_eq_lift σ (fun i => (γ i).hom) hσ'
    fun i => hop i (hσ' i)
  let Z : Fin X.index.card → SSet.QCat.{u} := fun i => ⟨(V (X.obj i)).carrier, inferInstance⟩
  let Z' : Fin X.index.card → SSet.QCat.{u} := fun i => ⟨(V (Y.obj (σ i))).carrier, inferInstance⟩
  obtain ⟨adj⟩ := InfinityCat.Adjunction.nonempty_pi fun i => (hφγ i).some
  let κ : piSSet (fun i => (V (X.obj i)).carrier) ⟶ (piQCat Z).obj :=
    Pi.lift fun i => piSSetProj (X := fun i => (V (X.obj i)).carrier) i
  let κ' : piSSet (fun j => (V (Y.obj j)).carrier) ⟶ (piQCat Z').obj :=
    Pi.lift fun i => piSSetProj (X := fun j => (V (Y.obj j)).carrier) (σ i)
  let κi : (piQCat Z).obj ⟶ piSSet (fun i => (V (X.obj i)).carrier) :=
    piSSetLift fun i => Pi.π (fun i => (Z i).obj) i
  let π' : ∀ i, (piQCat Z').obj ⟶ (V (Y.obj (σ i))).carrier := fun i =>
    Pi.π (fun i => (Z' i).obj) i
  let κi' : (piQCat Z').obj ⟶ piSSet (fun j => (V (Y.obj j)).carrier) :=
    piSSetLift fun j => π' (τ j) ≫ eqToHom (congrArg (fun j => (V (Y.obj j)).carrier) (hτ j))
  have hτσ : ∀ i, τ (σ i) = i := fun i => hu i _ ((hσ _).trans (congrArg some (hτ (σ i))))
  have hπ : ∀ (i' i : Fin X.index.card) (e : i' = i),
      π' i' ≫ eqToHom (congrArg (fun i => (V (Y.obj (σ i))).carrier) e) = π' i := by
    rintro _ i rfl
    exact Category.comp_id _
  have hpr : ∀ (j' j : Fin Y.index.card) (e : j' = j),
      piSSetProj (X := fun j => (V (Y.obj j)).carrier) j' ≫
        eqToHom (congrArg (fun j => (V (Y.obj j)).carrier) e) =
          piSSetProj (X := fun j => (V (Y.obj j)).carrier) j := by
    rintro _ j rfl
    exact Category.comp_id _
  have : IsIso κ := ⟨κi, piSSet_hom_ext fun i => by
      rw [Category.assoc, piSSetLift_proj, Pi.lift_π, Category.id_comp],
    Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, Category.id_comp]; rfl⟩
  have : IsIso κ' := ⟨κi', piSSet_hom_ext fun j => by
      rw [Category.assoc, piSSetLift_proj, Category.id_comp, ← Category.assoc, Pi.lift_π]
      exact hpr _ _ (hτ j),
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Category.id_comp]
      exact (piSSetLift_proj _ _).trans (hπ _ _ (hτσ i))⟩
  have := (piQCat Z).property
  have := (piQCat Z').property
  have hκ : IsEquivalence κ :=
    @isEquivalence_of_isIso _ _ κ inferInstance (hψ X).2.1
  have hκ' : IsEquivalence κ' :=
    @isEquivalence_of_isIso _ _ κ' inferInstance (hψ Y).2.1
  let ψX : F.obj X ⟶ piSSet (fun i => (V (X.obj i)).carrier) :=
    piSSetLift fun i => F.map (X.inert i) ≫ ev (X.obj i)
  let ψY : F.obj Y ⟶ piSSet (fun j => (V (Y.obj j)).carrier) :=
    piSSetLift fun j => F.map (Y.inert j) ≫ ev (Y.obj j)
  have hl' : F.map b ≫ ψY ≫ κ' = (piSSetLift fun i => F.map (X.inert i) ≫
      F.map ((constant 1).map (b.map i (σ i) (hσ i)).op) ≫ ev (Y.obj (σ i))) ≫
        (Pi.lift fun i => piSSetProj (X := fun i => (V (Y.obj (σ i))).carrier) i :
          piSSet (fun i => (V (Y.obj (σ i))).carrier) ⟶ (piQCat Z').obj) :=
    Pi.hom_ext _ _ fun i => by
      have h := (F.map_comp b (Y.inert (σ i))).symm.trans
        ((congrArg F.map (inert_natural b (hσ i) (hu i)).symm).trans
          (F.map_comp (X.inert i) _))
      simp only [κ', ψY, Category.assoc, Pi.lift_π, piSSetLift_proj]
      rw [reassoc_of% h]
  have hlift : ∀ (h : ∀ i, F.obj X ⟶ (V (Y.obj (σ i))).carrier) (i : Fin X.index.card),
      (piSSetLift h ≫ (Pi.lift fun i => piSSetProj (X := fun i => (V (Y.obj (σ i))).carrier) i :
        piSSet (fun i => (V (Y.obj (σ i))).carrier) ⟶ (piQCat Z').obj)) ≫
          Pi.π (fun i => (Z' i).obj) i = h i := fun h i =>
    (Category.assoc _ _ _).trans ((congrArg (piSSetLift h ≫ ·) (Pi.lift_π _ i)).trans
      (piSSetLift_proj h i))
  have hr' : (ψX ≫ κ) ≫ (piMap φ).hom = (piSSetLift fun i => F.map (X.inert i) ≫
      ev (X.obj i) ≫ (φ i).hom) ≫
        (Pi.lift fun i => piSSetProj (X := fun i => (V (Y.obj (σ i))).carrier) i :
          piSSet (fun i => (V (Y.obj (σ i))).carrier) ⟶ (piQCat Z').obj) :=
    Pi.hom_ext _ _ fun i =>
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.map_π _ i)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (φ i).hom)
          ((Category.assoc _ _ _).trans ((congrArg (ψX ≫ ·) (Pi.lift_π _ i)).trans
            (piSSetLift_proj _ i)))).trans (Category.assoc _ _ _))))).trans
        (hlift (fun i => F.map (X.inert i) ≫ ev (X.obj i) ≫ (φ i).hom) i).symm
  have e : AreNaturallyEquivalent (F.map b ≫ ψY ≫ κ') ((ψX ≫ κ) ≫ (piMap φ).hom) :=
    hl' ▸ hr' ▸ ((AreNaturallyEquivalent.piSSet_lift fun i =>
      (hφ i).comp_left (F.map (X.inert i))).comp_right _)
  obtain ⟨G, ⟨adjG⟩, hG⟩ := exists_rightAdjoint_square
    (C := ⟨F.obj X, hF X⟩) (D := ⟨F.obj Y, hF Y⟩) (ObjectProperty.homMk (F.map b)) adj
    (ΦC := ObjectProperty.homMk (ψX ≫ κ)) (ΦD := ObjectProperty.homMk (ψY ≫ κ'))
    ((hψ X).comp hκ) ((hψ Y).comp hκ') e
  refine ⟨G.hom, adjG.counit, o.1, adjG.ι₀_counit, adjG.ι₁_counit,
    fun d => adjG.isTerminalArrow_counit hex d, ho, hl, ?_⟩
  have := (hψ X).2.1
  have hGψ := hG.comp_right κi
  have e₁ : (G.hom ≫ ψX ≫ κ) ≫ κi = G.hom ≫ ψX := by
    refine ((Category.assoc _ _ _).trans (congrArg (G.hom ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine congrArg (fun z => G.hom ≫ z) ((congrArg (ψX ≫ ·) ?_).trans (Category.comp_id _))
    exact piSSet_hom_ext fun i => by rw [Category.assoc, piSSetLift_proj, Pi.lift_π,
      Category.id_comp]
  have e₂ : ((ψY ≫ κ') ≫ (piMap γ).hom) ≫ κi = ψY ≫ CatFamily.productHom o.1 := by
    rw [hP]
    refine piSSet_hom_ext fun i => ?_
    have h₁ : (piMap γ).hom ≫ Pi.π (fun i => (Z i).obj) i = π' i ≫ (γ i).hom :=
      Limits.Pi.map_π (fun i => (γ i).hom) i
    have h₂ : κ' ≫ π' i = piSSetProj (X := fun j => (V (Y.obj j)).carrier) (σ i) := Pi.lift_π _ i
    have h₃ : κi ≫ piSSetProj i = Pi.π (fun i => (Z i).obj) i := piSSetLift_proj _ i
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).trans
        (congrArg (ψY ≫ ·) ((Category.assoc κ' (π' i) (γ i).hom).symm.trans
          (congrArg (· ≫ (γ i).hom) h₂)))))))).trans
      ((Category.assoc _ _ _).trans (congrArg (ψY ≫ ·) (piSSetLift_proj
        (fun j => piSSetProj (X := fun j => (V (Y.obj j)).carrier) (σ j) ≫ (γ j).hom) i))).symm
  exact e₂ ▸ e₁ ▸ hGψ

end InfinityCat.PointedTuple

end
