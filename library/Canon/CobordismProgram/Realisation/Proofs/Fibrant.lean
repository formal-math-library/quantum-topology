import Canon.Lemmas.CobordismProgram.Realisation.Diagonal
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.SimplicialSpaceFibrant
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits

/-!
# The diagonal preserves weak equivalences

For a Kan complex `W` the simplicial space `a ↦ W ^ Δ[a]` is injectively fibrant: restriction to
the boundary of a simplex is a Kan fibration.  So mapping spaces into it are invariant under
levelwise weak equivalences, and they are the mapping spaces out of diagonals.  Hence the diagonal
of simplicial spaces, and by induction that of n-uple simplicial spaces, takes levelwise weak
equivalences to weak equivalences; and so its right adjoint preserves injective fibrancy.

## Main results

* `CobordismProgram.isWeakEquivalence_realisation_map`: a levelwise weak equivalence of n-uple
  simplicial spaces gives a weak equivalence of realisations.
* `CobordismProgram.isInjectivelyFibrant_singOver`: the right adjoint preserves fibrancy.
* `CobordismProgram.mapSpaceSingOverIso`: maps into it are maps out of the diagonal.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat (NUpleSimplicialSpace)

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace CobordismProgram

variable {M : Type} [SmallCategory M] {δ : SimplexCategory ⥤ M} {E : Type} [SmallCategory E]

/-! ### Simplices of maps -/

section Boundary

variable {W U : SSet.{0}} {m : ℕ}

/-- Maps with compatible faces into `W ^ Δ[m]` glue to a map out of the boundary of `Δ[m + 1]`. -/
theorem exists_boundary_family
    (f : Fin (m + 2) → (U ⟶ (sing (𝟭 SimplexCategory) W).obj (op ⦋m⦌)))
    (hf : ∀ p p' (e e' : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌),
      e ≫ SimplexCategory.δ p = e' ≫ SimplexCategory.δ p' →
        f p ≫ (sing (𝟭 SimplexCategory) W).map e.op =
          f p' ≫ (sing (𝟭 SimplexCategory) W).map e'.op) :
    ∃ φ : (∂Δ[m + 1] : SSet.{0}) ⟶ (ihom U).obj W, ∀ p, SSet.boundary.ι p ≫ φ =
      curry ((β_ U Δ[m]).hom ≫ uncurry (f p)) := by
  let g : Fin (m + 2) → ((Δ[m] : SSet.{0}) ⟶ (ihom U).obj W) := fun p ↦
    curry ((β_ U Δ[m]).hom ≫ uncurry (f p))
  cases m with
  | zero => exact Canon.BoundaryColimit.exists_desc_one g
  | succ k =>
    refine Canon.BoundaryColimit.exists_desc g fun p p' h ↦ ?_
    have key : ∀ (e : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋k + 1⦌) (p : Fin (k + 3)),
        SSet.stdSimplex.map e ≫ g p = curry ((β_ U Δ[k + 1]).hom ≫
          uncurry (f p ≫ (sing (𝟭 SimplexCategory) W).map e.op)) := by
      intro e p
      refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
      rw [BraidedCategory.braiding_naturality_right_assoc]
      exact congrArg (_ ≫ ·) (uncurry_pre_app W (f p) (SSet.stdSimplex.map e)).symm
    let a := SimplexCategory.δ (p'.pred (Fin.ne_zero_of_lt h))
    let a' := SimplexCategory.δ (p.castPred (Fin.ne_last_of_lt h))
    have : Epi (SSet.stdSimplex.map (SimplexCategory.σ (n := k) 0) :
        (Δ[k + 1] : SSet.{0}) ⟶ Δ[k]) :=
      (SplitEpi.map { section_ := SimplexCategory.δ (Fin.castSucc (0 : Fin (k + 1)))
                      id := SimplexCategory.δ_comp_σ_self :
                    SplitEpi (SimplexCategory.σ (n := k) 0) }
        SSet.stdSimplex.{0}).epi
    rw [← cancel_epi (SSet.stdSimplex.map (SimplexCategory.σ (n := k) 0) :
      (Δ[k + 1] : SSet.{0}) ⟶ Δ[k])]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map a ≫ g p =
      SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map a' ≫ g p'
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g p) (Functor.map_comp _ _ _).symm)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g p') (Functor.map_comp _ _ _).symm)).symm)
    rw [key, key]
    refine congrArg (fun ψ ↦ curry ((β_ U Δ[k + 1]).hom ≫ uncurry ψ)) ?_
    exact hf p p' (SimplexCategory.σ 0 ≫ a) (SimplexCategory.σ 0 ≫ a') (by
        rw [Category.assoc, Category.assoc]
        refine congrArg (SimplexCategory.σ 0 ≫ ·) ?_
        have := SimplexCategory.δ_comp_δ (i := p.castPred (Fin.ne_last_of_lt h))
          (j := p'.pred (Fin.ne_zero_of_lt h)) (by
            have : (p : ℕ) < p' := h
            simp only [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
            omega)
        simpa [a, a'] using this.symm)

/-- For a Kan complex `W` the simplicial space `a ↦ W ^ Δ[a]` is injectively fibrant. -/
theorem isInjectivelyFibrant_sing_simplex [SSet.KanComplex W] :
    Canon.IsInjectivelyFibrant (sing (𝟭 SimplexCategory) W) := by
  have : SSet.KanComplex ((sing (𝟭 SimplexCategory) W).obj (op ⦋0⦌)) :=
    inferInstanceAs (SSet.KanComplex ((ihom (Δ[0] : SSet.{0})).obj W))
  refine Canon.isInjectivelyFibrant_of_boundary_lifting fun m U L hL t f hf hft ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_boundary_family f hf
  let k : U ⟶ (ihom (∂Δ[m + 1] : SSet.{0})).obj W := curry ((β_ _ _).hom ≫ uncurry φ)
  let ρ := (MonoidalClosed.pre (∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).ι).app W
  have : Fibration ρ := HigherCat.fibration_pre_app _ W
  have hρ : ∀ p, ρ ≫ (MonoidalClosed.pre (SSet.boundary.ι p)).app W =
      (sing (𝟭 SimplexCategory) W).map (SimplexCategory.δ p).op := fun p ↦ by
    refine (NatTrans.congr_app (MonoidalClosed.pre_map _ _).symm W).trans ?_
    rw [SSet.boundary.ι_ι]
    rfl
  have hk : ∀ p, k ≫ (MonoidalClosed.pre (SSet.boundary.ι p)).app W = f p := fun p ↦ by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_natural_left, hφ, uncurry_curry, SymmetricCategory.symmetry_assoc]
  have hw : t ≫ ρ = L.ι ≫ k := by
    refine uncurry_injective ((cancel_epi (β_ _ _).hom).1
      (curry_injective (SSet.boundary.hom_ext fun p ↦ ?_)))
    rw [← curry_natural_left, ← curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← uncurry_pre_app, ← uncurry_pre_app]
    refine congrArg (fun ψ ↦ curry ((β_ (L : SSet.{0}) Δ[m]).hom ≫ uncurry ψ)) ?_
    exact ((Category.assoc t ρ _).trans (congrArg (t ≫ ·) (hρ p))).trans
      ((hft p).trans ((congrArg (L.ι ≫ ·) (hk p)).symm.trans (Category.assoc _ _ _).symm))
  obtain ⟨t', h₁, h₂⟩ := Canon.exists_lift_of_isWeakEquivalence ρ L.ι hL t k hw
  exact ⟨t', h₁, fun p ↦ (congrArg (t' ≫ ·) (hρ p).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (hk p)))⟩

end Boundary

/-! ### Mapping spaces into the right adjoint -/

/-- The adjunction, with a parameter. -/
noncomputable def diagonalTensorEquiv (X : Mᵒᵖ ⥤ SSet.{0}) (K W : SSet.{0}) :
    (X ⋙ tensorRight K ⟶ sing δ W) ≃ ((diagonalAlong δ).obj X ⊗ K ⟶ W) :=
  diagonalEquiv (X ⋙ tensorRight K) W

/-- The adjunction with a parameter is natural in the parameter. -/
theorem diagonalTensorEquiv_whiskerLeft (X : Mᵒᵖ ⥤ SSet.{0}) {K K' : SSet.{0}} (κ : K' ⟶ K)
    {W : SSet.{0}} (φ : X ⋙ tensorRight K ⟶ sing δ W) :
    diagonalTensorEquiv X K' W (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map κ) ≫ φ) =
      (diagonalAlong δ).obj X ◁ κ ≫ diagonalTensorEquiv X K W φ :=
  diagonalEquiv_comp _ φ

/-- The adjunction with a parameter is natural in the source. -/
theorem diagonalTensorEquiv_whiskerRight {X X' : Mᵒᵖ ⥤ SSet.{0}} (α : X' ⟶ X) (K : SSet.{0})
    {W : SSet.{0}} (φ : X ⋙ tensorRight K ⟶ sing δ W) :
    diagonalTensorEquiv X' K W (Functor.whiskerRight α (tensorRight K) ≫ φ) =
      (diagonalAlong δ).map α ▷ K ≫ diagonalTensorEquiv X K W φ :=
  diagonalEquiv_comp _ φ

/-- The simplices of maps into `sing δ W`, as simplices of maps out of the diagonal. -/
noncomputable def mapSimplexEquiv (X : Mᵒᵖ ⥤ SSet.{0}) (W : SSet.{0}) (l : SimplexCategoryᵒᵖ) :
    (Canon.mapSpace X (sing δ W)).obj l ≃ ((ihom ((diagonalAlong δ).obj X)).obj W).obj l :=
  (diagonalTensorEquiv (δ := δ) X (SSet.stdSimplex.obj l.unop) W).trans
    (((ihom.adjunction ((diagonalAlong δ).obj X)).homEquiv (SSet.stdSimplex.obj l.unop) W).trans
      SSet.yonedaEquiv)

/-- The value of the identification of simplices. -/
theorem mapSimplexEquiv_apply (X : Mᵒᵖ ⥤ SSet.{0}) (W : SSet.{0}) (l : SimplexCategoryᵒᵖ)
    (φ : X ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ sing δ W) :
    mapSimplexEquiv X W l φ = SSet.yonedaEquiv (curry (diagonalTensorEquiv X _ W φ)) :=
  rfl

/-- Maps into `sing δ W` are the simplicial set of maps out of the diagonal. -/
noncomputable def mapSpaceSingIso (X : Mᵒᵖ ⥤ SSet.{0}) (W : SSet.{0}) :
    Canon.mapSpace X (sing δ W) ≅ (ihom ((diagonalAlong δ).obj X)).obj W :=
  NatIso.ofComponents (fun l ↦ (mapSimplexEquiv X W l).toIso)
    fun {l l'} a ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
      change mapSimplexEquiv X W l'
          (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map a.unop)) ≫ φ) =
        ((ihom ((diagonalAlong δ).obj X)).obj W).map a (mapSimplexEquiv X W l φ)
      refine Eq.trans ?_ (congrArg (((ihom ((diagonalAlong δ).obj X)).obj W).map a)
        (mapSimplexEquiv_apply X W l φ)).symm
      refine ((mapSimplexEquiv_apply X W l' _).trans (congrArg (fun v ↦ SSet.yonedaEquiv (curry v))
        (diagonalTensorEquiv_whiskerLeft X (SSet.stdSimplex.map a.unop) φ))).trans ?_
      refine (congrArg SSet.yonedaEquiv (curry_natural_left (SSet.stdSimplex.map a.unop)
        (diagonalTensorEquiv (δ := δ) X _ W φ))).trans ?_
      exact (SSet.yonedaEquiv_naturality a.unop _).symm

/-- The identification is natural in the source. -/
theorem precomp_mapSpaceSingIso {X X' : Mᵒᵖ ⥤ SSet.{0}} (α : X' ⟶ X) (W : SSet.{0}) :
    Canon.mapSpace.precomp α (sing δ W) ≫ (mapSpaceSingIso X' W).hom =
      (mapSpaceSingIso X W).hom ≫ (MonoidalClosed.pre ((diagonalAlong δ).map α)).app W := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  change mapSimplexEquiv X' W l (Functor.whiskerRight α (tensorRight _) ≫ φ) =
    ((MonoidalClosed.pre ((diagonalAlong δ).map α)).app W).app l (mapSimplexEquiv X W l φ)
  refine Eq.trans ?_ (congrArg (((MonoidalClosed.pre ((diagonalAlong δ).map α)).app W).app l)
    (mapSimplexEquiv_apply X W l φ)).symm
  refine ((mapSimplexEquiv_apply X' W l _).trans (congrArg (fun v ↦ SSet.yonedaEquiv (curry v))
    (diagonalTensorEquiv_whiskerRight α _ φ))).trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp
    (curry (diagonalTensorEquiv (δ := δ) X _ W φ))
    ((MonoidalClosed.pre ((diagonalAlong δ).map α)).app W))
  refine uncurry_injective ?_
  rw [uncurry_pre_app, uncurry_curry, uncurry_curry]

/-- The diagonal of a levelwise weak equivalence is a weak equivalence, when the right adjoint
takes Kan complexes to injectively fibrant diagrams. -/
theorem isWeakEquivalence_diagonalAlong_map
    (hδ : ∀ W : SSet.{0}, SSet.KanComplex W → Canon.IsInjectivelyFibrant (sing δ W))
    {X X' : Mᵒᵖ ⥤ SSet.{0}} {α : X ⟶ X'} (hα : Canon.IsLevelwiseWeakEquivalence α) :
    Canon.IsWeakEquivalence ((diagonalAlong δ).map α) := by
  intro W hW
  have h := Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hα (hδ W hW)
  have h' : Canon.IsWeakEquivalence
      ((mapSpaceSingIso X' W).hom ≫ (MonoidalClosed.pre ((diagonalAlong δ).map α)).app W) :=
    (congrArg (fun m ↦ Canon.IsWeakEquivalence m) (precomp_mapSpaceSingIso α W)).mp
      (h.comp (Canon.IsWeakEquivalence.of_isIso (mapSpaceSingIso X W).hom))
  have e : ((mapSpaceSingIso X' W).inv ≫ (mapSpaceSingIso X' W).hom ≫
      (MonoidalClosed.pre ((diagonalAlong δ).map α)).app W) =
      (MonoidalClosed.pre ((diagonalAlong δ).map α)).app W := Iso.inv_hom_id_assoc _ _
  have h'' : Canon.IsWeakEquivalence ((MonoidalClosed.pre ((diagonalAlong δ).map α)).app W) :=
    (congrArg (fun m ↦ Canon.IsWeakEquivalence m) e).mp
      ((Canon.IsWeakEquivalence.of_isIso (mapSpaceSingIso X' W).inv).comp h')
  exact h''.bijective_mapπ₀

/-- Conversely the right adjoint takes Kan complexes to injectively fibrant diagrams when the
diagonal preserves weak equivalences. -/
theorem isInjectivelyFibrant_sing
    (hδ : ∀ {X X' : Mᵒᵖ ⥤ SSet.{0}} (α : X ⟶ X'), Canon.IsLevelwiseWeakEquivalence α →
      Canon.IsWeakEquivalence ((diagonalAlong δ).map α))
    (W : SSet.{0}) [SSet.KanComplex W] : Canon.IsInjectivelyFibrant (sing δ W) := by
  intro A B i hi hw u
  have : Mono ((diagonalAlong δ).map i) := by
    have : ∀ q, Mono (((diagonalAlong δ).map i).app q) := fun q ↦
      inferInstanceAs (Mono ((i.app (op (δ.obj q.unop))).app q))
    exact NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := Canon.exists_extension_of_isWeakEquivalence _ (hδ i hw) (diagonalEquiv A W u)
  refine ⟨(diagonalEquiv B W).symm v, (diagonalEquiv A W).injective ?_⟩
  rw [diagonalEquiv_comp, Equiv.apply_symm_apply, hv]

/-! ### n-uple simplicial spaces -/

/-- The diagonal multi-index of length `n + 1` is the prepended diagonal one. -/
def consDiagIso (n : ℕ) :
    (diagonalIndex (n + 1)).op ≅
      Functor.prod' (𝟭 SimplexCategoryᵒᵖ) (diagonalIndex n).op ⋙
        (prodOpEquiv SimplexCategory).inverse ⋙ (HigherCat.consFunctor n).op :=
  NatIso.ofComponents
    (fun q ↦ (Pi.isoMk (fun i ↦ Fin.cases (Iso.refl _) (fun _ ↦ Iso.refl _) i) :
      (HigherCat.consFunctor n).obj (q.unop, (diagonalIndex n).obj q.unop) ≅
        (diagonalIndex (n + 1)).obj q.unop).op)
    fun {q q'} f ↦ Quiver.Hom.unop_inj (funext fun i ↦ by
      cases i using Fin.cases <;>
        exact (Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- Realisation in two steps. -/
def realisationConsIso (n : ℕ) (X : NUpleSimplicialSpace.{0} (n + 1)) :
    (realisation (n + 1)).obj X ≅
      (diagonalAlong (𝟭 SimplexCategory)).obj (X.curry ⋙ realisation n) :=
  NatIso.ofComponents
    (fun q ↦ ((X.mapIso ((consDiagIso n).app q)).app q :))
    fun {q q'} f ↦ by
      ext x
      let δf := (diagonalIndex n).map f.unop
      let a₁ := Quiver.Hom.op
        (show (q.unop, (diagonalIndex n).obj q'.unop) ⟶ (q.unop, (diagonalIndex n).obj q.unop)
          from (𝟙 _, δf))
      let a₂ := Quiver.Hom.op
        (show (q'.unop, (diagonalIndex n).obj q'.unop) ⟶ (q.unop, (diagonalIndex n).obj q'.unop)
          from (f.unop, 𝟙 _))
      let c₁ := (HigherCat.consFunctor n).op.map a₁
      let c₂ := (HigherCat.consFunctor n).op.map a₂
      refine Eq.trans ?_ (congrArg (fun y ↦ (X.map c₂).app q' ((X.map c₁).app q' y))
        (NatTrans.naturality_apply (X.map ((consDiagIso n).hom.app q)) f x))
      have e : X.map ((diagonalIndex (n + 1)).op.map f) ≫ X.map ((consDiagIso n).hom.app q') =
          X.map ((consDiagIso n).hom.app q) ≫ X.map c₁ ≫ X.map c₂ := by
        rw [← X.map_comp, ← X.map_comp, ← X.map_comp, (consDiagIso n).hom.naturality]
        refine congrArg X.map (congrArg ((consDiagIso n).hom.app q ≫ ·) ?_)
        refine Eq.trans ?_ ((HigherCat.consFunctor n).op.map_comp a₁ a₂)
        refine congrArg (HigherCat.consFunctor n).op.map (Quiver.Hom.unop_inj ?_)
        exact Prod.ext (Category.comp_id f.unop).symm (Category.id_comp δf).symm
      exact congrArg (fun φ ↦ φ.app q' ((X.obj _).map f x)) e

/-- The realisation of a levelwise weak equivalence of n-uple simplicial spaces is a weak
equivalence. -/
theorem isWeakEquivalence_realisation_map : ∀ {n : ℕ} {X X' : NUpleSimplicialSpace.{0} n}
    (α : X ⟶ X'), Canon.IsLevelwiseWeakEquivalence α →
    Canon.IsWeakEquivalence ((realisation n).map α) := by
  intro n
  induction n with
  | zero =>
    intro X X' α hα
    let k₀ : (Fin 0 → SimplexCategory)ᵒᵖ := op fun i ↦ i.elim0
    let e : ∀ q : SimplexCategoryᵒᵖ, op ((diagonalIndex 0).obj q.unop) ≅ k₀ := fun q ↦
      (Pi.isoMk fun i ↦ i.elim0 : k₀.unop ≅ (diagonalIndex 0).obj q.unop).op
    let iso : ∀ Z : NUpleSimplicialSpace.{0} 0, (realisation 0).obj Z ≅ Z.obj k₀ := fun Z ↦
      NatIso.ofComponents (fun q ↦ ((Z.mapIso (e q)).app q :))
        fun {q q'} f ↦ by
          ext x
          refine Eq.trans ?_ (NatTrans.naturality_apply (Z.map (e q).hom) f x)
          refine Eq.trans (congrArg (fun φ : Z.obj _ ⟶ Z.obj k₀ ↦ φ.app q' ((Z.obj _).map f x))
            (Z.map_comp ((diagonalIndex 0).op.map f) (e q').hom)).symm ?_
          exact congrArg (fun a : op ((diagonalIndex 0).obj q.unop) ⟶ k₀ ↦
            (Z.map a).app q' ((Z.obj _).map f x))
            (Quiver.Hom.unop_inj (funext fun i ↦ i.elim0))
    have h : (iso X).hom ≫ α.app k₀ = (realisation 0).map α ≫ (iso X').hom :=
      SSet.hom_ext fun q ↦ (congrArg (fun φ ↦ φ.app q) (α.naturality (e q).hom))
    exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1
      (h ▸ (Canon.IsWeakEquivalence.of_isIso (iso X).hom).comp (hα k₀))
  | succ n ih =>
    intro X X' α hα
    let β : X.curry ⋙ realisation n ⟶ X'.curry ⋙ realisation n :=
      Functor.whiskerRight (Functor.curry.map (Functor.whiskerLeft _
        (Functor.whiskerLeft _ α))) (realisation n)
    have hβ : Canon.IsWeakEquivalence ((diagonalAlong (𝟭 SimplexCategory)).map β) :=
      isWeakEquivalence_diagonalAlong_map (fun W _ ↦ isInjectivelyFibrant_sing_simplex)
        fun _ ↦ ih _ fun k ↦ hα _
    have h : (realisationConsIso n X).hom ≫ (diagonalAlong (𝟭 SimplexCategory)).map β =
        (realisation (n + 1)).map α ≫ (realisationConsIso n X').hom :=
      SSet.hom_ext fun q ↦ congrArg (fun φ ↦ φ.app q) (α.naturality ((consDiagIso n).hom.app q))
    exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1
      (h ▸ (Canon.IsWeakEquivalence.of_isIso _).comp hβ)

/-! ### Two variables -/

/-- The right adjoint of realisation in the second variable preserves injective fibrancy. -/
theorem isInjectivelyFibrant_singOver (n : ℕ) {H : E ⥤ SSet.{0}}
    (hH : Canon.IsInjectivelyFibrant H) :
    Canon.IsInjectivelyFibrant (singOver (diagonalIndex n) H) := by
  intro A B i hi hw u
  have : Mono ((diagonalAlongOver (diagonalIndex n) E).map i) := by
    have : ∀ e, Mono (((diagonalAlongOver (diagonalIndex n) E).map i).app e) := fun e ↦ by
      have : ∀ q, Mono ((((diagonalAlongOver (diagonalIndex n) E).map i).app e).app q) := fun q ↦
        inferInstanceAs (Mono ((i.app (e, op ((diagonalIndex n).obj q.unop))).app q))
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have hd : Canon.IsLevelwiseWeakEquivalence ((diagonalAlongOver (diagonalIndex n) E).map i) :=
    fun e ↦ isWeakEquivalence_realisation_map ((Functor.curry.map i).app e) fun k ↦ hw (e, k)
  obtain ⟨v, hv⟩ := hH _ this hd (diagonalOverEquiv A H u)
  refine ⟨(diagonalOverEquiv B H).symm v, (diagonalOverEquiv A H).injective ?_⟩
  rw [diagonalOverEquiv_comp, Equiv.apply_symm_apply, hv]

/-- Maps into `singOver δ H` are maps out of the diagonal. -/
noncomputable def mapSpaceSingOverIso (F : E × Mᵒᵖ ⥤ SSet.{0}) (H : E ⥤ SSet.{0}) :
    Canon.mapSpace F (singOver δ H) ≅ Canon.mapSpace ((diagonalAlongOver δ E).obj F) H :=
  NatIso.ofComponents
    (fun l ↦ (diagonalOverEquiv (δ := δ) (F ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) H).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ diagonalOverEquiv_comp _ φ

/-- The identification is natural in the source. -/
theorem precomp_mapSpaceSingOverIso {F F' : E × Mᵒᵖ ⥤ SSet.{0}} (α : F' ⟶ F)
    (H : E ⥤ SSet.{0}) :
    Canon.mapSpace.precomp α (singOver δ H) ≫ (mapSpaceSingOverIso F' H).hom =
      (mapSpaceSingOverIso F H).hom ≫
        Canon.mapSpace.precomp ((diagonalAlongOver δ E).map α) H :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    diagonalOverEquiv_comp (Functor.whiskerRight α _) φ

end CobordismProgram
