import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.SimplicialSpaceFibrant
import Canon.InfinityCat.ClassifyingDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits

/-!
# The classifying diagram of a quasicategory is injectively fibrant

Restriction of maps out of a simplex to its boundary is a Kan fibration of cores, so maps into
the classifying diagram extend along trivial cofibrations with prescribed faces.

## Main results

* `InfinityCat.isInjectivelyFibrant_classifyingDiagram`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

namespace InfinityCat

variable (S : SSet.{u}) [SSet.Quasicategory S]

/-- The inclusion of a space of the classifying diagram into the maps out of the simplex. -/
abbrev classifyingι (m : ℕ) : (classifyingDiagram S).obj (op ⦋m⦌) ⟶ (ihom Δ[m]).obj S :=
  (core ((ihom (SSet.stdSimplex.{u}.obj ⦋m⦌)).obj S)).ι

variable {S} {U : SSet.{u}} {m : ℕ}

omit [SSet.Quasicategory S] in
/-- The maps out of `U ⊗ Δ[k]` along a map of ordinals. -/
theorem uncurry_map_classifyingι {a b : ℕ} (φ : U ⟶ (classifyingDiagram S).obj (op ⦋b⦌))
    (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    uncurry ((φ ≫ (classifyingDiagram S).map θ.op) ≫ classifyingι S a) =
      SSet.stdSimplex.map θ ▷ U ≫ uncurry (φ ≫ classifyingι S b) := by
  rw [← uncurry_pre_app]
  exact congrArg uncurry (by simp only [Category.assoc]; rfl)

omit [SSet.Quasicategory S] in
/-- A family of maps into the space of degree `m` with the faces of a simplex of degree `m + 1`
glues to a map out of the boundary, valued in maps out of the parameters. -/
theorem exists_boundary_family (f : Fin (m + 2) → (U ⟶ (classifyingDiagram S).obj (op ⦋m⦌)))
    (hf : ∀ p p' (e e' : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌),
      e ≫ SimplexCategory.δ p = e' ≫ SimplexCategory.δ p' →
        f p ≫ (classifyingDiagram S).map e.op = f p' ≫ (classifyingDiagram S).map e'.op) :
    ∃ φ : (∂Δ[m + 1] : SSet.{u}) ⟶ (ihom U).obj S, ∀ p, SSet.boundary.ι p ≫ φ =
      curry ((β_ U Δ[m]).hom ≫ uncurry (f p ≫ classifyingι S m)) := by
  let g : Fin (m + 2) → ((Δ[m] : SSet.{u}) ⟶ (ihom U).obj S) := fun p ↦
    curry ((β_ U Δ[m]).hom ≫ uncurry (f p ≫ classifyingι S m))
  cases m with
  | zero => exact Canon.BoundaryColimit.exists_desc_one g
  | succ k =>
    refine Canon.BoundaryColimit.exists_desc g fun p p' h ↦ ?_
    have key : ∀ (e : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋k + 1⦌) (p : Fin (k + 3)),
        SSet.stdSimplex.map e ≫ g p = curry ((β_ U Δ[k + 1]).hom ≫
          uncurry ((f p ≫ (classifyingDiagram S).map e.op) ≫ classifyingι S (k + 1))) := by
      intro e p
      rw [uncurry_map_classifyingι, ← curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc]
    let a := SimplexCategory.δ (p'.pred (Fin.ne_zero_of_lt h))
    let a' := SimplexCategory.δ (p.castPred (Fin.ne_last_of_lt h))
    have : Epi (SSet.stdSimplex.map (SimplexCategory.σ (n := k) 0) :
        (Δ[k + 1] : SSet.{u}) ⟶ Δ[k]) :=
      (SplitEpi.map { section_ := SimplexCategory.δ (Fin.castSucc (0 : Fin (k + 1)))
                      id := SimplexCategory.δ_comp_σ_self :
                    SplitEpi (SimplexCategory.σ (n := k) 0) }
        SSet.stdSimplex.{u}).epi
    rw [← cancel_epi (SSet.stdSimplex.map (SimplexCategory.σ (n := k) 0) :
      (Δ[k + 1] : SSet.{u}) ⟶ Δ[k])]
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map a ≫ g p =
      SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map a' ≫ g p'
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g p) (Functor.map_comp _ _ _).symm)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g p') (Functor.map_comp _ _ _).symm)).symm)
    rw [key, key,
      hf p p' (SimplexCategory.σ 0 ≫ a) (SimplexCategory.σ 0 ≫ a') (by
        rw [Category.assoc, Category.assoc]
        refine congrArg (SimplexCategory.σ 0 ≫ ·) ?_
        have := SimplexCategory.δ_comp_δ (i := p.castPred (Fin.ne_last_of_lt h))
          (j := p'.pred (Fin.ne_zero_of_lt h)) (by
            have : (p : ℕ) < p' := h
            simp only [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
            omega)
        simpa [a, a'] using this.symm)]

omit [SSet.Quasicategory S] in
/-- Two families of maps out of the boundary of a simplex with the same faces are equal. -/
theorem hom_ext_boundary {V : SSet.{u}} {g g' : V ⟶ (ihom (∂Δ[m + 1] : SSet.{u})).obj S}
    (h : ∀ p, g ≫ (MonoidalClosed.pre (SSet.boundary.ι p)).app S =
      g' ≫ (MonoidalClosed.pre (SSet.boundary.ι p)).app S) : g = g' := by
  refine uncurry_injective ((cancel_epi (β_ V _).hom).1
    (curry_injective (SSet.boundary.hom_ext fun p ↦ ?_)))
  rw [← curry_natural_left, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, ← uncurry_pre_app, ← uncurry_pre_app, h]

/-- The classifying diagram of a quasicategory is injectively fibrant. -/
theorem isInjectivelyFibrant_classifyingDiagram :
    Canon.IsInjectivelyFibrant (classifyingDiagram S : SimplexCategoryᵒᵖ ⥤ SSet.{u}) := by
  have hK : ∀ K : SSet.{u}, SSet.KanComplex (core ((ihom K).obj S) : SSet.{u}) := fun K ↦
    kanComplex_core _
  have := hK (SSet.stdSimplex.obj ⦋0⦌)
  have : SSet.KanComplex ((classifyingDiagram S).obj (op ⦋0⦌)) := this
  refine Canon.isInjectivelyFibrant_of_boundary_lifting fun m U L hL t f hf hft ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_boundary_family f hf
  let W : (∂Δ[m + 1] : SSet.{u}) ⊗ U ⟶ S := (β_ _ _).hom ≫ uncurry φ
  have hW : ∀ p, SSet.boundary.ι p ▷ U ≫ W = uncurry (f p ≫ classifyingι S m) := fun p ↦ by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hφ, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  have hvert : ∀ k c, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (W.app _ ((∂Δ[m + 1] : SSet.{u}).σ 0 k, c))) := by
    intro k c
    obtain ⟨p, y, hy⟩ : ∃ p y, (SSet.boundary.ι p).app (op ⦋0⦌) y = k := by
      obtain ⟨x, hx⟩ := k
      simp only [SSet.boundary_eq_iSup, SSet.stdSimplex.face_singleton_compl,
        Subfunctor.iSup_obj, Set.mem_iUnion, SSet.Subcomplex.mem_ofSimplex_obj_iff]
        at hx
      obtain ⟨p, y, rfl⟩ := hx
      exact ⟨p, _, rfl⟩
    subst hy
    have h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (((f p) ≫ classifyingι S m).app _ c)) := by
      have h := ((f p).app _ c).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at h
      exact (isInvertibleEdge_iff_isEquivalenceEdge _).1 h
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (SSet.isEquivalenceEdge_mk'_app h (Canon.evalVertex y S))
    change (Canon.evalVertex y S).app _ ((f p ≫ classifyingι S m).app _ c) = _
    rw [← NatTrans.comp_app_apply, Canon.comp_evalVertex]
    refine Eq.trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hW p) (op ⦋1⦌))
      (((Δ[m] : SSet.{u}).σ 0 y, c) : ((Δ[m] : SSet.{u}) ⊗ U) _⦋1⦌)).symm)
        (congrArg (fun z : (∂Δ[m + 1] : SSet.{u}) _⦋1⦌ ↦
            W.app (op ⦋1⦌) ((z, c) : ((∂Δ[m + 1] : SSet.{u}) ⊗ U) _⦋1⦌))
          (NatTrans.naturality_apply (SSet.boundary.ι p) (SimplexCategory.σ 0).op y))
    exact congrArg ((uncurry (f p ≫ classifyingι S m)).app _) (Prod.ext
      (congrArg (fun g ↦ (Δ[m] : SSet.{u}).map (Quiver.Hom.op g) y) (Subsingleton.elim _ _)) rfl)
  let B := (core ((ihom (∂Δ[m + 1] : SSet.{u})).obj S) : SSet.{u})
  let k : U ⟶ B := SSet.Subcomplex.lift (curry W)
    ((SSet.range_le_core_ihom W hvert).trans (core_eq_core _).ge)
  let ρ : (classifyingDiagram S).obj (op ⦋m + 1⦌) ⟶ B :=
    coreMap ((MonoidalClosed.pre (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι).app S)
  have : HomotopicalAlgebra.Fibration ρ := by
    have e : ρ = SSet.Subcomplex.homOfLE (core_eq_core _).le ≫
        SSet.coreMap ((MonoidalClosed.pre (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι).app S) ≫
        SSet.Subcomplex.homOfLE (core_eq_core _).ge :=
      (cancel_mono (core _).ι).1 rfl
    have : IsIso (SSet.Subcomplex.homOfLE
        (core_eq_core ((ihom (Δ[m + 1] : SSet.{u})).obj S)).le) :=
      ⟨SSet.Subcomplex.homOfLE (core_eq_core _).ge, rfl, rfl⟩
    have : IsIso (SSet.Subcomplex.homOfLE
        (core_eq_core ((ihom (∂Δ[m + 1] : SSet.{u})).obj S)).ge) :=
      ⟨SSet.Subcomplex.homOfLE (core_eq_core _).le, rfl, rfl⟩
    have := SSet.fibration_coreMap_pre_ι (S := S) (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex)
    rw [e]
    refine (fibration_iff _).2 ?_
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
      ((MorphismProperty.cancel_right_of_respectsIso _ _ _).2
        ((fibration_iff _).1 this))
  have hk : ∀ p, k ≫ coreMap ((MonoidalClosed.pre (SSet.boundary.ι p)).app S) = f p := fun p ↦ by
    refine (cancel_mono (core ((ihom (SSet.stdSimplex.{u}.obj ⦋m⦌)).obj S)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [coreMap_ι]
    refine (Category.assoc _ _ _).symm.trans ?_
    apply uncurry_injective
    rw [uncurry_pre_app, SSet.Subcomplex.lift_ι, uncurry_curry, hW]
    rfl
  have hρ : ∀ p, ρ ≫ coreMap ((MonoidalClosed.pre (SSet.boundary.ι p)).app S) =
      (classifyingDiagram S).map (SimplexCategory.δ p).op := fun p ↦ by
    refine (coreMap_comp _ _).symm.trans (congrArg coreMap ?_)
    refine (NatTrans.congr_app (MonoidalClosed.pre_map _ _).symm S).trans ?_
    rw [SSet.boundary.ι_ι]
    rfl
  have hw : t ≫ ρ = L.ι ≫ k := by
    refine (cancel_mono (core ((ihom (∂Δ[m + 1] : SSet.{u})).obj S)).ι).1
      (hom_ext_boundary fun p ↦ ?_)
    simp only [Category.assoc]
    rw [← coreMap_ι, reassoc_of% hρ p, reassoc_of% hk p]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hft p))).trans
      (Category.assoc _ _ _)
  have := hK (SSet.stdSimplex.obj ⦋m + 1⦌)
  have : SSet.KanComplex ((classifyingDiagram S).obj (op ⦋m + 1⦌)) := this
  have := hK (∂Δ[m + 1] : SSet.{u})
  obtain ⟨t', h₁, h₂⟩ := Canon.exists_lift_of_isWeakEquivalence ρ L.ι hL t k hw
  exact ⟨t', h₁, fun p ↦ by
    rw [← hρ]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (hk p))⟩

end InfinityCat
