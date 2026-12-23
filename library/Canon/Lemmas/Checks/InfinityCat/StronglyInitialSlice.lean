import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.EdgeSlices
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# Strongly initial vertices and the slice under a vertex

A vertex `x` of a simplicial set `C` is strongly initial exactly when the projection `C_{x/} ⟶ C`
from the slice under `x` is a trivial fibration (Lurie, *Higher topos theory*, Definition 1.2.12.3,
dualised).

## Main results

* `Checks.StronglyInitialSlice.trivialFibrations_apexMap_iff`: the equivalence.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite
open InfinityCat FoundationalLemmas.CoCartesianSlice

namespace Checks.StronglyInitialSlice

variable {C : SSet.{u}}

/-- The inclusion of the second summand into the ordinal sum with a point is the face map that
omits the added vertex. -/
theorem inr'_sum₀ (n : SimplexCategory) :
    AugmentedSimplexCategory.inr' ⦋0⦌ n ≫ (sum₀ n).inv = SimplexCategory.δ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  change ((AugmentedSimplexCategory.inr' ⦋0⦌ n).toOrderHom i : ℕ) = i.succ
  rw [AugmentedSimplexCategory.inr'_eval]
  change 0 + 1 + (i : ℕ) = i + 1
  omega

/-- The projection of a simplex of the slice is the face opposite to the added vertex. -/
theorem apexMap_app_eq (r : Δ[0] ⟶ C) {n : ℕ} (η : (sliceUnder r).obj (op ⦋n⦌)) :
    (sliceUnder.apexMap r).app _ η = C.δ 0 (leg₀ r η : C _⦋n + 1⦌) := by
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have h : C.δ 0 (leg₀ r η : C _⦋n + 1⦌) =
      C.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).op (simplex r η) := by
    rw [leg₀, SimplicialObject.δ_def, ← inr'_sum₀, ← Functor.map_comp_apply, ← op_comp]
    simp
  rw [h]
  exact (congrArg (η.1.app (op WithInitial.star))
    (Subsingleton.elim (α := ⊤_ (Type u)) _ _)).trans (NatTrans.naturality_apply η.1 g (top 0))

variable {x : C _⦋0⦌}

/-- Extending by a first vertex respects composition. -/
theorem extend₀_comp {a b c : SimplexCategory} (θ : a ⟶ b) (φ : b ⟶ c) :
    extend₀ (θ ≫ φ) = extend₀ θ ≫ extend₀ φ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  change _ = (extend₀ φ).toOrderHom ((extend₀ θ).toOrderHom i)
  induction i using Fin.cases with
  | zero => rw [extend₀_zero θ, extend₀_zero φ, extend₀_zero (θ ≫ φ)]
  | succ i =>
    exact (extend₀_succ _ i).trans ((congrArg _ (extend₀_succ θ i)).trans (extend₀_succ φ _)).symm

/-- The simplices of the boundary obtained by extending those of the boundary one dimension below by
the first vertex. -/
theorem extend₀_mem_boundary {n d : ℕ} (y : (∂Δ[n] : SSet.{u}) _⦋d⦌) :
    SSet.stdSimplex.objEquiv.symm (extend₀ (SSet.stdSimplex.objEquiv y.1)) ∈
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋d + 1⦌) := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range y.1).1 y.2
  refine (mem_boundary_iff_notMem_range _).2 ⟨j.succ, ?_⟩
  rintro ⟨i, hi⟩
  change (extend₀ (SSet.stdSimplex.objEquiv y.1)).toOrderHom i = j.succ at hi
  induction i using Fin.cases with
  | zero => exact (Fin.succ_ne_zero _) (hi.symm.trans (extend₀_zero _))
  | succ i => exact hj ⟨i, Fin.succ_injective _ ((extend₀_succ _ i).symm.trans hi)⟩

/-- If the projection lifts against the boundary of `Δ[n]`, every map from the boundary of
`Δ[n + 1]` with first vertex `x` extends. -/
theorem exists_extension_of_hasLiftingProperty {n : ℕ}
    (h : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (sliceUnder.apexMap (SSet.const x : Δ[0] ⟶ C)))
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ C) (hσ : σ.app _ (boundaryVertex n 0) = x) :
    ∃ τ : Δ[n + 1] ⟶ C, ∂Δ[n + 1].ι ≫ τ = σ := by
  let r : Δ[0] ⟶ C := SSet.const x
  -- the simplices of `σ` that contain the first vertex, as simplices of the slice
  let joined {d : ℕ} (y : (∂Δ[n] : SSet.{u}) _⦋d⦌) : (∂Δ[n + 1] : SSet.{u}) _⦋d + 1⦌ :=
    ⟨_, extend₀_mem_boundary y⟩
  have hjoined : ∀ {d : ℕ} (y : (∂Δ[n] : SSet.{u}) _⦋d⦌),
      SSet.stdSimplex.objEquiv (joined y).1 = extend₀ (SSet.stdSimplex.objEquiv y.1) :=
    fun y ↦ Equiv.apply_symm_apply _ _
  have hnat : ∀ {d d' : ℕ} (g : ⦋d'⦌ ⟶ ⦋d⦌) (y : (∂Δ[n + 1] : SSet.{u}) _⦋d⦌)
      (z : (∂Δ[n + 1] : SSet.{u}) _⦋d'⦌),
      SSet.stdSimplex.objEquiv z.1 = g ≫ SSet.stdSimplex.objEquiv y.1 →
      C.map g.op (σ.app _ y) = σ.app _ z := fun g y z h ↦ by
    rw [← NatTrans.naturality_apply]
    exact congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.objEquiv.injective h).symm)
  have hfirst : ∀ {d : ℕ} (y : (∂Δ[n] : SSet.{u}) _⦋d⦌),
      C.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0).op (σ.app _ (joined y)) = SSet.yonedaEquiv r :=
    fun y ↦ by
      rw [SSet.yonedaEquiv_const, ← hσ]
      refine hnat _ _ _ ?_
      rw [hjoined]
      exact SimplexCategory.Hom.ext_zero_left _ _ (extend₀_zero _).symm
  let u : (∂Δ[n] : SSet.{u}) ⟶ sliceUnder r :=
    { app := fun d ↦ ↾fun y ↦ ofLeg₀ _ (σ.app _ (joined (d := d.unop.len) y)) (hfirst _)
      naturality := fun d d' θ ↦ by
        ext y
        refine leg₀_injective _ ((leg₀_ofLeg₀ _ _ (hfirst _)).trans ?_)
        refine Eq.trans ?_ (leg₀_map _ θ.unop (ofLeg₀ _ _ (hfirst y))).symm
        rw [leg₀_ofLeg₀]
        refine (hnat _ _ _ ?_).symm
        rw [hjoined, hjoined]
        exact extend₀_comp θ.unop (SSet.stdSimplex.objEquiv y.1) }
  have hu : ∀ {d : ℕ} (y : (∂Δ[n] : SSet.{u}) _⦋d⦌),
      leg₀ r (u.app _ y) = σ.app _ (joined y) := fun y ↦ leg₀_ofLeg₀ _ _ (hfirst y)
  have sq : CommSq u (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (sliceUnder.apexMap r)
      (boundary.ι 0 ≫ σ) := by
    constructor
    refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
    obtain ⟨d⟩ := d
    induction d using SimplexCategory.rec with | _ d =>
    refine (apexMap_app_eq r (u.app (op ⦋d⦌) y)).trans ?_
    rw [hu, SimplicialObject.δ_def]
    refine hnat _ _ _ ?_
    rw [hjoined]
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    exact (extend₀_succ (SSet.stdSimplex.objEquiv y.1) i).symm
  obtain ⟨⟨l⟩⟩ := h.sq_hasLift sq
  refine ⟨SSet.yonedaEquiv.symm (leg₀ r (SSet.yonedaEquiv l.l)), boundary.hom_ext fun j ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [boundary.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  induction j using Fin.cases with
  | zero => rw [← apexMap_app_eq, ← SSet.yonedaEquiv_comp, l.fac_right]
  | succ j =>
    obtain _ | k := n
    · obtain rfl : j = 0 := by fin_cases j; rfl
      have e : SimplexCategory.δ (Fin.succ 0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0 :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      refine ((congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map g.op _) e).trans
        (map_first_leg₀ r (SSet.yonedaEquiv l.l))).trans ?_
      rw [SSet.yonedaEquiv_const, ← hσ, SSet.yonedaEquiv_comp]
      refine congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_))
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · have hl := congrArg (fun z ↦ leg₀ r (SSet.yonedaEquiv z)) (boundary.ι j ≫= l.fac_left)
      rw [boundary.ι_ι_assoc, yonedaEquiv_δ_comp, SimplicialObject.δ_def, leg₀_map, extend₀_δ,
        SSet.yonedaEquiv_comp, hu] at hl
      refine hl.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
      refine congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_))
      rw [hjoined]
      refine Eq.trans ?_ (Category.id_comp (SimplexCategory.δ (j.succ : Fin (k + 3)))).symm
      exact (congrArg extend₀ (Category.id_comp (SimplexCategory.δ j))).trans (extend₀_δ j)

/-- The first vertex of a simplex is the first vertex of its boundary. -/
theorem map_first_of_boundary {n : ℕ} {σ : (∂Δ[n + 1] : SSet.{u}) ⟶ C} {τ : Δ[n + 1] ⟶ C}
    (hτ : ∂Δ[n + 1].ι ≫ τ = σ) (hσ : σ.app _ (boundaryVertex n 0) = x) :
    C.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (SSet.yonedaEquiv τ) =
      SSet.yonedaEquiv (SSet.const x : Δ[0] ⟶ C) := by
  rw [SSet.yonedaEquiv_const, ← hσ, ← hτ]
  refine (NatTrans.naturality_apply τ _ _).symm.trans (congrArg (τ.app _) ?_)
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-- If every map from the boundary of `Δ[1]` with first vertex `x` extends, the projection lifts
against the boundary of `Δ[0]`. -/
theorem hasLiftingProperty_apexMap_zero
    (h : ∀ σ : (∂Δ[1] : SSet.{u}) ⟶ C, σ.app _ (boundaryVertex 0 0) = x →
      ∃ τ : Δ[1] ⟶ C, ∂Δ[1].ι ≫ τ = σ) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (sliceUnder.apexMap (SSet.const x : Δ[0] ⟶ C)) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one x (SSet.yonedaEquiv v)
  obtain ⟨τ, hτ⟩ := h σ h₀
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (ofLeg₀ (n := ⦋0⦌) _ (SSet.yonedaEquiv τ)
    (map_first_of_boundary hτ h₀)), boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_⟩⟩⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, apexMap_app_eq, leg₀_ofLeg₀,
    (boundary_ι_comp_eq_iff σ τ).1 hτ, ← h₁, yonedaEquiv_zero, comp_app,
    ConcreteCategory.comp_apply, boundary_ι_app_vertex]
  rfl

/-- Faces of a compatible family of simplices of the slice under a vertex. -/
theorem δ_leg₀_boundary {k : ℕ} {r : Δ[0] ⟶ C} (u : (∂Δ[k + 1] : SSet.{u}) ⟶ sliceUnder r)
    (i l : Fin (k + 1)) (hil : i ≤ l) :
    C.δ l.succ (leg₀ r (SSet.yonedaEquiv (boundary.ι i.castSucc ≫ u))) =
      C.δ (i.succ : Fin (k + 2)) (leg₀ r (SSet.yonedaEquiv (boundary.ι l.succ ≫ u))) := by
  obtain _ | k := k
  · obtain rfl : i = 0 := by fin_cases i; rfl
    obtain rfl : l = 0 := by fin_cases l; rfl
    have e : SimplexCategory.δ (Fin.succ 0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0 :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    exact ((congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map g.op _) e).trans (map_first_leg₀ _ _)).trans
      ((congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ C.map g.op _) e).trans (map_first_leg₀ _ _)).symm
  · rw [SimplicialObject.δ_def, SimplicialObject.δ_def, ← extend₀_δ, ← extend₀_δ]
    refine (leg₀_map _ _ _).symm.trans ((congrArg (leg₀ _) ?_).trans (leg₀_map _ _ _))
    rw [← SimplicialObject.δ_def, ← SimplicialObject.δ_def, ← yonedaEquiv_δ_comp,
      ← yonedaEquiv_δ_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (SSet.Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
      boundary.ι_ι]
    exact (SSet.stdSimplex.δ_comp_δ hil).symm

/-- If every map from the boundary of `Δ[n + 2]` with first vertex `x` extends, the projection lifts
against the boundary of `Δ[n + 1]`. -/
theorem hasLiftingProperty_apexMap_succ {n : ℕ}
    (h : ∀ σ : (∂Δ[n + 2] : SSet.{u}) ⟶ C, σ.app _ (boundaryVertex (n + 1) 0) = x →
      ∃ τ : Δ[n + 2] ⟶ C, ∂Δ[n + 2].ι ≫ τ = σ) :
    HasLiftingProperty (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      (sliceUnder.apexMap (SSet.const x : Δ[0] ⟶ C)) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let η (i : Fin (n + 2)) : (sliceUnder (SSet.const x : Δ[0] ⟶ C)).obj (op ⦋n⦌) :=
    SSet.yonedaEquiv (boundary.ι i ≫ u)
  have hη : ∀ i, C.δ i (SSet.yonedaEquiv v) = C.δ 0 (leg₀ _ (η i) : C _⦋n + 1⦌) := fun i ↦ by
    rw [← apexMap_app_eq, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w, boundary.ι_ι_assoc,
      yonedaEquiv_δ_comp]
  -- the boundary with faces `v` and the simplices of `C` given by `u`
  let f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ C) :=
    Fin.cases v fun i ↦ SSet.yonedaEquiv.symm (leg₀ _ (η i))
  obtain ⟨σ, hσ⟩ := boundary.exists_desc f (fun j k hjk ↦ by
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    induction j using Fin.cases with
    | zero => exact (hη k).trans (congrArg (C.δ 0) (Equiv.apply_symm_apply _ _).symm)
    | succ j =>
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.1 hjk))
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.1 hjk))
      refine (congrArg (C.δ _) (Equiv.apply_symm_apply _ _)).trans (Eq.trans ?_
        (congrArg (C.δ _) (Equiv.apply_symm_apply _ _)).symm)
      exact δ_leg₀_boundary u j k (Fin.castSucc_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 hjk)))
  have hx : σ.app _ (boundaryVertex (n + 1) 0) = x := by
    have e := boundary_ι_app_vertex (n + 1) (Fin.succ 0) 0
    rw [Fin.succ_succAbove_zero] at e
    rw [← e, ← ConcreteCategory.comp_apply, ← comp_app, hσ]
    refine Eq.trans ?_ ((map_first_leg₀ _ (η 0)).trans (SSet.yonedaEquiv_const x))
    refine congrArg (fun g : ⦋0⦌ ⟶ ⦋n + 1⦌ ↦ C.map g.op (leg₀ _ (η 0))) ?_
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  obtain ⟨τ, hτ⟩ := h σ hx
  have hface := (boundary_ι_comp_eq_iff σ τ).1 hτ
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (ofLeg₀ (n := ⦋n + 1⦌) _ (SSet.yonedaEquiv τ)
    (map_first_of_boundary hτ hx)), boundary.hom_ext fun i ↦
      SSet.yonedaEquiv.injective (leg₀_injective _ ?_), SSet.yonedaEquiv.injective ?_⟩⟩⟩
  · rw [boundary.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SimplicialObject.δ_def,
      leg₀_map, leg₀_ofLeg₀, extend₀_δ]
    refine (hface i.succ).trans ?_
    rw [hσ]
    exact Equiv.apply_symm_apply _ _
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, apexMap_app_eq, leg₀_ofLeg₀]
    refine (hface 0).trans ?_
    rw [hσ]
    rfl

/-- A vertex is strongly initial exactly when the projection from the slice under it is a trivial
fibration. -/
theorem trivialFibrations_apexMap_iff (x : C _⦋0⦌) :
    trivialFibrations (sliceUnder.apexMap (SSet.const x : Δ[0] ⟶ C)) ↔ IsStronglyInitial x := by
  rw [trivialFibrations, rlp_monomorphisms]
  refine ⟨fun h n => exists_extension_of_hasLiftingProperty
    (h _ (modelCategoryQuillen.boundary_ι_mem_I n)), ?_⟩
  rintro h _ _ _ ⟨_ | n⟩
  · exact hasLiftingProperty_apexMap_zero (h 0)
  · exact hasLiftingProperty_apexMap_succ (h (n + 1))

end Checks.StronglyInitialSlice
