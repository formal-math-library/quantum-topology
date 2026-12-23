import Canon.DGGPR.UniversalConstruction
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.DGGPR.BallSpine
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Tests for functors given by the universal construction

* The space of functions on the surfaces without points is an example.
* Data that sends nothing into the sphere fail to span it; data that sends nothing out of the
  sphere with two points fail to separate its vectors.
* A combination of fillings is zero exactly when it is in the right radical of the pairing, and
  linear maps that agree on fillings are equal.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2
open scoped Classical

namespace DGGPR.UniversalConstructionTest

/-- There is a model of the unit ball. -/
private theorem nonempty_model : Nonempty CGP.UnitBall.Model := by
  obtain ⟨W, ι, σ, h1, h2, h3, h4, h5⟩ := CGP.UnitBall.exists_ballBordism
  exact ⟨⟨W, ι, σ, h1, h2, h3, h4, h5⟩⟩

/-- The manifold of a model of the ball is connected. -/
private theorem connectedSpace_model (B : CGP.UnitBall.Model) : ConnectedSpace B.W.carrier := by
  have hconvex : Convex ℝ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
    intro x hx y hy a b ha hb hab
    have hx' : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≤ 1 := hx
    have hy' : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ 1 := hy
    obtain rfl : b = 1 - a := by linarith
    change (a • x + (1 - a) • y).1 ^ 2 + (a • x + (1 - a) • y).2.1 ^ 2 +
      (a • x + (1 - a) • y).2.2 ^ 2 ≤ 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 - y.1)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.1 - y.2.1)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.2 - y.2.2)),
      mul_nonneg ha (sub_nonneg.2 hx'), mul_nonneg hb (sub_nonneg.2 hy')]
  obtain ⟨hsmooth, hinj, hrange, -⟩ := B.isSpaceModel
  have hemb : Topology.IsClosedEmbedding B.ι := hsmooth.continuous.isClosedEmbedding hinj
  have hpre : IsPreconnected (Set.univ : Set B.W.carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, Set.image_univ, hrange]
    exact hconvex.isPreconnected
  exact { isPreconnected_univ := hpre, toNonempty := ⟨B.σ 0⟩ }

/-- The rational functions on the proofs of `P`: a line if `P` holds and zero otherwise. -/
def indicatorSpace (P : Prop) : FGModuleCat.{0} ℚ :=
  FGModuleCat.of ℚ (PLift P → ℚ)

open Classical in
/-- The map of indicator spaces that keeps the value. -/
def keepValue (P Q : Prop) : indicatorSpace P ⟶ indicatorSpace Q :=
  FGModuleCat.ofHom
    { toFun := fun f _ => if h : P then f ⟨h⟩ else 0
      map_add' := fun f g => funext fun _ => by by_cases h : P <;> simp [h]
      map_smul' := fun c f => funext fun _ => by by_cases h : P <;> simp [h] }

/-- The scalars are the indicator space of a true proposition. -/
def indicatorUnit {P : Prop} (h : P) : 𝟙_ (FGModuleCat.{0} ℚ) ≅ indicatorSpace P :=
  LinearEquiv.toFGModuleCatIso
    ({ toFun := fun c _ => c
       invFun := fun f => f ⟨h⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : ℚ ≃ₗ[ℚ] (PLift P → ℚ))

/-- An empty cobordism between surfaces without points is admissible. -/
theorem isAdmissible_ofIsEmpty' (E E' : DecoratedSurface (WeightModuleB 2))
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] :
    (DecoratedCobordism.ofIsEmpty E E' 0).IsAdmissible := fun x =>
  have : IsEmpty (DecoratedCobordism.ofIsEmpty E E' 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  isEmptyElim x

/-- A surface has an admissible filling. -/
def HasFilling (S : DecoratedSurface (WeightModuleB 2)) : Prop :=
  ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.IsAdmissible

/-- A surface has an admissible cofilling. -/
def HasCofilling (S : DecoratedSurface (WeightModuleB 2)) : Prop :=
  ∃ M : DecoratedCobordism S DecoratedSurface.empty, M.IsAdmissible

theorem hasFilling_empty : HasFilling DecoratedSurface.empty :=
  ⟨_, isAdmissible_ofIsEmpty' _ _⟩

theorem hasCofilling_empty : HasCofilling DecoratedSurface.empty :=
  ⟨_, isAdmissible_ofIsEmpty' _ _⟩

open Classical in
/-- Keep the value into surfaces without points, with nothing elsewhere. -/
def unfilledMap {S T : DecoratedSurface (WeightModuleB 2)} (_ : DecoratedCobordism S T) :
    indicatorSpace (HasCofilling S) ⟶ indicatorSpace (HasCofilling T) :=
  if IsEmpty T.surface.carrier then keepValue _ _ else 0

open Classical in
/-- Keep the value out of surfaces without points, with nothing elsewhere. -/
def unseparatedMap {S T : DecoratedSurface (WeightModuleB 2)} (_ : DecoratedCobordism S T) :
    indicatorSpace (HasFilling S) ⟶ indicatorSpace (HasFilling T) :=
  if IsEmpty S.surface.carrier then keepValue _ _ else 0

/-- Example: the line on surfaces without points and zero on all others. -/
theorem isUniversalConstruction_emptyOnly :
    IsUniversalConstruction (C := WeightModuleB 2)
      (fun S => indicatorSpace (IsEmpty S.surface.carrier)) (fun _ _ => keepValue _ _)
      (indicatorUnit inferInstance) := by
  intro S
  constructor
  · refine eq_top_iff.2 fun f _ => ?_
    by_cases hS : IsEmpty S.surface.carrier
    · have hf : f = f ⟨hS⟩ • ((indicatorUnit (P := IsEmpty (DecoratedSurface.empty
          (C := WeightModuleB 2)).surface.carrier) inferInstance).hom ≫
            keepValue _ (IsEmpty S.surface.carrier)) (1 : ℚ) := by
        funext h
        change f h = f ⟨hS⟩ * (if _ : IsEmpty (DecoratedSurface.empty
          (C := WeightModuleB 2)).surface.carrier then (1 : ℚ) else 0)
        rw [dif_pos (show IsEmpty (DecoratedSurface.empty (C := WeightModuleB 2)).surface.carrier from
          inferInstance), mul_one]
      rw [hf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, isAdmissible_ofIsEmpty' _ _, rfl⟩)
    · rw [show f = 0 from funext fun h => (hS h.down).elim]
      exact zero_mem _
  · intro x hx
    funext h
    have := h.down
    have h2 := congrFun (hx (DecoratedCobordism.ofIsEmpty S DecoratedSurface.empty 0)
      (isAdmissible_ofIsEmpty' _ _)) ⟨inferInstance⟩
    change (if hp : IsEmpty S.surface.carrier then x ⟨hp⟩ else (0 : ℚ)) = 0 at h2
    rwa [dif_pos this] at h2

/-- What fails: nothing comes into the sphere, so fillings do not span its line. -/
theorem not_isUniversalConstruction_unfilled :
    ¬ IsUniversalConstruction (fun S => indicatorSpace (HasCofilling S))
      (fun M _ => unfilledMap M) (indicatorUnit hasCofilling_empty) := fun h => by
  obtain ⟨B⟩ := nonempty_model
  let S : DecoratedSurface (WeightModuleB 2) := sphereSurface _
  have : ConnectedSpace B.W.carrier := connectedSpace_model B
  have : Nonempty S.surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  have hc : HasCofilling S :=
    ⟨DecoratedCobordism.plain (S := S) (S' := DecoratedSurface.empty) rfl rfl B.W.reverse 0,
      fun x hx => by
        have : ConnectedSpace B.W.reverse.carrier := connectedSpace_model B
        rw [show connectedComponent x = Set.univ from
          PreconnectedSpace.connectedComponent_eq_univ (X := B.W.reverse.carrier) x,
          Set.univ_disjoint] at hx
        exact absurd hx (Set.range_nonempty _).ne_empty⟩
  have h1 := (h S).1
  have h0 : ∀ x : indicatorSpace (HasCofilling S), x = 0 := fun x => by
    have hx : x ∈ (⊥ : Submodule ℚ _) :=
      (h1.symm.le.trans (Submodule.span_le.2 ?_)) (Submodule.mem_top (x := x))
    · exact (Submodule.mem_bot ℚ).1 hx
    · rintro _ ⟨M, hM, rfl⟩
      simp [unfilledMap]
      rfl
  exact one_ne_zero (α := ℚ) (congrFun (h0 fun _ => (1 : ℚ)) ⟨hc⟩)

/-- What fails: nothing leaves the sphere with two points, so its vectors are not separated. -/
theorem not_isUniversalConstruction_unseparated :
    ¬ IsUniversalConstruction (fun S => indicatorSpace (HasFilling S))
      (fun M _ => unseparatedMap M) (indicatorUnit hasFilling_empty) := fun h => by
  obtain ⟨B⟩ := nonempty_model
  let S : DecoratedSurface (WeightModuleB 2) := ballSurface 2
  have : Nonempty S.surface.carrier :=
    inferInstanceAs (Nonempty (ClosedOrientedManifold.sphere 2).carrier)
  have hc : HasFilling S := by
    refine ⟨ballDiameter B 2 0, fun x _ => ?_⟩
    have : ConnectedSpace (ballDiameter B 2 0).toBordismB.carrier := connectedSpace_model B
    refine ⟨⟨CGP.UnitBall.cubeTube 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩, (0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, ?_,
      WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  have h1 := (h S).2 (fun _ => (1 : ℚ)) fun M hM => by
    simp [unseparatedMap]
    rfl
  exact one_ne_zero (α := ℚ) (congrFun h1 ⟨hc⟩)

section Properties

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {obj : DecoratedSurface C → FGModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {ε : 𝟙_ (FGModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (h : IsUniversalConstruction obj map ε) {S : DecoratedSurface C}

include h

/-- The space is the quotient by the right radical: a combination of fillings is zero exactly
when it pairs to zero with every cofilling. -/
theorem combination_eq_zero_iff {n : ℕ} (c : Fin n → k)
    (M : Fin n → {M : DecoratedCobordism DecoratedSurface.empty S // M.IsAdmissible}) :
    (∑ j, c j • (ε.hom ≫ map (M j).1 (M j).2) (1 : k)) = 0 ↔
      ∀ (N : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible),
        (∑ j, c j • (ε.hom ≫ map (M j).1 (M j).2 ≫ map N hN) (1 : k)) = 0 := by
  have key : ∀ (N : DecoratedCobordism S DecoratedSurface.empty) (hN : N.IsAdmissible),
      map N hN (∑ j, c j • (ε.hom ≫ map (M j).1 (M j).2) (1 : k)) =
        ∑ j, c j • (ε.hom ≫ map (M j).1 (M j).2 ≫ map N hN) (1 : k) := fun N hN => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  refine ⟨fun h0 N hN => ?_, fun h0 => (h S).2 _ fun N hN => (key N hN).trans (h0 N hN)⟩
  rw [← key, h0, map_zero]

/-- Linear maps out of the space that agree on the fillings are equal. -/
theorem ext_fillings {W : Type*} [AddCommGroup W] [Module k W] {f g : obj S →ₗ[k] W}
    (hfg : ∀ (M : DecoratedCobordism DecoratedSurface.empty S) (hM : M.IsAdmissible),
      f ((ε.hom ≫ map M hM) (1 : k)) = g ((ε.hom ≫ map M hM) (1 : k))) : f = g :=
  LinearMap.ext_on (h S).1 fun _ ⟨M, hM, hx⟩ => hx ▸ hfg M hM

end Properties

end DGGPR.UniversalConstructionTest

end
