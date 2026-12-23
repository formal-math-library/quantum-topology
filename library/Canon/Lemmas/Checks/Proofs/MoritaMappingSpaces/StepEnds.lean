import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainPins
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.LastIndex

/-!
# Ends of arrows in the step in the first direction

A map into a level of the step in the first direction is a map into the same level of the given
simplicial object together with maps into the level `0` of the step over its vertices.  So the
arrows of the step with given ends are those of the given simplicial object with the images of
these ends.

## Main results

* `Checks.MoritaMapping.restrictObjects_hom_ext`, `Checks.MoritaMapping.exists_restrictObjects_lift`
* `Checks.MoritaMapping.isPullback_restrictObjects_ends`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.Bridge

noncomputable section

namespace Checks.MoritaMapping

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The vertex `v` of the simplices of a level. -/
abbrev vertexAt (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (v : Fin (a.unop.len + 1)) : (S.obj a).obj k ⟶ (S.obj (op ⦋0⦌)).obj k :=
  (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app k

/-- The map from a level of the step to the given level. -/
abbrev stepι (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjects n).obj S).obj a).obj k ⟶ (S.obj a).obj k :=
  (((restrictObjectsι n).app S).app a).app k

/-- The projection commutes with taking a vertex. -/
theorem vertexAt_stepι (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (v : Fin (a.unop.len + 1)) :
    vertexAt ((restrictObjects n).obj S) a k v ≫ stepι S (op ⦋0⦌) k =
      stepι S a k ≫ vertexAt S a k v :=
  congrArg (fun t => t.app k)
    (((restrictObjectsι n).app S).naturality (SimplexCategory.const ⦋0⦌ a.unop v).op)

/-- The marks of the vertices of a simplex of the step. -/
abbrev stepMarks (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjects n).obj S).obj a).obj k ⟶
      (vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))) :=
  hoPullback.snd ((((vertexMaps n).app S).app a).app k)
    ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))

/-- The paths to the marks of the vertices of a simplex of the step. -/
abbrev stepPaths (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((restrictObjects n).obj S).obj a).obj k ⟶
      pathSpace ((vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k)) :=
  hoPullback.path ((((vertexMaps n).app S).app a).app k)
    ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero k.unop).op))

variable {S} {T : SSet.{u}} {a : SimplexCategoryᵒᵖ} {k : (Fin n → SimplexCategory)ᵒᵖ}

/-- Maps into a level of the step are given by their three components. -/
theorem restrictObjects_hom_ext_components
    {φ ψ : T ⟶ (((restrictObjects n).obj S).obj a).obj k}
    (h₁ : φ ≫ stepι S a k = ψ ≫ stepι S a k)
    (h₂ : φ ≫ stepMarks S a k = ψ ≫ stepMarks S a k)
    (h₃ : φ ≫ stepPaths S a k = ψ ≫ stepPaths S a k) : φ = ψ := by
  rw [stepι, restrictObjectsι_app_app_app] at h₁
  exact hoPullback.hom_ext h₁ h₂ h₃

/-- The mark of a vertex. -/
theorem vertexAt_stepMarks (v : Fin (a.unop.len + 1)) :
    vertexAt ((restrictObjects n).obj S) a k v ≫ stepMarks S (op ⦋0⦌) k ≫
        vertexPower.π (op ⦋0⦌) ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n))) (0 : Fin 1) =
      stepMarks S a k ≫ vertexPower.π a _ v := by
  obtain ⟨hf, hg, e⟩ := restrictObjects_obj_map_app_eq S (SimplexCategory.const ⦋0⦌ a.unop v).op k
  refine (congrArg (· ≫ _) e).trans ?_
  exact hoPullback.map_snd_assoc _ _ _ hf hg _

/-- The path at a vertex. -/
theorem vertexAt_stepPaths (v : Fin (a.unop.len + 1)) :
    vertexAt ((restrictObjects n).obj S) a k v ≫ stepPaths S (op ⦋0⦌) k ≫
        (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((S.obj (op ⦋0⦌)).obj k) (0 : Fin 1)) =
      stepPaths S a k ≫ (ihom Δ[1]).map (vertexPower.π a _ v) := by
  obtain ⟨hf, hg, e⟩ := restrictObjects_obj_map_app_eq S (SimplexCategory.const ⦋0⦌ a.unop v).op k
  refine (congrArg (· ≫ _) e).trans ?_
  exact (hoPullback.map_path_assoc _ _ _ hf hg _).trans
    (congrArg (stepPaths S a k ≫ ·) ((ihom Δ[1]).map_comp _ _).symm)

/-- Maps into a level of the step agree when their images and their vertices agree. -/
theorem restrictObjects_hom_ext {φ ψ : T ⟶ (((restrictObjects n).obj S).obj a).obj k}
    (h : φ ≫ stepι S a k = ψ ≫ stepι S a k)
    (hv : ∀ v, φ ≫ vertexAt ((restrictObjects n).obj S) a k v =
      ψ ≫ vertexAt ((restrictObjects n).obj S) a k v) : φ = ψ := by
  refine restrictObjects_hom_ext_components h (vertexPower.hom_ext fun v => ?_)
    (pathSpace_power_hom_ext fun v => ?_)
  · rw [Category.assoc, Category.assoc, ← vertexAt_stepMarks, ← Category.assoc, hv v,
      Category.assoc]
  · rw [Category.assoc, Category.assoc, ← vertexAt_stepPaths, ← Category.assoc, hv v,
      Category.assoc]

/-- A map into a level of the given simplicial object and maps into the level `0` of the step
over its vertices give a map into the level of the step. -/
theorem exists_restrictObjects_lift (f : T ⟶ (S.obj a).obj k)
    (g : Fin (a.unop.len + 1) → (T ⟶ (((restrictObjects n).obj S).obj (op ⦋0⦌)).obj k))
    (h : ∀ v, g v ≫ stepι S (op ⦋0⦌) k = f ≫ vertexAt S a k v) :
    ∃ φ : T ⟶ (((restrictObjects n).obj S).obj a).obj k, φ ≫ stepι S a k = f ∧
      ∀ v, φ ≫ vertexAt ((restrictObjects n).obj S) a k v = g v := by
  let B := (S.obj (op ⦋0⦌)).obj k
  let D := (S.obj (op ⦋0⦌)).obj (op (zeroIndex n))
  let d : D ⟶ B := (S.obj (op ⦋0⦌)).map (toZero k.unop).op
  let m : T ⟶ (vertexPower.obj a).obj D :=
    vertexPower.lift a fun v => g v ≫ stepMarks S (op ⦋0⦌) k ≫ vertexPower.π (op ⦋0⦌) D (0 : Fin 1)
  let p : T ⟶ pathSpace ((vertexPower.obj a).obj B) :=
    (vertexPower.lift a fun v => g v ≫ stepPaths S (op ⦋0⦌) k ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) B (0 : Fin 1))) ≫ vertexPower.toPathSpace a B
  have hp : ∀ v, p ≫ (ihom Δ[1]).map (vertexPower.π a B v) = g v ≫ stepPaths S (op ⦋0⦌) k ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) B (0 : Fin 1)) := fun v =>
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.toPathSpace_map_π B v)).trans (vertexPower.lift_π _ v))
  let V : ∀ c : SimplexCategoryᵒᵖ, (S.obj c).obj k ⟶ (vertexPower.obj c).obj B := fun c =>
    (((vertexMaps n).app S).app c).app k
  have hV : V (op ⦋0⦌) ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1) = 𝟙 B :=
    vertexMaps_app_app_zero_π S k 0
  have hev : ∀ v i, (p ≫ pathSpace.ev _ i) ≫ vertexPower.π a B v =
      g v ≫ (stepPaths S (op ⦋0⦌) k ≫ pathSpace.ev _ i) ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1) :=
    fun v i => by
      rw [Category.assoc p, Category.assoc (stepPaths S (op ⦋0⦌) k), ← pathSpace.map_ev,
        ← Category.assoc p, hp v, Category.assoc, Category.assoc, pathSpace.map_ev]
  have c₀ : stepι S (op ⦋0⦌) k ≫ V (op ⦋0⦌) = stepPaths S (op ⦋0⦌) k ≫ pathSpace.ev _ 0 :=
    (congrArg (· ≫ V (op ⦋0⦌)) (restrictObjectsι_app_app_app S (op ⦋0⦌) k)).trans
      (hoPullback.condition₀ (V (op ⦋0⦌)) ((vertexPower.obj (op ⦋0⦌)).map d))
  have c₁ : stepMarks S (op ⦋0⦌) k ≫ (vertexPower.obj (op ⦋0⦌)).map d =
      stepPaths S (op ⦋0⦌) k ≫ pathSpace.ev _ 1 :=
    hoPullback.condition₁ (V (op ⦋0⦌)) ((vertexPower.obj (op ⦋0⦌)).map d)
  have h₀ : f ≫ V a = p ≫ pathSpace.ev _ 0 := by
    refine vertexPower.hom_ext fun v => ?_
    rw [hev, ← c₀, Category.assoc (stepι S (op ⦋0⦌) k), hV, Category.comp_id]
    exact (h v).symm
  have h₁ : m ≫ (vertexPower.obj a).map d = p ≫ pathSpace.ev _ 1 := by
    refine vertexPower.hom_ext fun v => ?_
    rw [hev, ← c₁, Category.assoc, vertexPower.map_π, Category.assoc, vertexPower.map_π,
      ← Category.assoc m, vertexPower.lift_π]
    simp only [Category.assoc]
    rfl
  let φ : T ⟶ (((restrictObjects n).obj S).obj a).obj k := hoPullback.mk f m p h₀ h₁
  have φ₀ : φ ≫ stepι S a k = f := by
    rw [stepι, restrictObjectsι_app_app_app]
    exact hoPullback.mk_fst _ _ _ _ _
  have φ₁ : φ ≫ stepMarks S a k = m := hoPullback.mk_snd _ _ _ _ _
  have φ₂ : φ ≫ stepPaths S a k = p := hoPullback.mk_path _ _ _ _ _
  refine ⟨φ, φ₀, fun v => restrictObjects_hom_ext_components ?_
    (vertexPower.hom_ext fun w => ?_) (pathSpace_power_hom_ext fun w => ?_)⟩
  · rw [Category.assoc, vertexAt_stepι, ← Category.assoc, φ₀, h v]
  · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc, vertexAt_stepMarks, ← Category.assoc, φ₁]
    exact vertexPower.lift_π _ v
  · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, Category.assoc, vertexAt_stepPaths, ← Category.assoc, φ₂, hp,
      Category.assoc]

variable (S k)

/-- The source and the target of the arrows of a simplicial object. -/
abbrev endsAt : (S.obj (op ⦋1⦌)).obj k ⟶ (S.obj (op ⦋0⦌)).obj k ⊗ (S.obj (op ⦋0⦌)).obj k :=
  lift (vertexAt S (op ⦋1⦌) k (0 : Fin 2)) (vertexAt S (op ⦋1⦌) k (1 : Fin 2))

/-- An arrow of the step is an arrow of the given simplicial object with points of the step over
its ends. -/
theorem isPullback_restrictObjects_ends :
    IsPullback (stepι S (op ⦋1⦌) k) (endsAt ((restrictObjects n).obj S) k) (endsAt S k)
      (stepι S (op ⦋0⦌) k ⊗ₘ stepι S (op ⦋0⦌) k) := by
  refine IsPullback.mk' ?_ (fun T φ ψ h₁ h₂ => restrictObjects_hom_ext h₁ fun (v : Fin 2) => ?_)
    fun T f g h => ?_
  · rw [comp_lift, lift_map, vertexAt_stepι, vertexAt_stepι]
  · fin_cases v
    · simpa using congrArg (· ≫ fst _ _) h₂
    · simpa using congrArg (· ≫ snd _ _) h₂
  · obtain ⟨φ, hφ, hv⟩ := exists_restrictObjects_lift (S := S) (a := op ⦋1⦌) f
      (fun v : Fin 2 => ![g ≫ fst _ _, g ≫ snd _ _] v) (fun (v : Fin 2) => by
        fin_cases v
        · simpa using (congrArg (· ≫ fst _ _) h).symm
        · simpa using (congrArg (· ≫ snd _ _) h).symm)
    refine ⟨φ, hφ, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, lift_fst]
      exact hv (0 : Fin 2)
    · rw [Category.assoc, lift_snd]
      exact hv (1 : Fin 2)

end Checks.MoritaMapping

end
