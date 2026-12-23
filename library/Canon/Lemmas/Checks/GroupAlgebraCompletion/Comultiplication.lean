import Canon.Lemmas.Checks.GroupAlgebraCompletion.FibreFunctor
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The comultiplication of the completed group algebra on tensor products

The completed tensor square of the completed group algebra acts on the tensor products of two
nilpotent representations, `x ⊗ y` by the tensor product of the actions. The comultiplication
carries `x` to the only element that acts on every `V ⊗ W` as `x` acts on the tensor product of the
representations. So the primitive elements are those that act on tensor products by the rule of
Leibniz, and the group-like ones those that act on them factor by factor.

## Main results

* `Checks.MalcevCompletion.comul_eq_iff`.
* `Checks.MalcevCompletion.mem_malcevLie_iff`.
* `Checks.MalcevCompletion.groupLike_iff`.
-/

noncomputable section

namespace Checks.MalcevCompletion

open CategoryTheory Group Group.GroupAlgebraCompletion TensorProduct
open scoped TensorProduct

section Square

variable {k : Type*} [CommRing k] {G : Type*} [Group G]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W) {m n : ℕ}

/-- The tensor product of two representations with the square of the group acting factor by
factor. -/
def external : Representation k (G × G) (V ⊗[k] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G G) : Representation k (G × G) V)
    (σ.comp (MonoidHom.snd G G) : Representation k (G × G) W)

variable {ρ σ}

/-- The external tensor product of nilpotent representations is nilpotent. -/
theorem hasLength_external (h : HasLength ρ m) (h' : HasLength σ n) :
    HasLength (external ρ σ) (m + n) :=
  (h.comp _).tprod (h'.comp _)

/-- **The comultiplication acts on a tensor product as the element acts on the tensor product of the
representations.** -/
theorem action_comul (h : HasLength ρ m) (h' : HasLength σ n) (x : GroupAlgebraCompletion k G) :
    action (external ρ σ) (hasLength_external h h') (comul k G x) =
      action (ρ.tprod σ) (h.tprod h') x :=
  action_map (hasLength_external h h') _ x

/-- The element `x ⊗ 1` acts on the first factor. -/
theorem action_includeLeft (h : HasLength ρ m) (h' : HasLength σ n)
    (x : GroupAlgebraCompletion k G) :
    action (external ρ σ) (hasLength_external h h') (includeLeft k G x) =
      TensorProduct.map (action ρ h x) LinearMap.id := by
  refine TensorProduct.ext' fun v w => ?_
  rw [TensorProduct.map_tmul]
  refine (LinearMap.congr_fun (action_map (hasLength_external h h') _ x) _).trans ?_
  refine (action_comm (f := (TensorProduct.mk k V W).flip w) (fun g u => ?_) h _ x v).symm
  change ρ g u ⊗ₜ[k] w = ρ g u ⊗ₜ[k] σ 1 w
  rw [map_one]
  rfl

/-- The element `1 ⊗ x` acts on the second factor. -/
theorem action_includeRight (h : HasLength ρ m) (h' : HasLength σ n)
    (x : GroupAlgebraCompletion k G) :
    action (external ρ σ) (hasLength_external h h') (includeRight k G x) =
      TensorProduct.map LinearMap.id (action σ h' x) := by
  refine TensorProduct.ext' fun v w => ?_
  rw [TensorProduct.map_tmul]
  refine (LinearMap.congr_fun (action_map (hasLength_external h h') _ x) _).trans ?_
  refine (action_comm (f := TensorProduct.mk k V W v) (fun g u => ?_) h' _ x w).symm
  change v ⊗ₜ[k] σ g u = ρ 1 v ⊗ₜ[k] σ g u
  rw [map_one]
  rfl

/-- The tensor square of a quotient maps to the quotient for the square of the group. -/
def joinLevels (k : Type*) [CommRing k] (G : Type*) [Group G] (m : ℕ) :
    Level k G m ⊗[k] Level k G m →ₗ[k] Level k (G × G) m :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map (levelMap k (MonoidHom.inl G G) m).toLinearMap
    (levelMap k (MonoidHom.inr G G) m).toLinearMap

/-- An element of the group algebra of the square is read off from its action on `1 ⊗ 1`. -/
theorem joinLevels_asAlgebraHom (m : ℕ) (a : MonoidAlgebra k (G × G)) :
    joinLevels k G m ((external (levelRep k G m) (levelRep k G m)).asAlgebraHom a (1 ⊗ₜ[k] 1)) =
      Ideal.Quotient.mk _ a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add]
  | single p r =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul]
    have e : joinLevels k G m (external (levelRep k G m) (levelRep k G m) p (1 ⊗ₜ[k] 1)) =
        Ideal.Quotient.mkₐ k _ (MonoidAlgebra.single p 1) := by
      have e' : external (levelRep k G m) (levelRep k G m) p (1 ⊗ₜ[k] 1) =
          (Ideal.Quotient.mk _ (MonoidAlgebra.of k G p.1 * 1)) ⊗ₜ[k]
            (Ideal.Quotient.mk _ (MonoidAlgebra.of k G p.2 * 1)) := rfl
      rw [e', mul_one, mul_one]
      change Ideal.Quotient.mk (augIdeal k (G × G) ^ m)
          (MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inl G G) (MonoidAlgebra.of k G p.1)) *
        Ideal.Quotient.mk (augIdeal k (G × G) ^ m)
          (MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inr G G) (MonoidAlgebra.of k G p.2)) = _
      rw [← map_mul]
      simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.single_mul_single]
    rw [e, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl

/-- **An element of the completed tensor square is determined by its actions** on the tensor squares
of the quotients. -/
theorem joinLevels_action {m n : ℕ} (h : HasLength (external (levelRep k G m) (levelRep k G m)) n)
    (z : GroupAlgebraCompletion k (G × G)) :
    joinLevels k G m (action _ h z (1 ⊗ₜ[k] 1)) = proj k (G × G) m z := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj k (G × G) (max m n) z)
  rw [action_eq h (le_max_right m n) ha.symm, joinLevels_asAlgebraHom,
    proj_eq_mk_of_le (le_max_left m n) ha.symm]

end Square

section FibreFunctor

universe u

variable {k G : Type u} [Field k] [Group G]

/-- The tensor product of two finite-dimensional nilpotent representations. -/
def tensorObj (V W : (nilpotent k G).FullSubcategory) : (nilpotent k G).FullSubcategory where
  obj := Rep.of (V.obj.ρ.tprod W.obj.ρ)
  property :=
    have : Module.Finite k V.obj := V.property.1
    have : Module.Finite k W.obj := W.property.1
    ⟨Module.Finite.tensorProduct k V.obj W.obj, _, (hasLength V).tprod (hasLength W)⟩

/-- The action of the completed tensor square on the tensor product of two representations. -/
def actSquare (V W : (nilpotent k G).FullSubcategory) :
    GroupAlgebraCompletion k (G × G) →ₐ[k] Module.End k (V.obj ⊗[k] W.obj) :=
  action _ (hasLength_external (hasLength V) (hasLength W))

/-- The element `x ⊗ y` acts on `V ⊗ W` as `x` on `V` and as `y` on `W`. -/
theorem actSquare_tensor (V W : (nilpotent k G).FullSubcategory)
    (x y : GroupAlgebraCompletion k G) :
    actSquare V W (includeLeft k G x * includeRight k G y) =
      TensorProduct.map (act V x) (act W y) := by
  rw [map_mul, actSquare, action_includeLeft (hasLength V) (hasLength W),
    action_includeRight (hasLength V) (hasLength W), Module.End.mul_eq_comp,
    ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rfl

/-- The comultiplication acts on `V ⊗ W` as the element acts on the tensor product of the
representations. -/
theorem actSquare_comul (V W : (nilpotent k G).FullSubcategory) (x : GroupAlgebraCompletion k G) :
    actSquare V W (comul k G x) = act (tensorObj V W) x := by
  rw [actSquare, action_comul (hasLength V) (hasLength W)]
  exact DFunLike.congr_fun (action_congr _ _) x

variable [Group.FG G]

/-- An element of the completed tensor square is determined by its actions on tensor products. -/
theorem actSquare_ext {y z : GroupAlgebraCompletion k (G × G)}
    (h : ∀ V W : (nilpotent k G).FullSubcategory, actSquare V W y = actSquare V W z) : y = z :=
  ext k _ fun m => by
    have h' := hasLength_external (hasLength (levelObj k G m)) (hasLength (levelObj k G m))
    rw [← joinLevels_action h' y, ← joinLevels_action h' z]
    exact congrArg (fun f : Module.End k (Level k G m ⊗[k] Level k G m) =>
      joinLevels k G m (f (1 ⊗ₜ[k] 1))) (h (levelObj k G m) (levelObj k G m))

/-- **The comultiplication of the endomorphisms of the fibre functor**: it carries `x` to the only
element of the completed tensor square that acts on every `V ⊗ W` as `x` acts on the tensor product
of the representations. -/
theorem comul_eq_iff {x : GroupAlgebraCompletion k G} {z : GroupAlgebraCompletion k (G × G)} :
    comul k G x = z ↔ ∀ V W : (nilpotent k G).FullSubcategory,
      actSquare V W z = ((fibreEquiv x).app (tensorObj V W)).hom :=
  ⟨fun h V W => h ▸ actSquare_comul V W x,
    fun h => actSquare_ext fun V W => (actSquare_comul V W x).trans (h V W).symm⟩

/-- **The Malcev Lie algebra consists of the elements that act on tensor products by the rule of
Leibniz.** -/
theorem mem_malcevLie_iff {x : GroupAlgebraCompletion k G} :
    x ∈ malcevLie k G ↔ ∀ V W : (nilpotent k G).FullSubcategory,
      ((fibreEquiv x).app (tensorObj V W)).hom =
        TensorProduct.map ((fibreEquiv x).app V).hom LinearMap.id +
          TensorProduct.map LinearMap.id ((fibreEquiv x).app W).hom := by
  refine (comul_eq_iff (z := includeLeft k G x + includeRight k G x)).trans
    (forall₂_congr fun V W => ?_)
  rw [map_add, actSquare, action_includeLeft (hasLength V) (hasLength W),
    action_includeRight (hasLength V) (hasLength W)]
  exact eq_comm

/-- **The group-like elements are those that act on tensor products factor by factor**: they are the
tensor automorphisms of the fibre functor. -/
theorem groupLike_iff {x : GroupAlgebraCompletion k G} :
    comul k G x = includeLeft k G x * includeRight k G x ↔
      ∀ V W : (nilpotent k G).FullSubcategory, ((fibreEquiv x).app (tensorObj V W)).hom =
        TensorProduct.map ((fibreEquiv x).app V).hom ((fibreEquiv x).app W).hom := by
  refine comul_eq_iff.trans (forall₂_congr fun V W => ?_)
  rw [actSquare_tensor]
  exact eq_comm

end FibreFunctor

end Checks.MalcevCompletion
