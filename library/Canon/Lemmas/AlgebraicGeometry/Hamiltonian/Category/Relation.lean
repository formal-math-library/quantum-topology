/-
Relations that Hamiltonian actions of products and powers of groups respect.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.PowerAction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.PowerMaps

/-!
# Relations between Hamiltonian actions

Two Hamiltonian actions of a product or of a power of groups respect an additive relation exactly
when the actions of the factors do.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Relates`: two actions respect a relation.

## Main results

* `FurtherTheorems.MooreTachikawa.relates_prod_iff`, `FurtherTheorems.MooreTachikawa.relates_power_iff`.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup

namespace FurtherTheorems.MooreTachikawa

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {P : PoissonAlgebra ℂ A}
  {Q : PoissonAlgebra ℂ B} {G H K : ComplexAlgebraicGroup} {R : A → B → Prop}

/-- Two actions respect a relation: their points preserve it and it holds for the values of their
moment maps. -/
structure Relates (R : A → B → Prop) (a : HamiltonianAction P G) (b : HamiltonianAction Q G) :
    Prop where
  act : ∀ g {x y}, R x y → R (a.act g x) (b.act g y)
  comoment : ∀ ξ, R (a.comoment ξ) (b.comoment ξ)

/-- A relation that contains zero and sums. -/
structure IsAdditive (R : A → B → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x y x' y'}, R x y → R x' y' → R (x + x') (y + y')

/-- The graph of an isomorphism is additive. -/
theorem isAdditive_algEquiv (e : A ≃ₐ[ℂ] B) : IsAdditive fun x y ↦ e x = y where
  zero := map_zero e
  add := by
    rintro x _ x' _ rfl rfl
    exact map_add e x x'

theorem Relates.pull {a : HamiltonianAction P G} {b : HamiltonianAction Q G} (h : Relates R a b)
    (φ : G.functions →ₐc[ℂ] K.functions) : Relates R (pullAction φ a) (pullAction φ b) where
  act g x y hxy := by
    rw [pullAction_act, pullAction_act]
    exact h.act _ hxy
  comoment ξ := h.comoment (PointDerivation.map φ ξ)

/-- Actions of a product respect a relation exactly when those of the factors do. -/
theorem relates_prod_iff (hR : IsAdditive R) {c : HamiltonianAction P (prodGroup G H)}
    {d : HamiltonianAction Q (prodGroup G H)} :
    Relates R c d ↔ Relates R (pullAction (inl G H) c) (pullAction (inl G H) d) ∧
      Relates R (pullAction (inr G H) c) (pullAction (inr G H) d) := by
  refine ⟨fun h ↦ ⟨h.pull _, h.pull _⟩, fun h ↦ ?_⟩
  rw [← prodAction_pullAction c, ← prodAction_pullAction d]
  refine ⟨fun p x y hxy ↦ ?_, fun ζ ↦ ?_⟩
  · rw [prodAction_act, prodAction_act]
    exact h.1.act _ (h.2.act _ hxy)
  · rw [prodAction_comoment, prodAction_comoment]
    exact hR.add (h.1.comoment _) (h.2.comoment _)

theorem relates_finPower_iff (hR : IsAdditive R) : ∀ {n : ℕ}
    {c : HamiltonianAction P (finPower G n)} {d : HamiltonianAction Q (finPower G n)},
    Relates R c d ↔
      ∀ i, Relates R (pullAction (finInclusion G i) c) (pullAction (finInclusion G i) d)
  | 0, c, d => by
    refine iff_of_true ⟨fun p x y h ↦ ?_, fun ξ ↦ ?_⟩ fun i ↦ i.elim0
    · obtain rfl : p = unitPoint := HamiltonianWitness.algHom_trivialGroup p unitPoint
      rwa [c.act_unitPoint, d.act_unitPoint]
    · have hξ : ξ = 0 := HamiltonianWitness.eq_zero_of_trivialGroup ξ
      rw [hξ, map_zero, map_zero]
      exact hR.zero
  | n + 1, c, d => by
    let c' : HamiltonianAction P (prodGroup G (finPower G n)) := c
    let d' : HamiltonianAction Q (prodGroup G (finPower G n)) := d
    rw [Fin.forall_fin_succ]
    refine (relates_prod_iff (c := c') (d := d') hR).trans (and_congr_right fun _ ↦
      (relates_finPower_iff hR).trans (forall_congr' fun i ↦ ?_))
    rw [← pullAction_comp, ← pullAction_comp]
    rfl

/-- Actions of a power respect a relation exactly when those of the factors do. -/
theorem relates_power_iff {ι : Type} [Finite ι] (hR : IsAdditive R)
    {c : HamiltonianAction P (power G ι)} {d : HamiltonianAction Q (power G ι)}
    {a : ι → HamiltonianAction P G} {b : ι → HamiltonianAction Q G}
    (hc : ∀ i, pullAction (inclusion G i) c = a i) (hd : ∀ i, pullAction (inclusion G i) d = b i) :
    Relates R c d ↔ ∀ i, Relates R (a i) (b i) := by
  obtain rfl : _ = a := funext hc
  obtain rfl : _ = b := funext hd
  exact (relates_finPower_iff hR).trans ((Finite.equivFin ι).forall_congr_right).symm

/-- What the factors of a power leave invariant modulo an ideal that they preserve, the power leaves
invariant. -/
theorem act_sub_mem_iff {ι : Type} [Finite ι] {c : HamiltonianAction P (power G ι)}
    {a : ι → HamiltonianAction P G} (hc : ∀ i, pullAction (inclusion G i) c = a i) {I : Ideal A}
    (hI : ∀ i g, ∀ x ∈ I, (a i).act g x ∈ I) {x : A} :
    (∀ p, c.act p x - x ∈ I) ↔ ∀ i g, (a i).act g x - x ∈ I := by
  obtain rfl : _ = a := funext hc
  refine ⟨fun h i g ↦ ?_, fun h p ↦ ?_⟩
  · rw [pullAction_act]
    exact h _
  · refine act_rel_of_inclusion (R := fun y _ ↦ y - x ∈ I) (d := c) (fun i g y _ h' ↦ ?_) p
      (x := x) (w := x) (by simp)
    rw [← sub_add_sub_cancel _ ((pullAction (inclusion G i) c).act g x), ← map_sub]
    exact add_mem (hI i g _ h') (h i g)

/-- A homomorphism acts on the first factor of a product. -/
theorem pullAction_extendLeft (φ : G.functions →ₐc[ℂ] K.functions) (a : HamiltonianAction P G) :
    pullAction φ (a.extendLeft Q) = (pullAction φ a).extendLeft Q :=
  hamiltonianAction_ext (fun g x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [pullAction_act, HamiltonianAction.act_extendLeft, HamiltonianAction.act_extendLeft,
        pullAction_act]) fun _ ↦ rfl

/-- A homomorphism acts on the second factor of a product. -/
theorem pullAction_extendRight (φ : G.functions →ₐc[ℂ] K.functions) (b : HamiltonianAction Q G) :
    pullAction φ (b.extendRight P) = (pullAction φ b).extendRight P :=
  hamiltonianAction_ext (fun g x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [pullAction_act, HamiltonianAction.act_extendRight, HamiltonianAction.act_extendRight,
        pullAction_act]) fun _ ↦ rfl

/-- A homomorphism acts diagonally on a product. -/
theorem pullAction_tensor (φ : G.functions →ₐc[ℂ] K.functions) (a : HamiltonianAction P G)
    (b : HamiltonianAction Q G) :
    pullAction φ (a.tensor b) = (pullAction φ a).tensor (pullAction φ b) :=
  hamiltonianAction_ext (fun g x ↦ by
    rw [pullAction_act, HamiltonianAction.tensor_act, HamiltonianAction.tensor_act, pullAction_act,
      pullAction_act]) fun _ ↦ rfl

/-- The first group acts on the first factor. -/
theorem pullAction_inl_externalAction (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    pullAction (inl G H) (externalAction a b) = a.extendLeft Q :=
  hamiltonianAction_ext (fun g x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [pullAction_act, externalAction_act, pullPoint_inl, pointFst_pointMk, pointSnd_pointMk,
        Algebra.TensorProduct.map_tmul, b.act_unitPoint, HamiltonianAction.act_extendLeft])
    fun ξ ↦ by
      rw [pullAction_comoment, externalAction_comoment, map_fst_map_inl, map_snd_map_inl, map_zero,
        tmul_zero, add_zero]
      rfl

/-- The second group acts on the second factor. -/
theorem pullAction_inr_externalAction (a : HamiltonianAction P G) (b : HamiltonianAction Q H) :
    pullAction (inr G H) (externalAction a b) = b.extendRight P :=
  hamiltonianAction_ext (fun g x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [pullAction_act, externalAction_act, pullPoint_inr, pointFst_pointMk, pointSnd_pointMk,
        Algebra.TensorProduct.map_tmul, a.act_unitPoint, HamiltonianAction.act_extendRight])
    fun ξ ↦ by
      rw [pullAction_comoment, externalAction_comoment, map_fst_map_inr, map_snd_map_inr, map_zero,
        zero_tmul, zero_add]
      rfl

/-- An action through the identity. -/
theorem pullAction_id (a : HamiltonianAction P G) : pullAction (BialgHom.id ℂ G.functions) a = a :=
  hamiltonianAction_ext (fun g x ↦ by rw [pullAction_act]; rfl) fun _ ↦ rfl

/-- An isomorphism of groups may be moved from one action to the other. -/
theorem relates_pullAction_iff (e : G.functions ≃ₐc[ℂ] K.functions) {a : HamiltonianAction P G}
    {b : HamiltonianAction Q K} : Relates R (pullAction e.toBialgHom a) b ↔
      Relates R a (pullAction e.symm.toBialgHom b) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.pull e.symm.toBialgHom
    rwa [← pullAction_comp, show e.symm.toBialgHom.comp e.toBialgHom = BialgHom.id ℂ _ from
      BialgHom.ext e.symm_apply_apply, pullAction_id] at this
  · have := h.pull e.toBialgHom
    rwa [← pullAction_comp, show e.toBialgHom.comp e.symm.toBialgHom = BialgHom.id ℂ _ from
      BialgHom.ext e.apply_symm_apply, pullAction_id] at this

section Maps

variable {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]

/-- The inclusion of a factor before the factors are relabelled. -/
theorem inclusion_comp_powerCongr_symm (σ : ι ≃ κ) (i : ι) :
    (inclusion G i).comp (powerCongr G σ).symm.toBialgHom = inclusion G (σ i) :=
  power_ext fun k f ↦ by
    obtain ⟨j, rfl⟩ := σ.surjective k
    refine (congrArg (inclusion G i) ((powerCongr G σ).symm_apply_eq.2
      (powerCongr_coordinate σ j f).symm)).trans ?_
    rcases eq_or_ne i j with rfl | h
    · rw [inclusion_coordinate, inclusion_coordinate]
    · rw [inclusion_coordinate_of_ne h, inclusion_coordinate_of_ne (σ.injective.ne h)]

/-- The inclusion of a factor of the first of two powers. -/
theorem inclusion_comp_powerSum_inl (e : ι ⊕ κ ≃ τ) (i : ι) : ((inclusion G i).comp
    (inl (power G ι) (power G κ))).comp (powerSum G e).symm.toBialgHom = inclusion G (e (.inl i)) :=
  power_ext fun t f ↦ by
    obtain ⟨j | k, rfl⟩ := e.surjective t
    · refine (congrArg ((inclusion G i).comp (inl _ _)) ((powerSum G e).symm_apply_eq.2
        (powerSum_fst e j f).symm)).trans ((congrArg (inclusion G i) (inl_fst _)).trans ?_)
      rcases eq_or_ne i j with rfl | h
      · rw [inclusion_coordinate, inclusion_coordinate]
      · rw [inclusion_coordinate_of_ne h,
          inclusion_coordinate_of_ne (e.injective.ne (Sum.inl_injective.ne h))]
    · refine (congrArg ((inclusion G i).comp (inl _ _)) ((powerSum G e).symm_apply_eq.2
        (powerSum_snd e k f).symm)).trans ((congrArg (inclusion G i) (inl_snd _)).trans ?_)
      rw [inclusion_coordinate_of_ne (e.injective.ne Sum.inl_ne_inr),
        CoalgHomClass.counit_comp_apply]
      exact AlgHomClass.commutes (inclusion G i) _

/-- The inclusion of a factor of the second of two powers. -/
theorem inclusion_comp_powerSum_inr (e : ι ⊕ κ ≃ τ) (k : κ) : ((inclusion G k).comp
    (inr (power G ι) (power G κ))).comp (powerSum G e).symm.toBialgHom = inclusion G (e (.inr k)) :=
  power_ext fun t f ↦ by
    obtain ⟨i | j, rfl⟩ := e.surjective t
    · refine (congrArg ((inclusion G k).comp (inr _ _)) ((powerSum G e).symm_apply_eq.2
        (powerSum_fst e i f).symm)).trans ((congrArg (inclusion G k) (inr_fst _)).trans ?_)
      rw [inclusion_coordinate_of_ne (e.injective.ne Sum.inr_ne_inl),
        CoalgHomClass.counit_comp_apply]
      exact AlgHomClass.commutes (inclusion G k) _
    · refine (congrArg ((inclusion G k).comp (inr _ _)) ((powerSum G e).symm_apply_eq.2
        (powerSum_snd e j f).symm)).trans ((congrArg (inclusion G k) (inr_snd _)).trans ?_)
      rcases eq_or_ne k j with rfl | h
      · rw [inclusion_coordinate, inclusion_coordinate]
      · rw [inclusion_coordinate_of_ne h,
          inclusion_coordinate_of_ne (e.injective.ne (Sum.inr_injective.ne h))]

/-- The inclusion of the only factor. -/
theorem powerUnique_symm (i : ι) (h : ∀ j, j = i) :
    (powerUnique G i h).symm.toBialgHom = inclusion G i :=
  power_ext fun j f ↦ by
    obtain rfl := h j
    exact ((powerUnique G j h).symm_apply_apply f).trans (inclusion_coordinate j f).symm

/-- The action of a power with relabelled factors. -/
theorem powerAction_comp {a : κ → HamiltonianAction P G}
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) (σ : ι ≃ κ)
    (h : Pairwise fun i j ↦ CommutingActions (a (σ i)) (a (σ j))) :
    powerAction (fun i ↦ a (σ i)) h =
      pullAction (powerCongr G σ).symm.toBialgHom (powerAction a ha) :=
  (eq_powerAction h fun i ↦ by
    rw [← pullAction_comp, inclusion_comp_powerCongr_symm, pullAction_inclusion_powerAction]).symm

/-- The action of a power with one factor. -/
theorem pullAction_powerUnique {a : ι → HamiltonianAction P G}
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) (i : ι) (h : ∀ j, j = i) :
    pullAction (powerUnique G i h).toBialgHom (a i) = powerAction a ha :=
  eq_powerAction ha fun j ↦ by
    obtain rfl := h j
    rw [← pullAction_comp, ← powerUnique_symm j h, show (powerUnique G j h).symm.toBialgHom.comp
      (powerUnique G j h).toBialgHom = BialgHom.id ℂ _ from
        BialgHom.ext (powerUnique G j h).symm_apply_apply, pullAction_id]

/-- Actions on the two factors of a product, the groups being factors of two powers. -/
theorem relates_external_iff {A' : Type} [CommRing A'] [Algebra ℂ A'] {P' : PoissonAlgebra ℂ A'}
    {R : A ⊗[ℂ] A' → B → Prop} (hR : IsAdditive R) (e : ι ⊕ κ ≃ τ)
    {c : HamiltonianAction P (power G ι)} {c' : HamiltonianAction P' (power G κ)}
    {d : HamiltonianAction Q (power G τ)} {a : ι → HamiltonianAction P G}
    {a' : κ → HamiltonianAction P' G} {b : τ → HamiltonianAction Q G}
    (hc : ∀ i, pullAction (inclusion G i) c = a i) (hc' : ∀ i, pullAction (inclusion G i) c' = a' i)
    (hd : ∀ i, pullAction (inclusion G i) d = b i) :
    Relates R (externalAction c c') (pullAction (powerSum G e).symm.toBialgHom d) ↔
      (∀ i, Relates R ((a i).extendLeft P') (b (e (.inl i)))) ∧
        ∀ k, Relates R ((a' k).extendRight P) (b (e (.inr k))) := by
  refine (relates_prod_iff hR).trans (and_congr (relates_power_iff hR (fun i ↦ ?_) fun i ↦ ?_)
    (relates_power_iff hR (fun k ↦ ?_) fun k ↦ ?_))
  · rw [pullAction_inl_externalAction, pullAction_extendLeft, hc]
  · rw [← pullAction_comp, ← pullAction_comp, inclusion_comp_powerSum_inl, hd]
  · rw [pullAction_inr_externalAction, pullAction_extendRight, hc']
  · rw [← pullAction_comp, ← pullAction_comp, inclusion_comp_powerSum_inr, hd]

end Maps

end FurtherTheorems.MooreTachikawa
