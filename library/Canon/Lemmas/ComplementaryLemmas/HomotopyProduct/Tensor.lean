import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Linear

/-!
# The product as a map of modules

Let `M` be a module over the ring space `A` of an `E∞`-ring.  There is exactly one linear map
`π_{n+1} A ⊗ π_0 M → π_{n+1} M` over `π_0 A` that takes the classes of two spheres to the class of
their product (`existsUnique_tensorMap`).  So the isomorphism that a flat coalgebra carries in each
degree is no choice: it is this map (`tensorEquiv_eq`).
-/

open scoped Topology unitInterval Topology.Homotopy TensorProduct
open GenLoop

noncomputable section

namespace ComplementaryLemmas.HomotopyProduct

universe u

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}

/-- Products with zero are zero. -/
theorem mulAct_zero (a : A.carrier) (c : P.mul.ops 2) : A.mulAct.act c ![a, A.zero] = A.zero := by
  have h := A.act_distrib 1 c (default : P.add.ops 0) ![a, A.zero] Fin.elim0
  have hu : Function.update ![a, A.zero] 1 (A.addAct.act default Fin.elim0) = ![a, A.zero] :=
    Function.update_eq_self 1 ![a, A.zero]
  rw [hu, Subsingleton.elim (P.distrib 1 c default) default] at h
  exact h.trans (congrArg (A.addAct.act default) (Subsingleton.elim _ _))

/-- The product `a·α` of a point of `A` with a sphere of `A`. -/
def smulSphere (c : P.mul.ops 2) (a : A.carrier) {n : ℕ} (α : Ω^ (Fin (n + 1)) A.carrier A.zero) :
    Ω^ (Fin (n + 1)) A.carrier A.zero :=
  ⟨⟨fun t => A.mulMap c (a, α t), by fun_prop⟩,
    fun t ht => (congrArg (fun x => A.mulMap c (a, x)) (α.2 t ht)).trans (mulAct_zero a c)⟩

variable {M : A.RingSpaceHomotopyModule} {n : ℕ} {R : A.Pi0Ring} (N : A.HomotopyModule R n)
  {N₀ N₁ : Type u} [AddCommGroup N₀] [Module R.ring N₀] [AddCommGroup N₁] [Module R.ring N₁]
  (e₀ : N₀ ≃ π_ 2 (M.seq.space 2) (M.seq.base 2))
  (e₁ : N₁ ≃ π_ (n + 3) (M.seq.space 2) (M.seq.base 2))

/-- There is exactly one linear map `π_{n+1} A ⊗ π_0 M → π_{n+1} M` that takes the classes of two
spheres to the class of their product. -/
theorem existsUnique_tensorMap (h₀ : ∀ x y, e₀ (x + y) = e₀ x * e₀ y)
    (h₁ : ∀ x y, e₁ (x + y) = e₁ x * e₁ y)
    (s₀ : ∀ (a : A.carrier) (γ γ' : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2)),
      (∀ t, γ' t = M.act 2 (a, γ t)) → e₀ (R.equiv.symm (.mk a) • e₀.symm ⟦γ⟧) = ⟦γ'⟧)
    (s₁ : ∀ (a : A.carrier) (δ δ' : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2)),
      (∀ t, δ' t = M.act 2 (a, δ t)) → e₁ (R.equiv.symm (.mk a) • e₁.symm ⟦δ⟧) = ⟦δ'⟧) :
    ∃! μ : N.mod ⊗[R.ring] N₀ →ₗ[R.ring] N₁,
      ∀ (α : Ω^ (Fin (n + 1)) A.carrier A.zero)
        (γ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2))
        (δ : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2)), IsHomotopyProduct M α γ δ →
          e₁ (μ (N.equiv.symm ⟦α⟧ ⊗ₜ e₀.symm ⟦γ⟧)) = ⟦δ⟧ := by
  obtain ⟨c⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  -- every element has a representative
  have hx (x : N.mod) : ∃ α, N.equiv.symm (Quotient.mk' α) = x :=
    let ⟨α, hα⟩ := Quotient.exists_rep (N.equiv x)
    ⟨α, N.equiv.symm_apply_eq.2 hα⟩
  have hy (y : N₀) : ∃ γ, e₀.symm (Quotient.mk' γ) = y :=
    let ⟨γ, hγ⟩ := Quotient.exists_rep (e₀ y)
    ⟨γ, e₀.symm_apply_eq.2 hγ⟩
  have hr (r : R.ring) : ∃ a, R.equiv.symm (.mk a) = r :=
    let ⟨a, ha⟩ := Quotient.exists_rep (R.equiv r)
    ⟨a, R.equiv.symm_apply_eq.2 ha⟩
  -- the product of elements
  let f (x : N.mod) (y : N₀) : N₁ := e₁.symm (classProduct M n (N.equiv x) (e₀ y))
  have hf (x : N.mod) (y : N₀) : e₁ (f x y) = classProduct M n (N.equiv x) (e₀ y) :=
    e₁.apply_symm_apply _
  have hf' (α : Ω^ (Fin (n + 1)) A.carrier A.zero)
      (γ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2)) :
      f (N.equiv.symm (Quotient.mk' α)) (e₀.symm (Quotient.mk' γ)) =
        e₁.symm (classProduct M n (Quotient.mk' α) (Quotient.mk' γ)) :=
    congrArg e₁.symm (congrArg₂ (classProduct M n) (N.equiv.apply_symm_apply _)
      (e₀.apply_symm_apply _))
  have add_left (x x' : N.mod) (y : N₀) : f (x + x') y = f x y + f x' y := by
    refine e₁.injective ?_
    rw [h₁, hf, hf, hf, N.map_add, classProduct_mul_left]
  have add_right (x : N.mod) (y y' : N₀) : f x (y + y') = f x y + f x y' := by
    refine e₁.injective ?_
    rw [h₁, hf, hf, hf, h₀, classProduct_mul_right]
  have smul_left (r : R.ring) (x : N.mod) (y : N₀) : f (r • x) y = r • f x y := by
    obtain ⟨a, rfl⟩ := hr r
    obtain ⟨α, rfl⟩ := hx x
    obtain ⟨γ, rfl⟩ := hy y
    obtain ⟨δ, h⟩ := exists_isHomotopyProduct M α γ
    let δ' : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2) :=
      ⟨⟨fun v => M.act 2 (a, δ v), by fun_prop⟩, fun v hv =>
        (congrArg (fun x => M.act 2 (a, x)) (δ.2 v hv)).trans (M.act_base 2 a)⟩
    have h' : IsHomotopyProduct M (smulSphere c a α) γ δ' :=
      h.smul_left (fun _ => rfl) fun _ => rfl
    have hα := N.equiv.eq_symm_apply.2 (N.map_smul a c α (smulSphere c a α) fun _ => rfl)
    have hδ := e₁.eq_symm_apply.2 (s₁ a δ δ' fun _ => rfl)
    exact (congrArg (fun x => f x _) hα).trans ((hf' _ γ).trans
      ((congrArg e₁.symm (isHomotopyProduct_iff_classProduct.1 h')).trans (hδ.symm.trans
        (congrArg _ ((hf' α γ).trans
          (congrArg e₁.symm (isHomotopyProduct_iff_classProduct.1 h))).symm))))
  have smul_right (r : R.ring) (x : N.mod) (y : N₀) : f x (r • y) = r • f x y := by
    refine Eq.trans ?_ (smul_left r x y)
    obtain ⟨a, rfl⟩ := hr r
    obtain ⟨α, rfl⟩ := hx x
    obtain ⟨γ, rfl⟩ := hy y
    let γ' : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2) :=
      ⟨⟨fun v => M.act 2 (a, γ v), by fun_prop⟩, fun v hv =>
        (congrArg (fun x => M.act 2 (a, x)) (γ.2 v hv)).trans (M.act_base 2 a)⟩
    have hα := N.equiv.eq_symm_apply.2 (N.map_smul a c α (smulSphere c a α) fun _ => rfl)
    have hγ := e₀.eq_symm_apply.2 (s₀ a γ γ' fun _ => rfl)
    exact (congrArg (f _) hγ).trans ((hf' α γ').trans ((congrArg e₁.symm
      (classProduct_smul_right (fun _ => rfl) fun _ => rfl)).trans ((hf' _ γ).symm.trans
        (congrArg (fun x => f x _) hα.symm))))
  let μ : N.mod ⊗[R.ring] N₀ →ₗ[R.ring] N₁ :=
    TensorProduct.lift (LinearMap.mk₂ R.ring f add_left smul_left add_right smul_right)
  have hμ (α : Ω^ (Fin (n + 1)) A.carrier A.zero)
      (γ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2))
      (δ : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2)) (h : IsHomotopyProduct M α γ δ) :
      e₁ (μ (N.equiv.symm ⟦α⟧ ⊗ₜ e₀.symm ⟦γ⟧)) = ⟦δ⟧ :=
    (congrArg e₁ (hf' α γ)).trans ((e₁.apply_symm_apply _).trans
      (isHomotopyProduct_iff_classProduct.1 h))
  refine ⟨μ, hμ, fun ν hν => TensorProduct.ext' fun x y => ?_⟩
  obtain ⟨α, rfl⟩ := hx x
  obtain ⟨γ, rfl⟩ := hy y
  obtain ⟨δ, h⟩ := exists_isHomotopyProduct M α γ
  exact e₁.injective ((hν α γ δ h).trans (hμ α γ δ h).symm)

/-- The isomorphism of a flat coalgebra in degree `n + 1` is the only linear map that takes the
classes of two spheres to the class of their product. -/
theorem tensorEquiv_eq (C : A.FlatCoalgebra) (n : ℕ)
    (μ : (C.higher n).mod ⊗[C.pi0Ring.ring] C.coalg.obj →ₗ[C.pi0Ring.ring] C.homotopyModule n)
    (hμ : ∀ α γ δ, IsHomotopyProduct C.toModule α γ δ → C.homotopyEquiv n
      (μ ((C.higher n).equiv.symm ⟦α⟧ ⊗ₜ C.pi0Equiv.symm ⟦γ⟧)) = ⟦δ⟧) :
    μ = (C.tensorEquiv n).toLinearMap :=
  (existsUnique_tensorMap (C.higher n) C.pi0Equiv (C.homotopyEquiv n) C.pi0Equiv_add
    (C.homotopyEquiv_add n) C.pi0Equiv_smul (C.homotopyEquiv_smul n)).unique hμ
      fun α γ δ h => C.tensorEquiv_tmul n α γ δ h

end ComplementaryLemmas.HomotopyProduct
