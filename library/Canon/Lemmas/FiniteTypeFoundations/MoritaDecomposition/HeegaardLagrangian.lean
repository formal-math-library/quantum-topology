import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.Closed
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TripleReading
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.OrzechProperty

/-!
# The Lagrangian projection of a splitting, on groups

A surface group `G` receives the free group of a surface with one boundary circle and maps back to
the quotient by the relator, and two free groups of rank `g` receive `G` so that no homomorphism
of them to a commutative group agrees on `G` but the trivial one: this is what a Heegaard
splitting of a simply connected space gives.  Then the classes split into the kernels of the two
pieces, both isotropic: the projection `P` to the first kernel along the second satisfies
`Ω P + Pᵀ Ω = Ω`.

## Main results

* `FiniteTypeFoundations.eq_one_of_comp_eq_one`: the free group generates up to commutators.
* `FiniteTypeFoundations.exists_lagrangian_projection`: the projection.
-/

open Matrix Function
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore

variable {g : ℕ}

/-- The class as a homomorphism. -/
def classMap (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Vec g) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (cl x)) fun x y => by simp

/-- Every vector is a class. -/
theorem cl_surjective : Surjective (cl : FreeGroup (Fin g ⊕ Fin g) → Vec g) := fun v => by
  have h : ∀ (s : Finset (Fin g ⊕ Fin g)), ∃ x, cl x = ∑ a ∈ s, v a • (Pi.single a 1 : Vec g) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert a s ha ih =>
      obtain ⟨x, hx⟩ := ih
      refine ⟨FreeGroup.of a ^ v a * x, ?_⟩
      have hz : cl (FreeGroup.of a ^ v a) = v a • cl (FreeGroup.of a) :=
        congrArg Multiplicative.toAdd (map_zpow (classMap g) (FreeGroup.of a) (v a))
      rw [cl_mul, hz, cl_of, hx, Finset.sum_insert ha]
  obtain ⟨x, hx⟩ := h Finset.univ
  refine ⟨x, hx.trans (funext fun a => ?_)⟩
  simp [Finset.sum_apply, Pi.single_apply]

/-- An additive function of the words is linear in the classes. -/
theorem eq_of_cl_eq {A : Type*} [CommGroup A] (f : FreeGroup (Fin g ⊕ Fin g) →* A)
    {x y : FreeGroup (Fin g ⊕ Fin g)} (h : cl x = cl y) : f x = f y := by
  have key : ∀ z, Additive.ofMul (f z) = ∑ a, cl z a • Additive.ofMul (f (FreeGroup.of a)) :=
    eq_sum_of_additive (fun z => Additive.ofMul (f z)) fun a b => by rw [map_mul, ofMul_mul]
  exact Additive.ofMul.injective ((key x).trans (h ▸ (key y).symm))

/-- The corner of the relator under a homomorphism to unitriangular matrices is the form. -/
theorem d_surfaceRelator (Θ : FreeGroup (Fin g ⊕ Fin g) →* Unitriangular ℤ) :
    (Θ (Surface.surfaceRelator g)).d =
      (fun a => (Θ (FreeGroup.of a)).a) ⬝ᵥ omegaMatrix g *ᵥ fun a => (Θ (FreeGroup.of a)).b := by
  have key : ∀ (n : ℕ) (u v : Fin n → Unitriangular ℤ),
      (List.ofFn fun i => ⁅u i, v i⁆).prod.a = 0 ∧
        (List.ofFn fun i => ⁅u i, v i⁆).prod.d =
          ∑ i, ((u i).a * (v i).b - (v i).a * (u i).b) := by
    intro n
    induction n with
    | zero => intro u v; simp [Unitriangular.one_eq]
    | succ n ih =>
      intro u v
      obtain ⟨ha, hd⟩ := ih (fun i => u i.succ) fun i => v i.succ
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Unitriangular.mul_eq]
      dsimp only
      rw [ha, hd]
      simp [Unitriangular.commutator_eq]
  have hR : Θ (Surface.surfaceRelator g) = (List.ofFn fun i : Fin g =>
      ⁅Θ (FreeGroup.of (Sum.inl i)), Θ (FreeGroup.of (Sum.inr i))⁆).prod := by
    simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  rw [hR, (key g _ _).2, ← omega_eq_dotProduct, omega_apply]

/-- The readings with vanishing last entry above the diagonal. -/
def planeLevel : Subgroup (Unitriangular ℤ) where
  carrier := {u | u.c = 0 ∧ u.e = 0 ∧ u.f = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' hu hv := by simp_all [Unitriangular.mul_eq]
  inv_mem' hu := by simp_all [Unitriangular.inv_eq]

/-- Two functions with vanishing pairing read the relator trivially. -/
theorem tripleReading_surfaceRelator_eq_one (u v : Vec g)
    (h : u ⬝ᵥ omegaMatrix g *ᵥ v = 0) :
    tripleReading u v 0 (Surface.surfaceRelator g) = 1 := by
  have hmem : ∀ x, tripleReading u v 0 x ∈ planeLevel := fun x => by
    induction x using FreeGroup.induction_on with
    | C1 => simp [planeLevel, Unitriangular.one_eq]
    | of a => simp [tripleReading, planeLevel]
    | inv_of a ha => rw [map_inv]; exact inv_mem ha
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  obtain ⟨hc, he, hf⟩ := hmem (Surface.surfaceRelator g)
  obtain ⟨ha, hb, -⟩ := tripleReading_abc u v (0 : Vec g) (Surface.surfaceRelator g)
  have hz : ∀ w : Vec g, Multiplicative.toAdd (weightSum w (Surface.surfaceRelator g)) = 0 :=
    fun w => congrArg Multiplicative.toAdd
      ((eq_of_cl_eq (weightSum w) (y := 1) (by simp [cl_surfaceRelator])).trans (map_one _))
  ext
  · simpa [Unitriangular.one_eq] using ha.trans (hz u)
  · simpa [Unitriangular.one_eq] using hb.trans (hz v)
  · simpa [Unitriangular.one_eq] using hc
  · rw [d_surfaceRelator]
    simpa [tripleReading, Unitriangular.one_eq] using h
  · simpa [Unitriangular.one_eq] using he
  · simpa [Unitriangular.one_eq] using hf

/-- A matrix that keeps vanishing of the symplectic pairing multiplies it. -/
theorem exists_eq_smul_omegaMatrix {B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ∀ u v : Vec g, u ⬝ᵥ omegaMatrix g *ᵥ v = 0 → u ⬝ᵥ B *ᵥ v = 0) :
    ∃ l : ℤ, B = l • omegaMatrix g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨0, Matrix.ext fun a => isEmptyElim a⟩
  have hpair : ∀ a b, (Pi.single a 1 : Vec g) ⬝ᵥ B *ᵥ Pi.single b 1 = B a b := fun a b => by
    simp
  have hzero : ∀ a b, omegaMatrix g a b = 0 → B a b = 0 := fun a b e => by
    rw [← hpair]
    exact h _ _ (by simpa using e)
  let a : Fin g → Vec g := fun i => Pi.single (.inl i) 1
  let b : Fin g → Vec g := fun i => Pi.single (.inr i) 1
  have hdiag : ∀ i j : Fin g, i ≠ j → B (.inl i) (.inr i) = B (.inl j) (.inr j) := fun i j hij => by
    have e := h (a i + a j) (b i - b j) (by
      simp [a, b, Matrix.mulVec_sub, omegaMatrix, Matrix.J, hij, Ne.symm hij])
    have e1 : B (.inl i) (.inr j) = 0 := hzero _ _ (by simp [omegaMatrix, Matrix.J, hij])
    have e2 : B (.inl j) (.inr i) = 0 := hzero _ _ (by simp [omegaMatrix, Matrix.J, Ne.symm hij])
    simp [a, b, Matrix.mulVec_sub, e1, e2] at e
    linarith
  have hskew : ∀ i : Fin g, B (.inr i) (.inl i) = -B (.inl i) (.inr i) := fun i => by
    have e := h (a i + b i) (a i + b i) (by
      simp [a, b, Matrix.mulVec_add, omegaMatrix, Matrix.J])
    have e1 : B (.inl i) (.inl i) = 0 := hzero _ _ (by simp [omegaMatrix, Matrix.J])
    have e2 : B (.inr i) (.inr i) = 0 := hzero _ _ (by simp [omegaMatrix, Matrix.J])
    simp [a, b, Matrix.mulVec_add, e1, e2] at e
    linarith
  refine ⟨B (.inl ⟨0, hg⟩) (.inr ⟨0, hg⟩), Matrix.ext fun p q => ?_⟩
  rcases p with i | i <;> rcases q with j | j <;> by_cases hij : i = j
  all_goals try (rw [hzero _ _ (by simp [omegaMatrix, Matrix.J, hij])]
                 simp [omegaMatrix, Matrix.J, hij]
                 done)
  · subst hij
    by_cases hi : i = ⟨0, hg⟩
    · subst hi; simp [omegaMatrix, Matrix.J]
    · simp [omegaMatrix, Matrix.J, hdiag i _ hi]
  · subst hij
    rw [hskew]
    by_cases hi : i = ⟨0, hg⟩
    · subst hi; simp [omegaMatrix, Matrix.J]
    · simp [omegaMatrix, Matrix.J, hdiag i _ hi]

section Groups

variable {G P : Type} [Group G] [Group P] (q : FreeGroup (Fin g ⊕ Fin g) →* P)
  (hq : Surjective q)
  (hlift : ∀ (H : Type) [Group H] (f : FreeGroup (Fin g ⊕ Fin g) →* H),
    f (Surface.surfaceRelator g) = 1 → ∃ f' : P →* H, f'.comp q = f)
  (hR : q (Surface.surfaceRelator g) = 1)
  (ι : FreeGroup (Fin g ⊕ Fin g) →* G) (c : G →* P) (hc : c.comp ι = q) (ψ : G ≃* P)

include hq hlift hc in
/-- The change of classes by the back map. -/
theorem exists_class_transfer :
    ∃ (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (η : G →* Multiplicative (Vec g)),
      IsUnit M.det ∧ (∀ x, η (ι x) = Multiplicative.ofAdd (cl x)) ∧
        ∀ x, η (ψ.symm (q x)) = Multiplicative.ofAdd (M *ᵥ cl x) := by
  obtain ⟨cq, hcq⟩ := hlift _ (classMap g) (by simp [classMap, cl_surfaceRelator])
  let η := cq.comp c
  have hη : ∀ x, η (ι x) = Multiplicative.ofAdd (cl x) := fun x => by
    rw [MonoidHom.comp_apply, show c (ι x) = q x from DFunLike.congr_fun hc x]
    exact DFunLike.congr_fun hcq x
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    Matrix.of fun p a => Multiplicative.toAdd (η (ψ.symm (q (FreeGroup.of a)))) p
  have hM : ∀ x, η (ψ.symm (q x)) = Multiplicative.ofAdd (M *ᵥ cl x) := fun x => by
    refine DFunLike.congr_fun (f := η.comp (ψ.symm.toMonoidHom.comp q))
      (g := (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom).comp (classMap g))
      (FreeGroup.ext_hom _ _ fun a => Multiplicative.toAdd.injective (funext fun p => ?_)) x
    simp [classMap, M]
  have hsurj : Surjective M.mulVecLin := fun v => by
    obtain ⟨x, rfl⟩ := cl_surjective v
    obtain ⟨y, hy⟩ := hq (ψ (ι x))
    refine ⟨cl y, Multiplicative.ofAdd.injective ((hM y).symm.trans ?_)⟩
    rw [hy, ψ.symm_apply_apply]
    exact hη x
  refine ⟨M, η, ?_, hη, hM⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  exact hsurj

include hq hlift hc ψ in
/-- **A homomorphism to a commutative group that kills the free group kills the group.** -/
theorem eq_one_of_comp_eq_one {A : Type} [CommGroup A] (χ : G →* A) (h : χ.comp ι = 1) :
    χ = 1 := by
  obtain ⟨M, η, hM, hι, hψ⟩ := exists_class_transfer q hq hlift ι c hc ψ
  have key : ∀ x y, η (ι x) = η (ψ.symm (q y)) → χ (ψ.symm (q y)) = χ (ι x) := by
    intro x y e
    obtain ⟨z, hz⟩ := hq (ψ (ι x))
    have hz' : ψ.symm (q z) = ι x := by rw [hz, ψ.symm_apply_apply]
    rw [← hz', hψ, hψ] at e
    rw [← hz']
    have hcl : cl y = cl z :=
      ((Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).2 hM))
        (Multiplicative.ofAdd.injective e)).symm
    exact eq_of_cl_eq (χ.comp (ψ.symm.toMonoidHom.comp q)) (x := y) (y := z) hcl
  refine MonoidHom.ext fun w => ?_
  obtain ⟨y, hy⟩ := hq (ψ w)
  obtain ⟨x, hx⟩ := cl_surjective (M *ᵥ cl y)
  rw [show w = ψ.symm (q y) by rw [hy, ψ.symm_apply_apply],
    key x y (by rw [hι, hψ, hx])]
  exact DFunLike.congr_fun h x

include hq hlift hR hc ψ in
/-- **The classes read in the group are isotropic.** -/
theorem dotProduct_omegaMatrix_eq_zero (Θ : G →* Unitriangular ℤ) :
    (fun a => (Θ (ι (FreeGroup.of a))).a) ⬝ᵥ omegaMatrix g *ᵥ
      (fun a => (Θ (ι (FreeGroup.of a))).b) = 0 := by
  obtain ⟨M, η, hM, hι, hψ⟩ := exists_class_transfer q hq hlift ι c hc ψ
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 hM
  -- the transfer of linear forms
  have htr : ∀ (χ : G →* Multiplicative ℤ),
      (fun a => Multiplicative.toAdd (χ (ψ.symm (q (FreeGroup.of a))))) =
        Mᵀ *ᵥ fun a => Multiplicative.toAdd (χ (ι (FreeGroup.of a))) := by
    intro χ
    let L : Multiplicative (Vec g) →* Multiplicative ℤ := MonoidHom.mk'
      (fun v => Multiplicative.ofAdd
        ((fun a => Multiplicative.toAdd (χ (ι (FreeGroup.of a)))) ⬝ᵥ Multiplicative.toAdd v))
      fun v w => by rw [toAdd_mul, dotProduct_add]; rfl
    have hL : ∀ v : Vec g, Multiplicative.toAdd (L (Multiplicative.ofAdd v)) =
        (fun a => Multiplicative.toAdd (χ (ι (FreeGroup.of a)))) ⬝ᵥ v := fun v => rfl
    have hχ : χ = L.comp η := by
      refine mul_inv_eq_one.1 (eq_one_of_comp_eq_one q hq hlift ι c hc ψ (χ * (L.comp η)⁻¹)
        (FreeGroup.ext_hom _ _ fun a => ?_))
      simp [hι, L]
    funext a
    rw [DFunLike.congr_fun hχ, MonoidHom.comp_apply, hψ, hL, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec]
    simp
  -- the relation kept by the transfer
  have hkeep : ∀ u v : Vec g, u ⬝ᵥ omegaMatrix g *ᵥ v = 0 →
      u ⬝ᵥ (M * omegaMatrix g * Mᵀ) *ᵥ v = 0 := by
    intro u v huv
    obtain ⟨T, hT⟩ := hlift _ (tripleReading u v 0) (tripleReading_surfaceRelator_eq_one u v huv)
    let Ψ : G →* Unitriangular ℤ := T.comp c
    have hΨ : ∀ x, Ψ (ι x) = tripleReading u v 0 x := fun x => by
      rw [MonoidHom.comp_apply, show c (ι x) = q x from DFunLike.congr_fun hc x]
      exact DFunLike.congr_fun hT x
    let χa : G →* Multiplicative ℤ :=
      (MonoidHom.mk' (fun w => Multiplicative.ofAdd w.a) fun w w' => rfl).comp Ψ
    let χb : G →* Multiplicative ℤ :=
      (MonoidHom.mk' (fun w => Multiplicative.ofAdd w.b) fun w w' => rfl).comp Ψ
    have e := d_surfaceRelator (Ψ.comp (ψ.symm.toMonoidHom.comp q))
    have hua := htr χa
    have hvb := htr χb
    simp only [χa, χb, MonoidHom.comp_apply, MonoidHom.mk'_apply, toAdd_ofAdd, hΨ, tripleReading,
      FreeGroup.lift_apply_of] at hua hvb
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hR, map_one, hua, hvb] at e
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    exact e.symm
  obtain ⟨l, hl⟩ := exists_eq_smul_omegaMatrix hkeep
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [dotProduct]
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    have e : omegaMatrix g = 0 := by
      have h1 := congrArg (fun X => M⁻¹ * X * Mᵀ⁻¹) hl
      simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hM,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_transpose M hM)] using h1
    have := congrFun (congrFun e (.inl ⟨0, hg⟩)) (.inr ⟨0, hg⟩)
    simp [omegaMatrix, Matrix.J] at this
  let χa : G →* Multiplicative ℤ :=
    (MonoidHom.mk' (fun w => Multiplicative.ofAdd w.a) fun w w' => rfl).comp Θ
  let χb : G →* Multiplicative ℤ :=
    (MonoidHom.mk' (fun w => Multiplicative.ofAdd w.b) fun w w' => rfl).comp Θ
  have e := d_surfaceRelator (Θ.comp (ψ.symm.toMonoidHom.comp q))
  have hua := htr χa
  have hvb := htr χb
  simp only [χa, χb, MonoidHom.comp_apply, MonoidHom.mk'_apply, toAdd_ofAdd] at hua hvb
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hR, map_one, hua, hvb] at e
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hl, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_left hl0

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] (i₁ : G →* G₁) (i₂ : G →* G₂)

/-- The exponents of the generators as a homomorphism. -/
def exponentMap (g : ℕ) : FreeGroup (Fin g) →* Multiplicative (Fin g → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

include hq hlift hR hc ψ in
/-- **The Lagrangian projection.** -/
theorem exists_lagrangian_projection (e₁ : G₁ ≃* FreeGroup (Fin g))
    (e₂ : G₂ ≃* FreeGroup (Fin g))
    (htriv : ∀ (A : Type) [CommGroup A] (f₁ : G₁ →* A) (f₂ : G₂ →* A),
      f₁.comp i₁ = f₂.comp i₂ → f₁ = 1 ∧ f₂ = 1) :
    ∃ L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      omegaMatrix g * L + Lᵀ * omegaMatrix g = omegaMatrix g ∧
      (∀ (A : Type) [AddCommGroup A] (χ : Vec g →+ A),
        (∃ s₁ : G₁ →* Multiplicative A,
          ∀ x, s₁ (i₁ (ι x)) = Multiplicative.ofAdd (χ (cl x - L *ᵥ cl x))) ∧
        ∃ s₂ : G₂ →* Multiplicative A,
          ∀ x, s₂ (i₂ (ι x)) = Multiplicative.ofAdd (χ (L *ᵥ cl x))) ∧
      ∀ (A : Type) [CommGroup A] (x y : FreeGroup (Fin g ⊕ Fin g)),
        (∀ s₁ : G₁ →* A, cl y = L *ᵥ cl x → s₁ (i₁ (ι y)) = 1) ∧
        ∀ s₂ : G₂ →* A, cl y = cl x - L *ᵥ cl x → s₂ (i₂ (ι y)) = 1 := by
  -- the two pieces on the classes
  let n₁ : G →* Multiplicative (Fin g → ℤ) := (exponentMap g).comp (e₁.toMonoidHom.comp i₁)
  let n₂ : G →* Multiplicative (Fin g → ℤ) := (exponentMap g).comp (e₂.toMonoidHom.comp i₂)
  let K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    Matrix.of fun p a => Sum.elim (Multiplicative.toAdd (n₁ (ι (FreeGroup.of a))))
      (Multiplicative.toAdd (n₂ (ι (FreeGroup.of a)))) p
  have hK : ∀ x, K *ᵥ cl x =
      Sum.elim (Multiplicative.toAdd (n₁ (ι x))) (Multiplicative.toAdd (n₂ (ι x))) := by
    intro x
    funext p
    have key := eq_sum_of_additive (g := g)
      (fun z => Sum.elim (Multiplicative.toAdd (n₁ (ι z))) (Multiplicative.toAdd (n₂ (ι z))) p)
      (fun z z' => by rcases p with p | p <;> simp [map_mul]) x
    rw [key]
    simp [Matrix.mulVec, dotProduct, K, mul_comm]
  -- the classes of the pieces span
  have hsurj : Surjective K.mulVecLin := by
    let N : Submodule ℤ (Fin g ⊕ Fin g → ℤ) := LinearMap.range K.mulVecLin
    let j₁ : (Fin g → ℤ) →+ (Fin g ⊕ Fin g → ℤ) :=
      ⟨⟨fun v => Sum.elim v (0 : Fin g → ℤ), by funext p; rcases p with p | p <;> rfl⟩,
        fun v w => by funext p; rcases p with p | p <;> simp⟩
    let j₂ : (Fin g → ℤ) →+ (Fin g ⊕ Fin g → ℤ) :=
      ⟨⟨fun v => -Sum.elim (0 : Fin g → ℤ) v, by funext p; rcases p with p | p <;> simp⟩,
        fun v w => by funext p; rcases p with p | p <;> simp [add_comm]⟩
    let π : (Fin g ⊕ Fin g → ℤ) →+ (Fin g ⊕ Fin g → ℤ) ⧸ N := N.mkQ.toAddMonoidHom
    let f₁ : G₁ →* Multiplicative ((Fin g ⊕ Fin g → ℤ) ⧸ N) :=
      (AddMonoidHom.toMultiplicative (π.comp j₁)).comp ((exponentMap g).comp e₁.toMonoidHom)
    let f₂ : G₂ →* Multiplicative ((Fin g ⊕ Fin g → ℤ) ⧸ N) :=
      (AddMonoidHom.toMultiplicative (π.comp j₂)).comp ((exponentMap g).comp e₂.toMonoidHom)
    have hf : f₁.comp i₁ = f₂.comp i₂ := by
      refine mul_inv_eq_one.1 (eq_one_of_comp_eq_one q hq hlift ι c hc ψ
        ((f₁.comp i₁) * (f₂.comp i₂)⁻¹) (MonoidHom.ext fun x => ?_))
      apply Multiplicative.toAdd.injective
      change π (j₁ (Multiplicative.toAdd (n₁ (ι x)))) +
        -π (j₂ (Multiplicative.toAdd (n₂ (ι x)))) = 0
      rw [← map_neg, ← map_add]
      refine (Submodule.Quotient.mk_eq_zero N).2 ⟨cl x, (hK x).trans ?_⟩
      funext p
      rcases p with p | p <;> simp [j₁, j₂]
    obtain ⟨h₁, h₂⟩ := htriv _ f₁ f₂ hf
    have hbasis : ∀ p, (Pi.single p 1 : Fin g ⊕ Fin g → ℤ) ∈ N := by
      rintro (p | p)
      · have := congrArg Multiplicative.toAdd
          (DFunLike.congr_fun h₁ (e₁.symm (FreeGroup.of p)))
        have e : j₁ (Pi.single p 1) = (Pi.single (Sum.inl p) 1 : Fin g ⊕ Fin g → ℤ) := by
          funext q; rcases q with q | q <;> simp [j₁, Pi.single_apply]
        rw [← e]
        exact (Submodule.Quotient.mk_eq_zero N).1 (by simpa [f₁, exponentMap, π] using this)
      · have := congrArg Multiplicative.toAdd
          (DFunLike.congr_fun h₂ (e₂.symm (FreeGroup.of p)))
        have e : -j₂ (Pi.single p 1) = (Pi.single (Sum.inr p) 1 : Fin g ⊕ Fin g → ℤ) := by
          funext q; rcases q with q | q <;> simp [j₂, Pi.single_apply]
        rw [← e]
        exact N.neg_mem ((Submodule.Quotient.mk_eq_zero N).1
          (by simpa [f₂, exponentMap, π] using this))
    intro v
    have : v ∈ N := by
      rw [show v = ∑ p, v p • (Pi.single p 1 : Fin g ⊕ Fin g → ℤ) from funext fun a => by
        simp [Finset.sum_apply, Pi.single_apply]]
      exact Submodule.sum_mem _ fun p _ => N.smul_mem _ (hbasis p)
    exact this
  have hKdet : IsUnit K.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    exact hsurj
  set Ω := omegaMatrix g with hΩ
  let D : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := Matrix.fromBlocks 0 0 0 1
  -- the pieces are isotropic
  have hiso : D * (K * Ω * Kᵀ) + K * Ω * Kᵀ * D = K * Ω * Kᵀ := by
    have hz : ∀ (k : G →* FreeGroup (Fin g)) (p r : Fin g),
        (fun a => Multiplicative.toAdd (exponentMap g (k (ι (FreeGroup.of a)))) p) ⬝ᵥ
          Ω *ᵥ (fun a => Multiplicative.toAdd (exponentMap g (k (ι (FreeGroup.of a)))) r) = 0 := by
      intro k p r
      let T : FreeGroup (Fin g) →* Unitriangular ℤ :=
        tripleReading (Pi.single p (1 : ℤ)) (Pi.single r 1) 0
      have hw : ∀ s w, Multiplicative.toAdd (weightSum (Pi.single s (1 : ℤ)) w) =
          Multiplicative.toAdd (exponentMap g w) s := fun s w => by
        refine congrArg Multiplicative.toAdd (DFunLike.congr_fun (f := weightSum (Pi.single s 1))
          (g := (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ) s)).comp
            (exponentMap g)) (FreeGroup.ext_hom _ _ fun i => ?_) w)
        simp [weightSum, exponentMap, Pi.single_apply, eq_comm]
      have e := dotProduct_omegaMatrix_eq_zero q hq hlift hR ι c hc ψ (T.comp k)
      simp only [MonoidHom.comp_apply, T, (tripleReading_abc _ _ _ _).1,
        (tripleReading_abc _ _ _ _).2.1, hw] at e
      exact e
    have hent : ∀ p r, (K * Ω * Kᵀ) p r = K p ⬝ᵥ Ω *ᵥ K r := fun p r => by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    ext (p | p) (r | r) <;>
      simp only [Matrix.add_apply, Matrix.mul_apply (M := D), Matrix.mul_apply (N := D),
        Fintype.sum_sum_type, D, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
        zero_mul, mul_zero, ite_mul, mul_ite, one_mul, mul_one, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add, add_zero]
    · rw [hent]
      exact (hz (e₁.toMonoidHom.comp i₁) p r).symm
    · rw [hent]
      have := hz (e₂.toMonoidHom.comp i₂) p r
      exact (congrArg₂ (· + ·) this this).trans (by rw [add_zero]; exact this.symm)
  let L := K⁻¹ * D * K
  have hKK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hKdet
  have hKK' : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hKdet
  have hKL : K * L = D * K := by simp [L, ← Matrix.mul_assoc, hKK']
  refine ⟨L, ?_, fun A _ χ => ⟨?_, ?_⟩, fun A _ x y => ⟨fun s hy => ?_, fun s hy => ?_⟩⟩
  · set Y := (K⁻¹)ᵀ * Ω * K⁻¹
    set W := K * Ω * Kᵀ
    have hYW : Y * W = -1 := by
      calc Y * W = (K⁻¹)ᵀ * (Ω * (K⁻¹ * K) * Ω) * Kᵀ := by simp only [Y, W, Matrix.mul_assoc]
        _ = -1 := by
          rw [hKK, Matrix.mul_one, omegaMatrix_mul_self, Matrix.mul_neg, Matrix.mul_one,
            Matrix.neg_mul, ← Matrix.transpose_mul, hKK', Matrix.transpose_one]
    have hWY : W * Y = -1 := by
      have := mul_eq_one_comm.1 (show -Y * W = 1 by rw [Matrix.neg_mul, hYW, neg_neg])
      rw [Matrix.mul_neg] at this
      exact neg_eq_iff_eq_neg.1 this
    have hY : Y * D + D * Y = Y := by
      have h := congrArg (fun X => Y * X * Y) hiso
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hWY, Matrix.mul_neg,
        Matrix.mul_one] at h
      rw [← Matrix.mul_assoc Y W, hYW, Matrix.neg_mul, Matrix.one_mul, ← neg_add, neg_inj] at h
      exact h
    have hD : Dᵀ = D := by simp [D, Matrix.fromBlocks_transpose]
    have := congrArg (fun X => Kᵀ * X * K) hY
    have hl : Kᵀ * (K⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hKK, Matrix.transpose_one]
    calc Ω * L + Lᵀ * Ω = Kᵀ * (Y * D + D * Y) * K := by
          simp only [L, Y, Matrix.transpose_mul, hD, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc, hKK, Matrix.mul_one]
          rw [← Matrix.mul_assoc Kᵀ (K⁻¹)ᵀ, hl, Matrix.one_mul]
      _ = Kᵀ * Y * K := this
      _ = Ω := by
          simp only [Y, Matrix.mul_assoc, hKK, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  · let J : (Fin g → ℤ) →+ A := χ.comp (K⁻¹.mulVecLin.toAddMonoidHom.comp
      ⟨⟨fun v => Sum.elim v (0 : Fin g → ℤ), by funext p; rcases p with p | p <;> rfl⟩,
        fun v w => by funext p; rcases p with p | p <;> simp⟩)
    refine ⟨(AddMonoidHom.toMultiplicative J).comp ((exponentMap g).comp e₁.toMonoidHom),
      fun x => congrArg Multiplicative.ofAdd ?_⟩
    refine congrArg χ (?_ : K⁻¹ *ᵥ Sum.elim (Multiplicative.toAdd (n₁ (ι x))) (0 : Fin g → ℤ) = _)
    have : Sum.elim (Multiplicative.toAdd (n₁ (ι x))) 0 = K *ᵥ cl x - D *ᵥ (K *ᵥ cl x) := by
      rw [hK]
      funext p
      rcases p with p | p <;> simp [D, Matrix.fromBlocks_mulVec]
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hKK, Matrix.one_mulVec]
  · let J : (Fin g → ℤ) →+ A := χ.comp (K⁻¹.mulVecLin.toAddMonoidHom.comp
      ⟨⟨fun v => Sum.elim (0 : Fin g → ℤ) v, by funext p; rcases p with p | p <;> rfl⟩,
        fun v w => by funext p; rcases p with p | p <;> simp⟩)
    refine ⟨(AddMonoidHom.toMultiplicative J).comp ((exponentMap g).comp e₂.toMonoidHom),
      fun x => congrArg Multiplicative.ofAdd ?_⟩
    refine congrArg χ (?_ : K⁻¹ *ᵥ Sum.elim (0 : Fin g → ℤ) (Multiplicative.toAdd (n₂ (ι x))) = _)
    have : Sum.elim (0 : Fin g → ℤ) (Multiplicative.toAdd (n₂ (ι x))) =
        D *ᵥ (K *ᵥ cl x) := by
      rw [hK]
      funext p
      rcases p with p | p <;> simp [D, Matrix.fromBlocks_mulVec]
    rw [this, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · have h0 : Multiplicative.toAdd (n₁ (ι y)) = 0 := by
      funext p
      have e := congrFun (hK y) (Sum.inl p)
      rw [hy, Matrix.mulVec_mulVec, hKL] at e
      simpa [← Matrix.mulVec_mulVec, D, Matrix.fromBlocks_mulVec] using e.symm
    have hs : ∀ w, exponentMap g w = 1 → s (e₁.symm w) = 1 := fun w hw => by
      have key : ∀ z : FreeGroup (Fin g), Additive.ofMul (s (e₁.symm z)) =
          ∑ i, Multiplicative.toAdd (exponentMap g z) i •
            Additive.ofMul (s (e₁.symm (FreeGroup.of i))) := fun z => by
        induction z using FreeGroup.induction_on with
        | C1 => simp
        | of i => simp [exponentMap, Pi.single_apply]
        | inv_of i hi => simp [hi, Finset.sum_neg_distrib]
        | mul a b ha hb => simp [ha, hb, add_smul, Finset.sum_add_distrib]
      refine Additive.ofMul.injective ((key w).trans ?_)
      simp [hw]
    rw [← e₁.symm_apply_apply (i₁ (ι y))]
    exact hs _ h0
  · have h0 : Multiplicative.toAdd (n₂ (ι y)) = 0 := by
      funext p
      have e := congrFun (hK y) (Sum.inr p)
      rw [hy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL] at e
      simpa [← Matrix.mulVec_mulVec, D, Matrix.fromBlocks_mulVec] using e.symm
    have hs : ∀ w, exponentMap g w = 1 → s (e₂.symm w) = 1 := fun w hw => by
      have key : ∀ z : FreeGroup (Fin g), Additive.ofMul (s (e₂.symm z)) =
          ∑ i, Multiplicative.toAdd (exponentMap g z) i •
            Additive.ofMul (s (e₂.symm (FreeGroup.of i))) := fun z => by
        induction z using FreeGroup.induction_on with
        | C1 => simp
        | of i => simp [exponentMap, Pi.single_apply]
        | inv_of i hi => simp [hi, Finset.sum_neg_distrib]
        | mul a b ha hb => simp [ha, hb, add_smul, Finset.sum_add_distrib]
      refine Additive.ofMul.injective ((key w).trans ?_)
      simp [hw]
    rw [← e₂.symm_apply_apply (i₂ (ι y))]
    exact hs _ h0

end Groups

end FiniteTypeFoundations
