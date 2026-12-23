import Canon.CategoryTheory.Presentable.DGCategory.Completion
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

universe u

open CategoryTheory DGCategory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial TensorProduct

namespace CompletionSanity

/-- On `a ∈ Hom^i`, `parity a = (-1)^i a`. -/
theorem parity_of_mem {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [DGCategory k C] {X Y : C} {i : ℕ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y i) :
    parity X Y f = (-1 : k) ^ i • f := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (homDeg X Y)) (isInternal X Y)).symm f
      = DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (by simp : DirectSum.coeLinearMap (homDeg X Y)
      (DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩) = f).symm
  simp [gradedScale, h]

/-- Agreement: on objects of `ℰ'` (`η = ξ = 0`) the twisted differential is `d`, so `ℰ'` is a full
sub-d.g.c. of `ℰ'~`.
Catalogue: rt-con-completion-differential-graded-category. -/
theorem twistedD_of {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [DGCategory k C] (U V : C) :
    ∀ f : U ⟶ V, TwistedObject.twistedD (TwistedObject.of U) (TwistedObject.of V) f = d U V f := by
  intro f
  change d U V f + f ≫ 0 - 0 ≫ parity U V f = d U V f
  simp

/-- `SingleObj R` is `ℚ`-linear. -/
instance linearSingleObj {R : Type} [Ring R] [Algebra ℚ R] : Linear ℚ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℚ R)
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

/-- The ring `ℚ[ℕ]` of polynomials in `x`, graded by degree. -/
abbrev Pol := AddMonoidAlgebra ℚ ℕ

/-- `d(xⁿ) = xⁿ⁺¹` for `n` odd, `0` for `n` even (so `dx = x²`). -/
noncomputable def kd : Pol →ₗ[ℚ] Pol :=
  Finsupp.linearCombination ℚ (fun n : ℕ => if Odd n then AddMonoidAlgebra.single (n + 1) (1 : ℚ)
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem kd_single (n : ℕ) (c : ℚ) :
    kd (AddMonoidAlgebra.single n c) = if Odd n then AddMonoidAlgebra.single (n + 1) c else 0 := by
  split_ifs with h <;>
    simp [kd, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single, h]

theorem mem_grade_single {i : ℕ} {f : Pol} (hf : f ∈ AddMonoidAlgebra.grade ℚ i) :
    ∃ c : ℚ, f = AddMonoidAlgebra.single i c := by
  obtain ⟨c, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' (R := ℚ) (m := i) (a := f)).1 hf
  exact ⟨c, rfl⟩

theorem kd_mul {i : ℕ} (f : Pol) {g : Pol} (hg : g ∈ AddMonoidAlgebra.grade ℚ i) :
    kd (g * f) = kd g * f + (-1 : ℚ) ^ i • (g * kd f) := by
  obtain ⟨c, rfl⟩ := mem_grade_single hg
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add]; abel
  | single j e =>
    have e1 : i + 1 + j = i + j + 1 := by omega
    have e2 : i + (j + 1) = i + j + 1 := by omega
    rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj <;>
      simp [AddMonoidAlgebra.single_mul_single, kd_single, e1, e2, Nat.odd_add, hi, hj,
        Nat.not_odd_iff_even.2, Odd.neg_one_pow]

/-- The dga `ℚ[x]`, `|x| = 1`, `dx = x²`, as a one-object d.g.c. -/
noncomputable instance koszulDG : DGCategory ℚ (SingleObj Pol) where
  homDeg _ _ i := AddMonoidAlgebra.grade ℚ i
  isInternal _ _ := AddMonoidAlgebra.grade.isInternal
  id_mem _ := by
    change AddMonoidAlgebra.single 0 (1 : ℚ) ∈ _
    exact AddMonoidAlgebra.single_mem_grade _ _
  comp_mem := by
    intro X Y Z i j f g hf hg
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    obtain ⟨e, rfl⟩ := mem_grade_single hg
    change AddMonoidAlgebra.single j e * AddMonoidAlgebra.single i c ∈ AddMonoidAlgebra.grade ℚ _
    rw [AddMonoidAlgebra.single_mul_single, add_comm]
    exact AddMonoidAlgebra.single_mem_grade _ _
  d _ _ := kd
  d_mem := by
    intro X Y i f hf
    obtain ⟨c, rfl⟩ := mem_grade_single hf
    change kd _ ∈ _
    rw [kd_single]; split_ifs
    · exact AddMonoidAlgebra.single_mem_grade _ _
    · exact Submodule.zero_mem _
  d_d f := by
    change kd (kd f) = 0
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | single n c =>
      rw [kd_single]; split_ifs with h
      · rw [kd_single, if_neg (by simpa [Nat.odd_add_one] using h)]
      · simp
  d_id _ := by
    change kd (AddMonoidAlgebra.single 0 1) = 0
    simp [kd_single]
  d_comp f _ hg := kd_mul f hg

local notation "⋆" => SingleObj.star Pol

/-- The twisted object `(⋆, -x)` of `ℚ[x]~`: `d(-x) + (-x)² = -x² + x² = 0`. -/
noncomputable def koszulTwist : TwistedObject (SingleObj Pol) where
  U := ⋆
  η := (AddMonoidAlgebra.single 1 (-1 : ℚ) : Pol)
  η_mem := AddMonoidAlgebra.single_mem_grade _ _
  maurerCartan := by
    change kd _ + AddMonoidAlgebra.single 1 (-1 : ℚ) * AddMonoidAlgebra.single 1 (-1) = 0
    rw [kd_single, if_pos (by decide), AddMonoidAlgebra.single_mul_single,
      ← AddMonoidAlgebra.single_add]
    simp

/-- Characterisation (signs): in `ℚ[x]~`, `d~(1 : (⋆, 0) → (⋆, -x)) = -x` (the target twist
enters as `ξ f`) and `d~(1 : (⋆, -x) → (⋆, 0)) = x` (the source twist as `-(-1)^{|f|} f η`).
Catalogue: rt-con-completion-differential-graded-category. -/
theorem twistedD_koszul :
    TwistedObject.twistedD (TwistedObject.of ⋆) koszulTwist (𝟙 ⋆) =
        (AddMonoidAlgebra.single 1 (-1 : ℚ) : Pol) ∧
      TwistedObject.twistedD koszulTwist (TwistedObject.of ⋆) (𝟙 ⋆) =
        (AddMonoidAlgebra.single 1 (1 : ℚ) : Pol) := by
  have h1 : parity ⋆ ⋆ (𝟙 ⋆) = 𝟙 ⋆ := by rw [parity_of_mem (id_mem ⋆)]; simp
  refine ⟨?_, ?_⟩
  · simp [TwistedObject.twistedD, TwistedObject.of, koszulTwist, d_id]
  · simp only [TwistedObject.twistedD, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, Linear.rightComp_apply, Linear.leftComp_apply]
    change d ⋆ ⋆ (𝟙 ⋆) + 𝟙 ⋆ ≫ 0 - koszulTwist.η ≫ parity ⋆ ⋆ (𝟙 ⋆) = _
    rw [h1, d_id, Limits.comp_zero]
    change (0 : Pol) + 0 - (1 : Pol) * (AddMonoidAlgebra.single 1 (-1 : ℚ) : Pol) = _
    simp

/-- Non-instance: `(⋆, -x)` is in `ℚ[x]~` but not in the completion `𝒱` (every object of `𝒱` has
`η = 0`: `ℚ[x]` has no extensions, and a closed degree-`0` isomorphism out of `(⋆, 0)` forces
`ξ = 0`).
Catalogue: rt-con-completion-differential-graded-category. -/
theorem not_isSuccessiveExtension_koszulTwist :
    ¬ IsSuccessiveExtension (SingleObj Pol) koszulTwist := by
  suffices h : ∀ A, IsSuccessiveExtension (SingleObj Pol) A → A.η = 0 by
    intro hA
    have h0 : (AddMonoidAlgebra.single 1 (-1 : ℚ) : Pol) = 0 := h _ hA
    simp at h0
  intro A hA
  induction hA with
  | of U => rfl
  | extension E _ _ _ _ =>
    exfalso
    obtain ⟨s⟩ := E.exists_splitting
    have h1 : @HMul.hMul Pol Pol Pol _ s.g E.a = 1 := s.a_g
    have h2 : @HMul.hMul Pol Pol Pol _ E.b s.h = 1 := s.h_b
    have h3 : @HMul.hMul Pol Pol Pol _ E.a s.g + @HMul.hMul Pol Pol Pol _ s.h E.b = 1 := s.sum
    have key : (1 : Pol) + 1 = 1 := by
      calc (1 : Pol) + 1 = @HMul.hMul Pol Pol Pol _ s.g E.a + @HMul.hMul Pol Pol Pol _ E.b s.h := by
            rw [h1, h2]
        _ = @HMul.hMul Pol Pol Pol _ E.a s.g + @HMul.hMul Pol Pol Pol _ s.h E.b := by ring
        _ = 1 := h3
    simp at key
  | @isomorphic A B h _ ih =>
    obtain ⟨e, he, hd⟩ := h
    obtain ⟨c, hc⟩ := mem_grade_single (f := e.hom) he
    have hd0 : d A.U B.U e.hom = 0 := by
      change kd e.hom = 0
      rw [hc, kd_single]; simp
    change TwistedObject.twistedD A B e.hom = 0 at hd
    simp only [TwistedObject.twistedD, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, Linear.rightComp_apply, Linear.leftComp_apply, ih, hd0,
      Limits.zero_comp, sub_zero, zero_add] at hd
    have h2 : @HMul.hMul Pol Pol Pol _ B.η e.hom = 0 := hd
    have h3 : @HMul.hMul Pol Pol Pol _ e.hom e.inv = 1 := e.inv_hom_id
    have key (a b c : Pol) (h1 : a * b = 0) (h2 : b * c = 1) : a = 0 := by
      calc a = a * (b * c) := by rw [h2, mul_one]
        _ = a * b * c := by rw [mul_assoc]
        _ = 0 := by rw [h1, zero_mul]
    exact key _ _ _ h2 h3

/-- `G_m`, as its coordinate Hopf algebra `ℚ[ℤ] = ℚ[t, t⁻¹]`. -/
abbrev Gm := AddMonoidAlgebra ℚ ℤ

/-- The functional `t^n ↦ δ_{n,1}` on `ℚ[ℤ]`, tensor-squared. -/
noncomputable def coeffOneSq : Gm ⊗[ℚ] Gm →ₗ[ℚ] ℚ :=
  TensorProduct.lid ℚ ℚ ∘ₗ TensorProduct.map
    (Finsupp.lapply 1 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
    (Finsupp.lapply 1 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)

theorem coeffOneSq_tmul (m n : ℤ) :
    coeffOneSq (AddMonoidAlgebra.single m (1 : ℚ) ⊗ₜ AddMonoidAlgebra.single n (1 : ℚ)) =
      if m = 1 ∧ n = 1 then 1 else 0 := by
  by_cases hm : m = 1 <;> by_cases hn : n = 1 <;>
    simp [coeffOneSq, hm, hn]

theorem comul_single_one (n : ℤ) :
    Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single n (1 : ℚ) : Gm) =
      AddMonoidAlgebra.single n 1 ⊗ₜ AddMonoidAlgebra.single n 1 := by
  simp

theorem one_tmul_eq_tmul_one (c : ℚ) : (1 : ℚ) ⊗ₜ[ℚ] c = c ⊗ₜ[ℚ] (1 : ℚ) := by
  calc (1 : ℚ) ⊗ₜ[ℚ] c = (1 : ℚ) ⊗ₜ[ℚ] (c • (1 : ℚ)) := by simp
    _ = c • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := TensorProduct.tmul_smul _ _ _
    _ = (c • (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ) := (TensorProduct.smul_tmul' _ _ _).symm
    _ = c ⊗ₜ[ℚ] (1 : ℚ) := by simp

/-- The identity of `ℚ[ℤ]` lies in `T^` for `T = ℚ[ℤ]` the regular representation of `G_m`: the
element `(1)_n ∈ ∏_n T_n` (every weight at once), not in `⊕_n T_n`.
Catalogue: rt-con-completion-t-representation-centralizer-z. -/
theorem id_mem_completion_gm :
    (LinearMap.id : Gm →ₗ[ℚ] Gm) ∈ (RightComodule.self ℚ Gm).completion := by
  change (RightComodule.self ℚ Gm).coact ∘ₗ LinearMap.id = LinearMap.id.rTensor Gm ∘ₗ _
  simp [RightComodule.self]

/-- Non-instance: multiplication by `t` is a linear map `ℚ[ℤ] ⟶ ℚ[ℤ]` but not `G_m`-equivariant,
so it is not in `T^` (weight `0` goes to weight `1`).
Catalogue: rt-con-completion-t-representation-centralizer-z. -/
theorem mulT_not_mem_completion_gm :
    LinearMap.mulLeft ℚ (AddMonoidAlgebra.single 1 (1 : ℚ) : Gm) ∉
      (RightComodule.self ℚ Gm).completion := by
  intro h
  change (RightComodule.self ℚ Gm).coact ∘ₗ _ = _ at h
  have e := LinearMap.congr_fun h (AddMonoidAlgebra.single 0 (1 : ℚ))
  simp only [RightComodule.self, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AddMonoidAlgebra.single_mul_single, add_zero, mul_one, comul_single_one,
    LinearMap.rTensor_tmul] at e
  have h' := congrArg coeffOneSq e
  rw [coeffOneSq_tmul, coeffOneSq_tmul] at h'
  simp at h'

/-- Degenerate: for the trivial group (`k[Z] = ℚ`) and `T = ℚ`, `T^ = Hom(ℚ, ℚ)`, all of `T`.
Catalogue: rt-con-completion-t-representation-centralizer-z. -/
theorem completion_trivial : (RightComodule.self ℚ ℚ).completion = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  change (RightComodule.self ℚ ℚ).coact ∘ₗ φ = φ.rTensor ℚ ∘ₗ Coalgebra.comul
  ext
  change Coalgebra.comul (φ 1) = φ.rTensor ℚ (Coalgebra.comul 1)
  rw [CommSemiring.comul_apply, CommSemiring.comul_apply, LinearMap.rTensor_tmul,
    one_tmul_eq_tmul_one]

/-- `1 = t⁰` is a `G_m`-invariant of the regular representation `ℚ[ℤ]`.
Catalogue: rt-not-invariants-functor-inv-g-categorified-enhancement-invg. -/
theorem one_mem_invariants_gm :
    (AddMonoidAlgebra.single 0 (1 : ℚ) : Gm) ∈ (RightComodule.self ℚ Gm).invariants := by
  refine LinearMap.mem_eqLocus.2 ?_
  change Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single 0 (1 : ℚ) : Gm) =
    AddMonoidAlgebra.single 0 1 ⊗ₜ AddMonoidAlgebra.single 0 1
  exact comul_single_one 0

/-- Non-instance: `t` (weight `1`) is not a `G_m`-invariant.
Catalogue: rt-not-invariants-functor-inv-g-categorified-enhancement-invg. -/
theorem t_not_mem_invariants_gm :
    (AddMonoidAlgebra.single 1 (1 : ℚ) : Gm) ∉ (RightComodule.self ℚ Gm).invariants := by
  intro h
  have e : Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single 1 (1 : ℚ) : Gm) =
      AddMonoidAlgebra.single 1 1 ⊗ₜ AddMonoidAlgebra.single 0 1 := LinearMap.mem_eqLocus.1 h
  rw [comul_single_one] at e
  have h' := congrArg coeffOneSq e
  rw [coeffOneSq_tmul, coeffOneSq_tmul] at h'
  simp at h'

/-- Degenerate: for the trivial group every vector is invariant.
Catalogue: rt-not-invariants-functor-inv-g-categorified-enhancement-invg. -/
theorem invariants_trivial : (RightComodule.self ℚ ℚ).invariants = ⊤ := by
  refine eq_top_iff.2 fun r _ => LinearMap.mem_eqLocus.2 ?_
  change Coalgebra.comul r = r ⊗ₜ[ℚ] (1 : ℚ)
  rw [CommSemiring.comul_apply, one_tmul_eq_tmul_one]

/-- The vertex of `Fun(Δ¹, X)` given by an edge `g : Δ¹ ⟶ X`. -/
noncomputable def arrowVertex {X : SSet.{u}} (g : Δ[1] ⟶ X) : Δ[0] ⟶ (ihom Δ[1]).obj X :=
  curry (fst _ _ ≫ g)

@[reassoc]
theorem arrowVertex_ev {X : SSet.{u}} (g : Δ[1] ⟶ X) (i : Fin 2) :
    arrowVertex g ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ g := by
  rw [comp_lift_assoc, show lift (arrowVertex g ≫ SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
    (arrowVertex g ≫ 𝟙 _) = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
      (Δ[1] ◁ arrowVertex g) by simp, Category.assoc, arrowVertex,
    whiskerLeft_curry_ihom_ev_app, lift_fst_assoc]

/-- For `F = const 0` on `Δ¹ = {0 → 1}`, the vertex `1` carries an `F`-algebra structure
`F(1) = 0 → 1` (the structure map goes `F x → x`, not `x → F x`).
Catalogue: rt-con-modules-finite-composite-filtration-pieces-monad-governing-i. -/
theorem exists_algebra_over_one :
    ∃ v : Δ[0] ⟶ SSet.endofunctorAlgebra
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
      v ≫ SSet.endofunctorAlgebra.forget _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨equalizer.lift (arrowVertex (𝟙 Δ[1])) ?_, ?_⟩
  · rw [arrowVertex_ev, arrowVertex_ev_assoc]; simp
  · rw [SSet.endofunctorAlgebra.forget]
    erw [equalizer.lift_ι_assoc]
    rw [arrowVertex_ev, Category.comp_id]

/-- Degenerate: for `F = 𝟙`, every vertex `x` carries the `F`-algebra structure `id_x`.
Catalogue: rt-con-modules-finite-composite-filtration-pieces-monad-governing-i. -/
theorem exists_algebra_id {X : SSet.{u}} (x : X _⦋0⦌) :
    ∃ v : Δ[0] ⟶ SSet.endofunctorAlgebra (𝟙 X),
      v ≫ SSet.endofunctorAlgebra.forget _ = SSet.const x := by
  refine ⟨equalizer.lift (arrowVertex (SSet.const x)) ?_, ?_⟩
  · rw [arrowVertex_ev, arrowVertex_ev_assoc]; simp
  · rw [SSet.endofunctorAlgebra.forget]
    erw [equalizer.lift_ι_assoc]
    rw [arrowVertex_ev]; simp

/-- No endomorphism of `Δ¹` swaps its two vertices (an edge `1 → 0` would be needed). -/
theorem not_swap_vertices (g : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h0 : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ g =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (h1 : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ g =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) : False := by
  have e0 := congrArg
    (fun f => SSet.stdSimplex.obj₀Equiv (f.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) h0
  have e1 := congrArg
    (fun f => SSet.stdSimplex.obj₀Equiv (f.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) h1
  simp at e0 e1
  have hv (i : Fin 2) : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
      (SSet.stdSimplex.edge 1 0 1 (by decide)) = SSet.stdSimplex.const 1 i (Opposite.op ⦋0⦌) := by
    ext j; fin_cases j; fin_cases i <;> rfl
  have hy (x : (Δ[1] : SSet.{u}) _⦋1⦌) (i : Fin 2) :
      ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op x) 0 = x i := rfl
  have hm := SSet.stdSimplex.monotone_apply (g.app _ (SSet.stdSimplex.edge 1 0 1 (by decide)))
    (show (0 : Fin 2) ≤ 1 by decide)
  simp only [← hy, ← NatTrans.naturality_apply, hv, e0, e1] at hm
  exact absurd hm (by decide)

/-- Non-instance: for `F = const 1` on `Δ¹ = {0 → 1}`, the vertex `0` carries no `F`-algebra
structure, which would be an edge `F(0) = 1 → 0`. Without the equalizer condition every vertex
would lift (by its constant edge), so this fails once the condition is dropped.
Catalogue: rt-con-modules-finite-composite-filtration-pieces-monad-governing-i. -/
theorem not_exists_algebra_over_zero :
    ¬ ∃ v : Δ[0] ⟶ SSet.endofunctorAlgebra
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
      v ≫ SSet.endofunctorAlgebra.forget _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  rintro ⟨v, hv⟩
  have hc := v ≫= equalizer.condition _ _
  rw [SSet.endofunctorAlgebra.forget] at hv
  simp only [SSet.comp_const] at hc hv
  set w := v ≫ equalizer.ι _ _
  have hw (i : Fin 2) : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫
      (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ w) ≫ (ihom.ev Δ[1]).app Δ[1]) =
      w ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app Δ[1] := by
    rw [comp_lift_assoc, comp_lift_assoc, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _)]
    simp
  exact not_swap_vertices _ ((hw 0).trans hc) ((hw 1).trans ((Category.assoc _ _ _).trans hv))

end CompletionSanity

