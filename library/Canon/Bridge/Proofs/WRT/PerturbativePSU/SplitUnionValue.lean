/-
The values of Kirby colours are multiplicative under split union.
-/
import Canon.Bridge.Proofs.WRT.PerturbativePSU.SplitUnionClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SplitUnion

/-!
# The value of a split union

Two braids side by side act on the tensor power of all the strands as the tensor product of their
actions, so coloured numbers multiply.  A split union closes two braids side by side, and the
indices of inertia add, so the number of a colour is multiplicative.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_mul_of_sideBySide`
* `Canon.SpatialFramedLink.IsSplitUnion.isKirbyColourValue_mul`
-/

noncomputable section

open TensorProduct

namespace Canon

namespace EnhancedYangBaxterOperator

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n m : ℕ}

/-- The tensor power on two blocks of places is the product of the powers on the blocks, and
representations by one operator on neighbouring places and maps on the places go to products. -/
theorem exists_appendEquiv {c : Module.End k (V ⊗[k] V)}
    {ρ : BraidGroup (n + m) →* (Module.End k (⨂[k] _ : Fin (n + m), V))ˣ}
    {ρ₁ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, V))ˣ}
    {ρ₂ : BraidGroup m →* (Module.End k (⨂[k] _ : Fin m, V))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin (n + m), V)) =
      pairMap c (left_ne_right i))
    (hρ₁ : ∀ i, (ρ₁ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) =
      pairMap c (left_ne_right i))
    (hρ₂ : ∀ i, (ρ₂ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin m, V)) =
      pairMap c (left_ne_right i)) :
    ∃ E : (⨂[k] _ : Fin (n + m), V) ≃ₗ[k] (⨂[k] _ : Fin n, V) ⊗[k] (⨂[k] _ : Fin m, V),
      (∀ β γ, E.conj
          (ρ (BraidGroup.inclusion (Nat.le_add_right n m) β * BraidGroup.shift n le_rfl γ)).val =
        TensorProduct.map (ρ₁ β).val (ρ₂ γ).val) ∧
      ∀ f : Fin (n + m) → Module.End k V, E.conj (PiTensorProduct.map f) =
        TensorProduct.map (PiTensorProduct.map fun i => f (Fin.castAdd m i))
          (PiTensorProduct.map fun j => f (Fin.natAdd n j)) := by
  let E : (⨂[k] _ : Fin (n + m), V) ≃ₗ[k] (⨂[k] _ : Fin n, V) ⊗[k] (⨂[k] _ : Fin m, V) :=
    PiTensorProduct.reindex k (fun _ => V) finSumFinEquiv.symm ≪≫ₗ
      (PiTensorProduct.tmulEquiv k V).symm
  have hE : ∀ v : Fin (n + m) → V, E (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i => v (Fin.castAdd m i)) ⊗ₜ
        PiTensorProduct.tprod k fun j => v (Fin.natAdd n j) := fun v => by
    simp [E]
  have hne : ∀ (i : Fin n) (j : Fin m), Fin.castAdd m i ≠ Fin.natAdd n j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have hl : ∀ {a b : Fin n} (h : a ≠ b) (v : Fin (n + m) → V),
      E.toLinearMap ∘ₗ insertPair ((Fin.castAdd_injective n m).ne h) v =
        ((TensorProduct.mk k _ _).flip (PiTensorProduct.tprod k fun j => v (Fin.natAdd n j))) ∘ₗ
          insertPair h (fun i => v (Fin.castAdd m i)) := fun {a b} h v =>
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, insertPair_tmul, hE,
        LinearMap.flip_apply, TensorProduct.mk_apply]
      congr 2 <;> funext l
      · rcases eq_or_ne l b with rfl | hb
        · simp
        rcases eq_or_ne l a with rfl | ha
        · simp [(Fin.castAdd_injective n m).ne h, Function.update_of_ne h]
        simp [(Fin.castAdd_injective n m).ne ha, (Fin.castAdd_injective n m).ne hb,
          Function.update_of_ne ha, Function.update_of_ne hb]
      · simp [(hne a l).symm, (hne b l).symm]
  have hr : ∀ {a b : Fin m} (h : a ≠ b) (v : Fin (n + m) → V),
      E.toLinearMap ∘ₗ insertPair ((Fin.natAdd_injective m n).ne h) v =
        TensorProduct.mk k _ _ (PiTensorProduct.tprod k fun i => v (Fin.castAdd m i)) ∘ₗ
          insertPair h (fun j => v (Fin.natAdd n j)) := fun {a b} h v =>
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, insertPair_tmul, hE,
        TensorProduct.mk_apply]
      congr 2 <;> funext l
      · simp [hne l a, hne l b]
      · rcases eq_or_ne l b with rfl | hb
        · simp
        rcases eq_or_ne l a with rfl | ha
        · simp [(Fin.natAdd_injective m n).ne h, Function.update_of_ne h]
        simp [(Fin.natAdd_injective m n).ne ha, (Fin.natAdd_injective m n).ne hb,
          Function.update_of_ne ha, Function.update_of_ne hb]
  have conjL : ∀ β, E.conj (ρ (BraidGroup.inclusion (Nat.le_add_right n m) β)).val =
      LinearMap.rTensor _ (ρ₁ β).val := by
    intro β
    let f : BraidGroup n →* Module.End k ((⨂[k] _ : Fin n, V) ⊗[k] (⨂[k] _ : Fin m, V)) :=
      (E.conjAlgEquiv k).toMonoidHom.comp <| (Units.coeHom _).comp <|
        ρ.comp (BraidGroup.inclusion (Nat.le_add_right n m))
    let g : BraidGroup n →* Module.End k ((⨂[k] _ : Fin n, V) ⊗[k] (⨂[k] _ : Fin m, V)) :=
      (Module.End.rTensorAlgHom k (⨂[k] _ : Fin n, V) (⨂[k] _ : Fin m, V)).toMonoidHom.comp <|
        (Units.coeHom _).comp ρ₁
    suffices f.toHomUnits = g.toHomUnits from congrArg Units.val (DFunLike.congr_fun this β)
    refine BraidGroup.hom_ext fun i => Units.ext ?_
    show E.conj (ρ (BraidGroup.inclusion _ (BraidGroup.σ i))).val =
      LinearMap.rTensor _ (ρ₁ (BraidGroup.σ i)).val
    rw [BraidGroup.inclusion_σ, hρ, hρ₁]
    refine conj_eq_of_comp_eq _ _ _ (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pairMap_tprod, hE, LinearMap.rTensor_tmul]
    exact LinearMap.congr_fun (hl (left_ne_right i) v)
      (c (v (Fin.castAdd m (BraidGroup.left i)) ⊗ₜ v (Fin.castAdd m (BraidGroup.right i))))
  have conjR : ∀ γ, E.conj (ρ (BraidGroup.shift n le_rfl γ)).val =
      LinearMap.lTensor _ (ρ₂ γ).val := by
    intro γ
    let f : BraidGroup m →* Module.End k ((⨂[k] _ : Fin n, V) ⊗[k] (⨂[k] _ : Fin m, V)) :=
      (E.conjAlgEquiv k).toMonoidHom.comp <| (Units.coeHom _).comp <|
        ρ.comp (BraidGroup.shift n le_rfl)
    let g : BraidGroup m →* Module.End k ((⨂[k] _ : Fin n, V) ⊗[k] (⨂[k] _ : Fin m, V)) :=
      (Module.End.lTensorAlgHom k (⨂[k] _ : Fin m, V) (⨂[k] _ : Fin n, V)).toMonoidHom.comp <|
        (Units.coeHom _).comp ρ₂
    suffices f.toHomUnits = g.toHomUnits from congrArg Units.val (DFunLike.congr_fun this γ)
    refine BraidGroup.hom_ext fun i => Units.ext ?_
    show E.conj (ρ (BraidGroup.shift n _ (BraidGroup.σ i))).val =
      LinearMap.lTensor _ (ρ₂ (BraidGroup.σ i)).val
    rw [BraidGroup.shift_σ, hρ, hρ₂]
    refine conj_eq_of_comp_eq _ _ _ (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pairMap_tprod, hE, LinearMap.lTensor_tmul]
    exact LinearMap.congr_fun (hr (left_ne_right i) v)
      (c (v (Fin.natAdd n (BraidGroup.left i)) ⊗ₜ v (Fin.natAdd n (BraidGroup.right i))))
  refine ⟨E, fun β γ => ?_, fun f => ?_⟩
  · rw [map_mul, Units.val_mul, Module.End.mul_eq_comp, LinearEquiv.conj_comp, conjL, conjR,
      LinearMap.rTensor_comp_lTensor]
  · refine conj_eq_of_comp_eq _ _ _ (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.map_tprod, hE, TensorProduct.map_tmul]

end EnhancedYangBaxterOperator

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k]
  {ζ s : kˣ} {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂] {g : J₁ ⊕ J₂ → I → ℕ}

attribute [local instance] EnhancedYangBaxterOperator.free_tensorPower

/-- Two braids side by side, without common components, have the product of their coloured
numbers. -/
theorem IsColouredInvariant.eq_mul_of_sideBySide (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {c₁ : Fin n → J₁} {c₂ : Fin m → J₂} {x x₁ x₂ : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j))
      (BraidGroup.inclusion (Nat.le_add_right n m) β * BraidGroup.shift n le_rfl γ)
      (Fin.append (Sum.inl ∘ c₁) (Sum.inr ∘ c₂)) x)
    (h₁ : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g (.inl j))) β c₁ x₁)
    (h₂ : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g (.inr j))) γ c₂ x₂) :
    x = x₁ * x₂ := by
  classical
  obtain ⟨y₁, hy₁⟩ := exists_isColouredInvariant_weylModule g hD hs β (Sum.inl ∘ c₁)
    fun p => congrArg Sum.inl (h₁.2.2.2.1 p)
  obtain ⟨y₂, hy₂⟩ := exists_isColouredInvariant_weylModule g hD hs γ (Sum.inr ∘ c₂)
    fun p => congrArg Sum.inr (h₂.2.2.2.1 p)
  rw [h₁.eq_of_rename hD Sum.inl hy₁, h₂.eq_of_rename hD Sum.inr hy₂]
  obtain ⟨-, -, -, -, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  obtain ⟨-, -, -, -, word₁, R₁, ρ₁, hR₁, hρ₁, rfl⟩ := hy₁.exists_eq_trace
  obtain ⟨-, -, -, -, word₂, R₂, ρ₂, hR₂, hρ₂, rfl⟩ := hy₂.exists_eq_trace
  have : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j => finiteDimensional_weylModule hD
  obtain rfl := hR.eq_of_isFiniteType hD hR₁
  obtain rfl := hR.eq_of_isFiniteType hD hR₂
  obtain ⟨E, hEρ, hEf⟩ := EnhancedYangBaxterOperator.exists_appendEquiv hρ hρ₁ hρ₂
  rw [← LinearMap.trace_conj'
    (N := (⨂[k] _ : Fin n, ∀ l, WeylModule D ζ (g l)) ⊗[k]
      (⨂[k] _ : Fin m, ∀ l, WeylModule D ζ (g l))) _ E, Module.End.mul_eq_comp,
    LinearEquiv.conj_comp, hEρ, hEf,
    ← TensorProduct.map_comp, LinearMap.trace_tensorProduct']
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply, Module.End.mul_eq_comp]

end LusztigSpecialisation

namespace SpatialFramedLink

variable {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : CartanDatum.Colour I ℂ}

open LusztigSpecialisation BraidGroup

/-- A split union has the product of the values with every component coloured by `Ω`. -/
theorem IsSplitUnion.isLinkColourValue_mul {A B L : SpatialFramedLink} (h : A.IsSplitUnion B L)
    {x y : ℂ} (hx : D.IsLinkColourValue ζ A (fun _ => Ω) x)
    (hy : D.IsLinkColourValue ζ B (fun _ => Ω) y) :
    D.IsLinkColourValue ζ L (fun _ => Ω) (x * y) := by
  classical
  obtain ⟨hD, n, β, f, hA, -, vA, hvA, rfl⟩ := hx
  obtain ⟨-, m, γ, f₂, hB, -, vB, hvB, rfl⟩ := hy
  obtain ⟨f', e, hL, he₁, he₂⟩ := h.exists_isLabelledClosure hA hB
  refine ⟨hD, _, _, f', hL, ?_⟩
  set δ := inclusion (Nat.le_add_right n m) β * shift n le_rfl γ
  let lab := Fin.append (Sum.inl ∘ f) (Sum.inr ∘ f₂)
  have hlab : ∀ p, e (f' p) = lab p := fun p => by
    induction p using Fin.addCases with
    | left p => rw [he₁]; simp [lab]
    | right q => rw [he₂]; simp [lab]
  suffices key : D.IsColourValue ζ δ lab (fun _ => Ω)
      ((∑ g ∈ Fintype.piFinset fun _ : Fin A.numComponents => Ω.support,
          (∏ j, Ω (g j)) * vA g) *
        ∑ g ∈ Fintype.piFinset fun _ : Fin B.numComponents => Ω.support,
          (∏ j, Ω (g j)) * vB g) by
    have := key.rename hD e.symm
    have hf' : e.symm ∘ lab = f' := funext fun p => by
      rw [Function.comp_apply, Equiv.symm_apply_eq, hlab]
    rw [hf', Function.comp_def] at this
    convert this using 1
    congr! 1 <;> exact Finset.sum_congr (Finset.ext fun g => by simp) fun _ _ => rfl
  refine ⟨⟨fun j => ?_, fun p q => ?_⟩, fun g => vA (g ∘ Sum.inl) * vB (g ∘ Sum.inr),
    fun g hg => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hL.surjective (e.symm j)
    exact ⟨p, by rw [← hlab, hp, e.apply_symm_apply]⟩
  · rw [← hlab, ← hlab, e.injective.eq_iff, hL.apply_eq_iff]
  · obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD (hD.rMatrixRoot_pow ζ) δ lab
      fun p => by rw [← hlab, ← hlab, (hL.apply_eq_iff _ p).2
        (Equiv.Perm.SameCycle.refl _ _).apply_left]
    simp only [Fintype.mem_piFinset] at hg
    show IsColouredInvariant D _ _ _ δ lab (vA (g ∘ Sum.inl) * vB (g ∘ Sum.inr))
    exact IsColouredInvariant.eq_mul_of_sideBySide (g := g) hD (hD.rMatrixRoot_pow ζ) hz
      (hvA (g ∘ Sum.inl) (by simp only [Fintype.mem_piFinset]; exact fun j => hg _))
      (hvB (g ∘ Sum.inr) (by simp only [Fintype.mem_piFinset]; exact fun j => hg _)) ▸ hz
  · rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun g => Sum.elim g.1 g.2) (fun g => (g ∘ Sum.inl, g ∘ Sum.inr))
      (fun g hg => ?_) (fun g hg => ?_) (fun g _ => rfl)
      (fun g _ => Sum.elim_comp_inl_inr g) fun g _ => ?_
    · simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
      rintro (j | j)
      exacts [hg.1 j, hg.2 j]
    · simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
      exact ⟨fun j => hg _, fun j => hg _⟩
    · simp [mul_mul_mul_comm, Function.comp_def]

/-- **The value of a Kirby colour is multiplicative under split union.** -/
theorem IsSplitUnion.isKirbyColourValue_mul {A B L : SpatialFramedLink} (h : A.IsSplitUnion B L)
    {x y : ℂ} (hx : A.IsKirbyColourValue D ζ Ω x) (hy : B.IsKirbyColourValue D ζ Ω y) :
    L.IsKirbyColourValue D ζ Ω (x * y) := by
  obtain ⟨a, u, ha, hu, rfl⟩ := hx
  obtain ⟨b, v, hb, hv, rfl⟩ := hy
  have key : ∀ ε, u ε = v ε := fun ε => by
    obtain ⟨-, value, hval, e⟩ := (hu ε).2
    obtain ⟨-, value', hval', e'⟩ := (hv ε).2
    rw [e, e']
    exact Finset.sum_congr rfl fun g hg =>
      congrArg _ ((hval g hg).unique ha.1 (hval' g hg))
  refine ⟨a * b, u, h.isLinkColourValue_mul ha hb, hu, ?_⟩
  rw [h.sigma_eq.1, h.sigma_eq.2, pow_add, pow_add, key 1, key (-1), div_mul_div_comm,
    mul_mul_mul_comm]

end SpatialFramedLink

end Canon

end
