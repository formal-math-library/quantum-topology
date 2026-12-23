/-
The change of the second block of an order.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.BlockModule

/-!
# Maps of the second block, with the first block carried along

If tensoring with a strip of the second algebra carries a module `Y` to a module `Z`, then
tensoring with the strip of the two blocks that keeps the first idempotent carries `L ⊗ Y` to
`L ⊗ Z`. A left action on the second factor passes in the same way through the tensor product with
`L` and the induction along a strip.

## Main results

* `FloerLinks.Webster.exists_blockPieceEquiv`: the piece between two blocks.
* `FloerLinks.Webster.exists_inducedLeftEquiv`: the action on the second factor, induced.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

namespace FloerLinks.Webster

/-- The strip between two idempotents inside one ring. -/
abbrev InnerStrip {A : Type u} [Ring A] {e f : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : Type u :=
  Strip (NonUnitalRingHom.id A) he (NonUnitalRingHom.id A) hf

attribute [local instance] IsIdempotentElem.Corner.instModule tensorLeftModule tensorRightModule

section Exchange

variable {C D : Type u} [Ring C] [Ring D] {W M M' S : Type u} [AddCommGroup W] [Module Cᵐᵒᵖ W]
  [AddCommGroup M] [Module Dᵐᵒᵖ M] [AddCommGroup M'] [Module Dᵐᵒᵖ M'] [AddCommGroup S] [Module D S]

/-- A bilinear map on `W × Z`, through a map of `Z` to the first factor of a tensor product. -/
theorem exists_secondFactorTensor {Z : Type u} [AddCommGroup Z] [Module C Z]
    [Module C (BalancedTensorProduct D M S)] (e : Z →+ M)
    (he : ∀ (c : C) y x, c • tmulHom D M S (e y) x = tmulHom D M S (e (c • y)) x) :
    ∃ N : BalancedTensorProduct C W Z →+ S →+
        BalancedTensorProduct C W (BalancedTensorProduct D M S),
      ∀ b y x, N (tmulHom C W Z b y) x = tmulHom C W _ b (tmulHom D M S (e y) x) := by
  let Nb : W →+ Z →+ S →+ BalancedTensorProduct C W (BalancedTensorProduct D M S) :=
    AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun y => (tmulHom C W _ b).comp (tmulHom D M S (e y)))
      fun y y' => by rw [map_add, map_add, AddMonoidHom.comp_add])
      fun b b' => AddMonoidHom.ext fun y => AddMonoidHom.ext fun x => by simp
  refine ⟨lift Nb fun b c y => AddMonoidHom.ext fun x => ?_, fun b y x => rfl⟩
  show tmulHom C W _ (op c • b) (tmulHom D M S (e y) x) =
    tmulHom C W _ b (tmulHom D M S (e (c • y)) x)
  rw [tmulHom_balanced, he]

/-- The exchange of two balanced tensor products, from a family of maps of the first factor whose
images generate. -/
theorem exists_tensorExchange [Module C (BalancedTensorProduct D M S)]
    (K : W → M →ₗ[Dᵐᵒᵖ] M') (hK : ∀ b b' m, K (b + b') m = K b m + K b' m)
    (hC : ∀ b (c : C) m x, BalancedTensorProduct.map (K b) LinearMap.id (c • tmulHom D M S m x) =
      tmulHom D M' S (K (op c • b) m) x)
    (Q : M' →+ S →+ BalancedTensorProduct C W (BalancedTensorProduct D M S))
    (hQ : ∀ b m x, Q (K b m) x = tmulHom C W _ b (tmulHom D M S m x))
    (hgen : ∀ m', m' ∈ AddSubgroup.closure (Set.range fun q : W × M => K q.1 q.2)) :
    ∃ Ψ : BalancedTensorProduct C W (BalancedTensorProduct D M S) ≃+ BalancedTensorProduct D M' S,
      ∀ b m x, Ψ (tmulHom C W _ b (tmulHom D M S m x)) = tmulHom D M' S (K b m) x := by
  let Fb : W →+ BalancedTensorProduct D M S →+ BalancedTensorProduct D M' S :=
    AddMonoidHom.mk' (fun b => BalancedTensorProduct.map (K b) LinearMap.id)
      fun b b' => addHom_ext fun m x => by simp [hK]
  let F : BalancedTensorProduct C W (BalancedTensorProduct D M S) →+ BalancedTensorProduct D M' S :=
    lift Fb fun b c t => by
      induction t using tmul_induction with
      | zero => simp
      | add p q hp hq => rw [smul_add, map_add, map_add, hp, hq]
      | tmul m x => exact (hC b c m x).symm
  let Finv : BalancedTensorProduct D M' S →+
      BalancedTensorProduct C W (BalancedTensorProduct D M S) := lift Q fun m e x => by
    refine AddSubgroup.closure_induction (p := fun m _ => Q (op e • m) x = Q m (e • x))
      ?_ (by simp) (fun p q _ _ hp hq => by simp [hp, hq]) (fun p _ hp => by simp [hp]) (hgen m)
    rintro _ ⟨⟨b, m⟩, rfl⟩
    show Q (op e • K b m) x = Q (K b m) (e • x)
    rw [← map_smul, hQ, hQ, tmulHom_balanced]
  have hF : ∀ b m x, F (tmulHom C W _ b (tmulHom D M S m x)) = tmulHom D M' S (K b m) x :=
    fun b m x => rfl
  have hFinv : ∀ b m x, Finv (tmulHom D M' S (K b m) x) =
      tmulHom C W _ b (tmulHom D M S m x) := hQ
  refine ⟨AddEquiv.mk' ⟨F, Finv, fun t => ?_, fun t => ?_⟩ (map_add F), hF⟩
  · induction t using tmul_induction with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul b t =>
      induction t using tmul_induction with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul m x => rw [hF, hFinv]
  · induction t using tmul_induction with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul m x =>
      refine AddSubgroup.closure_induction
        (p := fun m _ => F (Finv (tmulHom D M' S m x)) = tmulHom D M' S m x)
        ?_ (by simp) (fun p q _ _ hp hq => by simp [hp, hq]) (fun p _ hp => by simp [hp]) (hgen m)
      rintro _ ⟨⟨b, m⟩, rfl⟩
      show F (Finv (tmulHom D M' S (K b m) x)) = _
      rw [hFinv, hF]

variable {k : Type v} [Field k] [Algebra k C] [Module k W] [IsScalarTower k Cᵐᵒᵖ W]

/-- A scalar passes through a balanced tensor product over an algebra. -/
theorem tmulHom_algebraMap_smul {N : Type u} [AddCommGroup N] [Module C N] (c : k) (b : W) (m : N) :
    tmulHom C W N b (algebraMap k C c • m) = tmulHom C W N (c • b) m := by
  rw [← tmulHom_balanced, ← IsScalarTower.algebraMap_smul Cᵐᵒᵖ c b, MulOpposite.algebraMap_apply]

variable {L Z Z' : Type u} [AddCommGroup L] [Module k L] [AddCommGroup Z] [Module k Z] [Module C Z]
  [IsScalarTower k C Z] [AddCommGroup Z'] [Module k Z'] [Module Dᵐᵒᵖ (L ⊗[k] Z)]

/-- The inverse of the exchange, before it is passed to the tensor product. -/
theorem exists_exchangeInv [Module C (BalancedTensorProduct D (L ⊗[k] Z) S)]
    (ψ : BalancedTensorProduct C W Z ≃+ Z')
    (hψ : ∀ (c : k) b y, ψ (tmulHom C W Z (c • b) y) = c • ψ (tmulHom C W Z b y))
    (hact : ∀ (c : C) (l : L) (y : Z) (x : S), c • tmulHom D (L ⊗[k] Z) S (l ⊗ₜ y) x =
      tmulHom D (L ⊗[k] Z) S (l ⊗ₜ (c • y)) x) :
    ∃ Q : L ⊗[k] Z' →+ S →+ BalancedTensorProduct C W (BalancedTensorProduct D (L ⊗[k] Z) S),
      ∀ b l y x, Q (l ⊗ₜ ψ (tmulHom C W Z b y)) x =
        tmulHom C W _ b (tmulHom D (L ⊗[k] Z) S (l ⊗ₜ[k] y) x) := by
  have hN : ∀ l : L, ∃ N : BalancedTensorProduct C W Z →+ S →+
      BalancedTensorProduct C W (BalancedTensorProduct D (L ⊗[k] Z) S),
      ∀ b y x, N (tmulHom C W Z b y) x = tmulHom C W _ b (tmulHom D _ S (l ⊗ₜ y) x) :=
    fun l => exists_secondFactorTensor (TensorProduct.mk k L Z l).toAddMonoidHom
      fun c y x => hact c l y x
  choose N hN using hN
  let Nz : L →+ Z' →+ S →+ BalancedTensorProduct C W (BalancedTensorProduct D (L ⊗[k] Z) S) :=
    AddMonoidHom.mk' (fun l => (N l).comp ψ.symm.toAddMonoidHom) fun l l' => by
      rw [show N (l + l') = N l + N l' from addHom_ext fun b y => AddMonoidHom.ext fun x => by
        simp only [AddMonoidHom.add_apply, hN, TensorProduct.add_tmul, map_add],
        AddMonoidHom.add_comp]
  have hz : ∀ (l : L) t, Nz l (ψ t) = N l t := fun l t => congrArg (N l) (ψ.symm_apply_apply t)
  refine ⟨TensorProduct.liftAddHom Nz fun c l z => ?_, fun b l y x => ?_⟩
  · rw [← ψ.apply_symm_apply z]
    induction ψ.symm z using tmul_induction with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, smul_add, map_add]
    | tmul b y =>
      refine AddMonoidHom.ext fun x => ?_
      rw [← hψ, hz, hz, hN, hN, ← tmulHom_algebraMap_smul, hact, IsScalarTower.algebraMap_smul,
        TensorProduct.smul_tmul]
  · rw [TensorProduct.liftAddHom_tmul, hz, hN]

/-- The exchange, for an action on the second factor of a tensor product over the field. -/
theorem exists_exchange_secondFactor [Module Dᵐᵒᵖ (L ⊗[k] Z')]
    [Module C (BalancedTensorProduct D (L ⊗[k] Z) S)] (ψ : BalancedTensorProduct C W Z ≃+ Z')
    (hψ : ∀ (c : k) b y, ψ (tmulHom C W Z (c • b) y) = c • ψ (tmulHom C W Z b y))
    (hact : ∀ (c : C) (l : L) (y : Z) (x : S), c • tmulHom D (L ⊗[k] Z) S (l ⊗ₜ y) x =
      tmulHom D (L ⊗[k] Z) S (l ⊗ₜ (c • y)) x)
    (hK : ∀ b, ∃ K : L ⊗[k] Z →ₗ[Dᵐᵒᵖ] L ⊗[k] Z',
      ∀ l y, K (l ⊗ₜ y) = l ⊗ₜ ψ (tmulHom C W Z b y)) :
    ∃ Ψ : BalancedTensorProduct C W (BalancedTensorProduct D (L ⊗[k] Z) S) ≃+
        BalancedTensorProduct D (L ⊗[k] Z') S,
      ∀ b l y x, Ψ (tmulHom C W _ b (tmulHom D _ S (l ⊗ₜ[k] y) x)) =
        tmulHom D _ S (l ⊗ₜ[k] ψ (tmulHom C W Z b y)) x := by
  choose K hK using hK
  obtain ⟨Q, hQt⟩ := exists_exchangeInv ψ hψ hact
  obtain ⟨Ψ, hΨ⟩ := exists_tensorExchange K
    (fun b b' m => by
      induction m using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, add_zero]
      | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, add_add_add_comm]
      | tmul l y =>
        rw [hK, hK, hK, map_add, AddMonoidHom.add_apply, map_add, TensorProduct.tmul_add])
    (fun b c m x => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        simp only [map_add, AddMonoidHom.add_apply, smul_add] at hp hq ⊢
        rw [hp, hq]
      | tmul l y => rw [hact, map_tmulHom, hK, hK, tmulHom_balanced, LinearMap.id_apply])
    Q
    (fun b m x => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, AddMonoidHom.add_apply, hp, hq]
      | tmul l y => rw [hK, hQt])
    (fun m => by
      induction m using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add p q hp hq => exact add_mem hp hq
      | tmul l z =>
        rw [← ψ.apply_symm_apply z]
        induction ψ.symm z using tmul_induction with
        | zero => rw [map_zero, TensorProduct.tmul_zero]; exact zero_mem _
        | add p q hp hq => rw [map_add, TensorProduct.tmul_add]; exact add_mem hp hq
        | tmul b y => exact AddSubgroup.subset_closure ⟨(b, l ⊗ₜ y), hK b l y⟩)
  exact ⟨Ψ, fun b l y x => (hΨ b _ x).trans (by rw [hK])⟩

end Exchange

variable {k : Type v} [Field k] {A₀ A₁ : Type u} [Ring A₀] [Algebra k A₀] [Ring A₁] [Algebra k A₁]
  {f₀ : A₀} {f₁ g₁ : A₁} {hf₀ : IsIdempotentElem f₀} {hf₁ : IsIdempotentElem f₁}
  {hg₁ : IsIdempotentElem g₁}
  {hf : IsIdempotentElem (f₀ ⊗ₜ[k] f₁)} {hg : IsIdempotentElem (f₀ ⊗ₜ[k] g₁)}
  {L : Type u} [AddCommGroup L] [Module k L] [Module hf₀.Cornerᵐᵒᵖ L]
  [SMulCommClass hf₀.Cornerᵐᵒᵖ k L] [IsScalarTower k hf₀.Cornerᵐᵒᵖ L]
  {Y : Type u} [AddCommGroup Y] [Module k Y] [Module hf₁.Cornerᵐᵒᵖ Y]
  [SMulCommClass hf₁.Cornerᵐᵒᵖ k Y] [IsScalarTower k hf₁.Cornerᵐᵒᵖ Y]
  {Z : Type u} [AddCommGroup Z] [Module k Z] [Module hg₁.Cornerᵐᵒᵖ Z]
  [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z] [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z]

omit [AddCommGroup L] [Module k L] [Module hf₀.Cornerᵐᵒᵖ L] [SMulCommClass hf₀.Cornerᵐᵒᵖ k L]
  [IsScalarTower k hf₀.Cornerᵐᵒᵖ L] [AddCommGroup Y] [Module k Y] [Module hf₁.Cornerᵐᵒᵖ Y]
  [SMulCommClass hf₁.Cornerᵐᵒᵖ k Y] [IsScalarTower k hf₁.Cornerᵐᵒᵖ Y] [AddCommGroup Z] [Module k Z]
  [Module hg₁.Cornerᵐᵒᵖ Z] [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z] [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z] in
/-- The strip of the second block lies in that of the two blocks. -/
theorem exists_blockStrip (hf₀ : IsIdempotentElem f₀) (x : InnerStrip hf₁ hg₁) :
    ∃ z : InnerStrip hf hg, z.val = f₀ ⊗ₜ[k] x.val :=
  ⟨Strip.mk (f₀ ⊗ₜ x.val)
    (show (f₀ ⊗ₜ[k] f₁) * (f₀ ⊗ₜ x.val) = _ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq]
      exact congrArg (f₀ ⊗ₜ[k] ·) x.left_val)
    (show (f₀ ⊗ₜ[k] x.val) * (f₀ ⊗ₜ g₁) = _ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq]
      exact congrArg (f₀ ⊗ₜ[k] ·) x.val_right), rfl⟩

/-- A module carried by a strip of the second block, through an element of that block. -/
theorem exists_secondBlockMap
    (φ : BalancedTensorProduct hf₁.Corner Y
      (InnerStrip hf₁ hg₁) ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z)
    (hφ : ∀ (c : k) y x,
      φ (tmulHom hf₁.Corner Y _ (c • y) x) = c • φ (tmulHom hf₁.Corner Y _ y x)) :
    ∃ P : A₁ →ₗ[k] Y →ₗ[k] Z,
      (∀ b y (x : InnerStrip hf₁ hg₁),
        x.val = f₁ * b * g₁ → P b y = φ (tmulHom hf₁.Corner Y _ y x)) ∧
      (∀ b b', P (b * f₁ * b') = P b' ∘ₗ cornerAct hf₁ Y b) ∧
      ∀ b b', P (b * g₁ * b') = cornerAct hg₁ Z b' ∘ₗ P b := by
  let S₁ := (InnerStrip hf₁ hg₁)
  let proj₁ : A₁ → S₁ := fun b => Strip.mk (f₁ * b * g₁)
    (show f₁ * (f₁ * b * g₁) = _ by rw [← mul_assoc, ← mul_assoc, hf₁.eq])
    (show f₁ * b * g₁ * g₁ = _ by rw [mul_assoc, hg₁.eq])
  refine ⟨LinearMap.mk₂ k (fun b y => φ (tmulHom hf₁.Corner Y S₁ y (proj₁ b)))
    (fun b b' y => ?_) (fun c b y => ?_) (fun b y y' => ?_) (fun c b y => hφ c y _),
    fun b y x hx => ?_, fun b b' => LinearMap.ext fun y => ?_,
    fun b b' => LinearMap.ext fun y => ?_⟩
  · rw [show proj₁ (b + b') = proj₁ b + proj₁ b' from Strip.ext (by
      show f₁ * (b + b') * g₁ = f₁ * b * g₁ + f₁ * b' * g₁
      rw [mul_add, add_mul]), map_add, map_add]
  · rw [show proj₁ (c • b) = (c • (1 : hf₁.Corner)) • proj₁ b from Strip.ext (by
      show f₁ * (c • b) * g₁ = (c • f₁) * (f₁ * b * g₁)
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hf₁.eq]),
      ← tmulHom_balanced, op_smul, smul_assoc, op_one, one_smul, hφ]
  · simp only [map_add, AddMonoidHom.add_apply]
  · exact congrArg (fun x => φ (tmulHom hf₁.Corner Y S₁ y x)) (Strip.ext hx.symm)
  · show φ (tmulHom hf₁.Corner Y S₁ y (proj₁ (b * f₁ * b'))) =
      φ (tmulHom hf₁.Corner Y S₁ (op (IsIdempotentElem.Corner.mk' hf₁ b) • y) (proj₁ b'))
    rw [tmulHom_balanced]
    refine congrArg _ (congrArg _ (Strip.ext ?_))
    show f₁ * (b * f₁ * b') * g₁ = f₁ * b * f₁ * (f₁ * b' * g₁)
    simp only [mul_assoc]
    rw [← mul_assoc f₁ f₁, hf₁.eq]
  · show φ (tmulHom hf₁.Corner Y S₁ y (proj₁ (b * g₁ * b'))) =
      op (IsIdempotentElem.Corner.mk' hg₁ b') • φ (tmulHom hf₁.Corner Y S₁ y (proj₁ b))
    rw [← map_smul, smul_tmul_right]
    refine congrArg _ (congrArg _ (Strip.ext ?_))
    show f₁ * (b * g₁ * b') * g₁ = f₁ * b * g₁ * (g₁ * b' * g₁)
    simp only [mul_assoc]
    rw [← mul_assoc g₁ g₁, hg₁.eq]

omit [Module hg₁.Cornerᵐᵒᵖ Z] [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z]
  [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z] in
/-- A bilinear map into a module, carried along the first block. -/
theorem exists_twoBlockMap (P : A₁ →ₗ[k] Y →ₗ[k] Z)
    (hP : ∀ b b', P (b * f₁ * b') = P b' ∘ₗ cornerAct hf₁ Y b) :
    ∃ G : A₀ ⊗[k] A₁ →ₗ[k] L ⊗[k] Y →ₗ[k] L ⊗[k] Z,
      (∀ a b, G (a ⊗ₜ b) = TensorProduct.map (cornerAct hf₀ L a) (P b)) ∧
      ∀ w w', G (w * (f₀ ⊗ₜ f₁) * w') = G w' ∘ₗ blockAct hf₀ hf₁ L Y w := by
  let G : A₀ ⊗[k] A₁ →ₗ[k] L ⊗[k] Y →ₗ[k] L ⊗[k] Z :=
    TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) L Y L Z).compl₁₂
      (cornerAct hf₀ L) P)
  have hG : ∀ a b, G (a ⊗ₜ b) = TensorProduct.map (cornerAct hf₀ L a) (P b) := fun a b => rfl
  refine ⟨G, hG, fun w w' => ?_⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, LinearMap.comp_add]
  | tmul a b =>
    induction w' using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq, LinearMap.add_comp]
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hG, hG,
        blockAct_tmul, cornerAct_mul, hP, Module.End.mul_eq_comp, TensorProduct.map_comp]

omit [Module k Z] [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z] [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z]
  [Module hg₁.Cornerᵐᵒᵖ Z] [AddCommGroup Z] in
/-- A vector of the first block in front of a tensor of the second. -/
theorem exists_prefixBlock (l : L) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    ∃ H : BalancedTensorProduct hf₁.Corner Y (InnerStrip hf₁ hg₁) →+
        BalancedTensorProduct hf.Corner (L ⊗[k] Y) (InnerStrip hf hg),
      ∀ (y : Y) (x : InnerStrip hf₁ hg₁) (z : InnerStrip hf hg),
        z.val = f₀ ⊗ₜ[k] x.val →
        H (tmulHom hf₁.Corner Y _ y x) = tmulHom hf.Corner _ _ (l ⊗ₜ[k] y) z := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  choose ι hι using exists_blockStrip (hf₁ := hf₁) (hg₁ := hg₁) (hf := hf) (hg := hg) hf₀
  have hadd : ∀ x x', ι (x + x') = ι x + ι x' := fun x x' => Strip.ext (by
    rw [Strip.val_add, hι, hι, hι, Strip.val_add, TensorProduct.tmul_add])
  let Hy : Y → (InnerStrip hf₁ hg₁) →+
      BalancedTensorProduct hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) :=
    fun y => AddMonoidHom.mk' (fun x => tmulHom hf.Corner _ _ (l ⊗ₜ y) (ι x))
      fun x x' => by rw [hadd, map_add]
  refine ⟨lift (AddMonoidHom.mk' Hy fun y y' => AddMonoidHom.ext fun x => ?_) fun y r x => ?_,
    fun y x z hz => ?_⟩
  · simp only [Hy, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, TensorProduct.tmul_add, map_add]
  · simp only [Hy, AddMonoidHom.mk'_apply]
    let d : hf.Corner := toCorner hf (f₀ ⊗ₜ cornerVal r)
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, mul_cornerVal])
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, cornerVal_mul_self])
    have hd : op d • (l ⊗ₜ[k] y) = l ⊗ₜ[k] (op r • y) := by
      show blockAct hf₀ hf₁ L Y (f₀ ⊗ₜ cornerVal r) (l ⊗ₜ y) = _
      rw [blockAct_tmul, cornerAct_unit, TensorProduct.map_tmul, cornerAct_corner,
        Module.End.one_apply]
    rw [← hd, tmulHom_balanced]
    refine congrArg _ (Strip.ext ?_)
    rw [Strip.val_smul, hι, hι, Strip.val_smul, NonUnitalRingHom.id_apply,
      NonUnitalRingHom.id_apply, cornerVal_toCorner, Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq]
  · simp only [lift_tmulHom, AddMonoidHom.mk'_apply, Hy]
    exact congrArg _ (Strip.ext ((hι x).trans hz.symm))

omit [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z] [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z] in
/-- The inverse of the piece between two blocks, on the tensors. -/
theorem exists_blockPieceInv
    (φ : BalancedTensorProduct hf₁.Corner Y
      (InnerStrip hf₁ hg₁) ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z)
    (hφ : ∀ (c : k) y x,
      φ (tmulHom hf₁.Corner Y _ (c • y) x) = c • φ (tmulHom hf₁.Corner Y _ y x)) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    ∃ Finv : L ⊗[k] Z →+ BalancedTensorProduct hf.Corner (L ⊗[k] Y)
        (InnerStrip hf hg),
      ∀ (l : L) (y : Y) (x : InnerStrip hf₁ hg₁)
        (z : InnerStrip hf hg),
        z.val = f₀ ⊗ₜ[k] x.val →
        Finv (l ⊗ₜ φ (tmulHom hf₁.Corner Y _ y x)) = tmulHom hf.Corner _ _ (l ⊗ₜ[k] y) z := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  choose ι hι using exists_blockStrip (hf₁ := hf₁) (hg₁ := hg₁) (hf := hf) (hg := hg) hf₀
  choose H hH using fun l : L =>
    exists_prefixBlock (hf₀ := hf₀) (hf₁ := hf₁) (hg₁ := hg₁) (hf := hf) (hg := hg) (Y := Y) l
  let Hz : L →+ Z →+ BalancedTensorProduct hf.Corner (L ⊗[k] Y)
      (InnerStrip hf hg) :=
    AddMonoidHom.mk' (fun l => (H l).comp φ.symm.toAddEquiv.toAddMonoidHom) fun l l' => by
      rw [show H (l + l') = H l + H l' from addHom_ext fun y x => by
        rw [AddMonoidHom.add_apply, hH _ y x _ (hι x), hH _ y x _ (hι x), hH _ y x _ (hι x),
          TensorProduct.add_tmul, map_add, AddMonoidHom.add_apply], AddMonoidHom.add_comp]
  have hz : ∀ (l : L) t, Hz l (φ t) = H l t := fun l t => congrArg (H l) (φ.symm_apply_apply t)
  refine ⟨TensorProduct.liftAddHom Hz fun c l z => ?_, fun l y x z h => ?_⟩
  · rw [← φ.apply_symm_apply z]
    induction φ.symm z using tmul_induction with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, smul_add, map_add]
    | tmul y x =>
      rw [← hφ, hz, hz, hH _ _ x _ (hι x), hH _ _ x _ (hι x), TensorProduct.smul_tmul]
  · rw [TensorProduct.liftAddHom_tmul, hz]
    exact hH l y x z h

omit [AddCommGroup Z] [Module k Z] [Module hg₁.Cornerᵐᵒᵖ Z] [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z]
  [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z] in
/-- The first component of a pure element of the two blocks moves to the vector of the first
block. -/
theorem tmulHom_blockStrip (a : A₀) (b : A₁) (l : L) (y : Y)
    (z z' : InnerStrip hf hg) (hz : z.val = (f₀ ⊗ₜ[k] f₁) * (a ⊗ₜ b) * (f₀ ⊗ₜ g₁))
    (hz' : z'.val = f₀ ⊗ₜ[k] (f₁ * b * g₁)) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    tmulHom hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) (l ⊗ₜ y) z =
      tmulHom hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) (cornerAct (k := k) hf₀ L a l ⊗ₜ y) z' := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  let e := IsIdempotentElem.Corner.mk' hf₀ a
  let d : hf.Corner := toCorner hf (cornerVal e ⊗ₜ f₁)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_cornerVal, hf₁.eq])
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, cornerVal_mul_self, hf₁.eq])
  have hd : op d • (l ⊗ₜ[k] y) = cornerAct (k := k) hf₀ L a l ⊗ₜ[k] y := by
    show blockAct hf₀ hf₁ L Y (cornerVal e ⊗ₜ f₁) (l ⊗ₜ y) = _
    rw [blockAct_tmul, cornerAct_unit, TensorProduct.map_tmul, cornerAct_corner]
    rfl
  rw [← hd, tmulHom_balanced]
  refine congrArg _ (Strip.ext ?_)
  rw [Strip.val_smul, hz, hz', NonUnitalRingHom.id_apply, cornerVal_toCorner]
  show _ = (f₀ * a * f₀) ⊗ₜ[k] f₁ * (f₀ ⊗ₜ (f₁ * b * g₁))
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, hf₀.eq]
  rw [← mul_assoc f₁ f₁, hf₁.eq]

/-- The map of the piece between two blocks. -/
theorem exists_blockPieceHom
    (φ : BalancedTensorProduct hf₁.Corner Y
      (InnerStrip hf₁ hg₁) ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z)
    (hφ : ∀ (c : k) y x,
      φ (tmulHom hf₁.Corner Y _ (c • y) x) = c • φ (tmulHom hf₁.Corner Y _ y x)) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
    ∃ F : BalancedTensorProduct hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) →ₗ[hg.Cornerᵐᵒᵖ] L ⊗[k] Z,
      ∀ (l : L) (y : Y) (x : InnerStrip hf₁ hg₁) (z : InnerStrip hf hg), z.val = f₀ ⊗ₜ[k] x.val →
        F (tmulHom hf.Corner _ _ (l ⊗ₜ[k] y) z) = l ⊗ₜ[k] φ (tmulHom hf₁.Corner Y _ y x) := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
  let S₁ := (InnerStrip hf₁ hg₁)
  let S := (InnerStrip hf hg)
  obtain ⟨P, hPx, hP, hP'⟩ := exists_secondBlockMap φ hφ
  obtain ⟨G, hGt, hG⟩ := exists_twoBlockMap (hf₀ := hf₀) (L := L) P hP
  have hG' : ∀ w w', G (w * (f₀ ⊗ₜ g₁) * w') = blockAct hf₀ hg₁ L Z w' ∘ₗ G w := fun w w' => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, LinearMap.comp_add]
    | tmul a b =>
      induction w' using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, LinearMap.add_comp]
      | tmul a' b' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hGt, hGt,
          blockAct_tmul, cornerAct_mul, hP', Module.End.mul_eq_comp, TensorProduct.map_comp]
  let F : BalancedTensorProduct hf.Corner (L ⊗[k] Y) S →+ L ⊗[k] Z :=
    lift (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun z => G z.val m)
        fun z z' => by rw [Strip.val_add, map_add, LinearMap.add_apply])
        fun m m' => AddMonoidHom.ext fun z => map_add (G (Strip.val z)) m m')
      fun m r z => by
        show G z.val (blockAct hf₀ hf₁ L Y (cornerVal r) m) = G (cornerVal r * z.val) m
        conv_rhs => rw [← cornerVal_mul_self r, hG]
        rfl
  have hFG : ∀ (l : L) (y : Y) (x : S₁) (z : S), z.val = f₀ ⊗ₜ[k] x.val →
      F (tmulHom hf.Corner _ S (l ⊗ₜ y) z) = l ⊗ₜ φ (tmulHom hf₁.Corner Y S₁ y x) := by
    intro l y x z hz
    show G z.val (l ⊗ₜ y) = _
    rw [hz, hGt, cornerAct_unit, TensorProduct.map_tmul]
    refine congrArg (fun u => l ⊗ₜ[k] u) (hPx _ _ _ ?_)
    rw [show f₁ * x.val = x.val from x.left_val]
    exact x.val_right.symm
  have hsmul : ∀ (e : hg.Cornerᵐᵒᵖ) (t : BalancedTensorProduct hf.Corner (L ⊗[k] Y) S),
      F (e • t) = e • F t := fun e t => by
    induction t using tmul_induction with
    | zero => simp
    | add p q hp hq => rw [smul_add, map_add, map_add, smul_add, hp, hq]
    | tmul m z =>
      show G (z.val * cornerVal e.unop) m = blockAct hf₀ hg₁ L Z (cornerVal e.unop) (G z.val m)
      conv_lhs => rw [← z.val_right]
      exact LinearMap.congr_fun (hG' z.val (cornerVal e.unop)) m
  exact ⟨{ toFun := F
           map_add' := map_add F
           map_smul' := hsmul }, hFG⟩

omit [AddCommGroup Z] [Module k Z] [Module hg₁.Cornerᵐᵒᵖ Z] [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z]
  [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z] in
/-- Maps out of the piece between two blocks agree if they do where the first block is constant. -/
theorem blockPiece_addHom_ext {Q : Type u} [AddCommGroup Q] :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    ∀ {θ θ' : BalancedTensorProduct hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) →+ Q},
      (∀ (l : L) (y : Y) (x : InnerStrip hf₁ hg₁) (z : InnerStrip hf hg), z.val = f₀ ⊗ₜ[k] x.val →
        θ (tmulHom hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) (l ⊗ₜ[k] y) z) =
          θ' (tmulHom hf.Corner (L ⊗[k] Y) (InnerStrip hf hg) (l ⊗ₜ[k] y) z)) →
      θ = θ' := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  intro θ θ' h
  refine addHom_ext fun m z => ?_
  have key : ∀ (w : A₀ ⊗[k] A₁) (z : InnerStrip hf hg), z.val = (f₀ ⊗ₜ[k] f₁) * w * (f₀ ⊗ₜ g₁) →
      θ (tmulHom hf.Corner _ _ m z) = θ' (tmulHom hf.Corner _ _ m z) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero =>
      intro z hz
      rw [show z = 0 from Strip.ext (by rw [hz, Strip.val_zero, mul_zero, zero_mul]), map_zero,
        map_zero, map_zero]
    | add p q hp hq =>
      intro z hz
      let z₁ : InnerStrip hf hg := Strip.mk ((f₀ ⊗ₜ f₁) * p * (f₀ ⊗ₜ g₁))
        (show (f₀ ⊗ₜ[k] f₁) * ((f₀ ⊗ₜ f₁) * p * (f₀ ⊗ₜ g₁)) = _ by
          rw [← mul_assoc, ← mul_assoc, hf.eq])
        (show (f₀ ⊗ₜ[k] f₁) * p * (f₀ ⊗ₜ g₁) * (f₀ ⊗ₜ g₁) = _ by rw [mul_assoc, hg.eq])
      have h₁ := hp z₁ rfl
      have h₂ := hq (z - z₁) (by
        show z.val - z₁.val = _
        rw [hz, Strip.val_mk, mul_add, add_mul, add_sub_cancel_left])
      rw [map_sub, map_sub, map_sub, h₁] at h₂
      exact sub_left_inj.1 h₂
    | tmul a b =>
      intro z hz
      let x : InnerStrip hf₁ hg₁ := Strip.mk (f₁ * b * g₁)
        (show f₁ * (f₁ * b * g₁) = _ by rw [← mul_assoc, ← mul_assoc, hf₁.eq])
        (show f₁ * b * g₁ * g₁ = _ by rw [mul_assoc, hg₁.eq])
      obtain ⟨z', hz'⟩ := exists_blockStrip (hf := hf) (hg := hg) hf₀ x
      induction m using TensorProduct.induction_on with
      | zero => rw [map_zero, AddMonoidHom.zero_apply, map_zero, map_zero]
      | add p q hp hq => rw [map_add, AddMonoidHom.add_apply, map_add, map_add, hp, hq]
      | tmul l y =>
        rw [tmulHom_blockStrip a b l y z z' hz hz']
        exact h _ y x z' hz'
  exact key z.val z (by
    rw [show (f₀ ⊗ₜ[k] f₁) * z.val = z.val from z.left_val]
    exact z.val_right.symm)

/-- **The piece between two blocks.** If the strip from `f₁` to `g₁` carries `Y` to `Z`, the strip
from `f₀ ⊗ f₁` to `f₀ ⊗ g₁` carries `L ⊗ Y` to `L ⊗ Z`. -/
theorem exists_blockPieceEquiv
    (φ : BalancedTensorProduct hf₁.Corner Y
      (Strip (NonUnitalRingHom.id A₁) hf₁ (NonUnitalRingHom.id A₁) hg₁) ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z)
    (hφ : ∀ (c : k) y x,
      φ (tmulHom hf₁.Corner Y _ (c • y) x) = c • φ (tmulHom hf₁.Corner Y _ y x)) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
    ∃ Φ : BalancedTensorProduct hf.Corner (L ⊗[k] Y) (Strip (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hf
        (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hg) ≃ₗ[hg.Cornerᵐᵒᵖ] L ⊗[k] Z,
      ∀ (l : L) (y : Y) (x : Strip (NonUnitalRingHom.id A₁) hf₁ (NonUnitalRingHom.id A₁) hg₁)
        (z : Strip (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hf (NonUnitalRingHom.id (A₀ ⊗[k] A₁)) hg),
        z.val = f₀ ⊗ₜ[k] x.val →
        Φ (tmulHom hf.Corner _ _ (l ⊗ₜ[k] y) z) = l ⊗ₜ[k] φ (tmulHom hf₁.Corner Y _ y x) := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hf₁) hf L Y
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
  obtain ⟨F, hFG⟩ := exists_blockPieceHom (hf₀ := hf₀) (hf := hf) (hg := hg) (L := L) φ hφ
  obtain ⟨Finv, hInv⟩ := exists_blockPieceInv (hf₀ := hf₀) (hf := hf) (hg := hg) (L := L) φ hφ
  choose ι hι using exists_blockStrip (hf₁ := hf₁) (hg₁ := hg₁) (hf := hf) (hg := hg) hf₀
  have hright : ∀ z, F (Finv z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul l z =>
      rw [← φ.apply_symm_apply z]
      induction φ.symm z using tmul_induction with
      | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
      | add p q hp hq => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hp, hq]
      | tmul y x => rw [hInv l y x _ (hι x), hFG l y x _ (hι x)]
  have hleft : ∀ t, Finv (F t) = t := DFunLike.congr_fun (blockPiece_addHom_ext (hf := hf)
    (hg := hg) (θ := Finv.comp F.toAddMonoidHom) (θ' := AddMonoidHom.id _) fun l y x z hz => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      exact (congrArg Finv (hFG l y x z hz)).trans (hInv l y x z hz))
  exact ⟨{ F with
           invFun := Finv
           left_inv := hleft
           right_inv := hright }, hFG⟩

omit [AddCommGroup Y] [Module k Y] [Module hf₁.Cornerᵐᵒᵖ Y] [SMulCommClass hf₁.Cornerᵐᵒᵖ k Y]
  [IsScalarTower k hf₁.Cornerᵐᵒᵖ Y] in
/-- An element of `W` in front of the second factor, as a map over the corner of the two blocks. -/
theorem exists_secondFactorMap {C : Type u} [Ring C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W] [Module Cᵐᵒᵖ W] [IsScalarTower k Cᵐᵒᵖ W]
    [Module C Z] [IsScalarTower k C Z] [SMulCommClass C hg₁.Cornerᵐᵒᵖ Z]
    {Z' : Type u} [AddCommGroup Z'] [Module k Z'] [Module hg₁.Cornerᵐᵒᵖ Z']
    [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z'] [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z']
    (ψ : BalancedTensorProduct C W Z ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z')
    (hψ : ∀ (c : k) b y, ψ (tmulHom C W Z (c • b) y) = c • ψ (tmulHom C W Z b y)) (b : W) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z'
    ∃ K : L ⊗[k] Z →ₗ[hg.Cornerᵐᵒᵖ] L ⊗[k] Z',
      ∀ l y, K (l ⊗ₜ y) = l ⊗ₜ ψ (tmulHom C W Z b y) := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z'
  have hscal : ∀ (c : k) y, tmulHom C W Z b (c • y) = tmulHom C W Z (c • b) y := fun c y => by
    rw [← IsScalarTower.algebraMap_smul C c y, tmulHom_algebraMap_smul]
  let θ : Z →ₗ[k] Z' :=
    { toFun := fun y => ψ (tmulHom C W Z b y)
      map_add' := fun y y' => by rw [map_add, map_add]
      map_smul' := fun c y => by rw [hscal, hψ, RingHom.id_apply] }
  have hθ : ∀ b₁ y, θ (cornerAct (k := k) hg₁ Z b₁ y) = cornerAct (k := k) hg₁ Z' b₁ (θ y) :=
    fun b₁ y => by
      show ψ (tmulHom C W Z b (op (IsIdempotentElem.Corner.mk' hg₁ b₁) • y)) = _
      rw [← smul_tmul_right, map_smul]
      rfl
  have hK : ∀ w m, LinearMap.lTensor L θ (blockAct hf₀ hg₁ L Z w m) =
      blockAct hf₀ hg₁ L Z' w (LinearMap.lTensor L θ m) := fun w m => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | tmul a b₁ =>
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul l y => simp only [blockAct_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul, hθ]
  exact ⟨{ toFun := LinearMap.lTensor L θ
           map_add' := map_add _
           map_smul' := fun e m => hK (cornerVal e.unop) m }, fun l y => rfl⟩

omit [AddCommGroup Y] [Module k Y] [Module hf₁.Cornerᵐᵒᵖ Y] [SMulCommClass hf₁.Cornerᵐᵒᵖ k Y]
  [IsScalarTower k hf₁.Cornerᵐᵒᵖ Y] in
/-- **An action on the second factor, induced.** If `ψ` computes `W ⊗ Z` over `C`, then `W` carries
the module induced from `L ⊗ Z` to the one induced from `L ⊗ Z'`, when `C` acts there through the
second factor. -/
theorem exists_inducedLeftEquiv {C : Type u} [Ring C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W] [Module Cᵐᵒᵖ W] [IsScalarTower k Cᵐᵒᵖ W]
    [Module C Z] [IsScalarTower k C Z] [SMulCommClass C hg₁.Cornerᵐᵒᵖ Z]
    {Z' : Type u} [AddCommGroup Z'] [Module k Z'] [Module hg₁.Cornerᵐᵒᵖ Z']
    [SMulCommClass hg₁.Cornerᵐᵒᵖ k Z'] [IsScalarTower k hg₁.Cornerᵐᵒᵖ Z']
    {R : Type u} [Ring R] {j : A₀ ⊗[k] A₁ →ₙ+* R} {g : R} {hgR : IsIdempotentElem g}
    (ψ : BalancedTensorProduct C W Z ≃ₗ[hg₁.Cornerᵐᵒᵖ] Z')
    (hψ : ∀ (c : k) b y, ψ (tmulHom C W Z (c • b) y) = c • ψ (tmulHom C W Z b y)) :
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z'
    ∀ [Module C (BalancedTensorProduct hg.Corner (L ⊗[k] Z)
          (Strip j hg (NonUnitalRingHom.id R) hgR))],
      (∀ (c : C) (l : L) (y : Z) (x : Strip j hg (NonUnitalRingHom.id R) hgR),
        c • tmulHom hg.Corner (L ⊗[k] Z) _ (l ⊗ₜ[k] y) x =
          tmulHom hg.Corner (L ⊗[k] Z) _ (l ⊗ₜ[k] (c • y)) x) →
      ∃ Ψ : BalancedTensorProduct C W (BalancedTensorProduct hg.Corner (L ⊗[k] Z)
          (Strip j hg (NonUnitalRingHom.id R) hgR)) ≃+
          BalancedTensorProduct hg.Corner (L ⊗[k] Z') (Strip j hg (NonUnitalRingHom.id R) hgR),
        ∀ (b : W) (l : L) (y : Z) (x : Strip j hg (NonUnitalRingHom.id R) hgR),
          Ψ (tmulHom C W _ b (tmulHom hg.Corner _ _ (l ⊗ₜ[k] y) x)) =
            tmulHom hg.Corner _ _ (l ⊗ₜ[k] ψ (tmulHom C W Z b y)) x := by
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hg L Z'
  intro _ hact
  exact exists_exchange_secondFactor ψ.toAddEquiv hψ hact
    fun b => exists_secondFactorMap (hf₀ := hf₀) (hg := hg) (L := L) ψ hψ b

end FloerLinks.Webster

end
