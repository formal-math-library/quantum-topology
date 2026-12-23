/-
Products of bimodules that are strips and induced modules in a frame.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.ExchangeFrame
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransport

/-!
# Products of bimodules read in a frame

Let two bimodules be strips of quotients and two others induced modules, compatibly with
isomorphisms of the algebras onto the corners. Then the exchange of a strip with an induced module
is an isomorphism of their products that respects both actions, and the higher `Tor` of an induced
module against the strip vanishes.

## Main definitions

* `FloerLinks.Webster.rightModuleAlong`, `FloerLinks.Webster.leftModuleAlong`: modules
  carried along isomorphisms.
* `FloerLinks.Webster.tensorTransportEquiv`: products carried along isomorphisms.

## Main results

* `FloerLinks.Webster.isTorAcyclic_frame`: the vanishing.
* `FloerLinks.Webster.exists_frameExchange`: the isomorphism, its equivariance and its value.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct

namespace FloerLinks.Webster

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

section Along

variable {A A' : Type u} [Ring A] [Ring A'] (φ : A ≃+* A') {K M : Type u} [AddCommGroup K]
  [AddCommGroup M] (κ : K ≃+ M)

/-- A right module carried along isomorphisms of the ring and of the group. -/
@[implicit_reducible] def rightModuleAlong [Module Aᵐᵒᵖ K] : Module A'ᵐᵒᵖ M where
  smul c m := κ (op (φ.symm c.unop) • κ.symm m)
  one_smul m := by
    show κ (op (φ.symm 1) • κ.symm m) = m
    rw [map_one, op_one, one_smul, AddEquiv.apply_symm_apply]
  mul_smul c d m := by
    show κ (op (φ.symm (d.unop * c.unop)) • κ.symm m) =
      κ (op (φ.symm c.unop) • κ.symm (κ (op (φ.symm d.unop) • κ.symm m)))
    rw [AddEquiv.symm_apply_apply, map_mul, op_mul, mul_smul]
  smul_zero c := by
    show κ (op (φ.symm c.unop) • κ.symm 0) = 0
    rw [map_zero, smul_zero, map_zero]
  smul_add c m m' := by
    show κ (op (φ.symm c.unop) • κ.symm (m + m')) =
      κ (op (φ.symm c.unop) • κ.symm m) + κ (op (φ.symm c.unop) • κ.symm m')
    rw [map_add, smul_add, map_add]
  add_smul c d m := by
    show κ (op (φ.symm (c.unop + d.unop)) • κ.symm m) =
      κ (op (φ.symm c.unop) • κ.symm m) + κ (op (φ.symm d.unop) • κ.symm m)
    rw [map_add, op_add, add_smul, map_add]
  zero_smul m := by
    show κ (op (φ.symm 0) • κ.symm m) = 0
    rw [map_zero, op_zero, zero_smul, map_zero]

/-- A left module carried along isomorphisms of the ring and of the group. -/
@[implicit_reducible] def leftModuleAlong [Module A K] : Module A' M where
  smul c m := κ (φ.symm c • κ.symm m)
  one_smul m := by
    show κ (φ.symm 1 • κ.symm m) = m
    rw [map_one, one_smul, AddEquiv.apply_symm_apply]
  mul_smul c d m := by
    show κ (φ.symm (c * d) • κ.symm m) = κ (φ.symm c • κ.symm (κ (φ.symm d • κ.symm m)))
    rw [AddEquiv.symm_apply_apply, map_mul, mul_smul]
  smul_zero c := by
    show κ (φ.symm c • κ.symm 0) = 0
    rw [map_zero, smul_zero, map_zero]
  smul_add c m m' := by
    show κ (φ.symm c • κ.symm (m + m')) = κ (φ.symm c • κ.symm m) + κ (φ.symm c • κ.symm m')
    rw [map_add, smul_add, map_add]
  add_smul c d m := by
    show κ (φ.symm (c + d) • κ.symm m) = κ (φ.symm c • κ.symm m) + κ (φ.symm d • κ.symm m)
    rw [map_add, add_smul, map_add]
  zero_smul m := by
    show κ (φ.symm 0 • κ.symm m) = 0
    rw [map_zero, zero_smul, map_zero]

variable {N N' : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A' N']
  [Module Aᵐᵒᵖ K] [Module A'ᵐᵒᵖ M] (hK : ∀ (a : A) m, κ (op a • m) = op (φ a) • κ m)
  (eN : N ≃+ N') (hN : ∀ (a : A) n, eN (a • n) = φ a • eN n)

/-- The products carried along isomorphisms. -/
def tensorTransportEquiv : BalancedTensorProduct A K N ≃+ BalancedTensorProduct A' M N' :=
  AddEquiv.ofBijective (tensorTransport φ κ hK eN hN) ⟨tensorTransport_injective φ κ hK eN hN,
    fun z => by
      induction z using tmul_induction with
      | zero => exact ⟨0, map_zero _⟩
      | tmul m n => exact ⟨tmulHom A K N (κ.symm m) (eN.symm n), by simp⟩
      | add z z' hz hz' =>
        obtain ⟨x, rfl⟩ := hz
        obtain ⟨y, rfl⟩ := hz'
        exact ⟨x + y, map_add _ _ _⟩⟩

/-- The value on an elementary tensor. -/
theorem tensorTransportEquiv_tmul (m : K) (n : N) :
    tensorTransportEquiv φ κ hK eN hN (tmulHom A K N m n) = tmulHom A' M N' (κ m) (eN n) :=
  rfl

end Along

variable {k : Type v} [Field k] {A₀ A₁ R S S₁ : Type u} [Ring A₀] [Algebra k A₀] [Ring A₁]
  [Algebra k A₁] [Ring R] [Ring S] [Ring S₁] [Algebra k S₁]
  {π : R →ₙ+* S} {π₁ : A₁ →ₙ+* S₁} (hπ₁ : ∀ (c : k) a, π₁ (c • a) = c • π₁ a)
  {j : A₀ ⊗[k] A₁ →ₙ+* R} {e g : R} {f₀ : A₀} {e₁ g₁ : A₁}
  {he : IsIdempotentElem e} {hg : IsIdempotentElem g} {hf₀ : IsIdempotentElem f₀}
  {he₁ : IsIdempotentElem e₁} {hg₁ : IsIdempotentElem g₁}
  {hf : IsIdempotentElem (f₀ ⊗ₜ[k] e₁)} {hf' : IsIdempotentElem (f₀ ⊗ₜ[k] g₁)}
  {L : Type u} [AddCommGroup L] [Module k L] [Module hf₀.Cornerᵐᵒᵖ L]
  [SMulCommClass hf₀.Cornerᵐᵒᵖ k L] [IsScalarTower k hf₀.Cornerᵐᵒᵖ L]
  {T T' E : Type u} [Ring T] [Ring T'] [Ring E]
  {K B : Type u} [AddCommGroup K] [Module T' K] [Module Tᵐᵒᵖ K] [AddCommGroup B] [Module T B]
  [Module Eᵐᵒᵖ B] [SMulCommClass T' Tᵐᵒᵖ K] [SMulCommClass T Eᵐᵒᵖ B]
  (α : T ≃+* (he.map π).Corner)
  (βB : B ≃+ Strip (NonUnitalRingHom.id S) (he.map π) (NonUnitalRingHom.id S) (hg.map π))
  (hBl : ∀ t x, βB (t • x) = α t • βB x)
  (h₁ : j (f₀ ⊗ₜ[k] e₁) * e = j (f₀ ⊗ₜ[k] e₁)) (h₂ : e * j (f₀ ⊗ₜ[k] e₁) = j (f₀ ⊗ₜ[k] e₁))
  (hπ : HasExactPull π he hg)

include hπ₁ hBl h₁ h₂ hπ in
/-- **The higher `Tor` of the induced module against the strip vanishes.** -/
theorem isTorAcyclic_frame :
    letI Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
    haveI : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := he₁) hf L Y
    ∀ (κ : K ≃+ BalancedTensorProduct hf.Corner (L ⊗[k] Y)
        (Strip j hf (NonUnitalRingHom.id R) he)),
      (∀ (t : T) (a : he.Corner), cornerVal (α t) = π (cornerVal a) →
        ∀ x, κ (op t • x) = op a • κ x) →
      IsTorAcyclic hf.Corner (L ⊗[k] Y) (Strip j hf (NonUnitalRingHom.id R) he) →
      IsTorAcyclic hf.Corner (L ⊗[k] Y) (Strip j hf (NonUnitalRingHom.id R) hg) →
      IsTorAcyclic T K B := by
  let Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
  have : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := he₁) hf L Y
  intro κ hκ he' hg'
  let := rightModuleAlong α κ
  refine IsTorAcyclic.of_ringEquiv α κ (fun t x => ?_) βB hBl
    (isTorAcyclic_induced_image h₁ h₂ (fun a b hb m => ?_) hπ he' hg')
  · show κ (op t • x) = κ (op (α.symm (α t)) • κ.symm (κ x))
    rw [RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  · show κ (op (α.symm b) • κ.symm m) = op a • m
    rw [hκ _ a (by rw [RingEquiv.apply_symm_apply]; exact hb), AddEquiv.apply_symm_apply]

variable {T₁ : Type u} [Ring T₁] {B' K' : Type u} [AddCommGroup B'] [Module T' B']
  [Module T₁ᵐᵒᵖ B'] [SMulCommClass T' T₁ᵐᵒᵖ B'] [AddCommGroup K'] [Module T₁ K'] [Module Eᵐᵒᵖ K']
  [SMulCommClass T₁ Eᵐᵒᵖ K'] (ατ : E ≃+* (hg.map π).Corner)
  (α₁ : T' ≃+* (he₁.map π₁).Corner) (α₁τ : T₁ ≃+* (hg₁.map π₁).Corner)
  (hBr : ∀ b x, βB (op b • x) = op (ατ b) • βB x)
  (βW : B' ≃+ Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) (NonUnitalRingHom.id S₁) (hg₁.map π₁))
  (hWl : ∀ t x, βW (t • x) = α₁ t • βW x) (hWr : ∀ b x, βW (op b • x) = op (α₁τ b) • βW x)
  (hsurj : Function.Surjective π) (hsurj₁ : Function.Surjective π₁)
  (hpull : HasExactPull π₁ he₁ hg₁)
  (hpush : Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
    (Strip (NonUnitalRingHom.id _) hf (NonUnitalRingHom.id _) hf')
    (Strip j hf' (NonUnitalRingHom.id R) hg) →+ Strip j hf (NonUnitalRingHom.id R) hg))

set_option maxHeartbeats 1600000 in
-- the types of the strips and modules are long
include hπ₁ hBl hBr hWl hWr hsurj hsurj₁ h₁ h₂ hπ hpull hpush in
/-- **The products agree**: a bijection that respects both actions, with its value on the
generators. -/
theorem exists_frameExchange :
    letI Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
    letI Y' := Strip (NonUnitalRingHom.id S₁) (hg₁.map π₁) π₁ hg₁
    haveI : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
    haveI : IsScalarTower k hg₁.Cornerᵐᵒᵖ Y' := Strip.isScalarTower_right hπ₁
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := he₁) hf L Y
    letI := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hf' L Y'
    ∀ (κ : K ≃+ BalancedTensorProduct hf.Corner (L ⊗[k] Y)
        (Strip j hf (NonUnitalRingHom.id R) he))
      (κ' : K' ≃+ BalancedTensorProduct hf'.Corner (L ⊗[k] Y')
        (Strip j hf' (NonUnitalRingHom.id R) hg)),
      (∀ (t : T) (a : he.Corner), cornerVal (α t) = π (cornerVal a) →
        ∀ x, κ (op t • x) = op a • κ x) →
      (∀ (b : E) (a : hg.Corner), cornerVal (ατ b) = π (cornerVal a) →
        ∀ x, κ' (op b • x) = op a • κ' x) →
      (∀ (t : T') (l : L) (y : Y) (z : Strip j hf (NonUnitalRingHom.id R) he),
        t • κ.symm (tmulHom hf.Corner (L ⊗[k] Y) _ (l ⊗ₜ[k] y) z) =
          κ.symm (tmulHom hf.Corner (L ⊗[k] Y) _ (l ⊗ₜ[k] (α₁ t • y)) z)) →
      (∀ (t : T₁) (l : L) (y : Y') (z : Strip j hf' (NonUnitalRingHom.id R) hg),
        t • κ'.symm (tmulHom hf'.Corner (L ⊗[k] Y') _ (l ⊗ₜ[k] y) z) =
          κ'.symm (tmulHom hf'.Corner (L ⊗[k] Y') _ (l ⊗ₜ[k] (α₁τ t • y)) z)) →
      ∃ Θ : BalancedTensorProduct T₁ B' K' ≃+ BalancedTensorProduct T K B,
        (∀ (t : T') z, Θ (t • z) = t • Θ z) ∧ (∀ (b : E) z, Θ (op b • z) = op b • Θ z) ∧
        ∀ (c : B') (p : K') (q : K) (y : B) (l : L)
          (x : Strip (NonUnitalRingHom.id A₁) he₁ (NonUnitalRingHom.id A₁) hg₁)
          (r : Strip j hf' (NonUnitalRingHom.id R) hg),
          κ' p = tmulHom hf'.Corner (L ⊗[k] Y') _
            (l ⊗ₜ[k] (Strip.mk (π₁ g₁) (hg₁.map π₁).eq (hg₁.map π₁).eq : Y')) r →
          κ q = tmulHom hf.Corner (L ⊗[k] Y) _
            (l ⊗ₜ[k] (Strip.mk (π₁ e₁) (he₁.map π₁).eq (he₁.map π₁).eq : Y))
            (Strip.mk (j (f₀ ⊗ₜ[k] e₁)) (by rw [← map_mul, hf.eq]) h₁) →
          (βW c).val = π₁ x.val → (βB y).val = π (j (f₀ ⊗ₜ[k] x.val) * r.val) →
          Θ (tmulHom T₁ B' K' c p) = tmulHom T K B q y := by
  let Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
  let Y' := Strip (NonUnitalRingHom.id S₁) (hg₁.map π₁) π₁ hg₁
  have : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
  have : IsScalarTower k hg₁.Cornerᵐᵒᵖ Y' := Strip.isScalarTower_right hπ₁
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := he₁) hf L Y
  let := twoBlockModule (hf₀ := hf₀) (hf₁ := hg₁) hf' L Y'
  intro κ κ' hκ hκ' hl hl'
  let := rightModuleAlong α κ
  let := leftModuleAlong α₁τ κ'
  obtain ⟨Ψ, hΨ⟩ := exists_exchangeEquiv (he := he) (hg := hg) (hf₀ := hf₀) (hf := hf) (hf' := hf')
    (L := L) hπ₁ h₁ h₂ hπ hpull hpush
    (fun a b hb m => show κ (op (α.symm b) • κ.symm m) = op a • m by
      rw [hκ _ a (by rw [RingEquiv.apply_symm_apply]; exact hb), AddEquiv.apply_symm_apply])
    (fun c l y z => show κ' (α₁τ.symm c • κ'.symm _) = _ by
      rw [hl', RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  let eW := tensorTransportEquiv α₁τ βW hWr κ'
    (fun a m => show κ' (a • m) = κ' (α₁τ.symm (α₁τ a) • κ'.symm (κ' m)) by
      rw [RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply])
  let eK := tensorTransportEquiv α κ
    (fun a m => show κ (op a • m) = κ (op (α.symm (α a)) • κ.symm (κ m)) by
      rw [RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]) βB hBl
  let Θ := (eW.trans Ψ).trans eK.symm
  have hval : ∀ (c : B') (p : K') (q : K) (y : B) (l : L)
      (x : Strip (NonUnitalRingHom.id A₁) he₁ (NonUnitalRingHom.id A₁) hg₁)
      (r : Strip j hf' (NonUnitalRingHom.id R) hg),
      κ' p = tmulHom hf'.Corner (L ⊗[k] Y') _
        (l ⊗ₜ[k] (Strip.mk (π₁ g₁) (hg₁.map π₁).eq (hg₁.map π₁).eq : Y')) r →
      κ q = tmulHom hf.Corner (L ⊗[k] Y) _
        (l ⊗ₜ[k] (Strip.mk (π₁ e₁) (he₁.map π₁).eq (he₁.map π₁).eq : Y))
        (Strip.mk (j (f₀ ⊗ₜ[k] e₁)) (by rw [← map_mul, hf.eq]) h₁) →
      (βW c).val = π₁ x.val → (βB y).val = π (j (f₀ ⊗ₜ[k] x.val) * r.val) →
      Θ (tmulHom T₁ B' K' c p) = tmulHom T K B q y := fun c p q y l x r hp hq hc hy => by
    refine eK.symm_apply_eq.2 ?_
    show Ψ (tmulHom _ _ _ (βW c) (κ' p)) = tmulHom _ _ _ (κ q) (βB y)
    rw [hp, hΨ _ l x r (βB y) hc hy, hq]
  -- every element is a sum of tensors of the form in `hval`
  have hgen : ∀ {motive : BalancedTensorProduct T₁ B' K' → Prop}, motive 0 →
      (∀ z z', motive z → motive z' → motive (z + z')) →
      (∀ (c : B') (l : L) (x : Strip (NonUnitalRingHom.id A₁) he₁ (NonUnitalRingHom.id A₁) hg₁)
        (r : Strip j hf' (NonUnitalRingHom.id R) hg), (βW c).val = π₁ x.val →
        motive (tmulHom T₁ B' K' c (κ'.symm (tmulHom hf'.Corner (L ⊗[k] Y') _
          (l ⊗ₜ[k] (Strip.mk (π₁ g₁) (hg₁.map π₁).eq (hg₁.map π₁).eq : Y')) r)))) →
      ∀ z, motive z := by
    intro motive h0 hadd htmul z
    induction z using tmul_induction with
    | zero => exact h0
    | add z z' hz hz' => exact hadd z z' hz hz'
    | tmul c p =>
      obtain ⟨m, rfl⟩ := κ'.symm.surjective p
      induction m using tmul_induction with
      | zero => rw [map_zero, map_zero]; exact h0
      | add m m' hm hm' => rw [map_add, map_add]; exact hadd _ _ hm hm'
      | tmul ly r =>
        induction ly using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, AddMonoidHom.zero_apply, map_zero, map_zero]
          exact h0
        | add a b ha hb =>
          rw [map_add, AddMonoidHom.add_apply, map_add, map_add]
          exact hadd _ _ ha hb
        | tmul l y =>
          let d : (hg₁.map π₁).Corner := toCorner (hg₁.map π₁) y.val y.left_val y.val_right
          rw [show y = α₁τ (α₁τ.symm d) •
              (Strip.mk (π₁ g₁) (hg₁.map π₁).eq (hg₁.map π₁).eq : Y') from
            Strip.ext (by
              rw [RingEquiv.apply_symm_apply]
              exact y.val_right.symm), ← hl', ← tmulHom_balanced]
          set c' := op (α₁τ.symm d) • c
          obtain ⟨x₀, hx₀⟩ := hsurj₁ (βW c').val
          refine htmul c' l (Strip.mk (e₁ * x₀ * g₁)
            (show e₁ * (e₁ * x₀ * g₁) = _ by rw [← mul_assoc, ← mul_assoc, he₁.eq])
            (show e₁ * x₀ * g₁ * g₁ = _ by rw [mul_assoc, hg₁.eq])) r ?_
          rw [Strip.val_mk, map_mul, map_mul, hx₀]
          exact ((congrArg (· * π₁ g₁) (βW c').left_val).trans (βW c').val_right).symm
  -- the special right factor
  let one : Y := Strip.mk (π₁ e₁) (he₁.map π₁).eq (he₁.map π₁).eq
  let x₁ : Strip j hf (NonUnitalRingHom.id R) he :=
    Strip.mk (j (f₀ ⊗ₜ[k] e₁)) (by rw [← map_mul, hf.eq]) h₁
  have hmk : ∀ (x : Strip (NonUnitalRingHom.id A₁) he₁ (NonUnitalRingHom.id A₁) hg₁)
      (r : Strip j hf' (NonUnitalRingHom.id R) hg),
      ∃ y : B, (βB y).val = π (j (f₀ ⊗ₜ[k] x.val) * r.val) := fun x r => by
    refine ⟨βB.symm (Strip.mk (π (j (f₀ ⊗ₜ[k] x.val) * r.val)) ?_ ?_), by
      rw [AddEquiv.apply_symm_apply, Strip.val_mk]⟩
    · show π e * π _ = π _
      rw [← map_mul, ← show (f₀ ⊗ₜ[k] e₁) * (f₀ ⊗ₜ[k] x.val) = f₀ ⊗ₜ[k] x.val by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq]
        exact congrArg _ x.left_val, map_mul j, ← mul_assoc, ← mul_assoc e, h₂]
    · show π _ * π g = π _
      rw [← map_mul, mul_assoc]
      exact congrArg (fun s => π (_ * s)) r.val_right
  refine ⟨Θ, fun t z => ?_, fun b z => ?_, hval⟩
  · refine hgen (motive := fun z => Θ (t • z) = t • Θ z) (by rw [smul_zero, map_zero, smul_zero])
      (fun z z' hz hz' => by simp only [smul_add, map_add, hz, hz']) (fun c l x r hc => ?_) z
    · obtain ⟨y, hy⟩ := hmk x r
      rw [hval c _ (κ.symm (tmulHom hf.Corner (L ⊗[k] Y) _ (l ⊗ₜ[k] one) x₁)) y l x r
        (κ'.apply_symm_apply _) (κ.apply_symm_apply _) hc hy]
      rw [smul_tmul_left, smul_tmul_left, hl]
      -- move the new left factor through the block
      obtain ⟨a₀, ha₀⟩ := hsurj₁ (cornerVal (α₁ t))
      let xa : he₁.Corner := toCorner he₁ (e₁ * a₀ * e₁)
        (by rw [← mul_assoc, ← mul_assoc, he₁.eq]) (by rw [mul_assoc, he₁.eq])
      have hxa : π₁ (cornerVal xa) = cornerVal (α₁ t) := by
        show π₁ (e₁ * a₀ * e₁) = _
        rw [map_mul, map_mul, ha₀]
        exact (congrArg (· * π₁ e₁) (mul_cornerVal (α₁ t))).trans (cornerVal_mul_self (α₁ t))
      let af : hf.Corner := toCorner hf (f₀ ⊗ₜ[k] cornerVal xa)
        (by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, mul_cornerVal])
        (by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq, cornerVal_mul_self])
      let ae : he.Corner := toCorner he (e * j (f₀ ⊗ₜ[k] cornerVal xa) * e)
        (by rw [← mul_assoc, ← mul_assoc, he.eq]) (by rw [mul_assoc, he.eq])
      have hact : (l ⊗ₜ[k] (α₁ t • one) : L ⊗[k] Y) = op af • (l ⊗ₜ[k] one) := by
        show _ = blockAct hf₀ he₁ L Y (f₀ ⊗ₜ cornerVal xa) (l ⊗ₜ one)
        rw [blockAct_tmul, cornerAct_unit, TensorProduct.map_tmul, cornerAct_corner]
        refine congrArg (l ⊗ₜ[k] ·) (Strip.ext ?_)
        show cornerVal (α₁ t) * π₁ e₁ = π₁ e₁ * π₁ (cornerVal xa)
        rw [hxa, cornerVal_mul_self]
        exact (mul_cornerVal (α₁ t)).symm
      have haf : f₀ ⊗ₜ[k] cornerVal xa = (f₀ ⊗ₜ[k] e₁) * (f₀ ⊗ₜ cornerVal xa) :=
        (mul_cornerVal af).symm
      have haf' : f₀ ⊗ₜ[k] cornerVal xa = (f₀ ⊗ₜ cornerVal xa) * (f₀ ⊗ₜ[k] e₁) :=
        (cornerVal_mul_self af).symm
      have hae : af • x₁ = op ae • x₁ := Strip.ext (by
        show j (f₀ ⊗ₜ[k] cornerVal xa) * j (f₀ ⊗ₜ e₁) =
          j (f₀ ⊗ₜ[k] e₁) * (e * j (f₀ ⊗ₜ[k] cornerVal xa) * e)
        conv_rhs => rw [← mul_assoc, ← mul_assoc, h₁, ← map_mul, ← haf, haf', map_mul, mul_assoc,
          h₁]
        )
      have hκt : κ.symm (tmulHom hf.Corner (L ⊗[k] Y) _ (l ⊗ₜ[k] one) (op ae • x₁)) =
          op (α.symm (toCorner (he.map π) (π (cornerVal ae))
            (by rw [← map_mul, mul_cornerVal]) (by rw [← map_mul, cornerVal_mul_self]))) •
            κ.symm (tmulHom hf.Corner (L ⊗[k] Y) _ (l ⊗ₜ[k] one) x₁) := by
        rw [AddEquiv.symm_apply_eq, hκ _ ae (by rw [RingEquiv.apply_symm_apply]; rfl),
          AddEquiv.apply_symm_apply]
        rfl
      rw [hact, tmulHom_balanced, hae, hκt, tmulHom_balanced]
      refine hval _ _ _ _ l (xa • x) r (κ'.apply_symm_apply _) (κ.apply_symm_apply _) ?_ ?_
      · rw [hWl]
        show cornerVal (α₁ t) * (βW c).val = π₁ (cornerVal xa * x.val)
        rw [hc, map_mul, hxa]
      · rw [hBl, RingEquiv.apply_symm_apply]
        show π (e * j (f₀ ⊗ₜ[k] cornerVal xa) * e) * (βB y).val =
          π (j (f₀ ⊗ₜ[k] (cornerVal xa * x.val)) * r.val)
        rw [hy, ← map_mul]
        refine congrArg π ?_
        rw [← show (f₀ ⊗ₜ[k] cornerVal xa) * (f₀ ⊗ₜ x.val) = f₀ ⊗ₜ (cornerVal xa * x.val) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, hf₀.eq], map_mul, mul_assoc]
        conv_lhs => rw [haf', map_mul, ← mul_assoc e, ← mul_assoc e]
        conv_rhs => rw [haf', map_mul]
        rw [haf, map_mul, ← mul_assoc e, h₂]
        simp only [mul_assoc]
        rw [← mul_assoc (j (f₀ ⊗ₜ[k] e₁)) e, h₁]
  · refine hgen (motive := fun z => Θ (op b • z) = op b • Θ z)
      (by rw [smul_zero, map_zero, smul_zero])
      (fun z z' hz hz' => by simp only [smul_add, map_add, hz, hz']) (fun c l x r hc => ?_) z
    · obtain ⟨y, hy⟩ := hmk x r
      obtain ⟨u₀, hu₀⟩ := hsurj (cornerVal (ατ b))
      let u : hg.Corner := toCorner hg (g * u₀ * g)
        (by rw [← mul_assoc, ← mul_assoc, hg.eq]) (by rw [mul_assoc, hg.eq])
      have hu : cornerVal (ατ b) = π (cornerVal u) := by
        show _ = π (g * u₀ * g)
        rw [map_mul, map_mul, hu₀]
        exact ((congrArg (· * π g) (mul_cornerVal (ατ b))).trans
          (cornerVal_mul_self (ατ b))).symm
      rw [hval c _ (κ.symm (tmulHom hf.Corner (L ⊗[k] Y) _ (l ⊗ₜ[k] one) x₁)) y l x r
        (κ'.apply_symm_apply _) (κ.apply_symm_apply _) hc hy, smul_tmul_right, smul_tmul_right]
      refine hval c _ _ _ l x (op u • r) ?_ (κ.apply_symm_apply _) hc ?_
      · rw [hκ' b u hu, AddEquiv.apply_symm_apply, smul_tmul_right]
      · rw [hBr]
        show (βB y).val * cornerVal (ατ b) = π (j (f₀ ⊗ₜ[k] x.val) * (r.val * cornerVal u))
        rw [hy, hu, ← map_mul, mul_assoc]

end FloerLinks.Webster

end
