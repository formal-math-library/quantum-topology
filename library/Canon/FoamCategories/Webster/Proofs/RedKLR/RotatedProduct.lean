/-
Diagrams with a block in front below as a product over the algebra beside the block.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedModule
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule

/-!
# The module of diagrams with a block in front as a product

Behind the block let the diagrams of two parts form a right module over a ring `B` onto which the
diagrams of the right part map, and let `R` be a left module over `B` onto whose parts at the
colours of the right part the products of a module `L` over a ring `Λ` with the right parts above
the block map. A map from the product of the two modules to the product of `L` with the module of
diagrams with the block in front that sends, for every shuffle, the juxtaposed diagrams to the
rotated ones is bijective.

## Main results

* `FloerLinks.Webster.RedKLR.bijective_rotatedProduct`: such a map is bijective.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v w

open Canon.KLR MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' μ : I →₀ ℕ} {v : Canon.KLR.Seq (ν + μ)}
  {X : Submodule k (KLRAlgebra P ν)} {Y : Submodule k (KLRAlgebra P (ν' + μ))}
  {Λ M L : Type w} [Ring Λ] [AddCommGroup L] [Module Λᵐᵒᵖ L] [AddCommGroup M] [Module k M]
  [Module Λ M]
  {M' : Shuffle ν μ v → Type w} [∀ g, AddCommGroup (M' g)] [∀ g, Module k (M' g)]
  [∀ g, Module Λ (M' g)] [∀ g, SMulCommClass k Λ (M' g)]
  (q : ∀ g, KLRAlgebra P (ν' + μ) →ₗ[k] M' g) (hq : ∀ g, Function.Surjective (q g))
  (u : KLRAlgebra P ν') (Θ : KLRAlgebra P (ν + (ν' + μ)) →ₗ[k] M)
  (Φ : (∀ g, M' g ⊗[k] leftQuotient P X g) ≃+ M) (hΦs : ∀ (c : Λ) m, Φ (c • m) = c • Φ m)
  (hΦ : ∀ c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ),
    Φ (fun g => TensorProduct.comm k _ _ (TensorProduct.map
      (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict (q g) (c g))) =
      Θ (rotatedSum v c * frontLift P ν ν' μ u))
  {B N R : Type w} [Ring B] [Algebra k B] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k Bᵐᵒᵖ N] [AddCommGroup R] [Module k R] [Module B R] [IsScalarTower k B R]
  (β : KLRAlgebra P μ → B) (Θ' : KLRAlgebra P (ν + μ) →ₗ[k] N)
  (hgen : ∀ n, ∃ r, Θ' (concatUnit P ν μ * r * e P v) = n)
  (hX : ∀ (g : Shuffle ν μ v) (x : KLRAlgebra P ν), x * e P g.leftSeq ∈ X →
    Θ' (juxtapose P ν μ ((x * e P g.leftSeq) ⊗ₜ e P g.rightSeq) *
      (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) = 0)
  (hN : ∀ (g : Shuffle ν μ v) (a : KLRAlgebra P ν) (b : KLRAlgebra P μ),
    Θ' (juxtapose P ν μ ((a * e P g.leftSeq) ⊗ₜ (b * e P g.rightSeq)) *
        (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) =
      op (β (b * e P g.rightSeq)) • Θ' (juxtapose P ν μ
        ((a * e P g.leftSeq) ⊗ₜ e P g.rightSeq) *
          (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)))
  (ι : ∀ g, L →+ (M' g →ₗ[k] R))
  (hιs : ∀ g (c : Λ) ℓ m, ι g (op c • ℓ) m = ι g ℓ (c • m))
  (hι : ∀ g y, ∃ ℓ m, ι g ℓ m = β (e P g.rightSeq) • y)
  (ψ : BalancedTensorProduct B N R →+ BalancedTensorProduct Λ L M)
  (hψ : ∀ (g : Shuffle ν μ v) (ℓ : L) (a : KLRAlgebra P ν) (z : KLRAlgebra P (ν' + μ)),
    ψ (tmulHom B N R (Θ' (juxtapose P ν μ ((a * e P g.leftSeq) ⊗ₜ e P g.rightSeq) *
        (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v))) (ι g ℓ (q g z))) =
      tmulHom Λ L M ℓ (Θ (rotatedSum v (Pi.single g (a ⊗ₜ z)) * frontLift P ν ν' μ u)))

include hq hΦ hΦs hgen hX hN hιs hι hψ in
/-- **A map from the product that sends juxtapositions to rotations is bijective.** -/
theorem bijective_rotatedProduct : Function.Bijective ψ := by
  have hf : ∀ g, ∃ f : leftQuotient P X g →ₗ[k] N, ∀ a,
      f ((X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict a) =
        Θ' (juxtapose P ν μ ((a * e P g.leftSeq) ⊗ₜ e P g.rightSeq) *
          (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) := fun g => by
    obtain ⟨f, hf⟩ := exists_comp_eq
      (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict
      (Θ' ∘ₗ LinearMap.mulRight k (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v) ∘ₗ
        (juxtapose P ν μ : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν + μ)) ∘ₗ
        (TensorProduct.mk k _ _).flip (e P g.rightSeq) ∘ₗ LinearMap.mulRight k (e P g.leftSeq))
      fun a ha => hX g a ((Submodule.Quotient.mk_eq_zero X).1 (congrArg Subtype.val ha))
    exact ⟨f, fun a => LinearMap.congr_fun hf a⟩
  choose f hf using hf
  have hbal : ∀ (c : k) (n : N) (y : R),
      tmulHom B N R (c • n) y = tmulHom B N R n (c • y) := fun c n y => by
    rw [← algebraMap_smul Bᵐᵒᵖ c n, ← algebraMap_smul B c y, MulOpposite.algebraMap_apply,
      tmulHom_balanced]
  let ev : ∀ g, M' g →+ L →+ R := fun g => AddMonoidHom.mk'
    (fun m => AddMonoidHom.mk' (fun ℓ => ι g ℓ m) fun ℓ ℓ' => by simp)
    fun m m' => AddMonoidHom.ext fun ℓ => map_add (ι g ℓ) m m'
  let B₀ : ∀ g, M' g →+ leftQuotient P X g →+ L →+ BalancedTensorProduct B N R := fun g =>
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun x => (tmulHom B N R (f g x)).comp (ev g m))
      fun x x' => AddMonoidHom.ext fun ℓ => by simp)
      fun m m' => AddMonoidHom.ext fun x => AddMonoidHom.ext fun ℓ => by simp
  let G : ∀ g, L →+ (M' g ⊗[k] leftQuotient P X g →+ BalancedTensorProduct B N R) := fun g =>
    (TensorProduct.liftAddHom (B₀ g) fun c m x => AddMonoidHom.ext fun ℓ => by
      show tmulHom B N R (f g x) (ι g ℓ (c • m)) = tmulHom B N R (f g (c • x)) (ι g ℓ m)
      rw [(ι g ℓ).map_smul, (f g).map_smul, hbal]).flip
  have hGs : ∀ g (c : Λ) ℓ m, G g (op c • ℓ) m = G g ℓ (c • m) := fun g c ℓ m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' h h' => simp only [smul_add, map_add, h, h']
    | tmul m x =>
      show tmulHom B N R (f g x) (ι g (op c • ℓ) m) = _
      rw [hιs, TensorProduct.smul_tmul']
      rfl
  let H : L →+ M →+ BalancedTensorProduct B N R :=
    AddMonoidHom.mk' (fun ℓ => ∑ g, ((G g ℓ).comp (Pi.evalAddMonoidHom _ g)).comp
      Φ.symm.toAddMonoidHom)
      fun ℓ ℓ' => AddMonoidHom.ext fun m => by
        simp [Finset.sum_add_distrib]
  let inv : BalancedTensorProduct Λ L M →+ BalancedTensorProduct B N R :=
    BalancedTensorProduct.lift H fun ℓ c m => by
      have e : Φ.symm (c • m) = c • Φ.symm m :=
        Φ.injective (by rw [Φ.apply_symm_apply, hΦs, Φ.apply_symm_apply])
      simp [H, e, hGs]
  have hinv : ∀ g ℓ a z, inv (tmulHom Λ L M ℓ
      (Θ (rotatedSum v (Pi.single g (a ⊗ₜ z)) * frontLift P ν ν' μ u))) =
      tmulHom B N R (Θ' (juxtapose P ν μ ((a * e P g.leftSeq) ⊗ₜ e P g.rightSeq) *
        (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v))) (ι g ℓ (q g z)) :=
    fun g ℓ a z => by
      show H ℓ _ = _
      rw [← hΦ]
      simp only [H, AddMonoidHom.mk'_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
        AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, AddEquiv.symm_apply_apply,
        Pi.evalAddMonoidHom_apply]
      rw [Finset.sum_eq_single g (fun g' _ h => by simp [Pi.single_eq_of_ne h])
        (fun h => absurd (Finset.mem_univ g) h)]
      show G g ℓ _ = _
      rw [Pi.single_eq_same]
      exact congrArg (fun n => tmulHom B N R n (ι g ℓ (q g z))) (hf g a)
  have hsurj : Function.Surjective inv := fun h => by
    suffices h' : ∀ h, h ∈ AddMonoidHom.range inv from h' h
    intro h
    induction h using tmul_induction with
    | zero => exact zero_mem _
    | add p p' hp hp' => exact add_mem hp hp'
    | tmul n y =>
      obtain ⟨r, rfl⟩ := hgen n
      obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) v r
      rw [hc, map_sum, map_sum, AddMonoidHom.finsetSum_apply]
      refine sum_mem fun g _ => ?_
      induction c g using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' =>
        simp only [add_mul, map_add, AddMonoidHom.add_apply]
        exact add_mem hp hp'
      | tmul a b =>
        have h1 := hN g a 1
        rw [one_mul] at h1
        rw [Algebra.TensorProduct.tmul_mul_tmul, hN, h1, ← mul_smul, ← op_mul, tmulHom_balanced,
          mul_smul]
        obtain ⟨ℓ, m, hm⟩ := hι g (β (b * e P g.rightSeq) • y)
        obtain ⟨z, rfl⟩ := hq g m
        exact ⟨_, (hinv g ℓ a z).trans (congrArg _ hm)⟩
  have hcomp : ∀ p, ψ (inv p) = p := fun p => by
    induction p using tmul_induction with
    | zero => simp
    | add p p' hp hp' => rw [map_add, map_add, hp, hp']
    | tmul ℓ m =>
      obtain ⟨m, rfl⟩ := Φ.surjective m
      rw [← Finset.univ_sum_single m, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      induction m g using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => rw [Pi.single_add, map_add, map_add, map_add, map_add, hp, hp']
      | tmul y x =>
        obtain ⟨z, rfl⟩ := hq g y
        obtain ⟨a, rfl⟩ := LinearMap.surjective_rangeRestrict
          (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)) x
        have e : Φ (Pi.single g (q g z ⊗ₜ
            (X.mkQ ∘ₗ LinearMap.mulRight k (e P g.leftSeq)).rangeRestrict a)) =
            Θ (rotatedSum v (Pi.single g (a ⊗ₜ z)) * frontLift P ν ν' μ u) := by
          rw [← hΦ]
          refine congrArg Φ (funext fun g' => ?_)
          rcases eq_or_ne g' g with rfl | hne
          · simp
          · simp [Pi.single_eq_of_ne hne]
        rw [e, hinv, hψ]
  exact ⟨fun p p' h => by
    obtain ⟨m, rfl⟩ := hsurj p
    obtain ⟨m', rfl⟩ := hsurj p'
    rw [hcomp, hcomp] at h
    rw [h], fun p => ⟨inv p, hcomp p⟩⟩

end FloerLinks.Webster.RedKLR

end
