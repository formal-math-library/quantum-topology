import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerRepresentation

/-!
# Invertible commutation along a retraction of towers

Let `ψ : B → B'` be a map of algebras and `σ : B' → B` a multiplicative linear map that need not
preserve `1`, with `σ ∘ ψ` the multiplication by `σ 1`, both compatible with two towers at one
pair of colours and one block that `σ 1` keeps. Invertible commutation in the tower on `B'` then
gives it in the tower on `B`.

## Main statements

* `Canon.TwoKacMoody.Tower.commutes_of_retraction`: the transfer.
-/

noncomputable section

namespace Canon.TwoKacMoody.Tower

universe u u' v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] {Ca : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum Ca X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} {T : Tower k B R Q Y}
  {B' : Type v} [Ring B'] [Algebra k B'] {I' : Type u'} {X' : Type*} [AddCommGroup X']
  {Ca' : GeneralizedCartanMatrix I'} {R' : GeneralizedRootDatum Ca' X'}
  {Q' : I' → I' → MvPolynomial (Fin 2) k} {Y' : Type*} {T' : Tower k B' R' Q' Y'}

/-- Invertible commutation transfers back along a retraction of towers. -/
theorem commutes_of_retraction (ψ : B →ₐ[k] B') (σ : B' →ₙₐ[k] B)
    (hσψ : ∀ b, σ (ψ b) = σ 1 * b)
    {i j : I} {i' j' : I'} {x : Y} {x' : Y'}
    (hσi : ∀ c, σ (T'.shift i' c) = T.shift i (σ c))
    (hσj : ∀ c, σ (T'.shift j' c) = T.shift j (σ c))
    (hψi : ∀ b, ψ (T.shift i b) = T'.shift i' (ψ b))
    (hψj : ∀ b, ψ (T.shift j b) = T'.shift j' (ψ b))
    (hdot : ψ (T.dot i) = T'.dot i') (hcross : ψ (T.cross j i) = T'.cross j' i')
    (hblock : ψ (T.block x) = T'.block x') (hx : σ 1 * T.block x = T.block x)
    (hup : σ 1 * T.block (T.up i x) = T.block (T.up i x))
    {n : ℤ} (hc : T'.Commutes i' j' x' n) : T.Commutes i j x n := by
  intro V _ _ β hβ c hcx
  have hone : ∀ b, σ b * σ 1 = σ b := fun b => by rw [← map_mul, mul_one]
  have hone' : ∀ b, σ 1 * σ b = σ b := fun b => by rw [← map_mul, one_mul]
  have hblock' : σ (T'.block x') = T.block x := by rw [← hblock, hσψ, hx]
  have he : σ (T'.e i') = σ 1 * T.e i := by rw [e, e, ← map_one ψ, ← hψi, hσψ, map_one ψ]
  have hedot : ∀ m : ℕ, ψ (T.e i * T.dot i ^ m) = T'.e i' * T'.dot i' ^ m := fun m => by
    rw [map_mul, map_pow, hdot, e, e, hψi, map_one]
  have hsdot : ∀ (b : B') (m : ℕ), σ (T'.shift j' b * T'.dot i' ^ m) =
      T.shift j (σ b) * T.dot i ^ m := fun b m => by
    rw [map_mul, ← hdot, ← map_pow, hσψ, ← mul_assoc, hone, hσj]
  have hpair : ∀ b q : B, β (σ 1 * b) (σ 1 * q) = β b q := fun b q => by
    have h1 : ∀ q, β (σ 1 * b) q = β b q := fun q => by
      rw [← hβ.block_mul, ← mul_assoc, T.block_comm x (σ 1), hx, hβ.block_mul]
    have h2 : ∀ q, β b q = β b (T.shift j (T.block (T.up i x)) * q) := fun q => by
      conv_lhs => rw [← hβ.mul_e, ← hβ.block_mul, ← mul_assoc, T.block_comm x b, mul_assoc,
        T.block_comm x (T.e i), show T.e i * T.block x = T.shift i (T.block (T.up i x)) from
          (T.shift_block i x).symm, hβ.balanced]
    have h3 : T.shift j (T.block (T.up i x)) * σ 1 = T.shift j (T.block (T.up i x)) := by
      conv_rhs => rw [← hup, ← hσψ, ← hσj, ← hone, hσj, hσψ, hup]
    rw [h1, h2 (σ 1 * q), ← mul_assoc, h3, ← h2]
  let β' : B' →ₗ[k] B' →ₗ[k] V :=
    β.compl₁₂ (σ : B' →ₗ[k] B) (σ : B' →ₗ[k] B)
  have hβ' : T'.IsPairing i' j' x' β' :=
    ⟨fun b q => by
      show β (σ (b * T'.e i')) (σ q) = β (σ b) (σ q)
      rw [map_mul σ, he, ← mul_assoc, hone, hβ.mul_e],
    fun b a q => by
      show β (σ (b * T'.shift i' a)) (σ q) = β (σ b) (σ (T'.shift j' a * q))
      rw [map_mul σ, map_mul σ, hσi, hσj, hβ.balanced],
    fun b q => by
      show β (σ (T'.block x' * b)) (σ q) = β (σ b) (σ q)
      rw [map_mul σ, hblock', hβ.block_mul]⟩
  let c' : Fin n.toNat → (B' →ₗ[k] V) := fun m => c m ∘ₗ (σ : B' →ₗ[k] B)
  have hcx' : ∀ m b, c' m (T'.block x' * b) = c' m b := fun m b => by
    show c m (σ (T'.block x' * b)) = c m (σ b)
    rw [map_mul σ, hblock', hcx]
  obtain ⟨⟨F, E⟩, ⟨hF, hE, hFE, hFc⟩, huniq⟩ := hc V β' hβ' c' hcx'
  refine ⟨(F ∘ₗ ψ.toLinearMap, fun m => E m ∘ₗ ψ.toLinearMap), ⟨fun p => ?_, fun m b => ?_,
    fun b q => ?_, fun m b => ?_⟩, fun fd hfd => ?_⟩
  · show F (ψ (T.shift j (T.block x) * p * T.e i)) = F (ψ p)
    rw [map_mul ψ, map_mul ψ, hψj, hblock, e, hψi, map_one]
    exact hF (ψ p)
  · show E m (ψ (T.block x * b)) = E m (ψ b)
    rw [map_mul ψ, hblock, hE]
  · show F (ψ _) + ∑ m, E m (ψ _) = β b q
    simp only [map_mul ψ (_ * _) q, map_mul ψ b, hedot]
    rw [map_mul ψ, map_mul ψ, hψi, hψj, hcross, ← hpair b q, ← hσψ, ← hσψ]
    exact hFE (ψ b) (ψ q)
  · show F (ψ (T.shift j b * T.dot i ^ (m : ℕ))) = c m b
    rw [map_mul ψ, map_pow ψ, hdot, hψj, hFc]
    show c m (σ (ψ b)) = c m b
    rw [hσψ, ← hcx, ← mul_assoc, T.block_comm x (σ 1), hx, hcx]
  obtain ⟨f, d⟩ := fd
  obtain ⟨hf, hd, hfd, hfc⟩ := hfd
  have key := huniq (f ∘ₗ (σ : B' →ₗ[k] B), fun m => d m ∘ₗ (σ : B' →ₗ[k] B))
    ⟨fun p => by
      show f (σ (T'.shift j' (T'.block x') * p * T'.e i')) = f (σ p)
      rw [map_mul σ, map_mul σ, hσj, hblock', he, ← mul_assoc, mul_assoc _ (σ p) (σ 1), hone, hf],
    fun m b => by
      show d m (σ (T'.block x' * b)) = d m (σ b)
      rw [map_mul σ, hblock', hd],
    fun b q => by
      show f (σ _) + ∑ m, d m (σ _) = β (σ b) (σ q)
      rw [← hfd (σ b) (σ q), map_mul σ, map_mul σ, ← hcross, hσψ, ← mul_assoc (σ _) (σ 1), hone,
        hσj, hσi]
      refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
      rw [map_mul σ, map_mul σ, ← hedot, hσψ, ← mul_assoc (σ b) (σ 1), hone],
    fun m b => by
      show f (σ (T'.shift j' b * T'.dot i' ^ (m : ℕ))) = c m (σ b)
      rw [hsdot, hfc]⟩
  have hsup : T.shift j (T.block x) * σ 1 = T.shift j (T.block x) := by
    rw [← hblock', ← hσj, hone]
  refine Prod.ext (LinearMap.ext fun p => ?_) (funext fun m => LinearMap.ext fun b => ?_)
  · show f p = F (ψ p)
    rw [← LinearMap.congr_fun (congrArg Prod.fst key) (ψ p)]
    show f p = f (σ (ψ p))
    rw [hσψ, ← hf p, ← hf (σ 1 * p), ← mul_assoc, hsup]
  · show d m b = E m (ψ b)
    rw [← LinearMap.congr_fun (congrFun (congrArg Prod.snd key) m) (ψ b)]
    show d m b = d m (σ (ψ b))
    rw [hσψ, ← hd m b, ← hd m (σ 1 * b), ← mul_assoc, T.block_comm x (σ 1), hx]

end Canon.TwoKacMoody.Tower

end
