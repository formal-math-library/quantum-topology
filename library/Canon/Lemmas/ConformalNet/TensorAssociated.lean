/-
Associativity of the tensor product of nets.
-/
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc

/-!
# Associated tensor products of three nets

A tensor product of `A ⊗ B` with `C` is, with the same algebras, a tensor product of `A` with
`B ⊗ C`, and the two agree on each of the three factors.

## Main results

* `ConformalNet.Net.TensorProduct.exists_isAssociated`: existence of the reassociated product.
-/

open VonNeumannAlgebra TomitaTakesaki

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net.TensorProduct

variable {A B C T U P : Net}

/-- **A tensor product of three nets can be reassociated.** -/
theorem exists_isAssociated (τ : Net.TensorProduct A B T) (σ : Net.TensorProduct B C U)
    (π : Net.TensorProduct T C P) :
    ∃ π' : Net.TensorProduct A U P, τ.IsAssociated σ π π' := by
  have h : ∀ I, ∃ e : NormalStarAlgHom (P.alg I).alg (spatialTensor (A.alg I).alg (U.alg I).alg),
      Function.Bijective e.toStarAlgHom ∧
      (∀ x a p, τ.iso I a = leftFactor _ x → π.iso I p = leftFactor _ a →
        e p = leftFactor _ x) ∧
      (∀ y a p b, τ.iso I a = rightFactor _ y → π.iso I p = leftFactor _ a →
        σ.iso I b = leftFactor _ y → e p = rightFactor _ b) ∧
      ∀ z p b, π.iso I p = rightFactor _ z → σ.iso I b = rightFactor _ z →
        e p = rightFactor _ b :=
    fun I => exists_reassociate (τ.iso I) (τ.bijective I) (σ.iso I) (σ.bijective I) (π.iso I)
      (π.bijective I)
  choose e he hl hm hr using h
  refine ⟨
    { iso := e
      bijective := he
      map_left := fun {I J} f p x hp => ?_
      map_right := fun {I J} f p b hp => ?_ }, fun I => ⟨hl I, hm I, hr I⟩⟩
  · obtain ⟨a, ha⟩ := (τ.bijective I).2 (leftFactor _ x)
    obtain ⟨q, hq⟩ := (π.bijective I).2 (leftFactor _ a)
    obtain rfl : p = q := (he I).1 (hp.trans (hl I x a q ha hq).symm)
    exact hl J _ _ _ (τ.map_left f a x ha) (π.map_left f p a hq)
  · obtain ⟨ei, hei, hei'⟩ := (e I).exists_inverse (he I)
    obtain rfl : p = ei (rightFactor _ b) :=
      (congrArg (fun g => g p) hei).symm.trans (congrArg ei hp)
    let ρ : NormalStarAlgHom (U.alg I).alg (P.alg I).alg :=
      ei.comp (rightFactorHom (A.alg I).alg (U.alg I).alg)
    let θ : NormalStarAlgHom (U.alg J).alg (spatialTensor (A.alg J).alg (U.alg J).alg) :=
      rightFactorHom (A.alg J).alg (U.alg J).alg
    have hρ : ∀ u, e I (ρ u) = rightFactor _ u := fun u =>
      congrArg (fun g => g (rightFactor _ u)) hei'
    have hiff : f.IsPreserving ↔ (True ↔ f.IsPreserving) :=
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
    have hiff' : f.IsPreserving ↔ (f.IsPreserving ↔ True) :=
      ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
    have h₁ := (IsOrientedHom.of_hom (M := P.alg J) (N := tensorAlg (A.alg J) (U.alg J))
      (e J)).comp ((P.isOrientedHom f).comp
        (IsOrientedHom.of_hom (M := U.alg I) (N := P.alg I) ρ) hiff') hiff
    have h₂ := (IsOrientedHom.of_hom (M := U.alg J) (N := tensorAlg (A.alg J) (U.alg J)) θ).comp
      (U.isOrientedHom f) hiff
    refine LinearMap.congr_fun (σ.hom_ext h₁ h₂ (fun u y hu => ?_) fun u z hu => ?_) b
    · obtain ⟨a, ha⟩ := (τ.bijective I).2 (rightFactor _ y)
      obtain ⟨q, hq⟩ := (π.bijective I).2 (leftFactor _ a)
      have hq' : ρ u = q := (he I).1 ((hρ u).trans (hm I y a q u ha hq hu).symm)
      show e J (P.map f (ρ u)) = rightFactor _ (U.map f u)
      rw [hq']
      exact hm J _ _ _ _ (τ.map_right f a y ha) (π.map_left f q a hq) (σ.map_left f u y hu)
    · obtain ⟨q, hq⟩ := (π.bijective I).2 (rightFactor _ z)
      have hq' : ρ u = q := (he I).1 ((hρ u).trans (hr I z q u hq hu).symm)
      show e J (P.map f (ρ u)) = rightFactor _ (U.map f u)
      rw [hq']
      exact hr J _ _ _ (π.map_right f q z hq) (σ.map_right f u z hu)

end Net.TensorProduct

end ConformalNet
