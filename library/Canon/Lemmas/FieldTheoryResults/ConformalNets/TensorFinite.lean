/-
Finite conformal nets are closed under tensor products.
-/
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite.Corners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite.Irreducible
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.Lemmas.ConformalNet.TensorFactors

/-!
# Tensor products of finite conformal nets

The tensor product of two nets distributes over the summands of central families. So a tensor
product of finite conformal nets is finite as soon as tensor products of irreducible ones keep
the μ-index finite.

## Main results

* `FieldTheoryResults.ConformalNets.isDirectSum_of_tensorProduct`: distributivity.
* `FieldTheoryResults.ConformalNets.isFinite_of_tensorProduct`: finiteness.
* `FieldTheoryResults.ConformalNets.exists_finiteNet_tensorProduct`: the tensor product of two finite
  conformal nets as a finite conformal net.
-/

open VonNeumannAlgebra ConformalNet TopologicalSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B T : Net}

/-- A conformal tensor product of two conformal nets whose algebras are the spatial tensor
products. -/
theorem exists_tensorProduct_isConformal (hA : A.IsConformal) (hB : B.IsConformal) :
    ∃ U : Net, Nonempty (Net.TensorProduct A B U) ∧ U.IsConformal := by
  obtain ⟨U, hU, ⟨τ⟩⟩ := Net.exists_tensorProduct_alg A B
  refine ⟨U, ⟨τ⟩, τ.isConformal hA hB fun I => ?_⟩
  have := hA.separable I
  have := hB.separable I
  have h : ∀ R : VonNeumannAlgCat.{0}, R = tensorAlg (A.alg I) (B.alg I) →
      SeparableSpace R.space := by
    rintro _ rfl
    exact HilbertTensor.separableSpace
  exact h _ (hU I)

/-- The projections onto a summand commute with the maps of the nets. -/
theorem summand_map_summandHom (P : Net.CentralFamily A) {I J : Interval} (f : Interval.Emb I J)
    (a : (A.alg I).Elements) : P.summand.map f (homLinear (summandHom P I) a) =
      homLinear (summandHom P J) (A.map f a) :=
  P.summand_map_projection f a

section Projection

variable (τ : Net.TensorProduct A B T) {P : Net.CentralFamily A} {Q : Net.CentralFamily B}
  {U : Net} (σ : Net.TensorProduct P.summand Q.summand U) {I J : Interval}

/-- A map from a tensor product to a tensor product of two summands, at one interval, that is the
projection onto the summand on each of the two factors. -/
def IsTensorProjection (π : (T.alg I).Elements →ₗ[ℂ] (U.alg I).Elements) : Prop :=
  (∀ z a, τ.IsLeft z a → σ.IsLeft (π z) (homLinear (summandHom P I) a)) ∧
    ∀ z b, τ.IsRight z b → σ.IsRight (π z) (homLinear (summandHom Q I) b)

/-- A map from a tensor product to a tensor product of two summands, at one interval, that is read
as a given homomorphism of spatial tensor products. -/
def IsReadAs (π : (T.alg I).Elements →ₗ[ℂ] (U.alg I).Elements)
    (Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
      (spatialTensor (P.summandAlg I).alg (Q.summandAlg I).alg)) : Prop :=
  ∀ z, σ.iso I (π z) = Φ (τ.iso I z)

variable (P Q I) in
/-- A homomorphism of spatial tensor products that the inclusion of the tensor product of the two
ranges intertwines. -/
def IsCornerHom (Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
    (spatialTensor (P.summandAlg I).alg (Q.summandAlg I).alg)) : Prop :=
  ∀ w, cornerIncl P Q I ∘L (Φ w).1 = w.1 ∘L cornerIncl P Q I

variable {τ σ}

/-- Homomorphisms that are the projections on the two factors commute with the maps of the nets. -/
theorem IsTensorProjection.natural {π : NormalStarAlgHom (T.alg I).alg (U.alg I).alg}
    {ρ : NormalStarAlgHom (T.alg J).alg (U.alg J).alg} (h : IsTensorProjection τ σ (homLinear π))
    (h' : IsTensorProjection τ σ (homLinear ρ)) (f : Interval.Emb I J) :
    homLinear ρ ∘ₗ T.map f = U.map f ∘ₗ homLinear π := by
  have hiff : f.IsPreserving ↔ (True ↔ f.IsPreserving) := (true_iff _).symm ▸ Iff.rfl
  have hiff' : f.IsPreserving ↔ (f.IsPreserving ↔ True) := (iff_true _).symm ▸ Iff.rfl
  refine τ.ext_factors ((isOrientedHom_homLinear ρ).comp (T.isOrientedHom f) hiff)
    ((U.isOrientedHom f).comp (isOrientedHom_homLinear π) hiff') (fun z a hz => ?_) fun z b hz => ?_
  · refine (h'.1 _ _ (hz.map f)).unique ?_
    rw [← summand_map_summandHom P f a]
    exact (h.1 z a hz).map f
  · refine (h'.2 _ _ (hz.map f)).unique ?_
    rw [← summand_map_summandHom Q f b]
    exact (h.2 z b hz).map f

variable (τ σ)

/-- At every interval a tensor product projects onto a tensor product of two summands. -/
theorem exists_isTensorProjection (I : Interval) :
    ∃ (π : NormalStarAlgHom (T.alg I).alg (U.alg I).alg)
      (Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
        (spatialTensor (P.summandAlg I).alg (Q.summandAlg I).alg)),
      IsTensorProjection τ σ (homLinear π) ∧ IsReadAs τ σ (homLinear π) Φ ∧
        IsCornerHom P Q I Φ := by
  obtain ⟨Φ, hl, hr, hW⟩ := exists_cornerHom P Q I
  obtain ⟨ι, -, hι⟩ := (σ.iso I).exists_inverse (σ.bijective I)
  have h : ∀ z, σ.iso I (ι (Φ (τ.iso I z))) = Φ (τ.iso I z) := fun z =>
    congrArg (fun f : NormalStarAlgHom (spatialTensor (P.summand.alg I).alg (Q.summand.alg I).alg)
      (spatialTensor (P.summand.alg I).alg (Q.summand.alg I).alg) => f (Φ (τ.iso I z))) hι
  exact ⟨ι.comp (Φ.comp (τ.iso I)), Φ,
    ⟨fun z a hz => (h z).trans ((congrArg Φ hz).trans (hl a)),
      fun z b hz => (h z).trans ((congrArg Φ hz).trans (hr b))⟩, h, hW⟩

/-- A tensor product projects naturally onto a tensor product of two summands, the projection
being intertwined by the inclusion of the tensor product of the two ranges. -/
theorem exists_tensorProjection :
    ∃ (π : ∀ I, NormalStarAlgHom (T.alg I).alg (U.alg I).alg)
      (Φ : ∀ I, NormalStarAlgHom (spatialTensor (A.alg I).alg (B.alg I).alg)
        (spatialTensor (P.summandAlg I).alg (Q.summandAlg I).alg)),
      (∀ {I J : Interval} (f : Interval.Emb I J),
        homLinear (π J) ∘ₗ T.map f = U.map f ∘ₗ homLinear (π I)) ∧
        ∀ I, IsReadAs τ σ (homLinear (π I)) (Φ I) ∧ IsCornerHom P Q I (Φ I) := by
  choose π Φ h h' using exists_isTensorProjection τ σ
  exact ⟨π, Φ, fun f => (h _).natural (h _) f, h'⟩

end Projection

/-- A family of maps is jointly bijective if bijections carry it to such a family. -/
theorem bijective_of_comm {κ X W : Type*} {Y V : κ → Type*} {t : X → W}
    (ht : Function.Bijective t) {s : ∀ k, Y k → V k} (hs : ∀ k, Function.Bijective (s k))
    {p : ∀ k, X → Y k} {q : ∀ k, W → V k} (h : ∀ k x, s k (p k x) = q k (t x))
    (hq : Function.Bijective fun w k => q k w) : Function.Bijective fun x k => p k x := by
  have e : (Pi.map s ∘ fun x k => p k x) = (fun w k => q k w) ∘ t :=
    funext fun x => funext fun k => h k x
  exact ((Function.Bijective.piMap hs).of_comp_iff' _).1 (e ▸ hq.comp ht)

/-- Natural normal homomorphisms that are jointly bijective make a direct sum. -/
theorem isDirectSum_of_homLinear {C : Net} {n : ℕ} {U : Fin n → Net}
    (π : ∀ i I, NormalStarAlgHom (C.alg I).alg ((U i).alg I).alg)
    (hπ : ∀ i {I J : Interval} (f : Interval.Emb I J),
      homLinear (π i J) ∘ₗ C.map f = (U i).map f ∘ₗ homLinear (π i I))
    (hb : ∀ I, Function.Bijective fun x i => homLinear (π i I) x) : C.IsDirectSum U :=
  ⟨fun i I => (π i I).toStarAlgHom, fun i _ _ f x => LinearMap.congr_fun (hπ i f) x, hb⟩

/-- **Tensor products distribute over central families of sum one.** -/
theorem isDirectSum_of_tensorProduct {m n : ℕ} (τ : Net.TensorProduct A B T)
    (P : Fin m → Net.CentralFamily A) (Q : Fin n → Net.CentralFamily B)
    (hP : ∀ i i', i ≠ i' → ∀ I, (P i).proj I * (P i').proj I = 0)
    (hP₁ : ∀ I, ∑ i, (P i).proj I = 1)
    (hQ : ∀ j j', j ≠ j' → ∀ I, (Q j).proj I * (Q j').proj I = 0)
    (hQ₁ : ∀ I, ∑ j, (Q j).proj I = 1) (U : Fin m × Fin n → Net)
    (σ : ∀ k, Net.TensorProduct (P k.1).summand (Q k.2).summand (U k)) :
    T.IsDirectSum fun l : Fin (m * n) => U (finProdFinEquiv.symm l) := by
  choose π Φ hπ hΦ using fun k => exists_tensorProjection τ (σ k)
  refine isDirectSum_of_homLinear (fun l => π (finProdFinEquiv.symm l)) (fun l {_ _} f => hπ _ f)
    fun I => ?_
  have h : Function.Bijective fun x k => homLinear (π k I) x :=
    bijective_of_comm (τ.bijective I) (fun k => (σ k).bijective I) (fun k => (hΦ k I).1)
      (bijective_cornerHoms I P Q (fun i i' h => hP i i' h I) (hP₁ I) (fun j j' h => hQ j j' h I)
        (hQ₁ I) (fun k => Φ k I) fun k => (hΦ k I).2)
  exact (Equiv.piCongrLeft (fun k => ((U k).alg I).Elements)
    finProdFinEquiv.symm).symm.bijective.comp h

/-- **A tensor product of finite conformal nets is finite**, if tensor products of irreducible
ones keep the μ-index finite. -/
theorem isFinite_of_tensorProduct
    (hμ : ∀ {A B T : Net}, Net.TensorProduct A B T → A.IsConformal → B.IsConformal →
      A.IsIrreducible → B.IsIrreducible → A.muIndex ≠ ⊤ → B.muIndex ≠ ⊤ → T.muIndex ≠ ⊤)
    (τ : Net.TensorProduct A B T) (hA : A.IsConformal) (hA' : A.IsFinite) (hB : B.IsConformal)
    (hB' : B.IsFinite) : T.IsFinite := by
  obtain ⟨m, P, hPi, hP, hP₁⟩ := hA'.exists_centralFamily
  obtain ⟨n, Q, hQi, hQ, hQ₁⟩ := hB'.exists_centralFamily
  choose U hU hUc using fun k : Fin m × Fin n => exists_tensorProduct_isConformal
    ((P k.1).isConformal_summand hA) ((Q k.2).isConformal_summand hB)
  refine ⟨m * n, fun l => U (finProdFinEquiv.symm l), fun l => ?_,
    isDirectSum_of_tensorProduct τ P Q hP hP₁ hQ hQ₁ U fun k => (hU k).some⟩
  set k := finProdFinEquiv.symm l
  exact ⟨hUc k, isIrreducible_of_tensorProduct (hU k).some (hPi k.1).2 (hQi k.2).2,
    hμ (hU k).some ((P k.1).isConformal_summand hA) ((Q k.2).isConformal_summand hB)
      (hPi k.1).2 (hQi k.2).2 (hPi k.1).1 (hQi k.2).1⟩

/-- The tensor product of two finite conformal nets as a finite conformal net. -/
theorem exists_finiteNet_tensorProduct
    (hμ : ∀ {A B T : Net}, Net.TensorProduct A B T → A.IsConformal → B.IsConformal →
      A.IsIrreducible → B.IsIrreducible → A.muIndex ≠ ⊤ → B.muIndex ≠ ⊤ → T.muIndex ≠ ⊤)
    (a b : FiniteNet) : ∃ c : FiniteNet, Nonempty (Net.TensorProduct a.net b.net c.net) := by
  obtain ⟨U, ⟨τ⟩, hU⟩ := exists_tensorProduct_isConformal a.isConformal b.isConformal
  exact ⟨⟨U, hU, isFinite_of_tensorProduct hμ τ a.isConformal a.isFinite b.isConformal b.isFinite⟩,
    ⟨τ⟩⟩

end FieldTheoryResults.ConformalNets

end
