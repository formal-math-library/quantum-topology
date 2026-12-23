/-
Existence of the tensor product of two nets.
-/
import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.VonNeumann.Elements

/-!
# The tensor product of two nets

Two isotonic nets have a tensor product: the algebras are the spatial tensor products, and the
map of an embedding is the tensor product of the two maps, homomorphisms or antihomomorphisms
according to the orientation.

## Main results

* `ConformalNet.Net.exists_tensorProduct`: existence.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] elementsAddCommMonoid elementsModule instElementsAddCommMonoid
  instElementsModule instElementsMul instElementsOne instElementsStar instHomCoe instElementsCoe
  instElementsRepCoe

namespace Net

/-- Two nets have a tensor product whose algebras are the spatial tensor products. -/
theorem exists_tensorProduct_alg (A B : Net) :
    ∃ T : Net, (∀ I, T.alg I = tensorAlg (A.alg I) (B.alg I)) ∧ Nonempty (TensorProduct A B T) := by
  have h : ∀ {I J : Interval} (f : Interval.Emb I J),
      ∃ Φ : (tensorAlg (A.alg I) (B.alg I)).Elements →ₗ[ℂ]
          (tensorAlg (A.alg J) (B.alg J)).Elements,
        IsOrientedHom f.IsPreserving Φ ∧ Function.Injective Φ ∧
          (∀ x, Φ (leftFactor (B.alg I).alg x) = leftFactor (B.alg J).alg (A.map f x)) ∧
            ∀ y, Φ (rightFactor (A.alg I).alg y) = rightFactor (A.alg J).alg (B.map f y) :=
    fun f => (A.isOrientedHom f).exists_tensor (B.isOrientedHom f) (A.map_injective f)
      (B.map_injective f)
  choose Φ hΦ hinj hl hr using @h
  let T : Net :=
    { alg := fun I => tensorAlg (A.alg I) (B.alg I)
      map := fun f => Φ f
      map_one := fun f => (hΦ f).map_one
      map_star := fun f => (hΦ f).map_star
      map_mul := fun f => (hΦ f).map_mul
      map_mul_rev := fun f => (hΦ f).map_mul_rev
      map_normal := fun f => (hΦ f).normal
      map_injective := fun f => hinj f
      map_id := fun I z => by
        have hid : IsOrientedHom (Interval.Emb.id I).IsPreserving
            (LinearMap.id : (tensorAlg (A.alg I) (B.alg I)).Elements →ₗ[ℂ] _) :=
          ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => absurd Interval.Emb.isPreserving_id h,
            (NormalStarAlgHom.id _).isNormal⟩
        exact LinearMap.congr_fun ((hΦ (Interval.Emb.id I)).tensor_ext hid
          (fun x => (hl _ x).trans (congrArg _ (A.map_id I x)))
          fun y => (hr _ y).trans (congrArg _ (B.map_id I y))) z
      map_comp := fun {I J K} g f z =>
        LinearMap.congr_fun ((hΦ (g.comp f)).tensor_ext
          ((hΦ g).comp (hΦ f) (Interval.Emb.isPreserving_comp g f))
          (fun x => (hl _ x).trans ((congrArg _ (A.map_comp g f x)).trans
            ((hl g _).symm.trans (congrArg (Φ g) (hl f x).symm))))
          fun y => (hr _ y).trans ((congrArg _ (B.map_comp g f y)).trans
            ((hr g _).symm.trans (congrArg (Φ g) (hr f y).symm)))) z }
  exact ⟨T, fun _ => rfl, ⟨{
    iso := fun I => NormalStarAlgHom.id _
    bijective := fun I => Function.bijective_id
    map_left := fun {I J} f z x hz => (congrArg (Φ f) hz).trans (hl f x)
    map_right := fun {I J} f z y hz => (congrArg (Φ f) hz).trans (hr f y) }⟩⟩

/-- **Two nets have a tensor product.** -/
theorem exists_tensorProduct (A B : Net) : ∃ T, Nonempty (TensorProduct A B T) :=
  (exists_tensorProduct_alg A B).imp fun _ h => h.2

end Net

end ConformalNet
