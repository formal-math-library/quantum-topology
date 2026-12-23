/-
Oriented homomorphisms out of a tensor product of nets.
-/
import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.ConformalNet.TensorDefect

/-!
# Maps out of a tensor product of nets

A homomorphism or antihomomorphism of the algebra of a tensor product of nets is fixed by the
elements of the two factors, and so is the von Neumann algebra in which it takes its values. A
pair of extensions to doubles, one for each factor, is one for the tensor product.

## Main results

* `ConformalNet.Net.TensorProduct.apply_mem`, `commute`: they determine where its values lie.
* `ConformalNet.Net.TensorProduct.extendsToDouble`: extensions to doubles, from the factors.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- A normal representation, as an oriented homomorphism into all operators. -/
def toAllOperators {N : VonNeumannAlgCat.{0}} {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (f : N.Elements →ₗ[ℂ] (G →L[ℂ] G)) :
    N.Elements →ₗ[ℂ] VonNeumannAlgCat.Elements { space := G, alg := allOperators G } where
  toFun x := ⟨f x, mem_allOperators _⟩
  map_add' x y := Subtype.ext (map_add f x y)
  map_smul' c x := Subtype.ext (map_smul f c x)

namespace Net.TensorProduct

variable {P Q T : Net} (τ : TensorProduct P Q T) {I : Interval} {M : VonNeumannAlgCat.{0}}

include τ

/-- A von Neumann algebra that holds the images of the two factors holds all images. -/
theorem apply_mem {p : Prop} {φ : (T.alg I).Elements →ₗ[ℂ] M.Elements} (hφ : IsOrientedHom p φ)
    (R : VonNeumannAlgebra M.space)
    (hl : ∀ z x, τ.iso I z = leftFactor _ x → (φ z).1 ∈ R)
    (hr : ∀ z y, τ.iso I z = rightFactor _ y → (φ z).1 ∈ R) (z : (T.alg I).Elements) :
    (φ z).1 ∈ R := by
  have key : ∀ {J : Interval} {φ : (T.alg J).Elements →ₗ[ℂ] M.Elements}, IsOrientedHom True φ →
      (∀ z x, τ.iso J z = leftFactor _ x → (φ z).1 ∈ R) →
      (∀ z y, τ.iso J z = rightFactor _ y → (φ z).1 ∈ R) → ∀ z, (φ z).1 ∈ R := by
    intro J φ hφ hl hr z
    obtain ⟨σ, hσ, hσ'⟩ := (τ.iso J).exists_inverse (τ.bijective J)
    have hi : ∀ w, τ.iso J (σ w) = w := fun w => congrArg (fun f => f w) hσ'
    let f := (hφ.toNormalStarAlgHom True.intro).comp σ
    have h := IsNormalMap.apply_mem_of_generators
      (M := spatialTensor (P.alg J).alg (Q.alg J).alg)
      (S := tensorGenerators (P.alg J).alg (Q.alg J).alg) le_rfl f.rep f.isNormal R (by
        rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨leftFactor _ ⟨x, hx⟩, rfl, hl _ _ (hi _)⟩
        · exact ⟨rightFactor _ ⟨y, hy⟩, rfl, hr _ _ (hi _)⟩) (τ.iso J z)
    rw [← show σ (τ.iso J z) = z from congrArg (fun f => f z) hσ]
    exact h
  by_cases hp : p
  · exact key (φ := φ) ⟨hφ.map_one, hφ.map_star, fun _ => hφ.map_mul hp,
      fun h => absurd True.intro h, hφ.normal⟩ hl hr z
  -- otherwise compose with a reversal
  let a : Interval.Emb I I.reverse := Interval.Emb.reflect 0
    (by simp [Interval.reverse]) (by simp [Interval.reverse])
  let b : Interval.Emb I.reverse I := Interval.Emb.reflect 0
    (by simp [Interval.reverse]) (by simp [Interval.reverse])
  have hb : ¬ b.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
  have hψ : IsOrientedHom True (φ ∘ₗ T.map b) :=
    hφ.comp (T.isOrientedHom b) (iff_of_true True.intro (iff_of_false hp hb))
  have hz : T.map b (T.map a z) = z := by
    rw [← T.map_comp, show b.comp a = Interval.Emb.id I from Interval.Emb.ext
      (funext fun t => Subtype.ext (sub_sub_cancel (0 : ℝ) (t : ℝ))), T.map_id]
  rw [← hz]
  exact key hψ (fun w x hw => hl _ _ (τ.map_left b w x hw))
    (fun w y hw => hr _ _ (τ.map_right b w y hw)) _

/-- A set closed under adjoints that commutes with the images of the two factors commutes with
all images. -/
theorem commute {p : Prop} {φ : (T.alg I).Elements →ₗ[ℂ] M.Elements} (hφ : IsOrientedHom p φ)
    {S : Set (M.space →L[ℂ] M.space)} (hS : ∀ s ∈ S, star s ∈ S)
    (hl : ∀ z x, τ.iso I z = leftFactor _ x → ∀ s ∈ S, Commute s (φ z).1)
    (hr : ∀ z y, τ.iso I z = rightFactor _ y → ∀ s ∈ S, Commute s (φ z).1)
    (z : (T.alg I).Elements) : ∀ s ∈ S, Commute s (φ z).1 :=
  (mem_ofCommutant_of_star_mem hS).1 <| τ.apply_mem hφ (ofCommutant S)
    (fun w x hw => (mem_ofCommutant_of_star_mem hS).2 fun s hs => (hl w x hw s hs).eq)
    (fun w y hw => (mem_ofCommutant_of_star_mem hS).2 fun s hs => (hr w y hw s hs).eq) z

/-- Two extensions to a double, one for each factor, extend the tensor product. -/
theorem extendsToDouble {K D : Interval} {w : (T.alg K).Elements →ₗ[ℂ] M.Elements}
    (hw : IsOrientedHom True w) (σ ρ : Interval.Emb K D) (hσ : σ.IsPreserving)
    (hρ : ¬ ρ.IsPreserving) (S : StandardForm M.alg)
    (Φ : (spatialTensor (P.alg D).alg (Q.alg D).alg).toStarSubalgebra →⋆ₐ[ℂ]
      (S.space →L[ℂ] S.space))
    (hΦ : IsNormalMap fun z => Φ z)
    (hl : ∀ z x, τ.iso K z = leftFactor _ x → Φ (leftFactor _ (P.map σ x)) = S.rep (w z) ∧
      Φ (leftFactor _ (P.map ρ x)) = (S.right (w z)).unop)
    (hr : ∀ z y, τ.iso K z = rightFactor _ y → Φ (rightFactor _ (Q.map σ y)) = S.rep (w z) ∧
      Φ (rightFactor _ (Q.map ρ y)) = (S.right (w z)).unop) :
    T.ExtendsToDouble M w σ ρ := by
  let Ψ := Φ.comp (τ.iso D).toStarAlgHom
  have hΨ : IsNormalMap fun z => Ψ z := hΦ.comp (τ.iso D)
  let A' : VonNeumannAlgCat.{0} := { space := S.space, alg := allOperators S.space }
  let right : M.Elements →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ S.right.toAlgHom.toLinearMap
  have oΨ : IsOrientedHom True (M := T.alg D) (N := A') (toAllOperators Ψ.toAlgHom.toLinearMap) :=
    ⟨Subtype.ext (_root_.map_one Ψ), fun x => Subtype.ext (StarHomClass.map_star Ψ x),
      fun _ x y => Subtype.ext (_root_.map_mul Ψ x y), fun h => absurd True.intro h, hΨ⟩
  have oS : IsOrientedHom True (M := M) (N := A') (toAllOperators S.rep.toAlgHom.toLinearMap) :=
    ⟨Subtype.ext (_root_.map_one S.rep), fun x => Subtype.ext (StarHomClass.map_star S.rep x),
      fun _ x y => Subtype.ext (_root_.map_mul S.rep x y), fun h => absurd True.intro h,
      S.rep_normal⟩
  have oR : IsOrientedHom False (M := M) (N := A') (toAllOperators right) :=
    ⟨Subtype.ext (congrArg MulOpposite.unop (_root_.map_one S.right)),
      fun x => Subtype.ext ((congrArg MulOpposite.unop (StarHomClass.map_star S.right x)).trans
        (MulOpposite.unop_star _)),
      False.elim,
      fun _ x y => Subtype.ext ((congrArg MulOpposite.unop (_root_.map_mul S.right x y)).trans
        (MulOpposite.unop_mul _ _)),
      S.right_normal⟩
  have e₁ := τ.hom_ext (oΨ.comp (T.isOrientedHom σ) (r := True) (by simp [hσ]))
    (oS.comp hw (by simp))
    (fun z x hz => Subtype.ext (show Φ (τ.iso D (T.map σ z)) = S.rep (w z) by
      rw [τ.map_left σ z x hz]; exact (hl z x hz).1))
    (fun z y hz => Subtype.ext (show Φ (τ.iso D (T.map σ z)) = S.rep (w z) by
      rw [τ.map_right σ z y hz]; exact (hr z y hz).1))
  have e₂ := τ.hom_ext (oΨ.comp (T.isOrientedHom ρ) (r := False) (by simp [hρ]))
    (oR.comp hw (by simp))
    (fun z x hz => Subtype.ext (show Φ (τ.iso D (T.map ρ z)) = (S.right (w z)).unop by
      rw [τ.map_left ρ z x hz]; exact (hl z x hz).2))
    (fun z y hz => Subtype.ext (show Φ (τ.iso D (T.map ρ z)) = (S.right (w z)).unop by
      rw [τ.map_right ρ z y hz]; exact (hr z y hz).2))
  exact ⟨S, Ψ, hΨ, fun z => congrArg Subtype.val (LinearMap.congr_fun e₁ z),
    fun z => congrArg Subtype.val (LinearMap.congr_fun e₂ z)⟩

end Net.TensorProduct

end ConformalNet
