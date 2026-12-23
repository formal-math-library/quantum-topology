/-
The Euler characteristic weight of classes of bordisms, of opposite surfaces and of gluings.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.GlueAlong

/-!
# The Euler weight of classes of bordisms

The weight `exp (κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N)))` of a bordism `W` from `M` to `N` in
the Euler characteristic theory is a function of its class.  It is multiplicative for composites
and disjoint unions, it is `1` on the classes of diffeomorphisms, and it does not see the
orientation.  For `ℓ = 1 / 2` the bent cylinders have weight `1`, so the weight of a gluing of two
surfaces along a part of their boundaries is the product of their weights.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m} {κ ℓ : ℂ}

/-- The weight of a class of bordisms in the Euler characteristic theory with parameters `κ` and
`ℓ`: the weight of any bordism of the class. -/
def Hom.eulerWeight (κ ℓ : ℂ) (f : Hom M N) : ℂ :=
  Quotient.lift (fun W : BordismB M N => BordismB.eulerWeight κ ℓ W)
    (fun _ _ h => eulerWeight_eq_of_equiv h) f

namespace Hom

/-- The weight of the class of a bordism `W` is the weight of `W`. -/
@[simp]
theorem eulerWeight_mk (W : BordismB M N) :
    (Hom.mk W).eulerWeight κ ℓ = BordismB.eulerWeight κ ℓ W :=
  rfl

/-- The weight of a composite is the product of the weights. -/
theorem eulerWeight_comp (f : Hom M N) (g : Hom N P) :
    (f.comp g).eulerWeight κ ℓ = f.eulerWeight κ ℓ * g.eulerWeight κ ℓ := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  rw [Hom.mk_comp_mk, eulerWeight_mk, eulerWeight_mk, eulerWeight_mk,
    (isGluing_glue W₁ W₂).eulerWeight_eq]

/-- The weight of a composite in the bordism category is the product of the weights. -/
theorem eulerWeight_categoryComp (f : M ⟶ N) (g : N ⟶ P) :
    Hom.eulerWeight κ ℓ (f ≫ g) = Hom.eulerWeight κ ℓ f * Hom.eulerWeight κ ℓ g :=
  eulerWeight_comp f g

/-- The weight of a disjoint union is the product of the weights. -/
theorem eulerWeight_tensor (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).eulerWeight κ ℓ = f.eulerWeight κ ℓ * g.eulerWeight κ ℓ := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  rw [Hom.mk_tensor_mk, eulerWeight_mk, eulerWeight_mk, eulerWeight_mk, eulerWeight_sum]

/-- The class of a diffeomorphism has weight `1`. -/
theorem eulerWeight_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.ofDiffeo f hf).eulerWeight κ ℓ = 1 :=
  BordismB.eulerWeight_ofDiffeo f hf

/-- The identity has weight `1`. -/
theorem eulerWeight_id (M : ClosedOrientedManifold m) :
    Hom.eulerWeight κ ℓ (𝟙 M : M ⟶ M) = 1 :=
  BordismB.eulerWeight_cylinder M

/-- A class of surfaces and the class with the opposite orientation have the same weight. -/
theorem eulerWeight_opposite (s : Hom (empty m) N) :
    s.opposite.eulerWeight κ ℓ = s.eulerWeight κ ℓ := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  rfl

/-- For real parameters the weight is a real number. -/
theorem conj_eulerWeight (κ ℓ : ℝ) (f : Hom M N) :
    (starRingEnd ℂ) (f.eulerWeight κ ℓ) = f.eulerWeight κ ℓ := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  simp only [eulerWeight_mk, BordismB.eulerWeight, ← Complex.exp_conj, map_mul, map_sub,
    Complex.conj_ofReal, map_intCast, map_one]

/-- For a real parameter `κ` and `ℓ = 1 / 2` the weight is a real number. -/
theorem conj_eulerWeight_half (κ : ℝ) (f : Hom M N) :
    (starRingEnd ℂ) (f.eulerWeight κ (1 / 2)) = f.eulerWeight κ (1 / 2) := by
  have h := conj_eulerWeight κ (1 / 2) f
  rwa [show (((1 / 2 : ℝ) : ℝ) : ℂ) = 1 / 2 by push_cast; rfl] at h

end Hom

/-- Two surfaces that are diffeomorphic, with diffeomorphic boundaries, have the same weight. -/
theorem eulerWeight_eq_of_diffeomorph (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (S₁ : BordismB (empty m) M) (S₂ : BordismB (empty m) N)
    (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S₂.carrier) :
    eulerWeight κ ℓ S₁ = eulerWeight κ ℓ S₂ := by
  simp only [eulerWeight, eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph,
    ClosedOrientedManifold.eulerCharacteristic_eq_of_diffeomorph f]

/-- For `ℓ = 1 / 2` the cylinder with both ends incoming has weight `1`. -/
theorem eulerWeight_bendOut_cylinder (M : ClosedOrientedManifold m) :
    eulerWeight κ (1 / 2) (cylinder M).bendOut = 1 := by
  have h : eulerCharacteristic (cylinder M).bendOut.carrier = eulerCharacteristic M.carrier :=
    eulerCharacteristic_cylinder M
  have h' : eulerCharacteristic M.reverse.carrier = eulerCharacteristic M.carrier := rfl
  simp only [eulerWeight, h, ClosedOrientedManifold.eulerCharacteristic_sum, h',
    ClosedOrientedManifold.eulerCharacteristic_empty]
  refine Complex.exp_eq_one_iff.2 ⟨0, ?_⟩
  push_cast
  ring

/-- For `ℓ = 1 / 2` the cylinder with both ends outgoing has weight `1`. -/
theorem eulerWeight_bendIn_cylinder (M : ClosedOrientedManifold m) :
    eulerWeight κ (1 / 2) (cylinder M).bendIn = 1 := by
  have h : eulerCharacteristic (cylinder M).bendIn.carrier = eulerCharacteristic M.carrier :=
    eulerCharacteristic_cylinder M
  have h' : eulerCharacteristic M.reverse.carrier = eulerCharacteristic M.carrier := rfl
  simp only [eulerWeight, h, ClosedOrientedManifold.eulerCharacteristic_sum, h',
    ClosedOrientedManifold.eulerCharacteristic_empty]
  refine Complex.exp_eq_one_iff.2 ⟨0, ?_⟩
  push_cast
  ring

/-- For `ℓ = 1 / 2` the weight of the gluing of two classes of surfaces along a part of their
boundaries is the product of their weights. -/
theorem Hom.eulerWeight_glueAlong {M₁ M₂ M₃ : ClosedOrientedManifold m}
    (s₁ : Hom (empty m) (M₁.sum M₃)) (s₂ : Hom (empty m) (M₂.sum M₃.reverse)) :
    (s₁.glueAlong s₂).eulerWeight κ (1 / 2) =
      s₁.eulerWeight κ (1 / 2) * s₂.eulerWeight κ (1 / 2) := by
  have hb : Hom.eulerWeight κ (1 / 2) (Hom.mk (cylinder M₃).bendOut) = 1 :=
    eulerWeight_bendOut_cylinder M₃
  simp only [Hom.glueAlong, Hom.eulerWeight_categoryComp, whiskerLeft_eq, tensorHom_eq,
    Hom.eulerWeight_tensor, Hom.eulerWeight_id, associator_eq, leftUnitor_eq, rightUnitor_eq,
    braiding_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, Hom.eulerWeight_ofDiffeo, hb, one_mul,
    mul_one]

end BordismB
