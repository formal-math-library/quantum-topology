/-
First consequences of the axioms of a unitary topological quantum field theory in two dimensions.
-/
import Canon.Bordism.OfDiffeo
import Canon.Bordism.UnitarySurfaceTheory
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Consequences of the axioms of a unitary surface theory

Let `T` be a unitary topological quantum field theory in two dimensions in the form of Durhuus
and Jonsson (`BordismB.UnitarySurfaceTheory`).

## Main results

* `U_refl`, `U_symm_apply`: the map of the identity is the identity, and the map of the inverse
  diffeomorphism is the inverse map.
* `star_add`, `star_smul`, `inner_star_star`, `star_U`: the map `y ↦ y*` is conjugate-linear and
  anti-unitary, and it commutes with the maps of diffeomorphisms.
* `U_Z_comp_ofDiffeo`: naturality for classes of surfaces.
* `U_eq_of_ofDiffeo_eq`: the map `U f` depends only on the class of the diffeomorphism `f` in
  the bordism category, hence only on its isotopy class.
* `U_eq_of_connected`: all orientation-preserving diffeomorphisms from a circle to a closed
  one-manifold have the same map.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct ComplexConjugate

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- Equal diffeomorphisms have equal maps. -/
theorem U_congr {M N : ClosedOrientedManifold 1} {f g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    (hf : M.orientation.Preserves N.orientation f) (hg : M.orientation.Preserves N.orientation g)
    (h : f = g) (x : T.H M) : T.U f hf x = T.U g hg x := by
  subst h
  rfl

/-- The map of the identity diffeomorphism is the identity. -/
theorem U_refl (M : ClosedOrientedManifold 1) (x : T.H M) :
    T.U (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M) x = x := by
  have h := T.U_trans (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M)
    (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M) x
  rw [T.U_congr _ (preserves_refl M) (Diffeomorph.refl_trans _)] at h
  exact ((T.U _ (preserves_refl M)).injective h).symm

/-- The map of the inverse diffeomorphism undoes the map of a diffeomorphism. -/
theorem U_symm_apply {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : T.H M) :
    T.U f.symm (preserves_symm f hf) (T.U f hf x) = x := by
  rw [← T.U_trans, T.U_congr _ (preserves_refl M) (Diffeomorph.self_trans_symm f), T.U_refl]

/-- The map of a diffeomorphism undoes the map of its inverse. -/
theorem U_apply_symm {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (y : T.H N) :
    T.U f hf (T.U f.symm (preserves_symm f hf) y) = y := by
  rw [← T.U_trans, T.U_congr _ (preserves_refl N) (Diffeomorph.symm_trans_self f), T.U_refl]

/-- The map `y ↦ y*` is additive. -/
theorem star_add (M : ClosedOrientedManifold 1) (x y : T.H M) :
    T.star M (x + y) = T.star M x + T.star M y := by
  refine eq_of_sub_eq_zero (T.pairing_right_injective M _ fun z => ?_)
  simp only [map_sub, map_add, T.pairing_star, inner_add_left]
  ring

/-- The map `y ↦ y*` is conjugate-linear. -/
theorem star_smul (M : ClosedOrientedManifold 1) (c : ℂ) (x : T.H M) :
    T.star M (c • x) = conj c • T.star M x := by
  refine eq_of_sub_eq_zero (T.pairing_right_injective M _ fun z => ?_)
  simp only [map_sub, map_smul, T.pairing_star, inner_smul_left, smul_eq_mul]
  ring

/-- The map `y ↦ y*` is anti-unitary: `⟨x*, y*⟩ = ⟨y, x⟩`. -/
theorem inner_star_star (M : ClosedOrientedManifold 1) (x y : T.H M) :
    inner ℂ (T.star M x) (T.star M y) = inner ℂ y x := by
  rw [← T.pairing_star M.reverse, T.star_star, ← T.pairing_symm, T.pairing_star]

/-- The map `y ↦ y*` commutes with the maps of diffeomorphisms: `(U_f x)* = U_f (x*)`, where on
the right `f` is read between the manifolds with the opposite orientations. -/
theorem star_U {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : T.H M) :
    T.star N (T.U f hf x) =
      T.U (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) (T.star M x) := by
  refine eq_of_sub_eq_zero (T.pairing_right_injective N _ fun z => ?_)
  obtain ⟨a, rfl⟩ := (T.U f hf).surjective z
  rw [map_sub, T.pairing_star, T.pairing_U, T.pairing_star, LinearIsometryEquiv.inner_map_map,
    sub_self]

/-- The inverse of the map of a diffeomorphism is the map of the inverse diffeomorphism. -/
theorem U_symm {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (y : T.H N) :
    (T.U f hf).symm y = T.U f.symm (preserves_symm f hf) y := by
  rw [LinearIsometryEquiv.symm_apply_eq, T.U_apply_symm]

/-- The map `y ↦ y*` is injective. -/
theorem star_injective (M : ClosedOrientedManifold 1) : Function.Injective (T.star M) := by
  intro x y h
  have h₁ : T.star M (x - y) = 0 := by
    rw [sub_eq_add_neg, T.star_add, ← neg_one_smul ℂ y, T.star_smul, h, map_neg, map_one,
      neg_one_smul, add_neg_cancel]
  have h₂ := T.inner_star_star M (x - y) (x - y)
  rw [h₁, inner_zero_left] at h₂
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h₂.symm)

/-- The map `y ↦ y*` is surjective. -/
theorem star_surjective (M : ClosedOrientedManifold 1) : Function.Surjective (T.star M) := by
  intro y
  let r := T.U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 1) M.carrier ∞)
    (preserves_refl_reverse_reverse M)
  refine ⟨r.symm (T.star M.reverse y), ?_⟩
  refine eq_of_sub_eq_zero (T.pairing_right_injective M _ fun a => ?_)
  rw [map_sub, sub_eq_zero, T.pairing_star]
  calc inner ℂ (r.symm (T.star M.reverse y)) a
      = inner ℂ (r (r.symm (T.star M.reverse y))) (r a) := (r.inner_map_map _ _).symm
    _ = inner ℂ (T.star M.reverse y) (r a) := by rw [r.apply_symm_apply]
    _ = T.pairing M.reverse.reverse (r a)
          (T.star M.reverse.reverse (T.star M.reverse y)) :=
        (T.pairing_star M.reverse.reverse (r a) (T.star M.reverse y)).symm
    _ = T.pairing M.reverse.reverse (r a)
          (T.U (M := M.reverse) (N := M.reverse.reverse.reverse)
            (Diffeomorph.refl (𝓡 1) M.reverse.carrier ∞)
            (preserves_refl_reverse_reverse M.reverse) y) :=
        congrArg _ (T.star_star M.reverse y)
    _ = T.pairing M a y :=
        T.pairing_U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 1) M.carrier ∞)
          (preserves_refl_reverse_reverse M) a y

/-- Diffeomorphic surfaces with the same parametrisation of the boundary have the same
partition function: if an orientation-preserving diffeomorphism `ψ` from `S₁` to `S₂` carries
the boundary point of `x` to the boundary point of `x`, then `Z S₁ = Z S₂`. -/
theorem Z_eq_of_diffeomorph {M : ClosedOrientedManifold 1} (S₁ S₂ : BordismB (empty 1) M)
    (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S₂.carrier)
    (hψ : S₁.orientation.Preserves S₂.orientation ψ)
    (h : ∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, x)) :
    T.Z (Hom.mk S₁) = T.Z (Hom.mk S₂) := by
  rw [← T.U_Z (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M) S₁ S₂ ψ hψ h, T.U_refl]

/-- Naturality for classes of surfaces: `U f` carries the partition function of a surface to
that of the same surface with its boundary read through `f`, the composite of its class with the
class of the diffeomorphism `f` in the bordism category. -/
theorem U_Z_comp_ofDiffeo {M N : ClosedOrientedManifold 1}
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (s : Hom (empty 1) M) : T.U f hf (T.Z s) = T.Z (s.comp (Hom.ofDiffeo f hf)) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  rw [Hom.mk_comp_ofDiffeo]
  refine T.U_Z f hf S (S.relabelOut f hf) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _) fun x => ?_
  change S.outCollar _ = S.outCollar (Manifold.halfLineMk 0, f.symm (f x))
  rw [f.symm_apply_apply]

/-- The map of a disjoint union of diffeomorphisms is the tensor product of their maps. -/
theorem U_sumCongr_tensor {M N M' N' : ClosedOrientedManifold 1}
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier) (hg : M'.orientation.Preserves N'.orientation g)
    (t : T.H M ⊗[ℂ] T.H M') :
    T.U (sumCongr f g) (preserves_sumCongr hf hg) (T.tensor M M' t) =
      T.tensor N N' (TensorProduct.map (T.U f hf).toLinearEquiv.toLinearMap
        (T.U g hg).toLinearEquiv.toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => exact T.U_sumCongr f hf g hg x y
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The map of a diffeomorphism `f` from `Σ₁` to `Σ₂` is the partition function of the cylinder
over `Σ₁` with its outgoing end read through `f`, seen as a linear map: contracting it with `x`
through the form of `Σ₁` gives `U f x`. -/
theorem U_eq_contract {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : T.H M) :
    T.U f hf x = TensorProduct.lift ((LinearMap.lsmul ℂ (T.H N)).flip.compl₂ (T.pairing M x))
      ((T.tensor N M.reverse).symm (T.Z ((Hom.mk (cylinder M).bendIn).comp
        ((Hom.ofDiffeo f hf).tensor (Hom.id M.reverse))))) := by
  have h1 : (Hom.ofDiffeo f hf).tensor (Hom.id M.reverse) =
      Hom.ofDiffeo (sumCongr f (Diffeomorph.refl (𝓡 1) M.reverse.carrier ∞))
        (preserves_sumCongr hf (preserves_refl M.reverse)) := by
    rw [← Hom.ofDiffeo_refl, Hom.ofDiffeo_tensor_ofDiffeo]
  rw [h1, ← T.U_Z_comp_ofDiffeo]
  have h2 := T.U_sumCongr_tensor f hf (Diffeomorph.refl (𝓡 1) M.reverse.carrier ∞)
    (preserves_refl M.reverse) ((T.tensor M M.reverse).symm (T.Z (Hom.mk (cylinder M).bendIn)))
  rw [LinearEquiv.apply_symm_apply] at h2
  rw [h2, LinearEquiv.symm_apply_apply]
  have h3 : ∀ t : T.H M ⊗[ℂ] T.H M.reverse,
      TensorProduct.lift ((LinearMap.lsmul ℂ (T.H N)).flip.compl₂ (T.pairing M x))
        (TensorProduct.map (T.U f hf).toLinearEquiv.toLinearMap
          (T.U (Diffeomorph.refl (𝓡 1) M.reverse.carrier ∞)
            (preserves_refl M.reverse)).toLinearEquiv.toLinearMap t) =
      T.U f hf (TensorProduct.lift ((LinearMap.lsmul ℂ (T.H M)).flip.compl₂ (T.pairing M x))
        t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
        LinearMap.flip_apply, LinearMap.lsmul_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, T.U_refl, map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [h3, T.Z_cylinder]

/-- **The map `U f` depends only on the class of `f` in the bordism category.**  Two
orientation-preserving diffeomorphisms whose cylinders are equivalent bordisms, for instance
two isotopic ones, have the same map. -/
theorem U_eq_of_ofDiffeo_eq {M N : ClosedOrientedManifold 1}
    {f g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier} (hf : M.orientation.Preserves N.orientation f)
    (hg : M.orientation.Preserves N.orientation g)
    (h : Hom.ofDiffeo f hf = Hom.ofDiffeo g hg) (x : T.H M) : T.U f hf x = T.U g hg x := by
  rw [T.U_eq_contract f hf, T.U_eq_contract g hg, h]

/-- The map of an orientation-preserving diffeomorphism of the standard circle is the
identity. -/
theorem U_circle (f : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : circle.orientation.Preserves circle.orientation f) (x : T.H circle) :
    T.U f hf x = x := by
  rw [T.U_eq_of_ofDiffeo_eq hf (preserves_refl circle)
    ((Hom.ofDiffeo_circle f hf).trans (Hom.ofDiffeo_refl circle).symm), T.U_refl]

/-- All orientation-preserving diffeomorphisms from the standard circle to a closed oriented
one-manifold have the same map. -/
theorem U_eq_of_circle {N : ClosedOrientedManifold 1}
    (f g : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : circle.orientation.Preserves N.orientation f)
    (hg : circle.orientation.Preserves N.orientation g) (x : T.H circle) :
    T.U f hf x = T.U g hg x :=
  T.U_eq_of_ofDiffeo_eq hf hg (mk_ofDiffeo_eq_of_circle f g hf hg) x

/-- **All orientation-preserving diffeomorphisms between two circles have the same map.**  If
`Σ₁` is connected, the map `U f` of an orientation-preserving diffeomorphism `f` from `Σ₁` to
`Σ₂` does not depend on `f`: it is the map `U(Σ₁, Σ₂)` of the source. -/
theorem U_eq_of_connected {M N : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    (f g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (hg : M.orientation.Preserves N.orientation g) (x : T.H M) : T.U f hf x = T.U g hg x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
      circle.orientation.Preserves M.orientation φ :=
    Manifold.exists_diffeomorph_circle_preserves (M := M.carrier)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) M.orientation
  obtain ⟨y, rfl⟩ := (T.U φ hφ).surjective x
  rw [← T.U_trans, ← T.U_trans]
  exact T.U_eq_of_circle _ _ _ _ y

end UnitarySurfaceTheory

end BordismB
