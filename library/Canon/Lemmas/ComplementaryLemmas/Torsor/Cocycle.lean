/-
Torsors whose cocycle is trivial have a section.
-/
import Canon.Lemmas.ComplementaryLemmas.Torsor.Prestack

/-!
# The cocycle of a point of a torsor

A point of a torsor over a faithfully flat algebra `S` over `R` has two images over `S ⊗ S`, which
differ by an element of the group.  When this cocycle is the quotient of the two images of an
element of the group over `S`, the torsor has a point over `R`.

## Main results

* `ComplementaryLemmas.Torsor.exists_app_eq_of_cocycle`: the point over `R`.
-/

open CategoryTheory AlgebraicGeometry.Prestack
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

universe u

noncomputable section

namespace ComplementaryLemmas.Torsor

variable (k : Type u) [CommRing k] {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T] [Algebra R S] [Algebra R T] [IsScalarTower k R S]
  [IsScalarTower k R T]

/-- A homomorphism of `R`-algebras as one of `k`-algebras. -/
abbrev ofAlg (f : S →ₐ[R] T) : CommAlgCat.of k S ⟶ CommAlgCat.of k T :=
  CommAlgCat.ofHom (f.restrictScalars k)

variable (R S) in
/-- The structure map of an `R`-algebra as a homomorphism of `k`-algebras. -/
abbrev toAlg : CommAlgCat.of k R ⟶ CommAlgCat.of k S :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S)

variable {k}

/-- Two maps from `S` that agree on `R` come from one map from `S ⊗ S`. -/
theorem exists_ofAlg_comp_eq {T : CommAlgCat.{u} k} {a b : CommAlgCat.of k S ⟶ T}
    (h : toAlg k R S ≫ a = toAlg k R S ≫ b) : ∃ w : CommAlgCat.of k (S ⊗[R] S) ⟶ T,
      ofAlg k (includeLeft : S →ₐ[R] S ⊗[R] S) ≫ w = a ∧
      ofAlg k (includeRight : S →ₐ[R] S ⊗[R] S) ≫ w = b := by
  algebraize [(toAlg k R S ≫ a).hom.toRingHom]
  have : IsScalarTower k R T := .of_algebraMap_eq fun c => ((toAlg k R S ≫ a).hom.commutes c).symm
  let f : S →ₐ[R] T := { a.hom with commutes' := fun _ => rfl }
  let f' : S →ₐ[R] T :=
    { b.hom with commutes' := fun r => (congrArg (fun c : .of k R ⟶ T => c.hom r) h).symm }
  refine ⟨ofAlg k (Algebra.TensorProduct.productMap f f'), ?_, ?_⟩
  · ext s
    exact Algebra.TensorProduct.productMap_left_apply f f' s
  · ext s
    exact Algebra.TensorProduct.productMap_right_apply f f' s

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {E X : CommAlgCat.{u} k ⥤ Type u} {π : E ⟶ X}
  [∀ R, MulAction (G.obj R) (E.obj R)]

/-- A torsor has a point over `R` when the cocycle of a point over a faithfully flat `S` is
trivial. -/
theorem exists_app_eq_of_cocycle [IsTorsor G π] (hG : GluesPoints (G ⋙ forget GrpCat.{u}))
    [Module.FaithfullyFlat R S] (x : X.obj (.of k R)) (e : E.obj (.of k S))
    (he : π.app _ e = X.map (toAlg k R S) x)
    (h : ∀ c : G.obj (.of k (S ⊗[R] S)),
      c • E.map (ofAlg k (includeLeft : S →ₐ[R] S ⊗[R] S)) e =
        E.map (ofAlg k (includeRight : S →ₐ[R] S ⊗[R] S)) e →
      (G.map (ofAlg k (Algebra.TensorProduct.map (.id R S)
        (includeRight : S →ₐ[R] S ⊗[R] S)))).hom c =
      (G.map (ofAlg k (includeRight : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)))).hom c *
      (G.map (ofAlg k (Algebra.TensorProduct.map (.id R S)
        (includeLeft : S →ₐ[R] S ⊗[R] S)))).hom c →
      ∃ b : G.obj (.of k S), (G.map (ofAlg k (includeRight : S →ₐ[R] S ⊗[R] S))).hom b =
        c * (G.map (ofAlg k (includeLeft : S →ₐ[R] S ⊗[R] S))).hom b) :
    ∃ e₀ : E.obj (.of k R), π.app _ e₀ = x := by
  have hn {R' S' : CommAlgCat.{u} k} (φ : R' ⟶ S') (p : E.obj R') :
      π.app S' (E.map φ p) = X.map φ (π.app R' p) := NatTrans.naturality_apply π φ p
  have hs {R' S' : CommAlgCat.{u} k} (φ : R' ⟶ S') (y : G.obj R') (p : E.obj R') :
      E.map φ (y • p) = (G.map φ).hom y • E.map φ p := IsTorsor.map_smul (π := π) φ y p
  have hu {T : CommAlgCat.{u} k} {a b : CommAlgCat.of k S ⟶ T}
      (hab : toAlg k R S ≫ a = toAlg k R S ≫ b) :
      ∃! c : G.obj T, c • E.map a e = E.map b e :=
    existsUnique_smul_eq (π := π) hG (by
      rw [hn, hn, he, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hab])
  let i₁ : S →ₐ[R] S ⊗[R] S := includeLeft
  let i₂ : S →ₐ[R] S ⊗[R] S := includeRight
  have hi : toAlg k R S ≫ ofAlg k i₁ = toAlg k R S ≫ ofAlg k i₂ := by
    ext r
    exact (i₁.commutes r).trans (i₂.commutes r).symm
  obtain ⟨c, hc, -⟩ := hu hi
  let t₁ := Algebra.TensorProduct.map (.id R S) i₁
  let t₂ := Algebra.TensorProduct.map (.id R S) i₂
  let t₃ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight
  have h12 : ofAlg k i₁ ≫ ofAlg k t₂ = ofAlg k i₁ ≫ ofAlg k t₁ := by
    ext s
    exact (Algebra.TensorProduct.map_tmul (.id R S) i₂ s 1).trans
      (Algebra.TensorProduct.map_tmul (.id R S) i₁ s 1).symm
  have h13 : ofAlg k i₂ ≫ ofAlg k t₁ = ofAlg k i₁ ≫ ofAlg k t₃ := by
    ext s
    exact Algebra.TensorProduct.map_tmul (.id R S) i₁ 1 s
  have h23 : ofAlg k i₂ ≫ ofAlg k t₃ = ofAlg k i₂ ≫ ofAlg k t₂ := by
    ext s
    exact (Algebra.TensorProduct.map_tmul (.id R S) i₂ 1 s).symm
  obtain ⟨b, hb⟩ := h c hc ((hu (a := ofAlg k i₁ ≫ ofAlg k t₂) (b := ofAlg k i₂ ≫ ofAlg k t₂)
    (by rw [← Category.assoc, hi, Category.assoc])).unique
    (by rw [Functor.map_comp_apply, Functor.map_comp_apply, ← hs, hc])
    (by rw [mul_smul, h12, Functor.map_comp_apply, ← hs, hc, ← Functor.map_comp_apply, h13,
      Functor.map_comp_apply, ← hs, hc, ← Functor.map_comp_apply, h23]))
  have hb' : E.map (ofAlg k i₁) (b⁻¹ • e) = E.map (ofAlg k i₂) (b⁻¹ • e) := by
    rw [hs, hs, map_inv, map_inv, hb, ← hc, smul_smul, mul_inv_rev, inv_mul_cancel_right]
  obtain ⟨e₀, ⟨he₀, -⟩, -⟩ := IsTorsor.glues (π := π) hG (toAlg k R S)
    (RingHom.faithfullyFlat_algebraMap_iff.2 ‹_›) x (b⁻¹ • e)
    ((IsTorsor.app_smul _ _).trans he) fun T f g hfg => by
      obtain ⟨w, rfl, rfl⟩ := exists_ofAlg_comp_eq hfg
      rw [Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (E.map w) hb'
  exact ⟨e₀, he₀⟩

end ComplementaryLemmas.Torsor
