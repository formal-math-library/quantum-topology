import Canon.Lemmas.Algebra.SimplicialModules.Cone
import Canon.Lemmas.Algebra.SimplicialModules.TensorHom
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian

/-!
# Tensor products of cones

The tensor product of the cone of `g` with `(N, δ)` is the cone of `g ⊗ N`.  So if it is totally
exact then `g ⊗ N` is bijective on the homology of totalizations.

## Main results

* `SimplicialDifferential.isTotalEquiv_whiskerRight_of_exact`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- An isomorphism at every level gives a bijection of totalizations. -/
theorem totalHom_bijective (f : K ⟶ L) (hf : ∀ n, Function.Bijective (f.app n)) :
    Function.Bijective (totalHom K f) := by
  refine ⟨fun x y h => DFinsupp.ext fun p => (hf _).1 ?_, fun y => ?_⟩
  · rw [← totalHom_apply, ← totalHom_apply, h]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of p v =>
      obtain ⟨u, rfl⟩ := (hf _).2 v
      exact ⟨DirectSum.of _ p u, DirectSum.map_of _ _ _⟩
    | add v w hv hw =>
      obtain ⟨x, rfl⟩ := hv
      obtain ⟨y, rfl⟩ := hw
      exact ⟨x + y, map_add _ _ _⟩

/-- The inclusion of the first factor. -/
noncomputable def inlHom (K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    K ⟶ prodModule K L :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (AddMonoidHom.inl (K.obj n) (L.obj n))
      naturality := fun _ _ f => AddCommGrpCat.ext fun _ =>
        Prod.ext rfl (map_zero (L.presheaf.map f).hom).symm }
    fun _ r _ => Prod.ext rfl (smul_zero r).symm

/-- The inclusion of the second factor. -/
noncomputable def inrHom (K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    L ⟶ prodModule K L :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (AddMonoidHom.inr (K.obj n) (L.obj n))
      naturality := fun _ _ f => AddCommGrpCat.ext fun _ =>
        Prod.ext (map_zero (K.presheaf.map f).hom).symm rfl }
    fun _ r _ => Prod.ext (smul_zero r).symm rfl

variable (K L N)

/-- The tensor product with pairs, as pairs of tensor products. -/
noncomputable def distribHom : prodModule K L ⊗ N ⟶ prodModule (K ⊗ N) (L ⊗ N) :=
  bilinearHom (fun n (x : K.obj n × L.obj n) y => (x.1 ⊗ₜ[A.obj n] y, x.2 ⊗ₜ[A.obj n] y))
    (fun _ _ _ _ => Prod.ext (TensorProduct.add_tmul _ _ _) (TensorProduct.add_tmul _ _ _))
    (fun n (r : A.obj n) (x : K.obj n × L.obj n) y => Prod.ext
      (TensorProduct.smul_tmul' (R := A.obj n) (R' := A.obj n) r x.1 y).symm
      (TensorProduct.smul_tmul' (R := A.obj n) (R' := A.obj n) r x.2 y).symm)
    (fun _ _ _ _ => Prod.ext (TensorProduct.tmul_add _ _ _) (TensorProduct.tmul_add _ _ _))
    (fun _ _ _ _ => Prod.ext (TensorProduct.tmul_smul _ _ _) (TensorProduct.tmul_smul _ _ _))
    (fun _ _ _ => rfl)

theorem distribHom_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((distribHom K L N).app n) := by
  let Φ : (K.obj n × L.obj n) ⊗[A.obj n] N.obj n →+
      (K.obj n ⊗[A.obj n] N.obj n) × (L.obj n ⊗[A.obj n] N.obj n) :=
    ((distribHom K L N).app n).hom.toAddMonoidHom
  let i₁ : K.obj n ⊗[A.obj n] N.obj n →+ (K.obj n × L.obj n) ⊗[A.obj n] N.obj n :=
    ((inlHom K L ▷ N).app n).hom.toAddMonoidHom
  let i₂ : L.obj n ⊗[A.obj n] N.obj n →+ (K.obj n × L.obj n) ⊗[A.obj n] N.obj n :=
    ((inrHom K L ▷ N).app n).hom.toAddMonoidHom
  have hΦ : ∀ x y z, Φ ((x, y) ⊗ₜ[A.obj n] z) = (x ⊗ₜ[A.obj n] z, y ⊗ₜ[A.obj n] z) :=
    fun _ _ _ => rfl
  have h₁ : ∀ x z, i₁ (x ⊗ₜ[A.obj n] z) = (x, 0) ⊗ₜ[A.obj n] z := fun _ _ => rfl
  have h₂ : ∀ y z, i₂ (y ⊗ₜ[A.obj n] z) = (0, y) ⊗ₜ[A.obj n] z := fun _ _ => rfl
  change Function.Bijective Φ
  refine Function.bijective_iff_has_inverse.2 ⟨fun w => i₁ w.1 + i₂ w.2, fun w => ?_, fun w => ?_⟩
  · induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      obtain ⟨x, y⟩ := x
      simp only [hΦ, h₁, h₂, ← TensorProduct.add_tmul, Prod.mk_add_mk, add_zero, zero_add]
    | add v w hv hw =>
      simp only [map_add, Prod.fst_add, Prod.snd_add]
      rw [add_add_add_comm]
      exact congrArg₂ (· + ·) hv hw
  · obtain ⟨v, w⟩ := w
    have e₁ : Φ (i₁ v) = (v, 0) := by
      induction v using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | tmul x z => rw [h₁, hΦ, TensorProduct.zero_tmul]
      | add v v' hv hv' => rw [map_add, map_add, hv, hv', Prod.mk_add_mk, add_zero]
    have e₂ : Φ (i₂ w) = (0, w) := by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | tmul y z => rw [h₂, hΦ, TensorProduct.zero_tmul]
      | add v v' hv hv' => rw [map_add, map_add, hv, hv', Prod.mk_add_mk, add_zero]
    rw [map_add, e₁, e₂, Prod.mk_add_mk, add_zero, zero_add]

variable {K L N}

theorem distribHom_comp (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (e : K ⟶ K) (e' : L ⟶ L)
    (δ : N ⟶ N) :
    (coneMap g d d' ▷ N + coneSign e e' ⊗ₘ δ) ≫ distribHom K L N =
      distribHom K L N ≫ coneMap (g ▷ N) (d ▷ N + e ⊗ₘ δ) (d' ▷ N + e' ⊗ₘ δ) := by
  refine tensor_hom_ext fun n (x : K.obj n × L.obj n) z => ?_
  obtain ⟨x, y⟩ := x
  let Φ : (K.obj n × L.obj n) ⊗[A.obj n] N.obj n →+
      (K.obj n ⊗[A.obj n] N.obj n) × (L.obj n ⊗[A.obj n] N.obj n) :=
    ((distribHom K L N).app n).hom.toAddMonoidHom
  have hΦ : ∀ x y z, Φ ((x, y) ⊗ₜ[A.obj n] z) = (x ⊗ₜ[A.obj n] z, y ⊗ₜ[A.obj n] z) :=
    fun _ _ _ => rfl
  change Φ ((-d.app n x, g.app n x + d'.app n y) ⊗ₜ[A.obj n] z +
      (-e.app n x, e'.app n y) ⊗ₜ[A.obj n] δ.app n z) =
    (-(d.app n x ⊗ₜ[A.obj n] z + e.app n x ⊗ₜ[A.obj n] δ.app n z),
      g.app n x ⊗ₜ[A.obj n] z + (d'.app n y ⊗ₜ[A.obj n] z + e'.app n y ⊗ₜ[A.obj n] δ.app n z))
  rw [map_add, hΦ, hΦ, Prod.mk_add_mk, TensorProduct.neg_tmul, TensorProduct.neg_tmul,
    TensorProduct.add_tmul, neg_add, add_assoc]

/-- If the tensor product with the cone of `g` is totally exact, then `g ⊗ N` is bijective on
total homology. -/
theorem isTotalEquiv_whiskerRight_of_exact (g : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (e : K ⟶ K)
    (e' : L ⟶ L) (δ : N ⟶ N)
    (hd : (d ▷ N + e ⊗ₘ δ) ≫ (d ▷ N + e ⊗ₘ δ) = 0)
    (hd' : (d' ▷ N + e' ⊗ₘ δ) ≫ (d' ▷ N + e' ⊗ₘ δ) = 0)
    (hg : (d ▷ N + e ⊗ₘ δ) ≫ (g ▷ N) = (g ▷ N) ≫ (d' ▷ N + e' ⊗ₘ δ))
    (h : Function.Exact (totalMap _ (coneMap g d d' ▷ N + coneSign e e' ⊗ₘ δ))
      (totalMap _ (coneMap g d d' ▷ N + coneSign e e' ⊗ₘ δ))) :
    IsTotalEquiv (g ▷ N) (d ▷ N + e ⊗ₘ δ) (d' ▷ N + e' ⊗ₘ δ) := by
  refine (exact_totalMap_coneMap_iff _ _ _ hd hd' hg).1 ?_
  let σ := Equiv.ofBijective _ (totalHom_bijective (distribHom K L N) (distribHom_bijective K L N))
  have key : ∀ x, σ (totalMap _ (coneMap g d d' ▷ N + coneSign e e' ⊗ₘ δ) x) =
      totalMap _ (coneMap (g ▷ N) (d ▷ N + e ⊗ₘ δ) (d' ▷ N + e' ⊗ₘ δ)) (σ x) :=
    totalHom_totalMap _ _ _ _ (distribHom_comp g d d' e e' δ)
  intro y
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [← key]
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := (h x).1 (σ.injective (hy.trans (map_zero (totalHom _ _)).symm))
    exact ⟨σ w, (key w).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := σ.surjective w
    rw [← key] at hw
    exact (congrArg σ ((h x).2 ⟨w, σ.injective hw⟩)).trans (map_zero (totalHom _ _))

end SimplicialDifferential
