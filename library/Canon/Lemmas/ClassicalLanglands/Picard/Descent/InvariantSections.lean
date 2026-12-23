import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-!
# Invariant functions after a flat change of base

Let `π : Z ⟶ J` be quasi-compact and quasi-separated with finitely many endomorphisms over `J`,
such that on every affine open of `J` the functions of `J` are exactly the invariant functions on
its preimage. The same then holds over every scheme flat over `J`, on every open set. For
`X^g ⟶ Pic^g` and `J × S ⟶ J` this descends symmetric trivialisations of line bundles.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- If the elements fixed by finitely many endomorphisms of an algebra come from the base, the
same holds after a flat extension of the base. -/
theorem mem_range_of_forall_map_eq {A S B : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing B] [Algebra A B] [Module.Flat A B] {ι : Type*} [Finite ι] (f : ι → S →ₐ[A] S)
    (hfix : ∀ s, (∀ i, f i s = s) → s ∈ (algebraMap A S).range) {x : B ⊗[A] S}
    (hx : ∀ i, Algebra.TensorProduct.map (AlgHom.id A B) (f i) x = x) :
    ∃ b : B, b ⊗ₜ[A] (1 : S) = x := by
  classical
  cases nonempty_fintype ι
  let δ : S →ₗ[A] ι → S := LinearMap.pi fun i ↦ (f i).toLinearMap - LinearMap.id
  have hex : Function.Exact (Algebra.linearMap A S) δ := by
    intro s
    constructor
    · intro hs
      exact hfix s fun i ↦ sub_eq_zero.1 (congrFun hs i)
    · rintro ⟨a, rfl⟩
      ext i
      simp [δ]
  have hker : δ.lTensor B x = 0 := by
    apply (TensorProduct.piRight A A B (fun _ : ι ↦ S)).injective
    rw [map_zero]
    ext i
    have hi : ∀ y : B ⊗[A] S, TensorProduct.piRight A A B (fun _ : ι ↦ S) (δ.lTensor B y) i =
        Algebra.TensorProduct.map (AlgHom.id A B) (f i) y - y := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]; abel
      | tmul b s => simp [δ, TensorProduct.tmul_sub]
    rw [hi, hx, sub_self, Pi.zero_apply]
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact B hex x).1 hker
  refine ⟨TensorProduct.rid A B y, ?_⟩
  clear hx hker
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
  | tmul b a => simp [TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

variable {Z J Z' J' : Scheme.{u}} {g : Z' ⟶ Z} {π' : Z' ⟶ J'} {π : Z ⟶ J} {q : J' ⟶ J}

/-- On an affine open over an affine open: the pulled back functions are injective and every
invariant function is pulled back. -/
theorem invariantSections_affine [QuasiCompact π] [QuasiSeparated π] [Flat q]
    (H : IsPullback g π' π q) {ι : Type*} [Finite ι] (σ : ι → (Z ⟶ Z)) (hσ : ∀ i, σ i ≫ π = π)
    (σ' : ι → (Z' ⟶ Z')) (hσ' : ∀ i, σ' i ≫ π' = π') (hσg : ∀ i, σ' i ≫ g = g ≫ σ i)
    {V : J.Opens} (hV : IsAffineOpen V) (hinj : Function.Injective (π.app V))
    (hfix : ∀ a : Γ(Z, π ⁻¹ᵁ V), (∀ i, (σ i).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, hσ]) a = a) → a ∈ Set.range (π.app V))
    {W : J'.Opens} (hW : IsAffineOpen W) (hWV : W ≤ q ⁻¹ᵁ V) :
    Function.Injective (π'.app W) ∧ ∀ a : Γ(Z', π' ⁻¹ᵁ W), (∀ i, (σ' i).appLE (π' ⁻¹ᵁ W)
      (π' ⁻¹ᵁ W) (by rw [← Scheme.Hom.comp_preimage, hσ']) a = a) →
        a ∈ Set.range (π'.app W) := by
  have hUY : π' ⁻¹ᵁ W = g ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ π' ⁻¹ᵁ W := by
    refine (inf_eq_right.2 ?_).symm
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
    exact π'.preimage_mono hWV
  have hpre : π' ⁻¹ᵁ W ≤ g ⁻¹ᵁ (π ⁻¹ᵁ V) := inf_eq_right.1 hUY.symm
  have hP := (isIso_pushoutSection_iff H hWV le_rfl hUY).1
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hWV le_rfl hUY hV hW
      (π.isCompact_preimage hV.isCompact)
      (π.isQuasiSeparated_preimage hV.isQuasiSeparated))
  have hflat : (q.appLE V W hWV).hom.Flat := q.flat_appLE hV hW hWV
  let _ : Algebra Γ(J, V) Γ(Z, π ⁻¹ᵁ V) := (π.appLE V (π ⁻¹ᵁ V) le_rfl).hom.toAlgebra
  let _ : Algebra Γ(J, V) Γ(J', W) := (q.appLE V W hWV).hom.toAlgebra
  let _ : Algebra Γ(Z, π ⁻¹ᵁ V) Γ(Z', π' ⁻¹ᵁ W) :=
    (g.appLE (π ⁻¹ᵁ V) (π' ⁻¹ᵁ W) hpre).hom.toAlgebra
  let _ : Algebra Γ(J', W) Γ(Z', π' ⁻¹ᵁ W) := (π'.appLE W (π' ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  let _ : Algebra Γ(J, V) Γ(Z', π' ⁻¹ᵁ W) :=
    ((π'.appLE W (π' ⁻¹ᵁ W) le_rfl).hom.comp (q.appLE V W hWV).hom).toAlgebra
  have : IsScalarTower Γ(J, V) Γ(J', W) Γ(Z', π' ⁻¹ᵁ W) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(J, V) Γ(Z, π ⁻¹ᵁ V) Γ(Z', π' ⁻¹ᵁ W) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (congrArg (fun φ ↦ φ.hom r) hP.w).symm
  have : Module.Flat Γ(J, V) Γ(J', W) := hflat
  have : Algebra.IsPushout Γ(J, V) Γ(J', W) Γ(Z, π ⁻¹ᵁ V) Γ(Z', π' ⁻¹ᵁ W) :=
    CommRingCat.isPushout_iff_isPushout.1 hP.flip
  let e := Algebra.IsPushout.equiv Γ(J, V) Γ(J', W) Γ(Z, π ⁻¹ᵁ V) Γ(Z', π' ⁻¹ᵁ W)
  have hone : ∀ b : Γ(J', W), e (b ⊗ₜ 1) = π'.app W b := fun b ↦ by
    rw [Algebra.IsPushout.equiv_tmul, map_one, mul_one, RingHom.algebraMap_toAlgebra,
      ← Scheme.Hom.app_eq_appLE]
  refine ⟨fun b c hbc ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← hone, ← hone] at hbc
    have hinj' : Function.Injective (Algebra.linearMap Γ(J, V) Γ(Z, π ⁻¹ᵁ V)) := fun r s hrs ↦
      hinj (by simpa [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE] using hrs)
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := Γ(J', W)) _ hinj'
    have h' : ∀ b : Γ(J', W), (Algebra.linearMap Γ(J, V) Γ(Z, π ⁻¹ᵁ V)).lTensor Γ(J', W)
        (b ⊗ₜ 1) = b ⊗ₜ 1 := fun b ↦ by simp
    have h'' := h ((h' b).trans ((e.injective hbc).trans (h' c).symm))
    simpa using congrArg (TensorProduct.rid Γ(J, V) Γ(J', W)) h''
  have hσV : ∀ i, π ⁻¹ᵁ V ≤ σ i ⁻¹ᵁ (π ⁻¹ᵁ V) := fun i ↦ by
    rw [← Scheme.Hom.comp_preimage, hσ]
  let f : ι → Γ(Z, π ⁻¹ᵁ V) →ₐ[Γ(J, V)] Γ(Z, π ⁻¹ᵁ V) := fun i ↦
    { ((σ i).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (hσV i)).hom with
      commutes' := fun r ↦ by
        have : π.appLE V (π ⁻¹ᵁ V) le_rfl ≫ (σ i).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (hσV i) =
            π.appLE V (π ⁻¹ᵁ V) le_rfl := by
          rw [Scheme.Hom.appLE_comp_appLE]
          simp only [hσ i]
        exact congrArg (fun φ ↦ φ.hom r) this }
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨b, hb⟩ := mem_range_of_forall_map_eq f (fun s hs ↦ by
    obtain ⟨r, hr⟩ := hfix s hs
    exact ⟨r, by rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE]; exact hr⟩)
    (x := x) fun i ↦ by
      refine e.injective (Eq.trans ?_ (ha i))
      clear ha
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul b s =>
        rw [Algebra.TensorProduct.map_tmul, Algebra.IsPushout.equiv_tmul,
          Algebra.IsPushout.equiv_tmul, map_mul]
        congr 1
        · have : π'.appLE W (π' ⁻¹ᵁ W) le_rfl ≫ (σ' i).appLE (π' ⁻¹ᵁ W) (π' ⁻¹ᵁ W)
              (by rw [← Scheme.Hom.comp_preimage, hσ']) = π'.appLE W (π' ⁻¹ᵁ W) le_rfl := by
            rw [Scheme.Hom.appLE_comp_appLE]
            simp only [hσ' i]
          exact (congrArg (fun φ ↦ φ.hom b) this).symm
        · have : (σ i).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (hσV i) ≫ g.appLE (π ⁻¹ᵁ V) (π' ⁻¹ᵁ W) hpre =
              g.appLE (π ⁻¹ᵁ V) (π' ⁻¹ᵁ W) hpre ≫ (σ' i).appLE (π' ⁻¹ᵁ W) (π' ⁻¹ᵁ W)
                (by rw [← Scheme.Hom.comp_preimage, hσ']) := by
            rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
            simp only [hσg i]
          exact congrArg (fun φ ↦ φ.hom s) this
  exact ⟨b, by rw [← hb, hone]⟩

/-- Functions on every open of a flat base change are the invariant functions on its preimage. -/
theorem invariantSections [QuasiCompact π] [QuasiSeparated π] [Flat q]
    (H : IsPullback g π' π q) {ι : Type*} [Finite ι] (σ : ι → (Z ⟶ Z)) (hσ : ∀ i, σ i ≫ π = π)
    (σ' : ι → (Z' ⟶ Z')) (hσ' : ∀ i, σ' i ≫ π' = π') (hσg : ∀ i, σ' i ≫ g = g ≫ σ i)
    (hπ : ∀ V : J.Opens, IsAffineOpen V → Function.Injective (π.app V) ∧
      ∀ a : Γ(Z, π ⁻¹ᵁ V), (∀ i, (σ i).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, hσ]) a = a) → a ∈ Set.range (π.app V))
    (W : J'.Opens) :
    Function.Injective (π'.app W) ∧ ∀ a : Γ(Z', π' ⁻¹ᵁ W), (∀ i, (σ' i).appLE (π' ⁻¹ᵁ W)
      (π' ⁻¹ᵁ W) (by rw [← Scheme.Hom.comp_preimage, hσ']) a = a) →
        a ∈ Set.range (π'.app W) := by
  have hcov : ∀ W : J'.Opens, ∀ x ∈ W, ∃ U : J'.Opens, x ∈ U ∧ U ≤ W ∧ IsAffineOpen U ∧
      ∃ V : J.Opens, IsAffineOpen V ∧ U ≤ q ⁻¹ᵁ V := fun W x hx ↦ by
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
      (show q x ∈ (⊤ : J.Opens) from trivial)
    obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W ⊓ q ⁻¹ᵁ V from ⟨hx, hxV⟩)
    exact ⟨U, hxU, fun y hy ↦ (hUW hy).1, hU, V, hV, fun y hy ↦ (hUW hy).2⟩
  have nat : ∀ {U W : J'.Opens} (h : U ≤ W) (b : Γ(J', W)),
      π'.app U (J'.presheaf.map (homOfLE h).op b) =
        Z'.presheaf.map (homOfLE (π'.preimage_mono h)).op (π'.app W b) := fun {U W} h b ↦ by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    exact congrArg (fun φ ↦ φ.hom b) (π'.naturality (homOfLE h).op)
  have hinj : ∀ W : J'.Opens, Function.Injective (π'.app W) := fun W b c hbc ↦ by
    choose U hxU hUW hU V hV hUV using hcov W
    refine J'.sheaf.eq_of_locally_eq' (fun x : W ↦ U x.1 x.2) W (fun x ↦ homOfLE (hUW x.1 x.2))
      (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU x hx⟩) b c fun x ↦ ?_
    refine (invariantSections_affine H σ hσ σ' hσ' hσg (hV x.1 x.2) (hπ _ (hV x.1 x.2)).1
      (hπ _ (hV x.1 x.2)).2 (hU x.1 x.2) (hUV x.1 x.2)).1 ?_
    exact (nat _ b).trans ((congrArg _ hbc).trans (nat _ c).symm)
  refine ⟨hinj W, fun a ha ↦ ?_⟩
  choose U hxU hUW hU V hV hUV using hcov W
  let U' : W → J'.Opens := fun x ↦ U x.1 x.2
  have hloc : ∀ x : W, ∃ b : Γ(J', U' x), π'.app (U' x) b =
      Z'.presheaf.map (homOfLE (π'.preimage_mono (hUW x.1 x.2))).op a := fun x ↦ by
    obtain ⟨b, hb⟩ := (invariantSections_affine H σ hσ σ' hσ' hσg (hV x.1 x.2)
      (hπ _ (hV x.1 x.2)).1 (hπ _ (hV x.1 x.2)).2 (hU x.1 x.2) (hUV x.1 x.2)).2
      (Z'.presheaf.map (homOfLE (π'.preimage_mono (hUW x.1 x.2))).op a) fun i ↦ by
        conv_rhs => rw [← ha i]
        simp only [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    exact ⟨b, hb⟩
  choose b hb using hloc
  obtain ⟨c, hc, -⟩ := J'.sheaf.existsUnique_gluing' U' W (fun x ↦ homOfLE (hUW x.1 x.2))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU x hx⟩) b fun x y ↦ by
      apply hinj
      refine (nat inf_le_left _).trans (Eq.trans ?_ (nat inf_le_right _).symm)
      rw [hb, hb, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
  refine ⟨c, Z'.sheaf.eq_of_locally_eq' (fun x ↦ π' ⁻¹ᵁ U' x) _
    (fun x ↦ homOfLE (π'.preimage_mono (hUW x.1 x.2)))
    (fun z hz ↦ Opens.mem_iSup.2 ⟨⟨π' z, hz⟩, hxU _ hz⟩) _ _ fun x ↦ ?_⟩
  exact ((nat _ c).symm.trans ((congrArg _ (hc x)).trans (hb x)))

end ClassicalLanglands.Picard
