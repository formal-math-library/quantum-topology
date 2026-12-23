import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.CurveBridge.SheafifyFrame
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Mathlib.RingTheory.PicardGroup

/-!
# Perfect pairings of line bundles

A pairing of an invertible module with itself is symmetric, and it is perfect exactly when the map
out of the tensor square is bijective. The same holds for a line bundle on a scheme, on affine
opens.

## Main results

* `Module.Invertible.bijective_curry_iff`
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.tmul_comm`
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.bijective_pairing_iff`
* `AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_of_bijective_pairing`
-/

universe u

open CategoryTheory Opposite TensorProduct TopologicalSpace

/-- A pairing of an invertible module with itself is perfect exactly when the map out of the tensor
square is bijective. -/
theorem Module.Invertible.bijective_curry_iff {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module.Invertible R M] {ψ : M ⊗[R] M →ₗ[R] N} :
    Function.Bijective (TensorProduct.curry ψ) ↔ Function.Bijective ψ := by
  refine ⟨fun h => ⟨?_, fun n => ?_⟩, fun hψ => ?_⟩
  · refine (injective_iff_map_eq_zero ψ).2 fun t ht => ?_
    obtain ⟨z, hz⟩ := (Invertible.bijective (R := R) (M := M)).2 1
    rw [← one_smul R t, ← hz]
    clear hz
    induction z with
    | zero => rw [map_zero, zero_smul]
    | add z z' hz hz' => rw [map_add, add_smul, hz, hz', add_zero]
    | tmul f m =>
      let c : M ⊗[R] M →ₗ[R] M := (TensorProduct.rid R M).toLinearMap ∘ₗ f.lTensor M
      have hf (x y : M) : f x • y = f y • x :=
        congrArg (TensorProduct.lift ((LinearMap.lsmul R M).comp f)) (tmul_comm (m₁ := x) (m₂ := y))
      have hc (t : M ⊗[R] M) (x : M) : c t ⊗ₜ x = f x • t := by
        induction t with
        | zero => simp
        | add t t' h h' => rw [map_add, add_tmul, smul_add, h, h']
        | tmul a b =>
          have : c (a ⊗ₜ b) = f b • a := by simp [c]
          rw [this, smul_tmul, hf, tmul_smul]
      have h0 : c t = 0 := h.1 (LinearMap.ext fun x => by
        rw [TensorProduct.curry_apply, hc, map_smul, ht, smul_zero, map_zero, LinearMap.zero_apply])
      rw [contractLeft_apply, ← hc, h0, zero_tmul]
  · obtain ⟨z, hz⟩ := (Invertible.bijective (R := R) (M := M)).2 1
    rw [← one_smul R n, ← hz]
    clear hz
    change _ ∈ LinearMap.range ψ
    induction z with
    | zero => rw [map_zero, zero_smul]; exact zero_mem _
    | add z z' hz hz' => rw [map_add, add_smul]; exact add_mem hz hz'
    | tmul f m =>
      obtain ⟨x, hx⟩ := h.2 (f.smulRight n)
      exact ⟨x ⊗ₜ m, LinearMap.congr_fun hx m⟩
  · let e := rTensorEquiv R M (TensorProduct.comm R M (Dual R M) ≪≫ₗ linearEquiv R M)
    have he (f : R →ₗ[R] M) (m : M) : e f (1 ⊗ₜ m) = f 1 ⊗ₜ m := rfl
    refine ⟨fun x y h => ?_, fun φ => ?_⟩
    · have : e (LinearMap.toSpanSingleton R M x) = e (LinearMap.toSpanSingleton R M y) := by
        ext m
        simpa [he] using hψ.1 (LinearMap.congr_fun h m)
      simpa using LinearMap.congr_fun (e.injective this) 1
    · let q := LinearEquiv.ofBijective ψ hψ
      obtain ⟨f, hf⟩ := e.surjective
        (q.symm.toLinearMap ∘ₗ φ ∘ₗ (TensorProduct.lid R M).toLinearMap)
      refine ⟨f 1, LinearMap.ext fun m => ?_⟩
      have := LinearMap.congr_fun hf (1 ⊗ₜ m)
      rw [he] at this
      simpa [q] using congrArg q this

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge (toSheafify_app_eq)

variable {X : Scheme.{u}} {L N : X.Modules}

/-- A map from a presheaf of modules into a sheaf is its extension to the associated sheaf,
restricted to the presheaf. -/
theorem toSheafify_comp_sheafifyLift {P : Presheaves X} (ψ : P ⟶ N.val) :
    toSheafify P ≫ (sheafifyLift ψ).val = ψ := by
  let e := _root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (P := P) (F := N)
  refine (_root_.PresheafOfModules.toPresheaf _).map_injective (Eq.trans ?_
    (congrArg (_root_.PresheafOfModules.toPresheaf _).map (e.apply_symm_apply ψ)))
  ext U x
  exact congrArg ((sheafifyLift ψ).app U.unop) (toSheafify_app_eq P U.unop x)

/-- Products of sections of a line bundle commute. -/
theorem IsInvertible.tmul_comm (hL : L.IsInvertible) (U : X.Opens) (x y : Γ(L, U)) :
    tmul x y = tmul y x := by
  let S : TopCat.Sheaf Ab X := ⟨_, (tensorObj L L).isSheaf⟩
  refine S.eq_of_locally_eq' (fun W : {W : X.Opens // IsAffineOpen W ∧ W ≤ U} => W.1) U
    (fun W => homOfLE W.2.2) (fun z hz => ?_) _ _ fun W => ?_
  · obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
    exact Opens.mem_iSup.2 ⟨⟨W, hW, hWU⟩, hzW⟩
  · have := hL.invertible_sections W.2.1
    refine (res_tmul W.2.2 x y).trans (Eq.trans ?_ (res_tmul W.2.2 y x).symm)
    exact congrArg (tmulLinear L L W.1) Module.Invertible.tmul_comm

/-- The pairing of the sections of a line bundle over an affine open given by a map `L ⊗ L ⟶ N` is
perfect exactly when the map is bijective there. -/
theorem IsInvertible.bijective_pairing_iff (hL : L.IsInvertible) (φ : tensorObj L L ⟶ N)
    {U : X.Opens} (hU : IsAffineOpen U) {B : Γ(L, U) →ₗ[Γ(X, U)] Γ(L, U) →ₗ[Γ(X, U)] Γ(N, U)}
    (hB : ∀ x y, B x y = φ.app U (tmul x y)) :
    Function.Bijective B ↔ Function.Bijective (φ.app U) := by
  have := hL.isQuasicoherent
  have := hL.invertible_sections hU
  have hz (z) : TensorProduct.lift B z = φ.app U (tensorProductSection L L U z) := by
    induction z with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']
    | tmul x y =>
      exact (hB x y).trans
        (congrArg (φ.app U) (toSheafify_app_eq (tensorPresheaf L L) U (x ⊗ₜ[Γ(X, U)] y)))
  have hBz : TensorProduct.curry (TensorProduct.lift B) = B := LinearMap.ext₂ fun _ _ => rfl
  rw [← hBz, Module.Invertible.bijective_curry_iff,
    ← Function.Bijective.of_comp_iff _ (bijective_tensorProductSection L L hU)]
  exact iff_of_eq (congrArg Function.Bijective (funext hz))

/-- A map `L ⊗ L ⟶ N`, for `L` a line bundle, is an isomorphism if the pairings of the sections over
affine opens are perfect. -/
theorem IsInvertible.isIso_of_bijective_pairing (hL : L.IsInvertible) (φ : tensorObj L L ⟶ N)
    (B : ∀ U : X.Opens, Γ(L, U) →ₗ[Γ(X, U)] Γ(L, U) →ₗ[Γ(X, U)] Γ(N, U))
    (hB : ∀ U x y, B U x y = φ.app U (tmul x y))
    (h : ∀ U : X.Opens, IsAffineOpen U → Function.Bijective (B U)) : IsIso φ :=
  isIso_of_bijective_app_affine _ IsAffineOpen (fun x U hx => by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    exact ⟨W, hW, hxW, hWU⟩) fun U hU => (hL.bijective_pairing_iff φ hU (hB U)).1 (h U hU)

end AlgebraicGeometry.Scheme.Modules
