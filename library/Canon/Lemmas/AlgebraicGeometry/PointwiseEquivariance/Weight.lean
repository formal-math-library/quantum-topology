import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointValues
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Pullback

/-!
# Weights of maps of equivariant sheaves at the points of the group

Let an affine group scheme `G` over `ℂ` act on `X`. A map `f` of equivariant quasi-coherent modules
has the weight `χ` if and only if `f (t⁻¹ m) = χ(t) t⁻¹ (f m)` for the points `t` of `G` and the
sections `m` over affine opens that `G` preserves.

## Main results

* `ComplementaryLemmas.app_actionAtPoint`
* `ComplementaryLemmas.comp_map_eq_iff_actionAtPoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules MatrixFactorization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {E F : X.Modules}

/-- Values commute with maps of modules. -/
theorem valueAtSection_naturality (f : E ⟶ F) {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X)
    {V : Y.Opens} {U : X.Opens} (hV : U ≤ s ⁻¹ᵁ V) (y : Γ((pullback p).obj E, V)) :
    valueAtSection F e hV (((pullback p).map f).app V y) = f.app U (valueAtSection E e hV y) := by
  have h : (pullback s).map ((pullback p).map f) ≫ compHom F s p ≫ congrHom F e ≫ idHom F =
      (compHom E s p ≫ congrHom E e ≫ idHom E) ≫ f :=
    ((pullbackComp s p).hom ≫ (pullbackCongr e).hom ≫ (pullbackId X).hom).naturality f
  rw [valueAtSection_apply, valueAtSection_apply, pullbackAlong_apply, pullbackAlong_apply,
    ← pullbackSection_naturality]
  exact congr(($h).app U (pullbackSectionHom s ((pullback p).obj E) hV y))

end AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas

section General

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {E F : X.left.Modules}
  {φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E}
  {ψ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj F ⟶ (pullback (snd G X).left).obj F}
  {f : E ⟶ F} {χ : Γ((G ⊗ X).left, ⊤)} {U : X.left.Opens} (hU : IsStableOpen G X U)

theorem actionAtPoint_apply (t : 𝟙_ (Over S) ⟶ G) (m : Γ(E, U)) : actionAtPoint φ hU t m =
    valueAtSection E (pointSection_left_snd X t) (le_preimage_pointSection t U)
      (φ.app ((snd G X).left ⁻¹ᵁ U) (pullbackSectionHom _ E hU.ge m)) :=
  rfl

theorem valueAtSection_globalSMul (t : 𝟙_ (Over S) ⟶ G) (m : Γ(F, U)) :
    valueAtSection F (pointSection_left_snd X t) (le_preimage_pointSection t U)
      ((ψ ≫ globalSMul _ χ).app ((snd G X).left ⁻¹ᵁ U) (pullbackSectionHom _ F hU.ge m)) =
      (pointSection X t).left.appLE ⊤ U le_top χ • actionAtPoint ψ hU t m := by
  refine (valueAtSection_smul F (pointSection_left_snd X t) _ _ _).trans (congrArg (· • _) ?_)
  exact congr($(Scheme.Hom.map_appLE _ (le_preimage_pointSection t U) (homOfLE le_top).op) χ)

/-- A map of weight `χ` on sections. -/
theorem app_actionAtPoint (h : φ ≫ (pullback (snd G X).left).map f =
      (pullback (γ[G, X] : G ⊗ X ⟶ X).left).map f ≫ ψ ≫ globalSMul _ χ)
    (t : 𝟙_ (Over S) ⟶ G) (m : Γ(E, U)) : f.app U (actionAtPoint φ hU t m) =
      (pointSection X t).left.appLE ⊤ U le_top χ • actionAtPoint ψ hU t (f.app U m) := by
  rw [← valueAtSection_globalSMul, actionAtPoint_apply, ← valueAtSection_naturality,
    ← pullbackSection_naturality]
  exact congrArg _ congr(($h).app _ (pullbackSectionHom _ E hU.ge m))

end General

variable {G X : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [ModObj G X] [IsAffine G.left]
  {E F : X.left.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent] {T : Type}
  {pt : T → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G)} {R : Subalgebra ℂ (T → ℂ)}
  (e : Γ(G.left, ⊤) ≃+* R) (he : ∀ h t, (e h).1 t = pointValue (pt t) h)
  {κ : Type} {V : κ → X.left.Opens} (hV : ∀ k, IsAffineOpen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k)
  (hW : ∀ k, IsStableOpen G X (V k)) [∀ k, Module ℂ Γ(F, V k)]
  (hc : ∀ k (c : ℂ) (m : Γ(F, V k)), c • m = constants (V k) c • m)
  {φ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj E ⟶ (pullback (snd G X).left).obj E}
  {ψ : (pullback (γ[G, X] : G ⊗ X ⟶ X).left).obj F ⟶ (pullback (snd G X).left).obj F}
  {f : E ⟶ F} {χ : Γ((G ⊗ X).left, ⊤)}

include he hV hcov hc in
/-- **Weights at points.** A map has the weight `χ` if it has at the points of `G`. -/
theorem comp_map_eq_iff_actionAtPoint : φ ≫ (pullback (snd G X).left).map f =
      (pullback (γ[G, X] : G ⊗ X ⟶ X).left).map f ≫ ψ ≫ globalSMul _ χ ↔
    ∀ k t m, f.app (V k) (actionAtPoint φ (hW k) (pt t) m) =
      (pointSection X (pt t)).left.appLE ⊤ (V k) le_top χ •
        actionAtPoint ψ (hW k) (pt t) (f.app (V k) m) := by
  refine ⟨fun h k t m => app_actionAtPoint (hW k) h (pt t) m, fun h => ?_⟩
  refine QuasicoherentCharts.pullback_hom_ext (γ[G, X] : G ⊗ X ⟶ X).left hV hcov
    (W := fun k => (snd G X).left ⁻¹ᵁ V k) (fun k => (hW k).symm) fun k m =>
      (hasValues_valueAtSection F e he (hc k) (hV k)).ext fun t => ?_
  refine (valueAtSection_naturality f _ _ _).trans ((h k t m).trans ?_)
  rw [← valueAtSection_globalSMul, ← pullbackSection_naturality]
  rfl

/-- The value at a point of a function on `G`, as a function on `G × X`. -/
theorem appLE_pointSection_appTop_fst {G X : Over (Spec (CommRingCat.of ℂ))}
    (y : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ G) (V : X.left.Opens) (c : Γ(G.left, ⊤)) :
    (pointSection X y).left.appLE ⊤ V le_top ((fst G X).left.appTop c) =
      constants V (pointValue y c) := by
  rw [← appLE_pointSection_fst]
  exact congr($(Scheme.Hom.map_appLE (pointSection X y).left (le_preimage_pointSection y V)
    (homOfLE le_top).op) ((fst G X).left.appTop c)).symm

end ComplementaryLemmas
