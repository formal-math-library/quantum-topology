/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.ModulePullback
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.PullbackGlue
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImage
import Canon.Lemmas.FurtherProofs.BundleProducts.Slices
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections
import Canon.Lemmas.StatementNotions.AmpleGenerator.ModuliPowers

/-!
# Direct images of tensor products

Let `N` be the direct image of a module `L` on a stack along the maps to a scheme, and let `E` be a
line bundle on the scheme. The projection formula says that `N ⊗ E` is the direct image of the
tensor product of `L` with the inverse image of `E`.

## Main results

* `AlgebraicGeometry.StackModule.isDirectImage_of_forall_exists`: direct images are local.
* `AlgebraicGeometry.StackModule.IsDirectImage.tensorHom`: the projection formula.
* `AlgebraicGeometry.StackModule.IsDirectImage.exists_tensorPow`: the direct images of the powers of
  a line bundle, one of which comes from the scheme.
-/

noncomputable section

universe u v w

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules hiding pullback
open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)
open StatementNotions (isInvertible_tensorPower map_pullback_class nonempty_tensorPow_iso_pullback)

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X X' : Scheme.{u}} {N E : X.Modules}

/-- The comparison of the inverse image of a tensor product with the tensor product of the inverse
images takes the inverse image of a product to the product of the inverse images. -/
theorem tensorPullback_pullbackSectionHom (g : X' ⟶ X) {U : X.Opens} {W : X'.Opens}
    (h : W ≤ g ⁻¹ᵁ U) (n : Γ(N, U)) (e : Γ(E, U)) :
    (tensorPullback g N E).app W (pullbackSectionHom g (tensorObj N E) h (tmul n e)) =
      tmul (pullbackSectionHom g N h n) (pullbackSectionHom g E h e) :=
  (res_app (tensorPullback g N E) h _).symm.trans
    ((congrArg ((tensorObj _ _).res h) (tensorPullback_pullbackSec g n e)).trans (res_tmul h _ _))

/-- The sections of a tensor product with a line bundle that has a generator `e` are the products
with `e`, each once. -/
theorem IsGenerator.bijective_tmul_right {U : X.Opens} {e : Γ(E, U)} (he : IsGenerator E e)
    (hE : E.IsQuasicoherent) : Function.Bijective fun n : Γ(N, U) => Modules.tmul n e := by
  have hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  have hb (P : X.Modules) : Function.Bijective (pullbackSectionHom U.ι P hU) :=
    bijective_pullbackSectionHom (by simp) hU le_top
  have := Checks.ModulePullback.isIso_tensorPullback U.ι N E
  have : IsIso ((tensorPullback U.ι N E).app ⊤) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  refine (Function.Bijective.of_comp_iff'
    ((ConcreteCategory.bijective_of_isIso ((tensorPullback U.ι N E).app ⊤)).comp (hb _)) _).1 ?_
  convert (bijective_tmul_right_of_isGenerator (he.pullbackSection_of_le U.ι hE hU)).comp (hb N)
    using 1
  exact funext fun n => tensorPullback_pullbackSectionHom U.ι hU n e

end Scheme.Modules

namespace StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L D : StackModule π}

/-- The inverse image of a product is the product of the inverse images. -/
theorem pullSection_tmul {a b : Y} (f : a ⟶ b) {U : (π.obj b).left.Opens}
    {W : (π.obj a).left.Opens} (h : W ≤ (π.map f).left ⁻¹ᵁ U) (l : Γ(L.obj b, U))
    (d : Γ(D.obj b, U)) : (L.tensor D).pullSection f h (tmul l d) =
      tmul (L.pullSection f h l) (D.pullSection f h d) :=
  (congrArg ((tensorMap (L.map f) (D.map f)).app W)
    (tensorPullback_pullbackSectionHom (π.map f).left h l d)).trans (tensorMap_app_tmul _ _ _ _)

section Hom

variable {X : Over B} {q : ∀ y, π.obj y ⟶ X} {hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a}
  {N E : X.left.Modules} [N.IsQuasicoherent] [E.IsQuasicoherent] [(tensorObj N E).IsQuasicoherent]
  (c : ofQuasicoherent q hq N ⟶ L) (j : ofQuasicoherent q hq E ⟶ D)

/-- The map `q^*(N ⊗ E) ⟶ L ⊗ D` given by maps `q^*N ⟶ L` and `q^*E ⟶ D`. -/
def tensorHom : ofQuasicoherent q hq (tensorObj N E) ⟶ L.tensor D where
  app y := tensorPullback (q y).left N E ≫ tensorMap (c.app y) (j.app y)
  naturality f :=
    (FurtherNotions.TensorComparison.map_tensorPullback_tensorMap (left_map_comp @hq f)
      ((c.naturality f).trans (Category.assoc _ _ _))
      ((j.naturality f).trans (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm

/-- The map takes the inverse image of a product to the product of the images. -/
theorem tensorHom_app_tmul {V : X.left.Opens} (y : Y) {W : (π.obj y).left.Opens}
    (h : W ≤ (q y).left ⁻¹ᵁ V) (n : Γ(N, V)) (e : Γ(E, V)) :
    ((tensorHom c j).app y).app W (pullbackSectionHom (q y).left (tensorObj N E) h (tmul n e)) =
      tmul ((c.app y).app W (pullbackSectionHom (q y).left N h n))
        ((j.app y).app W (pullbackSectionHom (q y).left E h e)) :=
  (congrArg ((tensorMap (c.app y) (j.app y)).app W)
    (tensorPullback_pullbackSectionHom (q y).left h n e)).trans (tensorMap_app_tmul _ _ _ _)

end Hom

variable {M : Cocone π} {N E : M.pt.left.Modules} [N.IsQuasicoherent]
  {c : ofQuasicoherent M.ι.app M.w N ⟶ L}

/-- Images of sections commute with restriction. -/
theorem res_app_pullbackSectionHom {V W : M.pt.left.Opens} (h : W ≤ V) (s : Γ(N, V)) (y : Y) :
    (L.obj y).res ((toPoint M y).preimage_mono h)
        ((c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl s)) =
      (c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl (N.res h s)) :=
  (res_app (c.app y) _ _).trans (congrArg ((c.app y).app _)
    ((res_pullbackSection N _ _ s).trans (pullbackSection_res N _ h s).symm))

/-- The images of a section agree along the maps of families. -/
theorem pullSection_app_pullbackSectionHom {V : M.pt.left.Opens} (s : Γ(N, V)) {a b : Y}
    (f : a ⟶ b) : L.pullSection f (preimage_toPoint_le V f)
        ((c.app b).app _ (pullbackSectionHom (toPoint M b) N le_rfl s)) =
      (c.app a).app _ (pullbackSectionHom (toPoint M a) N le_rfl s) :=
  (restrictLE_app c _ _).trans (congrArg ((c.app a).app _)
    (restrictLE_ofQuasicoherent (q := M.ι.app) M.w N le_rfl _ le_rfl s))

/-- A module is the direct image if this holds near every point. -/
theorem isDirectImage_of_forall_exists (hc : ∀ x, ∃ U : M.pt.left.Opens, x ∈ U ∧ ∀ V ≤ U,
    ∀ σ : ∀ y, Γ(L.obj y, toPoint M y ⁻¹ᵁ V),
      (∀ ⦃a b : Y⦄ (f : a ⟶ b), L.pullSection f (preimage_toPoint_le V f) (σ b) = σ a) →
        ∃! s : Γ(N, V), ∀ y, (c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl s) = σ y) :
    IsDirectImage c := by
  choose U hxU hU using hc
  have huniq {V : M.pt.left.Opens} {s s' : Γ(N, V)} (h : ∀ y,
      (c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl s) =
        (c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl s')) : s = s' :=
    eq_of_nhds_res_eq fun x hx => ⟨U x ⊓ V, inf_le_right, ⟨hxU x, hx⟩,
      (hU x _ inf_le_left _ fun a b f => pullSection_app_pullbackSectionHom (c := c)
        (N.res inf_le_right s) f).unique (fun _ => rfl) fun y => by
          rw [← res_app_pullbackSectionHom, ← res_app_pullbackSectionHom, h]⟩
  intro V σ hσ
  have hres (x : V) := hU x (U x ⊓ V) inf_le_left
    (fun y => (L.obj y).res ((toPoint M y).preimage_mono inf_le_right) (σ y)) fun a b f => by
      rw [pullSection_res, ← hσ f, res_pullSection]
  choose s hs _ using hres
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
    (fun x : V => U x ⊓ V) V (fun x => homOfLE inf_le_right)
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU x, hx⟩) s fun x x' => huniq fun y => by
      refine (res_app_pullbackSectionHom inf_le_left (s x) y).symm.trans (Eq.trans ?_
        (res_app_pullbackSectionHom inf_le_right (s x') y))
      rw [hs x y, hs x' y, res_res, res_res]
  have h1 (y : Y) : (c.app y).app _ (pullbackSectionHom (toPoint M y) N le_rfl g) = σ y :=
    eq_of_nhds_res_eq fun t ht => by
      let x : V := ⟨toPoint M y t, ht⟩
      refine ⟨toPoint M y ⁻¹ᵁ (U x ⊓ V), (toPoint M y).preimage_mono inf_le_right,
        ⟨hxU x, ht⟩, ?_⟩
      exact (res_app_pullbackSectionHom inf_le_right g y).trans ((congrArg (fun s => (c.app y).app _
        (pullbackSectionHom (toPoint M y) N le_rfl s)) (hg x)).trans (hs x y))
  exact ⟨g, h1, fun s' h' => huniq fun y => (h' y).trans (h1 y).symm⟩

namespace IsDirectImage

/-- Isomorphic modules have the same direct image. -/
theorem comp_iso (hc : IsDirectImage c) (i : L ≅ D) : IsDirectImage (c ≫ i.hom) := fun V σ hσ => by
  have h1 (y : Y) (x : Γ(L.obj y, toPoint M y ⁻¹ᵁ V)) :
      (i.hom.app y).app _ x = σ y ↔ x = (i.inv.app y).app _ (σ y) :=
    ⟨fun h => h ▸ congr(($(i.hom_inv_id).app y).app _ x).symm,
      fun h => h ▸ congr(($(i.inv_hom_id).app y).app _ (σ y))⟩
  obtain ⟨s, hs, hs'⟩ := hc V (fun y => (i.inv.app y).app _ (σ y)) fun a b f =>
    (restrictLE_app i.inv _ _).trans (congrArg ((i.inv.app a).app _) (hσ f))
  exact ⟨s, fun y => (h1 y _).2 (hs y), fun s' h' => hs' s' fun y => (h1 y _).1 (h' y)⟩

variable [E.IsQuasicoherent] [(tensorObj N E).IsQuasicoherent]

/-- **The projection formula.** Let `N` be the direct image of `L`, and let `D` be the inverse image
of a line bundle `E`. Then `N ⊗ E` is the direct image of `L ⊗ D`. -/
theorem tensorHom (hc : IsDirectImage c) (hE : E.IsInvertible)
    (j : ofQuasicoherent M.ι.app M.w E ≅ D) : IsDirectImage (tensorHom c j.hom) := by
  refine isDirectImage_of_forall_exists fun x => ?_
  obtain ⟨U, hxU, e, he⟩ := hE.exists_isGenerator x
  refine ⟨U, hxU, fun V hV σ hσ => ?_⟩
  replace he := he.res hV
  let d (y : Y) : Γ(D.obj y, toPoint M y ⁻¹ᵁ V) :=
    (j.hom.app y).app _ (pullbackSectionHom (toPoint M y) E le_rfl (E.res hV e))
  have hb (y : Y) : Function.Bijective fun l : Γ(L.obj y, toPoint M y ⁻¹ᵁ V) => tmul l (d y) :=
    have : IsIso (j.hom.app y) := (isoApp j y).isIso_hom
    IsGenerator.bijective_tmul_right (IsGenerator.map (M := (ofQuasicoherent M.ι.app M.w E).obj y)
      (he.pullbackSection _ ‹_›) (j.hom.app y)) (D.isQuasicoherent y)
  choose τ hτ using fun y => (hb y).2 (σ y)
  dsimp only at hτ
  obtain ⟨n, hn, hn'⟩ := hc V τ fun a b f => (hb a).1 (by
    dsimp only
    rw [hτ, ← hσ f, ← hτ, pullSection_tmul]
    exact congrArg _ (pullSection_app_pullbackSectionHom (c := j.hom) _ f).symm)
  refine ⟨tmul n (E.res hV e), fun y => ?_, fun s hs => ?_⟩
  · exact (tensorHom_app_tmul c j.hom y le_rfl n _).trans ((congrArg (tmul · _) (hn y)).trans (hτ y))
  · obtain ⟨n', rfl⟩ := (he.bijective_tmul_right ‹_›).2 s
    exact congrArg (tmul · _) (hn' n' fun y => (hb y).1
      ((tensorHom_app_tmul c j.hom y le_rfl n' _).symm.trans ((hs y).trans (hτ y).symm)))

/-- **Direct images of powers.** Let `L` be a line bundle on a stack, and let the inverse image of
the line bundle `E` on the scheme be the power `L^d` on a substack. If `N` is the direct image of
`L^h` from the substack, then `N ⊗ E^n` is that of `L^(h + n d)`. -/
theorem exists_tensorPow {k : Type u} [Field k] {π : Y ⥤ Over (Spec (CommRingCat.of k))}
    {L : StackModule π} (hL : L.IsLineBundle) {P : ObjectProperty Y} {M : Cocone (P.ι ⋙ π)}
    {N E : M.pt.left.Modules} [N.IsQuasicoherent] (hE : E.IsInvertible) {h d : ℕ}
    {c : ofQuasicoherent M.ι.app M.w N ⟶ (L.tensorPow h).pullback P.ι} (hc : IsDirectImage c)
    (j : ofScheme M.ι.app M.w E ≅ (L.tensorPow d).pullback P.ι) (n : ℕ)
    [(tensorObj N (tensorPower E n)).IsQuasicoherent] :
    ∃ c' : ofQuasicoherent M.ι.app M.w (tensorObj N (tensorPower E n)) ⟶
      (L.tensorPow (h + n * d)).pullback P.ι, IsDirectImage c' := by
  have hn := isInvertible_tensorPower hE n
  have := hn.isQuasicoherent
  obtain ⟨e₂⟩ := nonempty_ofScheme_tensorPower M.w hE n
  obtain ⟨e₃⟩ := nonempty_tensorPow_iso_pullback (hL.tensorPow d) j n
  obtain ⟨i⟩ : Nonempty (((L.tensorPow h).pullback P.ι).tensor
      (((L.tensorPow d).tensorPow n).pullback P.ι) ≅ (L.tensorPow (h + n * d)).pullback P.ι) := by
    have h₁ := (hL.tensorPow h).pullback_coherent P.ι
    have h₂ := ((hL.tensorPow d).tensorPow n).pullback_coherent P.ι
    refine ((h₁.tensor h₂).class_eq_iff ((hL.tensorPow (h + n * d)).pullback_coherent P.ι)).1
      ((IsLineBundle.class_eq_mul _ h₁ h₂ (Iso.refl _)).trans ?_)
    rw [← map_pullback_class (hL.tensorPow h), ← map_pullback_class ((hL.tensorPow d).tensorPow n),
      ← map_pullback_class (hL.tensorPow _), ← map_mul, (hL.tensorPow d).class_tensorPow,
      hL.class_tensorPow, hL.class_tensorPow, hL.class_tensorPow, ← pow_mul, ← pow_add, mul_comm d]
  exact ⟨_, (hc.tensorHom hn
    (eqToIso (ofScheme_eq M.ι.app M.w _).symm ≪≫ e₂ ≪≫ e₃)).comp_iso i⟩

end IsDirectImage

end StackModule

end AlgebraicGeometry
