/-
Tests for the linear map induced by a diffeomorphism under a topological quantum field theory.
-/
import Canon.Bordism.InducedMap
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.Colouring

/-!
# Tests for the map induced by a diffeomorphism

* The map of the identity is the identity, the map of a composite is the composite of the
  maps, and the map of the inverse is the inverse: every induced map is bijective.
* The induced maps are natural: for bordisms `W : M → N` and `W' : M' → N'` and
  diffeomorphisms `f : M → M'` and `g : N → N'` that extend to an identification of `W` with
  `W'`, the square of `F(W)`, `F(W')`, `f_*` and `g_*` commutes; relabelling the outgoing end
  of a bordism along `g` composes its map with `g_*`; morphisms of theories commute with the
  induced maps.
* The diffeomorphism that exchanges the two parts of a disjoint union induces the exchange of
  the two tensor factors.
* In a two-dimensional theory every orientation-preserving diffeomorphism of the circle
  induces the identity.
* In the colouring theory the induced map is the transport of functions along the bijection of
  colourings given by the diffeomorphism; for the exchange of two circles and two colours it
  is not the identity.
* The induced map follows the diffeomorphism and not its inverse: the cyclic exchange of three
  circles, which carries the first circle to the third, sends the function that tests the
  colour of the first circle to the test of the third circle, not of the second.
-/

namespace BordismB.InducedMapSanity

open scoped Manifold ContDiff TensorProduct

open CategoryTheory MonoidalCategory TQFT ClosedOrientedManifold

universe u

section General

variable {n : ℕ} {k : Type u} [Field k] (F : TQFT n (ModuleCat.{u} k))
  {M M' M'' N N' : ClosedOrientedManifold n}

/-- The induced map is the image of the class of the bordism attached to the diffeomorphism,
the cylinder over `M` with its outgoing end read through `h`. -/
theorem inducedMap_eq_map_mk (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) :
    F.inducedMap h hh = (F.map (X := M) (Y := M') (Hom.mk ((cylinder M).relabelOut h hh))).hom :=
  rfl

/-- The map induced by the identity diffeomorphism is the identity. -/
theorem inducedMap_refl (M : ClosedOrientedManifold n) :
    F.inducedMap (Diffeomorph.refl (𝓡 n) M.carrier ∞) (preserves_refl M) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom (F.map_id M)

/-- The map induced by a composite of diffeomorphisms is the composite of the induced maps. -/
theorem inducedMap_trans (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M''.carrier)
    (hg : M'.orientation.Preserves M''.orientation g) :
    F.inducedMap (h.trans g) (preserves_trans hh hg) = F.inducedMap g hg ∘ₗ F.inducedMap h hh := by
  have e : (Hom.ofDiffeo (h.trans g) (preserves_trans hh hg) : M ⟶ M'') =
      ((Hom.ofDiffeo h hh : M ⟶ M') ≫ (Hom.ofDiffeo g hg : M' ⟶ M'') : M ⟶ M'') :=
    (Hom.ofDiffeo_comp_ofDiffeo h hh g hg).symm
  unfold inducedMap
  rw [e, F.map_comp]
  rfl

/-- The induced map depends on the diffeomorphism through its values only. -/
theorem inducedMap_congr {h h' : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier}
    (hh : M.orientation.Preserves M'.orientation h)
    (hh' : M.orientation.Preserves M'.orientation h') (H : ∀ x, h x = h' x) :
    F.inducedMap h hh = F.inducedMap h' hh' := by
  unfold inducedMap
  rw [Hom.ofDiffeo_congr hh hh' H]

/-- The map induced by the inverse of a diffeomorphism is a left inverse of the induced map. -/
theorem inducedMap_symm_comp (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) :
    F.inducedMap h.symm (preserves_symm h hh) ∘ₗ F.inducedMap h hh = LinearMap.id := by
  rw [← inducedMap_trans F h hh h.symm (preserves_symm h hh), ← inducedMap_refl F M]
  exact inducedMap_congr F _ _ fun x => h.symm_apply_apply x

/-- The map induced by the inverse of a diffeomorphism is a right inverse of the induced
map. -/
theorem inducedMap_comp_symm (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) :
    F.inducedMap h hh ∘ₗ F.inducedMap h.symm (preserves_symm h hh) = LinearMap.id := by
  have hh'' : M.orientation.Preserves M'.orientation h.symm.symm := hh
  rw [← inducedMap_congr F hh'' hh fun _ => rfl,
    ← inducedMap_trans F h.symm (preserves_symm h hh) h.symm.symm hh'', ← inducedMap_refl F M']
  exact inducedMap_congr F _ _ fun x => h.apply_symm_apply x

/-- Every induced map is bijective. -/
theorem bijective_inducedMap (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) : Function.Bijective (F.inducedMap h hh) :=
  ⟨Function.LeftInverse.injective fun x =>
      LinearMap.congr_fun (inducedMap_symm_comp F h hh) x,
    Function.RightInverse.surjective fun y =>
      LinearMap.congr_fun (inducedMap_comp_symm F h hh) y⟩

/-- Relabelling the outgoing end of a bordism along a diffeomorphism `g` composes the map of
the bordism with the map induced by `g`. -/
theorem map_mk_relabelOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) :
    (F.map (X := M) (Y := N') (Hom.mk (W.relabelOut g hg))).hom =
      F.inducedMap g hg ∘ₗ (F.map (X := M) (Y := N) (Hom.mk W)).hom := by
  have e : (Hom.mk (W.relabelOut g hg) : M ⟶ N') =
      ((Hom.mk W : M ⟶ N) ≫ (Hom.ofDiffeo g hg : N ⟶ N') : M ⟶ N') :=
    (Hom.mk_comp_ofDiffeo W g hg).symm
  rw [e, F.map_comp]
  rfl

/-- Naturality of the induced maps with respect to bordisms.  Let `W` be a bordism from `M` to
`N` and `W'` one from `M'` to `N'`, and let `f : M → M'` and `g : N → N'` be
orientation-preserving diffeomorphisms such that `W` with its outgoing end read through `g` is
equivalent to `W'` with its incoming end read through `f`: an identification of `W` with `W'`
restricts to `f` and `g` on the two ends.  Then `g_* ∘ F(W) = F(W') ∘ f_*`. -/
theorem inducedMap_comp_map_mk {W : BordismB M N} {W' : BordismB M' N'}
    {f : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier} {hf : M.orientation.Preserves M'.orientation f}
    {g : N.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N'.carrier} {hg : N.orientation.Preserves N'.orientation g}
    (H : (W.relabelOut g hg).Equiv (W'.relabelIn f hf)) :
    F.inducedMap g hg ∘ₗ (F.map (X := M) (Y := N) (Hom.mk W)).hom =
      (F.map (X := M') (Y := N') (Hom.mk W')).hom ∘ₗ F.inducedMap f hf := by
  have e : ((Hom.mk W : M ⟶ N) ≫ (Hom.ofDiffeo g hg : N ⟶ N') : M ⟶ N') =
      ((Hom.ofDiffeo f hf : M ⟶ M') ≫ (Hom.mk W' : M' ⟶ N') : M ⟶ N') :=
    Hom.mk_comp_ofDiffeo_eq H
  have e' := congrArg (fun φ => (F.map φ).hom) e
  simp only [F.map_comp] at e'
  exact e'

/-- A morphism of theories commutes with the induced maps. -/
theorem app_comp_inducedMap {G : TQFT n (ModuleCat.{u} k)} (η : F ⟶ G)
    (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) :
    (η.hom.hom.app M').hom ∘ₗ F.inducedMap h hh =
      G.inducedMap h hh ∘ₗ (η.hom.hom.app M).hom :=
  congrArg ModuleCat.Hom.hom (η.hom.hom.naturality (Hom.ofDiffeo h hh : M ⟶ M'))

/-- The diffeomorphism `s : M ⊔ M' → M' ⊔ M` that exchanges the two parts of a disjoint union
induces the exchange of the tensor factors: `s_*` sends the element of `F(M ⊔ M')` that
corresponds to `x ⊗ y` to the element of `F(M' ⊔ M)` that corresponds to `y ⊗ x`. -/
theorem inducedMap_sumComm (M M' : ClosedOrientedManifold n) (x : F.obj M) (y : F.obj M') :
    F.inducedMap (sumComm M M') (preserves_sumComm M M')
        ((Functor.LaxMonoidal.μ F.toFunctor M M').hom (x ⊗ₜ[k] y)) =
      (Functor.LaxMonoidal.μ F.toFunctor M' M).hom (y ⊗ₜ[k] x) := by
  have e := congrArg (fun φ => φ.hom (x ⊗ₜ[k] y))
    (Functor.LaxBraided.braided (F := F.toFunctor) M M')
  have e' : (F.map (β_ M M').hom).hom
      ((Functor.LaxMonoidal.μ F.toFunctor M M').hom (x ⊗ₜ[k] y)) =
        (Functor.LaxMonoidal.μ F.toFunctor M' M).hom
          ((β_ (F.obj M) (F.obj M')).hom.hom (x ⊗ₜ[k] y)) := e
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply] at e'
  exact e'

end General

/-- In a two-dimensional theory every orientation-preserving diffeomorphism of the circle
induces the identity: such a diffeomorphism is isotopic to the identity, and the induced map
depends on the mapping cylinder only. -/
theorem inducedMap_circle {k : Type u} [Field k] (F : TQFT 1 (ModuleCat.{u} k))
    (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d) :
    F.inducedMap d hd = LinearMap.id := by
  unfold inducedMap
  rw [Hom.ofDiffeo_circle d hd]
  exact congrArg ModuleCat.Hom.hom (F.map_id circle)

/-! ### The colouring theory -/

/-- In the colouring theory with a finite set `κ` of colours, whose value on a manifold is the
space of functions on its colourings, the locally constant maps to `κ`, the map induced by a
diffeomorphism `h : M → M'` is the transport of functions: it sends `f` to the function whose
value at a colouring `ψ` of `M'` is `f (ψ ∘ h)`. -/
theorem inducedMap_colouringTQFT {n : ℕ} {k : Type u} [Field k] (κ : Type) [Finite κ]
    {M M' : ClosedOrientedManifold n} (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) (f : LocallyConstant M.carrier κ → k)
    (ψ : LocallyConstant M'.carrier κ) :
    ((colouringTQFT k κ n).inducedMap h hh : (LocallyConstant M.carrier κ → k) →
      LocallyConstant M'.carrier κ → k) f ψ = f (ψ.comap ⟨h, h.continuous⟩) := by
  have e : (colouringTQFT k κ n).inducedMap h hh =
      Colouring.pushforward k κ ⟨h, h.continuous⟩ := Colouring.colourMap_ofDiffeo h hh
  rw [e]
  rfl

/-- The induced map remembers the diffeomorphism: in the colouring theory with two colours
over the rational numbers, the map induced by the exchange of two circles is not the
identity. -/
theorem exists_inducedMap_sumComm_ne_id :
    ∃ F : TQFT 1 (ModuleCat.{0} ℚ),
      F.inducedMap (sumComm circle circle) (preserves_sumComm circle circle) ≠ LinearMap.id := by
  refine ⟨colouringTQFT ℚ Bool 1, fun H => ?_⟩
  let ψ : LocallyConstant (circle.sum circle).carrier Bool :=
    (LocallyConstant.sumEquiv circle.carrier circle.carrier Bool).symm
      (LocallyConstant.const _ true, LocallyConstant.const _ false)
  let f : LocallyConstant (circle.sum circle).carrier Bool → ℚ :=
    fun c => if c (Sum.inl (1 : Circle)) = true then 1 else 0
  have h1 := inducedMap_colouringTQFT (k := ℚ) Bool (sumComm circle circle)
    (preserves_sumComm circle circle) f ψ
  rw [H] at h1
  have h2 : f ψ = 1 := if_pos rfl
  have h3 : f (ψ.comap ⟨sumComm circle circle, (sumComm circle circle).continuous⟩) = 0 :=
    if_neg (by decide)
  rw [h3] at h1
  exact one_ne_zero (h2.symm.trans h1)

/-! ### The direction of the induced map -/

/-- Three circles. -/
noncomputable abbrev threeCircles : ClosedOrientedManifold 1 := circle.sum (circle.sum circle)

/-- The cyclic exchange of three circles: it carries the first circle to the third, the third to
the second and the second to the first. -/
noncomputable def cycle : threeCircles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ threeCircles.carrier :=
  (sumComm circle (circle.sum circle)).trans (sumAssoc circle circle circle)

/-- The cyclic exchange of three circles preserves the orientation. -/
theorem preserves_cycle : threeCircles.orientation.Preserves threeCircles.orientation cycle :=
  preserves_trans (preserves_sumComm circle (circle.sum circle))
    (preserves_sumAssoc circle circle circle)

/-- The induced map follows the diffeomorphism, not its inverse.  The cyclic exchange of three
circles carries the point `x` of the first circle to the point `x` of the third.  In the
colouring theory with two colours over the rational numbers, the map that it induces sends the
function that is `1` on the colourings that are `true` at `x` on the first circle to the
function that is `1` on the colourings that are `true` at `x` on the third circle; the inverse
exchange would give the second circle. -/
theorem inducedMap_cycle (x : circle.carrier) (ψ : LocallyConstant threeCircles.carrier Bool) :
    ((colouringTQFT ℚ Bool 1).inducedMap cycle preserves_cycle :
        (LocallyConstant threeCircles.carrier Bool → ℚ) →
          LocallyConstant threeCircles.carrier Bool → ℚ)
      (fun c => if c (Sum.inl x) = true then 1 else 0) ψ =
      if ψ (Sum.inr (Sum.inr x)) = true then 1 else 0 := by
  rw [inducedMap_colouringTQFT]
  rfl

end BordismB.InducedMapSanity
