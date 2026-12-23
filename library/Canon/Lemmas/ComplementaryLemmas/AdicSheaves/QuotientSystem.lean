import Canon.AlgebraicGeometry.Perverse.Adic.Sheaf
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Constant adic systems of sheaves

A module `M` over a ring with an ideal `I` gives the projective system of the modules `M ⧸ Iⁿ⁺¹M`.
The constant sheaves with these values form an adic system on every site with a terminal object.

## Main definitions

* `ComplementaryLemmas.AdicSheaves.quotientSystem`: the modules `M ⧸ Iⁿ⁺¹M`.

## Main results

* `ComplementaryLemmas.AdicSheaves.idealAdicSystems_constantSheaf`: their constant sheaves form an adic
  system.
* `ComplementaryLemmas.AdicSheaves.faithful_constantSheaf`: on a site with a point the functor of constant
  sheaves is faithful.
-/

universe w v u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas.AdicSheaves

variable {R : Type w} [CommRing R] (I : Ideal R)

omit I in
/-- Maps of quotients commute with further quotients. -/
theorem mapQ_comp_factor {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (g : M →ₗ[R] N) {p p' : Submodule R M} {q q' : Submodule R N} (hp : p ≤ p') (hq : q ≤ q')
    (h : p ≤ q.comap g) (h' : p' ≤ q'.comap g) :
    (Submodule.mapQ p' q' g h').comp (Submodule.factor hp) =
      (Submodule.factor hq).comp (Submodule.mapQ p q g h) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The projective system of the modules `M ⧸ Iⁿ⁺¹M` of one module `M`. -/
@[simps]
def quotientLevels (M : ModuleCat.{w} R) : ℕᵒᵖ ⥤ ModuleCat.{w} R where
  obj n := ModuleCat.of R (M ⧸ (I ^ (n.unop + 1) • ⊤ : Submodule R M))
  map f := ModuleCat.ofHom
    (Submodule.factor (Submodule.pow_smul_top_le I M (Nat.add_le_add_right f.unop.le 1)))
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (Submodule.factor_comp_mk le_rfl))
  map_comp f g := ModuleCat.hom_ext
    (Submodule.factor_comp (Submodule.pow_smul_top_le I M (Nat.add_le_add_right f.unop.le 1))
      (Submodule.pow_smul_top_le I M (Nat.add_le_add_right g.unop.le 1))).symm

/-- A linear map gives a map of the projective systems. -/
@[simps]
def quotientMap {M N : ModuleCat.{w} R} (g : M ⟶ N) : quotientLevels I M ⟶ quotientLevels I N where
  app n := ModuleCat.ofHom (Submodule.mapQ _ _ g.hom
    (Submodule.smul_top_le_comap_smul_top (I ^ (n.unop + 1)) g.hom))
  naturality n m f := ModuleCat.hom_ext (mapQ_comp_factor _
    (Submodule.pow_smul_top_le I M (Nat.add_le_add_right f.unop.le 1))
    (Submodule.pow_smul_top_le I N (Nat.add_le_add_right f.unop.le 1))
    (Submodule.smul_top_le_comap_smul_top (I ^ (n.unop + 1)) g.hom)
    (Submodule.smul_top_le_comap_smul_top (I ^ (m.unop + 1)) g.hom))

/-- The projective system of the modules `M ⧸ Iⁿ⁺¹M`. -/
def quotientSystem : ModuleCat.{w} R ⥤ ℕᵒᵖ ⥤ ModuleCat.{w} R where
  obj := quotientLevels I
  map := quotientMap I
  map_id M := by
    ext n : 2
    simp only [quotientMap_app, NatTrans.id_app]
    exact ModuleCat.hom_ext (Submodule.mapQ_id _)
  map_comp f g := by
    ext n : 2
    simp only [quotientMap_app, NatTrans.comp_app]
    exact ModuleCat.hom_ext (Submodule.mapQ_comp _ _ _ f.hom g.hom
      (Submodule.smul_top_le_comap_smul_top _ _) (Submodule.smul_top_le_comap_smul_top _ _))

section Site

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (ModuleCat.{w} R)] {T : C} (hT : IsTerminal T)

include hT

/-- A map of modules that is the quotient by `𝔞M` gives the quotient by `𝔞` of constant sheaves. -/
theorem isQuotientByIdeal_constantSheaf {M N : ModuleCat.{w} R} {t : M ⟶ N} (𝔞 : Ideal R)
    (hs : Function.Surjective t) (hk : LinearMap.ker t.hom = 𝔞 • ⊤) :
    Sheaf.IsQuotientByIdeal 𝔞 ((constantSheaf J (ModuleCat.{w} R)).map t) := by
  let e {M : ModuleCat.{w} R} {H : Sheaf J (ModuleCat.{w} R)} :=
    (constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv M H
  have he {M : ModuleCat.{w} R} {H : Sheaf J (ModuleCat.{w} R)}
      (g : (constantSheaf J (ModuleCat.{w} R)).obj M ⟶ H) (a : R) : e (a • g) = a • e g := by
    simp only [e, Adjunction.homEquiv_unit]
    exact Linear.comp_smul _ _ _ _ a (g.hom.app (op T))
  have ht {M N : ModuleCat.{w} R} {H : Sheaf J (ModuleCat.{w} R)} (t : M ⟶ N)
      (g : (constantSheaf J (ModuleCat.{w} R)).obj N ⟶ H) :
      e ((constantSheaf J (ModuleCat.{w} R)).map t ≫ g) = t ≫ e g :=
    (constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv_naturality_left t g
  have hz (a : R) (ha : a ∈ 𝔞) : a • t = 0 := by
    ext x
    have : a • x ∈ LinearMap.ker t.hom := hk ▸ Submodule.smul_mem_smul ha trivial
    exact (t.hom.map_smul a x).symm.trans this
  have h0 {M : ModuleCat.{w} R} {H : Sheaf J (ModuleCat.{w} R)} :
      e (0 : (constantSheaf J (ModuleCat.{w} R)).obj M ⟶ H) = 0 := by
    simpa using he (0 : (constantSheaf J (ModuleCat.{w} R)).obj M ⟶ H) 0
  refine ⟨fun a ha => e.injective ?_, fun H g hg => ?_⟩
  · rw [Sheaf.homMk_smul_id_comp, he, ← Category.comp_id ((constantSheaf J _).map t), ht, h0,
      ← Linear.smul_comp, hz a ha, zero_comp]
  · have hg' : LinearMap.ker t.hom ≤ LinearMap.ker (e g).hom := by
      rw [hk, Submodule.smul_le]
      intro a ha x _
      have h1 : a • e g = 0 := by rw [← he, ← Sheaf.homMk_smul_id_comp, hg a ha, h0]
      exact ((e g).hom.map_smul a x).trans (congrArg (fun φ => φ.hom x) h1)
    let h := ((LinearMap.ker t.hom).liftQ (e g).hom hg').comp
      (t.hom.quotKerEquivOfSurjective hs).symm.toLinearMap
    have hh : t ≫ ModuleCat.ofHom h = e g := by
      ext x
      have : (t.hom.quotKerEquivOfSurjective hs).symm (t x) = Submodule.Quotient.mk x :=
        (LinearEquiv.symm_apply_eq _).2 rfl
      exact congrArg ((LinearMap.ker t.hom).liftQ (e g).hom hg') this
    have : Epi t := (ModuleCat.epi_iff_surjective t).2 hs
    refine ⟨e.symm (ModuleCat.ofHom h), e.injective ?_, fun h' hh' => e.injective ?_⟩
    · rw [ht, Equiv.apply_symm_apply, hh]
    · rw [Equiv.apply_symm_apply, ← cancel_epi t, ← ht, hh', hh]

/-- The constant sheaves with values `M ⧸ Iⁿ⁺¹M` form an adic system. -/
theorem idealAdicSystems_constantSheaf (M : ModuleCat.{w} R) :
    idealAdicSystems J I ((quotientSystem I).obj M ⋙ constantSheaf J (ModuleCat.{w} R)) := by
  intro n
  have h := Submodule.pow_smul_top_le I M (Nat.add_le_add_right n.le_succ 1)
  refine isQuotientByIdeal_constantSheaf J hT _ (Submodule.factor_surjective h) ?_
  change LinearMap.ker (Submodule.factor h) = _
  rw [Submodule.factor, Submodule.mapQ, Submodule.ker_liftQ, LinearMap.comp_id, Submodule.ker_mkQ,
    Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rfl

omit hT in
/-- On a site with a point and a terminal object, constant sheaves are a faithful functor. -/
theorem faithful_constantSheaf (Φ : GrothendieckTopology.Point.{w} J) (hT : IsTerminal T) :
    (constantSheaf J (ModuleCat.{w} R)).Faithful where
  map_injective {M N f g} h := by
    let e {M : ModuleCat.{w} R} := (constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv M
      (Φ.skyscraperSheaf N)
    let d : N ⟶ ((sheafSections J (ModuleCat.{w} R)).obj (op T)).obj (Φ.skyscraperSheaf N) :=
      Pi.lift fun _ : Φ.fiber.obj T => 𝟙 N
    have hd (f : M ⟶ N) : (constantSheaf J (ModuleCat.{w} R)).map f ≫ e.symm d = e.symm (f ≫ d) :=
      ((constantSheafAdj J (ModuleCat.{w} R) hT).homEquiv_naturality_left_symm f d).symm
    have h' : f ≫ d = g ≫ d := e.symm.injective (by rw [← hd, ← hd, h])
    obtain ⟨X, x⟩ := Φ.isCofiltered.nonempty.some
    let π : ((sheafSections J (ModuleCat.{w} R)).obj (op T)).obj (Φ.skyscraperSheaf N) ⟶ N :=
      Pi.π (fun _ : Φ.fiber.obj T => N) (Φ.fiber.map (hT.from X) x)
    have hπ : d ≫ π = 𝟙 N := Pi.lift_π _ _
    rw [← Category.comp_id f, ← Category.comp_id g, ← hπ, reassoc_of% h']

end Site

end ComplementaryLemmas.AdicSheaves
