import Canon.AlgebraicGeometry.Morphisms.Smooth
import Canon.Lemmas.ComplementaryLemmas.MinimalSurface.PowerSeries
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Extension of rational maps to affine schemes

On a regular integral scheme a function on a nonempty open subset extends if it has roots of
arbitrarily high degree. So a morphism from an open subscheme to an affine scheme extends if the
functions in its image are sums of such functions and of functions which extend.
-/

universe u

open CategoryTheory Limits Opposite

namespace ComplementaryLemmas.MinimalSurface

open AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A morphism with the rational map of a partial map restricts to it. -/
theorem comp_eq_of_toRationalMap_eq [IsReduced Y] [X.IsSeparated] (e : Y.PartialMap X) (g : Y ⟶ X)
    (h : g.toRationalMap = e.toRationalMap) : e.domain.ι ≫ g = e.hom := by
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := Scheme.PartialMap.toRationalMap_eq_iff.1 h.symm
  have := Opens.isDominant_homOfLE hW hWl
  refine ext_of_isDominant_of_isSeparated (terminal.from X) (terminal.hom_ext _ _)
    (Y.homOfLE hWl) ?_
  simp only [Scheme.PartialMap.restrict_hom] at hWe
  rw [hWe, Scheme.homOfLE_ι_assoc]
  change W.ι ≫ g = Y.homOfLE le_top ≫ (⊤ : Y.Opens).ι ≫ g
  rw [Scheme.homOfLE_ι_assoc]

/-- A morphism which restricts to a partial map has its rational map. -/
theorem toRationalMap_eq_of_comp_eq (e : Y.PartialMap X) (g : Y ⟶ X) (h : e.domain.ι ≫ g = e.hom) :
    g.toRationalMap = e.toRationalMap := by
  refine Scheme.PartialMap.toRationalMap_eq_iff.2 ⟨e.domain, e.dense_domain, le_top, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, ← h]
  change Y.homOfLE le_top ≫ (⊤ : Y.Opens).ι ≫ g = _
  rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]

/-- The rational function of a restricted section. -/
theorem germToFunctionField_map [IsIntegral Y] {U V : Y.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (s : Γ(Y, U)) : Y.germToFunctionField V (Y.presheaf.map (homOfLE h).op s) =
      Y.germToFunctionField U s :=
  Y.presheaf.germ_res_apply _ _ _ _

/-- A section over a nonempty open subset of a regular integral scheme extends to the scheme if it has
roots of arbitrarily high degree. -/
theorem exists_map_eq_of_forall_pow [IsIntegral Y] [Y.IsRegular] (U : Y.Opens) [Nonempty U]
    (s : Γ(Y, U)) (h : ∀ n : ℕ, ∃ m > n, ∃ w, w ^ m = s) :
    ∃ t : Γ(Y, ⊤), Y.presheaf.map (homOfLE le_top).op t = s := by
  have H (y : Y) : ∃ (V : Y.Opens) (_ : y ∈ V) (_ : Nonempty V) (t : Γ(Y, V)),
      Y.germToFunctionField V t = Y.germToFunctionField U s := by
    have := Scheme.IsRegular.isRegularLocalRing_stalk y
    have := IsRegularLocalRing.isRegularRing (Y.presheaf.stalk y)
    have := IsRegularLocalRing.uniqueFactorizationMonoid (Y.presheaf.stalk y)
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_forall_pow (A := Y.presheaf.stalk y)
      (u := Y.germToFunctionField U s) fun n => by
        obtain ⟨m, hm, w, rfl⟩ := h n
        exact ⟨m, hm, Y.germToFunctionField U w, (map_pow _ _ _).symm⟩
    obtain ⟨V, hy, t, rfl⟩ := Y.presheaf.exists_germ_eq a
    exact ⟨V, hy, ⟨y, hy⟩, t, by rw [← ha]; exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).symm⟩
  choose V hyV hV t ht using H
  obtain ⟨r, hr, -⟩ : ∃! r : Γ(Y, ⊤), ∀ y, Y.presheaf.map (homOfLE le_top).op r = t y :=
    Y.sheaf.existsUnique_gluing' V ⊤ (fun y => homOfLE le_top)
    (fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyV y⟩) t fun y z => by
      obtain ⟨x, hx⟩ : ((V y ⊓ V z : Y.Opens) : Set Y).Nonempty :=
        nonempty_preirreducible_inter (V y).2 (V z).2 ⟨y, hyV y⟩ ⟨z, hyV z⟩
      have : Nonempty (V y ⊓ V z : Y.Opens) := ⟨x, hx⟩
      apply Y.germToFunctionField_injective (V y ⊓ V z)
      exact (germToFunctionField_map inf_le_left (t y)).trans
        ((ht y).trans ((ht z).symm.trans (germToFunctionField_map inf_le_right (t z)).symm))
  refine ⟨r, Y.germToFunctionField_injective U ?_⟩
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : Nonempty (⊤ : Y.Opens) := ⟨y, trivial⟩
  rw [germToFunctionField_map, ← ht y, ← hr y, germToFunctionField_map]

/-- A function on a nonempty open subscheme of a regular integral scheme extends if it has roots of
arbitrarily high degree. -/
theorem exists_appTop_eq_of_forall_pow [IsIntegral Y] [Y.IsRegular] (U : Y.Opens) [Nonempty U]
    (s : Γ(U, ⊤)) (h : ∀ n : ℕ, ∃ m > n, ∃ w, w ^ m = s) : ∃ t : Γ(Y, ⊤), U.ι.appTop t = s := by
  obtain ⟨y⟩ : Nonempty U := inferInstance
  have : Nonempty (U.ι ''ᵁ ⊤ : Y.Opens) := ⟨y.1, ⟨y, trivial, rfl⟩⟩
  obtain ⟨t, ht⟩ := exists_map_eq_of_forall_pow (U.ι ''ᵁ ⊤) s h
  exact ⟨t, by rw [Scheme.Opens.ι_appTop]; exact ht⟩

/-- A morphism to an affine scheme from a nonempty open subscheme of an integral scheme extends if the
functions in its image do. -/
theorem exists_comp_eq_of_forall [IsIntegral Y] {R : CommRingCat.{u}} (U : Y.Opens) [Nonempty U]
    (f : U.toScheme ⟶ Spec R)
    (h : ∀ r, ∃ t : Γ(Y, ⊤), U.ι.appTop t = f.appTop ((Scheme.ΓSpecIso R).inv r)) :
    ∃ g : Y ⟶ Spec R, U.ι ≫ g = f := by
  have hinj : Function.Injective U.ι.appTop := by
    obtain ⟨y⟩ : Nonempty U := inferInstance
    have : Nonempty (U.ι ''ᵁ ⊤ : Y.Opens) := ⟨y.1, ⟨y, trivial, rfl⟩⟩
    have : Nonempty (⊤ : Y.Opens) := ⟨y.1, trivial⟩
    rw [Scheme.Opens.ι_appTop]
    intro a b hab
    exact Y.germToFunctionField_injective ⊤ ((germToFunctionField_map le_top a).symm.trans
      (congr(Y.germToFunctionField (U.ι ''ᵁ ⊤) $hab).trans (germToFunctionField_map le_top b)))
  choose φ hφ using h
  let ψ : R ⟶ Γ(Y, ⊤) := CommRingCat.ofHom
    { toFun := φ
      map_one' := hinj (by rw [hφ, map_one, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hφ, hφ, hφ, map_mul, map_mul])
      map_zero' := hinj (by rw [hφ, map_zero, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hφ, hφ, hφ, map_add, map_add]) }
  refine ⟨Y.toSpecΓ ≫ Spec.map ψ, ext_of_isAffine ?_⟩
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality, Category.assoc, Iso.inv_hom_id_assoc]
  ext r
  exact hφ r

end ComplementaryLemmas.MinimalSurface
