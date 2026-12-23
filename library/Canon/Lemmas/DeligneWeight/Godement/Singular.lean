/-
Godement's resolutions of the presheaves of singular cochains.
-/
import Canon.Lemmas.DeligneWeight.Godement.Flasque
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Resolution
import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Singular cochains and Godement's resolution

On a space whose open sets are paracompact, Godement's resolutions of the presheaves of singular
cochains are exact on sections, and cochains whose germs are zero do not change the cohomology.  On
a locally contractible space the cochains resolve the constant presheaf on stalks.

## Main results

* `ComparisonTheorems.DeligneWeight.hasPrimitives_cochainPresheaf`.
* `ComparisonTheorems.DeligneWeight.isStalkExact_zero_constantPresheafHom`,
  `ComparisonTheorems.DeligneWeight.isStalkExact_constantPresheafHom`,
  `ComparisonTheorems.DeligneWeight.isStalkExact_cochainPresheafD`.
-/

open AlgebraicTopology CategoryTheory FarTopology.CochainSheaf Opposite TopologicalSpace
  TopCat.Presheaf Topology

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {X : TopCat.{0}} {n : ℕ} {U : Opens X}

/-- The germs of a cochain of an open set. -/
abbrev cochainGerms (U : Opens X) : singularCochain U ℚ n →ₗ[ℚ]
    (discontinuous (cochainPresheaf ℚ X n)).obj (op U) :=
  ((toDiscontinuous (cochainPresheaf ℚ X n)).app (op U)).hom

/-- The germs of a restricted cochain. -/
theorem cochainGerms_cochainRes {W : Opens X} (h : W ≤ U) (a : singularCochain U ℚ n) :
    cochainGerms W (cochainRes ℚ h a) =
      (discontinuous (cochainPresheaf ℚ X n)).map (homOfLE h).op (cochainGerms U a) :=
  NatTrans.naturality_apply (toDiscontinuous (cochainPresheaf ℚ X n)) (homOfLE h).op a

/-- The germs of a coboundary. -/
theorem cochainGerms_singularCoboundary (a : singularCochain U ℚ n) :
    cochainGerms U (singularCoboundary ℚ U ℚ n a) =
      (discontinuousMap (cochainPresheafD ℚ X n)).app (op U) (cochainGerms U a) :=
  congrArg (fun φ => φ.app (op U) a) (comp_toDiscontinuous (cochainPresheafD ℚ X n))

/-- Two cochains give the same section of the sheaf of cochains exactly when they have the same
germs. -/
theorem toSection_eq_iff {a b : singularCochain U ℚ n} :
    toSection ℚ U a = toSection ℚ U b ↔ cochainGerms U a = cochainGerms U b := by
  refine ⟨fun h => funext fun x => ?_, fun h => eq_of_locally_eq fun x hx => ?_⟩
  · obtain ⟨W, hW, hxW, he⟩ := exists_cochainRes_eq h x.2
    have := congrFun (congrArg (cochainGerms W) he) ⟨x.1, hxW⟩
    rwa [cochainGerms_cochainRes, cochainGerms_cochainRes] at this
  · obtain ⟨W, hxW, i, j, he⟩ :=
      germ_eq (cochainPresheaf ℚ X n) x hx hx a b (congrFun h ⟨x, hx⟩)
    exact ⟨W, i.le, hxW, (toSection_cochainRes i.le a).symm.trans <|
      (congrArg (toSection ℚ W) he).trans (toSection_cochainRes j.le b)⟩

/-- A cochain gives the zero section of the sheaf of cochains exactly when its germs are zero. -/
theorem toSection_eq_zero_iff_germs {a : singularCochain U ℚ n} :
    toSection ℚ U a = 0 ↔ cochainGerms U a = 0 := by
  rw [← map_zero (toSection ℚ U), toSection_eq_iff, map_zero]

section Paracompact

variable [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)

include hX

/-- Each section of the sheaf of singular cochains over an open set comes from a cochain of the
space. -/
theorem hasPrimitives_cochainPresheaf (n : ℕ) : HasPrimitives (cochainPresheaf ℚ X n) 0 := by
  intro W t ht
  let S := cochainPresheaf ℚ X n
  choose V hV hxV a ha using fun x : W =>
    (isStalkExact_godementCoboundary S 0).exists_restrict_eq ht x.2
  have hg {V' : Opens X} (x : W) (h : V' ≤ V x) : cochainGerms V' (cochainRes ℚ h (a x)) =
      (discontinuous S).map (homOfLE (h.trans (hV x))).op t :=
    (cochainGerms_cochainRes h (a x)).trans (congrArg ((discontinuous S).map (homOfLE h).op) (ha x))
  obtain ⟨s, hs, -⟩ := (cochainSheaf ℚ X n).existsUnique_gluing' V W (fun x => homOfLE (hV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) (fun x => toSection ℚ (V x) (a x))
    fun x y => (toSection_cochainRes inf_le_left (a x)).symm.trans <|
      (toSection_eq_iff.2 ((hg x inf_le_left).trans (hg y inf_le_right).symm)).trans
        (toSection_cochainRes inf_le_right (a y))
  have := hX W
  obtain ⟨b, rfl⟩ := toSection_surjective s
  obtain ⟨c, rfl⟩ := cochainRes_surjective le_top b
  refine ⟨c, funext fun x => ?_⟩
  have := (toSection_eq_iff.1 ((toSection_cochainRes (hV x) _).trans (hs x))).trans (ha x)
  exact congrFun ((cochainGerms_cochainRes (hV x) _).symm.trans this) ⟨x.1, hxV x⟩

/-- A cochain whose coboundary has zero germs has the germs of a cocycle. -/
theorem exists_cochainGerms_eq {a : singularCochain U ℚ n}
    (ha : cochainGerms U (singularCoboundary ℚ U ℚ n a) = 0) :
    ∃ b, singularCoboundary ℚ U ℚ n b = 0 ∧ cochainGerms U b = cochainGerms U a := by
  have := hX U
  obtain ⟨b, hb⟩ := exists_cocycle_of_diff_eq_zero (toSection ℚ U a)
    ((diff_toSection ℚ X a).trans (toSection_eq_zero_iff_germs.2 ha))
  exact ⟨b.1, b.2, toSection_eq_iff.1 hb⟩

end Paracompact

/-- A cocycle whose germs are zero is a coboundary. -/
theorem mem_singularCoboundaries_of_germs {a : singularCochain U ℚ n}
    (ha : singularCoboundary ℚ U ℚ n a = 0) (h : cochainGerms U a = 0) :
    a ∈ singularCoboundariesB ℚ U ℚ n :=
  mem_singularCoboundaries_of_isVanishingOnSmall ha (toSection_eq_zero_iff_germs.2 h)

/-! ### Locally contractible spaces -/

/-- In a locally contractible space each neighbourhood of a point contains an open one whose
inclusion is homotopic to a constant map. -/
theorem exists_nullhomotopic_incl (hX : LocallyContractibleSpace X) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧ (incl hW).Nullhomotopic := by
  obtain ⟨V, hVU, hV, h⟩ := hX x U (U.isOpen.mem_nhds hx)
  exact ⟨⟨interior V, isOpen_interior⟩, interior_subset.trans hVU, mem_interior_iff_mem_nhds.2 hV,
    h.comp_left (.inclusion interior_subset)⟩

variable (X) in
/-- The presheaves of singular cochains are a complex. -/
theorem cochainPresheafD_comp (q : ℕ) : cochainPresheafD ℚ X q ≫ cochainPresheafD ℚ X (q + 1) = 0 :=
  NatTrans.ext <| funext fun U =>
    ModuleCat.hom_ext (singularCoboundary_comp_singularCoboundary ℚ U.unop ℚ q)

/-- Constants are cocycles. -/
theorem constantPresheafHom_comp : constantPresheafHom ℚ X ≫ cochainPresheafD ℚ X 0 = 0 :=
  NatTrans.ext <| funext fun U => ModuleCat.hom_ext <| LinearMap.ext fun c => funext fun σ =>
    (singularCoboundary_zero_apply ℚ U.unop ℚ _ σ).trans (sub_self c)

variable (X) in
/-- A constant that is zero as a cochain near a point is zero. -/
theorem isStalkExact_zero_constantPresheafHom :
    IsStalkExact (0 : constantPresheaf X ⟶ constantPresheaf X) (constantPresheafHom ℚ X) :=
  isStalkExact_of_exists Limits.zero_comp fun U _ hs x hx =>
    ⟨U, le_rfl, hx, 0, (congrFun hs (SingularSimplex.vertexAt (⟨x, hx⟩ : U))).symm⟩

/-- In a locally contractible space a cocycle of degree `0` is constant near each point. -/
theorem isStalkExact_constantPresheafHom (hX : LocallyContractibleSpace X) :
    IsStalkExact (constantPresheafHom ℚ X) (cochainPresheafD ℚ X 0) :=
  isStalkExact_of_exists constantPresheafHom_comp fun U s hs x hx => by
    obtain ⟨W, hW, hxW, y, ⟨H⟩⟩ := exists_nullhomotopic_incl hX hx
    have h := sub_eq_zero.1 (mem_singularCoboundaries_zero_iff.1
      (singularCochainMap_sub_mem_singularCoboundaries ℚ ℚ 0 H ⟨s, hs⟩))
    exact ⟨W, hW, hxW, (s : singularCochain U ℚ 0) (SingularSimplex.vertexAt y), Eq.trans
      (funext fun σ => congrArg (s : singularCochain U ℚ 0)
        (SingularSimplex.ofMap_toMap (singularSimplexMap 0 (.const W y) σ))) h.symm⟩

/-- In a locally contractible space a cocycle of positive degree is a coboundary near each point. -/
theorem isStalkExact_cochainPresheafD (hX : LocallyContractibleSpace X) (n : ℕ) :
    IsStalkExact (cochainPresheafD ℚ X n) (cochainPresheafD ℚ X (n + 1)) :=
  isStalkExact_of_exists (cochainPresheafD_comp X n) fun U s hs x hx => by
    obtain ⟨W, hW, hxW, y, ⟨H⟩⟩ := exists_nullhomotopic_incl hX hx
    have h := singularCohomologyB.map_eq_of_homotopy ℚ ℚ (n + 1) H
    rw [singularCohomologyB.map_const ℚ ℚ n.succ_ne_zero y] at h
    exact ⟨W, hW, hxW, mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      (LinearMap.congr_fun h (Submodule.Quotient.mk ⟨s, hs⟩)))⟩

end ComparisonTheorems.DeligneWeight
