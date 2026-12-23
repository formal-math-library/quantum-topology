/-
A flat torus of the coned space as an inner torus of the manifold, with the group of its classes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Flat
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.TorusCoordinates
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedExact
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SurfaceClasses
import Canon.Lemmas.NormalSurfaces.Closing.TwoSided
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Flat tori in space

Cocycles of the coned gluing are exact, so flat coordinates have sides and their surface has a
collar below any level above it.  In the manifold this is an open product in space, so a connected
surface is orientable and, of Euler characteristic zero, a torus.  When the coordinates develop the
torus is injective, as the collapse is homotopic to the identification with the manifold, and the
translations that keep a class of lifted flags form its group.

## Main results

* `LowDimensionalTopology.Tower.exists_flatCollar_in`: the collar in the manifold.
* `LowDimensionalTopology.Tower.nonempty_homeomorph_flatTorus`: the torus.
* `LowDimensionalTopology.Tower.exists_flatTorus`: **the inner torus and the group of a class**.

This file contains auxiliary lemmas only.
-/

open Set Topology NormalSurfaces NormalSurface TetrahedralGluing FlagSurface NormalSurfaces.Haken
open Port (IsPLManifoldSet)
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space) {y : Fin (conedTets hK).card × Fin 10 → ℕ}
  (hy : IsFlatCoordinates (conedGluing hK hX) y) {b : ℝ}
  (hS : ∀ z ∈ flatSurface y (conedGluing hK hX), apexWeight hK hX z < b)
  (e : {z // apexWeight hK hX z ≤ b} ≃ₜ K.space)

include hy in
/-- **The collar of a flat surface in the manifold**: an open product in space, off the frontier,
that is the identification on the surface. -/
theorem exists_flatCollar_in (hfr : ∀ z, (e z : E3) ∈ frontier K.space ↔ apexWeight hK hX z = b) :
    ∃ c : flatSurface y (conedGluing hK hX) × ℝ → K.space, IsOpenEmbedding c ∧
      IsOpenEmbedding (fun q => (c q : E3)) ∧
        ∀ z, c (z, 0) = e ⟨z.1, (hS z z.2).le⟩ := by
  classical
  set g := conedGluing hK hX
  set S := flatSurface y g
  have ho : octagonCount y = 0 := by simp [octagonCount, hy.octagon]
  obtain ⟨ν, hν⟩ := isCoorientable_of_exact hy.compatible ho
    (isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin
      (isEdgeCocycle_edgeParity ((g.solvesAll_matchingEquations_iff y).2 hy.matching)))
  obtain ⟨hc0, -, hz0⟩ := hy.isOpenEmbedding_flatCollar hν (η := 1 / 4) (by norm_num) (by norm_num)
  set W : Set g.space := {z | apexWeight hK hX z < b}
  have hcont : Continuous (apexWeight hK hX) := continuous_vertexSum hK hX _
  have hW : IsOpen W := isOpen_lt hcont continuous_const
  have : CompactSpace S := NormalSurfaces.compactSpace_of_hasPieceCoordinates
    (Retriangulate.hasPieceCoordinates_flatSurface hy) fun t => by simp [hy.octagon]
  obtain ⟨U, V, -, hV, hUu, hV0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0 : ℝ))) (hW.preimage hc0.continuous) (by
      rintro ⟨z, r⟩ ⟨-, rfl : r = 0⟩
      show apexWeight hK hX _ < b
      rw [hz0]
      exact hS _ z.2)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  have hheight : IsOpenEmbedding (collarHeight r) :=
    (Homeomorph.mulLeft₀ r hr.ne').isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  let c₁ : S × ℝ → g.space := fun q => flatCollar g y ν (1 / 4) (q.1, collarHeight r q.2)
  have hc₁ : IsOpenEmbedding c₁ :=
    hc0.comp (IsOpenEmbedding.id.prodMap hheight)
  have hc₁W : ∀ q, c₁ q ∈ W := fun q => hUV (show (q.1, collarHeight r q.2) ∈ U ×ˢ V from
    ⟨hUu (mem_univ _), hrV (by simpa using abs_collarHeight_lt hr q.2)⟩)
  let c₂ : S × ℝ → {z // apexWeight hK hX z ≤ b} := fun q => ⟨c₁ q, (hc₁W q).le⟩
  have hc₂ : IsOpenEmbedding c₂ := by
    refine ⟨IsEmbedding.of_comp (hc₁.continuous.subtype_mk _) continuous_subtype_val
      hc₁.isEmbedding, ?_⟩
    convert hc₁.isOpen_range.preimage
      (continuous_subtype_val (p := fun z => apexWeight hK hX z ≤ b))
    ext z
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  have hc₃ : IsOpenEmbedding (e ∘ c₂) := e.isOpenEmbedding.comp hc₂
  refine ⟨e ∘ c₂, hc₃, ⟨IsEmbedding.subtypeVal.comp hc₃.isEmbedding, ?_⟩, fun z => ?_⟩
  · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hc₃.isOpen_range
    have hin : ∀ q, ((e ∘ c₂) q : E3) ∈ interior K.space := fun q => by
      rw [← self_sdiff_frontier]
      exact ⟨((e ∘ c₂) q).2, fun h => (hc₁W q).ne ((hfr (c₂ q)).1 h)⟩
    convert hO.inter (isOpen_interior (s := K.space)) using 1
    ext w
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨hOe.superset (mem_range_self q), hin q⟩
    · rintro ⟨hw, hw'⟩
      obtain ⟨q, hq⟩ := hOe.subset (show (⟨w, interior_subset hw'⟩ : K.space) ∈ _ from hw)
      exact ⟨q, congrArg Subtype.val hq⟩
  · refine congrArg e (Subtype.ext ?_)
    show flatCollar g y ν (1 / 4) (z, collarHeight r 0) = z
    rw [show collarHeight r 0 = 0 by simp [collarHeight, orderIsoIooNegOneOne, Set.codRestrict],
      hz0]

include hy in
/-- **A connected flat surface of Euler characteristic zero is a torus** once it has an open
product in space. -/
theorem nonempty_homeomorph_flatTorus (hcon : (conedGluing hK hX).IsConnectedCoordinates y)
    (hchi : (conedGluing hK hX).HasEulerCharacteristic y 0)
    {c : flatSurface y (conedGluing hK hX) × ℝ → E3} (hc : IsOpenEmbedding c) :
    Nonempty (flatSurface y (conedGluing hK hX) ≃ₜ Circle × Circle) := by
  have h := Retriangulate.hasPieceCoordinates_flatSurface hy
  have hoct : ∀ t, ∑ o : Fin 3, y (t, o.natAdd 7) ≤ 1 := fun t => by simp [hy.octagon]
  have hconn := isConnected_of_hasPieceCoordinates h hcon hoct
  have : Nonempty (flatSurface y (conedGluing hK hX)) := hconn.nonempty.to_subtype
  have hemb : IsEmbedding fun z : flatSurface y (conedGluing hK hX) => c (z, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  have : T2Space (flatSurface y (conedGluing hK hX)) := hemb.t2Space
  have : SecondCountableTopology (flatSurface y (conedGluing hK hX)) :=
    hemb.isInducing.secondCountableTopology
  have hint : Canon.manifoldInterior 2 (flatSurface y (conedGluing hK hX)) = univ :=
    eq_univ_of_forall fun z => by
      obtain ⟨f, hf⟩ := exists_planeChart_of_hasPieceCoordinates h z
      exact ⟨f.symm.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, hf, mem_univ _⟩
  exact nonempty_homeomorph_torus_of_hasPieceCoordinates h (hasNoReversedEdge_conedGluing hK hX)
    hoct hconn
    (Canon.isOrientableManifold_two_of_prod_real
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint)
      (Canon.isOrientableManifold_euclideanSpace.of_isOpenEmbedding hc)) hchi

variable [PathConnectedSpace K.space] (x₀ : K.space)

include hy hS in
/-- **A flat torus is an inner torus, and the translations that keep a class are its group.** -/
theorem exists_flatTorus (hcon : (conedGluing hK hX).IsConnectedCoordinates y)
    (hD : FlagMove.Develops (endPerm y) (sidePerm y) ((conedGluing hK hX).sheetPerm hy.matching)
      fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face))
    (hκ : ∀ f, conedTranslation hK hX x₀ f *
      conedTranslation hK hX x₀ ((conedGluing hK hX).partner f) = 1)
    (hchi : (conedGluing hK hX).HasEulerCharacteristic y 0) (hb1 : b < 1)
    (hfr : ∀ z, (e z : E3) ∈ frontier K.space ↔ apexWeight hK hX z = b)
    (hH : ∃ H : ℝ × (conedGluing hK hX).space → E3,
      ContinuousOn H (Icc 0 1 ×ˢ {z | apexWeight hK hX z ≤ b}) ∧
      MapsTo H (Icc 0 1 ×ˢ {z | apexWeight hK hX z ≤ b}) K.space ∧
      ∀ z : {z // apexWeight hK hX z ≤ b}, H (0, z) = e z ∧ H (1, z) = collapsePoint hK hX z) :
    Nonempty (flatSurface y (conedGluing hK hX) ≃ₜ Circle × Circle) ∧
      IsInnerTorus (e '' (Subtype.val ⁻¹' flatSurface y (conedGluing hK hX)) : Set K.space) ∧
      ∀ (ψ : CellFlag (liftCoordinates (FundamentalGroup K.space x₀) y))
        (L : Subgroup (FundamentalGroup K.space x₀)),
        (∀ a, a ∈ L ↔ Carried.wallSetoid hy.matching hκ ψ (translate a ψ)) →
        ∃ (p : (e '' (Subtype.val ⁻¹' flatSurface y (conedGluing hK hX)) : Set K.space))
          (r : Path (p : K.space) x₀),
          L = (map (⟨Subtype.val, continuous_subtype_val⟩ :
            C((e '' (Subtype.val ⁻¹' flatSurface y (conedGluing hK hX)) : Set K.space), K.space))
              p).range.map (fundamentalGroupMulEquivOfPath r).toMonoidHom := by
  classical
  set S := flatSurface y (conedGluing hK hX)
  set F : Set K.space := e '' (Subtype.val ⁻¹' S)
  obtain ⟨c, hc, hcE, hc0⟩ := exists_flatCollar_in hK hX hy hS e hfr
  obtain ⟨eT⟩ := nonempty_homeomorph_flatTorus hK hX hy hcon hchi hcE
  refine ⟨⟨eT⟩, ?_⟩
  have hSV : S ⊆ apexFree hK hX := fun z hz => ((hS z hz).trans hb1).ne
  let eF : S ≃ₜ F :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans <|
      Homeomorph.setCongr <| Subset.antisymm
        (by rintro _ ⟨z, rfl⟩; exact ⟨⟨z.1, (hS z z.2).le⟩, z.2, (hc0 z).symm⟩)
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz⟩, hc0 ⟨z.1, hz⟩⟩)
  let ιF : C(F, K.space) := ⟨Subtype.val, continuous_subtype_val⟩
  let f₀ : C(S, K.space) := ιF.comp (eF : C(S, F))
  let i : C(S, apexFree hK hX) := ⟨Set.inclusion hSV, continuous_inclusion hSV⟩
  let f₁ : C(S, K.space) := (conedCollapse hK hX).comp i
  have hf₀ : ∀ z, (f₀ z : E3) = e ⟨z.1, (hS z z.2).le⟩ := fun z => congrArg Subtype.val (hc0 z)
  obtain ⟨H, hHc, hHm, hHe⟩ := hH
  have hmem : ∀ q : unitInterval × S,
      ((q.1 : ℝ), (q.2 : (conedGluing hK hX).space)) ∈
        Icc (0 : ℝ) 1 ×ˢ {z | apexWeight hK hX z ≤ b} :=
    fun q => ⟨q.1.2, (hS _ q.2.2).le⟩
  let G : f₀.Homotopy f₁ :=
    { toFun := fun q => ⟨H ((q.1 : ℝ), (q.2 : (conedGluing hK hX).space)), hHm (hmem q)⟩
      continuous_toFun := (hHc.comp_continuous (by fun_prop) hmem).subtype_mk _
      map_zero_left := fun z => Subtype.ext ((hHe ⟨z.1, (hS z z.2).le⟩).1.trans (hf₀ z).symm)
      map_one_left := fun z => Subtype.ext (hHe ⟨z.1, (hS z z.2).le⟩).2 }
  have hbij := fun p => FundamentalGroup.map_homeomorph_bijective eF p
  have hcomp : ∀ p a, map f₀ p a = map ιF (eF p) (map (eF : C(S, F)) p a) :=
    fun p a => FundamentalGroup.map_comp_apply ιF (eF : C(S, F)) p a
  have hinj : ∀ p, Function.Injective (map f₁ p) := fun p a a' h => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a')
    obtain rfl : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := hγ.symm
    obtain rfl : a' = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := hγ'.symm
    have hh : (γ.map f₁.continuous).Homotopic (γ'.map f₁.continuous) :=
      Path.Homotopic.Quotient.exact h
    have heq : ((conedTransport hK hX x₀).comap i).toFun γ =
        ((conedTransport hK hX x₀).comap i).toFun γ' := basedClass_homotopic x₀ hh
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (homotopic_of_toFun_eq (Retriangulate.hasPieceCoordinates_flatSurface hy) hcon
        (fun t => by simp [hy.octagon]) hy.matching
        (fun t z z' δ u w ρ hρ => followsInTetrahedra_conedPlace hK hX x₀ t δ
          (ρ.map i.continuous) hρ)
        (fun f z hz hin => differsByTranslations_conedPlace hK hX x₀ f z hz (hSV hin)) hD heq))
  refine ⟨⟨⟨c ∘ eT.symm.prodCongr (Homeomorph.refl ℝ),
    hc.comp (eT.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, ?_, ?_⟩, fun p a a' h => ?_⟩,
    fun ψ L hL => ?_⟩
  · rintro _ ⟨q, rfl⟩
    have : Nonempty (S × ℝ) := ⟨((eT.symm q.1), 0)⟩
    exact ⟨(hc.toOpenPartialHomeomorph c).symm.trans (hcE.toOpenPartialHomeomorph _),
      by simp⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨⟨_, (hS _ (eT.symm q).2).le⟩, (eT.symm q).2, (hc0 _).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨eT ⟨z.1, hz⟩, ?_⟩
      show c (eT.symm (eT _), 0) = _
      rw [eT.symm_apply_apply, hc0]
  · obtain ⟨p, rfl⟩ := eF.surjective p
    obtain ⟨u, rfl⟩ := (hbij p).2 a
    obtain ⟨u', rfl⟩ := (hbij p).2 a'
    refine congrArg _ (hinj p ?_)
    rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt G,
      FundamentalGroup.map_eq_mulEquivOfPath_evalAt G, hcomp, hcomp]
    exact congrArg _ h
  set z : S := ⟨_, liftedEnd_mem hy hSV ψ⟩
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (liftedValue (conedPlace hK hX x₀) ψ))
  set v := liftedValue (conedPlace hK hX x₀) ψ
  set s := PathConnectedSpace.somePath x₀ (f₁ z)
  refine ⟨eF z, ((G.evalAt z).trans s.symm).trans l, ?_⟩
  have hval : ∀ γ : Path z z,
      fundamentalGroupMulEquivOfPath (((G.evalAt z).trans s.symm).trans l)
        (map f₀ z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm))) =
      v * (conedTransport hK hX x₀).toFun (γ.map i.continuous) * v⁻¹ := fun γ => by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      ← FundamentalGroup.map_eq_mulEquivOfPath_evalAt G,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hl,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm, MulAut.conj_apply]
    refine congrArg (fun w => v * w * v⁻¹) ?_
    rw [show FundamentalGroup.toPath (map f₁ z (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ.symm))) = Path.Homotopic.Quotient.mk (γ.symm.map f₁.continuous)
      from rfl, ← Path.map_symm]
    rfl
  ext a
  rw [hL, wallSetoid_translate_iff hy hSV (followsInTetrahedra_conedPlace hK hX x₀)
    (differsByTranslations_conedPlace hK hX x₀) hκ]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨_, ⟨_, (hcomp z _).symm⟩, (hval γ).trans ?_⟩
    exact mul_inv_eq_iff_eq_mul.2 hγ
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (hbij z).2 w
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u)
    obtain rfl : u = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := hγ.symm
    refine ⟨γ.symm, ?_⟩
    have h := hval γ.symm
    rw [Path.symm_symm, hcomp] at h
    rw [MulEquiv.coe_toMonoidHom]
    exact eq_mul_inv_iff_mul_eq.1 h |>.symm

end LowDimensionalTopology.Tower
