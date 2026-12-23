/-
Complexes that triangulate decorated curves are modelled on the defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Induction
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Isomorphisms
import Canon.Lemmas.DefectTQFT.Bord.Relabel
import Canon.Lemmas.DefectTQFT.SmoothBord.ConePart
import Canon.Lemmas.DefectTQFT.SmoothBord.CurveLinks
import Canon.Lemmas.DefectTQFT.SmoothBord.PointVertex

/-!
# Triangulated decorated curves

Let the defect data `D` of dimension one triangulate the system `F` of adjacency maps.  A complex
that has the labels and the orientation of a neighbourhood that `F` allows is modelled on `D`.

## Main result

* `DefectTQFT.StratifiedComplex.isModelledAt_of_isOpenPart_curve`
-/

open Filter OrientedStratified
open FurtherTheory.PointDefects

universe u

namespace DefectTQFT.StratifiedComplex

variable {D : DefectData.{u} 1} {F : (adjacencyLevel.{u} 1).Maps D.Label}
  {P : StratifiedComplex D.Label 0} {T : Decorated fullSpace D.Label (Euc 1)} {f : Euc 1 → P.Space}
  {z : Euc 1} {v : ℕ}

/-- **The vertices of triangulated decorated curves** are modelled on the defect data. -/
theorem isModelledAt_of_isOpenPart_curve (hF : D.IsTriangulationOf F)
    (hT : T ∈ (adjacencyLevel 1).models F) (hf : P.IsOpenPart T.toStratification T.label f)
    (hv : (f z).1 = Pi.single v 1) : IsModelledAt D.adjacency P v := by
  obtain ⟨e, he, hz⟩ := T.orientation.exists_mem_source z
  have hi : ((e z).2 : Fin 1 → ℝ) ∈ interior (fullSpace 1) := by simp [fullSpace]
  have hPv : P.label {v} = some (T.label z) := by
    rw [← hf.labelAt_eq z, labelAt, support_eq_singleton hv]
  obtain ⟨⟨i, u⟩, hzu⟩ : ∃ y, T.label z = y := ⟨_, rfl⟩
  rw [hzu] at hPv
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · -- a point
    rcases hT with ⟨T', -, rfl⟩ | ⟨a, ε, S, hS, rfl⟩
    · exact absurd (congrArg Sigma.fst hzu) (Fin.succ_ne_zero _)
    obtain rfl : z = 0 := by
      by_contra hz0
      have h1 : (S.1.cone a ε).label z = _ := dif_neg hz0
      exact Fin.succ_ne_zero _ (congrArg Sigma.fst (h1.symm.trans hzu))
    replace hPv := hf.label_apex hv
    obtain ⟨Q, M, h, hQ, hM, hh⟩ := hF.2 a ε
    obtain ⟨k, hk⟩ := SphereClass.mk_eq_mk_iff.1 (hM.trans hS.symm)
    -- the cone over the complex of the defect data
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (raise Q).reverse.vertexFinset
    rw [mem_vertexFinset] at hb
    let K : StratifiedComplex D.Label 0 := coneOver (raise Q).reverse b ⟨0, a⟩ (Nat.zero_le _)
    have hK : K.link b = (raise Q).reverse := link_coneOver hb _ _
    obtain ⟨f', -, hf'0, hf'⟩ := exists_isOpenPart_cone (P := K) (v := b) (if_pos rfl)
      (hK ▸ .refl _) (hh.trans_isIsoAt hk) S.2.2.2.1 S.2.2.1 one_pos
    have e₁ := equivalent_link_of_isOriented hf.isOpenEmbedding hf'.isOpenEmbedding
      (hf.isOriented he) (hf'.isOriented he) hz hi hv hf'0 (.of_forall fun y => by
        rw [hf.labelAt_eq, hf'.labelAt_eq]
        rfl)
    exact isModelledAt_of_equivalent_reverse hPv (hf.orient_apex hv ▸ hQ) (hK ▸ e₁)
  · -- a point of a region
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hz1 : z ∈ T.stratum 1 := by simpa [hzu] using T.mem_stratum z
    refine ⟨⟨1, u⟩, 1, hPv, Nat.zero_le _, .inl ⟨rfl, fun h => absurd h one_ne_zero,
      equivalent_link_of_region hf.isOpenEmbedding (hf.isOriented he) hz hi hv ?_⟩⟩
    rw [← map_nhds_subtype_coe_eq_nhds hz1 (T.isOpen_stratum_self.mem_nhds hz1), eventually_map]
    filter_upwards [(T.isLocallyConstant 1).eventually_eq ⟨z, hz1⟩] with y hy
    rw [hf.labelAt_eq, hy, hzu]
    rfl

end DefectTQFT.StratifiedComplex
