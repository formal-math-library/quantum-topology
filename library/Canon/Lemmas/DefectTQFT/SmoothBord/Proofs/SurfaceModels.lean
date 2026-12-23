/-
Complexes that triangulate surfaces with smooth strata are modelled on defect data.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.LinkCone
import Canon.Lemmas.DefectTQFT.Bord.VertexSphere
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.SmoothBord.CircleLinks
import Canon.Lemmas.DefectTQFT.SmoothBord.ModelGerms

/-!
# Triangulated surfaces are modelled on defect data

Near a vertex a triangulated surface is a cone over the link of the vertex, and the surface
determines this link.  So a complex that triangulates a surface is modelled on defect data where the
surface has the neighbourhoods that the adjacency maps allow.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.label_eq_and_orient_eq`
* `DefectTQFT.StratifiedComplex.IsModelledAt.of_isOpenPart`
* `DefectTQFT.StratifiedComplex.isModelledAt_of_isOpenPart_surface`
-/

open Set SignedModel OrientedStratified
open FurtherTheory.PointDefects

universe u v

namespace DefectTQFT

/-- All data are those for the strata of positive dimension of data without labels of points. -/
theorem DefectData.exists_tail_eq {n : ℕ} (D : DefectData.{u} n) :
    ∃ D' : DefectData.{u} (n + 1), tail D' = D := by
  obtain ⟨L, a, hn, he⟩ := D
  obtain ⟨b, hn', he', rfl, -⟩ := DefectTQFT.exists_tail_eq (L := Fin.cons PEmpty L) (a := a)
    (hn := hn) (he := he) (fun x : PEmpty => x.elim) fun x => x.elim
  exact ⟨⟨_, b, hn', he'⟩, rfl⟩

namespace StratifiedComplex

/-- Two complexes with a common open part have the same label and the same sign at a common vertex
there. -/
theorem IsOpenPart.label_eq_and_orient_eq {n c d : ℕ} {L : Fin (n + 1) → Type v}
    {P Q : StratifiedComplex L c} {X : Type} [TopologicalSpace X] {S : Stratification fullSpace d X}
    {l : X → Σ i, L i} {f : X → P.Space} {g : X → Q.Space} (hf : P.IsOpenPart S l f)
    (hg : Q.IsOpenPart S l g) {x : X} {v w : ℕ} (hv : (f x).1 = Pi.single v 1)
    (hw : (g x).1 = Pi.single w 1) :
    P.label {v} = Q.label {w} ∧ (Q.IsTop {w} → P.orient {v} = Q.orient {w}) := by
  have hlab : P.label {v} = Q.label {w} := by
    rw [← support_eq_singleton hv, ← support_eq_singleton hw]
    exact (hf.labelAt_eq x).trans (hg.labelAt_eq x).symm
  refine ⟨hlab, fun hT => ?_⟩
  obtain ⟨h0, h1⟩ := hf.hasTopCoordinates (j := 0) (Finset.card_singleton v)
    (by rwa [IsTop, hlab]) (support_eq_singleton hv)
  obtain ⟨_, h2⟩ := hg.hasTopCoordinates (j := 0) (Finset.card_singleton w) hT
    (support_eq_singleton hw)
  exact MaximalAtlas.HasSign.unique (a := S.strataAtlas 0) (x := ⟨x, h0⟩)
    smoothGroupoid_le_degreeGroupoid h1 (MaximalAtlas.HasSign.congr (a := S.strataAtlas 0) h2
      (.of_forall fun _ => Subsingleton.elim _ _))

/-- **Surfaces near a vertex.**  If two complexes have a common open part that is an oriented
surface, and one is modelled on the defect data at a vertex there, then so is the other. -/
theorem IsModelledAt.of_isOpenPart {D : DefectData.{v} 3} {P Q : StratifiedComplex D.Label 1}
    {X : Type} [TopologicalSpace X] {S : Stratification fullSpace 2 X} {l : X → Σ i, D.Label i}
    {f : X → P.Space} {g : X → Q.Space} (hf : P.IsOpenPart S l f) (hg : Q.IsOpenPart S l g) {x : X}
    {v w : ℕ} (hv : (f x).1 = Pi.single v 1) (hw : (g x).1 = Pi.single w 1)
    (h : IsModelledAt D.adjacency Q w) : IsModelledAt D.adjacency P v := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  have hQ : IsDefectSphere D.adjacency (i := 1) (Q.link w) :=
    ⟨fun _ hw => isModelledAt_link h hw, h.exists_equivalent_underlying_link⟩
  obtain ⟨C'⟩ := exists_cyclicOrder hQ A.adjacency_surface
  obtain ⟨e, he, hxe⟩ := S.orientation.exists_mem_source x
  obtain ⟨C⟩ := nonempty_cyclicOrder_link hf.isOpenEmbedding (hf.isOriented he) hxe
    (by simp [fullSpace]) hv
  obtain ⟨hlab, hor⟩ := hf.label_eq_and_orient_eq hg hv hw
  have h1 := hf.isConeOn_link hv
  have h2 := hg.isConeOn_link hw
  refine h.of_equivalent hlab hor <|
    (h1.mono (h1.isOpen.inter h2.isOpen) ⟨h1.mem, h2.mem⟩ inter_subset_left).equivalent
      (h2.mono (h1.isOpen.inter h2.isOpen) ⟨h1.mem, h2.mem⟩ inter_subset_right) (fun y hy => ?_)
      C (C'.label_cases hQ.1 A.adjacency_surface)
  obtain ⟨j, hj, hyj⟩ := hf.mem_stratum y
  exact Fin.ext (by rw [← hj, S.stratum_unique hyj hy]; rfl)

/-- **Triangulated surfaces are modelled on the defect data.**  A complex of which a neighbourhood
that adjacency maps allow is an open part is modelled at the vertices there on the defect data that
triangulate these maps. -/
theorem isModelledAt_of_isOpenPart_surface {D : DefectData.{v} 2}
    {F : (adjacencyLevel.{v} 2).Maps D.Label} (hF : D.IsTriangulationOf F)
    {P : StratifiedComplex D.Label 0} {T : Decorated fullSpace D.Label (Euc 2)}
    (hT : T ∈ (adjacencyLevel 2).models F) {f : Euc 2 → P.Space}
    (hf : P.IsOpenPart T.toStratification T.label f) {y : Euc 2} {v : ℕ}
    (hv : (f y).1 = Pi.single v 1) : IsModelledAt D.adjacency P v := by
  obtain ⟨Q, w, q, hQ, hq, Z, _, R, φ, g, z, hφ, hR, rfl, rfl, hg⟩ := exists_hasGerm hF hT y
  replace hf := hf.comp hφ hR
  clear hF hT
  obtain ⟨D, rfl⟩ := D.exists_tail_eq
  exact isModelledAt_tail_iff.2 (.of_isOpenPart (IsOpenPart.raise (L := D.Label) hf)
    (IsOpenPart.raise (L := D.Label) hg) hv hq (isModelledAt_tail_iff.1 hQ))

end StratifiedComplex

end DefectTQFT
