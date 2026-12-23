import Canon.CobordismLurie.FibrewiseBounded.Proofs.Weighted
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SimplexSquash
import Canon.Lemmas.Bordism.Higher.CutPoints.Union
import Canon.Lemmas.Bordism.Higher.CutPoints.Width

/-!
# Framed bordisms are cut transversally near the cut points up to homotopy

A smooth family of framed manifolds with cut points over an extended simplex is pulled back along
the squash of the extended simplex, whose image lies in a compact set.  Afterwards the family is cut
transversally within one distance of the cut points and is bounded over the closed box.  The squash
is joined to the identity, compatibly with all structure maps.  So the manifolds that are cut
transversally within some distance are, in each level, all of Lurie's framed bordisms up to weak
homotopy equivalence, without boundary and with boundary.

## Main definitions

* `HigherBord.CutData.reparam`: the pull-back along a smooth map of extended simplices.
* `HigherBord.CutData.squashed τ`: the pull-back along the squash.

## Main results

* `HigherBord.isWeakEquivalence_union_wide`
* `HigherBord.isWeakEquivalence_union_wideBoundary`
-/

open Bundle CategoryTheory CobordismProgram CobordismProgram.Fold HigherCat Opposite

open CobordismProgram.CutsResolution (squash squashMap map_squash contDiff_squashMap sum_squashMap
  exists_isCompact_range_squash_one squashMap_zero)

open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {n d l l' m : ℕ} {k : Fin d → ℕ} {P : (Fin (l' + 1) → ℝ) → Fin (l + 1) → ℝ}

/-- The cut points pulled back along a smooth map of extended simplices. -/
def CutSimplex.reparam {k : ℕ} (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i)
    (t : CutSimplex k l) : CutSimplex k l' where
  t j s := t.t j (ExtSimplex.reparam P hP s)
  smooth_t j := by
    obtain ⟨G, hG, hGt⟩ := t.smooth_t j
    exact ⟨G ∘ P, hG.comp hPs, fun s => hGt (ExtSimplex.reparam P hP s)⟩
  mono i j h s := t.mono i j h (ExtSimplex.reparam P hP s)

namespace CutData

/-- The manifolds with cut points pulled back along a smooth map of extended simplices. -/
def reparam (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (p : CutData n d m k l) :
    CutData n d m k l' where
  cut i := (p.cut i).reparam hPs hP
  graph β := reparamGraph P hP ⁻¹' p.graph β

variable {p q : CutData n d m k l} (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i)

/-- Vertical vectors with a property pull back. -/
theorem exists_mem_preimage_reparamGraph {G : Set (FrGraph n d l)} {z : FrGraph n d l'}
    {Q : (ℕ → ℝ) × (Fin d → ℝ) → Prop}
    (h : ∃ w ∈ G, w.1.1 = (reparamGraph P hP z).1.1 ∧ Q w.1.2) :
    ∃ w ∈ reparamGraph P hP ⁻¹' G, w.1.1 = z.1.1 ∧ Q w.1.2 := by
  obtain ⟨w, hw, hwz, hQ⟩ := h
  have he : reparamGraph P hP (((z.1.1, w.1.2), w.2) : FrGraph n d l') = w :=
    Prod.ext (Prod.ext hwz.symm rfl) rfl
  exact ⟨((z.1.1, w.1.2), w.2), he ▸ hw, rfl, hQ⟩

theorem IsClosed.reparam (h : p.IsClosed) : (p.reparam hPs hP).IsClosed where
  isFamily β := (h.isFamily β).reparam hPs hP
  exists_support := h.exists_support.imp fun _ h β z hz => h β (reparamGraph P hP z) hz
  disjoint β β' hβ := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact Set.disjoint_left.1 (h.disjoint hβ) ⟨reparamGraph P hP z, hz, rfl⟩
      ⟨reparamGraph P hP z', hz', congrArg (fun y : TotalInf d l' =>
        ((y.1, y.2.1, ExtSimplex.reparam P hP y.2.2) : TotalInf d l)) he⟩
  isCutAt β i z hz hi u := exists_mem_preimage_reparamGraph hP (z := z)
    (Q := fun v => ∀ i', i ≤ i' → v.2 i' = u i') (h.isCutAt β i (reparamGraph P hP z) hz hi u)

theorem IsWide.reparam {w : ℝ} (h : p.IsWide w) : (p.reparam hPs hP).IsWide w where
  isCutAt β i z hz hi u := exists_mem_preimage_reparamGraph hP (z := z)
    (Q := fun v => ∀ i', i ≤ i' → v.2 i' = u i') (h.isCutAt β i (reparamGraph P hP z) hz hi u)
  bounded := h.bounded.imp fun _ h β z => h β (reparamGraph P hP z)

theorem IsWideAtWall.reparam {w : ℝ} (h : q.IsWideAtWall w) :
    (q.reparam hPs hP).IsWideAtWall w :=
  fun β i z hz h0 hi => exists_mem_preimage_reparamGraph hP (z := z)
    (Q := fun v => v.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0) (h β i (reparamGraph P hP z) hz h0 hi)

theorem IsContinuation.reparam (h : q.IsContinuation p) :
    (q.reparam hPs hP).IsContinuation (p.reparam hPs hP) where
  isClosed := h.isClosed.reparam hPs hP
  cut_eq := funext fun i => congrArg (CutSimplex.reparam hPs hP) (congrFun h.cut_eq i)
  graph_eq β := congrArg (reparamGraph P hP ⁻¹' ·) (h.graph_eq β)
  crosses β z hz h0 := exists_mem_preimage_reparamGraph hP (z := z) (Q := fun v => v.1 0 ≠ 0)
    (h.crosses β (reparamGraph P hP z) hz h0)
  isCrossingAt β i z hz h0 hi := exists_mem_preimage_reparamGraph hP (z := z)
    (Q := fun v => v.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0)
    (h.isCrossingAt β i (reparamGraph P hP z) hz h0 hi)

/-- The manifolds with cut points pulled back along the squash with the values `τ` at the
vertices. -/
def squashed (τ : Fin (l + 1) → ℝ) (p : CutData n d m k l) : CutData n d m k l :=
  p.reparam (contDiff_squashMap τ) (sum_squashMap τ)

/-- The squash commutes with the restriction along monotone maps of vertices. -/
theorem squashed_spatial {f : Fin (l' + 1) → Fin (l + 1)} (hf : Monotone f) (τ : Fin (l + 1) → ℝ)
    (p : CutData n d m k l) : (p.squashed τ).spatial f = (p.spatial f).squashed (τ ∘ f) := by
  refine CutData.ext (funext fun i => CutSimplex.ext (funext₂ fun j s =>
    congrArg ((p.cut i).t j) (map_squash hf τ s).symm)) (funext fun β => ?_)
  ext z
  have hz : reparamGraph (squashMap τ) (sum_squashMap τ) (GraphInf.map f z) =
      GraphInf.map f (reparamGraph (squashMap (τ ∘ f)) (sum_squashMap (τ ∘ f)) z) :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (map_squash hf τ z.1.1.2.2).symm)) rfl) rfl
  exact Iff.of_eq (congrArg (· ∈ p.graph β) hz)

/-- The squash with no values changes nothing. -/
theorem squashed_zero (p : CutData n d m k l) : p.squashed (fun _ => 0) = p := by
  have h : ∀ s : ExtSimplex l, squash (fun _ => 0) s = s := fun s =>
    ExtSimplex.ext (squashMap_zero s.1)
  refine CutData.ext (funext fun i => CutSimplex.ext (funext₂ fun j s =>
    congrArg ((p.cut i).t j) (h s))) (funext fun β => ?_)
  ext z
  exact Iff.of_eq (congrArg (· ∈ p.graph β)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (h z.1.1.2.2))) rfl) rfl))

/-- **After the full squash closed manifolds are cut transversally within some distance** of the cut
points. -/
theorem IsClosed.eventually_isWide_squashed (h : p.IsClosed) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), (p.squashed fun _ => 1).IsWide w := by
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_range_squash_one l
  obtain ⟨C, hC⟩ := h.exists_bound hK 1
  filter_upwards [h.eventually_wide hK, Ioc_mem_nhdsGT one_pos] with w hw hw₁
  exact ⟨fun β i z hz hi u => exists_mem_preimage_reparamGraph _ (z := z)
    (Q := fun v => ∀ i', i ≤ i' → v.2 i' = u i') (hw β i (reparamGraph _ _ z) hz (hKs _) hi u),
    C, fun β z hz hi => hC β (reparamGraph _ _ z) hz (hKs _) w hw₁.2 hi⟩

/-- **After the full squash closed manifolds cross the hyperplane transversally** inside the cuts
within some distance of the cut points. -/
theorem IsContinuation.eventually_isWideAtWall_squashed (h : q.IsContinuation p) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), (q.squashed fun _ => 1).IsWideAtWall w := by
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_range_squash_one l
  filter_upwards [h.eventually_wideAtWall hK] with w hw β i z hz h0 hi
  exact exists_mem_preimage_reparamGraph _ (z := z)
    (Q := fun v => v.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → v.2 i' = 0)
    (hw β i (reparamGraph _ _ z) hz h0 (hKs _) hi)

end CutData

/-- If the squash keeps two conditions, one of which implies the other, and the full squash leads
from the weaker condition to the stronger one, then the inclusion is a weak homotopy equivalence in
each level. -/
theorem CutCondition.isWeakEquivalence_ofLE {C C' : CutCondition n d}
    (h : ∀ {m : ℕ} {k : Fin d → ℕ} {l : ℕ} {p : CutData n d m k l}, C.Holds p → C'.Holds p)
    (hC : ∀ {m : ℕ} {k : Fin d → ℕ} {l : ℕ} {p : CutData n d m k l} (τ), C.Holds p →
      C.Holds (p.squashed τ))
    (hC' : ∀ {m : ℕ} {k : Fin d → ℕ} {l : ℕ} {p : CutData n d m k l} (τ), C'.Holds p →
      C'.Holds (p.squashed τ))
    (h₁ : ∀ {m : ℕ} {k : Fin d → ℕ} {l : ℕ} {p : CutData n d m k l}, C'.Holds p →
      C.Holds (p.squashed fun _ => 1)) (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((CutCondition.ofLE h).app M).app K) := by
  refine CobordismLurie.Compression.isWeakEquivalence_of_weighted _
    { app := fun L => TypeCat.ofHom fun p => ⟨p.1.squashed fun _ => 1, h₁ p.2⟩
      naturality := fun L L' f => ?_ }
    (fun L p τ => ⟨p.1.squashed τ, hC τ p.2⟩) (fun f p τ => Subtype.ext
      (CutData.squashed_spatial f.unop.toOrderHom.monotone τ p.1))
    (fun L p => Subtype.ext p.1.squashed_zero) (fun L p => rfl)
    (fun L p τ => ⟨p.1.squashed τ, hC' τ p.2⟩) (fun f p τ => Subtype.ext
      (CutData.squashed_spatial f.unop.toOrderHom.monotone τ p.1))
    (fun L p => Subtype.ext p.1.squashed_zero) fun L p => rfl
  ext p : 3
  exact Subtype.ext (CutData.squashed_spatial f.unop.toOrderHom.monotone (fun _ => 1) p.1).symm

/-- **Closed framed manifolds with cut points are cut transversally within some distance** of them,
up to weak homotopy equivalence. -/
theorem isWeakEquivalence_union_wide (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((CutCondition.ofLE (C := CutCondition.union (CutCondition.wide n d))
      (C' := CutCondition.closed n d) fun ⟨_, _, h⟩ => h.1).app M).app K) :=
  CutCondition.isWeakEquivalence_ofLE (C := .union (.wide n d)) (C' := .closed n d) _
    (fun τ ⟨w, hw, h⟩ => ⟨w, hw, h.1.reparam _ _, h.2.reparam _ _⟩) (fun τ h => h.reparam _ _)
    (fun h => by
      obtain ⟨w, hw, hw₀⟩ := (h.eventually_isWide_squashed.and self_mem_nhdsWithin).exists
      exact ⟨w, hw₀, h.reparam _ _, hw⟩) M K

/-- **Framed manifolds with boundary and cut points are cut transversally within some distance** of
them, up to weak homotopy equivalence. -/
theorem isWeakEquivalence_union_wideBoundary (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((CutCondition.ofLE (C := CutCondition.union (CutCondition.wideBoundary n d))
      (C' := CutCondition.boundary n d) fun ⟨_, _, ⟨q, hq, _⟩, h⟩ => ⟨⟨q, hq⟩, h⟩).app M).app K) :=
  CutCondition.isWeakEquivalence_ofLE (C := .union (.wideBoundary n d)) (C' := .boundary n d) _
    (fun τ ⟨w, hw, ⟨q, hq, hq', hq''⟩, h⟩ => ⟨w, hw, ⟨q.squashed τ, hq.reparam _ _,
      hq'.reparam _ _, hq''.reparam _ _⟩, fun β z hz => h β (reparamGraph _ _ z) hz⟩)
    (fun τ ⟨⟨q, hq⟩, h⟩ => ⟨⟨q.squashed τ, hq.reparam _ _⟩,
      fun β z hz => h β (reparamGraph _ _ z) hz⟩)
    (fun ⟨⟨q, hq⟩, h⟩ => by
      obtain ⟨w, ⟨hw, hw'⟩, hw₀⟩ := ((hq.isClosed.eventually_isWide_squashed.and
        hq.eventually_isWideAtWall_squashed).and self_mem_nhdsWithin).exists
      exact ⟨w, hw₀, ⟨q.squashed fun _ => 1, hq.reparam _ _, hw, hw'⟩,
        fun β z hz => h β (reparamGraph _ _ z) hz⟩) M K

end HigherBord
