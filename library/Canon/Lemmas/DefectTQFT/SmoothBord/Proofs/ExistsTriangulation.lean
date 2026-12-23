/-
Decorated manifolds and bordisms have triangulations by decorated complexes.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ChangedEnds
import Canon.Lemmas.DefectTQFT.SmoothBord.FromTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.LinearTriangulations

/-!
# Triangulations of decorated manifolds and bordisms

A triangulation of a decorated bordism that is linear in given complexes at its ends gives a
decorated bordism of these complexes.

## Main results

* `DefectTQFT.exists_defectObj_of_triangulation`
* `DefectTQFT.exists_defectBordism_of_triangulation`
-/

open Set AbstractSimplicialComplex

noncomputable section

universe u

namespace DefectTQFT

open OrientedStratified StratifiedComplex

/-- Affine maps of the first coordinates of a complex. -/
theorem StratifiedComplex.linearCombination_eq_evalAt {n c m : ℕ} {L : Fin (n + 1) → Type u}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {K : StratifiedComplex L c} (w : Fin m → V)
    (y : K.Space) : Fintype.linearCombination ℝ w (fun i => y.1 i) =
      evalAt K (fun v => if h : v < m then w ⟨v, h⟩ else 0) y := by
  classical
  rw [Fintype.linearCombination_apply, evalAt,
    Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range m)) fun v _ hv => by
      rw [y.2.2.1 v hv, zero_smul],
    ← Finset.sum_subset Finset.subset_union_right fun v _ hv => by
      rw [dif_neg fun h => hv (Finset.mem_range.2 h), smul_zero], Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F}

/-- **Triangulated manifolds.**  A triangulation of a decorated manifold gives a decorated complex,
if the complexes that occur are modelled on the defect data. -/
theorem exists_defectObj_of_triangulation {T : TriangulationB X.carrier}
    (hT : T.InStrata fun l => {x | X.label x = l})
    (hends : ∀ (K : StratifiedComplex D.Label 1) (k : K.Space ≃ₜ X.carrier),
      K.IsLabelledTriangulation X.strat X.label k → ∀ v ∈ K.vertices,
        IsModelledAt D.adjacency K v) : ∃ M : DefectObj D, Nonempty (Triangulation M X) :=
  have ⟨K, k, hk, _⟩ := T.exists_isLabelledTriangulation X.mem_stratum hT
  ⟨⟨K, hends K k hk⟩, ⟨k, hk⟩⟩

/-- **Triangulated bordisms.**  A triangulation of a decorated bordism that is linear in the given
complexes at its ends gives a decorated bordism of these complexes, if the complexes that occur are
modelled on the defect data. -/
theorem exists_defectBordism_of_triangulation (a : Triangulation M X) (b : Triangulation N Y)
    {B : DecoratedBord X Y} {T : TriangulationB B.carrier}
    (hT : T.InStrata fun l => {x | B.label x = l})
    (hi : T.InStrata fun p => {x | (x ∈ range fun y => B.inCollar.toFun (y, halfLineZero)) = p})
    (ho : T.InStrata fun p => {x | (x ∈ range fun y => B.outCollar.toFun (y, halfLineZero)) = p})
    {w : Fin T.numVertices → ℕ → ℝ} (hw : ∀ x, (a.1.symm x).1 = Fintype.linearCombination ℝ w
      (T.toHomeomorph.symm (B.inCollar.toFun (x, halfLineZero))).1)
    {w' : Fin T.numVertices → ℕ → ℝ} (hw' : ∀ x, (b.1.symm x).1 = Fintype.linearCombination ℝ w'
      (T.toHomeomorph.symm (B.outCollar.toFun (x, halfLineZero))).1)
    (hends : ∀ (Z : DecoratedClosed F) (K : StratifiedComplex D.Label 1) (k : K.Space ≃ₜ Z.carrier),
      K.IsLabelledTriangulation Z.strat Z.label k → ∀ v ∈ K.vertices, IsModelledAt D.adjacency K v)
    (hinner : ∀ (W : StratifiedComplex D.Label 0) (h : W.Space ≃ₜ B.carrier),
      W.IsLabelledTriangulation B.strat B.label h → ∀ (x : W.Space) (v : ℕ), x.1 = Pi.single v 1 →
        h x ∈ B.strat.interior → IsModelledAt D.adjacency W v) :
    ∃ (V : DefectBordism M N) (k : _),
      V.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 k := by
  obtain ⟨W, h, K, K', a', b', hh, ha, hb, hc, hca, hcb, hla, hlb⟩ :=
    Prebordism.exists_complexes T (fun x => ⟨_, rfl, B.mem_stratum x⟩) X.mem_stratum Y.mem_stratum
      hT hi ho
  obtain ⟨e, he⟩ := DecoratedClosed.exists_iso ha a.2
    (w := fun v => if h : v < T.numVertices then w ⟨v, h⟩ else 0) fun x => by
      rw [hw, ← linearCombination_eq_evalAt]
      exact congrArg _ (funext fun i => (hc _ i).symm.trans (congrFun (hca x) i))
  obtain ⟨f, hf⟩ := DecoratedClosed.exists_iso hb b.2
    (w := fun v => if h : v < T.numVertices then w' ⟨v, h⟩ else 0) fun x => by
      rw [hw', ← linearCombination_eq_evalAt]
      exact congrArg _ (funext fun i => (hc _ i).symm.trans (congrFun (hcb x) i))
  let M' : DefectObj D := ⟨K, hends X K a' ha⟩
  let N' : DefectObj D := ⟨K', hends Y K' b' hb⟩
  have hW := Prebordism.isTriangulation_of_sub (M := M') (N := N') hh hca hla hcb hlb
  have hb' : b' = f.toHomeomorph.trans b.1 := by
    rw [hf]
    ext x
    simp
  have ha' : e.symm.toHomeomorph.trans a' = a.1 := by
    rw [show e.symm.toHomeomorph = e.toHomeomorph.symm from rfl, he]
    ext x
    simp
  rw [hb'] at hW
  obtain ⟨V, k, hV, hk⟩ := hW.2.exists_of_iso (M := M) (N := N) (M' := M') (N' := N') hW.1 e.symm f
    ha b.2
  rw [ha'] at hk
  exact hk.exists_defectBordism hV a.2 b.2 hinner

end DefectTQFT
