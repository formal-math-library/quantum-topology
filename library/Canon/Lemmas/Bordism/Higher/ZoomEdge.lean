import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.ZoomStructure
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The path that zooms in on a slice

A structured bordism with a single interval in the last direction is joined by a path to the product
of its slice at some height with an interval.

## Main definitions and results

* `HigherBord.StrSimplex.zoomEdge`: the path.
* `HigherBord.StrSimplex.map_mem_graphInf_zoomEdge`: its members, and
  `HigherBord.StrSimplex.map_mem_graphInf_zoomEdge_zero`: it starts at the bordism.
* `HigherBord.StrSimplex.isTransverse_zoomEdge`: it crosses the wall transversally if the bordism
  does.
-/

open scoped ContDiff
open Bundle Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ} {i : Fin d} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The family that zooms in on a slice crosses the wall transversally if the family does. -/
theorem StrSimplex.isTransverse_zoom (σ : StrSimplex F E r n d k l) (hi : ∀ j, j ≤ i)
    (hk : k i = 0) {t : (Fin (l + 1) → ℝ) → ℝ} {c : ℝ} (ht : ContDiff ℝ ∞ t)
    (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ s, c ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s))
    {ξ : σ.M → (Fin r → ℝ) × (Fin d → ℝ)} (hξc : Continuous ξ)
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1)
    (h : GraphInf.IsTransverse σ.I σ.graphInf) :
    GraphInf.IsTransverse σ.I (σ.zoom hi hk ht ht01 hc hξc hξ).graphInf := by
  have key (i' : Fin d) (j : Fin (k i' + 1)) (z : GraphInf F E d l)
      (hz : z ∈ (σ.zoom hi hk ht ht01 hc hξc hξ).graphInf) (hz0 : z.1.1.1 0 = 0)
      (h1 : (σ.I i').a j z.1.1.2.2 ≤ z.1.1.2.1 i') (h2 : z.1.1.2.1 i' ≤ (σ.I i').b j z.1.1.2.2) :
      ∃ z' ∈ (σ.zoom hi hk ht ht01 hc hξc hξ).graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧
        ∀ i'' : Fin d, i' ≤ i'' → z'.1.2.2 i'' = 0 := by
    obtain ⟨x, v, hx, hv, hbox, rfl⟩ := (σ.mem_graphInf_zoom hi hk ht ht01 hc hξc hξ).1 hz
    have h3 : ∃ j', (σ.I i').a j' x.2.2 ≤ (x.zoom t c i).2.1 i' ∧
        (x.zoom t c i).2.1 i' ≤ (σ.I i').b j' x.2.2 := by
      by_cases hii : i' = i
      · subst hii
        exact ⟨0, σ.mem_interval hk hx⟩
      · exact ⟨j, by rw [Total.zoom_snd_fst_of_ne _ _ _ _ hii]; exact ⟨h1, h2⟩⟩
    obtain ⟨j', h4, h5⟩ := h3
    obtain ⟨_, ⟨⟨⟨y, w⟩, hy, hw⟩, rfl⟩, hyx, hne, hlast⟩ := h.2 i' j' _
      ⟨⟨(x.zoom t c i, 0), hx, Submodule.zero_mem _⟩, rfl⟩ hz0 h4 h5
    obtain rfl : y = x.zoom t c i := Total.toInf_injective hyx
    have hwi : w.2 i = 0 := hlast i (hi i')
    refine ⟨_, (σ.mem_graphInf_zoom hi hk ht ht01 hc hξc hξ).2 ⟨x, w, hx, ?_, hbox, rfl⟩, rfl, hne,
      hlast⟩
    rw [hwi, mul_zero, zero_smul, add_zero]
    exact hw
  refine ⟨fun z hz hz0 => ?_, key⟩
  have hI : (σ.I i).a 0 z.1.1.2.2 ≤ z.1.1.2.1 i ∧ z.1.1.2.1 i ≤ (σ.I i).b 0 z.1.1.2.2 := by
    obtain ⟨⟨x, hx⟩, rfl⟩ := hz
    exact (σ.zoom hi hk ht ht01 hc hξc hξ).mem_interval hk hx.1
  obtain ⟨z', hz', hzz, hne, -⟩ := key i 0 z hz hz0 hI.1 hI.2
  exact ⟨z', hz', hzz, hne⟩

section Edge

variable (σ : StrSimplex F E r n d k 0) (hi : ∀ j, j ≤ i) (hk : k i = 0) {c : ℝ}
  (hc : c ∈ Set.Ioo ((σ.I i).a 0 (ExtSimplex.vertex 0))
    ((σ.I i).b (Fin.last _) (ExtSimplex.vertex 0)))
  {ξ : σ.M → (Fin r → ℝ) × (Fin d → ℝ)} (hξc : Continuous ξ)
  (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1)

include hξ in
/-- The vertical tangent vectors, as a field along a constant family. -/
private theorem mem_verticalSpace_const (x : (σ.spatial fun _ : Fin 2 => (0 : Fin 1)).M) :
    ξ ⟨Total.map (fun _ : Fin 2 => (0 : Fin 1)) x.1, x.2⟩ ∈
        verticalSpace (σ.spatial fun _ : Fin 2 => (0 : Fin 1)).M x ∧
      (ξ ⟨Total.map (fun _ : Fin 2 => (0 : Fin 1)) x.1, x.2⟩).2 i = 1 := by
  have h := hξ ⟨Total.map (fun _ : Fin 2 => (0 : Fin 1)) x.1, x.2⟩
  refine ⟨?_, h.2⟩
  have h1 := σ.toPBordSimplex.verticalSpace_spatial (fun _ : Fin 2 => (0 : Fin 1)) x.1 x.2
  exact h1.ge h.1

/-- The path that zooms in on the slice of a structured bordism, from the bordism itself to the
product of the slice with an interval. -/
def StrSimplex.zoomEdge : StrSimplex F E r n d k 1 :=
  (σ.spatial fun _ : Fin 2 => (0 : Fin 1)).zoom (t := fun s => Real.smoothTransition (s 1)) (c := c)
    (ξ := fun x => ξ ⟨Total.map (fun _ : Fin 2 => (0 : Fin 1)) x.1, x.2⟩) hi hk
    (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1))
    (fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun s => by
      have hs : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
        Subsingleton.elim _ _
      change c ∈ Set.Ioo ((σ.I i).a 0 (ExtSimplex.map _ s)) ((σ.I i).b _ (ExtSimplex.map _ s))
      rw [hs]
      exact hc)
    (hξc.comp (((Total.continuous_map _).comp continuous_subtype_val).subtype_mk _))
    (mem_verticalSpace_const σ hξ)

/-- The members of the path that zooms in on a slice. -/
theorem StrSimplex.map_mem_graphInf_zoomEdge {f : Fin 1 → Fin 2} {T : ℝ}
    (hT : Real.smoothTransition ((ExtSimplex.map f (ExtSimplex.vertex 0)).1 1) = T)
    {z : GraphInf F E d 0} :
    GraphInf.map f z ∈ (σ.zoomEdge hi hk hc hξc hξ).graphInf ↔
      ∃ (x : Total r d 0) (v : (Fin r → ℝ) × (Fin d → ℝ)) (hx : x.zoom (fun _ => T) c i ∈ σ.M)
        (hv : v + (T * v.2 i) • (ξ ⟨_, hx⟩ - (0, Pi.single i 1)) ∈
          verticalSpace σ.M (x.zoom (fun _ => T) c i)), x.2 ∈ boxFamily σ.I ∧
        z = ((x.toInf, (extendZero r v.1, v.2)),
          σ.total ⟨(x.zoom (fun _ => T) c i, _), hx, hv⟩) := by
  let t : (Fin 2 → ℝ) → ℝ := fun s => Real.smoothTransition (s 1)
  let s₀ : ExtSimplex 1 := ExtSimplex.map f (ExtSimplex.vertex 0)
  have key (x : Total r d 0) : Total.map (fun _ : Fin 2 => (0 : Fin 1))
      (Total.zoom t c i (x.1, x.2.1, s₀)) = x.zoom (fun _ => T) c i :=
    Prod.ext rfl (Prod.ext (congrArg (fun T => x.2.1 + (T * (c - x.2.1 i)) • Pi.single i 1) hT)
      (Subsingleton.elim _ _))
  have hbox (x : Fin d → ℝ) : (x, s₀) ∈ boxFamily (σ.spatial fun _ : Fin 2 => (0 : Fin 1)).I ↔
      (x, ExtSimplex.vertex 0) ∈ boxFamily σ.I := by
    have h1 : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s₀ = ExtSimplex.vertex 0 :=
      Subsingleton.elim _ _
    exact forall_congr' fun i => iff_of_eq (congrArg
      (fun s => x i ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s)) h1)
  have hvec (x : Total r d 0) (v : (Fin r → ℝ) × (Fin d → ℝ))
      (hx : Total.map (fun _ : Fin 2 => (0 : Fin 1)) (Total.zoom t c i (x.1, x.2.1, s₀)) ∈ σ.M)
      (hx' : x.zoom (fun _ => T) c i ∈ σ.M) :
      v + (t s₀.1 * v.2 i) • (ξ ⟨_, hx⟩ - (0, Pi.single i 1)) =
        v + (T * v.2 i) • (ξ ⟨_, hx'⟩ - (0, Pi.single i 1)) :=
    congrArg₂ (fun T ξ => v + (T * v.2 i) • (ξ - (0, Pi.single i 1))) hT
      (congrArg ξ (Subtype.ext (key x)))
  have hV (x : Total r d 0)
      (hx : Total.map (fun _ : Fin 2 => (0 : Fin 1)) (Total.zoom t c i (x.1, x.2.1, s₀)) ∈ σ.M) :
      verticalSpace (σ.spatial fun _ : Fin 2 => (0 : Fin 1)).M (Total.zoom t c i (x.1, x.2.1, s₀)) =
        verticalSpace σ.M (x.zoom (fun _ => T) c i) :=
    (σ.toPBordSimplex.verticalSpace_spatial (fun _ : Fin 2 => (0 : Fin 1)) _ hx).trans
      (congrArg (verticalSpace σ.M) (key x))
  constructor
  · intro hz
    obtain ⟨⟨x₁, x₂, s⟩, v, hx', hv', hb, hzx⟩ := (StrSimplex.mem_graphInf_zoom ..).1 hz
    obtain rfl : s₀ = s :=
      (congrArg (ExtSimplex.map f) (Subsingleton.elim _ _)).trans
        (congrArg (fun z => z.1.1.2.2) hzx)
    have hx : Total.zoom (fun _ => T) c i (x₁, x₂, ExtSimplex.vertex 0) ∈ σ.M :=
      key (x₁, x₂, ExtSimplex.vertex 0) ▸ hx'
    refine ⟨(x₁, x₂, ExtSimplex.vertex 0), v, hx,
      hvec (x₁, x₂, ExtSimplex.vertex 0) v hx' hx ▸ (hV (x₁, x₂, ExtSimplex.vertex 0) hx').le hv',
      (hbox x₂).1 hb, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.1.1) hzx)
      (Prod.ext (congrArg (fun z => z.1.1.2.1) hzx) (Subsingleton.elim _ _)))
        (congrArg (fun z => z.1.2) hzx)) ((congrArg Prod.snd hzx).trans ?_)
    refine (σ.spatial_total _ _).trans (σ.total_congr (Prod.ext ?_ ?_))
    · exact key (x₁, x₂, ExtSimplex.vertex 0)
    · exact hvec (x₁, x₂, ExtSimplex.vertex 0) v hx' hx
  · rintro ⟨x, v, hx, hv, hb, rfl⟩
    have hx' : Total.map (fun _ : Fin 2 => (0 : Fin 1)) (Total.zoom t c i (x.1, x.2.1, s₀)) ∈ σ.M :=
      (key x).symm ▸ hx
    refine (StrSimplex.mem_graphInf_zoom ..).2 ⟨(x.1, x.2.1, s₀), v, hx',
      (hV x hx').ge ((hvec x v hx' hx).symm ▸ hv),
      (hbox x.2.1).2 ((Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)) ▸ hb), ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl
      (congrArg (ExtSimplex.map f) (Subsingleton.elim _ _)))) rfl) ?_
    refine ((σ.spatial_total _ _).trans (σ.total_congr (Prod.ext ?_ ?_))).symm
    · exact key x
    · exact hvec x v hx' hx

/-- The path that zooms in on a slice starts at the bordism. -/
theorem StrSimplex.map_mem_graphInf_zoomEdge_zero {z : GraphInf F E d 0} :
    GraphInf.map (fun _ => 0) z ∈ (σ.zoomEdge hi hk hc hξc hξ).graphInf ↔ z ∈ σ.graphInf := by
  have hT : Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2))
      (ExtSimplex.vertex 0)).1 1) = 0 := by
    rw [ExtSimplex.map_vertex]
    simp [ExtSimplex.vertex]
  have h (x : Total r d 0) : x.zoom (fun _ => 0) c i = x := by simp [Total.zoom]
  rw [σ.map_mem_graphInf_zoomEdge hi hk hc hξc hξ hT]
  constructor
  · rintro ⟨x, v, hx, hv, -, rfl⟩
    exact ⟨⟨(x, v), h x ▸ hx, by simpa [h] using hv⟩, Prod.ext rfl (σ.total_congr (by simp [h]))⟩
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩
    exact ⟨x, v, (h x).symm ▸ hx, by simpa [h] using hv, σ.subset_box x hx,
      Prod.ext rfl (σ.total_congr (by simp [h]))⟩

/-- Zooming in changes only the coordinate in the direction `i`. -/
theorem StrSimplex.exists_of_mem_graphInf_zoomEdge {z : GraphInf F E d 1}
    (hz : z ∈ (σ.zoomEdge hi hk hc hξc hξ).graphInf) :
    ∃ z' ∈ σ.graphInf, z'.1.1.1 = z.1.1.1 ∧ ∀ j ≠ i, z'.1.1.2.1 j = z.1.1.2.1 j := by
  obtain ⟨x, v, hx, -, -, rfl⟩ := (StrSimplex.mem_graphInf_zoom ..).1 hz
  refine ⟨_, ⟨⟨(Total.map (fun _ : Fin 2 => (0 : Fin 1)) _, 0), hx, Submodule.zero_mem _⟩, rfl⟩,
    rfl, fun j hj => ?_⟩
  exact Total.zoom_snd_fst_of_ne (fun s => Real.smoothTransition (s 1)) c i x hj

/-- The path crosses the wall transversally if the bordism does. -/
theorem StrSimplex.isTransverse_zoomEdge (h : GraphInf.IsTransverse σ.I σ.graphInf) :
    GraphInf.IsTransverse (fun i => (σ.I i).spatial fun _ => 0)
      (σ.zoomEdge hi hk hc hξc hξ).graphInf := by
  refine StrSimplex.isTransverse_zoom _ _ _ _ _ _ _ _ ?_
  rw [σ.graphInf_spatial]
  exact h.preimage_map _

end Edge

end HigherBord
