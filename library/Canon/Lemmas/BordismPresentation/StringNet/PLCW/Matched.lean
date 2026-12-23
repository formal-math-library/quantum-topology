/-
Polygons of a PLCW decomposition with the same paths on the two sides of an edge.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.SideChange
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.TwoSides

/-!
# Matched polygons

The polygons of a PLCW decomposition can be chosen such that the two sides of every edge run along
it at the same speed, in opposite directions.

## Main definitions

* `BordismPresentation.StringNets.Polygons.IsMatched`: the two sides of an edge have opposite paths.
* `BordismPresentation.StringNets.Polygons.flip`: the other side of an edge.

## Main results

* `BordismPresentation.StringNets.IsPLCWDecomposition.exists_isMatched`: there are matched polygons.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

/-- A change of the time, read backwards. -/
theorem IsPLTimeChange.reverse {θ : ℝ → ℝ} (hθ : IsPLTimeChange θ) :
    IsPLTimeChange fun t => 1 - θ (1 - t) where
  strictMonoOn t ht u hu htu := by
    have := hθ.strictMonoOn (a := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (b := 1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)
    linarith
  zero := by simp [hθ.one]
  one := by simp [hθ.zero]
  continuousOn := continuousOn_const.sub (hθ.continuousOn.comp (by fun_prop)
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  exists_breaks := by
    obtain ⟨B, hB, h⟩ := hθ.exists_breaks
    refine ⟨(fun b => 1 - b) '' B, hB.image _, fun x y hx hxy hy hb => ?_⟩
    obtain ⟨c, m, h⟩ := h (1 - y) (1 - x) (by linarith) (by linarith) (by linarith)
      fun b hbB hbI => hb _ (mem_image_of_mem _ hbB) ⟨by linarith [hbI.2], by linarith [hbI.1]⟩
    refine ⟨1 - c - m, m, fun t ht => ?_⟩
    rw [h _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    ring

theorem isPLTimeChange_id : IsPLTimeChange id where
  strictMonoOn := strictMono_id.strictMonoOn _
  zero := rfl
  one := rfl
  continuousOn := continuousOn_id
  exists_breaks := ⟨∅, finite_empty, fun _ _ _ _ _ _ => ⟨0, 1, fun t _ => by simp⟩⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {P : Set S}
  {𝒜 𝒞 : Set (Set S)}

omit [T2Space S] in
/-- The edge of a side is the image of its path. -/
theorem Polygons.edge_eq (K : Polygons σ P 𝒜 𝒞) (s : K.Side) :
    (K.edge s).1 = K.path s '' Ioo 0 1 :=
  (K.isEdgePath s).image_eq.symm

/-- Two sides of one edge have opposite paths. -/
def Polygons.IsMatched (K : Polygons σ P 𝒜 𝒞) : Prop :=
  ∀ s s', K.edge s' = K.edge s → s' = s ∨ ∀ t ∈ Icc (0 : ℝ) 1, K.path s' t = K.path s (1 - t)

/-- **There are matched polygons.** -/
theorem IsPLCWDecomposition.exists_isMatched (h : IsPLCWDecomposition P 𝒜 𝒞) :
    ∃ K : Polygons σ P 𝒜 𝒞, K.IsMatched := by
  obtain ⟨K⟩ := h.nonempty_polygons (σ := σ)
  choose γ hγ using fun a : 𝒜 => h.exists_path a.1 a.2
  -- every side runs along the path of its edge or against it, after a change of the time
  have hη : ∀ s : K.Side, ∃ η, IsPLTimeChange η ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, K.path s (η t) = γ (K.edge s) t) ∨
        ∀ t ∈ Icc (0 : ℝ) 1, K.path s (η t) = γ (K.edge s) (1 - t)) := fun s => by
    obtain ⟨θ, hθ, h1 | h1⟩ := (K.isEdgePath s).exists_isPLTimeChange (h.disjoint_edge (K.edge s).2)
      (hγ (K.edge s))
    · exact ⟨θ, hθ, .inl fun t ht => (h1 t ht).symm⟩
    · exact ⟨_, hθ.reverse, .inr fun t ht =>
        (h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm⟩
  choose η hη hηγ using hη
  choose κ hκc hκi hκ1 hκ2 hκs hκA hκrim using fun c => exists_sideChange (K.isCellMap c).pos
    (η := fun j => η ⟨c, j⟩) fun j => hη _
  have hmem1 : ∀ c, ∀ z ∈ unitSquare, κ c z ∈ unitSquare := fun c z hz =>
    hκ1 c ▸ mem_image_of_mem _ hz
  have hmem2 : ∀ c, ∀ z ∈ openUnitSquare, κ c z ∈ openUnitSquare := fun c z hz =>
    hκ2 c ▸ mem_image_of_mem _ hz
  have hpath : ∀ s : K.Side, ∀ t ∈ Icc (0 : ℝ) 1,
      K.map s.1 (κ s.1 (rim ((s.2 + t) / K.sides s.1))) = K.path s (η s t) := fun s t ht => by
    rw [hκrim s.1 s.2 t ht]
    rfl
  have hedge : ∀ s : K.Side, IsEdgePath P (K.edge s).1 fun t =>
      K.map s.1 (κ s.1 (rim ((s.2 + t) / K.sides s.1))) := fun s => by
    rcases hηγ s with h1 | h1
    · exact (hγ _).congr fun t ht => (hpath s t ht).trans (h1 t ht)
    · exact (hγ _).reverse.congr fun t ht => (hpath s t ht).trans (h1 t ht)
  let K' : Polygons σ P 𝒜 𝒞 :=
    { isPLCW := h
      sides := K.sides
      map := fun c z => K.map c (κ c z)
      isCellMap := fun c =>
        { pos := (K.isCellMap c).pos
          isPLMap := by
            obtain ⟨A, hA⟩ := hκA c
            exact isPLMap_comp_selection (K.isCellMap c).isPLMap (hκc c).continuousOn (hmem1 c) A
              fun z _ => hA z
          injOn := fun z hz w hw e => hκi c ((K.isCellMap c).injOn (hmem2 c z hz) (hmem2 c w hw) e)
          image_eq := by
            rw [← image_image (K.map c), hκ2, (K.isCellMap c).image_eq]
          exists_edge := fun j => ⟨_, (K.edge ⟨c, j⟩).2, hedge ⟨c, j⟩⟩ }
      positive := fun c z hz => isPositiveAt_comp (K.positive c _ (hmem2 c z hz))
        (hκc c).continuousAt (hκs c z) }
  have hK' : ∀ s : K'.Side, K'.edge s = K.edge s := fun s =>
    Subtype.ext ((K'.edge_eq s).trans (hedge s).image_eq)
  have hγ' : ∀ s : K'.Side, (∀ t ∈ Icc (0 : ℝ) 1, K'.path s t = γ (K'.edge s) t) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, K'.path s t = γ (K'.edge s) (1 - t) := fun s => by
    rw [hK']
    exact (hηγ s).imp (fun h1 t ht => (hpath s t ht).trans (h1 t ht))
      fun h1 t ht => (hpath s t ht).trans (h1 t ht)
  have hrev : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨K', fun s s' hs => ?_⟩
  have h1 := hγ' s'
  rw [hs] at h1
  rcases hγ' s with h2 | h2 <;> rcases h1 with h1 | h1
  · exact .inl (K'.eq_of_isPLTimeChange isPLTimeChange_id fun t ht =>
      (h1 t ht).trans (h2 t ht).symm).symm
  · exact .inr fun t ht => (h1 t ht).trans (h2 _ (hrev t ht)).symm
  · refine .inr fun t ht => (h1 t ht).trans ?_
    rw [h2 _ (hrev t ht), sub_sub_cancel]
  · exact .inl (K'.eq_of_isPLTimeChange isPLTimeChange_id fun t ht =>
      (h1 t ht).trans (h2 t ht).symm).symm

namespace Polygons

variable (K : Polygons σ P 𝒜 𝒞)

/-- The other side of an edge. -/
noncomputable def flip (s : K.Side) : K.Side := (K.exists_ne_edge_eq s).choose

theorem flip_ne (s : K.Side) : K.flip s ≠ s := (K.exists_ne_edge_eq s).choose_spec.1

theorem edge_flip (s : K.Side) : K.edge (K.flip s) = K.edge s :=
  (K.exists_ne_edge_eq s).choose_spec.2

variable {K} (hK : K.IsMatched)
include hK

/-- The two sides of an edge have opposite paths. -/
theorem path_flip (s : K.Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    K.path (K.flip s) t = K.path s (1 - t) :=
  (hK s _ (K.edge_flip s)).resolve_left (K.flip_ne s) t ht

/-- An edge has only two sides. -/
theorem edge_eq_iff {s s' : K.Side} : K.edge s' = K.edge s ↔ s' = s ∨ s' = K.flip s := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hne => ?_, ?_⟩
  · have h1 := (hK s s' h).resolve_left hne
    exact (K.eq_of_isPLTimeChange isPLTimeChange_id fun t ht =>
      (K.path_flip hK s ht).trans (h1 t ht).symm)
  · rintro (rfl | rfl)
    · rfl
    · exact K.edge_flip s

theorem flip_flip (s : K.Side) : K.flip (K.flip s) = s :=
  (((edge_eq_iff hK).1 (K.edge_flip (K.flip s) |>.trans (K.edge_flip s))).resolve_right fun h =>
    K.flip_ne (K.flip s) h)

end Polygons

end BordismPresentation.StringNets
