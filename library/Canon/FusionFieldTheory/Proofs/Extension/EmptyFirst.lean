/-
Bordisms without points over one interval of the first direction form components.
-/
import Canon.FusionFieldTheory.Proofs.Rotation.EmptyPart
import Canon.Lemmas.HigherCat.KanEdge
import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection

/-!
# Emptiness over one interval of the first direction is constant

Over an index with one interval in the first direction a family of bordisms is everywhere a
submersion onto all times, proper over the box.  So the parameters with a point form a clopen set,
all of them or none: a simplex of bordisms with fields is without points as soon as one of its
members is, and the bordisms without points are a union of components.

## Main results

* `FusionFieldTheory.Extension.exists_mem_everywhere`: one parameter suffices.
* `FusionFieldTheory.Extension.mem_emptyPart_of_π₀_mk_eq`: **a union of components.**
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord)
open scoped Topology

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ}

/-- **A family over one interval of the first direction with a point at one parameter has one at
every parameter.** -/
theorem exists_mem_everywhere {l : ℕ} {k : Fin (n + 1) → ℕ} {I : IntervalGrid k l}
    {M : Set (Point (n + 1) l)} (hM : IsBordismFamily I M) (hk : k 0 = 0) {p : Point (n + 1) l}
    (hp : p ∈ M) (s : Canon.TopologicalSimplex l) : ∃ q ∈ M, q.2 = s := by
  have : PreconnectedSpace (Canon.TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  let a : Fin (n + 1) → Canon.TopologicalSimplex l → ℝ := fun i ↦ (I i).lo 0
  let b : Fin (n + 1) → Canon.TopologicalSimplex l → ℝ := fun i ↦ (I i).hi (Fin.last _)
  let θ : Fin (n + 1) → ℝ := fun i ↦ (p.1.2 i - a i p.2) / (b i p.2 - a i p.2)
  have hpos : ∀ i s, 0 < b i s - a i s := fun i s ↦
    sub_pos.2 (((I i).lo_lt_hi 0 s).trans_le ((I i).monotone_hi s (Fin.zero_le _)))
  have hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by
    obtain ⟨h₀, h₁⟩ := hM.mem_box p hp i
    exact ⟨div_pos (sub_pos.2 h₀) (hpos i p.2), (div_lt_one (hpos i p.2)).2 (sub_lt_sub_right h₁ _)⟩
  let γ : Canon.TopologicalSimplex l → (Fin (n + 1) → ℝ) × Canon.TopologicalSimplex l :=
    fun t ↦ (fun i ↦ a i t + θ i * (b i t - a i t), t)
  have hγ : Continuous γ := (continuous_pi fun i ↦ ((I i).continuous_lo 0).add
    (continuous_const.mul (((I i).continuous_hi _).sub ((I i).continuous_lo 0)))).prodMk
      continuous_id
  have hbox : range γ ⊆ I.box := range_subset_iff.2 fun t i ↦
    ⟨lt_add_of_pos_right _ (mul_pos (hθ i).1 (hpos i t)), by
      show a i t + θ i * (b i t - a i t) < b i t
      nlinarith [(hθ i).2, hpos i t]⟩
  have hopen : IsOpen (γ ⁻¹' (timeParam '' M)) := isOpen_iff_mem_nhds.2 fun t ⟨q, hq, he⟩ ↦ by
    refine hγ.continuousAt.preimage_mem_nhds ?_
    rw [← he, show timeParam '' M = timeParam '' (univ ∩ M) by rw [univ_inter]]
    refine hM.image_timeParam_mem_nhds hq (fun w ↦ ?_) Filter.univ_mem
    obtain ⟨h₀, h₁⟩ := hM.mem_box q hq 0
    obtain ⟨v, hv, hvw⟩ := hM.submersive q hq 0 0 ⟨h₀.le, h₁.le.trans_eq
      (congrArg (fun j ↦ (I 0).hi j q.2) (Fin.ext (by simp [hk])))⟩ w
    exact ⟨v, hv, funext fun i ↦ hvw i (Fin.zero_le i)⟩
  have hclosed : IsClosed (γ ⁻¹' (timeParam '' M)) := by
    rw [show γ ⁻¹' (timeParam '' M) = γ ⁻¹' (timeParam '' (M ∩ timeParam ⁻¹' range γ)) from
      Set.ext fun t ↦ ⟨fun ⟨q, hq, he⟩ ↦ ⟨q, ⟨hq, t, he.symm⟩, he⟩,
        fun ⟨q, hq, he⟩ ↦ ⟨q, hq.1, he⟩⟩]
    exact ((hM.proper _ (isCompact_range hγ) hbox).image continuous_timeParam).isClosed.preimage hγ
  have hp' : p.2 ∈ γ ⁻¹' (timeParam '' M) := ⟨p, hp, Prod.ext (funext fun i ↦ by
    show p.1.2 i = a i p.2 + θ i * (b i p.2 - a i p.2)
    rw [div_mul_cancel₀ _ (hpos i p.2).ne']
    ring) rfl⟩
  obtain ⟨q, hq, he⟩ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨p.2, hp'⟩ ▸ mem_univ s :
    s ∈ γ ⁻¹' (timeParam '' M))
  exact ⟨q, hq, (congrArg Prod.snd he :)⟩

variable {D : FieldType (n + 1)} {d : CobordismLow.Local.Index (n + 1)}

/-- A simplex with one member without points has none, over one interval of the first
direction. -/
theorem mem_emptyPart_of_map (hk : (d.2.unop 0).len = 0) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : ((fieldBord D).obj d).obj L)
    (h : (Rotation.emptyPart D).Mem (((fieldBord D).obj d).map f z)) :
    (Rotation.emptyPart D).Mem z := by
  let τ : StructuredFamily (fieldStructure D) _ _ L.unop := z
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  let t := Classical.arbitrary (Canon.TopologicalSimplex L'.unop.len)
  obtain ⟨q, hq, hqs⟩ := exists_mem_everywhere τ.family.isBordismFamily_total hk hp
    (Canon.TopologicalSimplex.map f.unop t)
  obtain ⟨q₁, q₂⟩ := q
  subst hqs
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  have h' : (StructuredFamily.reindex τ some (fun _ ↦ OrderHom.id) f.unop).family.total = ∅ := h
  exact notMem_empty (q₁, t) (h'.subset
    (mem_iUnion.2 ⟨β, fun i ↦ τ.family.isBordismFamily_total.mem_box _ hq i, β, rfl, hβ⟩))

/-- **Over one interval of the first direction the bordisms without points are a union of
components.** -/
theorem mem_emptyPart_of_π₀_mk_eq (hk : (d.2.unop 0).len = 0) {x y : ((fieldBord D).obj d) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) (hx : (Rotation.emptyPart D).Mem x) :
    (Rotation.emptyPart D).Mem y := by
  have : SSet.KanComplex ((fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (HigherCat.Bridge.toCanonGamma.obj d.1, d.2)
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  have he : (Rotation.emptyPart D).Mem e.edge :=
    mem_emptyPart_of_map hk (SimplexCategory.δ 1).op _ (by
      change (Rotation.emptyPart D).Mem (((fieldBord D).obj d).δ 1 e.edge)
      rw [e.src_eq]
      exact hx)
  exact e.tgt_eq ▸ (Rotation.emptyPart D).mem_map (SimplexCategory.δ 0).op he

end FusionFieldTheory.Extension
