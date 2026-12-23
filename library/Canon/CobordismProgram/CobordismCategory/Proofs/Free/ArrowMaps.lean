import Canon.CobordismProgram.CobordismCategory.Proofs.StringData
import Canon.CobordismProgram.CobordismCategory.Proofs.Free.Lifts
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.ArrowSpace

/-!
# Parts of long manifolds depend continuously on the parameter

The parts of a continuous family of long manifolds with lifts between two times, near which the long
manifolds are products, are a continuous family of morphisms of the cobordism category.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_continuous_identity`
* `ComparisonTheorems.CobordismCategory.exists_continuous_cobordism`
-/

open CategoryTheory Filter Manifold Set TopCat CobordismProgram.Submanifolds
open CobordismProgram.Topological Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d N : ℕ} [NeZero d] {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
  {θ : C(B, infiniteGrassmannian d)} {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)} {g : S → B}
  (hg : IsLongFamily θ S g)

include hg

omit [NeZero d] in
/-- The lift along a continuous family of embeddings. -/
theorem exists_lift_emb {H : Type} [TopologicalSpace H] {n : ℕ}
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U : Set T}
    {j : U → Emb (EuclideanSpace ℝ (Fin (N + 1))) I M} (hj : Continuous j) {a b : T → ℝ}
    (hr : ∀ s : U, (range fun m ↦ (j s).1 m) = {e | (e, (s : T)) ∈ S ∧ e 0 ∈ Icc (a s) (b s)}) :
    ∃ l : C(U, C(M, B)), ∀ s, (range fun m ↦ (finiteCoordinates (N + 1) ((j s).1 m), l s m)) =
      GMTW.restrict (liftGraph g s) (a s) (b s) := by
  have hjS : ∀ (s : U) m, ((j s).1 m, (s : T)) ∈ S ∧ (j s).1 m 0 ∈ Icc (a s) (b s) :=
    fun s m ↦ (hr s).le ⟨m, rfl⟩
  let y : U × M → S := fun q ↦ ⟨((j q.1).1 q.2, q.1), (hjS q.1 q.2).1⟩
  have hy : Continuous y := ((continuous_eval_emb hj).prodMk
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  refine ⟨ContinuousMap.curry ⟨fun q ↦ g (y q), hg.continuous.comp hy⟩, fun s ↦
    range_eq_restrict (y := fun m ↦ y (s, m)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun m ↦ (hjS s m).2)
      fun e he he0 ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hr s).ge ⟨he, he0⟩
  exact ⟨m, hm⟩

/-- **Cuts as a continuous family of objects.** -/
theorem exists_continuous_identity {c : T → ℝ} (hc : Continuous c) (htan : ∀ s e, (e, s) ∈ S →
      e 0 = c s → EuclideanSpace.single 0 1 ∈ tangentSpan {e | (e, s) ∈ S} e) :
    ∃ o : T → Obj θ, (∀ s, (o s).time = c s ∧
      (o s).graph = GMTW.restrict (liftGraph g s) (c s) (c s)) ∧
        Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (𝟙 (o s)) := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  choose o ho using exists_obj hg hc htan
  refine ⟨o, ho, continuous_iff_continuousAt.2 fun s₀ ↦ ?_⟩
  obtain ⟨U, M, _, _, _, _, j, hU, hsU, hj, hr⟩ := exists_cutEmb hg hc htan s₀
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hU.mem_nhds hsU)
  obtain ⟨l, hl⟩ := exists_lift_emb hg hj (a := c) (b := c) fun s ↦ by
    rw [hr, Icc_self]
    rfl
  let q : U → ObjectParam θ N M := fun s ↦ ⟨o s, j s, l s, (hl s).trans (ho s).2.symm⟩
  have hc' : Continuous fun s : U ↦ (o s).time :=
    (hc.comp continuous_subtype_val).congr fun s ↦ (ho s).1.symm
  have hq : Continuous q := continuous_induced_rng.2 (hc'.prodMk (hj.prodMk l.continuous))
  exact (continuous_def.2 fun V hV ↦ (isOpen_arrow_iff.1 hV).1 N M).comp hq

/-- **Slabs as a continuous family of cobordisms.** -/
theorem exists_continuous_cobordism {a b : T → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ s, a s < b s) {Y : Type} [TopologicalSpace Y] {η : C(Y, infiniteGrassmannian d)}
    {g₀ : S → Y} (hg₀ : IsLongFamily η S g₀) (hcol : ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀,
      IsInvariantAt g₀ ε s (a s) ∧ IsInvariantAt g₀ ε s (b s)) :
    ∃ A : T → Arrow (Obj θ), (∀ s, (A s).left.time = a s ∧ (A s).right.time = b s ∧
      Hom.graph (A s).hom = GMTW.restrict (liftGraph g s) (a s) (b s)) ∧
        Continuous[_, arrowTopology θ] A := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  choose y z f hy hz hf using exists_slabCobordism hg ha hb hab hg₀ hcol
  refine ⟨fun s ↦ Arrow.mk (Hom.cobordism (f s) : y s ⟶ z s), fun s ↦ ⟨hy s, hz s, hf s⟩,
    continuous_iff_continuousAt.2 fun s₀ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨ε, hε, hcs⟩ := hcol s₀
  obtain ⟨U, M, _, _, _, _, j, hU, hsU, hj, hr⟩ := exists_slabEmb hg₀ ha hb hab hε hcs
  let _ : ChartedSpace (BoundaryModel (k + 1)) M := ‹ChartedSpace (EuclideanHalfSpace (k + 1)) M›
  have : IsManifold (boundaryModel (k + 1)) ∞ M := ‹IsManifold (𝓡∂ (k + 1)) ∞ M›
  obtain ⟨l, hl⟩ := exists_lift_emb hg hj (a := a) (b := b) fun s ↦ (hr s).1
  have h₀ : 0 < (b s₀ - a s₀) / 2 := half_pos (sub_pos.2 (hab s₀))
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1
    (hcs.and ((hb.sub ha).continuousAt.eventually_const_lt (half_lt_self (sub_pos.2 (hab s₀)))))
  let ε' := min ε ((b s₀ - a s₀) / 2)
  let q : ↥(U ∩ V) → CobordismParam θ N ε' M := fun s ↦ ⟨y s, z s, f s, j ⟨s, s.2.1⟩,
    l ⟨s, s.2.1⟩, (hl ⟨s, s.2.1⟩).trans (hf s).symm, by
      have h := hV s s.2.2
      rw [hf, hy, hz]
      exact hasCollars_restrict (IsInvariantAt.anti h.1.1 (min_le_left _ _))
        (IsInvariantAt.anti h.1.2 (min_le_left _ _)) ((min_le_right _ _).trans h.2.le)⟩
  have hi : Continuous fun s : ↥(U ∩ V) ↦ (⟨s, s.2.1⟩ : U) := continuous_subtype_val.subtype_mk _
  have ha' : Continuous fun s : ↥(U ∩ V) ↦ (y s).time :=
    (ha.comp continuous_subtype_val).congr fun s ↦ (hy s).symm
  have hb' : Continuous fun s : ↥(U ∩ V) ↦ (z s).time :=
    (hb.comp continuous_subtype_val).congr fun s ↦ (hz s).symm
  have hq : Continuous q := continuous_induced_rng.2
    ((ha'.prodMk hb').prodMk ((hj.comp hi).prodMk (l.continuous.comp hi)))
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
    ((hU.inter hVo).mem_nhds ⟨hsU, hsV⟩)
  exact (continuous_def.2 fun V hV ↦ (isOpen_arrow_iff.1 hV).2 N ε' (lt_min hε h₀) M).comp hq

end ComparisonTheorems.CobordismCategory
