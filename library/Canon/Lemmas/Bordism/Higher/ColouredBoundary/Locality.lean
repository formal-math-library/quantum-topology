/-
Tuples of subsets of the graph space that are locally bordisms with coloured boundary.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CollaredStructure
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.StraightenStructure
import Canon.Lemmas.Bordism.Higher.CutPoints.Simplices
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Bordisms with coloured boundary are local

A bordism with coloured boundary is the half of a structured bordism, which is not part of the data.
If a subset of the graph space is over the boxes of a finite cover the half of a structured bordism,
then it is the half of one structured bordism.

## Main result

* `HigherBord.exists_stableBdryTuple_of_cover`: the structured bordism.
-/

open Bundle Set Function Filter Topology AdditionalLemmas.PBordSegal
open CobordismSingularities.Looping
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- If a family of structured bordisms crosses the hyperplane transversally, also inside the cuts,
then at every point there it has one vertical vector for all the cuts. -/
theorem GraphInf.IsTransverse.exists_mem_verticalSpace {τ : StrSimplex F E (r + 1) n d k l}
    {J : ∀ i, IntSimplex (k i) l} (h : GraphInf.IsTransverse J τ.graphInf) {x : Total (r + 1) d l}
    (hx : x ∈ τ.M) (hx0 : x.1 0 = 0) : ∃ u ∈ verticalSpace τ.M x, u.1 0 ≠ 0 ∧
      ∀ j ∈ (boxDomain J).dirs x.2, u.2 j = 0 := by
  have h0 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  have h1 : GraphInf.ofVector x 0 (τ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) ∈ τ.graphInf :=
    ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  have h2 {z : GraphInf F E d l} (hz : z ∈ τ.graphInf) (hzx : z.1.1 = x.toInf) :
      ∃ u ∈ verticalSpace τ.M x, z.1.2.1 0 = u.1 0 ∧ z.1.2.2 = u.2 := by
    obtain ⟨⟨⟨y, v⟩, hv⟩, rfl⟩ := hz
    obtain rfl : y = x := Total.toInf_injective hzx
    exact ⟨v, hv.2, h0 v.1, rfl⟩
  by_cases hc : ∃ i, x.2.1 i ∈ cuts (J i) x.2.2
  · obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) {i | _} hc
    obtain ⟨c, hc⟩ := mem_iUnion.1 hi
    obtain ⟨z, hz, hzx, hz0, hzi⟩ := h.2 i c _ h1 ((h0 x.1).trans hx0) hc.1 hc.2
    obtain ⟨u, hu, hu0, hui⟩ := h2 hz hzx
    exact ⟨u, hu, hu0 ▸ hz0, fun j ⟨j', hj, hj'⟩ =>
      hui ▸ hzi j ((not_lt.1 (hmin j' hj')).trans hj)⟩
  · obtain ⟨z, hz, hzx, hz0⟩ := h.1 _ h1 ((h0 x.1).trans hx0)
    obtain ⟨u, hu, hu0, -⟩ := h2 hz hzx
    exact ⟨u, hu, hu0 ▸ hz0, fun _ ⟨j', _, hj'⟩ => (hc ⟨j', hj'⟩).elim⟩

/-- The halves of families of structured bordisms form a simplex of tuples of bordisms with coloured
boundary if they are given over the boxes of a cover. -/
theorem exists_stableBdryTuple_of_strSimplex (hd : 0 < d) {I : ∀ i, IntSimplex (k i) l}
    {G : Fin m → Set (GraphInf F E d l)} {ι : Type*} [Finite ι] {κ : ι → Fin d → ℕ}
    {J : ∀ b i, IntSimplex (κ b i) l} {τ : ∀ b, Fin m → StrSimplex F E (r + 1) n d (κ b) l}
    (hJ : ∀ b β, (τ b β).I = J b) (hIJ : boxFamily I = ⋃ b, boxFamily (J b))
    (hcut : ∀ b, ∀ q ∈ boxFamily (J b), ∀ i, q.1 i ∈ cuts (I i) q.2 → q.1 i ∈ cuts (J b i) q.2)
    (htr : ∀ b β, GraphInf.IsTransverse (J b) (τ b β).graphInf)
    (hGI : ∀ β, ∀ z ∈ G β, z.1.1.2 ∈ boxFamily I)
    (hG : ∀ b β z, z.1.1.2 ∈ boxFamily (J b) →
      (z ∈ G β ↔ z ∈ (τ b β).graphInf ∩ GraphInf.halfSpace F E d l))
    (hdisj : Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (G β))) :
    ∃ p : StableBdryTuple F E n d m k l, p.1 = (I, G) := by
  -- the manifolds with boundary
  let S (β : Fin m) : Set (Total (r + 1) d l) := {x | x.toInf ∈ GraphInf.support F E (G β)}
  have h0 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  have hSτ (b β) {x : Total (r + 1) d l} (hx : x.2 ∈ boxFamily (J b)) :
      x ∈ S β ↔ 0 ≤ x.1 0 ∧ x ∈ (τ b β).M := by
    refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun ⟨hx0, hxM⟩ => ?_⟩
    · obtain ⟨⟨q, rfl⟩, hz0⟩ := (hG b β z (congrArg Prod.snd hzx ▸ hx)).1 hz
      obtain rfl := Total.toInf_injective hzx
      exact ⟨h0 q.1.1.1 ▸ hz0, q.2.1⟩
    · exact ⟨_, (hG b β _ hx).2 ⟨⟨⟨(x, 0), hxM, Submodule.zero_mem _⟩, rfl⟩,
        hx0.trans_eq (h0 x.1).symm⟩, rfl⟩
  have hbox (b) : IsOpen {x : Total (r + 1) d l | x.2 ∈ boxFamily (J b)} :=
    (isOpen_boxes (J b)).preimage continuous_snd
  have hSI (β) {x : Total (r + 1) d l} (hx : x ∈ S β) : x.2 ∈ boxFamily I := by
    obtain ⟨z, hz, hzx⟩ := hx
    exact congrArg Prod.snd hzx ▸ hGI β z hz
  have hhalf (b β) {x : Total (r + 1) d l} (hx : x ∈ S β) (hxb : x.2 ∈ boxFamily (J b)) :
      IsHalfAt n (boxDomain I) (S β) (τ b β).M x := by
    have hxM := ((hSτ b β hxb).1 hx).2
    have hI : (boxDomain I).dirs x.2 ⊆ (boxDomain (J b)).dirs x.2 := fun j ⟨i, hi, hxi⟩ =>
      ⟨i, hi, hcut b x.2 hxb i hxi⟩
    refine ⟨hxM, (τ b β).submersion, ((τ b β).hasEquationAt hxM).congr (.of_forall fun _ => .rfl)
      (hJ b β ▸ hI), ?_, fun hx0 => ?_⟩
    · filter_upwards [(hbox b).mem_nhds hxb] with y hy hy0
      exact (hSτ b β hy).trans (and_iff_right hy0)
    · obtain ⟨u, hu, hu0, huc⟩ := (htr b β).exists_mem_verticalSpace hxM hx0
      exact ⟨u, hu, hu0, fun j hj => huc j (hI hj)⟩
  have hcov {x : Total (r + 1) d l} (hx : x.2 ∈ boxFamily I) : ∃ b, x.2 ∈ boxFamily (J b) :=
    mem_iUnion.1 (hIJ.le hx)
  have hSb (β) : Bornology.IsBounded (Prod.fst '' S β) := by
    refine (Bornology.isBounded_iUnion.2 fun b => (τ b β).isBounded).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb⟩ := hcov (hSI β hx)
    exact mem_iUnion.2 ⟨b, x, ((hSτ b β hb).1 hx).2, rfl⟩
  have hS (β) : IsHalfFamily n (boxDomain I) (S β) := by
    refine ⟨fun x hx => ?_, fun x => hSI β, fun x hx hxI => ?_, fun x hx => ?_⟩
    · obtain ⟨b, hb⟩ := hcov (hSI β hx)
      exact ((hSτ b β hb).1 hx).1
    · obtain ⟨b, hb⟩ := hcov hxI
      have h1 := (hbox b).inter_closure ⟨hb, hx⟩
      have h2 : IsClosed {x : Total (r + 1) d l | 0 ≤ x.1 0} :=
        isClosed_le continuous_const (by fun_prop)
      exact (hSτ b β hb).2 ⟨closure_minimal (fun y hy => ((hSτ b β hy.1).1 hy.2).1) h2 h1,
        (τ b β).isClosed x (closure_mono (fun y hy => ((hSτ b β hy.1).1 hy.2).2) h1)
          (hJ b β ▸ hb)⟩
    · obtain ⟨b, hb⟩ := hcov (hSI β hx)
      exact ⟨_, hhalf b β hx hb⟩
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun β β' hβ =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hβ) hx hx'
  -- straighten them and continue them beyond the hyperplane
  obtain ⟨Ψ, h⟩ := exists_isCollarMap hS hSdisj
  have hstr (β) := h.exists_str (F := F) (E := E) hS (β := β) (G := G β) (fun z hz => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hIJ.le (hGI β z hz))
      obtain ⟨⟨q, rfl⟩, -⟩ := (hG b β z hb).1 hz
      exact ⟨q.1.1, ⟨_, hz, rfl⟩, rfl⟩) fun x hx => by
    obtain ⟨b, hb⟩ := hcov (hSI β hx)
    refine ⟨_, _, hhalf b β hx hb, (τ b β).isBundleMap_total, ?_⟩
    filter_upwards [(hbox b).mem_nhds hb] with y hy hyS z hz
    refine (hG b β z (congrArg Prod.snd hz ▸ hy)).trans (and_iff_left ?_)
    exact ((hS β).nonneg y hyS).trans_eq ((h0 y.1).symm.trans (congrArg (fun x => x.1 0) hz).symm)
  choose s hs using hstr
  obtain ⟨σ, hσI, hσ, hσs⟩ := CollaredFamily.exists_strSimplex hd
    (σ := fun β => h.straighten hS β) (fun β => h.isBounded (hSb β) fun _ hx => hx.2)
    (fun β β' hβ => Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (hSdisj hβ) hx.2 hx'.2) s
  have hemb (β) := IsCutEmbedding.exists_strSimplex (σ := σ β)
    ((hσI β).symm ▸ h.toIsCutEmbedding)
  choose T hTI hTM hTG using hemb
  have hI {β} {x : Total (r + 1) d l} (hx : x ∈ (σ β).M) : x.2 ∈ boxFamily I :=
    hσI β ▸ (σ β).subset_box x hx
  let P (y : Total (r + 1) d l × ((Fin (r + 1) → ℝ) × (Fin d → ℝ))) (w : TotalSpace F E) :=
    GraphInf.ofVector (imagePoint Ψ y.1) (imageVec Ψ y.1 y.2) w
  have hTG' (β) : (T β).graphInf ∩ GraphInf.halfSpace F E d l = G β := by
    ext z
    refine ⟨fun ⟨hz, hz0⟩ => ?_, fun hz => ?_⟩
    · obtain ⟨q, rfl⟩ := (hTG β).le hz
      have h1 : 0 ≤ q.1.1.1 0 := sign_nonneg_iff.1 ((sign_nonneg_iff.2
        (hz0.trans_eq (h0 (imagePoint Ψ q.1.1).1))).trans_eq (h.sign _ (hI q.2.1)))
      obtain ⟨q', hq⟩ := (hσs β).2.le ⟨⟨q, rfl⟩, h1.trans_eq (h0 q.1.1.1).symm⟩
      obtain ⟨h2, h3⟩ := GraphInf.ofVector_inj hq
      exact (hs β).ge ⟨q', congrArg₂ P h2 h3⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.1 (hIJ.le (hGI β z hz))
      refine ⟨?_, ((hG b β z hb).1 hz).2⟩
      obtain ⟨q', rfl⟩ := (hs β).le hz
      obtain ⟨⟨q, hq⟩, -⟩ := (hσs β).2.ge ⟨q', rfl⟩
      obtain ⟨h2, h3⟩ := GraphInf.ofVector_inj hq
      exact (hTG β).ge ⟨q, congrArg₂ P h2 h3⟩
  -- over the hyperplane nothing has changed
  have hT (β) {z} (hz : z ∈ (T β).graphInf) (hz0 : z.1.1.1 0 = 0) : ∃ b, z.1.1.2 ∈ boxFamily (J b) ∧
      z ∈ (τ b β).graphInf ∧ ∀ z' ∈ (τ b β).graphInf, z'.1.1 = z.1.1 → z' ∈ (T β).graphInf := by
    have h1 := (hTG' β).le ⟨hz, hz0.ge⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hIJ.le (hGI β z h1))
    refine ⟨b, hb, ((hG b β z hb).1 h1).1, fun z' hz' hzz => ((hTG' β).ge ?_).1⟩
    exact (hG b β z' (congrArg Prod.snd hzz ▸ hb)).2
      ⟨hz', hz0.ge.trans_eq (congrArg (fun x => x.1 0) hzz).symm⟩
  obtain ⟨p, hp⟩ := StableBdryTuple.exists_of_strSimplex (τ := T) (fun β => (hTI β).trans (hσI β))
    (fun β β' hβ => Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := (hTM β).le hx
      obtain ⟨y', hy', hyy⟩ := (hTM β').le hx'
      exact Set.disjoint_left.1 (hσ hβ) hy (h.injOn (hI hy') (hI hy) hyy ▸ hy')) fun β => by
    refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h1 h2 => ?_⟩ <;>
      obtain ⟨b, hb, hzτ, hb'⟩ := hT β hz hz0
    · obtain ⟨z', hz', hzz, h3⟩ := (htr b β).1 z hzτ hz0
      exact ⟨z', hb' z' hz' hzz, hzz, h3⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 (hcut b _ hb i (mem_iUnion.2 ⟨j, h1, h2⟩))
      obtain ⟨z', hz', hzz, h3⟩ := (htr b β).2 i c z hzτ hz0 hc.1 hc.2
      exact ⟨z', hb' z' hz' hzz, hzz, h3⟩
  exact ⟨p, hp.trans (Prod.ext rfl (funext hTG'))⟩

/-- **Bordisms with coloured boundary are local.** Let `d` be positive, and let the boxes of the
intervals `I` be covered by finitely many boxes whose cuts contain those of `I`. Subsets `G β` of
the graph space over the boxes of `I` form a simplex of tuples of bordisms with coloured boundary if
their parts over the boxes of the cover do. -/
theorem exists_stableBdryTuple_of_cover (hd : 0 < d) {I : ∀ i, IntSimplex (k i) l}
    {G : Fin m → Set (GraphInf F E d l)} {ι : Type*} [Finite ι] {κ : ι → Fin d → ℕ}
    (p : ∀ b, StableBdryTuple F E n d m (κ b) l) (hI : boxFamily I = ⋃ b, boxFamily (p b).1.1)
    (hcut : ∀ b, ∀ q ∈ boxFamily (p b).1.1, ∀ i, q.1 i ∈ cuts (I i) q.2 →
      q.1 i ∈ cuts ((p b).1.1 i) q.2)
    (hGI : ∀ β, ∀ z ∈ G β, z.1.1.2 ∈ boxFamily I)
    (hG : ∀ b β, G β ∩ {z | z.1.1.2 ∈ boxFamily (p b).1.1} = (p b).1.2 β) :
    ∃ p : StableBdryTuple F E n d m k l, p.1 = (I, G) := by
  choose q hqI htr hq using fun b => (p b).2
  choose r σ hσI hσ using fun b => (q b).2.1
  obtain ⟨R, hR⟩ := Finite.exists_le r
  choose τ hτI hτ using fun b β => (σ b β).exists_graphInf_eq ((hR b).trans R.le_succ)
  have hG' (b β) {z} (hz : z.1.1.2 ∈ boxFamily (p b).1.1) :
      z ∈ G β ↔ z ∈ (τ b β).graphInf ∩ GraphInf.halfSpace F E d l := by
    rw [hτ, hσ, ← hq, ← hG]
    exact (and_iff_left hz).symm
  refine exists_stableBdryTuple_of_strSimplex hd (J := fun b => (p b).1.1) (τ := τ)
    (fun b β => (hτI b β).trans ((hσI b β).trans (hqI b))) hI hcut
    (fun b β => by rw [hτ, hσ]; exact htr b β) hGI (fun b β z => hG' b β) fun β β' hβ =>
      Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hI.le (hGI β z hz))
  have h1 := ((hG' b β hb).1 hz).1
  have h2 := ((hG' b β' (congrArg Prod.snd hzz ▸ hb)).1 hz').1
  rw [hτ, hσ] at h1 h2
  exact Set.disjoint_left.1 ((q b).2.2 hβ) ⟨z, h1, rfl⟩ ⟨z', h2, hzz⟩

end HigherBord

end
