import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigKan

/-!
# Recorded products are glued over parts of the parameters

Apart from the continuity of what is recorded, recorded products are a condition on each member of
a family; continuity is decided on finitely many closed parts of the parameters.  So bands and
recorded products form classes for excision: they are kept by pullbacks, trimmings and insertions,
are decided near each parameter and are glued over horns, given that walls can be smoothed along
links over closed covers.

## Main definitions

* `CobordismSingularities.Structured.Excision.HasGluedCollarWalls X`: recorded walls smoothed over
  covers.

## Main results

* `CobordismSingularities.Structured.Excision.IsCollared.of_atParam`: all but continuity is
  decided at single parameters.
* `CobordismSingularities.Structured.Excision.IsCollared.of_cover`: gluing over embedded parts.
* `isExcisionClass_bandSub`, `isExcisionClass_collarSub`, `isExcisionClass_collarLowerSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (atParam)
open CobordismLow.DimensionOne (pullField pullPoint)
open CobordismSingularities.Excision (collarPoint coordPart IsExcisionClass exists_band_range
  exists_band_of_closed_cover)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

/-- A map is continuous when it is so on closed sets of which finitely many are a neighbourhood of
each point. -/
theorem continuous_of_closed_cover {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {ι : Type*} {C : ι → Set Y} (hC : ∀ j, IsClosed (C j)) {f : Y → Z}
    (hf : ∀ j, ContinuousOn f (C j))
    (hcov : ∀ y, ∃ J : Finset ι, ∀ᶠ z in 𝓝 y, ∃ j ∈ J, z ∈ C j) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨J, hJ⟩ := hcov y
  have hU : ContinuousWithinAt f (⋃ j ∈ (J : Set ι), C j) y := by
    rw [ContinuousWithinAt, nhdsWithin_biUnion J.finite_toSet, tendsto_iSup]
    refine fun j ↦ tendsto_iSup.2 fun _ ↦ ?_
    by_cases hy : y ∈ C j
    · exact hf j y hy
    · exact continuousWithinAt_of_notMem_closure (by rwa [(hC j).closure_eq])
  exact hU.continuousAt (hJ.mono fun z ⟨j, hj, hz⟩ ↦ mem_iUnion₂.2 ⟨j, hj, hz⟩)

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ}
  {a b : SimplexCategory} {D E : Set ℝ}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}

/-- **Apart from continuity recorded products are decided at single parameters.** -/
theorem IsCollared.of_atParam
    (h : ∀ s, IsCollared (atParam σ s) D E fun p ↦ δ (pullPoint _ σ.family p))
    (hclass : Continuous fun p : {p // δ p ≠ none} ↦
      (δ p.1).get (Option.ne_none_iff_isSome.1 p.2))
    (hwalls : ∀ j : ℕ, IsRegularWalls (Set.ofPred fun
      w : ((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
          ((ℕ → ℝ) × (ℕ → ℝ)) ↦
        ∃ (h : w.1.1.1 ∈ σ.family.total) (r : StratumRep X (Fin.last k).succ),
          δ ⟨_, h⟩ = some (Quotient.mk _ r) ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j))
    (htranslated : ∀ (i' : Fin ((Fin.last k : Fin (k + 1)) : ℕ)),
      ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
        ∀ p : σ.family.total, timeParam p.1 ∈ O →
          ∀ r, δ p = some (Quotient.mk _ r) → IsTranslated (Fin.last k) i' c r)
    (hwall : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p q : σ.family.total, timeParam p.1 ∈ O → codim (value σ p) ≤ k →
        |coordPart n p.1.1.1 0| < c → collarPoint k q.1 = wallPoint k p.1 →
          ∀ r : StratumRep X (Fin.last k).succ, value σ q = mkValue (Fin.last k).succ r →
            δ p = some (Quotient.mk _ (r.addRadial (k + 1)))) : IsCollared σ D E δ := by
  let pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  let up : ∀ p : σ.family.total, (atParam σ p.1.2).family.total := fun p ↦ ⟨(p.1.1, pt),
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2; mem_iUnion.2 ⟨β, hβ⟩⟩
  let down : ∀ s, (atParam σ s).family.total → σ.family.total := fun s p ↦ ⟨(p.1.1, s),
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2; mem_iUnion.2 ⟨β, hβ⟩⟩
  have hcol : ∀ p q : σ.family.total, ∀ e : collarPoint k q.1 = collarPoint k p.1,
      ∃ q' : (atParam σ p.1.2).family.total, down _ q' = q ∧
        collarPoint k q'.1 = collarPoint k (up p).1 := by
    rintro p ⟨⟨y, s⟩, hq⟩ e
    obtain rfl : s = p.1.2 := (congrArg Prod.snd e :)
    exact ⟨up ⟨(y, p.1.2), hq⟩, rfl,
      Prod.ext (congrArg (fun w : Point n a.len ↦ w.1) e :) rfl⟩
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e β hβ ↦ ?_, hwall,
    fun p hp ↦ (h p.1.2).off (up p) hp, hclass, hwalls, htranslated⟩
  · obtain ⟨β, hf, hw, hall, hex⟩ := (h p.1.2).product (up p) hp hr
    refine ⟨β, hf, hw, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨q, rfl, e'⟩ := hcol p q e
      obtain ⟨⟨w, hw', j, e₀, r, hE, pt', r', hover, h₁, h₂⟩, hrec⟩ := hall q e' hq
      obtain rfl := hw'
      exact ⟨⟨_, rfl, j, e₀, r, hE, pt', r', hover,
        Prod.ext (congrArg (fun w : Point n 0 ↦ w.1) h₁ :) rfl, h₂⟩, hrec⟩
    · obtain ⟨w, rfl, j, e₀, r, hE, pt', r', hover, h₁, h₂⟩ := hz
      obtain ⟨q, hq, hqz⟩ := hex ((z.1.1, pt), z.2)
        ⟨_, rfl, j, e₀, r, hE, pt', r', hover,
          Prod.ext (congrArg (fun z : Point n a.len ↦ z.1) h₁ :) rfl, h₂⟩
      refine ⟨down _ q, Prod.ext (congrArg (fun w : Point n 0 ↦ w.1) hq :) rfl,
        Prod.ext (Prod.ext (congrArg (fun w : Point n 0 × ConfigValue X ↦ w.1.1) hqz :) ?_)
          (congrArg Prod.snd hqz :)⟩
      exact (congrArg (fun z : Point n a.len ↦ z.2) h₁ :).symm
  · obtain ⟨q, rfl, e'⟩ := hcol p q e
    exact (h p.1.2).part (up p) q hp hq hr e' β hβ

variable (X) in
/-- The walls of recorded classes can be smoothed along links over closed covers: when they are
continuous and, over finitely many embedded closed parts of the parameters near each, regular,
and recorded at an open set of radials among those with products, they are regular. -/
def HasGluedCollarWalls : Prop :=
  ∀ {m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) (D E : Set ℝ)
    (δ : σ.family.total → Option (StratumValue X (Fin.last k).succ))
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) {ι : Type}
    {e : ι → SimplexCategory}
    (v : ∀ j, C(Canon.TopologicalSimplex (e j).len, Canon.TopologicalSimplex a.len)),
    IsOpen E → E ⊆ D → (∀ j, Function.Injective (v j)) →
    (∀ j, IsCollared (pullField (v j) σ) D E fun p ↦ δ (pullPoint _ σ.family p)) →
    (∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j)) →
    ∀ j : ℕ,
      let S : Set (((Point n b.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
          ((ℕ → ℝ) × (ℕ → ℝ))) := Set.ofPred fun w ↦
        ∃ (h : w.1.1.1 ∈ (pullField u σ).family.total) (r : StratumRep X (Fin.last k).succ),
          δ (pullPoint u σ.family ⟨_, h⟩) = some (Quotient.mk _ r) ∧ r.frame = w.1.1.2 ∧
            (w.1.2, w.2) ∈ r.walls j
      (∃ g, ContinuousOn g (Prod.fst '' S) ∧ ∀ w ∈ S, w.2 = g w.1) → IsRegularWalls S

variable (σ δ) in
/-- **Gluing.** Recorded products of pullbacks along embedded parts of the parameters, of which
finitely many cover near each parameter in the range of a map, give those of the pullback along
the map. -/
theorem IsCollared.of_cover (hX : HasGluedCollarWalls X)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) {ι : Type}
    {e : ι → SimplexCategory}
    (v : ∀ j, C(Canon.TopologicalSimplex (e j).len, Canon.TopologicalSimplex a.len))
    (hE : IsOpen E) (hED : E ⊆ D) (hv : ∀ j, Function.Injective (v j))
    (h : ∀ j, IsCollared (pullField (v j) σ) D E fun p ↦ δ (pullPoint _ σ.family p))
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j)) :
    IsCollared (pullField u σ) D E fun p ↦ δ (pullPoint u σ.family p) := by
  have hemb : ∀ j, Topology.IsClosedEmbedding (v j) :=
    fun j ↦ (v j).continuous.isClosedEmbedding (hv j)
  let inv : ∀ j, range (v j) → Canon.TopologicalSimplex (e j).len :=
    fun j ↦ (hemb j).isEmbedding.toHomeomorph.symm
  have hinv : ∀ j (t : range (v j)), v j (inv j t) = t := fun j t ↦
    congrArg Subtype.val ((hemb j).isEmbedding.toHomeomorph.apply_symm_apply t)
  have hinvc : ∀ j, Continuous (inv j) := fun j ↦ Homeomorph.continuous _
  -- the pieces are closed and finitely many of them are a neighbourhood
  have hcov' : ∀ {Y : Type} [TopologicalSpace Y] (π : Y → Canon.TopologicalSimplex b.len),
      Continuous π → ∀ y, ∃ J : Finset ι, ∀ᶠ z in 𝓝 y,
        ∃ j ∈ J, z ∈ {z | u (π z) ∈ range (v j)} := fun π hπ y ↦ by
    obtain ⟨J, hJ⟩ := hcov (π y)
    exact ⟨J, (((u.continuous.comp hπ).tendsto y).eventually hJ).mono fun z hz ↦ hz ⟨π z, rfl⟩⟩
  have hclosed : ∀ {Y : Type} [TopologicalSpace Y] (π : Y → Canon.TopologicalSimplex b.len),
      Continuous π → ∀ j, IsClosed {z | u (π z) ∈ range (v j)} := fun π hπ j ↦
    (hemb j).isClosed_range.preimage (u.continuous.comp hπ)
  have hget : ∀ {o o' : Option (StratumValue X (Fin.last k).succ)} {ho ho'},
      o = o' → o.get ho = o'.get ho' := by
    intro o o' ho ho' e
    subst e
    rfl
  refine IsCollared.of_atParam (fun s ↦ ?_) ?_ (fun j ↦ hX σ D E δ u v hE hED hv h hcov j ?_)
    (fun i' q hq ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨J, hJ⟩ := hcov s
    obtain ⟨j, -, t, ht⟩ := hJ.self_of_nhds ⟨s, rfl⟩
    refine IsCollared.of_restriction (c := ContinuousMap.const _ t) (φ := some) ⟨?_, ?_, ?_⟩ (h j)
      fun p ↦ ?_
    · intro q hq
      show ((q.1, v j t) : (Fin n → ℝ) × Canon.TopologicalSimplex a.len) ∈
        σ.family.intervals.box
      rw [ht]
      exact hq
    · intro β p
      refine ⟨fun hp ↦ ⟨((atParam (pullField u σ) s).family.isBordismFamily β).mem_box p hp,
        β, rfl, ?_⟩, fun ⟨_, β', hβ, hp⟩ ↦ ?_⟩
      · show ((p.1, v j t) : Point n a.len) ∈ σ.family.part β
        rw [ht]
        exact hp
      · obtain rfl := Option.some.inj hβ
        show ((p.1, u s) : Point n a.len) ∈ σ.family.part β'
        rw [← ht]
        exact hp
    · intro p hp hp'
      exact congrArg (value σ) (Subtype.ext (Prod.ext rfl ht.symm))
    · exact congrArg δ (Subtype.ext (Prod.ext rfl ht.symm))
  · let π : {p : (pullField u σ).family.total // δ (pullPoint u σ.family p) ≠ none} →
        Canon.TopologicalSimplex b.len := fun p ↦ p.1.1.2
    have hπ : Continuous π :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine continuous_of_closed_cover (hclosed π hπ) (fun j ↦ ?_) (hcov' π hπ)
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ p : {p | u (π p) ∈ range (v j)},
        ((p.1.1.1.1, inv j ⟨_, p.2⟩) : Point n (e j).len) ∈ (pullField (v j) σ).family.total :=
      fun p ↦ by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 (pullPoint u σ.family p.1.1).2
        refine mem_iUnion.2 ⟨β, ?_⟩
        show ((p.1.1.1.1, v j (inv j ⟨_, p.2⟩)) : Point n a.len) ∈ σ.family.part β
        rw [hinv]
        exact hβ
    have heq : ∀ p, δ (pullPoint (v j) σ.family ⟨_, hmem p⟩) = δ (pullPoint u σ.family p.1.1) :=
      fun p ↦ congrArg δ (Subtype.ext (Prod.ext rfl (hinv j ⟨_, p.2⟩)))
    have hlift : Continuous fun p : {p | u (π p) ∈ range (v j)} ↦
        (⟨⟨_, hmem p⟩, fun h ↦ p.1.2 ((heq p).symm.trans h)⟩ :
          {q : (pullField (v j) σ).family.total // δ (pullPoint (v j) σ.family q) ≠ none}) :=
      Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_subtype_val))).prodMk ((hinvc j).comp
            ((u.continuous.comp (hπ.comp continuous_subtype_val)).subtype_mk _))) _) _
    refine ((h j).continuous_class.comp hlift).congr fun p ↦ ?_
    simp only [Function.comp_apply, domRestrict_apply]
    exact hget (heq p)
  · let map (c : ℕ) (f : C(Canon.TopologicalSimplex c, Canon.TopologicalSimplex a.len))
        (z : (Point n c × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) :
        (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) :=
      (((z.1.1.1, f z.1.1.2), z.1.2), z.2)
    let graph (c : SimplexCategory)
        (f : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)) :
        Set (((Point n c.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
          ((ℕ → ℝ) × (ℕ → ℝ))) := Set.ofPred fun w ↦
      ∃ (h : w.1.1.1 ∈ (pullField f σ).family.total) (r : StratumRep X (Fin.last k).succ),
        δ (pullPoint f σ.family ⟨_, h⟩) = some (Quotient.mk _ r) ∧ r.frame = w.1.1.2 ∧
          (w.1.2, w.2) ∈ r.walls j
    let G : Set (((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ))) := Set.ofPred fun w ↦
      ∃ (h : w.1.1.1 ∈ σ.family.total) (r : StratumRep X (Fin.last k).succ),
        δ ⟨_, h⟩ = some (Quotient.mk _ r) ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j
    have hgraph : ∀ (c : SimplexCategory)
        (f : C(Canon.TopologicalSimplex c.len, Canon.TopologicalSimplex a.len)),
        Prod.map (map c.len f) id ⁻¹' G = graph c f := fun c f ↦ by
      ext w
      constructor
      · rintro ⟨hp, r, hr⟩
        obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
        exact ⟨mem_iUnion.2 ⟨β, hβ⟩, r, hr⟩
      · rintro ⟨hp, r, hr⟩
        exact ⟨(pullPoint f σ.family ⟨_, hp⟩).2, r, hr⟩
    obtain ⟨g, hg, hgeq⟩ := exists_continuousOn_graph_of_cover (S := G) (L := map b.len u)
      (by fun_prop) (V := fun p ↦ map (e p).len (v p))
      (fun p ↦ ((Topology.IsClosedEmbedding.id.prodMap (hemb p)).prodMap
        Topology.IsClosedEmbedding.id).prodMap Topology.IsClosedEmbedding.id)
      (fun p ↦ by
        obtain ⟨g, hg, hgeq⟩ := ((h p).regular_walls j).1
        exact ⟨g, (hgraph (e p) (v p)).symm ▸ hg, fun w hw ↦
          hgeq w ((hgraph (e p) (v p)).le hw)⟩)
      fun z ↦ by
        obtain ⟨J, hJ⟩ := hcov z.1.1.2
        refine ⟨J, ?_⟩
        filter_upwards [((continuous_snd.comp (continuous_fst.comp continuous_fst)).tendsto
          (map b.len u z)).eventually hJ] with y hy hyr
        obtain ⟨p, hp, t, ht⟩ := hy (by obtain ⟨y, rfl⟩ := hyr; exact ⟨_, rfl⟩)
        exact ⟨p, hp, (((y.1.1.1, t), y.1.2), y.2),
          Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl⟩
    rw [hgraph b u] at hg
    exact ⟨g, hg, fun w hw ↦ hgeq w ((hgraph b u).ge hw)⟩
  · obtain ⟨J, hJ⟩ := hcov q.2
    let Φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → ℝ → Prop := fun z c ↦
      ∀ p : σ.family.total, timeParam p.1 = z →
        ∀ r, δ p = some (Quotient.mk _ r) → IsTranslated (Fin.last k) i' c r
    let f : ∀ j, (Fin n → ℝ) × Canon.TopologicalSimplex (e j).len →
        (Fin n → ℝ) × Canon.TopologicalSimplex a.len := fun j z ↦ (z.1, v j z.2)
    have hf : ∀ j, Topology.IsClosedEmbedding (f j) := fun j ↦
      Topology.IsClosedEmbedding.id.prodMap (hemb j)
    obtain ⟨c, hc, hev⟩ := exists_band_of_closed_cover (Φ := Φ) J
      (fun z c c' hle hz p hp r hr j hj e U pt V hw he d b hd hdc ↦
        hz p hp r hr j hj e U pt V hw he d b hd (hdc.trans_le hle))
      (C := fun j ↦ range (f j)) (fun j _ ↦ (hf j).isClosed_range) (S := {z | z.2 ∈ range u})
      (q := (q.1, u q.2)) (by
        filter_upwards [(continuous_snd.tendsto _).eventually hJ] with z hz hzu
        obtain ⟨j, hj, t, ht⟩ := hz hzu
        exact ⟨j, hj, (z.1, t), Prod.ext rfl ht⟩)
      fun j _ ⟨w, hw⟩ ↦ by
        have hwbox : w ∈ (pullField (v j) σ).family.intervals.box := by
          show f j w ∈ σ.family.intervals.box
          rw [hw]
          exact hq
        obtain ⟨O, hO, hwO, ε, hε, htr⟩ := (h j).translated i' w hwbox
        rw [← hw]
        refine exists_band_range (hf j).isInducing ⟨ε, hε, ?_⟩
        filter_upwards [hO.mem_nhds hwO] with z hz
        intro p hp r hr
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        have hpt : p.1.2 = v j z.2 := congrArg Prod.snd hp
        have hp' : ((p.1.1, z.2) : Point n (e j).len) ∈ (pullField (v j) σ).family.total := by
          refine mem_iUnion.2 ⟨β, ?_⟩
          show ((p.1.1, v j z.2) : Point n a.len) ∈ σ.family.part β
          rw [← hpt]
          exact hβ
        have heq : δ (pullPoint (v j) σ.family ⟨_, hp'⟩) = δ p :=
          congrArg δ (Subtype.ext (Prod.ext rfl hpt.symm))
        refine htr ⟨_, hp'⟩ ?_ r (heq.trans hr)
        show ((p.1.1.2, z.2) : (Fin n → ℝ) × Canon.TopologicalSimplex (e j).len) ∈ O
        rw [show p.1.1.2 = z.1 from congrArg Prod.fst hp]
        exact hz
    have hu : Continuous fun z : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦
        ((z.1, u z.2) : (Fin n → ℝ) × Canon.TopologicalSimplex a.len) :=
      continuous_fst.prodMk (u.continuous.comp continuous_snd)
    obtain ⟨O, hOsub, hO, hqO⟩ := _root_.mem_nhds_iff.1 ((hu.tendsto q).eventually hev)
    exact ⟨O, hO, hqO, c, hc, fun p hp r hr ↦
      hOsub hp ⟨p.1.2, rfl⟩ (pullPoint u σ.family p) rfl r hr⟩
  · obtain ⟨J, hJ⟩ := hcov q.2
    let Φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → ℝ → Prop := fun z c ↦
      ∀ p p' : σ.family.total, timeParam p.1 = z → codim (value σ p) ≤ k →
        |coordPart n p.1.1.1 0| < c → collarPoint k p'.1 = wallPoint k p.1 →
          ∀ r : StratumRep X (Fin.last k).succ, value σ p' = mkValue (Fin.last k).succ r →
            δ p = some (Quotient.mk _ (r.addRadial (k + 1)))
    let f : ∀ j, (Fin n → ℝ) × Canon.TopologicalSimplex (e j).len →
        (Fin n → ℝ) × Canon.TopologicalSimplex a.len := fun j z ↦ (z.1, v j z.2)
    have hf : ∀ j, Topology.IsClosedEmbedding (f j) := fun j ↦
      Topology.IsClosedEmbedding.id.prodMap (hemb j)
    obtain ⟨c, hc, hev⟩ := exists_band_of_closed_cover (Φ := Φ) J
      (fun z c c' hle hz p p' hp hk' hr ↦ hz p p' hp hk' (hr.trans_le hle))
      (C := fun j ↦ range (f j)) (fun j _ ↦ (hf j).isClosed_range) (S := {z | z.2 ∈ range u})
      (q := (q.1, u q.2)) (by
        filter_upwards [(continuous_snd.tendsto _).eventually hJ] with z hz hzu
        obtain ⟨j, hj, t, ht⟩ := hz hzu
        exact ⟨j, hj, (z.1, t), Prod.ext rfl ht⟩)
      fun j _ ⟨w, hw⟩ ↦ by
        have hwbox : w ∈ (pullField (v j) σ).family.intervals.box := by
          show f j w ∈ σ.family.intervals.box
          rw [hw]
          exact hq
        obtain ⟨O, hO, hwO, ε, hε, hwall⟩ := (h j).wall w hwbox
        rw [← hw]
        refine exists_band_range (hf j).isInducing ⟨ε, hε, ?_⟩
        filter_upwards [hO.mem_nhds hwO] with z hz
        intro p p' hp hk' hr hcol r hx
        have hpt : p.1.2 = v j z.2 := congrArg Prod.snd hp
        have hpt' : p'.1.2 = v j z.2 := (congrArg Prod.snd hcol :).trans hpt
        have hmem : ∀ q : σ.family.total, q.1.2 = v j z.2 →
            ((q.1.1, z.2) : Point n (e j).len) ∈ (pullField (v j) σ).family.total := by
          intro q hqt
          obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
          refine mem_iUnion.2 ⟨β, ?_⟩
          show ((q.1.1, v j z.2) : Point n a.len) ∈ σ.family.part β
          rw [← hqt]
          exact hβ
        have heq : ∀ (q : σ.family.total) (hqt : q.1.2 = v j z.2),
            pullPoint (v j) σ.family ⟨_, hmem q hqt⟩ = q :=
          fun q hqt ↦ Subtype.ext (Prod.ext rfl hqt.symm)
        rw [← heq p hpt] at hk' hr ⊢
        rw [← heq p' hpt'] at hx
        refine hwall ⟨_, hmem p hpt⟩ ⟨_, hmem p' hpt'⟩ ?_ hk' hr
          (Prod.ext (congrArg (fun w : Point n a.len ↦ w.1) hcol :) rfl) r hx
        show ((p.1.1.2, z.2) : (Fin n → ℝ) × Canon.TopologicalSimplex (e j).len) ∈ O
        rw [show p.1.1.2 = z.1 from congrArg Prod.fst hp]
        exact hz
    have hu : Continuous fun z : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦
        ((z.1, u z.2) : (Fin n → ℝ) × Canon.TopologicalSimplex a.len) :=
      continuous_fst.prodMk (u.continuous.comp continuous_snd)
    obtain ⟨O, hOsub, hO, hqO⟩ := _root_.mem_nhds_iff.1 ((hu.tendsto q).eventually hev)
    exact ⟨O, hO, hqO, c, hc, fun p p' hp hk' hr hcol r hx ↦
      hOsub hp ⟨p.1.2, rfl⟩ (pullPoint u σ.family p) (pullPoint u σ.family p') rfl hk' hr
        (congrArg (fun w : Point n b.len ↦ ((w.1, u w.2) : Point n a.len)) hcol) r hx⟩

/-- Bands of pullbacks along embedded parts of the parameters glue. -/
theorem IsBand.of_cover (hX : HasGluedCollarWalls X)
    (σ : StructuredFamily (fieldStructure (bandType X)) m K a)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) {ι : Type}
    {e : ι → SimplexCategory}
    (v : ∀ j, C(Canon.TopologicalSimplex (e j).len, Canon.TopologicalSimplex a.len))
    (hv : ∀ j, Function.Injective (v j)) (h : ∀ j, IsBand (pullField (v j) σ))
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j)) :
    IsBand (pullField u σ) := by
  refine ⟨IsCollared.of_cover (forgetBand σ) (fun p ↦ (value σ p).2.2.get) hX u v isOpen_Iio
    Iio_subset_Iic_self hv
    (fun j ↦ (h j).collared) hcov, fun p ↦ ?_⟩
  obtain ⟨J, hJ⟩ := hcov p.1.2
  obtain ⟨j, -, t, ht⟩ := hJ.self_of_nhds ⟨_, rfl⟩
  have hmem : ((p.1.1, t) : Point n (e j).len) ∈ (pullField (v j) σ).family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (pullPoint u σ.family p).2
    refine mem_iUnion.2 ⟨β, ?_⟩
    show ((p.1.1, v j t) : Point n a.len) ∈ σ.family.part β
    rw [ht]
    exact hβ
  have hv' : value (pullField u σ) p = value (pullField (v j) σ) ⟨_, hmem⟩ :=
    congrArg (value σ) (Subtype.ext (Prod.ext rfl ht.symm))
  rw [hv']
  exact (h j).weight ⟨_, hmem⟩

/-- Recorded products of pullbacks along embedded parts of the parameters glue. -/
theorem IsCollarFamily.of_cover (hX : HasGluedCollarWalls X)
    (σ : StructuredFamily (fieldStructure (collarType X)) m K a)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) {ι : Type}
    {e : ι → SimplexCategory}
    (v : ∀ j, C(Canon.TopologicalSimplex (e j).len, Canon.TopologicalSimplex a.len))
    (hv : ∀ j, Function.Injective (v j)) (h : ∀ j, IsCollarFamily (pullField (v j) σ))
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j)) :
    IsCollarFamily (pullField u σ) :=
  IsCollared.of_cover (forgetCollar σ) (fun p ↦ (value σ p).2.get) hX u v isOpen_univ subset_rfl
    hv h hcov

variable (X)

/-- The families with the fixed band are glued over closed covers of parameters. -/
theorem isGlued_bandedSub (hX : HasGluedCollarWalls X) : IsGlued (bandedSub X) :=
  fun {_ l l'} u _ {_ e} v hv h hcov ↦
    IsBand.of_cover (a := ⦋l⦌) (b := ⦋l'⦌) hX _ u (e := fun j ↦ ⦋e j⦌) v hv h hcov

/-- The families with recorded products are glued over closed covers of parameters. -/
theorem isGlued_recordedSub (hX : HasGluedCollarWalls X) : IsGlued (recordedSub X) :=
  fun {_ l l'} u _ {_ e} v hv h hcov ↦
    IsCollarFamily.of_cover (a := ⦋l⦌) (b := ⦋l'⦌) hX _ u (e := fun j ↦ ⦋e j⦌) v hv h hcov

/-- A class pulled back along forgetting weights is glued when it is. -/
theorem isGlued_anyWeight {T : FieldType n} (W : Type) [TopologicalSpace W]
    {Z : Local.Sub (fieldBord T)} (h : IsGlued Z) :
    IsGlued (CobordismSingularities.Excision.anyWeight W Z) :=
  fun u x _ _ v hv hmem hcov ↦
    h u (((CobordismSingularities.Excision.forgetWeight T W).app _).app _ x) v hv hmem hcov

/-- A class pulled back along forgetting weights is kept by restrictions when it is. -/
theorem isRestrictionClosed_anyWeight {T : FieldType n} (W : Type) [TopologicalSpace W]
    {Z : Local.Sub (fieldBord T)}
    (h : CobordismSingularities.Excision.IsRestrictionClosed Z) :
    CobordismSingularities.Excision.IsRestrictionClosed
      (CobordismSingularities.Excision.anyWeight W Z) :=
  fun σ τ c φ hr hσ ↦
    h (((CobordismSingularities.Excision.forgetWeight T W).app _).app _ σ)
      (((CobordismSingularities.Excision.forgetWeight T W).app _).app _ τ) c φ
      ⟨hr.box, hr.part, fun p hp hp' ↦ congrArg Prod.fst (hr.value_eq p hp hp')⟩ hσ

/-- The configurations with the fixed band are kept by restrictions. -/
theorem isRestrictionClosed_bandSub :
    CobordismSingularities.Excision.IsRestrictionClosed (bandSub X) :=
  CobordismSingularities.Excision.IsRestrictionClosed.inter (isRestrictionClosed_bandedSub X)
    (isRestrictionClosed_anyWeight _ (isRestrictionClosed_configSub X))

/-- The collar families are kept by restrictions. -/
theorem isRestrictionClosed_collarSub :
    CobordismSingularities.Excision.IsRestrictionClosed (collarSub X) :=
  CobordismSingularities.Excision.IsRestrictionClosed.inter (isRestrictionClosed_recordedSub X)
    (isRestrictionClosed_anyWeight _ (isRestrictionClosed_configSub X))

/-- The collar families without deepest stratum are kept by restrictions. -/
theorem isRestrictionClosed_collarLowerSub :
    CobordismSingularities.Excision.IsRestrictionClosed (collarLowerSub X) :=
  CobordismSingularities.Excision.IsRestrictionClosed.inter (isRestrictionClosed_recordedSub X)
    (isRestrictionClosed_anyWeight _ (isRestrictionClosed_lowerSub X))

/-- **The configurations with the fixed band form a class for excision.** -/
theorem isExcisionClass_bandSub (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X) :
    IsExcisionClass (bandSub X) :=
  IsExcisionClass.of_glued (IsGlued.inter (isGlued_bandedSub X hX)
    (isGlued_anyWeight _ (isGlued_configSub X hW))) (isRestrictionClosed_bandSub X)

/-- **The collar families form a class for excision.** -/
theorem isExcisionClass_collarSub (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X) :
    IsExcisionClass (collarSub X) :=
  IsExcisionClass.of_glued (IsGlued.inter (isGlued_recordedSub X hX)
    (isGlued_anyWeight _ (isGlued_configSub X hW))) (isRestrictionClosed_collarSub X)

/-- **The collar families without deepest stratum form a class for excision.** -/
theorem isExcisionClass_collarLowerSub (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X) :
    IsExcisionClass (collarLowerSub X) :=
  IsExcisionClass.of_glued (IsGlued.inter (isGlued_recordedSub X hX)
    (isGlued_anyWeight _ (isGlued_lowerSub X hW))) (isRestrictionClosed_collarLowerSub X)

end CobordismSingularities.Structured.Excision
