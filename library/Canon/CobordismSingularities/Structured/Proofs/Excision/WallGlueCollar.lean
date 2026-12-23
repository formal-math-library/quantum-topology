import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlueKan

/-!
# Recorded walls smooth over closed covers of simplices

When the links have local projections and the radials at which classes are recorded form an open
set among those with products, the walls of recorded classes can be smoothed along links over
closed covers of parameters: the points with a recorded class are open in the family, their
classes continuous and translated, so regular walls glue.

## Main results

* `CobordismSingularities.Structured.Excision.isRegularWalls_collar`
* `CobordismSingularities.Structured.Excision.hasGluedCollarWalls`
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionOne (pullField pullPoint continuous_pullPoint)
open CobordismSingularities.Excision (coordPart)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- **Recorded walls glue.**  Over finitely many embedded closed parts of the parameters near each
in the range of a map, regular recorded walls with a continuous choice are regular on the
pullback, when classes are recorded at an open set of radials among those with products. -/
theorem isRegularWalls_collar (hX : HasLinkProjections X)
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) (D E : Set ℝ) (hE : IsOpen E)
    (hED : E ⊆ D) (δ : σ.family.total → Option (StratumValue X (Fin.last k).succ))
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) {ι : Type}
    {e : ι → SimplexCategory} (v : ∀ j, C(TopologicalSimplex (e j).len, TopologicalSimplex a.len))
    (hv : ∀ j, Function.Injective (v j))
    (h : ∀ j, IsCollared (pullField (v j) σ) D E fun p ↦ δ (pullPoint _ σ.family p))
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j))
    (j : ℕ) :
    let S : Set (((Point n b.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
        ((ℕ → ℝ) × (ℕ → ℝ))) := Set.ofPred fun w ↦
      ∃ (h : w.1.1.1 ∈ (pullField u σ).family.total) (r : StratumRep X (Fin.last k).succ),
        δ (pullPoint u σ.family ⟨_, h⟩) = some (Quotient.mk _ r) ∧ r.frame = w.1.1.2 ∧
          (w.1.2, w.2) ∈ r.walls j
    (∃ g, ContinuousOn g (Prod.fst '' S) ∧ ∀ w ∈ S, w.2 = g w.1) → IsRegularWalls S := by
  intro S hcont
  classical
  obtain ⟨J, hJ⟩ := exists_finset_cover hcov
  let τ : StructuredFamily (fieldStructure (configType X)) m K b := pullField u σ
  let δ' : τ.family.total → Option (StratumValue X (Fin.last k).succ) :=
    fun p ↦ δ (pullPoint u σ.family p)
  let C : J → Set (TopologicalSimplex b.len) := fun p ↦ {s | u s ∈ range (v p.1)}
  have hC : ∀ p, IsClosed (C p) := fun p ↦
    ((v p.1).continuous.isClosedEmbedding (hv p.1)).isClosed_range.preimage u.continuous
  have hcovC : ∀ s, ∃ p, s ∈ C p := fun s ↦
    let ⟨p, hp, hs⟩ := hJ s
    ⟨⟨p, hp⟩, hs⟩
  -- a point over a piece as a point of the piece
  have hpiece : ∀ (p : J) (x : τ.family.total) (hx : x.1.2 ∈ C p),
      ∃ q : (pullField (v p.1) σ).family.total,
        q.1 = (x.1.1, toPiece u (v p.1) (hv p.1) ⟨x.1.2, hx⟩) ∧
          pullPoint (v p.1) σ.family q = pullPoint u σ.family x := by
    intro p x hx
    have ht := apply_toPiece u (v p.1) (hv p.1) ⟨x.1.2, hx⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (pullPoint u σ.family x).2
    refine ⟨⟨(x.1.1, toPiece u (v p.1) (hv p.1) ⟨x.1.2, hx⟩), mem_iUnion.2 ⟨β, ?_⟩⟩, rfl,
      Subtype.ext (Prod.ext rfl ht)⟩
    show ((x.1.1, v p.1 _) : Point n a.len) ∈ σ.family.part β
    rw [ht]
    exact hβ
  have hpoint : ∀ x : τ.family.total, ∃ (p : J) (q : (pullField (v p.1) σ).family.total),
      δ (pullPoint (v p.1) σ.family q) = δ' x ∧ value (pullField (v p.1) σ) q = value τ x ∧
        q.1.1 = x.1.1 := fun x ↦
    let ⟨p, hp⟩ := hcovC x.1.2
    let ⟨q, hq, he⟩ := hpiece p x hp
    ⟨p, q, congrArg δ he, congrArg (value σ) he, congrArg Prod.fst hq⟩
  have hne : ∀ x, δ' x ≠ none ↔
      codim (value τ x) ≤ k ∧ |coordPart n x.1.1.1 0| ∈ E := by
    intro x
    obtain ⟨p, q, hδ, hval, hq⟩ := hpoint x
    rw [← hδ, ← hval, ← hq]
    refine ⟨fun hs ↦ ?_, fun ⟨hc, hr⟩ ↦ ?_⟩
    · by_contra hn
      rw [not_and_or, not_le] at hn
      exact hs ((h p.1).off q hn)
    · obtain ⟨β, -, -, hall, -⟩ := (h p.1).product q hc (hED hr)
      rw [show δ (pullPoint (v p.1) σ.family q) = _ from (hall q rfl hc).2 hr]
      exact Option.some_ne_none _
  -- the points with classes
  let D₀ : Set (Point n b.len) := {x | ∃ hx : x ∈ τ.family.total, δ' ⟨x, hx⟩ ≠ none}
  let κ : D₀ → StratumValue X (Fin.last k).succ := fun x ↦
    (δ' ⟨x.1, x.2.choose⟩).get (Option.ne_none_iff_isSome.1 x.2.choose_spec)
  have hκ : ∀ (x : D₀) r, κ x = Quotient.mk _ r ↔
      δ' ⟨x.1, x.2.choose⟩ = some (Quotient.mk _ r) := fun x r ↦ by
    rw [Option.eq_some_iff_get_eq]
    exact ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hS : S = classWalls D₀ κ j := Set.ext fun w ↦
    ⟨fun ⟨hx, r, hr, hw⟩ ↦
      ⟨⟨hx, fun hn ↦ Option.some_ne_none _ (hr.symm.trans hn)⟩, r, (hκ _ r).2 hr, hw⟩,
    fun ⟨hx, r, hr, hw⟩ ↦ ⟨hx.choose, r, (hκ _ r).1 hr, hw⟩⟩
  rw [hS] at hcont ⊢
  refine isRegularWalls_classWalls hX ?_ (fun x hx ↦ ?_) (fun x r hr ↦ ?_) (fun x₀ i' ↦ ?_) hcont
    fun _ ↦ ⟨J, inferInstance, C, hC, Eventually.of_forall hcovC, fun p ↦ ?_⟩
  · -- the classes are continuous
    refine (locallyFinite_of_finite fun p ↦ ({x | x.1.2 ∈ C p} : Set D₀)).continuous
      (iUnion_eq_univ_iff.2 fun x ↦ hcovC x.1.2)
      (fun p ↦ (hC p).preimage (continuous_snd.comp continuous_subtype_val))
      fun p ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    have hmem : ∀ x : ({x | x.1.2 ∈ C p} : Set D₀),
        ((x.1.1.1, toPiece u (v p.1) (hv p.1) ⟨x.1.1.2, x.2⟩) : Point n (e p.1).len) ∈
          (pullField (v p.1) σ).family.total := fun x ↦
      let ⟨q, hq, _⟩ := hpiece p ⟨x.1.1, x.1.2.choose⟩ x.2
      hq ▸ q.2
    have heq : ∀ x, δ (pullPoint (v p.1) σ.family ⟨_, hmem x⟩) =
        δ' ⟨x.1.1, x.1.2.choose⟩ := fun x ↦
      congrArg δ (Subtype.ext (Prod.ext rfl (apply_toPiece u (v p.1) (hv p.1) ⟨x.1.1.2, x.2⟩)))
    have hlift : Continuous fun x : ({x | x.1.2 ∈ C p} : Set D₀) ↦
        (⟨⟨_, hmem x⟩, fun hn ↦ x.1.2.choose_spec ((heq x).symm.trans hn)⟩ :
          {q : (pullField (v p.1) σ).family.total //
            δ (pullPoint (v p.1) σ.family q) ≠ none}) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((toPiece u (v p.1) (hv p.1)).continuous.comp ((continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
    refine ((h p.1).continuous_class.comp hlift).congr fun x ↦ ?_
    refine Option.some_injective _ ?_
    simp only [Function.comp_apply, domRestrict_apply, κ, Option.some_get]
    exact heq x
  · -- the points with classes are open in the family
    obtain ⟨hxt, hxδ⟩ := hx
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hxt
    obtain ⟨U, hU, hxU, π, hπ, hπM, hfix⟩ :=
      exists_projection_part (fieldTuple τ) (β := β) hβ
    -- near the point only its part is there
    have hbox : timeParam x ∈ τ.family.intervals.box := (τ.family.isBordismFamily β).mem_box x hβ
    let O : Set (Point n b.len) := ⋂ γ : {γ // γ ≠ β}, (closure (τ.family.part γ.1))ᶜ
    have hxO : x ∈ O := mem_iInter.2 fun γ hc ↦ Set.disjoint_left.1 (τ.family.disjoint γ.2.symm)
      hβ ((τ.family.isBordismFamily γ.1).isClosed x hc hbox)
    have hO : IsOpen O := isOpen_iInter_of_finite fun γ ↦ isClosed_closure.isOpen_compl
    have hcoord : Continuous fun p : τ.family.total ↦ |coordPart n p.1.1.1 0| :=
      ((continuous_apply (n + 2 + 0)).comp (continuous_fst.comp (continuous_fst.comp
        continuous_subtype_val))).abs
    have hopen : IsOpen ({p | codim (value τ p) ≤ k ∧ |coordPart n p.1.1.1 0| ∈ E} :
        Set τ.family.total) :=
      ((isOpen_discrete (Iic k)).preimage (continuous_codim.comp
        (τ.str : TangentField (configType X) τ.family.total).continuous_value)).inter
        (hE.preimage hcoord)
    obtain ⟨G, hG, hGeq⟩ := isOpen_induced_iff.1 hopen
    have hGD : ∀ y, ∀ hy : y ∈ τ.family.total, y ∈ G ↔ y ∈ D₀ := fun y hy ↦
      (Set.ext_iff.1 hGeq ⟨y, hy⟩).trans
        ⟨fun hc ↦ ⟨hy, (hne ⟨y, hy⟩).2 hc⟩, fun ⟨_, hc⟩ ↦ (hne ⟨y, hy⟩).1 hc⟩
    refine ⟨U ∩ O ∩ π ⁻¹' G, (hπ.mono inter_subset_left).isOpen_inter_preimage (hU.inter hO) hG,
      ⟨⟨hxU, hxO⟩, ?_⟩, π, hπ.mono (inter_subset_left.trans inter_subset_left),
      fun y hy ↦ (hGD _ (mem_iUnion.2 ⟨β, hπM y hy.1.1⟩)).1 hy.2, fun y hy hyD ↦ ?_⟩
    · rw [mem_preimage, hfix x hxU hβ]
      exact (hGD x hxt).2 ⟨hxt, hxδ⟩
    · obtain ⟨hyt, -⟩ := hyD
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hyt
      by_cases hγβ : γ = β
      · subst hγβ
        exact hfix y hy.1.1 hγ
      · exact absurd (subset_closure hγ) (mem_iInter.1 hy.1.2 ⟨γ, hγβ⟩)
  · -- the classes have walls
    obtain ⟨p, q, hδ, hval, hq⟩ := hpoint ⟨x.1, x.2.choose⟩
    obtain ⟨hc, hE'⟩ := (hne ⟨x.1, x.2.choose⟩).1 x.2.choose_spec
    rw [← hval] at hc
    rw [← hq] at hE'
    obtain ⟨β, -, hβ, hall, -⟩ := (h p.1).product q hc (hED hE')
    have hqβ := ((hall q rfl hc).2 hE').symm.trans (hδ.trans ((hκ x r).1 hr))
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Option.some_injective _ hqβ).symm)
    exact hβ.smul g
  · -- the classes are translated
    let Φ : (Fin n → ℝ) × TopologicalSimplex b.len → ℝ → Prop := fun z c ↦
      ∀ x : τ.family.total, timeParam x.1 = z →
        ∀ r, δ' x = some (Quotient.mk _ r) → IsTranslated (Fin.last k) i' c r
    obtain ⟨β, hβ⟩ := mem_iUnion.1 x₀.2.choose
    obtain ⟨c, hc, hev⟩ := exists_width_of_closedCover (Φ := Φ)
      (fun z c c' hle hz x hx r hr j hj e U pt V hw he d d' hd hdc ↦
        hz x hx r hr j hj e U pt V hw he d d' hd (hdc.trans_le hle))
      C hC hcovC (timeParam x₀.1) fun p hp ↦ by
        let t := toPiece u (v p.1) (hv p.1)
        have hbox : (x₀.1.1.2, t ⟨x₀.1.2, hp⟩) ∈ (pullField (v p.1) σ).family.intervals.box := by
          obtain ⟨q, hq, -⟩ := hpiece p ⟨x₀.1, x₀.2.choose⟩ hp
          obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
          have := ((pullField (v p.1) σ).family.isBordismFamily γ).mem_box _ hγ
          rwa [hq] at this
        obtain ⟨O, hO, hmem, c, hc, htr⟩ := (h p.1).translated i' _ hbox
        refine ⟨c, hc, ?_⟩
        have ht : Continuous fun z : (Fin n → ℝ) × C p ↦ (z.1, t z.2) :=
          continuous_fst.prodMk (t.continuous.comp continuous_snd)
        filter_upwards [(hO.preimage ht).mem_nhds hmem] with z hz x hx r hr
        have hxC : x.1.2 = (z.2 : TopologicalSimplex b.len) := congrArg Prod.snd hx
        have hxp : x.1.2 ∈ C p := hxC ▸ z.2.2
        obtain ⟨q, hq, he⟩ := hpiece p x hxp
        refine htr q ?_ r ((congrArg δ he).trans hr)
        rw [timeParam, hq, show x.1.1.2 = z.1 from congrArg Prod.fst hx,
          show (⟨x.1.2, hxp⟩ : C p) = z.2 from Subtype.ext hxC]
        exact hz
    refine ⟨c, hc, ?_⟩
    filter_upwards [((continuous_timeParam.comp continuous_subtype_val).tendsto x₀).eventually hev]
      with x hx r hr
    exact hx ⟨x.1, x.2.choose⟩ rfl r ((hκ x r).1 hr)
  · -- over the pieces the walls are those recorded there
    let t := toPiece u (v p.1) (hv p.1)
    refine ((h p.1).regular_walls j).comap (φ := fun y : Ambient n × C p ↦
      ((y.1, t y.2) : Point n (e p.1).len))
      (continuous_fst.prodMk (t.continuous.comp continuous_snd)) ?_
    rintro w ⟨hx, r, hr, hw⟩
    obtain ⟨q, hq, he⟩ := hpiece p ⟨_, hx.choose⟩ w.1.1.1.2.2
    exact ⟨Eq.subst (motive := (· ∈ (pullField (v p.1) σ).family.total)) hq q.2, r,
      ((congrArg δ (congrArg (pullPoint (v p.1) σ.family) (Subtype.ext hq.symm))).trans
        (congrArg δ he)).trans ((hκ _ r).1 hr), hw⟩

variable (X)

/-- **The walls of recorded classes smooth over closed covers**, when the links have local
projections. -/
theorem hasGluedCollarWalls (hX : HasLinkProjections X) : HasGluedCollarWalls X :=
  fun σ D E δ u _ _ v hE hED hv h hcov j hcont ↦
    isRegularWalls_collar hX σ D E hE hED δ u v hv h hcov j hcont

end CobordismSingularities.Structured.Excision
