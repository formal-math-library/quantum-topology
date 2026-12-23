import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Proofs.Excision.Band
import Canon.CobordismSingularities.Proofs.Excision.Frames
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors

/-!
# Collar parts carry the fixed band

Over a link of the greatest codimension each point has one vector for each frame and basis
vector.  So in a configuration all of whose parts are collar parts at a label the points over one
point of the collar are those of one product, and the band with the weights of that label is
fixed: the configuration lifts to one with a band.

## Main definitions

* `CobordismSingularities.Excision.collarWeight x p v`: the weights at a point with a value.
* `CobordismSingularities.Excision.bandLift x σ`: a configuration with these weights.

## Main results

* `CobordismSingularities.Excision.existsUnique_vector_of_isLink`: the vectors over a link.
* `CobordismSingularities.Excision.isBand_bandLift`: the lift has the fixed band.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {x : X.Label (Fin.last k).succ} {l : ℕ}

/-- At a point of a link each basis vector has one vector of the product for each frame. -/
theorem existsUnique_vector_of_isLink (hk : k < n) (hx : X.IsLink (Fin.last k) x) {j : Fin (k + 1)}
    {zE} (hE : zE ∈ X.link (Fin.last k) x j) (f : Fin n → Ambient n) (d : Fin (n - (j : ℕ))) :
    ∃! e, IsLinkVector x j zE.1.1 f d e := by
  obtain ⟨r, P, hP⟩ := Collar.exists_linkPiece_link X (Fin.last k) x hx hk j
  exact existsUnique_isLinkVector P
    (S := {q | (∀ a : Fin n, (a : ℕ) < k → q.2.1 a = 1 / 2) ∧
      q.2 ∈ HigherBord.boxFamily (linkIntervals n k)}) hP hk ⟨zE, hE, rfl⟩ f d

/-- A folded point in a product lies over the point of its collar factor. -/
theorem collarPoint_eq_of_mem_productSet {W : Set (Point n l × (Fin n → Ambient n))}
    (hW : ∀ w ∈ W, ∀ p ∉ collarCoords k, w.1.1.1 p = 0) {p : Point n l} {v : ConfigValue X}
    (h : foldedPoint p v ∈ productSet x W) :
    ∃ w ∈ W, w.1 = collarPoint k p ∧ foldedPoint p v ∈ productSet x {w} := by
  have hc := codim_le_of_mem_productSet h
  obtain ⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩ := h
  refine ⟨w, hw, Prod.ext (Prod.ext (funext fun q ↦ ?_) ?_) ?_,
    ⟨w, rfl, j, zE, hE, h₁, h₂, h₃⟩⟩
  · have e := congrArg (fun z : Point n l ↦ z.1.1 q) h₁
    simp only [foldedPoint, Pi.add_apply, foldedCoord, fold] at e
    change w.1.1.1 q = (collarCoords k).indicator (fold 1 (coordPart n p.1.1)) q
    by_cases hq : q ∈ collarCoords k
    · rw [Set.indicator_of_mem hq, fold]
      rw [linkEmb_apply_of_mem_collarCoords _ hq, zero_add] at e
      rw [← e]
      have hc' : codim v ≤ k := hc
      rcases hq with rfl | hq
      · rw [if_pos (show 0 < k + 1 - codim v by omega), if_pos one_pos]
      · have hq' : k + 1 ≤ q := by
          rcases hq with hq | ⟨hq, -⟩ <;> omega
        rw [if_neg (show ¬ q < k + 1 - codim v by omega), if_neg (by omega)]
    · rw [Set.indicator_of_notMem hq, hW w hw q hq]
  · exact (congrArg (fun z : Point n l ↦ z.1.2) h₁).symm
  · exact (congrArg (fun z : Point n l ↦ z.2) h₁).symm

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- The weights at a point with a value: those of the label, off the stratum of codimension
`k + 1`. -/
def collarWeight (x : X.Label (Fin.last k).succ) (p : Point n l) (v : ConfigValue X) :
    BandWeight X :=
  if codim v ≤ k then bandWeight x |coordPart n p.1.1 0| else 0

/-- The weights are continuous along a family. -/
theorem continuous_collarWeight (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    Continuous fun p : σ.family.total ↦ collarWeight x p.1 (value σ p) := by
  have hv : Continuous fun p : σ.family.total ↦ (value σ p).1 :=
    (σ.str : TangentField (configType X) σ.family.total).continuous_value.fst
  have hclopen : IsClopen (Set.ofPred fun p : σ.family.total ↦ codim (value σ p) ≤ k) :=
    (isClopen_discrete (Set.ofPred fun L : WithDiscreteTopology (Σ j, X.Label j) ↦
      (L.ofTopology.1 : ℕ) ≤ k))
      |>.preimage hv
  refine Continuous.if (fun p hp ↦ ?_) ?_ continuous_const
  · rw [hclopen.frontier_eq] at hp
    exact hp.elim
  · have hr : Continuous fun p : σ.family.total ↦ max (1 - |coordPart n p.1.1.1 0|) 0 :=
      ((continuous_const.sub (continuous_abs.comp ((continuous_apply _).comp
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))))).max continuous_const)
    refine continuous_pi fun y ↦ ?_
    classical
    simp only [bandWeight, Set.indicator_apply]
    split_ifs
    exacts [hr, continuous_const]

/-- A configuration with the weights of a label. -/
def bandLift (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    StructuredFamily (fieldStructure (bandType X)) m K a :=
  ⟨σ.family, ({
    value := fun p ↦ (value σ p, collarWeight x p.1 (value σ p))
    continuous_value :=
      (σ.str : TangentField (configType X) σ.family.total).continuous_value.prodMk
        (continuous_collarWeight x σ)
    isAdmissible := fun p ↦
      ⟨(σ.str : TangentField (configType X) σ.family.total).isAdmissible p, trivial⟩ } :
    TangentField (bandType X) σ.family.total)⟩

/-- In a configuration of collar parts at one label, the point of a product over a point of one of
its factors is a point of that part, and any point over the same point of the collar is one of
these. -/
theorem exists_mem_productSet (hk : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ)
    {β : Fin m} {W : Set (Point n a.len × (Fin n → Ambient n))}
    (hmem : ∀ z, codim z.2 ≤ k → (z ∈ strata σ β ↔ z ∈ productSet x W))
    {w : Point n a.len × (Fin n → Ambient n)} (hw : w ∈ W) {q : σ.family.total}
    (hq : codim (value σ q) ≤ k) (hqw : collarPoint k q.1 = w.1)
    (hprod : ∀ γ, IsProductPart x σ γ) :
    foldedPoint q.1 (value σ q) ∈ productSet x {w} ∧ q.1 ∈ σ.family.part β := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  obtain ⟨-, V, hV, hVmem⟩ := hprod γ
  obtain ⟨w', -, hw', _, rfl, j, zE, hE, h₁, h₂, h₃⟩ := collarPoint_eq_of_mem_productSet
    (fun u hu ↦ (hV u hu).1) (v := value σ q) ((hVmem _ hq).1 ⟨q.1, hγ, rfl⟩)
  rw [hqw] at hw'
  -- the vectors of the product of `w`
  choose e he using fun d : Fin (n - (j : ℕ)) ↦
    (existsUnique_vector_of_isLink hk hx hE w.2 d).exists
  let v : ConfigValue X :=
    ((value σ q).1, fun d : Fin n ↦ if hd : (d : ℕ) < n - (j : ℕ) then e ⟨d, hd⟩ else 0)
  have hcod : codim v = codim (value σ q) := rfl
  have hz : ((foldedPoint q.1 (value σ q)).1, v) ∈ productSet x {w} := by
    refine ⟨w, rfl, j, zE, hE, h₁.trans (by rw [hw']), h₂, fun d ↦ ?_⟩
    show if hd : (d : ℕ) < n - (j : ℕ) then IsLinkVector x j zE.1.1 w.2 ⟨d, hd⟩ (v.2 d) else
      v.2 d = 0
    by_cases hd : (d : ℕ) < n - (j : ℕ) <;> simp [v, hd, he]
  obtain ⟨w₀, rfl, hz'⟩ := id hz
  have hs : ((foldedPoint q.1 (value σ q)).1, v) ∈ strata σ β :=
    (hmem ((foldedPoint q.1 (value σ q)).1, v) (hcod ▸ hq)).2 ⟨_, hw, hz'⟩
  obtain ⟨hmemq, hv⟩ := (hσ β).exists_mem_of_strata (y := q.1.1.1) (v := v)
    (hcod ▸ (hσ γ).standIn q hγ) hs
  exact ⟨(show v = value σ q from hv.symm) ▸ hz, hmemq⟩

/-- **The lift has the fixed band.** -/
theorem isBand_bandLift (hk : k < n) (hx : X.IsLink (Fin.last k) x) (hσ : IsConfig σ)
    (hprod : ∀ β, IsProductPart x σ β) : IsBand (bandLift x σ) := by
  refine ⟨fun p hp _ ↦ ?_, fun p q hp hq _ e β hβ ↦ ?_, fun p q hp hr e y hy ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨-, W, hW, hmem⟩ := hprod β
    obtain ⟨w, hw, hw₁, hpw⟩ := collarPoint_eq_of_mem_productSet (fun u hu ↦ (hW u hu).1)
      (v := value σ p) ((hmem _ hp).1 ⟨p.1, hβ, rfl⟩)
    obtain ⟨cp, f⟩ := w
    obtain rfl := hw₁
    refine ⟨x, f, (hW _ hw).2, fun q e hq ↦ ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
    · exact (exists_mem_productSet hk hx hσ hmem hw (q := q) hq e hprod).1
    · have h0 : |coordPart n q.1.1.1 0| = |coordPart n p.1.1.1 0| := by
        have := congrArg (fun z : Point n a.len ↦ z.1.1 0) e
        simpa [collarPoint, collarCoords, fold] using this
      show collarWeight x q.1 (value σ q) = _
      exact (if_pos hq).trans (by rw [h0])
    · obtain ⟨_, rfl, hz'⟩ := id hz
      obtain ⟨q, hqβ, rfl⟩ := (hmem z (codim_le_of_mem_productSet hz)).2 ⟨_, hw, hz'⟩
      refine ⟨⟨q, σ.family.mem_total_of_mem_part hqβ⟩, ?_, rfl⟩
      obtain ⟨_, rfl, e, -⟩ := collarPoint_eq_of_mem_productSet
        (W := {(collarPoint k p.1, f)}) (p := q) (fun u hu ↦ by
          obtain rfl := hu
          exact (hW _ hw).1) hz
      exact e.symm
  · obtain ⟨-, W, hW, hmem⟩ := hprod β
    obtain ⟨w, hw, hw₁, -⟩ := collarPoint_eq_of_mem_productSet (fun u hu ↦ (hW u hu).1)
      (v := value σ p) ((hmem _ hp).1 ⟨p.1, hβ, rfl⟩)
    exact (exists_mem_productSet hk hx hσ hmem hw (q := q) hq (e.trans hw₁.symm) hprod).2
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
    have hy' : (value σ q).1.ofTopology = ⟨(Fin.last k).succ, y⟩ := hy
    have hcod : k < codim (value σ q) := by
      show k < ((value σ q).1.ofTopology.1 : ℕ)
      rw [hy']
      exact Nat.lt_succ_self k
    have := (hprod γ).1 _ ⟨q.1, hγ, rfl⟩ hcod
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (this.symm.trans hy')).2
    show 0 < collarWeight x p.1 (value σ p) x
    rw [show collarWeight x p.1 (value σ p) = bandWeight x |coordPart n p.1.1.1 0| from if_pos hp,
      hr,
      bandWeight, Set.indicator_of_mem (mem_singleton x)]
    norm_num
  · show collarWeight x p.1 (value σ p) = 0
    unfold collarWeight
    split_ifs with h
    · rcases hp with hp | hp
      · exact absurd h (not_le.2 hp)
      · rw [bandWeight, max_eq_right (by linarith)]
        exact funext fun _ ↦ Set.indicator_apply_eq_zero.2 fun _ ↦ rfl
    · rfl

end CobordismSingularities.Excision

end
