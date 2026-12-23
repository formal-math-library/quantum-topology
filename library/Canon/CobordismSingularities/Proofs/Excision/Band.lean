import Canon.CobordismSingularities.Proofs.Excision.BandForget
import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Proofs.Excision.MemberClass

/-!
# Configurations with a band at the deepest stratum

In length `k + 1` a band records, at the points of the strata of codimension at most `k` with top
radial coordinate `r ≤ 1`, the label `x` of the deepest stratum over which they lie: its weight is
`max (1 - r) 0` at `x` and zero at the other labels.  Inside the band a configuration is a product
with the links, exclusively: the points over one point of the collar are exactly those of one
product, in one part.  So the collar of each label is an open condition on points with values.

## Main definitions

* `CobordismSingularities.Excision.bandType X`: configurations with a weight for each label.
* `CobordismSingularities.Excision.collarPoint k p`: the point of the collar below a point.
* `CobordismSingularities.Excision.forgetBand σ`: the configuration under a band.
* `CobordismSingularities.Excision.IsBand σ`: the band of a family is the fixed one.
* `CobordismSingularities.Excision.bandSub X`: the configurations with this band.

## Main results

* `CobordismSingularities.Excision.IsBand.of_restriction`: restrictions keep bands.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value mapValue)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- The weights of a band: one real number for each label of the deepest stratum. -/
abbrev BandWeight : Type :=
  X.Label (Fin.last k).succ → ℝ

/-- The fields of configurations with a band. -/
abbrev bandType : FieldType n :=
  weightedType (configType X) (BandWeight X)

/-- The values of configurations with a band. -/
abbrev BandValue : Type :=
  ConfigValue X × BandWeight X

variable {X}

/-- The weights of the band over the label `x` at the top radial `r`. -/
def bandWeight (x : X.Label (Fin.last k).succ) (r : ℝ) : BandWeight X :=
  ({x} : Set (X.Label (Fin.last k).succ)).indicator fun _ ↦ max (1 - r) 0

variable {l : ℕ}

/-- The point of the collar of the deepest stratum below a point: the absolute top radial and the
body coordinates of that stratum, at the same time and parameter. -/
def collarPoint (k : ℕ) (p : Point n l) : Point n l :=
  (((collarCoords k).indicator (fold 1 (coordPart n p.1.1)), p.1.2), p.2)

/-- A point of a configuration folded into the orthant, with its value. -/
def foldedPoint (p : Point n l) (v : ConfigValue X) : Point n l × ConfigValue X :=
  (((foldedCoord p.1.1 v, p.1.2), p.2), v)

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The configuration under a family with a band. -/
def forgetBand (σ : StructuredFamily (fieldStructure (bandType X)) m K a) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  mapValue ⟨Prod.fst, continuous_fst⟩ σ fun _ ↦ trivial

/-- A family has the fixed band.

* (`product`) where the top radial is at most one, the points of codimension at most `k` over one
  point of the collar are exactly those of a product with one link, with the weight of its label;
* (`part`) they lie in one part;
* (`wall`) on the wall the label is that of the point of the deepest stratum below;
* (`off`) elsewhere the weights vanish. -/
structure IsBand (σ : StructuredFamily (fieldStructure (bandType X)) m K a) : Prop where
  product : ∀ p : σ.family.total, codim (value σ p).1 ≤ k → |coordPart n p.1.1.1 0| ≤ 1 →
    ∃ (x : X.Label (Fin.last k).succ) (f : Fin n → Ambient n), IsCollarFrame k f ∧
      (∀ q : σ.family.total, collarPoint k q.1 = collarPoint k p.1 →
        codim (value σ q).1 ≤ k →
          foldedPoint q.1 (value σ q).1 ∈ productSet x {(collarPoint k p.1, f)} ∧
            (value σ q).2 = bandWeight x |coordPart n p.1.1.1 0|) ∧
      ∀ z ∈ productSet x {(collarPoint k p.1, f)}, ∃ q : σ.family.total,
        collarPoint k q.1 = collarPoint k p.1 ∧ foldedPoint q.1 (value σ q).1 = z
  part : ∀ p q : σ.family.total, codim (value σ p).1 ≤ k → codim (value σ q).1 ≤ k →
    |coordPart n p.1.1.1 0| ≤ 1 → collarPoint k q.1 = collarPoint k p.1 →
      ∀ β, p.1 ∈ σ.family.part β → q.1 ∈ σ.family.part β
  wall : ∀ p q : σ.family.total, codim (value σ p).1 ≤ k → coordPart n p.1.1.1 0 = 0 →
    collarPoint k q.1 = collarPoint k p.1 → ∀ x,
      (value σ q).1.1.ofTopology = ⟨(Fin.last k).succ, x⟩ → 0 < (value σ p).2 x
  off : ∀ p : σ.family.total, k < codim (value σ p).1 ∨ 1 ≤ |coordPart n p.1.1.1 0| →
    (value σ p).2 = 0

variable {m' : ℕ} {K' : Fin n → ℕ} {b : SimplexCategory}

/-- Restrictions keep bands. -/
theorem IsBand.of_restriction {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    {τ : StructuredFamily (fieldStructure (bandType X)) m' K' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} {φ : Fin m → Option (Fin m')}
    (h : IsPartRestriction σ τ c φ) (hσ : IsBand σ) : IsBand τ := by
  let π : τ.family.total → σ.family.total := fun p ↦ ⟨(p.1.1, c p.1.2), h.mem_total p.2⟩
  have hv : ∀ p, value τ p = value σ (π p) := fun p ↦ h.value_eq p.1 p.2 _
  have hcol : ∀ p q : τ.family.total, collarPoint k q.1 = collarPoint k p.1 →
      collarPoint k (π q).1 = collarPoint k (π p).1 := fun p q e ↦
    congrArg (fun w : Point n b.len ↦ ((w.1, c w.2) : Point n a.len)) e
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e β' hβ' ↦ ?_, fun p q hp hr e x hx ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [hv] at hp
    obtain ⟨x, f, hf, hall, hex⟩ := hσ.product (π p) hp hr
    refine ⟨x, f, hf, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hv] at hq ⊢
      obtain ⟨⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩, hband⟩ := hall (π q) (hcol p q e) hq
      obtain rfl := hw
      refine ⟨⟨_, rfl, j, zE, hE, ?_, h₂, h₃⟩, hband⟩
      exact Prod.ext (Prod.ext (congrArg (fun z : Point n a.len ↦ z.1.1) h₁)
        (congrArg (fun z : Point n b.len ↦ z.1.2) e :))
          (congrArg (fun z : Point n b.len ↦ z.2) e :)
    · obtain ⟨w, rfl, j, zE, hE, h₁, h₂, h₃⟩ := hz
      obtain ⟨⟨⟨⟨y, t⟩, s⟩, hmem⟩, hq, hqz⟩ := hex ((z.1.1, c z.1.2), z.2)
        ⟨_, rfl, j, zE, hE, Prod.ext (congrArg (fun z : Point n b.len ↦ z.1) h₁ :)
          (congrArg (fun z : Point n b.len ↦ c z.2) h₁ :), h₂, h₃⟩
      obtain rfl : t = p.1.1.2 := (congrArg (fun w : Point n a.len ↦ w.1.2) hq :)
      obtain rfl : s = c p.1.2 := (congrArg Prod.snd hq :)
      obtain ⟨β', hβ'⟩ := mem_iUnion.1 p.2
      obtain ⟨hb, β, hφ, hβ⟩ := (h.part β' p.1).1 hβ'
      have hle : codim (value σ ⟨_, hmem⟩).1 ≤ k := by
        rw [show (value σ ⟨_, hmem⟩).1 = z.2 from congrArg Prod.snd hqz]
        exact codim_le_of_mem_productSet ⟨_, rfl, j, zE, hE, h₁, h₂, h₃⟩
      have hy : ((y, p.1.1.2), p.1.2) ∈ τ.family.part β' := (h.part β' _).2
        ⟨hb, β, hφ, hσ.part (π p) ⟨_, hmem⟩ hp hle hr hq β hβ⟩
      have hv' := hv ⟨_, τ.family.mem_total_of_mem_part hy⟩
      refine ⟨⟨_, τ.family.mem_total_of_mem_part hy⟩, Prod.ext
        (congrArg (fun w : Point n a.len ↦ w.1) hq :) rfl, Prod.ext (Prod.ext ?_ ?_) ?_⟩
      · refine Eq.trans ?_ (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1) hqz)
        rw [hv']
        rfl
      · exact (congrArg (fun z : Point n b.len ↦ z.2) h₁).symm
      · exact (congrArg Prod.fst hv').trans (congrArg Prod.snd hqz)
  · rw [hv] at hp hq
    obtain ⟨hb, β, hφ, hβ⟩ := (h.part β' p.1).1 hβ'
    have et : timeParam q.1 = timeParam p.1 := Prod.ext
      (congrArg (fun w : Point n b.len ↦ w.1.2) e :)
      (congrArg (fun w : Point n b.len ↦ w.2) e :)
    exact (h.part β' q.1).2
      ⟨et.symm ▸ hb, β, hφ, hσ.part (π p) (π q) hp hq hr (hcol p q e) β hβ⟩
  · rw [hv] at hp hx ⊢
    exact hσ.wall (π p) (π q) hp hr (hcol p q e) x hx
  · rw [hv] at hp ⊢
    exact hσ.off (π p) hp

variable (X)

/-- The fixed band is a condition on members. -/
theorem isMemberInvariant_isBand :
    IsMemberInvariant fun _ _ (y : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋0⦌) ↦
      IsBand y :=
  fun h hy ↦ hy.of_restriction h

/-- The configurations with the fixed band. -/
def bandSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.inter (memberSub (isMemberInvariant_isBand X))
    (anyWeight (BandWeight X) (configSub X))

end CobordismSingularities.Excision
