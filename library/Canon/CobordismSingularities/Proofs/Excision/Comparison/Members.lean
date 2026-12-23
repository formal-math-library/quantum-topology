import Canon.CobordismLow.Structured.Proofs.Continuous.FieldMember
import Canon.CobordismSingularities.Proofs.Excision.Bands
import Canon.CobordismSingularities.Proofs.Excision.Config

/-!
# Members of families of configurations

A configuration over any space of parameters is a family of members with values which at each
parameter satisfies the conditions of a configuration and whose collars have widths which are
positive near each time and parameter.  Such families pull back, glue along finite closed covers
and keep being configurations when the intervals change inside the same box.

## Main definitions

* `CobordismSingularities.Excision.ConfigMember X m k`: members with values of configurations.
* `CobordismSingularities.Excision.IsConfigFamily v`: families of configurations.

## Main results

* `IsConfigFamily.comp`, `IsConfigFamily.of_closedCover`, `IsConfigFamily.shrink`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ} (X : SingularityShape n k) {K : Fin n → ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P']

/-- A member with the values of configurations. -/
abbrev ConfigMember (m : ℕ) (K : Fin n → ℕ) : Type :=
  FieldMember (configType X) m K

variable {X}

/-- The open box of times of the intervals of a member. -/
def timeBox (μ : FamilyMember n m K) : Set (Fin n → ℝ) :=
  {t | ∀ d, t d ∈ Ioo (μ.lo d 0) (μ.hi d (Fin.last (K d)))}

/-- The folded points of a part of a member, with their values. -/
def memberStrata (μ : ConfigMember X m K) (β : Fin m) : Set (Ambient n × ConfigValue X) :=
  {z | ∃ e ∈ μ.base.part β, ∃ v : ConfigValue X,
    μ.value e = some v ∧ z = ((foldedCoord e.1 v, e.2), v)}

/-- The product of the points of codimension `i + 1` in a set of folded points with the cones on
their links. -/
def coneAt (i : Fin k) (S : Set (Ambient n × ConfigValue X)) : Set (Ambient n × ConfigValue X) :=
  {z | ∃ zS ∈ S, ∃ x : X.Label i.succ, zS.2.1.ofTopology = ⟨i.succ, x⟩ ∧
    ∃ j : Fin ((i : ℕ) + 1), ∃ zE ∈ X.link i x j, ∃ a : ℝ, 0 ≤ a ∧
      z.1 = (Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1, zS.1.2) ∧
      z.2.1.ofTopology = ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
      ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
          IsConeVector X i x j zE.1.1 zS.2.2 ⟨d, hd⟩ (z.2.2 d)
        else z.2.2 d = 0}

/-- The product with the cones over one parameter is that over all parameters. -/
theorem mem_coneSet_iff {l : ℕ} {i : Fin k} {S : Set (Point n l × ConfigValue X)}
    {z : Point n l × ConfigValue X} :
    z ∈ coneSet i S ↔
      (z.1.1, z.2) ∈ coneAt i {w : Ambient n × ConfigValue X | ((w.1, z.1.2), w.2) ∈ S} := by
  constructor
  · rintro ⟨zS, hS, x, hx, j, zE, hE, a, ha, h₁, h₂, h₃⟩
    refine ⟨(zS.1.1, zS.2), ?_, x, hx, j, zE, hE, a, ha, congrArg Prod.fst h₁, h₂, h₃⟩
    show ((zS.1.1, z.1.2), zS.2) ∈ S
    rw [h₁]
    exact hS
  · rintro ⟨w, hS, x, hx, j, zE, hE, a, ha, h₁, h₂, h₃⟩
    exact ⟨_, hS, x, hx, j, zE, hE, a, ha, Prod.ext h₁ rfl, h₂, h₃⟩

/-- The conditions on one member of a family of configurations. -/
structure IsConfigMember (μ : ConfigMember X m K) : Prop where
  standIn : ∀ β, ∀ e ∈ μ.base.part β, ∀ v : ConfigValue X, μ.value e = some v →
    IsStandIn n (codim v) e.1
  invariant : ∀ β, ∀ e ∈ μ.base.part β, ∀ v : ConfigValue X, μ.value e = some v →
    ∀ y : ℕ → ℝ, IsStandIn n (codim v) y → foldedCoord y v = foldedCoord e.1 v →
      (y, e.2) ∈ μ.base.part β ∧ μ.value (y, e.2) = some v
  support : ∀ β, ∀ e ∈ μ.base.part β, ∀ v : ConfigValue X, μ.value e = some v →
    ∀ q ∉ stratumCoords k (codim v), coordPart n e.1 q = 0
  frame : ∀ β, ∀ e ∈ μ.base.part β, ∀ v : ConfigValue X, μ.value e = some v →
    (∀ q < k - codim v, 0 ≤ coordPart n e.1 q) →
      LinearIndependent ℝ (fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector (v.2 d) ∈ Submodule.span ℝ (tangentConeAt ℝ μ.base.union e) ∧
        (n - codim v ≤ d → v.2 d = 0)

/-- The member has exact collars of width `c` of codimension `i + 1` over the time `t`. -/
def IsCollarAt (μ : ConfigMember X m K) (β : Fin m) (i : Fin k) (t : Fin n → ℝ) (c : ℝ) : Prop :=
  ∀ z : Ambient n × ConfigValue X, z.1.2 = t → codim z.2 ≤ i → z.1.1 (radialCoord k i) < c →
    (z ∈ memberStrata μ β ↔ z ∈ coneAt i (memberStrata μ β))

/-- Exact collars of smaller widths. -/
theorem IsCollarAt.mono {μ : ConfigMember X m K} {β : Fin m} {i : Fin k} {t : Fin n → ℝ}
    {c c' : ℝ} (h : IsCollarAt μ β i t c) (hc : c' ≤ c) : IsCollarAt μ β i t c' :=
  fun z h₁ h₂ h₃ ↦ h z h₁ h₂ (h₃.trans_le hc)

/-- Near each time and parameter of the box the collars have a positive width. -/
def HasCollars (v : P → ConfigMember X m K) : Prop :=
  ∀ β i (q : (Fin n → ℝ) × P), q.1 ∈ timeBox (v q.2).base →
    ∃ c > 0, ∀ᶠ q' in 𝓝 q, IsCollarAt (v q'.2) β i q'.1 c

/-- A family of configurations. -/
structure IsConfigFamily (v : P → ConfigMember X m K) : Prop where
  fieldFamily : IsFieldMemberFamily v
  member : ∀ s, IsConfigMember (v s)
  collar : HasCollars v

/-- Families of configurations pull back along continuous maps. -/
theorem IsConfigFamily.comp {v : P → ConfigMember X m K} (hv : IsConfigFamily v) (φ : C(P', P)) :
    IsConfigFamily (v ∘ φ) where
  fieldFamily := hv.fieldFamily.comp φ
  member s := hv.member (φ s)
  collar β i q hq :=
    (hv.collar β i (q.1, φ q.2) hq).imp fun _ h ↦
      ⟨h.1, ((continuous_fst.prodMk (φ.continuous.comp continuous_snd)).tendsto q).eventually h.2⟩

/-- Being a family of configurations is local for finite closed covers. -/
theorem IsConfigFamily.of_closedCover {ι : Type} [Finite ι] {v : P → ConfigMember X m K}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsConfigFamily fun x : C j ↦ v x) : IsConfigFamily v where
  fieldFamily := IsFieldMemberFamily.of_closedCover C hC hcov fun j ↦ (hv j).fieldFamily
  member s :=
    let ⟨j, hj⟩ := hcov s
    (hv j).member ⟨s, hj⟩
  collar β i q hq := by
    classical
    cases nonempty_fintype ι
    have h : ∀ j ∈ (Finset.univ : Finset ι), q ∈ (Prod.snd ⁻¹' C j : Set ((Fin n → ℝ) × P)) →
        ∃ c > 0, ∀ᶠ z in 𝓝 q, z ∈ (Prod.snd ⁻¹' C j : Set ((Fin n → ℝ) × P)) →
          IsCollarAt (v z.2) β i z.1 c := fun j _ hj ↦ by
      have hf : Topology.IsInducing
          (Prod.map id Subtype.val : (Fin n → ℝ) × C j → (Fin n → ℝ) × P) :=
        Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
      obtain ⟨c, hc, hev⟩ := exists_band_range (Φ := fun z c ↦ IsCollarAt (v z.2) β i z.1 c) hf
        (q' := (q.1, ⟨q.2, hj⟩)) ((hv j).collar β i _ hq)
      exact ⟨c, hc, hev.mono fun z hz hzC ↦ hz ⟨(z.1, ⟨z.2, hzC⟩), rfl⟩⟩
    obtain ⟨c, hc, hev⟩ := exists_band_of_closed_cover (S := univ) Finset.univ
      (fun _ _ _ hle h ↦ h.mono hle) (fun j _ ↦ (hC j).preimage continuous_snd)
      (Eventually.of_forall fun z _ ↦ let ⟨j, hj⟩ := hcov z.2; ⟨j, Finset.mem_univ j, hj⟩) h
    exact ⟨c, hc, hev.mono fun z hz ↦ hz (mem_univ z)⟩

/-- The conditions on a member see only its parts and values. -/
theorem IsConfigMember.congr_part {μ ν : ConfigMember X m K} (h : IsConfigMember μ)
    (hpart : ν.base.part = μ.base.part) (hvalue : ν.value = μ.value) : IsConfigMember ν := by
  have hu : ν.base.union = μ.base.union := by simp only [FamilyMember.union, hpart]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hpart, hvalue]
  · exact h.standIn
  · exact h.invariant
  · exact h.support
  · rw [hu]
    exact h.frame

/-- Intervals changed inside the same box keep families of configurations. -/
theorem IsConfigFamily.congr_part {v : P → ConfigMember X m K} (hv : IsConfigFamily v)
    {b : P → FamilyMember n m K} (hb : IsMemberFamily n b)
    (hpart : ∀ s, (b s).part = (v s).base.part)
    (hbox : ∀ s, timeBox (b s) ⊆ timeBox (v s).base) :
    IsConfigFamily fun s ↦ (⟨b s, (v s).value⟩ : ConfigMember X m K) where
  fieldFamily := hv.fieldFamily.congr_part hb hpart
  member s := (hv.member s).congr_part (hpart s) rfl
  collar β i q hq := by
    have hstrata : ∀ s, memberStrata (⟨b s, (v s).value⟩ : ConfigMember X m K) β =
        memberStrata (v s) β := fun s ↦ by simp only [memberStrata, hpart]
    simp only [IsCollarAt, hstrata]
    exact hv.collar β i q (hbox q.2 hq)

/-- Shrinking the intervals keeps the box. -/
theorem timeBox_shrink (μ : FamilyMember n m K) (θ : ℝ) : timeBox (μ.shrink θ) = timeBox μ := by
  ext t
  simp [timeBox, FamilyMember.shrink]

/-- Shrinking keeps families of configurations. -/
theorem IsConfigFamily.shrink {v : P → ConfigMember X m K} (hv : IsConfigFamily v)
    (θ : C(P, ℝ)) : IsConfigFamily fun s ↦ FieldMember.shrink (θ s) (v s) :=
  hv.congr_part (hv.fieldFamily.isMemberFamily.shrink θ) (fun _ ↦ rfl) fun s ↦
    (timeBox_shrink (v s).base (θ s)).subset

end CobordismSingularities.Excision
