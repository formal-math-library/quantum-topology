import Canon.CobordismSingularities.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# Members of families of structured configurations

A structured configuration over any space of parameters is a family of members with values which
at each parameter satisfies the conditions of a configuration, whose walls are regular and whose
collars and translations of walls have widths which are positive near each time and parameter.
Such families pull back and keep being configurations when the intervals change inside the same
box; over a finite closed cover all clauses but the regularity of walls glue formally.

## Main definitions

* `CobordismSingularities.Structured.Excision.ConfigMember X m K`: members with values.
* `CobordismSingularities.Structured.Excision.IsConfigFamily v`: families of configurations.

## Main results

* `IsConfigFamily.comp`, `IsConfigFamily.of_closedCover`, `IsConfigFamily.shrink`
* `exists_width_of_closedCover`: widths glue over finite closed covers.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart liftVector IsStandIn timeBox)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} (X : ConfigShape n k) {K : Fin n → ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P']

/-- A member with the values of structured configurations. -/
abbrev ConfigMember (m : ℕ) (K : Fin n → ℕ) : Type :=
  FieldMember (configType X) m K

variable {X}

/-- The folded points of a part of a member, with their values. -/
def memberStrata (μ : ConfigMember X m K) (β : Fin m) : Set (Ambient n × ConfigValue X) :=
  {z | ∃ e ∈ μ.base.part β, ∃ v : ConfigValue X,
    μ.value e = some v ∧ z = ((foldedCoord e.1 v, e.2), v)}

/-- The product of the points of codimension `i + 1` in a set of folded points with the cones on
their links. -/
def coneAt (i : Fin k) (S : Set (Ambient n × ConfigValue X)) : Set (Ambient n × ConfigValue X) :=
  {z | ∃ zS ∈ S, ∃ β : StratumRep X i.succ, zS.2 = mkValue i.succ β ∧ ∃ a : ℝ, 0 ≤ a ∧
    ∃ j : Fin ((i : ℕ) + 1), ∃ e r, (e, r) ∈ X.link i β.frame j ∧
      ∃ pt r', IsOver (β.addRadial k) e r pt r' ∧
        z.1 = (pt + (Pi.single (radialCoord k i) a + zS.1.1), zS.1.2) ∧
        z.2 = mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r'}

/-- The product with the cones over one parameter is that over all parameters. -/
theorem mem_coneSet_iff {l : ℕ} {i : Fin k} {S : Set (Point n l × ConfigValue X)}
    {z : Point n l × ConfigValue X} :
    z ∈ coneSet i S ↔
      (z.1.1, z.2) ∈ coneAt i {w : Ambient n × ConfigValue X | ((w.1, z.1.2), w.2) ∈ S} := by
  constructor
  · rintro ⟨w, ⟨zS, hS, β, hβ, a, ha, rfl⟩, j, e, r, hr, pt, r', hover, h₁, h₂⟩
    refine ⟨(zS.1.1, zS.2), ?_, β, hβ, a, ha, j, e, r, hr, pt, r', hover,
      congrArg Prod.fst h₁, h₂⟩
    show ((zS.1.1, z.1.2), zS.2) ∈ S
    rw [congrArg Prod.snd h₁]
    exact hS
  · rintro ⟨zS, hS, β, hβ, a, ha, j, e, r, hr, pt, r', hover, h₁, h₂⟩
    exact ⟨_, ⟨_, hS, β, hβ, a, ha, rfl⟩, j, e, r, hr, pt, r', hover, Prod.ext h₁ rfl, h₂⟩

/-- The walls over the points of a part of the members, as graphs over points, parameters, frames
and vectors of links. -/
def memberWalls (v : P → ConfigMember X m K) (β : Fin m) (i : Fin k) (j : ℕ) :
    Set ((((Ambient n × P) × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ))) :=
  {w | w.1.1.1.1 ∈ (v w.1.1.1.2).base.part β ∧ ∃ r : StratumRep X i.succ,
    (v w.1.1.1.2).value w.1.1.1.1 = some (mkValue i.succ r) ∧ r.frame = w.1.1.2 ∧
      (w.1.2, w.2) ∈ r.walls j}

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
    (∀ q < k - codim v, 0 ≤ coordPart n e.1 q) → ∀ j r, v = mkValue j r →
      LinearIndependent ℝ (fun d : Fin (n - j) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
      (∀ d : Fin n, liftVector (r.vec d) ∈ Submodule.span ℝ (tangentConeAt ℝ μ.base.union e) ∧
        (n - (j : ℕ) ≤ d → r.vec d = 0)) ∧
      ((j : ℕ) = 0 → r.walls = fun _ ↦ ∅)
  walls : ∀ β, ∀ e ∈ μ.base.part β, ∀ v : ConfigValue X, μ.value e = some v →
    ∀ (i : Fin k) r, v = mkValue i.succ r → IsWalls i r ∧
      ∀ j e' pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
        ((e', (0, a)), (pt, V)) ∈ r.walls j → V = 0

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

/-- The walls of the member over the time `t` are translated with width `c` near the corners of
codimension `i' + 1` of the links of codimension `i + 1`. -/
def IsTranslatedAt (μ : ConfigMember X m K) (β : Fin m) (i : Fin k) (i' : Fin (i : ℕ))
    (t : Fin n → ℝ) (c : ℝ) : Prop :=
  ∀ e ∈ μ.base.part β, e.2 = t → ∀ r : StratumRep X i.succ,
    μ.value e = some (mkValue i.succ r) → IsTranslated i i' c r

/-- Translation of smaller widths. -/
theorem IsTranslatedAt.mono {μ : ConfigMember X m K} {β : Fin m} {i : Fin k} {i' : Fin (i : ℕ)}
    {t : Fin n → ℝ} {c c' : ℝ} (h : IsTranslatedAt μ β i i' t c) (hc : c' ≤ c) :
    IsTranslatedAt μ β i i' t c' :=
  fun e he ht r hr j hj e' U pt V hw h0 a b ha hac ↦
    h e he ht r hr j hj e' U pt V hw h0 a b ha (hac.trans_le hc)

/-- The walls are regular in point, parameter, frame and vector. -/
def HasWalls (v : P → ConfigMember X m K) : Prop :=
  ∀ β (i : Fin k) (j : ℕ), IsRegularWalls (memberWalls v β i j)

/-- Near each time and parameter of the box the translations have a positive width. -/
def HasTranslations (v : P → ConfigMember X m K) : Prop :=
  ∀ β i i' (q : (Fin n → ℝ) × P), q.1 ∈ timeBox (v q.2).base →
    ∃ c > 0, ∀ᶠ q' in 𝓝 q, IsTranslatedAt (v q'.2) β i i' q'.1 c

/-- A family of configurations. -/
structure IsConfigFamily (v : P → ConfigMember X m K) : Prop where
  fieldFamily : IsFieldMemberFamily v
  member : ∀ s, IsConfigMember (v s)
  walls : HasWalls v
  translated : HasTranslations v
  collar : HasCollars v

/-- Regular walls pull back along continuous maps. -/
theorem HasWalls.comp {v : P → ConfigMember X m K} (hv : HasWalls v) (φ : C(P', P)) :
    HasWalls (v ∘ φ) := fun β i j ↦
  (hv β i j).comap (φ := fun q : (Ambient n) × P' ↦ (q.1, φ q.2))
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd)) fun _ hw ↦ hw

/-- A width near each time and parameter glues over finite closed covers. -/
theorem exists_width_of_closedCover {ι : Type} [Finite ι] {Φ : (Fin n → ℝ) × P → ℝ → Prop}
    (hmono : ∀ z c c', c' ≤ c → Φ z c → Φ z c')
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j) (q : (Fin n → ℝ) × P)
    (h : ∀ j, ∀ hj : q.2 ∈ C j,
      ∃ c > 0, ∀ᶠ z in 𝓝 ((q.1, ⟨q.2, hj⟩) : (Fin n → ℝ) × C j), Φ (z.1, z.2) c) :
    ∃ c > 0, ∀ᶠ z in 𝓝 q, Φ z c := by
  classical
  cases nonempty_fintype ι
  have h' : ∀ j ∈ (Finset.univ : Finset ι), q ∈ (Prod.snd ⁻¹' C j : Set ((Fin n → ℝ) × P)) →
      ∃ c > 0, ∀ᶠ z in 𝓝 q, z ∈ (Prod.snd ⁻¹' C j : Set ((Fin n → ℝ) × P)) → Φ z c := by
    intro j _ hj
    have hf : Topology.IsInducing
        (Prod.map id Subtype.val : (Fin n → ℝ) × C j → (Fin n → ℝ) × P) :=
      Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
    obtain ⟨c, hc, hev⟩ := CobordismSingularities.Excision.exists_band_range
      (Φ := Φ) hf (q' := (q.1, ⟨q.2, hj⟩)) (h j hj)
    exact ⟨c, hc, hev.mono fun z hz hzC ↦ hz ⟨(z.1, ⟨z.2, hzC⟩), rfl⟩⟩
  obtain ⟨c, hc, hev⟩ := CobordismSingularities.Excision.exists_band_of_closed_cover (S := univ)
    Finset.univ (fun z c c' hle h ↦ hmono z _ _ hle h)
    (fun j _ ↦ (hC j).preimage continuous_snd)
    (Eventually.of_forall fun z _ ↦ let ⟨j, hj⟩ := hcov z.2; ⟨j, Finset.mem_univ j, hj⟩) h'
  exact ⟨c, hc, hev.mono fun z hz ↦ hz (mem_univ z)⟩

/-- Families of configurations pull back along continuous maps. -/
theorem IsConfigFamily.comp {v : P → ConfigMember X m K} (hv : IsConfigFamily v) (φ : C(P', P)) :
    IsConfigFamily (v ∘ φ) where
  fieldFamily := hv.fieldFamily.comp φ
  member s := hv.member (φ s)
  walls := hv.walls.comp φ
  translated β i i' q hq :=
    (hv.translated β i i' (q.1, φ q.2) hq).imp fun _ h ↦
      ⟨h.1, ((continuous_fst.prodMk (φ.continuous.comp continuous_snd)).tendsto q).eventually h.2⟩
  collar β i q hq :=
    (hv.collar β i (q.1, φ q.2) hq).imp fun _ h ↦
      ⟨h.1, ((continuous_fst.prodMk (φ.continuous.comp continuous_snd)).tendsto q).eventually h.2⟩

/-- Over a finite closed cover being a family of configurations is local but for the regularity
of the walls. -/
theorem IsConfigFamily.of_closedCover {ι : Type} [Finite ι] {v : P → ConfigMember X m K}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsConfigFamily fun x : C j ↦ v x) (hwalls : HasWalls v) : IsConfigFamily v where
  fieldFamily := IsFieldMemberFamily.of_closedCover C hC hcov fun j ↦ (hv j).fieldFamily
  member s :=
    let ⟨j, hj⟩ := hcov s
    (hv j).member ⟨s, hj⟩
  walls := hwalls
  translated β i i' q hq :=
    exists_width_of_closedCover (Φ := fun z c ↦ IsTranslatedAt (v z.2) β i i' z.1 c)
      (fun _ _ _ hle h ↦ h.mono hle) C hC hcov q
      fun j hj ↦ (hv j).translated β i i' (q.1, ⟨q.2, hj⟩) hq
  collar β i q hq :=
    exists_width_of_closedCover (Φ := fun z c ↦ IsCollarAt (v z.2) β i z.1 c)
      (fun _ _ _ hle h ↦ h.mono hle) C hC hcov q fun j hj ↦ (hv j).collar β i (q.1, ⟨q.2, hj⟩) hq

/-- The conditions on a member see only its parts and values. -/
theorem IsConfigMember.congr_part {μ ν : ConfigMember X m K} (h : IsConfigMember μ)
    (hpart : ν.base.part = μ.base.part) (hvalue : ν.value = μ.value) : IsConfigMember ν := by
  have hu : ν.base.union = μ.base.union := by simp only [FamilyMember.union, hpart]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpart, hvalue]
  · exact h.standIn
  · exact h.invariant
  · exact h.support
  · rw [hu]
    exact h.frame
  · exact h.walls

/-- Intervals changed inside the same box keep families of configurations. -/
theorem IsConfigFamily.congr_part {v : P → ConfigMember X m K} (hv : IsConfigFamily v)
    {b : P → FamilyMember n m K} (hb : IsMemberFamily n b)
    (hpart : ∀ s, (b s).part = (v s).base.part)
    (hbox : ∀ s, timeBox (b s) ⊆ timeBox (v s).base) :
    IsConfigFamily fun s ↦ (⟨b s, (v s).value⟩ : ConfigMember X m K) where
  fieldFamily := hv.fieldFamily.congr_part hb hpart
  member s := (hv.member s).congr_part (hpart s) rfl
  walls β i j := by
    have hW : memberWalls (fun s ↦ (⟨b s, (v s).value⟩ : ConfigMember X m K)) β i j =
        memberWalls v β i j := by simp only [memberWalls, hpart]
    rw [hW]
    exact hv.walls β i j
  translated β i i' q hq := by
    simp only [IsTranslatedAt, hpart]
    exact hv.translated β i i' q (hbox q.2 hq)
  collar β i q hq := by
    have hstrata : ∀ s, memberStrata (⟨b s, (v s).value⟩ : ConfigMember X m K) β =
        memberStrata (v s) β := fun s ↦ by simp only [memberStrata, hpart]
    simp only [IsCollarAt, hstrata]
    exact hv.collar β i q (hbox q.2 hq)

/-- Shrinking keeps families of configurations. -/
theorem IsConfigFamily.shrink {v : P → ConfigMember X m K} (hv : IsConfigFamily v)
    (θ : C(P, ℝ)) : IsConfigFamily fun s ↦ FieldMember.shrink (θ s) (v s) :=
  hv.congr_part (hv.fieldFamily.isMemberFamily.shrink θ) (fun _ ↦ rfl) fun s ↦
    (CobordismSingularities.Excision.timeBox_shrink (v s).base (θ s)).subset

end CobordismSingularities.Structured.Excision
