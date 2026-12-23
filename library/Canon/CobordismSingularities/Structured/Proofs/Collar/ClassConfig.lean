import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassType
import Canon.CobordismSingularities.Proofs.Excision.CollarParts

/-!
# Configurations over a space of frames

A class configuration is a family with classes as values whose representatives obey the clauses
of configurations: over each point `u` of `P` the folded points with their
values are, near the wall, the cones over those of the wall with the same `u`.

## Main definitions

* `CobordismSingularities.Collar.liftStrata σ β`: the folded points with all representatives.
* `CobordismSingularities.Collar.classSlice σ β u`: those over one point of `P`.
* `CobordismSingularities.Collar.IsClassConfigPart`, `IsClassConfig`: the clauses.
* `CobordismSingularities.Collar.classConfigSub X P`, `classLowerSub X P`: as subdiagrams.

## Main results

* `CobordismSingularities.Collar.mem_liftStrata_pullback_iff`, `IsClassConfig.of_pullback`:
  unions of parts pulled back along maps of parameters.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}

/-- The folded points of a part with all representatives of their classes. -/
def liftStrata (σ : StructuredFamily (fieldStructure (classType X P)) m K a) (β : Fin m) :
    Set (Point n a.len × (ConfigValue X × P)) :=
  {z | ∃ (p : Point n a.len) (h : p ∈ σ.family.part β),
    value σ ⟨p, σ.family.mem_total_of_mem_part h⟩ = classMk z.2.1 z.2.2 ∧
      z.1 = ((foldedCoord p.1.1 z.2.1, p.1.2), p.2)}

/-- The folded points of a part with their values over one point of `P`. -/
def classSlice (σ : StructuredFamily (fieldStructure (classType X P)) m K a) (β : Fin m) (u : P) :
    Set (Point n a.len × ConfigValue X) :=
  {z | (z.1, (z.2, u)) ∈ liftStrata σ β}

/-- A part is an encoded configuration over `P`: the clauses of
configurations, read on the representatives, with the collar over one point of `P`. -/
structure IsClassConfigPart (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    (β : Fin m) : Prop where
  standIn : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    IsStandIn n (classCodim (value σ p)) p.1.1.1
  invariant : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → ∀ (v : ConfigValue X)
    (u : P), value σ p = classMk v u → ∀ y : ℕ → ℝ, IsStandIn n (codim v) y →
      foldedCoord y v = foldedCoord p.1.1.1 v →
      ∃ h : ((y, p.1.1.2), p.1.2) ∈ σ.family.part β,
        value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p
  support : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    ∀ q ∉ stratumCoords (k + 1) (classCodim (value σ p)), coordPart n p.1.1.1 q = 0
  frame : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → ∀ (v : ConfigValue X)
    (u : P), value σ p = classMk v u →
    (∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1.1 q) →
      LinearIndependent ℝ (fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector (v.2 d) ∈ verticalTangent σ.family.total p.1 ∧
        (n - codim v ≤ d → v.2 d = 0)
  collar : ∀ i : Fin (k + 1), ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z : Point n a.len × (ConfigValue X × P),
      timeParam z.1 ∈ O → codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2))

/-- All parts of a family are class configurations. -/
def IsClassConfig (σ : StructuredFamily (fieldStructure (classType X P)) m K a) : Prop :=
  ∀ β, IsClassConfigPart σ β

/-- The folded points with representatives of a union of parts pulled back along a map of
parameters. -/
theorem mem_liftStrata_pullback_iff
    {σ : StructuredFamily (fieldStructure (classType X P)) m K a}
    {τ : StructuredFamily (fieldStructure (classType X P)) m' K' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {S : Fin m' → Finset (Fin m)}
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalue : ∀ (p : τ.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value τ p = value σ ⟨(p.1.1, c p.1.2), h⟩) (γ : Fin m')
    (z : Point n b.len × (ConfigValue X × P)) :
    z ∈ liftStrata τ γ ↔ timeParam z.1 ∈ τ.family.intervals.box ∧
      ∃ β ∈ S γ, ((z.1.1, c z.1.2), z.2) ∈ liftStrata σ β := by
  obtain ⟨⟨⟨x, t⟩, s⟩, v, u⟩ := z
  constructor
  · rintro ⟨p, hp, hv, he⟩
    obtain ⟨hb, β, hβ, h⟩ := (hpart γ p).1 hp
    rw [hvalue ⟨p, τ.family.mem_total_of_mem_part hp⟩ (σ.family.mem_total_of_mem_part h)] at hv
    obtain ⟨⟨y, t'⟩, s'⟩ := p
    simp only [Prod.ext_iff] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    exact ⟨hb, β, hβ, _, h, hv, rfl⟩
  · rintro ⟨hb, β, hβ, p, hp, hv, he⟩
    obtain ⟨⟨y, t'⟩, s'⟩ := p
    simp only [Prod.ext_iff] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    have hp' : (((y, t), s) : Point n b.len) ∈ τ.family.part γ :=
      (hpart γ _).2 ⟨hb, β, hβ, hp⟩
    exact ⟨_, hp', (hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩
      (σ.family.mem_total_of_mem_part hp)).trans hv, rfl⟩

/-- **Pullbacks.** Unions of parts pulled back along maps of parameters and cut to smaller boxes
are class configurations. -/
theorem IsClassConfig.of_pullback {σ : StructuredFamily (fieldStructure (classType X P)) m K a}
    (hσ : IsClassConfig σ) (τ : StructuredFamily (fieldStructure (classType X P)) m' K' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (S : Fin m' → Finset (Fin m))
    (hbox : ∀ q ∈ τ.family.intervals.box, (q.1, c q.2) ∈ σ.family.intervals.box)
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalue : ∀ (p : τ.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value τ p = value σ ⟨(p.1.1, c p.1.2), h⟩) : IsClassConfig τ := by
  intro γ
  have hbase : ∀ p : τ.family.total, p.1 ∈ τ.family.part γ →
      timeParam p.1 ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, ∃ h : (p.1.1, c p.1.2) ∈
        σ.family.part β, value τ p = value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ :=
    fun p hp ↦
      let ⟨hb, β, hβ, h⟩ := (hpart γ p.1).1 hp
      ⟨hb, β, hβ, h, hvalue p _⟩
  have hlift := mem_liftStrata_pullback_iff hpart hvalue γ
  refine ⟨fun p hp ↦ ?_, fun p hp v u he y hy hfold ↦ ?_, fun p hp ↦ ?_,
    fun p hp v u he hpos ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
  · obtain ⟨-, β, -, h, hv⟩ := hbase p hp
    rw [hv]
    exact (hσ β).standIn ⟨_, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨hb, β, hβ, h, hv⟩ := hbase p hp
    obtain ⟨h', hv'⟩ := (hσ β).invariant ⟨_, σ.family.mem_total_of_mem_part h⟩ h v u
      (hv.symm.trans he) y hy hfold
    have hp' : ((y, p.1.1.2), p.1.2) ∈ τ.family.part γ := (hpart γ _).2 ⟨hb, β, hβ, h'⟩
    exact ⟨hp', ((hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩
      (σ.family.mem_total_of_mem_part h')).trans hv').trans hv.symm⟩
  · obtain ⟨-, β, -, h, hv⟩ := hbase p hp
    rw [hv]
    exact (hσ β).support ⟨_, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨hb, β, hβ, h, hv⟩ := hbase p hp
    obtain ⟨hli, hd⟩ :=
      (hσ β).frame ⟨_, σ.family.mem_total_of_mem_part h⟩ h v u (hv.symm.trans he) hpos
    have hev : ∀ᶠ q in 𝓝 p.1, q ∈ τ.family.total ↔ (q.1, c q.2) ∈ σ.family.total := by
      have hc : Continuous fun q : Point n b.len ↦ ((q.1, c q.2) : Point n a.len) :=
        continuous_fst.prodMk (c.continuous.comp continuous_snd)
      filter_upwards [hc.continuousAt.eventually ((σ.family.isOpenPullback_part β) _ h).2,
        (τ.family.intervals.isOpen_box.preimage continuous_timeParam).mem_nhds hb] with q hq hqb
      simp only [Canon.TopologicalSimplex.map_id] at hq
      refine ⟨fun hqt ↦ ?_, fun hqs ↦ ?_⟩
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqt
        obtain ⟨-, β', -, h'⟩ := (hpart δ q).1 hδ
        exact σ.family.mem_total_of_mem_part h'
      · exact τ.family.mem_total_of_mem_part ((hpart γ q).2 ⟨hqb, β, hβ, hq.2 hqs⟩)
    rw [verticalTangent_eq_of_eventually hev]
    exact ⟨hli, hd⟩
  · -- the collars of the finitely many parts which are united
    choose O hO hmem ε hε hiff using fun β ↦ (hσ β).collar i _ (hbox q₀ hq₀)
    refine ⟨(⋂ β, (fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, c q.2)) ⁻¹' O β),
      isOpen_iInter_of_finite fun β ↦
        (hO β).preimage (continuous_fst.prodMk (c.continuous.comp continuous_snd)),
      mem_iInter.2 hmem, Finset.univ.inf' Finset.univ_nonempty
        (fun o : Option (Fin m) ↦ o.elim 1 ε), ?_, fun z hzO hzi hzc ↦ ?_⟩
    · refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
      cases o with
      | none => exact one_pos
      | some β => exact hε β
    have key : ∀ β, ((z.1.1, c z.1.2), z.2) ∈ liftStrata σ β ↔
        ((z.1.1, c z.1.2), z.2.1) ∈ coneSet i (classSlice σ β z.2.2) := fun β ↦
      hiff β _ (mem_iInter.1 hzO β) hzi (hzc.trans_le
        (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε) (Finset.mem_univ (some β))))
    rw [hlift]
    constructor
    · rintro ⟨hb, β, hβ, hz⟩
      obtain ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := (key β).1 hz
      simp only [Prod.ext_iff] at h₁
      refine ⟨((zS.1.1, z.1.2), zS.2), (hlift _).2 ⟨?_, β, hβ, ?_⟩, x, hx, j, zE, hE, r, hr,
        Prod.ext (Prod.ext h₁.1.1 h₁.1.2) rfl, h₂, h₃⟩
      · show (zS.1.1.2, z.1.2) ∈ τ.family.intervals.box
        rw [← h₁.1.2]
        exact hb
      · show ((zS.1.1, c z.1.2), (zS.2, z.2.2)) ∈ liftStrata σ β
        rw [show ((zS.1.1, c z.1.2) : Point n a.len) = zS.1 from Prod.ext rfl h₁.2]
        exact hS
    · rintro ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
      obtain ⟨hb, β, hβ, hzS⟩ := (hlift (zS.1, (zS.2, z.2.2))).1 hS
      refine ⟨?_, β, hβ, (key β).2 ⟨((zS.1.1, c zS.1.2), zS.2), hzS, x, hx, j, zE, hE, r, hr, ?_,
        h₂, h₃⟩⟩
      · rw [h₁]
        exact hb
      · rw [h₁]

variable (X P) in
/-- The class configurations as a subdiagram of the bordisms with fields. -/
def classConfigSub : Local.Sub (fieldBord (classType X P)) :=
  have key : ∀ {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (classType X P)) m K b)
      (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (f : a ⟶ b),
      IsClassConfig σ → IsClassConfig (σ.reindex φ g f) := fun σ φ g f hσ ↦
    hσ.of_pullback _ (Canon.TopologicalSimplex.map f)
      (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ)
      (fun _ hq ↦ σ.family.intervals.mapsTo_box_reindex g f hq)
      (fun _ _ ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
        fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩)
      fun _ _ ↦ rfl
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsClassConfig (σ : StructuredFamily (fieldStructure (classType X P)) _ _ _))
    (fun _ σ hσ ↦ key σ _ _ _ hσ)
    (fun {_ _} f {L} σ hσ ↦ (fieldBord_map_apply f (L := L) σ).symm ▸ key σ _ _ _ hσ)

variable (X P) in
/-- The class configurations without wall. -/
def classLowerSub : Local.Sub (fieldBord (classType X P)) :=
  Local.Sub.inter (classConfigSub X P)
    (Opens.valueSub (classType X P) fun c ↦ classCodim c ≤ k)

end CobordismSingularities.Collar
