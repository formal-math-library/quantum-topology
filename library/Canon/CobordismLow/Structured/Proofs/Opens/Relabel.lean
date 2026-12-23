import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Relabelling families of bordisms by colours

A colour, locally constant on the union of the parts of a labelled family of bordisms, cuts each
part into relatively clopen pieces.  These may be given new labels or left out: the result is
again a family of bordisms, open over the old one, and relabelling commutes with reindexing.

## Main definitions

* `CobordismLow.Opens.relabelFamily`: the relabelled family.
* `CobordismLow.Opens.relabel`: the relabelled family with its field.

## Main results

* `CobordismLow.Opens.relabel_reindex`: relabelling commutes with reindexing.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism Filter
open scoped Topology

namespace CobordismLow.Opens

variable {n m m' m'' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {J : Type}

section Family

variable (σ : BordismFamily n m k a.len) (c : σ.total → J) (φ : Fin m → J → Option (Fin m'))

/-- The points which get a new label. -/
def relabelPart (γ : Fin m') : Set (Point n a.len) :=
  {p | ∃ β, ∃ h : p ∈ σ.part β, φ β (c ⟨p, σ.mem_total_of_mem_part h⟩) = some γ}

variable {σ c φ}

/-- Near a point of a part the new parts are that part or empty, as the colour there says. -/
theorem eventually_mem_relabelPart (hc : IsLocallyConstant c) {β : Fin m} {p : Point n a.len}
    (hp : p ∈ σ.part β) :
    ∀ᶠ q in 𝓝 p, ∀ γ, q ∈ relabelPart σ c φ γ ↔
      q ∈ σ.part β ∧ φ β (c ⟨p, σ.mem_total_of_mem_part hp⟩) = some γ := by
  have hall := IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily σ.disjoint (𝟙 a)
    (β := β) (p := p) (by simpa using hp) (by simpa using (σ.isBordismFamily β).mem_box p hp)
  have hcol := hc.eventually_eq ⟨p, σ.mem_total_of_mem_part hp⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hcol
  filter_upwards [hall, hcol] with q hall hq γ
  refine ⟨fun ⟨β', hβ', h⟩ ↦ ?_, fun ⟨hβ, h⟩ ↦ ⟨β, hβ, ?_⟩⟩
  · obtain rfl : β' = β := (hall β').resolve_right (by simpa using hβ')
    exact ⟨hβ', (hq ⟨q, σ.mem_total_of_mem_part hβ'⟩ rfl) ▸ h⟩
  · rwa [hq ⟨q, σ.mem_total_of_mem_part hβ⟩ rfl]

/-- The new parts have the tangent spaces of the old. -/
theorem verticalTangent_relabelPart (hc : IsLocallyConstant c) {β : Fin m} {γ : Fin m'}
    {p : Point n a.len} (hp : p ∈ σ.part β)
    (h : φ β (c ⟨p, σ.mem_total_of_mem_part hp⟩) = some γ) :
    verticalTangent (relabelPart σ c φ γ) p = verticalTangent (σ.part β) p := by
  have h' := (Continuous.prodMk_left (X := Ambient n) p.2).continuousAt.eventually
    (eventually_mem_relabelPart (φ := φ) hc hp)
  unfold verticalTangent
  congr 1
  refine tangentConeAt_congr ?_
  exact nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2
    (h'.mono fun e he ↦ (he γ).trans (and_iff_left h)))

/-- The new parts are families of bordisms. -/
theorem isBordismFamily_relabelPart (hc : IsLocallyConstant c) (γ : Fin m') :
    IsBordismFamily σ.intervals (relabelPart σ c φ γ) := by
  have hsub : relabelPart σ c φ γ ⊆ ⋃ β, σ.part β := fun p ⟨β, h, _⟩ ↦ mem_iUnion.2 ⟨β, h⟩
  have hclosed : ∀ p ∈ closure (relabelPart σ c φ γ), timeParam p ∈ σ.intervals.box →
      p ∈ relabelPart σ c φ γ := by
    intro p hp hbox
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (closure_minimal
      (hsub.trans (iUnion_mono fun β ↦ subset_closure))
      (isClosed_iUnion_of_finite fun β ↦ isClosed_closure) hp)
    have hpβ := (σ.isBordismFamily β).isClosed p hβ hbox
    obtain ⟨q, hq, hiff⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually
      (eventually_mem_relabelPart (φ := φ) hc hpβ)).exists
    exact ⟨β, hpβ, ((hiff γ).1 hq).2⟩
  refine ⟨fun p ⟨β, h, _⟩ ↦ (σ.isBordismFamily β).mem_box p h, ?_, hclosed, fun K hK hKbox ↦ ?_,
    ?_, fun p ⟨β, h, h'⟩ i j hij ↦ ?_⟩
  · choose N hN using fun β ↦ (σ.isBordismFamily β).exists_chart_le
    let N₀ := Finset.univ.sup N
    have hN₀ : ∀ β, N β ≤ N₀ := fun β ↦ Finset.le_sup (Finset.mem_univ β)
    refine ⟨N₀, fun p ⟨β, h, _⟩ j hj ↦ (hN β N₀ (hN₀ β)).1 p h j hj,
      IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
    obtain ⟨β, hβ, hφ⟩ := hq
    obtain ⟨W, hWS, hW, hqW⟩ := mem_nhds_iff.1 ((continuous_inclPoint N₀).continuousAt.eventually
      (eventually_mem_relabelPart (φ := φ) hc hβ))
    exact ⟨_, W, (hN β N₀ (hN₀ β)).2, hβ, hW, hqW,
      fun x hx ↦ (hWS hx γ).trans (and_iff_left hφ)⟩
  · have hc' := isCompact_iUnion fun β ↦ (σ.isBordismFamily β).proper K hK hKbox
    refine hc'.of_isClosed_subset ?_ fun p ⟨⟨β, h, _⟩, hpK⟩ ↦ mem_iUnion.2 ⟨β, h, hpK⟩
    convert isClosed_closure.inter (hK.isClosed.preimage continuous_timeParam) using 1
    exact Subset.antisymm (inter_subset_inter_left _ subset_closure)
      fun p ⟨hp, hpK⟩ ↦ ⟨hclosed p hp (hKbox hpK), hpK⟩
  · refine ((Bornology.isBounded_iUnion).2 fun β ↦ (σ.isBordismFamily β).bounded).subset ?_
    rintro _ ⟨q, ⟨β, h, _⟩, rfl⟩
    exact mem_iUnion.2 ⟨β, q, h, rfl⟩
  · rw [verticalTangent_relabelPart hc h h']
    exact (σ.isBordismFamily β).submersive p h i j hij

variable (σ c φ) in
/-- The family with the pieces of the given colours given new labels. -/
def relabelFamily (hc : IsLocallyConstant c) : BordismFamily n m' k a.len where
  intervals := σ.intervals
  part := relabelPart σ c φ
  isBordismFamily := isBordismFamily_relabelPart hc
  disjoint γ γ' hne := disjoint_left.2 fun p ⟨β, h, e⟩ ⟨β', h', e'⟩ ↦ hne (by
    obtain rfl : β = β' := by_contra fun hb ↦ disjoint_left.1 (σ.disjoint hb) h h'
    exact Option.some_injective _ (e.symm.trans e'))

/-- A point of the relabelled family is one of the old. -/
theorem mem_total_of_mem_relabelFamily (hc : IsLocallyConstant c) {p : Point n a.len}
    (hp : p ∈ (relabelFamily σ c φ hc).total) : p ∈ σ.total := by
  obtain ⟨γ, β, h, -⟩ := mem_iUnion.1 hp
  exact σ.mem_total_of_mem_part h

/-- The relabelled family is open over the old one. -/
theorem isOpenPullback_relabelFamily (hc : IsLocallyConstant c) :
    IsOpenPullback (𝟙 a) (relabelFamily σ c φ hc).total σ.total := by
  intro p hp
  refine ⟨by simpa using mem_total_of_mem_relabelFamily hc hp, ?_⟩
  obtain ⟨γ, β, hβ, hφ⟩ := mem_iUnion.1 hp
  have hall := IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily σ.disjoint (𝟙 a)
    (β := β) (p := p) (by simpa using hβ) (by simpa using (σ.isBordismFamily β).mem_box p hβ)
  filter_upwards [hall, eventually_mem_relabelPart (φ := φ) hc hβ] with q hall hq
  simp only [TopologicalSimplex.map_id]
  refine ⟨fun h ↦ mem_total_of_mem_relabelFamily hc h, fun h ↦ ?_⟩
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 h
  obtain rfl : β' = β := (hall β').resolve_right (by simpa using hβ')
  exact mem_iUnion.2 ⟨γ, (hq γ).2 ⟨hβ', hφ⟩⟩

/-- Relabelling commutes with reindexing. -/
theorem relabelFamily_reindex {σ : BordismFamily n m k b.len} {c : σ.total → J}
    (hc : IsLocallyConstant c) {φ : Fin m → J → Option (Fin m')} (ψ' : Fin m' → Option (Fin m''))
    {m₁ : ℕ} (ψ : Fin m → Option (Fin m₁)) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) {c' : (σ.reindex ψ g f).total → J} (hc' : IsLocallyConstant c')
    {φ' : Fin m₁ → J → Option (Fin m'')}
    (hcc : ∀ q h, c' q = c ⟨(q.1.1, TopologicalSimplex.map f q.1.2), h⟩)
    (h : ∀ β p (hp : p ∈ σ.part β), (φ β (c ⟨p, σ.mem_total_of_mem_part hp⟩)).bind ψ' =
      (ψ β).bind fun β' ↦ φ' β' (c ⟨p, σ.mem_total_of_mem_part hp⟩)) :
    (relabelFamily σ c φ hc).reindex ψ' g f = relabelFamily (σ.reindex ψ g f) c' φ' hc' := by
  refine BordismFamily.ext rfl (funext fun δ ↦ Set.ext fun p ↦ ?_)
  constructor
  · rintro ⟨hbox, γ, hγ, β, hβ, hφ⟩
    obtain ⟨β', hψ, hφ'⟩ := Option.bind_eq_some_iff.1
      ((h β _ hβ).symm.trans (Option.bind_eq_some_iff.2 ⟨γ, hφ, hγ⟩))
    exact ⟨β', ⟨hbox, β, hψ, hβ⟩, (hcc _ _).symm ▸ hφ'⟩
  · rintro ⟨β', hp, hφ'⟩
    have hp' := hp
    obtain ⟨hbox, β, hψ, hβ⟩ := hp'
    rw [hcc _ (σ.mem_total_of_mem_part hβ)] at hφ'
    obtain ⟨γ, hφ, hγ⟩ := Option.bind_eq_some_iff.1
      ((h β _ hβ).trans (Option.bind_eq_some_iff.2 ⟨β', hψ, hφ'⟩))
    exact ⟨hbox, γ, hγ, β, hβ, hφ⟩

/-- Relabelling each part as itself changes nothing. -/
theorem relabelFamily_self (hc : IsLocallyConstant c) {φ : Fin m → J → Option (Fin m)}
    (h : ∀ β p (hp : p ∈ σ.part β), φ β (c ⟨p, σ.mem_total_of_mem_part hp⟩) = some β) :
    relabelFamily σ c φ hc = σ := by
  refine BordismFamily.ext rfl (funext fun γ ↦ Set.ext fun p ↦ ?_)
  refine ⟨fun ⟨β, hβ, e⟩ ↦ ?_, fun hp ↦ ⟨γ, hp, h γ p hp⟩⟩
  rw [h β p hβ] at e
  exact Option.some_injective _ e ▸ hβ

end Family

variable {D : FieldType n} [TopologicalSpace J] [DiscreteTopology J] (col : C(D.Value, J))
  (σ : StructuredFamily (fieldStructure D) m k a) (φ : Fin m → J → Option (Fin m'))

/-- The colours read off a field are locally constant. -/
theorem isLocallyConstant_colour : IsLocallyConstant fun p ↦ col (value σ p) :=
  (IsLocallyConstant.iff_continuous _).2
    (col.continuous.comp (σ.str : TangentField D σ.family.total).continuous_value)

/-- The family with field with the pieces of the given colours given new labels. -/
noncomputable def relabel : StructuredFamily (fieldStructure D) m' k a :=
  ⟨relabelFamily σ.family _ φ (isLocallyConstant_colour col σ),
    (fieldStructure D).pull (isOpenPullback_relabelFamily _) σ.str⟩

/-- A relabelled family has the values of the family. -/
theorem value_relabel {p : Point n a.len} (hp : p ∈ (relabel col σ φ).family.total)
    (hp' : p ∈ σ.family.total) : value (relabel col σ φ) ⟨p, hp⟩ = value σ ⟨p, hp'⟩ :=
  congrArg (σ.str : TangentField D σ.family.total).value (Subtype.ext
    (show ((p.1, TopologicalSimplex.map (𝟙 a) p.2) : Point n a.len) = p by simp))

/-- Relabelling commutes with reindexing, if the new labels agree on the colours that occur. -/
theorem relabel_reindex {m₁ : ℕ} {σ : StructuredFamily (fieldStructure D) m k b}
    {φ : Fin m → J → Option (Fin m')} (ψ' : Fin m' → Option (Fin m''))
    (ψ : Fin m → Option (Fin m₁)) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    {φ' : Fin m₁ → J → Option (Fin m'')}
    (h : ∀ β p (hp : p ∈ σ.family.part β),
      (φ β (col (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩))).bind ψ' =
        (ψ β).bind fun β' ↦ φ' β' (col (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩))) :
    (relabel col σ φ).reindex ψ' g f = relabel col (σ.reindex ψ g f) φ' := by
  refine StructuredFamily.eq_of_value_eq
      (relabelFamily_reindex (isLocallyConstant_colour col σ) ψ' ψ g f
    (isLocallyConstant_colour col _) (fun q _ ↦ rfl) h) fun p hp hp' ↦ ?_
  have hσ : (p.1, TopologicalSimplex.map f p.2) ∈ σ.family.total :=
    mem_total_of_mem_relabelFamily (isLocallyConstant_colour col σ)
        ((relabel col σ φ).family.isOpenPullback_reindex ψ' g f p hp).1
  exact (value_relabel col σ φ _ hσ).trans
    (value_relabel col _ φ' hp'
      (mem_total_of_mem_relabelFamily (isLocallyConstant_colour col _) hp')).symm

/-- Relabelling each part as itself changes nothing, also with fields. -/
theorem relabel_self {φ : Fin m → J → Option (Fin m)}
    (h : ∀ β p (hp : p ∈ σ.family.part β),
      φ β (col (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) = some β) :
    relabel col σ φ = σ :=
  StructuredFamily.eq_of_value_eq (relabelFamily_self (isLocallyConstant_colour col σ) h)
    fun _ hp hp' ↦ value_relabel col σ φ hp hp'

end CobordismLow.Opens
