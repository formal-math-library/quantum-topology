import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.CobordismSingularities.Bord

/-!
# Continuous bordisms with singularities as bordisms with fields

The strata of a bordism with conical singularities have different dimensions.  The double of the
stratum of codimension `j`, times a sphere of dimension `j` in spare coordinates, is a family of
`n`-manifolds, and all strata together form one family of bordisms with fields.  The value of the
field at a point is the label and, for `d < n - j`, the vector that the framing takes to the basis
vector `d` at the point folded into the orthant; so mirror points carry the same value, and the
field needs no condition and is moved by no linear map.

A point `y` of `ℝ^∞` of the stratum `j` has `y 0 = j`, its sphere coordinates at `1, …, j + 1`,
zeros up to `n + 1`, and the coordinate `p` of the double at `n + 2 + p`.

## Main definitions

* `CobordismSingularities.Excision.configType X`: the kind of fields.
* `CobordismSingularities.Excision.strata σ β`: the folded points of a part with their values.
* `CobordismSingularities.Excision.IsConfigPart σ β`: a part is an encoded bordism with
  singularities, with exact collars near each time and parameter.
* `CobordismSingularities.Excision.configSub X`: these families as a subdiagram.

## Main results

* `CobordismSingularities.Excision.IsConfig.of_pullback`: unions of parts pulled back along maps
  of parameters and cut to smaller boxes are configurations.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} (X : SingularityShape n k)

/-- The values of the fields of configurations: the label, with its codimension, and the frame at
the folded point. -/
abbrev ConfigValue : Type :=
  WithDiscreteTopology (Σ j, X.Label j) × (Fin n → Ambient n)

/-- The kind of fields of configurations: any value is admissible and linear maps move none. -/
def configType : FieldType n where
  Value := ConfigValue X
  IsAdmissible _ _ := True
  map _ v := v
  map_id _ := rfl
  map_congr _ _ := rfl
  isAdmissible_map _ _ := trivial
  continuous_map _ hv := hv

variable {X}

/-- The codimension of the stratum of a value. -/
def codim (v : ConfigValue X) : ℕ :=
  v.1.ofTopology.1

/-- The coordinates of the double in those of a configuration. -/
def coordPart (n : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun p ↦ y (n + 2 + p)

/-- The sequence with the absolute values of the first `c` coordinates. -/
def fold (c : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun p ↦ if p < c then |x p| else x p

/-- The coordinates, folded into the orthant, of a point with a value. -/
def foldedCoord (y : ℕ → ℝ) (v : ConfigValue X) : ℕ → ℝ :=
  fold (k - codim v) (coordPart n y)

/-- A vector of the double as a vector of the ambient space of configurations. -/
def liftVector (e : Ambient n) : Ambient n :=
  (fun q ↦ if q < n + 2 then 0 else e.1 (q - (n + 2)), e.2)

/-- The first coordinates of a point of the stratum `j`: its tag and a point of the `j`-sphere. -/
structure IsStandIn (n j : ℕ) (y : ℕ → ℝ) : Prop where
  tag : y 0 = j
  sphere : ∑ q ∈ Finset.range (j + 1), y (q + 1) ^ 2 = 1
  rest : ∀ q, j + 1 < q → q < n + 2 → y q = 0

variable {l : ℕ}

variable (X) in
/-- The vector `e` at a point over the cone on a link: the sum of the radial component, a vector
of the link at `xE` taken by its framing to the basis vector `d`, and a combination of the frame
of the stratum. -/
def IsConeVector (i : Fin k) (x : X.Label i.succ) (j : Fin ((i : ℕ) + 1))
    (xE : HigherBord.TotalInf n 0) (frame : Fin n → Ambient n) (d : Fin (n - (j : ℕ)))
    (e : Ambient n) : Prop :=
  ∃ zE ∈ X.link i x j, zE.1.1 = xE ∧ zE.2.snd = EuclideanSpace.single d (1 : ℝ) ∧
    ∃ (b : ℝ) (w : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))),
      zE.1.2.2 = linkDirection n i b w ∧
      e = (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 +
          ∑ q, w q • (frame (q.castLE (Nat.sub_le _ _))).1,
        ∑ q, w q • (frame (q.castLE (Nat.sub_le _ _))).2)

/-- The folded points with values that the product of the points of codimension `i + 1` in `S`
with the cones on their links has. -/
def coneSet (i : Fin k) (S : Set (Point n l × ConfigValue X)) :
    Set (Point n l × ConfigValue X) :=
  {z | ∃ zS ∈ S, ∃ x : X.Label i.succ, zS.2.1.ofTopology = ⟨i.succ, x⟩ ∧
    ∃ j : Fin ((i : ℕ) + 1), ∃ zE ∈ X.link i x j, ∃ a : ℝ, 0 ≤ a ∧
      z.1 = ((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zS.1.1.1, zS.1.1.2),
        zS.1.2) ∧
      z.2.1.ofTopology = ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
      ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
          IsConeVector X i x j zE.1.1 zS.2.2 ⟨d, hd⟩ (z.2.2 d)
        else z.2.2 d = 0}

variable {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}

/-- The folded points of a part, with their values. -/
def strata (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) :
    Set (Point n a.len × ConfigValue X) :=
  {z | ∃ (p : Point n a.len) (h : p ∈ σ.family.part β),
    z = (((foldedCoord p.1.1 (value σ ⟨p, σ.family.mem_total_of_mem_part h⟩), p.1.2), p.2),
      value σ ⟨p, σ.family.mem_total_of_mem_part h⟩)}

/-- The conditions on the positions of the strata of a part, without frames and collars.

* (`standIn`) the first coordinates are the tag of the codimension of the value and a point of the
  sphere;
* (`invariant`) the sphere point and the signs of the radial coordinates change nothing;
* (`support`) a stratum uses only its coordinates. -/
structure HasStrata (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) :
    Prop where
  standIn : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    IsStandIn n (codim (value σ p)) p.1.1.1
  invariant : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → ∀ y : ℕ → ℝ,
    IsStandIn n (codim (value σ p)) y →
      foldedCoord y (value σ p) = foldedCoord p.1.1.1 (value σ p) →
      ∃ h : ((y, p.1.1.2), p.1.2) ∈ σ.family.part β,
        value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p
  support : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    ∀ q ∉ stratumCoords k (codim (value σ p)), coordPart n p.1.1.1 q = 0

/-- A part is an encoded configuration of strata: it has strata, and

* (`frame`) at points in the orthant the first `n - j` vectors of the value are independent and
  tangent, the others vanish;
* (`collar`) near each time and parameter of the box, where a radial coordinate is small the
  strata are exactly the product of its stratum with the cones on the links. -/
structure IsConfigPart (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) :
    Prop extends HasStrata σ β where
  frame : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    (∀ q < k - codim (value σ p), 0 ≤ coordPart n p.1.1.1 q) →
      LinearIndependent ℝ (fun d : Fin (n - codim (value σ p)) ↦
        (value σ p).2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector ((value σ p).2 d) ∈ verticalTangent σ.family.total p.1 ∧
        (n - codim (value σ p) ≤ d → (value σ p).2 d = 0)
  collar : ∀ i : Fin k, ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β))

/-- All parts of a family are encoded configurations. -/
def IsConfig (σ : StructuredFamily (fieldStructure (configType X)) m K a) : Prop :=
  ∀ β, IsConfigPart σ β

/-- The parts of a configuration have strata. -/
theorem IsConfig.hasStrata {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hσ : IsConfig σ) (β : Fin m) : HasStrata σ β :=
  (hσ β).toHasStrata

/-- Unions of parts pulled back along maps of parameters and cut to smaller boxes are
configurations. -/
theorem IsConfig.of_pullback {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hσ : IsConfig σ) (τ : StructuredFamily (fieldStructure (configType X)) m' K' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (S : Fin m' → Finset (Fin m))
    (hbox : ∀ q ∈ τ.family.intervals.box, (q.1, c q.2) ∈ σ.family.intervals.box)
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalue : ∀ (p : τ.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value τ p = value σ ⟨(p.1.1, c p.1.2), h⟩) : IsConfig τ := by
  intro γ
  have hbase : ∀ p : τ.family.total, p.1 ∈ τ.family.part γ →
      timeParam p.1 ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, ∃ h : (p.1.1, c p.1.2) ∈
        σ.family.part β, value τ p = value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ :=
    fun p hp ↦
      let ⟨hb, β, hβ, h⟩ := (hpart γ p.1).1 hp
      ⟨hb, β, hβ, h, hvalue p _⟩
  have hstrata : ∀ z : Point n b.len × ConfigValue X, z ∈ strata τ γ ↔
      timeParam z.1 ∈ τ.family.intervals.box ∧
        ∃ β ∈ S γ, ((z.1.1, c z.1.2), z.2) ∈ strata σ β := by
    intro z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hb, β, hβ, h, hv⟩ := hbase ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp
      exact ⟨hb, β, hβ, _, h, by rw [hv]; rfl⟩
    · rintro ⟨hb, β, hβ, p, hp, hz⟩
      obtain ⟨⟨⟨y, t⟩, s⟩, v⟩ := z
      obtain ⟨⟨y', t'⟩, s'⟩ := p
      obtain rfl : t = t' := congrArg (fun w ↦ w.1.1.2) hz
      obtain rfl : c s = s' := congrArg (fun w ↦ w.1.2) hz
      have hp' : ((y', t), s) ∈ τ.family.part γ := (hpart γ _).2 ⟨hb, β, hβ, hp⟩
      obtain rfl := congrArg Prod.snd hz
      obtain rfl := congrArg (fun w ↦ w.1.1.1) hz
      have hv := hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩
        (σ.family.mem_total_of_mem_part hp)
      exact ⟨_, hp', by rw [hv]; rfl⟩
  refine ⟨⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_⟩, fun p hp hpos ↦ ?_,
    fun i q₀ hq₀ ↦ ?_⟩
  · obtain ⟨-, β, -, h, hv⟩ := hbase p hp
    rw [hv]
    exact (hσ β).standIn ⟨_, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨hb, β, hβ, h, hv⟩ := hbase p hp
    rw [hv] at hy hfold ⊢
    obtain ⟨h', hv'⟩ := (hσ β).invariant ⟨_, σ.family.mem_total_of_mem_part h⟩ h y hy hfold
    have hp' : ((y, p.1.1.2), p.1.2) ∈ τ.family.part γ := (hpart γ _).2 ⟨hb, β, hβ, h'⟩
    exact ⟨hp', (hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩
      (σ.family.mem_total_of_mem_part h')).trans hv'⟩
  · obtain ⟨-, β, -, h, hv⟩ := hbase p hp
    rw [hv]
    exact (hσ β).support ⟨_, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨hb, β, hβ, h, hv⟩ := hbase p hp
    rw [hv] at hpos ⊢
    obtain ⟨hli, hd⟩ := (hσ β).frame ⟨_, σ.family.mem_total_of_mem_part h⟩ h hpos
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
    have hcol : ∀ β : Fin m, ∃ O, IsOpen O ∧ (q₀.1, c q₀.2) ∈ O ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ z : Point n a.len × ConfigValue X,
          timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < ε →
            (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)) :=
      fun β ↦ (hσ β).collar i _ (hbox q₀ hq₀)
    choose O hO hmem ε hε hiff using hcol
    refine ⟨(⋂ β, (fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, c q.2)) ⁻¹' O β),
      isOpen_iInter_of_finite fun β ↦
        (hO β).preimage (continuous_fst.prodMk (c.continuous.comp continuous_snd)),
      mem_iInter.2 hmem, Finset.univ.inf' Finset.univ_nonempty
        (fun o : Option (Fin m) ↦ o.elim 1 ε), ?_, fun z hzO hzi hzc ↦ ?_⟩
    · refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
      cases o with
      | none => exact one_pos
      | some β => exact hε β
    have key : ∀ β, ((z.1.1, c z.1.2), z.2) ∈ strata σ β ↔
        ((z.1.1, c z.1.2), z.2) ∈ coneSet i (strata σ β) := fun β ↦
      hiff β _ (mem_iInter.1 hzO β) hzi (hzc.trans_le
        (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε) (Finset.mem_univ (some β))))
    rw [hstrata]
    constructor
    · rintro ⟨hb, β, hβ, hz⟩
      obtain ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := (key β).1 hz
      simp only [Prod.ext_iff] at h₁
      refine ⟨((zS.1.1, z.1.2), zS.2), (hstrata _).2 ⟨?_, β, hβ, ?_⟩, x, hx, j, zE, hE, r, hr,
        Prod.ext (Prod.ext h₁.1.1 h₁.1.2) rfl, h₂, h₃⟩
      · show (zS.1.1.2, z.1.2) ∈ τ.family.intervals.box
        rw [← h₁.1.2]
        exact hb
      · rw [show ((zS.1.1, c z.1.2), zS.2) = zS from Prod.ext (Prod.ext rfl h₁.2) rfl]
        exact hS
    · rintro ⟨zS, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
      obtain ⟨hb, β, hβ, hzS⟩ := (hstrata zS).1 hS
      refine ⟨?_, β, hβ, (key β).2 ⟨((zS.1.1, c zS.1.2), zS.2), hzS, x, hx, j, zE, hE, r, hr, ?_,
        h₂, h₃⟩⟩
      · rw [h₁]
        exact hb
      · rw [h₁]

variable (X) in
/-- The configurations as a subdiagram of the bordisms with fields. -/
def configSub : Local.Sub (fieldBord (configType X)) :=
  have key : ∀ {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (configType X)) m K b) (φ : Fin m → Option (Fin m'))
      (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (f : a ⟶ b),
      IsConfig σ → IsConfig (σ.reindex φ g f) := fun σ φ g f hσ ↦
    hσ.of_pullback _ (Canon.TopologicalSimplex.map f)
      (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ)
      (fun _ hq ↦ σ.family.intervals.mapsTo_box_reindex g f hq)
      (fun _ _ ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
        fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩)
      fun _ _ ↦ rfl
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsConfig (σ : StructuredFamily (fieldStructure (configType X)) _ _ _))
    (fun _ σ hσ ↦ key σ _ _ _ hσ)
    (fun {_ _} f {L} σ hσ ↦ (fieldBord_map_apply f (L := L) σ).symm ▸ key σ _ _ _ hσ)

end CobordismSingularities.Excision
