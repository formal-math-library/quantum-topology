import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismSingularities.Structured.Bord
import Canon.CobordismSingularities.Structured.Proofs.Excision.Shape

/-!
# Structured bordisms with singularities as bordisms with fields

As in the framed case the doubles of the strata, times spheres in spare coordinates, form one
family of `n`-manifolds.  The value of the field at a point is the class of a representative at the
point folded into the orthant: a frame of the bundle of its stratum, the vectors taken to it and
the walls over the point.  Within a collar the strata are exactly the product with the links, so
the walls over their points are those that the links give.

## Main definitions

* `CobordismSingularities.Structured.Excision.configType X`: the kind of fields.
* `CobordismSingularities.Structured.Excision.IsWalls`: the walls over one point are graphs of
  injective linear maps along the link.
* `CobordismSingularities.Structured.Excision.IsRegularWalls`: continuity and smoothness of walls.
* `CobordismSingularities.Structured.Excision.IsTranslated`: walls near the corners of links.
* `CobordismSingularities.Structured.Excision.IsConfigPart σ β`: a part is an encoded bordism.
* `CobordismSingularities.Structured.Excision.configSub X`, `lowerSub X`: the subdiagrams.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfig.of_pullback`: unions of pulled back parts
  cut to smaller boxes are configurations.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismSingularities.Excision (coordPart fold liftVector IsStandIn)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n k)

/-- The kind of fields of structured configurations: any value is admissible and linear maps move
none. -/
def configType : FieldType n where
  Value := ConfigValue X
  IsAdmissible _ _ := True
  map _ v := v
  map_id _ := rfl
  map_congr _ _ := rfl
  isAdmissible_map _ _ := trivial
  continuous_map _ hv := hv

variable {X}

/-- The coordinates, folded into the orthant, of a point with a value. -/
def foldedCoord (y : ℕ → ℝ) (v : ConfigValue X) : ℕ → ℝ :=
  fold (k - codim v) (coordPart n y)

/-- The walls of a representative over a point of the stratum `i + 1`: over every point of the
link an offset and a linear map of the tangent vectors of its cylinder, with values in the
coordinates of the link, which with the components in the box is injective. -/
structure IsWalls (i : Fin k) (β : StratumRep X i.succ) : Prop where
  unique : ∀ j, ∀ w ∈ β.walls j, ∀ w' ∈ β.walls j, w.1 = w'.1 → w.2 = w'.2
  injective : ∀ j, ∀ w ∈ β.walls j, ∀ w' ∈ β.walls j, w.2 = w'.2 → w.1.2.2 = w'.1.2.2 →
    w.1 = w'.1
  domain : ∀ j : Fin ((i : ℕ) + 1), ∀ e U,
    (∃ o, ((e, U), o) ∈ β.walls j) ↔
      ∃ r, (e, r) ∈ X.link i β.frame j ∧ U ∈ Submodule.span ℝ (range r.vec)
  empty : ∀ j, (i : ℕ) < j → β.walls j = ∅
  add_mem : ∀ j e U U' pt V V', ((e, U), (pt, V)) ∈ β.walls j → ((e, U'), (pt, V')) ∈ β.walls j →
    ((e, U + U'), (pt, V + V')) ∈ β.walls j
  smul_mem : ∀ j e U pt V (b : ℝ), ((e, U), (pt, V)) ∈ β.walls j →
    ((e, b • U), (pt, b • V)) ∈ β.walls j
  point_eq : ∀ j e U U' pt pt' V V', ((e, U), (pt, V)) ∈ β.walls j →
    ((e, U'), (pt', V')) ∈ β.walls j → pt = pt'
  support : ∀ j, ∀ w ∈ β.walls j, ∀ p ∉ range (linkCoord k i), w.2.1 p = 0 ∧ w.2.2 p = 0

/-- Near the corner of codimension `i' + 1` of the link the walls move with the point along its
radial coordinate, less than `c`, taking radial vectors to radial vectors. -/
def IsTranslated (i : Fin k) (i' : Fin (i : ℕ)) (c : ℝ) (β : StratumRep X i.succ) : Prop :=
  ∀ j : ℕ, j ≤ (i' : ℕ) → ∀ e U pt V, ((e, U), (pt, V)) ∈ β.walls j →
    e (radialCoord i i') = 0 → ∀ a b : ℝ, 0 ≤ a → a < c →
      ((Pi.single (radialCoord i i') a + e, (Pi.single (radialCoord i i') b, 0) + U),
        (Pi.single (radialCoord k i') a + pt, Pi.single (radialCoord k i') b + V)) ∈ β.walls j

/-- A graph of walls over points with frames is continuous, and along the links, near every point,
a continuous family of smooth maps in finitely many coordinates with derivative the vector. -/
def IsRegularWalls {A P : Type} [TopologicalSpace A] [TopologicalSpace P]
    (S : Set (((A × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))) : Prop :=
  (∃ g, ContinuousOn g (Prod.fst '' S) ∧ ∀ w ∈ S, w.2 = g w.1) ∧
    ∀ w₀ ∈ S, ∃ U : Set A, IsOpen U ∧ w₀.1.1.1 ∈ U ∧
      ∃ (r r' : ℕ) (Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
        ∀ w ∈ S, w.1.1.1 ∈ U → w.1.2.2.2 = 0 → ∃ e u : Fin r → ℝ,
          w.1.2.1 = extendZero r e ∧ w.1.2.2.1 = extendZero r u ∧
            w.2 = (extendZero r' (Ψ w.1.1.1 e), extendZero r' (fderiv ℝ (Ψ w.1.1.1) e u))

/-- Regularity of walls is pulled back along continuous maps of points. -/
theorem IsRegularWalls.comap {A A' P : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace P] {S : Set (((A × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    {S' : Set (((A' × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    (hS : IsRegularWalls S) {φ : A' → A} (hφ : Continuous φ)
    (hle : ∀ w ∈ S', (((φ w.1.1.1, w.1.1.2), w.1.2), w.2) ∈ S) : IsRegularWalls S' := by
  obtain ⟨⟨g, hg, hgeq⟩, hsm⟩ := hS
  refine ⟨⟨fun x ↦ g ((φ x.1.1, x.1.2), x.2), ?_, fun w hw ↦ hgeq _ (hle w hw)⟩, fun w₀ hw₀ ↦ ?_⟩
  · refine hg.comp (((hφ.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousOn ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hle w hw, rfl⟩
  · obtain ⟨U, hU, hw₀U, r, r', Ψ, hΨ, hrep⟩ := hsm _ (hle w₀ hw₀)
    exact ⟨φ ⁻¹' U, hU.preimage hφ, hw₀U, r, r', fun x ↦ Ψ (φ x),
      ⟨fun x hx ↦ hΨ.1 _ hx, fun q ↦ (hΨ.2 q).comp
        (f := fun x : A' × (Fin r → ℝ) ↦ (φ x.1, x.2))
        ((hφ.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun x hx ↦ ⟨hx.1, hx.2⟩⟩, fun w hw hwU h0 ↦ hrep _ (hle w hw) hwU h0⟩

variable {l m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}

/-- The folded points of a part, with their values. -/
def strata (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) :
    Set (Point n a.len × ConfigValue X) :=
  {z | ∃ (p : Point n a.len) (h : p ∈ σ.family.part β),
    z = (((foldedCoord p.1.1 (value σ ⟨p, σ.family.mem_total_of_mem_part h⟩), p.1.2), p.2),
      value σ ⟨p, σ.family.mem_total_of_mem_part h⟩)}

/-- The walls over the points of a part, as graphs over points, frames and link vectors. -/
def wallGraph (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) (i : Fin k)
    (j : ℕ) :
    Set (((Point n a.len × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) :=
  {w | ∃ h : w.1.1.1 ∈ σ.family.part β, ∃ r : StratumRep X i.succ,
    value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = mkValue i.succ r ∧ r.frame = w.1.1.2 ∧
      (w.1.2, w.2) ∈ r.walls j}

/-- A part is an encoded configuration of structured strata.

* (`standIn`) the first coordinates are the tag of the codimension of the value and a point of the
  sphere;
* (`invariant`) the sphere point and the signs of the radial coordinates change nothing;
* (`support`) a stratum uses only its coordinates;
* (`frame`) at points in the orthant the vectors of a representative are independent and tangent,
  those from `n - j` on vanish, and those of the stratum `0` have no walls;
* (`walls`, `regular_walls`) the walls over a point are wall maps, which are zero on the radial
  vector, regular in point, frame and vector;
* (`translated`) near the corners of the links they move with the radial coordinate;
* (`collar`) near each time and parameter of the box, where a radial coordinate is small the
  strata are exactly the product of its stratum with the cones on the links. -/
structure IsConfigPart (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) :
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
  frame : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    (∀ q < k - codim (value σ p), 0 ≤ coordPart n p.1.1.1 q) →
      ∀ j r, value σ p = mkValue j r →
        LinearIndependent ℝ (fun d : Fin (n - j) ↦ r.vec (d.castLE (Nat.sub_le _ _))) ∧
        (∀ d : Fin n, liftVector (r.vec d) ∈ verticalTangent σ.family.total p.1 ∧
          (n - (j : ℕ) ≤ d → r.vec d = 0)) ∧
        ((j : ℕ) = 0 → r.walls = fun _ ↦ ∅)
  walls : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → ∀ (i : Fin k) r,
    value σ p = mkValue i.succ r → IsWalls i r ∧
      ∀ j e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
        ((e, (0, a)), (pt, V)) ∈ r.walls j → V = 0
  regular_walls : ∀ (i : Fin k) (j : ℕ), IsRegularWalls (wallGraph σ β i j)
  translated : ∀ (i : Fin k) (i' : Fin (i : ℕ)), ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
      timeParam p.1 ∈ O → ∀ r, value σ p = mkValue i.succ r → IsTranslated i i' c r
  collar : ∀ i : Fin k, ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ i → z.1.1.1 (radialCoord k i) < c →
        (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β))

/-- All parts of a family are encoded configurations. -/
def IsConfig (σ : StructuredFamily (fieldStructure (configType X)) m K a) : Prop :=
  ∀ β, IsConfigPart σ β

/-- The strata of unions of parts pulled back along maps of parameters and cut to smaller boxes
are the pulled back strata over the box. -/
theorem mem_strata_pullback_iff {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m' K' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {S : Fin m' → Finset (Fin m)}
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalue : ∀ (p : τ.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value τ p = value σ ⟨(p.1.1, c p.1.2), h⟩) (γ : Fin m')
    (z : Point n b.len × ConfigValue X) :
    z ∈ strata τ γ ↔ timeParam z.1 ∈ τ.family.intervals.box ∧
      ∃ β ∈ S γ, ((z.1.1, c z.1.2), z.2) ∈ strata σ β := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hb, β, hβ, h⟩ := (hpart γ p).1 hp
    refine ⟨hb, β, hβ, _, h, ?_⟩
    rw [hvalue ⟨p, τ.family.mem_total_of_mem_part hp⟩ (σ.family.mem_total_of_mem_part h)]
    rfl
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
  have hstrata := mem_strata_pullback_iff hpart hvalue γ
  refine ⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_, fun p hp hpos ↦ ?_,
    fun p hp i r hr ↦ ?_, fun i j ↦ ?_, fun i i' q₀ hq₀ ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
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
    intro j r hr
    obtain ⟨hli, hd, hw⟩ :=
      (hσ β).frame ⟨_, σ.family.mem_total_of_mem_part h⟩ h hpos j r hr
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
    exact ⟨hli, hd, hw⟩
  · obtain ⟨-, β, -, h, hv⟩ := hbase p hp
    exact (hσ β).walls ⟨_, σ.family.mem_total_of_mem_part h⟩ h i r (hv ▸ hr)
  · -- near each point only one of the parts is there
    classical
    choose g hg hgeq using fun β ↦ ((hσ β).regular_walls i j).1
    let cp : Point n b.len → Point n a.len := fun p ↦ (p.1, c p.2)
    let L : (Point n b.len × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n) →
        (Point n a.len × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n) :=
      fun x ↦ ((cp x.1.1, x.1.2), x.2)
    have hcp : Continuous cp := continuous_fst.prodMk (c.continuous.comp continuous_snd)
    have hL : Continuous L := by fun_prop
    have hlift : ∀ w ∈ wallGraph τ γ i j, ∀ β, cp w.1.1.1 ∈ σ.family.part β →
        (L w.1, w.2) ∈ wallGraph σ β i j := fun w ⟨hp, r, hr, hf, hw⟩ β hβ ↦
      ⟨hβ, r, (hvalue ⟨_, τ.family.mem_total_of_mem_part hp⟩
        (σ.family.mem_total_of_mem_part hβ)).symm.trans hr, hf, hw⟩
    let G : (Point n b.len × X.Frame i.succ) × ((ℕ → ℝ) × Ambient n) → (ℕ → ℝ) × (ℕ → ℝ) :=
      fun x ↦ if h : ∃ β, cp x.1.1 ∈ σ.family.part β then g h.choose (L x) else 0
    have hG : ∀ x β, cp x.1.1 ∈ σ.family.part β → G x = g β (L x) := fun x β hβ ↦ by
      have h : ∃ β, cp x.1.1 ∈ σ.family.part β := ⟨β, hβ⟩
      simp only [G, dif_pos h]
      congr
      by_contra hne
      exact Set.disjoint_left.1 (σ.family.disjoint hne) h.choose_spec hβ
    refine ⟨⟨G, ?_, fun w hw ↦ ?_⟩, fun w₀ hw₀ ↦ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨-, β, -, hβ⟩ := (hpart γ _).1 hw.1
      have hev : ∀ᶠ x in 𝓝[Prod.fst '' wallGraph τ γ i j] w.1,
          L x ∈ Prod.fst '' wallGraph σ β i j ∧ cp x.1.1 ∈ σ.family.part β := by
        have hmem : ∀ᶠ x in 𝓝 w.1, cp x.1.1 ∈ σ.family.total →
            cp x.1.1 ∈ σ.family.part β := by
          filter_upwards [(hcp.comp (continuous_fst.comp continuous_fst)).continuousAt.eventually
            ((σ.family.isOpenPullback_part β) _ hβ).2] with x hx ht
          simp only [Canon.TopologicalSimplex.map_id, Function.comp_apply] at hx
          exact hx.2 ht
        filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxd
        obtain ⟨w', hw', rfl⟩ := hxd
        obtain ⟨-, β', -, hβ'⟩ := (hpart γ _).1 hw'.1
        have hxβ := hx (σ.family.mem_total_of_mem_part hβ')
        exact ⟨⟨_, hlift w' hw' β hxβ, rfl⟩, hxβ⟩
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_
        (hev.mono fun x hx ↦ hG x β hx.2) (hG w.1 β hβ)
      refine ((hg β) (L w.1) ⟨_, hlift w hw β hβ, rfl⟩).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.2 ⟨hL.continuousAt.mono_left nhdsWithin_le_nhds,
        hev.mono fun x hx ↦ hx.1⟩
    · obtain ⟨-, β, -, hβ⟩ := (hpart γ _).1 hw.1
      rw [hG w.1 β hβ]
      exact hgeq β _ (hlift w hw β hβ)
    · obtain ⟨-, β, -, hβ⟩ := (hpart γ _).1 hw₀.1
      obtain ⟨U, hU, hw₀U, r, r', Ψ, hΨ, hrep⟩ :=
        ((hσ β).regular_walls i j).2 _ (hlift w₀ hw₀ β hβ)
      obtain ⟨O, hO, hOopen, hw₀O⟩ := mem_nhds_iff.1
        (hcp.continuousAt.eventually ((σ.family.isOpenPullback_part β) _ hβ).2)
      refine ⟨cp ⁻¹' U ∩ O, (hU.preimage hcp).inter hOopen,
        ⟨hw₀U, hw₀O⟩, r, r', fun x ↦ Ψ (cp x),
        ⟨fun x hx ↦ hΨ.1 _ hx.1, fun q ↦ (hΨ.2 q).comp
          (f := fun x : Point n b.len × (Fin r → ℝ) ↦ (cp x.1, x.2))
          ((hcp.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun x hx ↦ ⟨hx.1.1, hx.2⟩⟩, fun w hw hwU h0 ↦ ?_⟩
      obtain ⟨-, β', -, hβ'⟩ := (hpart γ _).1 hw.1
      have hmem := hO hwU.2
      simp only [mem_ofPred_eq, Canon.TopologicalSimplex.map_id] at hmem
      exact hrep _ (hlift w hw β (hmem.2 (σ.family.mem_total_of_mem_part hβ'))) hwU.1 h0
  · have htr : ∀ β : Fin m, ∃ O, IsOpen O ∧ (q₀.1, c q₀.2) ∈ O ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ p : σ.family.total, p.1 ∈ σ.family.part β → timeParam p.1 ∈ O →
          ∀ r, value σ p = mkValue i.succ r → IsTranslated i i' ε r :=
      fun β ↦ (hσ β).translated i i' _ (hbox q₀ hq₀)
    choose O hO hmem ε hε htr using htr
    refine ⟨(⋂ β, (fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, c q.2)) ⁻¹' O β),
      isOpen_iInter_of_finite fun β ↦
        (hO β).preimage (continuous_fst.prodMk (c.continuous.comp continuous_snd)),
      mem_iInter.2 hmem, Finset.univ.inf' Finset.univ_nonempty
        (fun o : Option (Fin m) ↦ o.elim 1 ε), ?_, fun p hp hpO r hr ↦ ?_⟩
    · refine (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_
      cases o with
      | none => exact one_pos
      | some β => exact hε β
    obtain ⟨-, β, -, h, hv⟩ := hbase p hp
    intro j hj e U pt V hw he d b hd hdc
    exact htr β ⟨_, σ.family.mem_total_of_mem_part h⟩ h (mem_iInter.1 hpO β) r (hv ▸ hr) j hj e U
      pt V hw he d b hd (hdc.trans_le (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε)
        (Finset.mem_univ (some β))))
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
      obtain ⟨w, ⟨zS, hS, r, hr, a', ha', rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ :=
        (key β).1 hz
      simp only [Prod.ext_iff] at h₁
      refine ⟨(((Pi.single (radialCoord k i) a' + zS.1.1.1, zS.1.1.2), z.1.2), r.addRadial k),
        ⟨((zS.1.1, z.1.2), zS.2), (hstrata _).2 ⟨?_, β, hβ, ?_⟩, r, hr, a', ha', rfl⟩, j, e, rE, hE,
        pt, r', hover, Prod.ext (Prod.ext h₁.1.1 h₁.1.2) rfl, h₂⟩
      · show (zS.1.1.2, z.1.2) ∈ τ.family.intervals.box
        rw [← h₁.1.2]
        exact hb
      · rw [show ((zS.1.1, c z.1.2), zS.2) = zS from Prod.ext (Prod.ext rfl h₁.2) rfl]
        exact hS
    · rintro ⟨w, ⟨zS, hS, r, hr, a', ha', rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩
      obtain ⟨hb, β, hβ, hzS⟩ := (hstrata zS).1 hS
      refine ⟨?_, β, hβ, (key β).2 ⟨(((Pi.single (radialCoord k i) a' + zS.1.1.1, zS.1.1.2),
        c zS.1.2), r.addRadial k), ⟨((zS.1.1, c zS.1.2), zS.2), hzS, r, hr, a', ha', rfl⟩, j, e,
        rE, hE, pt, r', hover, ?_, h₂⟩⟩
      · rw [h₁]
        exact hb
      · rw [h₁]

variable (X) in
/-- The structured configurations as a subdiagram of the bordisms with fields. -/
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

/-- The structured configurations without points of the deepest stratum. -/
def lowerSub {k : ℕ} (X : ConfigShape n (k + 1)) : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.inter (configSub X) (Opens.valueSub (configType X) fun v ↦ codim v ≤ k)

/-- The configurations without deepest stratum are configurations. -/
theorem lowerSub_le_configSub {k : ℕ} (X : ConfigShape n (k + 1)) : lowerSub X ≤ configSub X :=
  Local.Sub.inter_le_left _ _

end CobordismSingularities.Structured.Excision
