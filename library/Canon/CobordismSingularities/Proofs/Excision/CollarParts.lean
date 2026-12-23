import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismSingularities.Proofs.Excision.Config

/-!
# The parts of configurations near the top stratum

For a label `x` of the greatest codimension `k + 1`, a part of a configuration is a collar part
at `x` when its stratum of codimension `k + 1` has only the label `x` and the others are the
product of the link at `x` with a set of points with frames, the collar factor, which uses only
the radial coordinate of codimension `k + 1` and the body coordinates of that stratum.  For an
empty link this says that the other strata are empty.  The configurations without top stratum
and the configurations all of whose parts are collar parts at one label form subdiagrams, and two
of the latter with different labels meet in the former.

## Main definitions

* `CobordismSingularities.Excision.collarCoords k`, `IsLinkVector`, `productSet x W`.
* `CobordismSingularities.Excision.IsProductPart x σ β`: a part is a collar part at `x`.
* `CobordismSingularities.Excision.lowerSub X`, `collarPartSub X x`: the subdiagrams.
* `CobordismSingularities.Excision.compressedSub X`: avoiding the odd coordinates of the top.

## Main results

* `CobordismSingularities.Excision.collarPartSub_inter_le`: two labels meet in `lowerSub`.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {l : ℕ}

/-- The coordinates of a collar factor: the radial one of codimension `k + 1` and the body
coordinates of the stratum of this codimension. -/
def collarCoords (k : ℕ) : Set ℕ :=
  insert 0 (stratumCoords (k + 1) (k + 1))

/-- The frame of a collar factor uses only its coordinates, and has `n - k` vectors, the last of
which is the radial one. -/
def IsCollarFrame (k : ℕ) (f : Fin n → Ambient n) : Prop :=
  ∀ q : Fin n, (∀ p ∉ collarCoords k, (f q).1 p = 0) ∧ (n - k ≤ q → f q = 0)

/-- The vector `e` at the sum of a point of a collar factor with frame `f` and a point `xE` of
the stratum `j` of the link at `x`: the sum of a vector of the link taken by its framing to the
basis vector `d` and the combination of `f` that its box component prescribes. -/
def IsLinkVector (x : X.Label (Fin.last k).succ) (j : Fin (k + 1)) (xE : HigherBord.TotalInf n 0)
    (f : Fin n → Ambient n) (d : Fin (n - (j : ℕ))) (e : Ambient n) : Prop :=
  ∃ zE ∈ X.link (Fin.last k) x j, zE.1.1 = xE ∧
    zE.2.snd = EuclideanSpace.single d (1 : ℝ) ∧
    ∃ (b : ℝ) (w : EuclideanSpace ℝ (Fin (n - (k + 1)))),
      zE.1.2.2 = linkDirection n k b w ∧
      e = (linkEmb (k + 1) k zE.1.2.1, (0 : Fin n → ℝ)) +
        ((if h : n - (k + 1) < n then b • f ⟨n - (k + 1), h⟩ else 0) +
          ∑ q, w q • f (q.castLE (Nat.sub_le _ _)))

/-- The folded points with values of the product of a set `W` of points with frames with the link
at `x`. -/
def productSet (x : X.Label (Fin.last k).succ)
    (W : Set (Point n l × (Fin n → Ambient n))) : Set (Point n l × ConfigValue X) :=
  {z | ∃ w ∈ W, ∃ j : Fin (k + 1), ∃ zE ∈ X.link (Fin.last k) x j,
    z.1 = ((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2) ∧
    z.2.1.ofTopology = ⟨j.castSucc, zE.2.proj.ofTopology⟩ ∧
    ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
        IsLinkVector x j zE.1.1 w.2 ⟨d, hd⟩ (z.2.2 d)
      else z.2.2 d = 0}

/-- A point of a product lies over the times and parameter of its factor, and its codimension is
at most `k`. -/
theorem codim_le_of_mem_productSet {x : X.Label (Fin.last k).succ}
    {W : Set (Point n l × (Fin n → Ambient n))} {z : Point n l × ConfigValue X}
    (h : z ∈ productSet x W) : codim z.2 ≤ k := by
  obtain ⟨w, -, j, zE, -, -, hj, -⟩ := h
  rw [codim, hj]
  exact Nat.lt_succ_iff.1 j.isLt

/-- A part is a collar part at `x`: the label of its top stratum is `x` and its other strata are
the product of the link at `x` and a collar factor. -/
def IsProductPart {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m) : Prop :=
  (∀ z ∈ strata σ β, k < codim z.2 → z.2.1.ofTopology = ⟨(Fin.last k).succ, x⟩) ∧
    ∃ W : Set (Point n a.len × (Fin n → Ambient n)),
      (∀ w ∈ W, (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2) ∧
      ∀ z, codim z.2 ≤ k → (z ∈ strata σ β ↔ z ∈ productSet x W)

variable {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}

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

/-- Unions of collar parts pulled back along maps of parameters and cut to smaller boxes are
collar parts. -/
theorem IsProductPart.of_pullback {x : X.Label (Fin.last k).succ}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : ∀ β, IsProductPart x σ β)
    (τ : StructuredFamily (fieldStructure (configType X)) m' K' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (S : Fin m' → Finset (Fin m))
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalue : ∀ (p : τ.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value τ p = value σ ⟨(p.1.1, c p.1.2), h⟩) (γ : Fin m') : IsProductPart x τ γ := by
  choose hlabel W hW hprod using hσ
  refine ⟨fun z hz hk ↦ ?_, {w | timeParam w.1 ∈ τ.family.intervals.box ∧
    ∃ β ∈ S γ, ((w.1.1, c w.1.2), w.2) ∈ W β}, fun w ⟨_, β, _, hw⟩ ↦ hW β _ hw, fun z hz ↦ ?_⟩
  · obtain ⟨-, β, -, h⟩ := (mem_strata_pullback_iff hpart hvalue γ z).1 hz
    exact hlabel β _ h hk
  · rw [mem_strata_pullback_iff hpart hvalue]
    constructor
    · rintro ⟨hb, β, hβ, h⟩
      obtain ⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩ := (hprod β _ hz).1 h
      simp only [Prod.ext_iff] at h₁
      refine ⟨((w.1.1, z.1.2), w.2), ⟨?_, β, hβ, ?_⟩, j, zE, hE,
        Prod.ext (Prod.ext h₁.1.1 h₁.1.2) rfl, h₂, h₃⟩
      · show (w.1.1.2, z.1.2) ∈ τ.family.intervals.box
        rw [← h₁.1.2]
        exact hb
      · rw [show ((w.1.1, c z.1.2), w.2) = w from Prod.ext (Prod.ext rfl h₁.2) rfl]
        exact hw
    · rintro ⟨w, ⟨hb, β, hβ, hw⟩, j, zE, hE, h₁, h₂, h₃⟩
      refine ⟨?_, β, hβ, (hprod β _ hz).2 ⟨((w.1.1, c w.1.2), w.2), hw, j, zE, hE, ?_, h₂, h₃⟩⟩
      · rw [h₁]
        exact hb
      · rw [h₁]

/-- Collar parts are kept by the maps of the diagram of bordisms with fields. -/
theorem IsProductPart.reindex {x : X.Label (Fin.last k).succ}
    {σ : StructuredFamily (fieldStructure (configType X)) m K b} (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (f : a ⟶ b)
    (hσ : ∀ β, IsProductPart x σ β) (γ : Fin m') : IsProductPart x (σ.reindex φ g f) γ :=
  IsProductPart.of_pullback hσ (σ.reindex φ g f) (Canon.TopologicalSimplex.map f)
    (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ)
    (fun (_ : Fin m') (_ : Point n a.len) ↦ ⟨fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hφ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hφ).2, hp⟩⟩)
    (fun _ _ ↦ rfl) γ

variable (X)

/-- The configurations without top stratum. -/
def lowerSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.inter (configSub X) (Opens.valueSub (configType X) fun v ↦ codim v ≤ k)

/-- The configurations all of whose parts are collar parts at `x`. -/
def collarPartSub (x : X.Label (Fin.last k).succ) : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.inter (configSub X) (Local.Sub.ofMem
    (fun {_ _} σ ↦ ∀ β, IsProductPart x
      (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) β)
    (fun _ σ hσ ↦ IsProductPart.reindex (σ := σ) _ _ _ hσ)
    fun {_ _} f {L} σ hσ ↦ (fieldBord_map_apply f (L := L) σ).symm ▸
      IsProductPart.reindex (σ := σ) _ _ _ hσ)

/-- Collar parts at two labels have no top stratum. -/
theorem collarPartSub_inter_le (x y : X.Label (Fin.last k).succ) (h : x ≠ y) :
    Local.Sub.inter (collarPartSub X x) (collarPartSub X y) ≤ lowerSub X := by
  rintro d L σ ⟨⟨hσ, hx⟩, -, hy⟩
  refine ⟨hσ, fun p ↦ ?_⟩
  let σ' : StructuredFamily (fieldStructure (configType X)) _ _ _ := σ
  by_contra hk
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hmem : ((((foldedCoord p.1.1.1 (value σ' p)), p.1.1.2), p.1.2), value σ' p) ∈
      strata σ' β := ⟨p.1, hβ, rfl⟩
  have e := ((hx β).1 _ hmem (not_le.1 hk)).symm.trans ((hy β).1 _ hmem (not_le.1 hk))
  exact h (eq_of_heq (Sigma.mk.inj_iff.1 e).2)

/-- The body coordinates of the stratum of codimension `k + 1` which are not those of even
index among them: the doubling of these coordinates misses them. -/
def oddCollarCoords (k : ℕ) : Set ℕ :=
  {p | p ∈ stratumCoords (k + 1) (k + 1) ∧ ¬ 2 ^ (k + 2) ∣ p - (k + 1) + 1}

variable {X} in
/-- The values and coordinates of a family avoid the odd coordinates of the top stratum. -/
def IsCompressed {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) : Prop :=
  ∀ p : σ.family.total, ∀ q ∈ oddCollarCoords k,
    coordPart n p.1.1.1 q = 0 ∧ ∀ d, ((value σ p).2 d).1 q = 0

/-- The families which avoid the odd coordinates of the top stratum. -/
def compressedSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsCompressed (σ : StructuredFamily (fieldStructure (configType X)) _ _ _))
    (fun _ σ h p ↦
      h (Opens.basePoint (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) _ _ _ p))
    fun {_ _} f {L} σ h ↦ (fieldBord_map_apply f (L := L) σ).symm ▸ fun p ↦
      h (Opens.basePoint (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) _ _ _ p)

end CobordismSingularities.Excision
