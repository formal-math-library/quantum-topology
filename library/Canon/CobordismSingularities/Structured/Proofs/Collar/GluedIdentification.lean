import Canon.CobordismSingularities.Reduction.Proofs.Move
import Canon.CobordismSingularities.Reduction.Proofs.ShiftPath
import Canon.CobordismSingularities.Structured.Proofs.Collar.FamilyOn
import Canon.CobordismSingularities.Structured.Proofs.Collar.Identification
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigPush
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Identifications on sets of parameters

An identification over a family of classes can be given on a set of parameters: it satisfies the
conditions of one at the moved points over those parameters.  Such identifications pull back along
maps of parameters carrying members to members, and those on finitely many closed sets which agree
at the moved points over the common parameters make one on the union, given that the walls are
regular there.

## Main definitions

* `CobordismSingularities.Collar.HasMembersAt σ σ' c Q`: the members of `σ` over `Q` are those of
  `σ'` at the images.
* `CobordismSingularities.Collar.identifiedWalls σ ω Q j`: the walls over `Q`.
* `CobordismSingularities.Collar.IsIdentificationOn σ ω Q`: `ω` is an identification on `Q`.

## Main results

* `CobordismSingularities.Collar.isIdentificationOn_univ_iff`: the identifications.
* `CobordismSingularities.Collar.IsIdentificationOn.of_comap`: pullbacks.
* `CobordismSingularities.Collar.IsIdentificationOn.of_closedCover`: gluing.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls IsWalls
  IsTranslated IsRegularWalls rotWalls boxComb compWalls)
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory} {X : ConfigShape n (k + 1)}
  (σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
  (σ' : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K' b)
  (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n)

/-- Over the parameters of `Q` the family `σ` has the members of `σ'` at their images: the same
box, the same parts and the same values.

* (`box`) the boxes;
* (`part`) the parts;
* (`value`) the values. -/
structure HasMembersAt (c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (Q : Set (Canon.TopologicalSimplex a.len)) : Prop where
  box : ∀ q, q.2 ∈ Q → (q ∈ σ.family.intervals.box ↔ (q.1, c q.2) ∈ σ'.family.intervals.box)
  part : ∀ β p, p.2 ∈ Q → (p ∈ σ.family.part β ↔ (p.1, c p.2) ∈ σ'.family.part β)
  value : ∀ (p : σ.family.total) (h : (p.1.1, c p.1.2) ∈ σ'.family.total), p.1.2 ∈ Q →
    value σ p = value σ' ⟨(p.1.1, c p.1.2), h⟩

/-- The walls of the moved points over the parameters of `Q`, as graphs over points, frames and
link vectors. -/
def identifiedWalls (Q : Set (Canon.TopologicalSimplex a.len)) (j : ℕ) :
    Set (((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ))) :=
  {w | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
    z.1.2 ∈ Q ∧ z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j}

/-- `ω` is an identification over the parameters of `Q`: the conditions of an identification hold
at the moved points over them, and there the offsets form families of compact manifolds on
`Q`. -/
structure IsIdentificationOn (Q : Set (Canon.TopologicalSimplex a.len)) : Prop where
  smul : ∀ β c, ∀ z ∈ movedLift σ β c, z.1.2 ∈ Q →
    ∀ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      ω z.1 (g • z.2.2) = rotWalls g (ω z.1 z.2.2)
  walls : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, z.1.2 ∈ Q → IsWalls (Fin.last k) z.2
  support : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, z.1.2 ∈ Q → ∀ (j : ℕ), ∀ w ∈ z.2.walls j,
    ∀ p ∉ stratumCoords (k + 1) j, w.2.1 p = 0 ∧ w.2.2 p = 0
  nonneg : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, z.1.2 ∈ Q → ∀ (j : ℕ), ∀ w ∈ z.2.walls j,
    ∀ q < k + 1 - j, 0 ≤ w.2.1 q
  corner : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, z.1.2 ∈ Q → ∀ (i : Fin k) (j : ℕ), j ≤ (i : ℕ) →
    ∀ w ∈ z.2.walls j, w.1.1 (radialCoord k i) = 0 ↔ w.2.1 (radialCoord (k + 1) i) = 0
  radial : ∀ β, ∀ z ∈ identifiedReps σ ω β (k + 1), z.1.2 ∈ Q →
    ∀ (j : ℕ) e pt V (b : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ k → b d = 0) →
      ((e, (0, b)), (pt, V)) ∈ z.2.walls j → V = 0
  const : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
    ∀ β, ∀ z ∈ movedLift σ β (k + 1), z.1.2 ∈ Q → timeParam z.1 ∈ O →
      ∀ r : ℝ, 0 ≤ r → r < c →
        ω ((Pi.single 0 r + z.1.1.1, z.1.1.2), z.1.2) z.2.2 = ω z.1 z.2.2
  regular : ∀ j : ℕ, IsRegularWalls (identifiedWalls σ ω Q j)
  translated : ∀ i : Fin ((Fin.last k : Fin (k + 1)) : ℕ), ∀ q₀ ∈ σ.family.intervals.box,
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ β c', ∀ z ∈ identifiedReps σ ω β c',
      z.1.2 ∈ Q → timeParam z.1 ∈ O → IsTranslated (Fin.last k) i c z.2
  nested : ∀ β c, ∀ z ∈ identifiedReps σ ω β c, z.1.2 ∈ Q → ∀ (i : Fin k) e r,
    (e, r) ∈ X.link (Fin.last k) z.2.frame i.succ → ∀ (j : ℕ), ∀ w ∈ compWalls z.2.walls e r j,
      ∀ p ∉ range (linkCoord (k + 1) i), w.2.1 p = 0 ∧ w.2.2 p = 0
  family : ∀ β (j : Fin (k + 1)), ∃ r : ℕ,
    (∀ z ∈ identifiedReps σ ω β k, z.1.2 ∈ Q → ∀ w ∈ z.2.walls j, ∀ p, r ≤ p →
      w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) ∧
    IsFamilyOverOn (n - k) (k - j) (classDouble σ β k) (offsetPairs σ ω β j r) Q ∧
    ∀ x ∈ offsetPairs σ ω β j r, x.1.2 ∈ Q → ∀ v : Excision.ConfigValue (pointShape n k),
      ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
        Excision.codim v = k → ∀ e U V,
          ((e, U), (linkEmb (k + 1) k (extendZero r x.2), V)) ∈
              ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
            (boxComb (k + 1) v.2 U.2, fun q : Fin r ↦ linkBack k V q) ∈
              overTangent (offsetPairs σ ω β j r) x

/-- On all parameters these are the identifications. -/
theorem isIdentificationOn_univ_iff :
    IsIdentificationOn σ ω univ ↔ IsIdentification σ ω := by
  have hwalls : ∀ j : ℕ, identifiedWalls σ ω univ j = {w | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
      z.1 = w.1.1.1 ∧ z.2.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ z.2.walls j} := fun j ↦ by
    ext w
    simp [identifiedWalls]
  constructor
  · intro h
    refine ⟨fun β c z hz ↦ h.smul β c z hz trivial, fun β c z hz ↦ h.walls β c z hz trivial,
      fun β c z hz ↦ h.support β c z hz trivial, fun β c z hz ↦ h.nonneg β c z hz trivial,
      fun β c z hz ↦ h.corner β c z hz trivial, fun β z hz ↦ h.radial β z hz trivial,
      fun q hq ↦ ?_, fun j ↦ hwalls j ▸ h.regular j, fun i q hq ↦ ?_,
      fun β c z hz ↦ h.nested β c z hz trivial, fun β j ↦ ?_⟩
    · obtain ⟨O, hO, hq', c, hc, hcon⟩ := h.const q hq
      exact ⟨O, hO, hq', c, hc, fun β z hz ↦ hcon β z hz trivial⟩
    · obtain ⟨O, hO, hq', c, hc, htr⟩ := h.translated i q hq
      exact ⟨O, hO, hq', c, hc, fun β c' z hz ↦ htr β c' z hz trivial⟩
    · obtain ⟨r, hr, hfam, htan⟩ := h.family β j
      exact ⟨r, fun z hz ↦ hr z hz trivial, isFamilyOverOn_univ_iff.1 hfam,
        fun x hx ↦ htan x hx trivial⟩
  · intro h
    refine ⟨fun β c z hz _ ↦ h.smul β c z hz, fun β c z hz _ ↦ h.walls β c z hz,
      fun β c z hz _ ↦ h.support β c z hz, fun β c z hz _ ↦ h.nonneg β c z hz,
      fun β c z hz _ ↦ h.corner β c z hz, fun β z hz _ ↦ h.radial β z hz,
      fun q hq ↦ ?_, fun j ↦ (hwalls j).symm ▸ h.regular j, fun i q hq ↦ ?_,
      fun β c z hz _ ↦ h.nested β c z hz, fun β j ↦ ?_⟩
    · obtain ⟨O, hO, hq', c, hc, hcon⟩ := h.const q hq
      exact ⟨O, hO, hq', c, hc, fun β z hz _ ↦ hcon β z hz⟩
    · obtain ⟨O, hO, hq', c, hc, htr⟩ := h.translated i q hq
      exact ⟨O, hO, hq', c, hc, fun β c' z hz _ ↦ htr β c' z hz⟩
    · obtain ⟨r, hr, hfam, htan⟩ := h.family β j
      exact ⟨r, fun z hz _ ↦ hr z hz, isFamilyOverOn_univ_iff.2 hfam, fun x hx _ ↦ htan x hx⟩

variable {σ σ' ω}

/-! ### Pullbacks -/

section Comap

variable {c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)}
  {Q : Set (Canon.TopologicalSimplex a.len)} (hσ : HasMembersAt σ σ' c Q)
  {ω' : Point n b.len → X.Frame (Fin.last k).succ → Walls n}
include hσ

/-- The lifts over `Q` are those at the images. -/
theorem HasMembersAt.mem_liftStrata (β : Fin m)
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z.1.2 ∈ Q) :
    z ∈ liftStrata σ β ↔ ((z.1.1, c z.1.2), z.2) ∈ liftStrata σ' β := by
  obtain ⟨⟨⟨x, t⟩, s⟩, v, u⟩ := z
  constructor
  · rintro ⟨p, hp, hv, he⟩
    obtain rfl : s = p.2 := congrArg Prod.snd he
    have hp' := (hσ.part β p hz).1 hp
    refine ⟨_, hp', ?_, Prod.ext (congrArg Prod.fst he :) rfl⟩
    rw [← hσ.value ⟨p, σ.family.mem_total_of_mem_part hp⟩ (σ'.family.mem_total_of_mem_part hp') hz]
    exact hv
  · rintro ⟨⟨y, s'⟩, hp, hv, he⟩
    obtain rfl : c s = s' := congrArg Prod.snd he
    have hp' : ((y, s) : Point n a.len) ∈ σ.family.part β := (hσ.part β (y, s) hz).2 hp
    refine ⟨_, hp', ?_, Prod.ext (congrArg Prod.fst he :) rfl⟩
    rw [hσ.value ⟨_, σ.family.mem_total_of_mem_part hp'⟩ (σ'.family.mem_total_of_mem_part hp) hz]
    exact hv

/-- The moved lifts over `Q` are those at the images. -/
theorem HasMembersAt.mem_movedLift (β : Fin m) (d : ℕ)
    {z : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)} (hz : z.1.2 ∈ Q) :
    z ∈ movedLift σ β d ↔ ((z.1.1, c z.1.2), z.2) ∈ movedLift σ' β d := by
  constructor
  · rintro ⟨zS, hzS, hd, h₁, h₂⟩
    have hs : z.1.2 = zS.1.2 := (congrArg Prod.snd h₁ :)
    refine ⟨_, (hσ.mem_liftStrata β (hs ▸ hz)).1 hzS, hd, Prod.ext (congrArg Prod.fst h₁ :) ?_, h₂⟩
    exact congrArg c hs
  · rintro ⟨zS, hzS, hd, h₁, h₂⟩
    have hs : c z.1.2 = zS.1.2 := (congrArg Prod.snd h₁ :)
    refine ⟨((zS.1.1, z.1.2), zS.2), (hσ.mem_liftStrata β hz).2 ?_, hd,
      Prod.ext (congrArg Prod.fst h₁ :) rfl, h₂⟩
    rwa [show ((zS.1.1, c z.1.2) : Point n b.len) = zS.1 from Prod.ext rfl hs]

/-- The doubles over `Q` are those at the images. -/
theorem HasMembersAt.mem_classDouble (β : Fin m) (j : ℕ) {x : Point n a.len} (hx : x.2 ∈ Q) :
    x ∈ classDouble σ β j ↔ (x.1, c x.2) ∈ classDouble σ' β j :=
  hσ.part β (placePoint j x) hx

variable (hω : ∀ z : Point n a.len, z.2 ∈ Q → ω z = ω' (z.1, c z.2))
include hω

/-- The identified moved points over `Q` are those at the images. -/
theorem HasMembersAt.mem_identifiedReps (β : Fin m) (d : ℕ)
    {z : Point n a.len × StratumRep X (Fin.last k).succ} (hz : z.1.2 ∈ Q) :
    z ∈ identifiedReps σ ω β d ↔ ((z.1.1, c z.1.2), z.2) ∈ identifiedReps σ' ω' β d := by
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    exact ⟨_, (hσ.mem_movedLift β d hz).1 hz₀,
      Prod.ext rfl (by simp only [hω z₀.1 hz])⟩
  · rintro ⟨⟨y, v⟩, hz₀, he⟩
    obtain rfl : y = (z.1.1, c z.1.2) := congrArg Prod.fst he
    refine ⟨(z.1, v), (hσ.mem_movedLift β d hz).2 hz₀, Prod.ext rfl ?_⟩
    show (⟨v.2, v.1, ω z.1 v.2⟩ : StratumRep X _) = z.2
    rw [hω z.1 hz]
    exact (congrArg Prod.snd he :)

/-- The offsets over `Q` are those at the images. -/
theorem HasMembersAt.mem_offsetPairs (β : Fin m) (j r : ℕ)
    {x : Point n a.len × (Fin r → ℝ)} (hx : x.1.2 ∈ Q) :
    x ∈ offsetPairs σ ω β j r ↔ ((x.1.1, c x.1.2), x.2) ∈ offsetPairs σ' ω' β j r := by
  refine and_congr (hσ.mem_classDouble β k hx) ⟨?_, ?_⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    have hs : z.1.2 = x.1.2 := (congrArg Prod.snd h₁ :)
    exact ⟨_, (hσ.mem_identifiedReps hω β k (hs.symm ▸ hx)).1 hz,
      Prod.ext (congrArg Prod.fst h₁ :) (congrArg c hs), h₂⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    refine ⟨(((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2), z.2),
      (hσ.mem_identifiedReps hω β k hx).2 ?_, rfl, h₂⟩
    rwa [← (h₁ : z.1 = ((collarMove k (fold 1 x.1.1.1), x.1.1.2), c x.1.2))]

/-- **Pullbacks.** Walls which over `Q` are those of an identification at the images make an
identification on `Q`. -/
theorem IsIdentificationOn.of_comap {S : Set (Canon.TopologicalSimplex b.len)}
    (h : IsIdentificationOn σ' ω' S) (hc : MapsTo c Q S) (hQ : IsClosed Q) :
    IsIdentificationOn σ ω Q := by
  have hcp : Continuous fun q : (Fin n → ℝ) × Canon.TopologicalSimplex a.len ↦
      ((q.1, c q.2) : (Fin n → ℝ) × Canon.TopologicalSimplex b.len) := by fun_prop
  have hreps : ∀ {β d} {z : Point n a.len × StratumRep X (Fin.last k).succ},
      z ∈ identifiedReps σ ω β d → z.1.2 ∈ Q →
        ((z.1.1, c z.1.2), z.2) ∈ identifiedReps σ' ω' β d ∧ c z.1.2 ∈ S :=
    fun hz hzQ ↦ ⟨(hσ.mem_identifiedReps hω _ _ hzQ).1 hz, hc hzQ⟩
  refine ⟨fun β d z hz hzQ g ↦ ?_, fun β d z hz hzQ ↦ ?_, fun β d z hz hzQ ↦ ?_,
    fun β d z hz hzQ ↦ ?_, fun β d z hz hzQ ↦ ?_, fun β z hz hzQ ↦ ?_, fun q₀ hq₀ ↦ ?_,
    fun j ↦ ?_, fun i q₀ hq₀ ↦ ?_, fun β d z hz hzQ ↦ h.nested β d _ (hreps hz hzQ).1 (hc hzQ),
    fun β j ↦ ?_⟩
  · simp only [hω z.1 hzQ]
    exact h.smul β d _ ((hσ.mem_movedLift β d hzQ).1 hz) (hc hzQ) g
  · exact h.walls β d _ (hreps hz hzQ).1 (hc hzQ)
  · exact h.support β d _ (hreps hz hzQ).1 (hc hzQ)
  · exact h.nonneg β d _ (hreps hz hzQ).1 (hc hzQ)
  · exact h.corner β d _ (hreps hz hzQ).1 (hc hzQ)
  · exact h.radial β _ (hreps hz hzQ).1 (hc hzQ)
  · by_cases hq : q₀.2 ∈ Q
    · obtain ⟨O, hO, hmem, ε, hε, hcon⟩ := h.const _ ((hσ.box q₀ hq).1 hq₀)
      refine ⟨_, hO.preimage hcp, hmem, ε, hε, fun β z hz hzQ hzO r hr hrε ↦ ?_⟩
      exact (congrFun (hω (((Pi.single 0 r : ℕ → ℝ) + z.1.1.1, z.1.1.2), z.1.2) hzQ) _).trans
        ((hcon β _ ((hσ.mem_movedLift β (k + 1) hzQ).1 hz) (hc hzQ) hzO r hr hrε).trans
          (congrFun (hω z.1 hzQ) _).symm)
    · exact ⟨_, hQ.isOpen_compl.preimage continuous_snd, hq, 1, one_pos,
        fun β z _ hzQ hzO ↦ absurd hzQ hzO⟩
  · refine (h.regular j).comap
      (φ := fun x : Point n a.len ↦ ((x.1, c x.2) : Point n b.len)) (by fun_prop)
      fun w ⟨β, d, z, hz, hzQ, h₁, h₂, h₃⟩ ↦ ⟨β, d, _, (hreps hz hzQ).1, (hc hzQ), ?_, h₂, h₃⟩
    show ((z.1.1, c z.1.2) : Point n b.len) = (w.1.1.1.1, c w.1.1.1.2)
    rw [h₁]
  · by_cases hq : q₀.2 ∈ Q
    · obtain ⟨O, hO, hmem, ε, hε, htr⟩ := h.translated i _ ((hσ.box q₀ hq).1 hq₀)
      exact ⟨_, hO.preimage hcp, hmem, ε, hε,
        fun β d z hz hzQ hzO ↦ htr β d _ (hreps hz hzQ).1 (hc hzQ) hzO⟩
    · exact ⟨_, hQ.isOpen_compl.preimage continuous_snd, hq, 1, one_pos,
        fun β d z _ hzQ hzO ↦ absurd hzQ hzO⟩
  · obtain ⟨r, hr, hfam, htan⟩ := h.family β j
    have hpairs := fun (x : Point n a.len × (Fin r → ℝ)) (hx : x.1.2 ∈ Q) ↦
      hσ.mem_offsetPairs hω β j r hx
    refine ⟨r, fun z hz hzQ ↦ hr _ (hreps hz hzQ).1 (hc hzQ),
      hfam.of_comap c hc (fun w hw ↦ hσ.mem_classDouble β k hw) hpairs hQ,
      fun x hx hxQ v u hv hcod e U V hmem ↦ ?_⟩
    rw [hω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) hxQ] at hmem
    rw [overTangent_eq_of_fibre (R := offsetPairs σ ω β j r) (x := x)
      (R' := offsetPairs σ' ω' β j r) (s := c x.1.2)
      (Set.ext fun y ↦ hpairs ((y.1, x.1.2), y.2) hxQ)]
    exact htan _ ((hpairs x hxQ).1 hx) (hc hxQ) v u ((hσ.mem_liftStrata β hxQ).1 hv) hcod e U V hmem

end Comap

/-! ### Gluing -/

/-- Identifications which agree at the moved points over a set have the same identified points
there. -/
theorem mem_identifiedReps_congr {ω' : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
    {Q : Set (Canon.TopologicalSimplex a.len)}
    (hω : ∀ β d, ∀ z ∈ movedLift σ β d, z.1.2 ∈ Q → ω z.1 z.2.2 = ω' z.1 z.2.2) {β : Fin m}
    {d : ℕ} {z : Point n a.len × StratumRep X (Fin.last k).succ} (hz : z.1.2 ∈ Q) :
    z ∈ identifiedReps σ ω β d ↔ z ∈ identifiedReps σ ω' β d := by
  constructor <;>
  · rintro ⟨z₀, hz₀, rfl⟩
    exact ⟨z₀, hz₀, Prod.ext rfl (by simp only [hω β d z₀ hz₀ hz])⟩

/-- Sequences vanishing from `r` on in a larger range are padded. -/
theorem exists_pad_eq {r r' : ℕ} (hle : r ≤ r') {v : Fin r' → ℝ}
    (hv : ∀ p, r ≤ p → extendZero r' v p = 0) :
    ∃ u, Reduction.pad r r' u = v ∧ extendZero r u = extendZero r' v := by
  have e : extendZero r (fun p ↦ extendZero r' v p) = extendZero r' v :=
    Reduction.extendZero_restrict hv
  refine ⟨_, funext fun p ↦ ?_, e⟩
  have h := congrFun ((Reduction.extendZero_pad hle _).trans e) p
  simpa [extendZero] using h

/-- **Gluing.** Identifications on finitely many closed sets of parameters make one on the union:
walls which agree with them at the moved points there and over each parameter are one of them,
when these walls are regular over the union. -/
theorem IsIdentificationOn.of_closedCover {ι : Type*} [Finite ι]
    {C : ι → Set (Canon.TopologicalSimplex a.len)} (hC : ∀ i, IsClosed (C i))
    {ω' : ι → Point n a.len → X.Frame (Fin.last k).succ → Walls n}
    (h : ∀ i, IsIdentificationOn σ (ω' i) (C i))
    (hω : ∀ i β d, ∀ z ∈ movedLift σ β d, z.1.2 ∈ C i → ω z.1 z.2.2 = ω' i z.1 z.2.2)
    (hsel : ∀ s ∈ ⋃ i, C i, ∃ i, s ∈ C i ∧ ∀ y, ω (y, s) = ω' i (y, s))
    (hreg : ∀ j : ℕ, IsRegularWalls (identifiedWalls σ ω (⋃ i, C i) j)) :
    IsIdentificationOn σ ω (⋃ i, C i) := by
  classical
  cases nonempty_fintype ι
  have hreps : ∀ {β d} {z : Point n a.len × StratumRep X (Fin.last k).succ},
      z ∈ identifiedReps σ ω β d → z.1.2 ∈ ⋃ i, C i →
        ∃ i, z.1.2 ∈ C i ∧ z ∈ identifiedReps σ (ω' i) β d := fun hz hzQ ↦
    let ⟨i, hi⟩ := mem_iUnion.1 hzQ
    ⟨i, hi, (mem_identifiedReps_congr (hω i) hi).1 hz⟩
  refine ⟨fun β d z hz hzQ g ↦ ?_, fun β d z hz hzQ ↦ ?_, fun β d z hz hzQ ↦ ?_,
    fun β d z hz hzQ ↦ ?_, fun β d z hz hzQ ↦ ?_, fun β z hz hzQ ↦ ?_, fun q₀ hq₀ ↦ ?_,
    hreg, fun i' q₀ hq₀ ↦ ?_, fun β d z hz hzQ ↦ ?_, fun β j ↦ ?_⟩
  · obtain ⟨i, hi, hy⟩ := hsel _ hzQ
    rw [show ω z.1 = ω' i z.1 from hy z.1.1]
    exact (h i).smul β d z hz hi g
  · obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    exact (h i).walls β d z hz' hi
  · obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    exact (h i).support β d z hz' hi
  · obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    exact (h i).nonneg β d z hz' hi
  · obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    exact (h i).corner β d z hz' hi
  · obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    exact (h i).radial β z hz' hi
  · choose O hO hmem ε hε hcon using fun i ↦ (h i).const q₀ hq₀
    refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option ι ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hε, fun β z hz hzQ hzO r hr hrε ↦ ?_⟩
    obtain ⟨i, hi, hy⟩ := hsel _ hzQ
    rw [show ω z.1 = ω' i z.1 from hy z.1.1, hy (_, z.1.1.2)]
    exact hcon i β z hz hi (mem_iInter.1 hzO i) r hr
      (hrε.trans_le (Finset.inf'_le _ (Finset.mem_univ (some i))))
  · choose O hO hmem ε hε htr using fun i ↦ (h i).translated i' q₀ hq₀
    refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option ι ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hε, fun β d z hz hzQ hzO ↦ ?_⟩
    obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    intro l hl e U pt V hw he u v hu huc
    exact htr i β d z hz' hi (mem_iInter.1 hzO i) l hl e U pt V hw he u v hu
      (huc.trans_le (Finset.inf'_le _ (Finset.mem_univ (some i))))
  · obtain ⟨i, hi, hz'⟩ := hreps hz hzQ
    exact (h i).nested β d z hz' hi
  · choose r₀ hr hfam htan using fun i ↦ (h i).family β j
    let r := Finset.univ.sup r₀
    have hle : ∀ i, r₀ i ≤ r := fun i ↦ Finset.le_sup (Finset.mem_univ i)
    have hsupp : ∀ z ∈ identifiedReps σ ω β k, ∀ i, z.1.2 ∈ C i → ∀ w ∈ z.2.walls j, ∀ p,
        r₀ i ≤ p → w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0 :=
      fun z hz i hi ↦ hr i z ((mem_identifiedReps_congr (hω i) hi).1 hz) hi
    have hpairs : ∀ i (x : Point n a.len × (Fin r → ℝ)), x.1.2 ∈ C i →
        (x ∈ offsetPairs σ ω β j r ↔ ∃ u, Reduction.pad (r₀ i) r u = x.2 ∧
          (x.1, u) ∈ offsetPairs σ (ω' i) β j (r₀ i)) := fun i x hx ↦ by
      constructor
      · rintro ⟨hd, z, hz, h₁, e, hw⟩
        have hzi : z.1.2 ∈ C i := (congrArg Prod.snd h₁ :).symm ▸ hx
        obtain ⟨u, hu, he⟩ := exists_pad_eq (hle i) (v := x.2) fun p hp ↦ by
          have h0 := (hsupp z hz i hzi _ hw p hp).1
          dsimp only at h0
          rw [linkEmb_apply_linkCoord (Nat.le_add_right k 1)] at h0
          simp only [fold] at h0
          split_ifs at h0
          exacts [abs_eq_zero.1 h0, h0]
        exact ⟨u, hu, hd, z, (mem_identifiedReps_congr (hω i) hzi).1 hz, h₁, e, he ▸ hw⟩
      · rintro ⟨u, hu, hd, z, hz, h₁, e, hw⟩
        have hzi : z.1.2 ∈ C i := (congrArg Prod.snd h₁ :).symm ▸ hx
        refine ⟨hd, z, (mem_identifiedReps_congr (hω i) hzi).2 hz, h₁, e, ?_⟩
        rwa [← hu, Reduction.extendZero_pad (hle i)]
    have hback : ∀ i u, Reduction.pad r (r₀ i) (Reduction.pad (r₀ i) r u) = u := fun i u ↦
      funext fun p ↦ by simp [Reduction.pad, p.2, p.2.trans_le (hle i)]
    refine ⟨r, fun z hz hzQ w hw p hp ↦ ?_, IsFamilyOverOn.of_closedCover hC fun i ↦
      (hfam i).of_leftInverse (hC i) (Reduction.pad (r₀ i) r) (Reduction.pad r (r₀ i)) (hback i)
        (hpairs i), fun x hx hxQ v u hv hcod e U V hmem ↦ ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hzQ
      exact hsupp z hz i hi w hw p ((hle i).trans hp)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxQ
    obtain ⟨x₂, hx₂, hmem₂⟩ := (hpairs i x hi).1 hx
    have hmoved : ((((collarMove k x.1.1.1, x.1.1.2), x.1.2) : Point n a.len),
        (moveFrame k v.2, u)) ∈ movedLift σ β k := ⟨_, hv, hcod, rfl, rfl⟩
    rw [hω i β k _ hmoved hi] at hmem
    rw [← hx₂, Reduction.extendZero_pad (hle i)] at hmem
    have ht := htan i (x.1, x₂) hmem₂ hi v u hv hcod e U V hmem
    have hV : ∀ p, r₀ i ≤ p → linkBack k V p = 0 := fun p hp ↦ by
      exact (hr i ((((collarMove k x.1.1.1, x.1.1.2), x.1.2) : Point n a.len),
        ⟨u, moveFrame k v.2, ω' i ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u⟩)
          ⟨_, hmoved, rfl⟩ hi _ hmem p hp).2
    have hpad : (fun q : Fin r ↦ linkBack k V q) =
        Reduction.pad (r₀ i) r fun q : Fin (r₀ i) ↦ linkBack k V q := funext fun p ↦ by
      by_cases hp : (p : ℕ) < r₀ i
      · simp [Reduction.pad, hp]
      · simp [Reduction.pad, hp, hV p (not_lt.1 hp)]
    rw [hpad, show x = (x.1, Reduction.pad (r₀ i) r x₂) from Prod.ext rfl hx₂.symm]
    exact mem_overTangent_of_leftInverse _ _ (hback i) (hpairs i) (x := (x.1, x₂)) hi ht

end CobordismSingularities.Collar
