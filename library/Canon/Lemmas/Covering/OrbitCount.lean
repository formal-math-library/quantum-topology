import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group

/-!
# Counting orbits with weights

For a finite group `G` acting on a type `H`, the sum over the orbits of the reciprocals of the
stabiliser orders equals `#H / #G`.  The sum is a `finsum`, and the identity also holds when
`H` is infinite, both sides being `0` then.  For a finite `H` the same holds with an invariant
weight in the numerators, and for any set `Q` presented as the orbit space.  The special case of
`G` acting by conjugation on the homomorphisms from a monoid into `G` is spelled out, the
stabiliser of a homomorphism being the centraliser of its range.
-/

open Function

namespace MulAction

variable (G : Type*) (H : Type*) [Group G] [MulAction G H]

/-- For a finite group, there are finitely many orbits exactly when the set acted on is
finite. -/
theorem finite_orbitRel_quotient_iff [Finite G] :
    Finite (orbitRel.Quotient G H) ↔ Finite H := by
  constructor
  · intro h
    have : ∀ ω : orbitRel.Quotient G H, Finite ω.orbit := fun ω => by
      induction ω using Quotient.inductionOn' with
      | h x =>
        rw [orbitRel.Quotient.orbit_mk]
        exact Set.finite_range _
    exact (selfEquivSigmaOrbits' G H).finite_iff.mpr inferInstance
  · intro h
    exact Quotient.finite _

/-- The weighted class formula: for a finite group `G` acting on `H` and any choice `φ` of a
point in each orbit, the sum of `1 / #stabilizer (φ ω)` over the orbits `ω` is `#H / #G`.
No finiteness of `H` is needed: if `H` is infinite both sides are `0`. -/
theorem finsum_orbit_inv_card_stabilizer (K : Type*) [Field K] [CharZero K] [Finite G]
    (φ : orbitRel.Quotient G H → H) (hφ : LeftInverse Quotient.mk'' φ) :
    ∑ᶠ ω : orbitRel.Quotient G H, (1 : K) / (Nat.card (stabilizer G (φ ω)) : K) =
      (Nat.card H : K) / (Nat.card G : K) := by
  classical
  have hpos' : ∀ b : H, Nat.card (stabilizer G b) ≠ 0 := fun b =>
    (Nat.card_pos (α := stabilizer G b)).ne'
  have hpos : ∀ b : H, (Nat.card (stabilizer G b) : K) ≠ 0 := fun b => by
    exact_mod_cast hpos' b
  by_cases hH : Finite H
  · have := Fintype.ofFinite H
    have := Fintype.ofFinite G
    have := Fintype.ofFinite (orbitRel.Quotient G H)
    rw [finsum_eq_sum_of_fintype]
    have hG : (Nat.card G : K) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    rw [eq_div_iff hG, Finset.sum_mul]
    have key := card_eq_sum_card_group_div_card_stabilizer' G H hφ
    rw [Nat.card_eq_fintype_card (α := H), key]
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hdvd : Nat.card (stabilizer G (φ ω)) ∣ Nat.card G :=
      Subgroup.card_subgroup_dvd_card (stabilizer G (φ ω))
    simp only [← Nat.card_eq_fintype_card]
    rw [Nat.cast_div hdvd (hpos (φ ω))]
    field_simp
  · have hQ : ¬ Finite (orbitRel.Quotient G H) := fun h =>
      hH ((finite_orbitRel_quotient_iff G H).mp h)
    rw [not_finite_iff_infinite] at hH hQ
    rw [Nat.card_eq_zero_of_infinite (α := H), finsum_of_infinite_support]
    · simp
    · have : (Function.support fun ω : orbitRel.Quotient G H =>
          (1 : K) / (Nat.card (stabilizer G (φ ω)) : K)) = Set.univ := by
        ext ω
        simpa using hpos' (φ ω)
      rw [this]
      exact Set.infinite_univ

/-- The weighted class formula for a set `s` of orbit representatives: if every point of `H`
has exactly one point of `s` in its orbit, the sum of `1 / #stabilizer r` over `r ∈ s` is
`#H / #G`. -/
theorem finsum_mem_inv_card_stabilizer (K : Type*) [Field K] [CharZero K] [Finite G]
    (s : Set H) (hs : ∀ h : H, ∃! r, r ∈ s ∧ r ∈ orbit G h) :
    ∑ᶠ r ∈ s, (1 : K) / (Nat.card (stabilizer G r) : K) =
      (Nat.card H : K) / (Nat.card G : K) := by
  classical
  -- the representative in `s` of each orbit
  have hex : ∀ ω : orbitRel.Quotient G H,
      ∃ r, r ∈ s ∧ (Quotient.mk'' r : orbitRel.Quotient G H) = ω := by
    intro ω
    induction ω using Quotient.inductionOn' with
    | h x =>
      obtain ⟨r, ⟨hrs, hr⟩, -⟩ := hs x
      exact ⟨r, hrs, Quotient.sound' hr⟩
  choose φ hφs hφ using hex
  rw [← finsum_orbit_inv_card_stabilizer G H K φ hφ,
    ← finsum_mem_univ
      (fun ω : orbitRel.Quotient G H => (1 : K) / (Nat.card (stabilizer G (φ ω)) : K))]
  symm
  refine finsum_mem_eq_of_bijOn φ ⟨fun ω _ => hφs ω, fun ω _ ω' _ h => by rw [← hφ ω, ← hφ ω', h],
    fun r hr => ?_⟩ fun ω _ => rfl
  refine ⟨Quotient.mk'' r, Set.mem_univ _, ?_⟩
  obtain ⟨r', -, huniq⟩ := hs r
  have h1 : φ (Quotient.mk'' r) = r' := huniq _ ⟨hφs _, Quotient.exact' (hφ (Quotient.mk'' r))⟩
  have h2 : r = r' := huniq _ ⟨hr, mem_orbit_self r⟩
  rw [h1, h2]

/-- The weighted class formula with an invariant weight: for a finite group `G` acting on a
finite type `H`, a `G`-invariant function `F` on `H` and any choice `φ` of a point in each
orbit, the sum of `F (φ ω) / #stabilizer (φ ω)` over the orbits `ω` is the sum of `F` over `H`
divided by `#G`. -/
theorem finsum_orbit_div_card_stabilizer (K : Type*) [Field K] [CharZero K] [Finite G]
    [Finite H] (F : H → K) (hF : ∀ (g : G) (h : H), F (g • h) = F h)
    (φ : orbitRel.Quotient G H → H) (hφ : LeftInverse Quotient.mk'' φ) :
    ∑ᶠ ω : orbitRel.Quotient G H, F (φ ω) / (Nat.card (stabilizer G (φ ω)) : K) =
      (∑ᶠ h, F h) / (Nat.card G : K) := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (orbitRel.Quotient G H)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hG : (Nat.card G : K) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  rw [eq_div_iff hG, Finset.sum_mul, ← (selfEquivSigmaOrbits' G H).symm.sum_comp,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have horb : ω.orbit = orbit G (φ ω) := orbitRel.Quotient.orbit_eq_orbit_out ω hφ
  have hconst : ∀ h : ω.orbit, F ((selfEquivSigmaOrbits' G H).symm ⟨ω, h⟩) = F (φ ω) := by
    rintro ⟨h, hh⟩
    rw [horb] at hh
    obtain ⟨g, rfl⟩ := hh
    exact hF g (φ ω)
  rw [Finset.sum_congr rfl fun h _ => hconst h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard : Fintype.card ω.orbit * Nat.card (stabilizer G (φ ω)) = Nat.card G := by
    rw [← Nat.card_eq_fintype_card, horb]
    have := Fintype.ofFinite (orbit G (φ ω))
    have := Fintype.ofFinite (stabilizer G (φ ω))
    simp only [Nat.card_eq_fintype_card]
    exact card_orbit_mul_card_stabilizer_eq_card_group G (φ ω)
  have hpos : (Nat.card (stabilizer G (φ ω)) : K) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := stabilizer G (φ ω))).ne'
  rw [← hcard]
  push_cast
  field_simp

/-- Summing over a set presented as an orbit space: let the finite group `G` act on the finite
type `H`, and let `f : H → Q` be a surjection whose fibres are the orbits.  If `n q` is the
order of the stabiliser of the points over `q`, then for every function `W` on `Q` the sum of
`W q / n q` over `Q` is the sum of `W ∘ f` over `H` divided by `#G`. -/
theorem finsum_div_eq_finsum_comp_div_card (K : Type*) [Field K] [CharZero K] [Finite G]
    [Finite H] {Q : Type*} (f : H → Q) (hf : Surjective f)
    (hfiber : ∀ h h' : H, f h = f h' ↔ h ∈ orbit G h') (n : Q → ℕ)
    (hn : ∀ h : H, n (f h) = Nat.card (stabilizer G h)) (W : Q → K) :
    ∑ᶠ q, W q / (n q : K) = (∑ᶠ h, W (f h)) / (Nat.card G : K) := by
  classical
  -- the bijection from the orbit space to `Q`
  let e : orbitRel.Quotient G H → Q :=
    Quotient.lift f fun h h' (hh : h ∈ orbit G h') => (hfiber h h').mpr hh
  have he : Bijective e := by
    constructor
    · intro ω ω'
      induction ω using Quotient.inductionOn' with
      | h x =>
        induction ω' using Quotient.inductionOn' with
        | h y => exact fun hxy => Quotient.sound' ((hfiber x y).mp hxy)
    · intro q
      obtain ⟨h, rfl⟩ := hf q
      exact ⟨Quotient.mk'' h, rfl⟩
  have hφ : LeftInverse (Quotient.mk'' : H → orbitRel.Quotient G H) Quotient.out :=
    Quotient.out_eq'
  have heφ : ∀ ω : orbitRel.Quotient G H, e ω = f ω.out := fun ω => by
    conv_lhs => rw [← Quotient.out_eq' ω]
    rfl
  rw [← finsum_orbit_div_card_stabilizer G H K (fun h => W (f h))
    (fun g h => by rw [(hfiber (g • h) h).mpr (mem_orbit h g)]) Quotient.out hφ]
  symm
  refine finsum_eq_of_bijective e he fun ω => ?_
  rw [heφ, hn]

end MulAction

namespace MonoidHom

variable (P : Type*) (G : Type*) [Monoid P] [Group G]

/-- The action of a group `G` by conjugation on the homomorphisms from a monoid into `G`:
`(g • β) x = g * β x * g⁻¹`.  A definition, not an instance. -/
@[reducible]
def conjMulAction : MulAction G (P →* G) where
  smul g β := (MulAut.conj g).toMonoidHom.comp β
  one_smul β := MonoidHom.ext fun x => by
    change (MulAut.conj (1 : G)) (β x) = β x
    simp
  mul_smul g h β := MonoidHom.ext fun x => by
    change (MulAut.conj (g * h)) (β x) = (MulAut.conj g) ((MulAut.conj h) (β x))
    simp

variable {P G}

/-- The conjugation action on homomorphisms, evaluated. -/
theorem conjMulAction_smul_apply (g : G) (β : P →* G) (x : P) :
    (letI := conjMulAction P G; g • β) x = g * β x * g⁻¹ := rfl

/-- Under conjugation, the stabiliser of a homomorphism is the centraliser of its range. -/
theorem stabilizer_conjMulAction (β : P →* G) :
    (letI := conjMulAction P G; MulAction.stabilizer G β) =
      Subgroup.centralizer (Set.range β) := by
  let _ := conjMulAction P G
  ext g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨x, rfl⟩
    have := DFunLike.congr_fun h x
    rw [conjMulAction_smul_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext x
    rw [conjMulAction_smul_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (h (β x) ⟨x, rfl⟩).symm

/-- Two homomorphisms lie in one orbit of the conjugation action exactly when one is the other
followed by an inner automorphism. -/
theorem mem_orbit_conjMulAction_iff (β β' : P →* G) :
    (letI := conjMulAction P G; β' ∈ MulAction.orbit G β) ↔
      ∃ g : G, ∀ x, β' x = g * β x * g⁻¹ := by
  let _ := conjMulAction P G
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun x => rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, MonoidHom.ext fun x => (hg x).symm⟩

/-- The weighted count of homomorphisms up to conjugation: for a finite group `G` and a set `s`
of homomorphisms `P →* G` containing exactly one representative of every conjugacy class, the
sum over `β ∈ s` of `1 / #centralizer (range β)` equals `#(P →* G) / #G`. -/
theorem finsum_mem_inv_card_centralizer (K : Type*) [Field K] [CharZero K] [Finite G]
    (s : Set (P →* G))
    (hs : ∀ β : P →* G, ∃! r, r ∈ s ∧ ∃ g : G, ∀ x, r x = g * β x * g⁻¹) :
    ∑ᶠ r ∈ s, (1 : K) / (Nat.card (Subgroup.centralizer (Set.range r)) : K) =
      (Nat.card (P →* G) : K) / (Nat.card G : K) := by
  let _ := conjMulAction P G
  have := MulAction.finsum_mem_inv_card_stabilizer G (P →* G) K s (by
    intro β
    obtain ⟨r, hr, huniq⟩ := hs β
    exact ⟨r, ⟨hr.1, (mem_orbit_conjMulAction_iff β r).mpr hr.2⟩, fun r' hr' =>
      huniq r' ⟨hr'.1, (mem_orbit_conjMulAction_iff β r').mp hr'.2⟩⟩)
  rw [← this]
  refine finsum_mem_congr rfl fun r _ => ?_
  rw [stabilizer_conjMulAction]

/-- Orbit and stabiliser for conjugation: the number of conjugates of a homomorphism
`β : P →* G` times the order of the centraliser of its range is the order of `G`. -/
theorem card_conj_mul_card_centralizer (β : P →* G) :
    Nat.card {β' : P →* G // ∃ g : G, ∀ x, β' x = g * β x * g⁻¹} *
      Nat.card (Subgroup.centralizer (Set.range β)) = Nat.card G := by
  let _ := conjMulAction P G
  have h1 : {β' : P →* G | ∃ g : G, ∀ x, β' x = g * β x * g⁻¹} = MulAction.orbit G β :=
    Set.ext fun β' => (mem_orbit_conjMulAction_iff β β').symm
  have h2 : Nat.card {β' : P →* G // ∃ g : G, ∀ x, β' x = g * β x * g⁻¹} =
      Nat.card (MulAction.orbit G β) := by
    rw [← h1]
    rfl
  rw [h2, ← stabilizer_conjMulAction,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G β),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- The count of homomorphisms, weighted over all of them: for a finite group `G`, the sum over
all homomorphisms `β : P →* G` of `1 / (#centralizer (range β) * #conjugates of β)` is
`#(P →* G) / #G`. -/
theorem finsum_inv_card_centralizer_mul_card_conj (K : Type*) [Field K] [CharZero K]
    [Finite G] :
    ∑ᶠ β : P →* G, (1 : K) / ((Nat.card (Subgroup.centralizer (Set.range β)) : K) *
        (Nat.card {β' : P →* G // ∃ g : G, ∀ x, β' x = g * β x * g⁻¹} : K)) =
      (Nat.card (P →* G) : K) / (Nat.card G : K) := by
  have hG : (Nat.card G : K) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  have hterm : ∀ β : P →* G, (1 : K) / ((Nat.card (Subgroup.centralizer (Set.range β)) : K) *
      (Nat.card {β' : P →* G // ∃ g : G, ∀ x, β' x = g * β x * g⁻¹} : K)) =
        1 / (Nat.card G : K) := fun β => by
    rw [← card_conj_mul_card_centralizer β, Nat.cast_mul, mul_comm]
  rw [finsum_congr hterm]
  by_cases hH : Finite (P →* G)
  · have := Fintype.ofFinite (P →* G)
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card (α := P →* G), mul_one_div]
  · rw [not_finite_iff_infinite] at hH
    rw [Nat.card_eq_zero_of_infinite (α := P →* G), Nat.cast_zero, zero_div]
    refine finsum_of_infinite_support ?_
    have : (Function.support fun _ : P →* G => (1 : K) / (Nat.card G : K)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => one_div_ne_zero hG
    rw [this]
    exact Set.infinite_univ

end MonoidHom
