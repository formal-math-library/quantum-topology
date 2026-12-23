import Canon.AlgebraicTopology.InstantonFloer.Singular.Gauge
import Canon.Lemmas.ComplementaryLemmas.ConeOrbifold.Pillow
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Tests for the determinant-1 gauge group and for orbifolds of cone angle `π`

The centre of `SU(2)` is computed to be `{1, -1}`, so that `PU2` is the quotient by `±1`. The
action `adSU2` is conjugation by a representative; it is faithful, its fixed points are `±1`, and
its values on explicit matrices are computed.

The determinant-1 gauge group `detOneGaugeGroup P` contains `±1`; over a connected base they are
its only elements with central values.  A gauge transformation gives a well defined section of
`P ×_{SO(3)} SU(2)`, and for a principal bundle, a free action with continuous translation map,
this is a bijection with the continuous sections.  For the trivial bundle `X × SO(3)` the group is
the group of continuous maps `X → SU(2)`; over a point it contains `k ↦ k J k⁻¹` and no constant
map with a value that is not central.

An orbifold of cone angle `π` along `S` is a topological four-manifold with `S` as a closed
surface, so it has no isolated points.  The quotient of a flat four-torus by the reflection in two
directions is a closed example.
-/

namespace InstantonFloer.GaugeSanity

open Matrix

section Adjoint

/-- Membership in `SU(2)`, unfolded: `A A* = 1` and `det A = 1`. -/
theorem mem_SU2_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ A * star A = 1 ∧ A.det = 1 := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]

/-- The diagonal matrix with entries `i`, `-i`, in `SU(2)`. -/
def diagI : SU2 := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [mem_SU2_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
  · simp [det_fin_two]⟩

/-- The quarter-turn matrix with rows `(0, 1)`, `(-1, 0)`, in `SU(2)`. -/
def rotJ : SU2 := ⟨!![0, 1; -1, 0], by
  rw [mem_SU2_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
  · simp [det_fin_two]⟩

/-- The matrix `-1`, in `SU(2)`. -/
def negOne : SU2 := ⟨-1, by
  rw [mem_SU2_iff]
  constructor
  · simp
  · simp [det_fin_two]⟩

/-- The diagonal matrix with entries `u`, `ū` for the unit complex number `u = (3 + 4i)/5`, in
`SU(2)`. -/
noncomputable def diagU : SU2 := ⟨!![⟨3 / 5, 4 / 5⟩, 0; 0, ⟨3 / 5, -(4 / 5)⟩], by
  rw [mem_SU2_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.ext_iff] <;> norm_num
  · simp only [det_fin_two_of, mul_zero, sub_zero, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    norm_num⟩

/-- `-1` is not `1` in `SU(2)`. -/
theorem negOne_ne_one : negOne ≠ 1 := by
  intro h
  have := congrArg (fun A : SU2 => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp [negOne] at this
  norm_num at this

/-- `-1` is central in `SU(2)`. -/
theorem negOne_mem_center : negOne ∈ Subgroup.center SU2 := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  simp [negOne]

/-- The centre of `SU(2)` is `{1, -1}`, so that `PU2` is `SU(2)/{±1}`. -/
theorem mem_center_SU2_iff (z : SU2) : z ∈ Subgroup.center SU2 ↔ z = 1 ∨ z = negOne := by
  constructor
  · intro hz
    have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hz diagI)
    have h2 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hz rotJ)
    have hdet : (z : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := ((mem_SU2_iff _).1 z.2).2
    obtain ⟨A, hA⟩ := z
    simp only [diagI, rotJ, Submonoid.coe_mul] at h1 h2 hdet
    have e01 := congrFun (congrFun h1 0) 1
    have e10 := congrFun (congrFun h1 1) 0
    have f01 := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 f01
    have a01 : A 0 1 = 0 := by
      have h : (2 * Complex.I) * A 0 1 = 0 := by linear_combination e01
      exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have a10 : A 1 0 = 0 := by
      have h : (2 * Complex.I) * A 1 0 = 0 := by linear_combination -e10
      exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [det_fin_two, a01, f01, zero_mul, sub_zero] at hdet
    rcases mul_self_eq_one_iff.1 hdet with h | h
    · left
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a01, a10, f01, h]
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [negOne, a01, a10, f01, h]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact negOne_mem_center

/-- The class of `g` acts on `SU(2)` by conjugation with `g`. -/
theorem adSU2_mk (g h : SU2) : adSU2 (QuotientGroup.mk g) h = g * h * g⁻¹ :=
  rfl

/-- The action is well defined on the quotient: the class of `-1` acts trivially. -/
theorem adSU2_mk_negOne : adSU2 (QuotientGroup.mk negOne) = 1 := by
  rw [(QuotientGroup.eq_one_iff negOne).2 negOne_mem_center, map_one]

/-- The class of `g` acts trivially exactly when `g = ±1`. -/
theorem adSU2_mk_eq_one_iff (g : SU2) :
    adSU2 (QuotientGroup.mk g) = 1 ↔ g = 1 ∨ g = negOne := by
  rw [← mem_center_SU2_iff, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have hx := congrArg (fun f : MulAut SU2 => f x) h
    simp only [adSU2_mk, MulAut.one_apply] at hx
    exact (mul_inv_eq_iff_eq_mul.1 hx).symm
  · intro h
    ext1 x
    rw [adSU2_mk, MulAut.one_apply]
    exact mul_inv_eq_iff_eq_mul.2 (h x).symm

/-- `diag(i, -i)` is not central in `SU(2)`. -/
theorem diagI_not_mem_center : diagI ∉ Subgroup.center SU2 := by
  rw [mem_center_SU2_iff]
  rintro (h2 | h2)
  · have := congrArg (fun A : SU2 => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h2
    simp [diagI, Complex.ext_iff] at this
  · have := congrArg (fun A : SU2 => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h2
    simp [diagI, negOne, Complex.ext_iff] at this

/-- The action of `SO(3) = SU(2)/{±1}` on `SU(2)` is faithful. -/
theorem adSU2_injective : Function.Injective adSU2 := by
  rw [injective_iff_map_eq_one]
  intro k hk
  induction k using QuotientGroup.induction_on with
  | H g =>
    rw [QuotientGroup.eq_one_iff, mem_center_SU2_iff]
    exact (adSU2_mk_eq_one_iff g).1 hk

/-- Conjugation by `diag(i, -i)` sends the quarter turn to its inverse: a computed value. -/
theorem adSU2_diagI_rotJ : adSU2 (QuotientGroup.mk diagI) rotJ = rotJ⁻¹ := by
  rw [adSU2_mk, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagI, rotJ, ← star_eq_inv, Matrix.mul_apply, Fin.sum_univ_two, star_apply]

/-- The action is not trivial: the class of `diag(i, -i)` does not act by the identity. -/
theorem adSU2_ne_one : adSU2 ≠ 1 := by
  intro h
  have h1 : adSU2 (QuotientGroup.mk diagI) = 1 := by rw [h, MonoidHom.one_apply]
  exact diagI_not_mem_center ((mem_center_SU2_iff _).2 ((adSU2_mk_eq_one_iff diagI).1 h1))

/-- Conjugation by `diag(u, ū)`, `u = (3 + 4i)/5`, sends the quarter turn `J` to the matrix with
rows `(0, u²)`, `(-ū², 0)`; stated without inverses as `(g J g⁻¹) g = g J`, and with the entry
`u² = (-7 + 24i)/25`. -/
theorem adSU2_diagU_rotJ :
    adSU2 (QuotientGroup.mk diagU) rotJ * diagU = diagU * rotJ ∧
      ((adSU2 (QuotientGroup.mk diagU) rotJ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        ⟨-(7 / 25), 24 / 25⟩ := by
  have h : adSU2 (QuotientGroup.mk diagU) rotJ * diagU = diagU * rotJ := by
    rw [adSU2_mk, inv_mul_cancel_right]
  refine ⟨h, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = adSU2 (QuotientGroup.mk diagU) rotJ := ⟨_, rfl⟩
  rw [← hX] at h ⊢
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp only [Submonoid.coe_mul, diagU, rotJ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  simp at h01
  have hu : (⟨3 / 5, -(4 / 5)⟩ : ℂ) * ⟨3 / 5, 4 / 5⟩ = 1 := by
    rw [Complex.ext_iff]
    norm_num
  have key : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (⟨3 / 5, 4 / 5⟩ : ℂ) * ⟨3 / 5, 4 / 5⟩ := by
    calc _ = (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
          ((⟨3 / 5, -(4 / 5)⟩ : ℂ) * ⟨3 / 5, 4 / 5⟩) := by rw [hu, mul_one]
      _ = _ := by rw [← mul_assoc, h01]
  rw [key, Complex.ext_iff]
  norm_num

/-- The elements of `SU(2)` fixed by the whole action are `±1`: the fibre of the central
subbundle. -/
theorem adSU2_fixed_iff (h : SU2) : (∀ k : PU2, adSU2 k h = h) ↔ h = 1 ∨ h = negOne := by
  rw [← mem_center_SU2_iff, Subgroup.mem_center_iff]
  constructor
  · intro hk g
    have := hk (QuotientGroup.mk g)
    rw [adSU2_mk, mul_inv_eq_iff_eq_mul] at this
    exact this
  · intro hc k
    induction k using QuotientGroup.induction_on with
    | H g => rw [adSU2_mk, mul_inv_eq_iff_eq_mul, hc g]

/-- The class of `diag(i, -i)` is a half-turn of `SO(3)`: it is not the identity, and its square
is, although `diag(i, -i)` itself has order four in `SU(2)`. -/
theorem mk_diagI_order_two :
    (QuotientGroup.mk diagI : PU2) ≠ 1 ∧ (QuotientGroup.mk diagI : PU2) ^ 2 = 1 ∧ diagI ^ 2 ≠ 1 := by
  have hsq : diagI ^ 2 = negOne := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagI, negOne, pow_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, QuotientGroup.eq_one_iff]
    exact diagI_not_mem_center
  · rw [← QuotientGroup.mk_pow, hsq, QuotientGroup.eq_one_iff]
    exact negOne_mem_center
  · rw [hsq]
    exact negOne_ne_one

end Adjoint

section GaugeGroup

variable {P : Type} [TopologicalSpace P] [MulAction PU2 P]

/-- The conjugation action of `SO(3) = SU(2)/{±1}` on `SU(2)` is jointly continuous. -/
theorem continuous_adSU2 : Continuous fun p : PU2 × SU2 => adSU2 p.1 p.2 := by
  have hq : Topology.IsQuotientMap (Prod.map (QuotientGroup.mk : SU2 → PU2) (id : SU2 → SU2)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  rw [hq.continuous_iff]
  exact (continuous_fst.mul continuous_snd).mul continuous_fst.inv

/-- The class in `SO(3)` of a conjugate `k h k⁻¹` is the conjugate of the class of `h`. -/
theorem mk_adSU2 (k : PU2) (h : SU2) :
    (QuotientGroup.mk (adSU2 k h) : PU2) = k * QuotientGroup.mk h * k⁻¹ := by
  induction k using QuotientGroup.induction_on with
  | H a => rfl

/-- The constant map `-1` is a determinant-1 gauge transformation of every bundle. -/
theorem const_negOne_mem : (fun _ : P => negOne) ∈ detOneGaugeGroup P :=
  ⟨continuous_const, fun k _ => ((adSU2_fixed_iff negOne).2 (Or.inr rfl) k).symm⟩

/-- Over a connected base, given as the orbit space of `P`, the determinant-1 gauge
transformations with values in `{±1}` are the two constant maps `1` and `-1`. -/
theorem eq_one_or_eq_negOne_of_central [PreconnectedSpace (MulAction.orbitRel.Quotient PU2 P)]
    {g : P → SU2} (hg : g ∈ detOneGaugeGroup P) (hc : ∀ q, g q = 1 ∨ g q = negOne) :
    g = 1 ∨ g = fun _ => negOne := by
  have hinv : ∀ (k : PU2) q, g (k • q) = g q := fun k q => by
    rw [hg.2 k q, (adSU2_fixed_iff _).2 (hc q) k]
  have hA : IsClopen {q : P | g q = 1} := by
    refine ⟨isClosed_eq hg.1 continuous_const, ?_⟩
    have : {q : P | g q = 1} = {q : P | g q = negOne}ᶜ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact ⟨fun h1 h2 => negOne_ne_one (h2.symm.trans h1), fun h2 => (hc q).resolve_right h2⟩
    rw [this]
    exact (isClosed_eq hg.1 continuous_const).isOpen_compl
  let _ : Setoid P := MulAction.orbitRel PU2 P
  have hsat : (Quotient.mk' : P → MulAction.orbitRel.Quotient PU2 P) ⁻¹'
      (Quotient.mk' '' {q : P | g q = 1}) = {q : P | g q = 1} := by
    ext q
    constructor
    · rintro ⟨q', hq', e⟩
      obtain ⟨k, hk⟩ := (MulAction.orbitRel_apply (G := PU2)).1 (Quotient.exact' e)
      rw [← hk] at hq'
      exact (hinv k q).symm.trans hq'
    · exact fun h => ⟨q, h, rfl⟩
  have hB : IsClopen ((Quotient.mk' : P → MulAction.orbitRel.Quotient PU2 P) ''
      {q : P | g q = 1}) := by
    rw [← isQuotientMap_quotient_mk'.isClopen_preimage, hsat]
    exact hA
  rcases isClopen_iff.1 hB with h | h
  · right
    funext q
    refine (hc q).resolve_left fun h1 => ?_
    have : Quotient.mk' q ∈ (Quotient.mk' : P → MulAction.orbitRel.Quotient PU2 P) ''
      {q : P | g q = 1} := ⟨q, h1, rfl⟩
    rw [h] at this
    exact this
  · left
    funext q
    have : q ∈ (Quotient.mk' : P → MulAction.orbitRel.Quotient PU2 P) ⁻¹'
        (Quotient.mk' '' {q : P | g q = 1}) := by
      rw [h]
      trivial
    rw [hsat] at this
    exact this

/-- The section of `P ×_{SO(3)} SU(2)` that a gauge transformation `g` defines, the orbit of `q`
going to the class of `(q, g q)`, is well defined. -/
theorem mk_apply_smul {g : P → SU2} (hg : g ∈ detOneGaugeGroup P) (k : PU2) (q : P) :
    (Quotient.mk'' (k • q, g (k • q)) : MulAction.orbitRel.Quotient PU2 (P × SU2)) =
      Quotient.mk'' (q, g q) := by
  apply Quotient.sound'
  rw [MulAction.orbitRel_apply]
  exact ⟨k, by rw [hg.2 k q]; rfl⟩

omit [TopologicalSpace P] in
/-- On a bundle, where the action is free, each fibre of `P ×_{SO(3)} SU(2)` is a copy of
`SU(2)`: the classes of `(q, h)` for the elements `h` of `SU(2)` are pairwise different. -/
theorem mk_injective_of_free (hfree : ∀ (k : PU2) (q : P), k • q = q → k = 1) (q : P) :
    Function.Injective fun h : SU2 =>
      (Quotient.mk'' (q, h) : MulAction.orbitRel.Quotient PU2 (P × SU2)) := by
  intro h h' e
  obtain ⟨k, hk⟩ := (MulAction.orbitRel_apply (G := PU2)).1 (Quotient.exact' e)
  have h1 : k • q = q := congrArg Prod.fst hk
  have h2 : k • h' = h := congrArg Prod.snd hk
  rw [hfree k q h1, one_smul] at h2
  exact h2.symm

/-- On a bundle a determinant-1 gauge transformation is determined by its section of
`P ×_{SO(3)} SU(2)`. -/
theorem eq_of_section_eq (hfree : ∀ (k : PU2) (q : P), k • q = q → k = 1) {g g' : P → SU2}
    (_ : g ∈ detOneGaugeGroup P) (_ : g' ∈ detOneGaugeGroup P)
    (h : ∀ q, (Quotient.mk'' (q, g q) : MulAction.orbitRel.Quotient PU2 (P × SU2)) =
      Quotient.mk'' (q, g' q)) :
    g = g' :=
  funext fun q => mk_injective_of_free hfree q (h q)

/-- For a principal bundle, a free action whose translation map `τ` is continuous, every
continuous section of `P ×_{SO(3)} SU(2)` over the orbit space comes from exactly one
determinant-1 gauge transformation. -/
theorem existsUnique_of_section [ContinuousSMul PU2 P]
    (hfree : ∀ (k : PU2) (q : P), k • q = q → k = 1)
    (τ : {p : P × P // p.1 ∈ MulAction.orbit PU2 p.2} → PU2) (hτ : Continuous τ)
    (hτ' : ∀ p, τ p • p.1.2 = p.1.1)
    (s : MulAction.orbitRel.Quotient PU2 P → MulAction.orbitRel.Quotient PU2 (P × SU2))
    (hs : Continuous s)
    (hs' : ∀ q, ∃ h : SU2, s (Quotient.mk'' q) = Quotient.mk'' (q, h)) :
    ∃! g : P → SU2, g ∈ detOneGaugeGroup P ∧
      ∀ q, s (Quotient.mk'' q) = Quotient.mk'' (q, g q) := by
  choose g hg using hs'
  have : ContinuousConstSMul PU2 SU2 :=
    ⟨fun k => continuous_adSU2.comp (continuous_const.prodMk continuous_id)⟩
  let π : P × SU2 → MulAction.orbitRel.Quotient PU2 (P × SU2) := Quotient.mk''
  let Φ : P × P × SU2 → P × MulAction.orbitRel.Quotient PU2 (P × SU2) := Prod.map id π
  have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hΦ : IsOpenQuotientMap Φ := IsOpenQuotientMap.id.prodMap hπ
  let E : Set (P × MulAction.orbitRel.Quotient PU2 (P × SU2)) := {p | ∃ h, p.2 = π (p.1, h)}
  choose G hG using fun p : E => p.2
  have horb : ∀ z : Φ ⁻¹' E, z.1.1 ∈ MulAction.orbit PU2 z.1.2.1 := by
    rintro ⟨⟨q, q', h⟩, h', e⟩
    obtain ⟨k, hk⟩ := (MulAction.orbitRel_apply (G := PU2)).1 (Quotient.exact' e.symm)
    exact ⟨k, congrArg Prod.fst hk⟩
  have hval : ∀ z : Φ ⁻¹' E, G (E.restrictPreimage Φ z) =
      adSU2 (τ ⟨(z.1.1, z.1.2.1), horb z⟩) z.1.2.2 := by
    intro z
    refine mk_injective_of_free hfree z.1.1 ?_
    refine (hG (E.restrictPreimage Φ z)).symm.trans (Quotient.sound' ?_)
    rw [MulAction.orbitRel_apply]
    exact MulAction.mem_orbit_symm.1
      ⟨τ ⟨(z.1.1, z.1.2.1), horb z⟩, Prod.ext (hτ' ⟨(z.1.1, z.1.2.1), horb z⟩) rfl⟩
  have hGc : Continuous G := by
    rw [(hΦ.restrictPreimage E).isQuotientMap.continuous_iff]
    refine Continuous.congr (continuous_adSU2.comp
      ((hτ.comp (Continuous.subtype_mk (f := fun z : Φ ⁻¹' E => (z.1.1, z.1.2.1)) ?_ fun z => horb z)).prodMk ?_)) fun z => (hval z).symm
    · exact (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
    · exact (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  have hgG : ∀ q, g q = G ⟨(q, s (Quotient.mk'' q)), g q, hg q⟩ := fun q =>
    mk_injective_of_free hfree q
      ((hg q).symm.trans (hG ⟨(q, s (Quotient.mk'' q)), g q, hg q⟩))
  have hgc : Continuous g := Continuous.congr (hGc.comp
    ((continuous_id.prodMk (hs.comp continuous_quotient_mk')).subtype_mk
      fun q => ⟨g q, hg q⟩)) fun q => (hgG q).symm
  have hgm : g ∈ detOneGaugeGroup P := by
    refine ⟨hgc, fun k q => mk_injective_of_free hfree (k • q) ?_⟩
    have e : (Quotient.mk'' (k • q) : MulAction.orbitRel.Quotient PU2 P) = Quotient.mk'' q :=
      Quotient.sound' ((MulAction.orbitRel_apply (G := PU2)).2 ⟨k, rfl⟩)
    refine ((hg (k • q)).symm.trans ((congrArg s e).trans (hg q))).trans (Quotient.sound' ?_)
    exact (MulAction.orbitRel_apply (G := PU2)).2
      (MulAction.mem_orbit_symm.1 ⟨k, Prod.ext rfl rfl⟩)
  exact ⟨g, ⟨hgm, hg⟩, fun g' h' =>
    eq_of_section_eq hfree h'.1 hgm fun q => (h'.2 q).symm.trans (hg q)⟩

end GaugeGroup

section TrivialBundle

/-- The trivial `SO(3)`-bundle `X × SO(3)`: the group translates the second factor on the left. -/
@[reducible] def trivialBundleAction (X : Type) : MulAction PU2 (X × PU2) where
  smul k p := (p.1, k * p.2)
  one_smul p := Prod.ext rfl (one_mul p.2)
  mul_smul k l p := Prod.ext rfl (mul_assoc k l p.2)

attribute [local instance] trivialBundleAction

/-- The action on the trivial bundle is free. -/
theorem trivialBundle_free (X : Type) (k : PU2) (q : X × PU2) (h : k • q = q) : k = 1 :=
  mul_eq_right.1 (congrArg Prod.snd h)

/-- For the trivial bundle over `X` the determinant-1 gauge group is the group of continuous maps
`X → SU(2)`, the sections of the trivial bundle of groups `X × SU(2)`: a gauge transformation is
restricted to the section `x ↦ (x, 1)`, and `σ` comes from `(x, a) ↦ a σ(x) a⁻¹`. -/
theorem exists_trivialBundle_mulEquiv (X : Type) [TopologicalSpace X] :
    ∃ e : detOneGaugeGroup (X × PU2) ≃* C(X, SU2),
      (∀ (g : detOneGaugeGroup (X × PU2)) (x : X), e g x = (g : X × PU2 → SU2) (x, 1)) ∧
      ∀ (σ : C(X, SU2)) (x : X) (a : PU2),
        ((e.symm σ : detOneGaugeGroup (X × PU2)) : X × PU2 → SU2) (x, a) = adSU2 a (σ x) := by
  refine ⟨{
    toFun := fun g => ⟨fun x => (g : X × PU2 → SU2) (x, 1),
      g.2.1.comp (continuous_id.prodMk continuous_const)⟩
    invFun := fun σ => ⟨fun p => adSU2 p.2 (σ p.1),
      continuous_adSU2.comp (continuous_snd.prodMk (σ.continuous.comp continuous_fst)),
      fun k q => by
        show adSU2 (k * q.2) (σ q.1) = adSU2 k (adSU2 q.2 (σ q.1))
        rw [map_mul, MulAut.mul_apply]⟩
    left_inv := fun g => Subtype.ext <| funext fun p => by
      have h := g.2.2 p.2 (p.1, 1)
      have e : p.2 • ((p.1, 1) : X × PU2) = p := Prod.ext rfl (mul_one p.2)
      rw [e] at h
      exact h.symm
    right_inv := fun σ => ContinuousMap.ext fun x => by
      show adSU2 1 (σ x) = σ x
      rw [map_one, MulAut.one_apply]
    map_mul' := fun g h => rfl }, fun g x => rfl, fun σ x a => rfl⟩

/-- The base of the trivial bundle `X × SO(3)` is `X`: over a connected `X` the orbit space is
connected. -/
theorem trivialBundle_preconnected (X : Type) [TopologicalSpace X] [PreconnectedSpace X] :
    PreconnectedSpace (MulAction.orbitRel.Quotient PU2 (X × PU2)) := by
  let _ : Setoid (X × PU2) := MulAction.orbitRel PU2 (X × PU2)
  have hs : Function.Surjective fun x : X =>
      (Quotient.mk' (x, 1) : MulAction.orbitRel.Quotient PU2 (X × PU2)) := by
    intro y
    induction y using Quotient.inductionOn' with
    | h p =>
      refine ⟨p.1, Quotient.sound' ?_⟩
      exact (MulAction.orbitRel_apply (G := PU2)).2 ⟨p.2⁻¹, Prod.ext rfl (inv_mul_cancel p.2)⟩
  have hc : Continuous fun x : X =>
      (Quotient.mk' (x, 1) : MulAction.orbitRel.Quotient PU2 (X × PU2)) :=
    continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  exact ⟨hs.range_eq ▸ isPreconnected_range hc⟩

/-- Over a connected base the gauge transformations of the trivial bundle with values in `{±1}`
are the two constant maps `1` and `-1`. -/
theorem trivialBundle_central_iff (X : Type) [TopologicalSpace X] [PreconnectedSpace X]
    (g : X × PU2 → SU2) :
    g ∈ detOneGaugeGroup (X × PU2) ∧ (∀ q, g q = 1 ∨ g q = negOne) ↔
      g = 1 ∨ g = fun _ => negOne := by
  constructor
  · rintro ⟨hg, hc⟩
    have := trivialBundle_preconnected X
    exact eq_one_or_eq_negOne_of_central hg hc
  · rintro (rfl | rfl)
    · exact ⟨one_mem _, fun _ => Or.inl rfl⟩
    · exact ⟨const_negOne_mem, fun _ => Or.inr rfl⟩

/-- Over a non-empty base the two constant maps are different, so that the kernel has order
two. -/
theorem one_ne_const_negOne (X : Type) [Nonempty X] :
    (1 : X × PU2 → SU2) ≠ fun _ => negOne := fun h =>
  negOne_ne_one (congrFun h (Classical.arbitrary X, 1)).symm

/-- The trivial bundle is principal in the sense of `existsUnique_of_section`: its translation map
`((x, a), (x, b)) ↦ a b⁻¹` is continuous. -/
theorem trivialBundle_translation (X : Type) [TopologicalSpace X] :
    ∃ τ : {p : (X × PU2) × (X × PU2) // p.1 ∈ MulAction.orbit PU2 p.2} → PU2,
      Continuous τ ∧ ∀ p, τ p • p.1.2 = p.1.1 := by
  have : IsTopologicalGroup SU2 := {}
  refine ⟨fun p => p.1.1.2 * p.1.2.2⁻¹, ?_, ?_⟩
  · exact ((continuous_snd.comp continuous_fst).comp continuous_subtype_val).mul
      ((continuous_snd.comp continuous_snd).comp continuous_subtype_val).inv
  · rintro ⟨⟨⟨x, a⟩, ⟨y, b⟩⟩, k, hk⟩
    have hxy : y = x := congrArg Prod.fst hk
    exact Prod.ext hxy (inv_mul_cancel_right a b)

end TrivialBundle

section Point

/-- On the bundle over a point, `P = SO(3)` translated by itself, the map `k ↦ k J k⁻¹` is a
determinant-1 gauge transformation whose value at the base point is the quarter turn `J`, which
is not central. -/
theorem exists_mem_detOneGaugeGroup_apply_one : ∃ g ∈ detOneGaugeGroup PU2, g 1 = rotJ :=
  ⟨fun k => adSU2 k rotJ, ⟨continuous_adSU2.comp (continuous_id.prodMk continuous_const),
    fun k q => by
      show adSU2 (k * q) rotJ = adSU2 k (adSU2 q rotJ)
      rw [map_mul, MulAut.mul_apply]⟩, by
    show adSU2 1 rotJ = rotJ
    rw [map_one, MulAut.one_apply]⟩

/-- A constant map with a value that is not central is continuous, but it is not equivariant and
so is no gauge transformation. -/
theorem const_diagI_not_mem : (fun _ : PU2 => diagI) ∉ detOneGaugeGroup PU2 := by
  rintro ⟨-, h⟩
  have h1 : diagI = adSU2 (QuotientGroup.mk rotJ) diagI := h (QuotientGroup.mk rotJ) 1
  rw [adSU2_mk, eq_mul_inv_iff_mul_eq] at h1
  have h2 := congrFun (congrFun (congrArg Subtype.val h1) 0) 1
  simp [diagI, rotJ, Complex.ext_iff] at h2
  norm_num at h2

end Point

section ConeAngle

open Set Topology ComplementaryLemmas

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- **The space is a four-manifold and the singular set a surface in it.**  Every point is the
centre of an open embedding of `ℂ × ℂ`, also on the singular set, where the chart is two to one.
Around a point of the singular set this is the plane `ℂ × 0`; around the others it is absent. -/
theorem exists_isOpenEmbedding (O : ConeAngleOrbifold X S) (x : X) :
    ∃ e : ℂ × ℂ → X, IsOpenEmbedding e ∧ e 0 = x ∧ ∀ q, e q ∈ S ↔ x ∈ S ∧ q.2 = 0 := by
  by_cases hx : x ∈ S
  · have hsq : IsOpenQuotientMap (Prod.map id (· ^ 2) : ℂ × ℂ → ℂ × ℂ) :=
      IsOpenQuotientMap.id.prodMap (Complex.isOpenQuotientMap_pow 2)
    choose r hr using fun w : ℂ => IsAlgClosed.exists_pow_nat_eq w two_pos
    have he : (fun q : ℂ × ℂ => O.chart x (q.1, r q.2)) ∘ Prod.map id (· ^ 2) = O.chart x :=
      funext fun q => (O.chart_eq_iff x hx _ _).2 ⟨rfl, hr _⟩
    refine ⟨fun q => O.chart x (q.1, r q.2), .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, ?_⟩
    · rw [hsq.isQuotientMap.continuous_iff, he]
      exact O.continuous_chart x
    · intro p q h
      obtain ⟨h1, h2⟩ := (O.chart_eq_iff x hx _ _).1 h
      exact Prod.ext h1 (by simpa only [hr] using h2)
    · intro U hU
      rw [← hsq.surjective.image_preimage U, ← image_comp, he]
      exact O.isOpenMap_chart x _ (hU.preimage hsq.continuous)
    · have h0 : r (0 : ℂ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (hr 0)
      show O.chart x (0, r 0) = x
      rw [h0]
      exact O.chart_zero x
    · intro q
      rw [O.chart_mem_iff x hx, ← pow_eq_zero_iff two_ne_zero, hr]
      exact (and_iff_right hx).symm
  · exact ⟨O.chart x, .of_continuous_injective_isOpenMap (O.continuous_chart x)
      (O.injective_chart x hx) (O.isOpenMap_chart x), O.chart_zero x, fun q =>
        iff_of_false (O.chart_notMem x hx q) fun h => hx h.1⟩

/-- The singular set is closed. -/
theorem isClosed_singularSet (O : ConeAngleOrbifold X S) : IsClosed S := by
  refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  obtain ⟨e, he, h0, hS⟩ := exists_isOpenEmbedding O x
  exact Filter.mem_of_superset (h0 ▸ he.isOpen_range.mem_nhds (mem_range_self 0))
    (range_subset_iff.2 fun q hq => hx ((hS q).1 hq).1)

/-- No point is isolated: a plane in `ℂ × ℂ`, together with a further point of the space, is not
the singular set of an orbifold. -/
theorem isEmpty_isolatedPoint :
    IsEmpty (ConeAngleOrbifold (ℂ × ℂ ⊕ Unit) (Sum.inl '' {q : ℂ × ℂ | q.2 = 0})) := by
  refine ⟨fun O => ?_⟩
  obtain ⟨e, he, h0, -⟩ := exists_isOpenEmbedding O (Sum.inr ())
  have h1 : IsOpen (e ⁻¹' {Sum.inr ()}) := by
    refine IsOpen.preimage he.continuous ?_
    rw [← range_unique (f := (Sum.inr : Unit → ℂ × ℂ ⊕ Unit))]
    exact isOpen_range_inr
  have h2 : e ⁻¹' {Sum.inr ()} = {0} := by
    ext q
    exact ⟨fun h => he.injective (h.trans h0.symm), fun h => h ▸ h0⟩
  exact not_isOpen_singleton (0 : ℂ × ℂ) (h2 ▸ h1)

/-- On a chart the surface `ℂ × 0` over the singular set is orthogonal to the other factor. -/
theorem metric_orthogonal (O : ConeAngleOrbifold X S) {x : X} (hx : x ∈ S) (a v w : ℂ) :
    O.metric x (a, 0) (v, 0) (0, w) = 0 := by
  have h := O.metric_invariant x hx (a, 0) (v, 0) (0, w)
  simp only [neg_zero] at h
  rw [show ((0, -w) : ℂ × ℂ) = -(0, w) by simp, map_neg] at h
  linarith

/-- **The cone angle is `π`.**  On a chart around a point of the singular set, a turn about the
surface gives the same point of the space exactly for the multiples of `π`. -/
theorem chart_turn_iff (O : ConeAngleOrbifold X S) {x : X} (hx : x ∈ S) (a : ℂ) {w : ℂ} (hw : w ≠ 0)
    (θ : ℝ) : O.chart x (a, Complex.exp (θ * Complex.I) * w) = O.chart x (a, w) ↔
      ∃ n : ℤ, θ = n * Real.pi := by
  rw [O.chart_eq_iff x hx, and_iff_right rfl, mul_pow, mul_eq_right₀ (pow_ne_zero 2 hw),
    ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [← Complex.ofReal_inj]
  push_cast
  constructor
  · intro h
    refine mul_right_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
    linear_combination h
  · rintro h
    rw [h]
    ring

/-- **The charts carry one metric.**  Where two charts differ by a translation, their metrics do
so too. -/
theorem metric_eq_of_translate (O : ConeAngleOrbifold X S) {x y : X} {q c : ℂ × ℂ}
    (h : ∀ᶠ r in 𝓝 q, O.chart x r = O.chart y (r + c)) (hq : O.chart x q ∉ S) :
    O.metric x q = O.metric y (q + c) := by
  obtain ⟨U, hU, φ, φ', h0, hφ, hr⟩ := O.exists_transition x y q (q + c) h.self_of_nhds
  have hφq : ContinuousAt φ q := (hr q (mem_of_mem_nhds hU)).2.1.continuousAt
  have key : ∀ᶠ r in 𝓝 q, φ r = r + c := by
    by_cases hy : y ∈ S
    · have hne : (q + c).2 ≠ 0 := fun h0 => hq (h.self_of_nhds ▸ (O.chart_mem_iff y hy _).2 h0)
      have hlim : ContinuousAt (fun r => (φ r).2 + (r + c).2) q := by fun_prop
      have hlim' : ∀ᶠ r in 𝓝 q, (φ r).2 + (r + c).2 ≠ 0 := hlim.eventually_ne (by
        rw [h0, ← two_mul]
        exact mul_ne_zero two_ne_zero hne)
      filter_upwards [h, hU, hlim'] with r h1 h2 h3
      obtain ⟨e1, e2⟩ := (O.chart_eq_iff y hy _ _).1 ((hr r h2).1.trans h1)
      exact Prod.ext e1 ((sq_eq_sq_iff_eq_or_eq_neg.1 e2).resolve_right fun e => h3 (by
        rw [e, neg_add_cancel]))
    · filter_upwards [h, hU] with r h1 h2
      exact O.injective_chart y hy ((hr r h2).1.trans h1)
  have hd : φ' q = .id ℝ (ℂ × ℂ) := (hr q (mem_of_mem_nhds hU)).2.1.unique
    (((hasFDerivAt_id q).add_const c).congr_of_eventuallyEq key)
  have hm := (hr q (mem_of_mem_nhds hU)).2.2
  rw [h0, hd] at hm
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => (hm v w).symm

/-- **Example.**  The quotient of a flat four-torus by the reflection in two directions. -/
noncomputable def flatOrbifold : ConeAngleOrbifold Pillow.Space Pillow.surface where
  chart x := Pillow.chart x.out
  continuous_chart x := Pillow.continuous_proj.comp (Pillow.contDiff_disc _).continuous
  isOpenMap_chart x := Pillow.isOpenMap_proj.comp (Pillow.isOpenMap_disc _)
  chart_zero x := (congrArg Pillow.proj (Pillow.disc_zero _)).trans x.out_eq
  injective_chart x hx q q' h := by
    obtain ⟨h1, h2 | h2⟩ := Pillow.chart_eq_iff.1 h
    · exact Prod.ext h1 h2
    · exact absurd (x.out_eq ▸ h2.1) hx
  chart_notMem x hx q h := hx (x.out_eq ▸ (Pillow.chart_mem_iff.1 h).1)
  chart_eq_iff x hx q q' := by
    have hx' : Pillow.proj x.out ∈ Pillow.surface := by rwa [← x.out_eq] at hx
    rw [Pillow.chart_eq_iff, sq_eq_sq_iff_eq_or_eq_neg, and_iff_right hx']
  chart_mem_iff x hx q := by
    have hx' : Pillow.proj x.out ∈ Pillow.surface := by rwa [← x.out_eq] at hx
    rw [Pillow.chart_mem_iff, and_iff_right hx']
  metric x := pullMetric (Pillow.disc x.out)
  contDiff_metric x := contDiff_pullMetric (Pillow.contDiff_disc _)
  metric_symm x := pullMetric_symm _
  metric_pos x q v := pullMetric_pos (Pillow.contDiff_disc _) (Pillow.isOpen_discs _)
    (Pillow.contDiffOn_undisc _) (Pillow.disc_mem _) (Pillow.undisc_disc _) q
  metric_invariant x _ := pullMetric_negSnd (Pillow.contDiff_disc _) (Pillow.disc_neg _)
  exists_transition x y q q' := Pillow.exists_transition

/-- **A closed example.**  There is an orbifold of cone angle `π` on a compact Hausdorff space, along
a non-empty set. -/
theorem exists_closed_orbifold : ∃ (X : Type) (_ : TopologicalSpace X) (S : Set X)
    (O : ConeAngleOrbifold X S), CompactSpace X ∧ T2Space X ∧ S.Nonempty ∧
      ∀ x q v, v ≠ 0 → 0 < O.metric x q v v :=
  ⟨Pillow.Space, inferInstance, Pillow.surface, flatOrbifold, Pillow.compactSpace, Pillow.t2Space,
    ⟨Pillow.proj 0, Pillow.proj_mem_surface_iff.2 (by simp [zero_mem])⟩, flatOrbifold.metric_pos⟩

/-- A point is not the singular set of an orbifold. -/
theorem isEmpty_singleton (x : X) : IsEmpty (ConeAngleOrbifold X {x}) := by
  refine ⟨fun O => ?_⟩
  obtain ⟨e, he, h0, hS⟩ := exists_isOpenEmbedding O x
  have h := he.injective (((hS (1, 0)).2 ⟨rfl, rfl⟩).trans h0.symm)
  simp at h

end ConeAngle

end InstantonFloer.GaugeSanity
