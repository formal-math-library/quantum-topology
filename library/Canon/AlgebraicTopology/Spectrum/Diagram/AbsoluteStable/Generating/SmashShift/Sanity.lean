import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.SmashShift
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace SmashShiftSanity

open CategoryTheory Set Topology PointedTop OnePoint MatrixGroupSpectrum KTop KTopStar
open ComplementaryLemmas.WSpaceRepresented
open FiniteCWBased

/-- The sphere `Sⁿ = (ℝⁿ)⁺` as a bare type (a notation, no declaration). -/
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

/-- The spheres, based at `∞`, lie in `W₀`: `∞` is the `0`-cell of `OnePoint.cwComplex n`. -/
theorem sphere_isFiniteCWBased (n : ℕ) : IsFiniteCWBased ((sphere ℝ).level n) := by
  let := OnePoint.cwComplex n
  have hf : RelCWComplex.Finite (univ : Set (𝕊 n)) :=
    CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _
  exact ⟨(sphere_isFiniteCW n).1, OnePoint.cwComplex n, hf, Sum.inl ⟨rfl⟩, rfl⟩

/-- The sphere `Sⁿ` as an object of `W₀`. -/
def sphereBased (n : ℕ) : FiniteCWBased.{0} := ⟨(sphere ℝ).level n, sphere_isFiniteCWBased n⟩

/-- The circle `S¹` in `W₀` (a notation). -/
local notation "S1" => sphereBased 1

/-- The based space `S¹` (a notation). -/
local macro "C1" : term => `((sphereBased 1).obj)

/-- The point `0` of `S¹ = (ℝ¹)⁺` (a notation). -/
local macro "𝟘" : term =>
  `((((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) : (sphereBased 1).obj))

/-- The point `0 ∧ 0` of `S¹ ∧ S¹` (a notation). -/
local macro "Z00" : term => `((smashPairing (sphereBased 1).obj (sphereBased 1).obj).toFun 𝟘 𝟘)

/-- The basepoint of `S¹ ∧ S¹` (a notation). -/
local macro "BS" : term => `((smashW (sphereBased 1) (sphereBased 1)).obj.base)

/-- `S¹` k-ified, as a based k-space (a notation). -/
local macro "KB" : term =>
  `(ofPt (kify (sphereBased 1).obj) (toK (sphereBased 1).obj.base))

/-- The represented W-space `W(S¹, −)` (a notation). -/
local notation "X1" => representedW (sphereW 1)

/-- The represented W-space `W(S¹, −)` k-ified (a notation). -/
local notation "XK" => WSpace.KWSpace.ofW (representedW (sphereW 1))

/-- The identity of `S¹` as a point of `W(S¹, S¹)` (a notation). -/
local macro "ID1" : term =>
  `((show (representedW (sphereW 1)).obj (toFiniteCW.obj (sphereBased 1)) from
    𝟙 (sphereW 1).obj))

/-- The maps `n : S¹ → S¹` whose smash with `S¹` keeps `0 ∧ 0` off the basepoint (a notation). -/
local macro "MOVES" : term =>
  `({n : (sphereBased 1).obj ⟶ (sphereBased 1).obj |
    ((smashRight (sphereBased 1)).map
      (ObjectProperty.homMk n : sphereBased 1 ⟶ sphereBased 1)).hom.1 Z00 ≠ BS})

/-- The point `0 ∧ 0` of `S¹ ∧ S¹` is not the basepoint (a reading that collapsed more than the
wedge would differ). -/
theorem zero_smash_zero_ne_base : Z00 ≠ BS := by
  intro h
  have hw : (((0 : Fin 1 → ℝ) : 𝕊 1), ((0 : Fin 1 → ℝ) : 𝕊 1)) ∉
      FiniteCWSmash.wedge (∞ : 𝕊 1) (∞ : 𝕊 1) := by
    rintro (h | h) <;> exact OnePoint.coe_ne_infty _ h
  have := FiniteCWSmash.eq_of_mk_eq (p := (((0 : Fin 1 → ℝ) : 𝕊 1), ((0 : Fin 1 → ℝ) : 𝕊 1)))
    (q := ((∞ : 𝕊 1), (∞ : 𝕊 1))) hw h
  exact OnePoint.coe_ne_infty _ (congrArg Prod.fst this)

/-- `continuous_smashRight_map` at `A = A' = B = S¹`: the maps `n : S¹ → S¹` whose smash with `S¹`
keeps `0 ∧ 0` off the basepoint form an open set of `T(S¹, S¹)` (compact-open); it holds the
identity and not the zero map. -/
theorem isOpen_smashRight_moves : IsOpen MOVES ∧ 𝟙 C1 ∈ MOVES ∧ const C1 C1 ∉ MOVES := by
  have : T2Space ((smashRight S1).obj S1).obj := (smashW S1 S1).property.1
  refine ⟨isOpen_ne_fun ((continuous_eval_const _).comp
    (continuous_subtype_val.comp (continuous_smashRight_map S1 S1 S1))) continuous_const,
    zero_smash_zero_ne_base, fun h => h ?_⟩
  rw [smashRight_map_const]
  rfl

/-- `isQuotientMap_prodMap_smash` at `Y = ℝ`, `A = B = S¹`: a function on `ℝ × (S¹ ∧ S¹)` is
continuous once it is continuous on `ℝ × (S¹ × S¹)`; here the map `(t, w) ↦ w`. -/
theorem quotient_real_circle : Continuous fun p : ℝ × (smashW S1 S1).obj => p.2 :=
  (isQuotientMap_prodMap_smash ℝ S1 S1).continuous_iff.mpr
    ((smashPairing C1 C1).continuous_toFun.comp continuous_snd)

/-- `shiftBased` at `X = W(S¹, −)`, `B = S¹`: the zero map `S¹ → S¹` sends the point `a ↦ a ∧ 0`
of `X(S¹ ∧ S¹)` to the zero map (the functor is reduced). -/
theorem shiftBased_const_slice :
    ((shiftBased X1 S1).map (ObjectProperty.homMk (const C1 C1))).1 (smashSlice S1 S1 𝟘).hom =
      const (sphereW 1).obj (smashW S1 S1).obj := by
  rw [(shiftBased X1 S1).map_const]
  rfl

/-- `shiftBased` at `X = W(S¹, −)`, `B = S¹` is not the zero functor: the identity keeps the
point `a ↦ a ∧ 0` of `X(S¹ ∧ S¹)`, which sends `0` to `0 ∧ 0`, off the basepoint. -/
theorem shiftBased_id_slice_ne :
    (((shiftBased X1 S1).map (𝟙 S1)).1 (smashSlice S1 S1 𝟘).hom).1 𝟘 ≠ BS := by
  rw [(shiftBased X1 S1).map_id]
  exact zero_smash_zero_ne_base

/-- `shiftBased` at `X = W(S¹, −)`, `B = S¹` is continuous on the space `T(S¹, S¹)` of based maps:
the map `n ↦ (n ∧ id) ∘ (a ↦ a ∧ 0)` is continuous. -/
theorem shiftBased_continuous_slice :
    Continuous fun n : C1 ⟶ C1 =>
      ((shiftBased X1 S1).map (ObjectProperty.homMk n)).1 (smashSlice S1 S1 𝟘).hom := by
  have (K L : FiniteCWBased.{0}) : UCompactlyGeneratedSpace.{0} (K.obj ⟶ L.obj) :=
    ComplementaryLemmas.uCompactlyGeneratedSpace_finiteCW (toFiniteCW.obj K) (toFiniteCW.obj L)
  have h : Continuous fun n : C1 ⟶ C1 => (shiftBased X1 S1).map (ObjectProperty.homMk n) :=
    (shiftBased X1 S1).toCompactOpenFunctorOn.continuous_map S1 S1
  exact (continuous_eval_const _).comp (continuous_subtype_val.comp h)

/-- p. 49's `Top` map at `X = W(S¹, −)` is a map into the W-space `shiftBased X B`. -/
theorem smashBasedToShiftBased_into_shiftBased :
    Nonempty (toFiniteCW ⋙ WSpace.smashBased X1 C1 ⟶ (shiftBased X1 S1).toFunctor) :=
  ⟨smashBasedToShiftBased X1 S1⟩

/-- `a ↦ a ∧ 0 : S¹ → S¹ ∧ S¹` is not the zero map: it sends `0` to `0 ∧ 0`. -/
theorem smashSlice_zero_ne : (smashSlice S1 S1 𝟘).hom.1 𝟘 ≠ BS :=
  zero_smash_zero_ne_base

/-- `a ↦ a ∧ ∞ : S¹ → S¹ ∧ S¹` is the zero map: at `0` it gives the basepoint (`smashSlice_base`;
a slice at a point that is not the basepoint, `smashSlice_zero_ne`, does not). -/
theorem smashSlice_infty_zero : (smashSlice S1 S1 (sphereBased 1).obj.base).hom.1 𝟘 = BS := by
  rw [smashSlice_base]
  rfl

/-- `kEvalBased` of `X(− ∧ S¹)` at `X = W(S¹, −)` k-ified, on `(id, a ↦ a ∧ 0)`: the result, a
map `S¹ → S¹ ∧ S¹`, sends `0` to `0 ∧ 0`, off the basepoint. -/
theorem kEvalBased_shift_id :
    (fromK (kEvalBased (smashRight S1 ⋙ toFiniteCW ⋙ (XK).toFunctor) S1 S1
        (ofP (toK (𝟙 C1))
          (toK (show (X1).obj (toFiniteCW.obj (smashW S1 S1)) from
            (smashSlice S1 S1 𝟘).hom))))).1 𝟘 ≠ BS :=
  zero_smash_zero_ne_base

/-- `kEvalBased` of `X(− ∧ S¹)` at `X = W(S¹, −)` k-ified, on `(0, a ↦ a ∧ 0)`: the zero map,
at `0`, the basepoint. -/
theorem kEvalBased_shift_const :
    (fromK (kEvalBased (smashRight S1 ⋙ toFiniteCW ⋙ (XK).toFunctor) S1 S1
        (ofP (toK (const C1 C1))
          (toK (show (X1).obj (toFiniteCW.obj (smashW S1 S1)) from
            (smashSlice S1 S1 𝟘).hom))))).1 𝟘 = BS :=
  congrArg (fun f => f.hom.1 Z00) (smashRight_map_const S1 S1 S1)

/-- `continuous_kEvalBased_shift` at `X = W(S¹, −)` k-ified, `B = A = A' = S¹`. -/
theorem continuous_kEvalBased_shift_circle :
    Continuous (kEvalBased (smashRight S1 ⋙ toFiniteCW ⋙ (XK).toFunctor) S1 S1) :=
  continuous_kEvalBased_shift XK S1 S1 S1

/-- `continuous_kEvalBased_restrict` at the source `X ∧ S¹`, `X = W(S¹, −)` k-ified,
`A = A' = S¹`: the tensor's evaluation is continuous on `W₀` in k-spaces (for the product topology
of `Top` the evaluation of the tensor `W(S¹, −) ∧ I` is not continuous,
`CircleFamilySanity.not_continuous_circle_smash_interval`). -/
theorem continuous_kEvalBased_smash_circle :
    Continuous (kEvalBased (toFiniteCW ⋙ ((XK).smash KB).toFunctor) S1 S1) :=
  continuous_kEvalBased_restrict ((XK).smash KB) S1 S1

/-- `σ` sends `id ∧ 0` to the map `a ↦ a ∧ 0 : S¹ → S¹ ∧ S¹`, which is not the zero map. -/
theorem kSigma_id_zero_ne :
    (fromK (ap (kSigma XK S1 S1).right
      (smk (A := (XK).toFunctor.obj (toFiniteCW.obj S1)) (B := KB) (toK ID1) (toK 𝟘)))).1 𝟘 ≠
      BS :=
  zero_smash_zero_ne_base

/-- `σ` sends `id ∧ ∞` to the basepoint (the wedge collapses). -/
theorem kSigma_id_infty :
    ap (kSigma XK S1 S1).right
      (smk (A := (XK).toFunctor.obj (toFiniteCW.obj S1)) (B := KB) (toK ID1)
        (toK (sphereBased 1).obj.base)) =
      KTopStar.base ((XK).toFunctor.obj (toFiniteCW.obj (smashW S1 S1))) :=
  (congrArg (ap (kSigma XK S1 S1).right)
    (smk_base_right (A := (XK).toFunctor.obj (toFiniteCW.obj S1)) (B := KB) _)).trans
    (ap_base (kSigma XK S1 S1))

/-- `kSmashToShift` at `X = W(S¹, −)`, `B = A = S¹` agrees with the `Top` map
`smashBasedToShiftBased` on `id ∧ 0`. -/
theorem kSmashToShift_circle :
    ap ((kSmashToShift XK S1).app S1).right (smk (toK ID1) (toK 𝟘)) =
      toK (((smashBasedToShiftBased X1 S1).app S1).1 (SmashProduct.mk _ _ ID1 𝟘)) :=
  kSmashToShift_ofW X1 S1 S1 _ _

/-- Naturality of `kSmashToShift` at `X = W(S¹, −)`, `B = S¹` and the zero map `S¹ → S¹`. -/
theorem kSmashToShift_naturality_const :
    (toFiniteCW ⋙ ((XK).smash KB).toFunctor).map (ObjectProperty.homMk (const C1 C1)) ≫
        (kSmashToShift XK S1).app S1 =
      (kSmashToShift XK S1).app S1 ≫
        (smashRight S1 ⋙ toFiniteCW ⋙ (XK).toFunctor).map (ObjectProperty.homMk (const C1 C1)) :=
  (kSmashToShift XK S1).naturality _

end SmashShiftSanity
