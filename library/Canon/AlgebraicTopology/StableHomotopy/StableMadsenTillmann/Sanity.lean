import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann.Sanity
import Canon.Lemmas.StableHomotopy.EquivariantPreadditive
import Canon.Lemmas.StableHomotopy.ColimitDesc
import Canon.Lemmas.StableHomotopy.EquivariantColimit
import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Canon.Lemmas.StableHomotopy.ThomNorm
import Canon.Lemmas.StableHomotopy.ThomPoint
import Canon.Lemmas.StableHomotopy.TowerComparison
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence
import Canon.Lemmas.SymmetryType.ExtendedKernel
import Canon.Lemmas.SymmetryType.Tower

/-!
# Tests for the equivariant Madsen–Tillmann spectra of a symmetry type

For a stabilization `(H_m, ρ_m, i_m)` of a symmetry type in dimension `n ≥ 1`, the points of the
spaces of `Σᵐ MTH_m^β` are classes `[(e, s), A, v]` of a point `e` of the universal bundle of
`Ĥ_{m+1}`, a sign `s`, a frame `A` of `m` vectors and a vector `v` orthogonal to the frame, of
length at most one, modulo `Ĥ_m`; the classes with `|v| = 1` are the base point.

* The zeroth space is an orbit space of frames with an isolated base point: the bundle `Q_0` has
  rank zero, which tells the Thom spectrum of `ℝᵐ - V_m^β` from those of `V_m^β` and of trivial
  bundles.
* The reflection `-1` changes the sign `s`. For an element `γ` of `Ĥ_m` that is not in `H_m`
  this is the action of `γ` on the universal bundle and on the frames, the involution that the
  extension `Ĥ_m` of `H_m` induces; such an element lies over every hyperplane reflection of
  `ℝᵐ`, so that every class has a representative with `s = 1`; the involution has no fixed point
  other than the base point, and for the tower of orthogonal groups it leaves the frames alone,
  while for the tower of special orthogonal groups it reverses their orientation. In dimension
  zero the sign of `Ĥ_0` may be trivial, as for the special orthogonal groups, where `Ĥ_0` is no
  extension of `H_0`: the spectra are formed for `n ≥ 1` only.
* The stabilisation maps put the new coordinate vector in front of the frames and are injective
  on every space, and `MTH^β` is their colimit: maps out of it are the compatible families of
  maps out of the spectra `Σᵐ MTH_m^β`, its points come from these spectra, which lie in it
  injectively, points of two consecutive ones having the same class exactly when the
  stabilisation map takes one to the other, and the length of `v` is defined on it.
* The restriction maps `[MTH^β, Y] → [Σᵐ MTH_m^β, Y]` take the class of a map to the class of its
  restriction, are compatible with the stabilisation maps, natural in `Y` and additive, and a
  restricted class is trivial on the universal family of spheres, which bounds the family of
  discs: its collapse map followed by the stabilisation map is the zero class.
* The underlying spectra are the spectra `Σᵐ MTH_m`, and the underlying spectrum of `MTH^β` is
  `MTH`: the inclusion `[e, A, v] ↦ [(e, 1), A, v]` of the sheet `s = 1` is an isomorphism of
  spectra from the Thom spectrum of `ℝᵐ - V_m` over the orbit space of `EĤ_{m+1}` under the
  kernel `H_m` of the sign, under these isomorphisms the underlying maps of the equivariant
  stabilisation maps are the stabilisation maps of the sequence (7.6), and the colimit of that
  sequence is isomorphic to the underlying spectrum of `MTH^β`.
* The tower `Σᵐ MTH_m` formed with the universal bundles of the groups `H_m` maps to the
  underlying spectra: a homomorphism `j : H_m → Ĥ_m` over `A ↦ (1, A)` gives the map
  `[e, A, v] ↦ [(î_m j e, 1), A, v]`, injective on every space; for homomorphisms compatible with
  the inclusions these maps commute with the stabilisation maps of the two towers and induce a
  map from `MTH` to the underlying spectrum of `MTH^β`. For the tower of orthogonal groups
  `A ↦ (diag(A, I₃), (1, A))` are such homomorphisms. The spectrum formed with the universal
  bundle of `Ĥ_m` instead of that of `Ĥ_{m+1}` maps to `Σᵐ MTH_m^β` equivariantly, by
  `[(e, s), A, v] ↦ [(î_m e, s), A, v]`.
-/

namespace SymmetryType.StabilizationSanity

open Matrix CategoryTheory StiefelThom SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-! ### The spectra `Σᵐ MTH_m^β` and their involution -/

/-- The disc bundle over `EĤ_{m+1} × {±1} × V_m(ℝ^{q+m})`, `m = n + k`, whose orbit space under
`Ĥ_m`, with the vectors of length one collapsed, is the `q`-th space of `Σᵐ MTH_m^β`. -/
abbrev TowerDisc (k q : ℕ) : Type :=
  Disc (ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom) true q
    (n + k) (n + k)

/-- The class `[(e, s), A, v]` in the `q`-th space of `Σᵐ MTH_m^β` of a point of the disc
bundle. -/
noncomputable abbrev towerMk (k q : ℕ) (x : TowerDisc T k q) :
    (T.equivariantMadsenTillmannSuspension k).space q :=
  Space.mk (rotation (T.extendedRep k)) x

/-- Every point of the `q`-th space of `Σᵐ MTH_m^β` is the base point or a class
`[(e, s), A, v]`. -/
theorem equivariantMadsenTillmannSuspension_eq_base_or_eq_mk (k q : ℕ)
    (z : (T.equivariantMadsenTillmannSuspension k).space q) :
    z = (T.equivariantMadsenTillmannSuspension k).base q ∨ ∃ x, z = towerMk T k q x := by
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · exact Or.inr ⟨x, rfl⟩
  · exact Or.inl rfl

/-- A class `[(e, s), A, v]` is the base point exactly when `v` has length one. -/
theorem towerMk_eq_base_iff (k q : ℕ) (x : TowerDisc T k q) :
    towerMk T k q x = (T.equivariantMadsenTillmannSuspension k).base q ↔
      x.1.2.2 ⬝ᵥ x.1.2.2 = 1 :=
  Space.mk_eq_base_iff

/-- Two classes `[(e, s), A, v]` and `[(e', s'), A', v']` with `|v| < 1` are equal exactly when an
element `γ` of `Ĥ_m` takes one to the other: `e' = î_m(γ) e`, `s' = ε(γ) s`,
`A' = A ρ(γ)⁻¹` and `v' = v`, where `ρ̂_m(γ) = (ε(γ), ρ(γ))`. -/
theorem towerMk_eq_towerMk_iff (k q : ℕ) (x y : TowerDisc T k q)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    towerMk T k q x = towerMk T k q y ↔
      ∃ γ : T.extendedGroup k, y.1 = ((T.extendedIncl k γ • x.1.1.1,
        (T.extendedHom k γ).1 * x.1.1.2), x.1.2.1 * ((T.extendedHom k γ⁻¹).2 :
          Matrix (Fin (n + k)) (Fin (n + k)) ℝ), x.1.2.2) := by
  refine Space.mk_eq_mk_iff.trans ⟨?_, ?_⟩
  · rintro (⟨h, -⟩ | ⟨γ, rfl⟩)
    · exact absurd h hx
    · exact ⟨γ, rfl⟩
  · rintro ⟨γ, hγ⟩
    exact Or.inr ⟨γ, Subtype.ext hγ.symm⟩

/-- The element `g` of `{±1}` acts on `Σᵐ MTH_m^β` by `[(e, s), A, v] ↦ [(e, g s), A, v]`. -/
theorem equivariantMadsenTillmannSuspension_act_mk (k q : ℕ) (g : ℤˣ) (x : TowerDisc T k q) :
    ∃ y : TowerDisc T k q, y.1 = ((x.1.1.1, g * x.1.1.2), x.1.2) ∧
      (T.equivariantMadsenTillmannSuspension k).act q g (towerMk T k q x) = towerMk T k q y :=
  ⟨Disc.map (ReflectionJoin.translate _ _ g) x, rfl, rfl⟩

/-- The reflection acts on `Σᵐ MTH_m^β` through the extension `Ĥ_m` of `H_m`: for an element
`γ` of `Ĥ_m` that does not lie in `H_m`, that is, with `ρ̂_m(γ) = (-1, ρ(γ))`, it is
`[(e, s), A, v] ↦ [(î_m(γ) e, s), A ρ(γ)⁻¹, v]`, the action of `γ` on the universal bundle and
on the frames. -/
theorem equivariantMadsenTillmannSuspension_act_neg_one_mk (k q : ℕ) (γ : T.extendedGroup k)
    (hγ : (T.extendedHom k γ).1 = -1) (x : TowerDisc T k q) :
    ∃ y : TowerDisc T k q,
      y.1 = ((T.extendedIncl k γ • x.1.1.1, x.1.1.2),
        x.1.2.1 * ((T.extendedHom k γ⁻¹).2 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ), x.1.2.2) ∧
      (T.equivariantMadsenTillmannSuspension k).act q (-1) (towerMk T k q x) =
        towerMk T k q y := by
  refine ⟨Disc.smul (rotation (T.extendedRep k)) γ (Disc.map (ReflectionJoin.translate _ _ (-1)) x),
    Prod.ext (Prod.ext rfl ?_) rfl, (Space.mk_smul γ _).symm⟩
  change (T.extendedHom k γ).1 * (-1 * x.1.1.2) = x.1.1.2
  rw [hγ, neg_one_mul, neg_one_mul, neg_neg]

omit [NeZero n] in
/-- For `m ≥ 1` the group `Ĥ_m` has elements that are not in `H_m`: elements `γ` with
`ρ̂_m(γ) = (-1, ρ(γ))`, where `ρ(γ)` is a reflection. -/
theorem exists_extendedHom_fst_eq_neg_one (k : ℕ) (hm : 0 < n + k) :
    ∃ γ : T.extendedGroup k, (T.extendedHom k γ).1 = -1 := by
  let i : Fin (n + k) := ⟨0, hm⟩
  let d : Fin (n + k) → ℝ := Function.update 1 i (-1)
  have hd : ∀ j, d j * d j = 1 := fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp [d]
    · simp [d, Function.update_of_ne h]
  have hA : diagonal d ∈ orthogonalGroup (Fin (n + k)) ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    exact (congrArg diagonal (funext hd)).trans diagonal_one
  have hdet : (diagonal d).det = -1 := by
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  obtain ⟨γ, hγ⟩ := T.exists_extendedHom_eq k (-1) ⟨diagonal d, hA⟩ (by rw [hdet]; simp)
  exact ⟨γ, by rw [hγ]⟩

/-- The extension `Ĥ_m` of `H_m` by `{±1}` is split by a hyperplane reflection: for every
reflection `R` of `ℝᵐ`, and every orthogonal matrix `R` of determinant `-1`, the group `Ĥ_m` has
an element `γ` with `ρ̂_m(γ) = (-1, R)`; it is not in `H_m`, and the reflection of `Σᵐ MTH_m^β`
is its action on the universal bundle and on the frames. -/
theorem exists_extendedHom_eq_neg_one (k : ℕ) (R : orthogonalGroup (Fin (n + k)) ℝ)
    (hR : (R : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1) (q : ℕ) (x : TowerDisc T k q) :
    ∃ (γ : T.extendedGroup k) (y : TowerDisc T k q), T.extendedHom k γ = (-1, R) ∧
      y.1 = ((T.extendedIncl k γ • x.1.1.1, x.1.1.2),
        x.1.2.1 * ((R⁻¹ : orthogonalGroup (Fin (n + k)) ℝ) : Matrix (Fin (n + k)) (Fin (n + k)) ℝ),
          x.1.2.2) ∧
      (T.equivariantMadsenTillmannSuspension k).act q (-1) (towerMk T k q x) =
        towerMk T k q y := by
  obtain ⟨γ, hγ⟩ := T.exists_extendedHom_eq k (-1) R (by rw [hR]; simp)
  obtain ⟨y, hy, h⟩ := equivariantMadsenTillmannSuspension_act_neg_one_mk T k q γ (by rw [hγ]) x
  have h2 : (T.extendedHom k γ⁻¹).2 = R⁻¹ := by
    rw [map_inv, hγ]
    rfl
  exact ⟨γ, y, hγ, hy.trans (congrArg (fun M : orthogonalGroup (Fin (n + k)) ℝ =>
    ((T.extendedIncl k γ • x.1.1.1, x.1.1.2),
      x.1.2.1 * (M : Matrix (Fin (n + k)) (Fin (n + k)) ℝ), x.1.2.2)) h2), h⟩

/-- The reflection has no fixed point on `Σᵐ MTH_m^β` other than the base points: the group `Ĥ_m`
acts freely on the universal bundle of `Ĥ_{m+1}`, so that the involution of `BH_m^β` is free. -/
theorem equivariantMadsenTillmannSuspension_act_neg_one_eq_iff (k q : ℕ)
    (z : (T.equivariantMadsenTillmannSuspension k).space q) :
    (T.equivariantMadsenTillmannSuspension k).act q (-1) z = z ↔
      z = (T.equivariantMadsenTillmannSuspension k).base q := by
  constructor
  · intro h
    rcases equivariantMadsenTillmannSuspension_eq_base_or_eq_mk T k q z with rfl | ⟨x, rfl⟩
    · rfl
    · by_contra hne
      have hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1 := fun e => hne ((towerMk_eq_base_iff T k q x).2 e)
      have h' : towerMk T k q x =
          towerMk T k q (Disc.map (ReflectionJoin.translate _ _ (-1)) x) := h.symm
      obtain ⟨γ, hγ⟩ := (towerMk_eq_towerMk_iff T k q x _ hx).1 h'
      have e1 : T.extendedIncl k γ • x.1.1.1 = x.1.1.1 := (congrArg (fun d => d.1.1) hγ).symm
      have e2 : (T.extendedHom k γ).1 * x.1.1.2 = -1 * x.1.1.2 :=
        (congrArg (fun d => d.1.2) hγ).symm
      have hγ1 : γ = 1 := T.extendedIncl_injective k
        ((MilnorJoin.eq_one_of_smul_eq e1).trans (map_one _).symm)
      rw [hγ1, map_one, Prod.fst_one, one_mul] at e2
      rcases Int.units_eq_one_or x.1.1.2 with hs | hs <;> rw [hs] at e2 <;>
        exact absurd e2 (by decide)
  · rintro rfl
    exact (T.equivariantMadsenTillmannSuspension k).act_base q (-1)

/-- The bundle `Q_0` has rank zero: at the level `q = 0` a frame of `m` vectors of `ℝᵐ` has no
complement, so that the vector `v` of a class `[(e, s), A, v]` of the zeroth space of
`Σᵐ MTH_m^β` is zero, and no class is the base point. -/
theorem towerMk_zero_ne_base (k : ℕ) (x : TowerDisc T k 0) :
    x.1.2.2 = 0 ∧ towerMk T k 0 x ≠ (T.equivariantMadsenTillmannSuspension k).base 0 := by
  have h1 : x.1.2.1ᵀ * x.1.2.1 = 1 := x.2.1
  have h2 : x.1.2.1 * x.1.2.1ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.emptySum (Fin 0) (Fin (n + k))).symm).1 h1
  have h3 : x.1.2.1ᵀ *ᵥ x.1.2.2 = 0 := x.2.2.1 rfl
  have h0 : x.1.2.2 = 0 := by
    calc x.1.2.2 = (x.1.2.1 * x.1.2.1ᵀ) *ᵥ x.1.2.2 := by rw [h2, Matrix.one_mulVec]
      _ = x.1.2.1 *ᵥ (x.1.2.1ᵀ *ᵥ x.1.2.2) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h3, Matrix.mulVec_zero]
  refine ⟨h0, fun h => ?_⟩
  have h4 := (towerMk_eq_base_iff T k 0 x).1 h
  rw [h0] at h4
  simp at h4

/-- The base point of the zeroth space of `Σᵐ MTH_m^β` is an isolated point: the Thom space of
the bundle `Q_0`, of rank zero, is the orbit space of `EĤ_{m+1} × {±1} × O(m)` under `Ĥ_m` with
a base point added. In the zeroth space of the Thom spectrum of `V_m^β`, or of a trivial bundle
of rank `m ≥ 1`, the base point is a limit of classes `[(e, s), A, v]` with `|v| < 1`. -/
theorem isOpen_singleton_base_equivariantMadsenTillmannSuspension (k : ℕ) :
    IsOpen ({(T.equivariantMadsenTillmannSuspension k).base 0} :
      Set ((T.equivariantMadsenTillmannSuspension k).space 0)) := by
  have h : IsOpen ({(T.equivariantMadsenTillmannSuspension k).base 0} :
      Set ((T.equivariantMadsenTillmannSuspension k).space 0)) ↔
      IsOpen (Quotient.mk (setoid (rotation (T.extendedRep k))
        (ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom) true
        (n + k) 0) ⁻¹' {(T.equivariantMadsenTillmannSuspension k).base 0}) := Iff.rfl
  rw [h, isOpen_sum_iff]
  refine ⟨?_, isOpen_discrete _⟩
  have e : Sum.inl ⁻¹' (Quotient.mk (setoid (rotation (T.extendedRep k))
      (ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom) true
      (n + k) 0) ⁻¹' {(T.equivariantMadsenTillmannSuspension k).base 0}) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => (towerMk_zero_ne_base T k x).2 hx
  rw [e]
  exact isOpen_empty

/-- The spectrum `Σᵐ MTH_m^β` is one copy of the Thom spectrum over the orbits of `H_m`: every
class `[(e, s), A, v]` has a representative on the sheet `s = 1`, because the group `Ĥ_m` has
elements of sign `-1`, which exchange the two sheets of `EĤ_{m+1} × {±1}`. -/
theorem exists_towerMk_eq_sheet_one (k q : ℕ) (x : TowerDisc T k q) :
    ∃ y : TowerDisc T k q, y.1.1.2 = 1 ∧ towerMk T k q y = towerMk T k q x := by
  obtain ⟨γ, hγ⟩ := exists_extendedHom_fst_eq_neg_one T k (Nat.add_pos_left (NeZero.pos n) k)
  rcases Int.units_eq_one_or x.1.1.2 with hs | hs
  · exact ⟨x, hs, rfl⟩
  · refine ⟨Disc.smul (rotation (T.extendedRep k)) γ x, ?_, Space.mk_smul γ x⟩
    change (T.extendedHom k γ).1 * x.1.1.2 = 1
    rw [hγ, hs]
    rfl

/-- The equivariant stabilisation map `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β` is
`[(e, s), A, v] ↦ [(î_{m+1} e, s), (e₀, A), (v, 0)]` on the `q`-th spaces: the universal bundle
of `Ĥ_{m+1}` is mapped to that of `Ĥ_{m+2}`, the new coordinate vector is put in front of the
frame, and the vector gets the coordinate `0`. -/
theorem equivariantSuspensionMap_app_mk (k q : ℕ) (x : TowerDisc T k q) :
    ∃ y : TowerDisc T (k + 1) q,
      y.1 = ((MilnorJoin.mapFun (T.extendedIncl (k + 1)) x.1.1.1, x.1.1.2),
        consFrame x.1.2.1, cons x.1.2.2 0) ∧
      (T.equivariantSuspensionMap k).hom.app q (towerMk T k q x) = towerMk T (k + 1) q y :=
  ⟨Disc.stab (ReflectionJoin.map _ _ _ _ (T.extendedEmbedding (k + 1)).toMonoidHom) x, rfl, rfl⟩

/-- The equivariant stabilisation maps preserve the length of the vectors: the image of
`[(e, s), A, v]` is a class with a vector of the same length. -/
theorem equivariantSuspensionMap_app_mk_dotProduct (k q : ℕ) (x : TowerDisc T k q) :
    ∃ y : TowerDisc T (k + 1) q, y.1.2.2 ⬝ᵥ y.1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 ∧
      (T.equivariantSuspensionMap k).hom.app q (towerMk T k q x) = towerMk T (k + 1) q y := by
  refine ⟨Disc.stab (ReflectionJoin.map _ _ _ _ (T.extendedEmbedding (k + 1)).toMonoidHom) x,
    ?_, rfl⟩
  exact (cons_dotProduct x.1.2.2 x.1.2.2 0 0).trans (by rw [mul_zero, add_zero])

/-- The equivariant stabilisation maps are injective on every space: a class `[(e, s), A, v]` is
determined by its image `[(î_{m+1} e, s), (e₀, A), (v, 0)]`, because an element of `Ĥ_{m+1}` that
fixes the new coordinate vector `e₀` lies in `Ĥ_m`. -/
theorem equivariantSuspensionMap_app_injective (k q : ℕ) :
    Function.Injective fun z : (T.equivariantMadsenTillmannSuspension k).space q =>
      (T.equivariantSuspensionMap k).hom.app q z :=
  Space.stab_injective_of_apply_zero (ρ := rotation (T.extendedRep k))
    (ρ' := rotation (T.extendedRep (k + 1))) (φ := T.extendedIncl k) (fun _ => rfl)
    (f := ReflectionJoin.map (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom
      (sign (T.extendedRep (k + 1))) (T.extendedEmbedding (k + 1)).toMonoidHom
      (T.extendedEmbedding (k + 1)).toMonoidHom)
    (ReflectionJoin.map_smul (fun _ => rfl) (fun _ => rfl))
    (fun p p' h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (MilnorJoin.mapFun_injective (T.extendedIncl_injective (k + 1)) h1) h2)
    fun γ' h => MonoidHom.mem_range.1 ((T.isSphereQuotient_extendedIncl k).mem_range γ' h)

/-! ### The spectrum `MTH^β` and the maps to it -/

/-- The maps `Σᵐ MTH_m^β → MTH^β` are compatible with the equivariant stabilisation maps: a
theory on `Σᵐ MTH_m^β` that is the restriction of one on `MTH^β` is also the restriction of one
on `Σᵐ⁺¹ MTH_{m+1}^β`. -/
theorem equivariantSuspensionMap_comp_toEquivariantMadsenTillmann (k : ℕ) :
    T.equivariantSuspensionMap k ≫ T.toEquivariantMadsenTillmann (k + 1) =
      T.toEquivariantMadsenTillmann k :=
  GSpectrum.colimitIncl_comp _ _ k

/-- The spectrum `MTH^β` is the colimit of the sequence of the spectra `Σᵐ MTH_m^β`: a family of
equivariant maps `Σᵐ MTH_m^β → Y` that is compatible with the stabilisation maps is the family
of restrictions of exactly one equivariant map `MTH^β → Y`. -/
theorem existsUnique_toEquivariantMadsenTillmann_comp {Y : GSpectrum.{0} ℤˣ}
    (g : ∀ k, T.equivariantMadsenTillmannSuspension k ⟶ Y)
    (hg : ∀ k, T.equivariantSuspensionMap k ≫ g (k + 1) = g k) :
    ∃! a : T.equivariantMadsenTillmann ⟶ Y, ∀ k, T.toEquivariantMadsenTillmann k ≫ a = g k :=
  ⟨GSpectrum.colimitDesc _ _ g hg, GSpectrum.colimitIncl_desc _ _ g hg, fun _ hb =>
    GSpectrum.colimit_hom_ext _ _ fun k =>
      (hb k).trans (GSpectrum.colimitIncl_desc _ _ g hg k).symm⟩

/-- Every point of a space of `MTH^β` comes from a space of some `Σᵐ MTH_m^β`. -/
theorem exists_toEquivariantMadsenTillmann_app_eq (q : ℕ)
    (z : T.equivariantMadsenTillmann.space q) :
    ∃ (k : ℕ) (x : (T.equivariantMadsenTillmannSuspension k).space q),
      (T.toEquivariantMadsenTillmann k).hom.app q x = z :=
  GSpectrum.exists_colimitIncl_app_eq _ _ q z

/-- The maps `Σᵐ MTH_m^β → MTH^β` are injective on every space: the stabilisation maps are
injective, so that the colimit identifies no two points of a stage and each space of `MTH^β` is
the increasing union of the spaces of the spectra `Σᵐ MTH_m^β`. -/
theorem toEquivariantMadsenTillmann_app_injective (k q : ℕ) :
    Function.Injective ((T.toEquivariantMadsenTillmann k).hom.app q) :=
  GSpectrum.colimitIncl_app_injective _ _ q (fun m => equivariantSuspensionMap_app_injective T m q)
    k

/-- A point of `Σᵐ⁺¹ MTH_{m+1}^β` and a point of `Σᵐ MTH_m^β` have the same class in `MTH^β`
exactly when the first is the image of the second under the equivariant stabilisation map: the
colimit identifies the points of two consecutive stages along that map, and no others. -/
theorem toEquivariantMadsenTillmann_succ_app_eq_iff (k q : ℕ)
    (z : (T.equivariantMadsenTillmannSuspension k).space q)
    (w : (T.equivariantMadsenTillmannSuspension (k + 1)).space q) :
    (T.toEquivariantMadsenTillmann (k + 1)).hom.app q w =
        (T.toEquivariantMadsenTillmann k).hom.app q z ↔
      w = (T.equivariantSuspensionMap k).hom.app q z :=
  SequentialSpectrum.colimitIncl_succ_app_eq_iff
    (fun m => (T.equivariantMadsenTillmannSuspension m).toSequentialSpectrum)
    (fun m => (T.equivariantSuspensionMap m).hom) q
    (fun m => equivariantSuspensionMap_app_injective T m q) k z w

/-- The underlying spectrum of `MTH^β` is the colimit of the underlying spectra of the
`Σᵐ MTH_m^β` along the underlying stabilisation maps. -/
theorem equivariantMadsenTillmann_toSequentialSpectrum :
    T.equivariantMadsenTillmann.toSequentialSpectrum =
      SequentialSpectrum.colimit
        (fun k => (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum)
        fun k => (T.equivariantSuspensionMap k).hom :=
  rfl

/-- The map `Σᵐ MTH_m^β → MTH^β` is the map of the stage to that colimit: it keeps the sign `s` of
a class `[(e, s), A, v]`. -/
theorem toEquivariantMadsenTillmann_app (k q : ℕ)
    (z : (T.equivariantMadsenTillmannSuspension k).space q) :
    (T.toEquivariantMadsenTillmann k).hom.app q z =
      (SequentialSpectrum.colimitIncl
        (fun k => (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum)
        (fun k => (T.equivariantSuspensionMap k).hom) k).app q z :=
  rfl

/-- The reflection of `MTH^β` is induced by the reflections of the spectra `Σᵐ MTH_m^β`: on the
image of `[(e, s), A, v]` it changes the sign `s`. -/
theorem equivariantMadsenTillmann_act_app_mk (k q : ℕ) (g : ℤˣ) (x : TowerDisc T k q) :
    ∃ y : TowerDisc T k q, y.1 = ((x.1.1.1, g * x.1.1.2), x.1.2) ∧
      T.equivariantMadsenTillmann.act q g
          ((T.toEquivariantMadsenTillmann k).hom.app q (towerMk T k q x)) =
        (T.toEquivariantMadsenTillmann k).hom.app q (towerMk T k q y) :=
  ⟨Disc.map (ReflectionJoin.translate _ _ g) x, rfl, rfl⟩

/-- The length of the vectors is defined on the spaces of `MTH^β`: there is a continuous function
on the `q`-th space whose value at the image of the class `[(e, s), A, v]` of any
`Σᵐ MTH_m^β` is `|v|²`, and whose value at the base point is `1`. In particular the maps
`Σᵐ MTH_m^β → MTH^β` are not constant. -/
theorem exists_sqNorm (q : ℕ) :
    ∃ N : T.equivariantMadsenTillmann.space q → ℝ, Continuous N ∧
      N (T.equivariantMadsenTillmann.base q) = 1 ∧ ∀ (k : ℕ) (x : TowerDisc T k q),
        N ((T.toEquivariantMadsenTillmann k).hom.app q (towerMk T k q x)) = x.1.2.2 ⬝ᵥ x.1.2.2 := by
  have hc (k : ℕ) : Continuous (Space.normSq (rotation (T.extendedRep k)) :
      (T.equivariantMadsenTillmannSuspension k).space q → ℝ) := by
    have hv : Continuous fun x : TowerDisc T k q => x.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    exact continuous_quot_lift _ (Continuous.sumElim (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hv).mul ((continuous_apply i).comp hv)) continuous_const)
  refine ⟨Quot.lift (fun a : Σ k, (T.equivariantMadsenTillmannSuspension k).space q =>
    Space.normSq (rotation (T.extendedRep a.1)) a.2) ?_,
    continuous_quot_lift _ (continuous_sigma hc), rfl, fun k x => rfl⟩
  rintro a _ rfl
  exact (Space.normSq_stab (ρ := rotation (T.extendedRep a.1))
    (ρ' := rotation (T.extendedRep (a.1 + 1))) (φ := T.extendedIncl a.1) (fun _ => rfl)
    (f := ReflectionJoin.map _ _ _ _ (T.extendedEmbedding (a.1 + 1)).toMonoidHom)
    (ReflectionJoin.map_smul (ι := T.extendedIncl a.1) (fun _ => rfl) (fun _ => rfl)) a.2).symm

/-- The maps `Σᵐ MTH_m^β → MTH^β` take only the base point to the base point. -/
theorem toEquivariantMadsenTillmann_app_eq_base_iff (k q : ℕ)
    (z : (T.equivariantMadsenTillmannSuspension k).space q) :
    (T.toEquivariantMadsenTillmann k).hom.app q z = T.equivariantMadsenTillmann.base q ↔
      z = (T.equivariantMadsenTillmannSuspension k).base q := by
  constructor
  · intro h
    obtain ⟨N, -, hN1, hN⟩ := exists_sqNorm T q
    rcases equivariantMadsenTillmannSuspension_eq_base_or_eq_mk T k q z with rfl | ⟨x, rfl⟩
    · rfl
    · exact (towerMk_eq_base_iff T k q x).2 ((hN k x).symm.trans ((congrArg N h).trans hN1))
  · rintro rfl
    exact (T.toEquivariantMadsenTillmann k).hom.app_base q

/-! ### The restriction maps -/

/-- The restriction map takes the class of an equivariant map `a : MTH^β → Y` to the class of
its restriction to `Σᵐ MTH_m^β`, the composite of `a` with the map `Σᵐ MTH_m^β → MTH^β`. -/
theorem equivariantRestriction_map (k : ℕ) {Y : GSpectrum.{0} ℤˣ}
    (a : T.equivariantMadsenTillmann ⟶ Y) :
    T.equivariantRestriction k Y ((GSpectrum.toBorelHomotopyCategory ℤˣ).map a) =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.toEquivariantMadsenTillmann k ≫ a) :=
  ((GSpectrum.toBorelHomotopyCategory ℤˣ).map_comp _ _).symm

/-- The restriction maps are compatible with the sequence of equivariant stabilisation maps:
the restriction to `Σᵐ MTH_m^β` of a class on `MTH^β` is its restriction to
`Σᵐ⁺¹ MTH_{m+1}^β`, restricted along the stabilisation map
`Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β`. A stable theory extends over every later stage. -/
theorem map_equivariantSuspensionMap_comp_equivariantRestriction (k : ℕ) (Y : GSpectrum.{0} ℤˣ)
    (φ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann Y) :
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.equivariantSuspensionMap k) ≫
        T.equivariantRestriction (k + 1) Y φ =
      T.equivariantRestriction k Y φ := by
  change _ ≫ _ ≫ φ = _ ≫ φ
  rw [← Category.assoc, ← Functor.map_comp,
    equivariantSuspensionMap_comp_toEquivariantMadsenTillmann]

/-- The restriction map is natural in the target: it commutes with the composition with a class
of maps `Y → Y'` of Borel `ℤ/2`-spectra. -/
theorem equivariantRestriction_comp (k : ℕ) {Y Y' : GSpectrum.{0} ℤˣ}
    (φ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann Y)
    (g : GSpectrum.BorelHomotopyClasses Y Y') :
    T.equivariantRestriction k Y' (φ ≫ g) = T.equivariantRestriction k Y φ ≫ g :=
  (Category.assoc _ _ _).symm

/-- The restriction map is a homomorphism of the abelian groups of classes of maps of Borel
`ℤ/2`-spectra, as in Example 7.35 of Freed–Hopkins, where it is an inclusion of infinite cyclic
groups: it takes sums to sums. -/
theorem equivariantRestriction_add (k : ℕ) (Y : GSpectrum.{0} ℤˣ)
    (φ ψ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann Y) :
    T.equivariantRestriction k Y (φ + ψ) =
      T.equivariantRestriction k Y φ + T.equivariantRestriction k Y ψ :=
  Preadditive.comp_add _ _ _ _ _ _

/-- The restriction map takes the zero class to the zero class. -/
theorem equivariantRestriction_zero (k : ℕ) (Y : GSpectrum.{0} ℤˣ) :
    T.equivariantRestriction k Y 0 = 0 :=
  Limits.comp_zero

/-- The restriction of the class of the identity of `MTH^β` is the class of the map
`Σᵐ MTH_m^β → MTH^β`, and every restricted class is its composite with a class on `MTH^β`. -/
theorem equivariantRestriction_eq_comp (k : ℕ) (Y : GSpectrum.{0} ℤˣ)
    (φ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann Y) :
    T.equivariantRestriction k Y φ =
      T.equivariantRestriction k T.equivariantMadsenTillmann (𝟙 _) ≫ φ := by
  change _ ≫ φ = (_ ≫ 𝟙 _) ≫ φ
  rw [Category.comp_id]

/-! ### The universal family of spheres -/

/-- The universal family of `m`-spheres bounds the universal family of discs: its collapse
`Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β`, followed by the stabilisation map to `Σᵐ⁺¹ MTH_{m+1}^β`, is
the zero class of maps of Borel `ℤ/2`-spectra. -/
theorem map_sphereFamily_comp_equivariantSuspensionMap (k : ℕ) :
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k ≫ T.equivariantSuspensionMap k) =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map 0 :=
  haveI := T.compactSpace_extendedGroup (k + 1)
  GSpectrum.sphereFamily_comp_madsenTillmannStabilization (T.extendedRep k) (T.extendedRep (k + 1))
    (T.extendedEmbedding k) (T.extendedEmbedding (k + 1)) (T.isSphereQuotient_extendedIncl k)
    (fun _ => rfl) (T.surjective_sign_extendedHom_succ k)

/-- A restricted class is trivial on the universal family of spheres: the collapse map
`Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β` of the family, followed by the restriction to `Σᵐ MTH_m^β` of a
class on `MTH^β`, is the zero class. This is the first obstruction of Theorem 7.30 of
Freed–Hopkins: a stable theory is trivial on the fibre of the first stabilisation map. -/
theorem map_sphereFamily_comp_equivariantRestriction (k : ℕ) (Y : GSpectrum.{0} ℤˣ)
    (φ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann Y) :
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫
        T.equivariantRestriction k Y φ = 0 := by
  rw [← map_equivariantSuspensionMap_comp_equivariantRestriction T k Y φ, ← Category.assoc,
    ← Functor.map_comp, map_sphereFamily_comp_equivariantSuspensionMap T k, Functor.map_zero,
    Limits.zero_comp]

/-! ### The towers of orthogonal and of special orthogonal groups -/

/-- For the tower of orthogonal groups `O(m)`, the extended group `Ĥ_m` contains an element `γ`
with `ρ̂_m(γ) = (-1, 1)`: the matrix `diag(1, -I₃)` of `O(m + 3)`. -/
theorem full_exists_extendedHom_eq (n k : ℕ) :
    ∃ γ : (Stabilization.full n).extendedGroup k,
      (Stabilization.full n).extendedHom k γ = (-1, 1) :=
  ⟨⟨(signBlock (n + k) (-1, 1), (-1, 1)), rfl⟩, rfl⟩

/-- For the tower of orthogonal groups the reflection of `Σᵐ MTO_m^β` does not change the
frames: it is `[(e, s), A, v] ↦ [(î_m(γ) e, s), A, v]` for an element `γ` of `Ĥ_m`, which acts
on the universal bundle alone. -/
theorem full_act_neg_one_mk (n k : ℕ) [NeZero n] :
    ∃ γ : (Stabilization.full n).extendedGroup k, ∀ (q : ℕ)
      (x : TowerDisc (Stabilization.full n) k q), ∃ y : TowerDisc (Stabilization.full n) k q,
        y.1 = (((Stabilization.full n).extendedIncl k γ • x.1.1.1, x.1.1.2), x.1.2) ∧
          ((Stabilization.full n).equivariantMadsenTillmannSuspension k).act q (-1)
            (towerMk (Stabilization.full n) k q x) = towerMk (Stabilization.full n) k q y := by
  obtain ⟨γ, hγ⟩ := full_exists_extendedHom_eq n k
  refine ⟨γ, fun q x => ?_⟩
  obtain ⟨y, hy, h⟩ := equivariantMadsenTillmannSuspension_act_neg_one_mk
    (Stabilization.full n) k q γ (by rw [hγ]) x
  refine ⟨y, hy.trans (Prod.ext rfl (Prod.ext ?_ rfl)), h⟩
  have h1 : (Stabilization.full n).extendedHom k γ⁻¹ = (-1, 1) := by
    rw [map_inv, hγ]
    exact Prod.ext (Int.units_inv_eq_self (-1)) inv_one
  change x.1.2.1 * (((Stabilization.full n).extendedHom k γ⁻¹).2 :
    Matrix (Fin (n + k)) (Fin (n + k)) ℝ) = x.1.2.1
  rw [h1]
  exact Matrix.mul_one _

/-- For the tower of special orthogonal groups `SO(m)`, the sign of an element of the extended
group `Ĥ_m` is the determinant of its rotation: the elements that are not in `SO(m)` reverse the
orientation, so that the reflection of `Σᵐ MTSO_m^β` reverses the orientation of the frames. -/
theorem special_extendedHom_fst_eq_det (n k : ℕ) (γ : (Stabilization.special n).extendedGroup k) :
    ((((Stabilization.special n).extendedHom k γ).1 : ℤ) : ℝ) =
      (((Stabilization.special n).extendedHom k γ).2 :
        Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det := by
  have h1 : ((Stabilization.special n).ρ (k + 3) γ.1.1 :
      Matrix (Fin (n + (k + 3))) (Fin (n + (k + 3))) ℝ).det = 1 :=
    (mem_specialOrthogonalGroup_iff.1 γ.1.1.2).2
  have hγ : (Stabilization.special n).ρ (k + 3) γ.1.1 = signBlock (n + k) γ.1.2 := γ.2
  have h2 := congrArg (fun M : orthogonalGroup (Fin (n + k + 3)) ℝ =>
    (M : Matrix (Fin (n + k + 3)) (Fin (n + k + 3)) ℝ).det) hγ
  simp only [coe_signBlock, det_blockDiagThree] at h2
  have h3 : (((Stabilization.special n).extendedHom k γ).2 :
      Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det * ((γ.1.2.1 : ℤ) : ℝ) ^ 3 = 1 := h2.symm.trans h1
  change ((γ.1.2.1 : ℤ) : ℝ) = _
  rcases Int.units_eq_one_or γ.1.2.1 with h | h <;> rw [h] at h3 ⊢ <;> push_cast at h3 ⊢ <;>
    linarith

/-- For the tower of special orthogonal groups `SO(m)`, where `Ĥ_m` is `O(m)` by the table (3.33)
of Freed–Hopkins, the reflection of `Σᵐ MTSO_m^β` reverses the orientation of the frames: for an
element `γ` of `Ĥ_m` whose rotation `ρ(γ)` has determinant `-1` it is
`[(e, s), A, v] ↦ [(î_m(γ) e, s), A ρ(γ)⁻¹, v]`, and the frame `A ρ(γ)⁻¹` differs from `A` by a
matrix of determinant `-1`. -/
theorem special_act_neg_one_mk (n k : ℕ) [NeZero n]
    (γ : (Stabilization.special n).extendedGroup k)
    (hγ : (((Stabilization.special n).extendedHom k γ).2 :
      Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1) (q : ℕ)
    (x : TowerDisc (Stabilization.special n) k q) :
    ∃ y : TowerDisc (Stabilization.special n) k q,
      y.1 = (((Stabilization.special n).extendedIncl k γ • x.1.1.1, x.1.1.2),
        x.1.2.1 * (((Stabilization.special n).extendedHom k γ⁻¹).2 :
          Matrix (Fin (n + k)) (Fin (n + k)) ℝ), x.1.2.2) ∧
      (((Stabilization.special n).extendedHom k γ⁻¹).2 :
        Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1 ∧
      ((Stabilization.special n).equivariantMadsenTillmannSuspension k).act q (-1)
        (towerMk (Stabilization.special n) k q x) = towerMk (Stabilization.special n) k q y := by
  have h1 : ((Stabilization.special n).extendedHom k γ).1 = -1 := by
    have h := special_extendedHom_fst_eq_det n k γ
    rw [hγ] at h
    rcases Int.units_eq_one_or ((Stabilization.special n).extendedHom k γ).1 with h' | h'
    · rw [h'] at h
      norm_num at h
    · exact h'
  obtain ⟨y, hy, h⟩ := equivariantMadsenTillmannSuspension_act_neg_one_mk
    (Stabilization.special n) k q γ h1 x
  refine ⟨y, hy, ?_, h⟩
  have h2 : ((Stabilization.special n).extendedHom k γ⁻¹).1 = -1 := by
    rw [map_inv, Prod.fst_inv, h1]
    exact Int.units_inv_eq_self (-1)
  rw [← special_extendedHom_fst_eq_det n k γ⁻¹, h2]
  norm_num

/-- In dimension `0` the group `Ĥ_0` of the pullback (3.19) need not be an extension of `H_0` by
`{±1}`: for the special orthogonal groups every element of `Ĥ_0` has the sign `1`, since the
group `O(0)` has no reflection. The spectra `Σᵐ MTH_m^β` are therefore formed for a symmetry
type in dimension `n ≥ 1` only. -/
theorem special_zero_extendedHom_fst (γ : (Stabilization.special 0).extendedGroup 0) :
    ((Stabilization.special 0).extendedHom 0 γ).1 = 1 := by
  have hd : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.det = 1 := fun _ => Matrix.det_isEmpty
  have h0 := (special_extendedHom_fst_eq_det 0 0 γ).trans (hd _)
  rcases Int.units_eq_one_or ((Stabilization.special 0).extendedHom 0 γ).1 with h' | h'
  · exact h'
  · rw [h'] at h0
    norm_num at h0

/-! ### The underlying spectra -/

/-- The Thom spectrum `Σᵐ MTH_m`, `m = n + k`, in the model that `Σᵐ MTH_m^β` refines: the Thom
spectrum of `ℝᵐ - V_m` over the orbit space of `EĤ_{m+1}` under the kernel `H_m` of the sign
`ε : Ĥ_m → {±1}`, a model of `BH_m`. -/
noncomputable abbrev kernelTower (k : ℕ) : SequentialSpectrum.{0} :=
  kernelSpectrum (T.extendedRep k) (T.extendedEmbedding k)

/-- The stabilisation map `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}` of the sequence (7.6) of Freed–Hopkins in
this model: the map `[e, A, v] ↦ [î_{m+1} e, (e₀, A), (v, 0)]` of Thom spectra over the map of
the orbit spaces that the inclusion `H_m → H_{m+1}` of the kernels of the signs induces. -/
noncomputable abbrev kernelTowerMap (k : ℕ) : kernelTower T k ⟶ kernelTower T (k + 1) :=
  kernelStabilization (ρ₁ := T.extendedRep k) (φ₁ := T.extendedEmbedding k)
    (ρ₂ := T.extendedRep (k + 1)) (φ₂ := T.extendedEmbedding (k + 1)) (T.extendedIncl k)
    (T.extendedEmbedding (k + 1)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The inclusion `[e, A, v] ↦ [(e, 1), A, v]` of the sheet `s = 1`, a map of spectra from
`Σᵐ MTH_m` to the underlying spectrum of `Σᵐ MTH_m^β`. -/
noncomputable abbrev towerSheetOne (k : ℕ) :
    kernelTower T k ⟶ (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum :=
  sheetOne (T.extendedRep k) (T.extendedEmbedding k)

/-- The underlying spectrum of `Σᵐ MTH_m^β` is `Σᵐ MTH_m`: the inclusion of the sheet `s = 1` is
an isomorphism of spectra from the Thom spectrum of `ℝᵐ - V_m` over `EĤ_{m+1} / H_m`. -/
theorem isIso_towerSheetOne (k : ℕ) : IsIso (towerSheetOne T k) := by
  obtain ⟨γ, hγ⟩ := exists_extendedHom_fst_eq_neg_one T k (Nat.add_pos_left (NeZero.pos n) k)
  exact isIso_sheetOne (T.extendedRep k) (T.extendedEmbedding k) hγ

/-- The inclusion of the sheet `s = 1` is `[e, A, v] ↦ [(e, 1), A, v]` on the `q`-th spaces. -/
theorem towerSheetOne_app_kernelMk (k q : ℕ)
    (x : Disc (MilnorJoin (T.extendedGroup (k + 1))) true q (n + k) (n + k)) :
    ∃ y : TowerDisc T k q, y.1 = ((x.1.1, 1), x.1.2) ∧
      (towerSheetOne T k).app q (kernelMk (T.extendedRep k) (T.extendedEmbedding k) q x) =
        towerMk T k q y :=
  sheetOne_app_kernelMk (T.extendedRep k) (T.extendedEmbedding k) q x

/-- The underlying maps of the equivariant stabilisation maps are the stabilisation maps of the
sequence (7.6): under the isomorphisms of `Σᵐ MTH_m` and `Σᵐ⁺¹ MTH_{m+1}` with the underlying
spectra, the map of spectra under `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β` is the stabilisation map
`Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}`. -/
theorem towerSheetOne_comp_equivariantSuspensionMap (k : ℕ) :
    towerSheetOne T k ≫ (T.equivariantSuspensionMap k).hom =
      kernelTowerMap T k ≫ towerSheetOne T (k + 1) :=
  sheetOne_comp_madsenTillmannStabilization (ρ₁ := T.extendedRep k)
    (φ₁ := T.extendedEmbedding k) (ρ₂ := T.extendedRep (k + 1))
    (φ₂ := T.extendedEmbedding (k + 1)) (T.extendedIncl k) (T.extendedEmbedding (k + 1))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The underlying spectrum of `MTH^β` is `MTH`: it is isomorphic to the colimit of the sequence
`Σⁿ MTH_n → Σⁿ⁺¹ MTH_{n+1} → ⋯` of stabilisation maps (7.6), by an isomorphism that restricts to
the inclusion of the sheet `s = 1` on every stage. -/
theorem exists_iso_colimit_kernelTower :
    ∃ e : SequentialSpectrum.colimit (kernelTower T) (kernelTowerMap T) ≅
        T.equivariantMadsenTillmann.toSequentialSpectrum,
      ∀ k, SequentialSpectrum.colimitIncl (kernelTower T) (kernelTowerMap T) k ≫ e.hom =
        towerSheetOne T k ≫ (T.toEquivariantMadsenTillmann k).hom :=
  GSpectrum.exists_iso_colimit_toSequentialSpectrum T.equivariantMadsenTillmannSuspension
    T.equivariantSuspensionMap (kernelTowerMap T)
    (fun k => haveI := isIso_towerSheetOne T k; asIso (towerSheetOne T k))
    (towerSheetOne_comp_equivariantSuspensionMap T)

/-! ### The comparison with the tower `Σᵐ MTH_m` -/

/-- The disc bundle over `EH_m × V_m(ℝ^{q+m})`, `m = n + k`, whose orbit space under `H_m`, with
the vectors of length one collapsed, is the `q`-th space of `Σᵐ MTH_m`. -/
abbrev PlainDisc (k q : ℕ) : Type :=
  Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)

/-- The underlying spectrum of `Σᵐ MTH_m^β` contains `Σᵐ MTH_m`. Some homomorphism
`j : H_m → Ĥ_m` lies over `A ↦ (1, A)`, and `[e, A, v] ↦ [(î_m j e, 1), A, v]` is a map of
spectra from `Σᵐ MTH_m` to the underlying spectrum of `Σᵐ MTH_m^β`: the universal bundle of
`H_m` goes to that of `Ĥ_{m+1}` through `î_m ∘ j`, the sign is `1`, and frames and vectors are
kept. It is injective on every space. -/
theorem exists_hom_toSequentialSpectrum_equivariantMadsenTillmannSuspension (k : ℕ) :
    ∃ (j : T.group k →* T.extendedGroup k)
      (c : T.madsenTillmannSuspension k ⟶
        (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum),
      (∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) ∧
        (∀ (q : ℕ) (x : PlainDisc T k q), ∃ y : TowerDisc T k q,
          y.1 = ((MilnorJoin.mapFun ((T.extendedIncl k).comp j) x.1.1, 1), x.1.2) ∧
            c.app q (Space.mk (T.ρ k) x) = towerMk T k q y) ∧
          ∀ q, Function.Injective (c.app q) := by
  obtain ⟨j, hinj, hjc, hj, hker⟩ := T.exists_extendedGroup_hom k
  exact ⟨j, T.towerComparison k j hj hjc, hj,
    fun _ x => ⟨Disc.map (T.comparisonFun k j) x, rfl, rfl⟩,
    fun q => T.towerComparison_app_injective k q j hj hjc hinj hker⟩

/-- The underlying spectrum of `Σᵐ MTH_m^β` is `Σᵐ MTH_m` up to weak equivalence: the map
`[e, A, v] ↦ [(î_m j e, 1), A, v]` of a homomorphism `j` that identifies `H_m` with the kernel of
the sign induces isomorphisms of all homotopy groups, from the spectrum formed with the universal
bundle of `H_m` to that formed with the universal bundle of `Ĥ_{m+1}`. -/
theorem exists_weakEquivalence_madsenTillmannSuspension (k : ℕ) :
    ∃ (j : T.group k →* T.extendedGroup k)
      (c : T.madsenTillmannSuspension k ⟶
        (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum),
      (∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) ∧
        (∀ (q : ℕ) (x : PlainDisc T k q), ∃ y : TowerDisc T k q,
          y.1 = ((MilnorJoin.mapFun ((T.extendedIncl k).comp j) x.1.1, 1), x.1.2) ∧
            c.app q (Space.mk (T.ρ k) x) = towerMk T k q y) ∧
          SequentialSpectrum.weakEquivalences c := by
  obtain ⟨j, hinj, hjc, hj, hker⟩ := T.exists_extendedGroup_hom k
  refine ⟨j, T.towerComparison k j hj hjc, hj,
    fun _ x => ⟨Disc.map (T.comparisonFun k j) x, rfl, rfl⟩, ?_⟩
  obtain ⟨r, hr⟩ := T.exists_joinRetraction k
  have := T.t2Space_extendedGroup k
  obtain ⟨R, hR⟩ := exists_map_of_kernel (T.extendedIncl k) r hr (sign (T.extendedRep k))
    (continuous_fst.comp (T.continuous_extendedHom k)) j hjc hinj
    (fun h => congrArg Prod.fst (hj h)) hker
  let K := (sign (T.extendedRep k)).ker
  let jK : T.group k →* K := j.codRestrict K fun h => congrArg Prod.fst (hj h)
  let eK : T.group k ≃* K := MulEquiv.ofBijective jK
    ⟨fun a b h => hinj (congrArg Subtype.val h),
      fun g => (hker g.1 g.2).imp fun h e => Subtype.ext e⟩
  let : MulAction K (MilnorJoin.Point (T.extendedGroup (k + 1))) :=
    MulAction.compHom (MilnorJoin.Point (T.extendedGroup (k + 1)))
      ((T.extendedIncl k).comp K.subtype)
  have hf : ∀ h (p : MilnorJoin.Point (T.group k)),
      MilnorJoin.mapFun ((T.extendedIncl k).comp j) (h • p) =
        eK.toMonoidHom h • MilnorJoin.mapFun ((T.extendedIncl k).comp j) p := fun h p =>
    MilnorJoin.mapFun_smul _ h p
  have hg : ∀ (g : K) (p : MilnorJoin.Point (T.extendedGroup (k + 1))),
      R (g • p) = eK.symm.toMonoidHom g • R p := fun g p => by
    have h1 : j (eK.symm g) = g.1 := congrArg Subtype.val (eK.apply_symm_apply g)
    have h2 := hR (eK.symm g) p
    rw [h1] at h2
    exact h2
  have hc : T.towerComparison k j hj hjc =
      (spectrumMap (ρ := T.ρ k) (ρ' := (rotation (T.extendedRep k)).comp K.subtype)
        (φ := eK.toMonoidHom) (fun h => congrArg Prod.snd (hj h)) hf
        (MilnorJoin.continuous_mapFun ((T.continuous_extendedIncl k).comp hjc)) true :
        T.madsenTillmannSuspension k ⟶ kernelTower T k) ≫ towerSheetOne T k := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [hc]
  exact MorphismProperty.comp_mem _ _ _
    (weakEquivalences_spectrumMap_of_join (MonoidHom.id (T.group k)) (fun _ _ => rfl)
      ((T.extendedIncl k).comp K.subtype) (fun _ _ => rfl) (ψ := eK.symm.toMonoidHom)
      eK.symm_apply_apply eK.apply_symm_apply _ _ _ hg R.continuous true)
    (@SequentialSpectrum.weakEquivalences_of_isIso _ _ (towerSheetOne T k)
      (isIso_towerSheetOne T k))

/-- The underlying maps of the equivariant stabilisation maps are the stabilisation maps of the
tower `Σᵐ MTH_m`: for continuous homomorphisms `j : H_m → Ĥ_m` and `j' : H_{m+1} → Ĥ_{m+1}` over
`A ↦ (1, A)` with `j' ∘ i_m = î_m ∘ j`, the maps `[e, A, v] ↦ [(î j e, 1), A, v]` from
`Σᵐ MTH_m` and `Σᵐ⁺¹ MTH_{m+1}` to the underlying spectra of `Σᵐ MTH_m^β` and
`Σᵐ⁺¹ MTH_{m+1}^β` commute with the stabilisation maps of the two towers. -/
theorem exists_suspensionMap_comp_eq_comp_equivariantSuspensionMap (k : ℕ)
    (j : T.group k →* T.extendedGroup k) (j' : T.group (k + 1) →* T.extendedGroup (k + 1))
    (hj : ∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) (hjc : Continuous j)
    (hj' : ∀ h, T.extendedHom (k + 1) (j' h) = (1, T.ρ (k + 1) h)) (hjc' : Continuous j')
    (hcomp : ∀ h, j' (T.incl k h) = T.extendedIncl k (j h)) :
    ∃ (c : T.madsenTillmannSuspension k ⟶
        (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum)
      (c' : T.madsenTillmannSuspension (k + 1) ⟶
        (T.equivariantMadsenTillmannSuspension (k + 1)).toSequentialSpectrum),
      (∀ (q : ℕ) (x : PlainDisc T k q), ∃ y : TowerDisc T k q,
        y.1 = ((MilnorJoin.mapFun ((T.extendedIncl k).comp j) x.1.1, 1), x.1.2) ∧
          c.app q (Space.mk (T.ρ k) x) = towerMk T k q y) ∧
        (∀ (q : ℕ) (x : PlainDisc T (k + 1) q), ∃ y : TowerDisc T (k + 1) q,
          y.1 = ((MilnorJoin.mapFun ((T.extendedIncl (k + 1)).comp j') x.1.1, 1), x.1.2) ∧
            c'.app q (Space.mk (T.ρ (k + 1)) x) = towerMk T (k + 1) q y) ∧
          T.suspensionMap k ≫ c' = c ≫ (T.equivariantSuspensionMap k).hom :=
  ⟨T.towerComparison k j hj hjc, T.towerComparison (k + 1) j' hj' hjc',
    fun _ x => ⟨Disc.map (T.comparisonFun k j) x, rfl, rfl⟩,
    fun _ x => ⟨Disc.map (T.comparisonFun (k + 1) j') x, rfl, rfl⟩,
    T.suspensionMap_comp_towerComparison k j hj hjc j' hj' hjc' hcomp⟩

/-- The underlying spectrum of `MTH^β` receives the stable spectrum `MTH`: for a family of
continuous homomorphisms `j_m : H_m → Ĥ_m` over `A ↦ (1, A)` with `j_{m+1} ∘ i_m = î_m ∘ j_m`,
exactly one map of spectra from `MTH` to the underlying spectrum of `MTH^β` restricts, along the
maps `Σᵐ MTH_m → MTH`, to the maps `[e, A, v] ↦ [(î_m j_m e, 1), A, v]` followed by the
underlying maps of the maps `Σᵐ MTH_m^β → MTH^β`. -/
theorem existsUnique_stabilization_comp_eq_comp_toEquivariantMadsenTillmann
    (j : ∀ k, T.group k →* T.extendedGroup k)
    (hj : ∀ k h, T.extendedHom k (j k h) = (1, T.ρ k h)) (hjc : ∀ k, Continuous (j k))
    (hcomp : ∀ k h, j (k + 1) (T.incl k h) = T.extendedIncl k (j k h)) :
    ∃ c : ∀ k, T.madsenTillmannSuspension k ⟶
        (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum,
      (∀ (k q : ℕ) (x : PlainDisc T k q), ∃ y : TowerDisc T k q,
        y.1 = ((MilnorJoin.mapFun ((T.extendedIncl k).comp (j k)) x.1.1, 1), x.1.2) ∧
          (c k).app q (Space.mk (T.ρ k) x) = towerMk T k q y) ∧
        ∃! C : T.madsenTillmann ⟶ T.equivariantMadsenTillmann.toSequentialSpectrum,
          ∀ k, T.stabilization k ≫ C = c k ≫ (T.toEquivariantMadsenTillmann k).hom :=
  ⟨fun k => T.towerComparison k (j k) (hj k) (hjc k),
    fun k _ x => ⟨Disc.map (T.comparisonFun k (j k)) x, rfl, rfl⟩,
    T.stableComparison j hj hjc hcomp, fun _ => rfl, fun _ hC =>
      SequentialSpectrum.colimit_hom_ext _ _ fun k => hC k⟩

/-- For the tower of orthogonal groups the homomorphisms `A ↦ (diag(A, I₃), (1, A))` from `O(m)`
to `Ĥ_m` lie over `A ↦ (1, A)` and are compatible with the inclusions, so that `MTO` maps to
the underlying spectrum of `MTO^β`: the image in `MTO` of a class `[e, A, v]` of `Σᵐ MTO_m` goes
to the image in `MTO^β` of a class `[(e', 1), A, v]` of `Σᵐ MTO_m^β`, with the sign `1` and the
same frame and vector. -/
theorem full_exists_hom_toSequentialSpectrum_equivariantMadsenTillmann (n : ℕ) [NeZero n] :
    ∃ C : (Stabilization.full n).madsenTillmann ⟶
        (Stabilization.full n).equivariantMadsenTillmann.toSequentialSpectrum,
      ∀ (k q : ℕ) (x : PlainDisc (Stabilization.full n) k q),
        ∃ y : TowerDisc (Stabilization.full n) k q, y.1.1.2 = 1 ∧ y.1.2 = x.1.2 ∧
          C.app q (((Stabilization.full n).stabilization k).app q
              (Space.mk ((Stabilization.full n).ρ k) x)) =
            ((Stabilization.full n).toEquivariantMadsenTillmann k).hom.app q
              (towerMk (Stabilization.full n) k q y) :=
  ⟨(Stabilization.full n).stableComparison (fullSection n) (extendedHom_fullSection n)
      (continuous_fullSection n) (fullSection_incl n),
    fun k _ x => ⟨Disc.map ((Stabilization.full n).comparisonFun k (fullSection n k)) x,
      rfl, rfl, rfl⟩⟩

/-- The universal bundle of `Ĥ_{m+1}` in place of that of `Ĥ_m`: the equivariant Thom spectrum
`GSpectrum.madsenTillmannSuspension` of `ρ̂_m`, which is formed with the universal bundle of
`Ĥ_m` itself, maps to `Σᵐ MTH_m^β` by an equivariant map, which is
`[(e, s), A, v] ↦ [(î_m e, s), A, v]` on the `q`-th spaces, the map of universal bundles induced
by `î_m : Ĥ_m → Ĥ_{m+1}` with signs, frames and vectors kept, and is injective on them. -/
theorem exists_hom_equivariantMadsenTillmannSuspension (k : ℕ) :
    ∃ u : GSpectrum.madsenTillmannSuspension (T.extendedRep k) ⟶
        T.equivariantMadsenTillmannSuspension k,
      (∀ (q : ℕ) (x : Disc (ReflectionJoin (sign (T.extendedRep k))
          (MonoidHom.id (T.extendedGroup k))) true q (n + k) (n + k)),
        ∃ y : TowerDisc T k q,
          y.1 = ((MilnorJoin.mapFun (T.extendedIncl k) x.1.1.1, x.1.1.2), x.1.2) ∧
            u.hom.app q (Space.mk (rotation (T.extendedRep k)) x) = towerMk T k q y) ∧
        ∀ q, Function.Injective (u.hom.app q) :=
  ⟨T.universalBundleComparison k,
    fun _ x => ⟨Disc.map (ReflectionJoin.map (sign (T.extendedRep k))
      (MonoidHom.id (T.extendedGroup k)) (sign (T.extendedRep k))
      (T.extendedEmbedding k).toMonoidHom (T.extendedIncl k)) x, rfl, rfl⟩,
    fun q => T.universalBundleComparison_app_injective k q⟩

/-- The choice of universal bundle is harmless: some equivariant map
`[(e, s), A, v] ↦ [(î_m e, s), A, v]` from the equivariant Thom spectrum formed with the
universal bundle of `Ĥ_m` to `Σᵐ MTH_m^β` is a Borel weak equivalence. -/
theorem exists_borelWeakEquivalence_madsenTillmannSuspension (k : ℕ) :
    ∃ u : GSpectrum.madsenTillmannSuspension (T.extendedRep k) ⟶
        T.equivariantMadsenTillmannSuspension k,
      (∀ (q : ℕ) (x : Disc (ReflectionJoin (sign (T.extendedRep k))
          (MonoidHom.id (T.extendedGroup k))) true q (n + k) (n + k)),
        ∃ y : TowerDisc T k q,
          y.1 = ((MilnorJoin.mapFun (T.extendedIncl k) x.1.1.1, x.1.1.2), x.1.2) ∧
            u.hom.app q (Space.mk (rotation (T.extendedRep k)) x) = towerMk T k q y) ∧
        GSpectrum.borelWeakEquivalences ℤˣ u :=
  ⟨T.universalBundleComparison k,
    fun _ x => ⟨Disc.map (ReflectionJoin.map (sign (T.extendedRep k))
      (MonoidHom.id (T.extendedGroup k)) (sign (T.extendedRep k))
      (T.extendedEmbedding k).toMonoidHom (T.extendedIncl k)) x, rfl, rfl⟩,
    T.borelWeakEquivalences_universalBundleComparison k⟩

/-- The theories with reflection structure do not see the choice of universal bundle: the classes
of maps out of `Σᵐ MTH_m^β` and out of the spectrum formed with the universal bundle of `Ĥ_m`
correspond, the two spectra being isomorphic in the homotopy category of Borel `ℤ/2`-spectra. -/
theorem nonempty_equiv_borelHomotopyClasses (k : ℕ) (Y : GSpectrum.{0} ℤˣ) :
    Nonempty (GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y ≃
      GSpectrum.BorelHomotopyClasses (GSpectrum.madsenTillmannSuspension (T.extendedRep k)) Y) := by
  have := (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts _
    (T.borelWeakEquivalences_universalBundleComparison k)
  exact ⟨((asIso ((GSpectrum.toBorelHomotopyCategory ℤˣ).map
    (T.universalBundleComparison k))).homCongr (Iso.refl _)).symm⟩

end SymmetryType.StabilizationSanity
