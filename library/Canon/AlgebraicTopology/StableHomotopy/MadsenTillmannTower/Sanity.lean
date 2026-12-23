import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannTower
import Canon.Lemmas.StableHomotopy.ColimitDesc
import Canon.Lemmas.StableHomotopy.StabInjective
import Canon.Lemmas.StableHomotopy.ThomNorm
import Canon.Lemmas.SymmetryType.Tower

/-!
# Tests for the stable Madsen–Tillmann spectrum of a symmetry type

The spectrum `MTH` is the colimit of the spectra `Σᵐ MTH_m` along the stabilisation maps: the
tests give the stabilisation maps on points (the new coordinate vector is added to the frame and
the group element is moved along `i_m`), the universal property of `MTH`, and the fact that the
colimit does not collapse: a point of `Σᵐ MTH_m` goes to the base point of `MTH` only if it is
the base point, so that the spaces of `MTO` and `MTSO` have points other than the base point.
The rank of the bundle is read on the base points: that of the `0`-th space of `MTH` is isolated,
as for the Thom space of a bundle of rank `0`, and that of the first space is not.

The identifications made in `MTH` are given in full: the maps `Σᵐ MTH_m → MTH` are injective on
every space, the class of `[e, A, v]` is the class of `[i_m e, (e₀, A), (v, 0)]` of the next stage
and of no other point of it, and two points `[e, A, v]`, `[e', A', v']` of one stage have the same
class only if they agree in `Σᵐ MTH_m`.
-/

namespace SymmetryType.Stabilization

open Matrix CategoryTheory StiefelThom

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The spectrum of index `k` of the sequence is the suspended Madsen–Tillmann spectrum of the
homomorphism `ρ_{n+k} : H_{n+k} → O(n + k)`. -/
theorem madsenTillmannSuspension_eq (k : ℕ) :
    T.madsenTillmannSuspension k =
      SequentialSpectrum.madsenTillmannSuspension ⟨T.ρ k, T.continuous_ρ k⟩ :=
  rfl

/-- The stabilisation map `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}` on points: the point of `EH_m` is moved to
`EH_{m+1}` along `i_m`, the new coordinate vector is added to the frame, and the vector gets the
new coordinate `0`. -/
theorem suspensionMap_app_mk (k q : ℕ)
    (x : Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)) :
    ∃ y : Disc (MilnorJoin (T.group (k + 1))) true q (n + k + 1) (n + k + 1),
      SequentialSpectrum.Hom.app (T.suspensionMap k) q (Space.mk (T.ρ k) x) =
        Space.mk (T.ρ (k + 1)) y ∧
      y.1 = (MilnorJoin.mapFun (T.incl k) x.1.1, consFrame x.1.2.1, cons x.1.2.2 0) :=
  ⟨Disc.stab (MilnorJoin.mapFun (T.incl k)) x, rfl, rfl⟩

/-- The stabilisation maps take base points to base points only: they do not collapse the disc
bundles. -/
theorem suspensionMap_app_eq_base_iff (k q : ℕ) (z : (T.madsenTillmannSuspension k).space q) :
    SequentialSpectrum.Hom.app (T.suspensionMap k) q z = (T.madsenTillmannSuspension (k + 1)).base q ↔
      z = (T.madsenTillmannSuspension k).base q := by
  refine ⟨fun h => ?_, fun h => h ▸ (T.suspensionMap k).app_base q⟩
  refine (Space.normSq_eq_one_iff (T.ρ k) z).1 ?_
  have h1 := congrArg (Space.normSq (T.ρ (k + 1))) h
  exact (Space.normSq_stab (ρ := T.ρ k) (ρ' := T.ρ (k + 1)) (φ := T.incl k)
    (fun γ => congrArg Subtype.val (T.ρ_incl k γ))
    (fun γ p => MilnorJoin.mapFun_smul (T.incl k) γ p) z).symm.trans h1

/-- The spectrum `MTH` is the colimit `SequentialSpectrum.colimit`, formed space by space, of the
sequence of the spectra `Σᵐ MTH_m` and the stabilisation maps: the quotient written out in the
definition is the one of the general construction. -/
theorem madsenTillmann_eq_colimit :
    T.madsenTillmann = SequentialSpectrum.colimit T.madsenTillmannSuspension T.suspensionMap :=
  rfl

/-- The maps `Σᵐ MTH_m → MTH` are compatible with the stabilisation maps. -/
theorem suspensionMap_comp_stabilization (k : ℕ) :
    T.suspensionMap k ≫ T.stabilization (k + 1) = T.stabilization k :=
  SequentialSpectrum.hom_ext fun q x =>
    (Quot.sound (r := T.StageRel q) (a := ⟨k, x⟩) rfl).symm

/-- The universal property of `MTH`: a compatible family of maps out of the spectra `Σᵐ MTH_m`
factors through `MTH` in exactly one way. -/
theorem existsUnique_stabilization_comp {Y : SequentialSpectrum.{0}}
    (g : ∀ k, T.madsenTillmannSuspension k ⟶ Y) (hg : ∀ k, T.suspensionMap k ≫ g (k + 1) = g k) :
    ∃! φ : T.madsenTillmann ⟶ Y, ∀ k, T.stabilization k ≫ φ = g k :=
  ⟨SequentialSpectrum.colimitDesc T.madsenTillmannSuspension T.suspensionMap g hg,
    fun _ => rfl, fun _ hψ => SequentialSpectrum.colimit_hom_ext _ _ hψ⟩

/-- Every point of a space of `MTH` comes from a space of some `Σᵐ MTH_m`. -/
theorem exists_stabilization_app_eq (q : ℕ) (z : T.madsenTillmann.space q) :
    ∃ (k : ℕ) (x : (T.madsenTillmannSuspension k).space q),
      SequentialSpectrum.Hom.app (T.stabilization k) q x = z :=
  SequentialSpectrum.exists_colimitIncl_app_eq T.madsenTillmannSuspension T.suspensionMap q z

/-- The colimit does not collapse the Thom spaces: a point of `Σᵐ MTH_m` goes to the base point
of `MTH` only if it is the base point. -/
theorem stabilization_app_eq_base_iff (k q : ℕ) (z : (T.madsenTillmannSuspension k).space q) :
    SequentialSpectrum.Hom.app (T.stabilization k) q z = T.madsenTillmann.base q ↔
      z = (T.madsenTillmannSuspension k).base q := by
  refine ⟨fun h => ?_, fun h => h ▸ (T.stabilization k).app_base q⟩
  refine (Space.normSq_eq_one_iff (T.ρ k) z).1 ?_
  exact congrArg (SequentialSpectrum.colimitSpaceLift T.madsenTillmannSuspension T.suspensionMap q
    (fun m => Space.normSq (T.ρ m)) fun m x =>
      Space.normSq_stab (ρ := T.ρ m) (ρ' := T.ρ (m + 1)) (φ := T.incl m)
        (fun γ => congrArg Subtype.val (T.ρ_incl m γ))
        (fun γ p => MilnorJoin.mapFun_smul (T.incl m) γ p) x) h

/-- The class in `MTH` of a point `[e, A, v]` of `Σᵐ MTH_m` with `|v| < 1` is not the base
point. -/
theorem stabilization_app_mk_ne_base (k q : ℕ)
    (x : Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)) (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (T.stabilization k) q (Space.mk (T.ρ k) x) ≠
      T.madsenTillmann.base q := fun h =>
  hx ((Space.normSq_eq_one_iff (T.ρ k) _).2 ((T.stabilization_app_eq_base_iff k q _).1 h))

/-- The spaces of the stable Madsen–Tillmann spectrum are not points: the class of a point of
the zero section is not the base point. -/
theorem exists_ne_base_madsenTillmann (q : ℕ) : ∃ z : T.madsenTillmann.space q,
    z ≠ T.madsenTillmann.base q :=
  ⟨_, T.stabilization_app_mk_ne_base 0 q (Disc.zeroSection (MilnorJoin.vertex 1) true q (n + 0))
    (by rw [Disc.zeroSection_dotProduct]; exact zero_ne_one)⟩

/-- The spaces of `MTO`, the stable Madsen–Tillmann spectrum of the tower of the orthogonal
groups, are not points. -/
theorem exists_ne_base_madsenTillmann_full (n q : ℕ) :
    ∃ z : (SymmetryType.Stabilization.full n).madsenTillmann.space q,
      z ≠ (SymmetryType.Stabilization.full n).madsenTillmann.base q :=
  exists_ne_base_madsenTillmann _ q

/-- The spaces of `MTSO`, the stable Madsen–Tillmann spectrum of the tower of the special
orthogonal groups, are not points. -/
theorem exists_ne_base_madsenTillmann_special (n q : ℕ) :
    ∃ z : (SymmetryType.Stabilization.special n).madsenTillmann.space q,
      z ≠ (SymmetryType.Stabilization.special n).madsenTillmann.base q :=
  exists_ne_base_madsenTillmann _ q

/-- A vector of `ℝᵐ` that is orthogonal to a frame of `m` vectors of `ℝᵐ` is zero: over the frames
of `ℝᵐ` the complement bundle has rank `0`. -/
theorem _root_.StiefelThom.Disc.vec_eq_zero {P : Type} {m : ℕ} (x : Disc P true 0 m m) :
    x.1.2.2 = 0 := by
  have h1 : x.1.2.1 * x.1.2.1ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.emptySum (Fin 0) (Fin m)).symm).1 x.2.1
  have h2 : (x.1.2.1 * x.1.2.1ᵀ) *ᵥ x.1.2.2 = 0 := by
    rw [← Matrix.mulVec_mulVec, x.2.2.1 rfl, Matrix.mulVec_zero]
  rwa [h1, Matrix.one_mulVec] at h2

/-- The base point of the `0`-th space of `MTH` is isolated. The `0`-th space of `Σᵐ MTH_m` is the
Thom space of the complement of the frames of `m` vectors in `ℝᵐ`, a bundle of rank `0`, so it
is the base space with a disjoint base point; for the Thom spaces of `V_m` or of the trivial
bundle `ℝᵐ` in the place of `ℝᵐ - V_m` the base point would be a limit of vectors of length less
than one. -/
theorem isOpen_singleton_base_madsenTillmann_zero :
    IsOpen ({T.madsenTillmann.base 0} : Set (T.madsenTillmann.space 0)) := by
  refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun k => ?_)
  have hk : (Sigma.mk (β := fun m => (T.madsenTillmannSuspension m).space 0) k ⁻¹'
      (Quot.mk _ ⁻¹' {T.madsenTillmann.base 0}) :
      Set ((T.madsenTillmannSuspension k).space 0)) = {(T.madsenTillmannSuspension k).base 0} := by
    ext z
    exact T.stabilization_app_eq_base_iff k 0 z
  refine (congrArg IsOpen hk).mpr (isOpen_coinduced.2 ?_)
  have hr : (Quotient.mk _ ⁻¹' {(T.madsenTillmannSuspension k).base 0} :
      Set (Disc (MilnorJoin (T.group k)) true 0 (n + k) (n + k) ⊕ Unit)) = Set.range Sum.inr := by
    ext a
    rcases a with x | u
    · refine ⟨fun h => ?_, fun ⟨u, hu⟩ => absurd hu (by simp)⟩
      have h1 : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 :=
        (Space.normSq_eq_one_iff (T.ρ k) (Space.mk (T.ρ k) x)).2 h
      rw [Disc.vec_eq_zero x] at h1
      simp at h1
    · exact ⟨fun _ => ⟨u, rfl⟩, fun _ => rfl⟩
  exact (congrArg IsOpen hr).mpr isOpen_range_inr

/-- The structure maps of `MTH` are not constant: at the class of a point of the zero section of
`Σⁿ MTH_n` the structure map `t ↦ σ_q (t, z)` leaves the base point for `0 < t < 1`. -/
theorem madsenTillmann_structMap_ne_base (q : ℕ) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    T.madsenTillmann.structMap q (t, SequentialSpectrum.Hom.app (T.stabilization 0) q
      (Space.mk (T.ρ 0) (Disc.zeroSection (MilnorJoin.vertex 1) true q (n + 0)))) ≠
        T.madsenTillmann.base (q + 1) := by
  intro h
  have e := (T.stabilization 0).app_structMap q t
    (Space.mk (T.ρ 0) (Disc.zeroSection (MilnorJoin.vertex 1) true q (n + 0)))
  refine T.stabilization_app_mk_ne_base 0 (q + 1)
    (Disc.raise t (Disc.zeroSection (MilnorJoin.vertex 1) true q (n + 0))) (fun hn => ?_)
    (e.trans h)
  rw [Disc.raise_dotProduct, Disc.zeroSection_dotProduct, mul_zero, zero_add] at hn
  have ht0 : (t : ℝ) ≠ 0 := fun e => h0 (Subtype.ext e)
  have ht1 : (t : ℝ) ≠ 1 := fun e => h1 (Subtype.ext e)
  have h' : (t : ℝ) * ((t : ℝ) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h' with e | e
  · exact ht0 e
  · exact ht1 (sub_eq_zero.1 e)

/-- The base point of the first space of `MTH` is not isolated: the first space of `Σᵐ MTH_m` is
the Thom space of a bundle of rank `1`, and the structure map at a point of the zero section is a
path that leaves the base point and returns to it. -/
theorem not_isOpen_singleton_base_madsenTillmann_one :
    ¬ IsOpen ({T.madsenTillmann.base 1} : Set (T.madsenTillmann.space 1)) := by
  intro hU
  let z := SequentialSpectrum.Hom.app (T.stabilization 0) 0
    (Space.mk (T.ρ 0) (Disc.zeroSection (MilnorJoin.vertex 1) true 0 (n + 0)))
  have hc : Continuous fun t : unitInterval => T.madsenTillmann.structMap 0 (t, z) :=
    (T.madsenTillmann.structMap 0).continuous.comp (continuous_id.prodMk continuous_const)
  have hV : IsOpen
      {t : unitInterval | T.madsenTillmann.structMap 0 (t, z) = T.madsenTillmann.base 1} :=
    hU.preimage hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (T.madsenTillmann.structMap_zero 0 z)
  let t : unitInterval := ⟨min (ε / 2) (1 / 2), le_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have htpos : (0 : ℝ) < (t : ℝ) := lt_min (by positivity) (by norm_num)
  have ht : t ∈ Metric.ball (0 : unitInterval) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |min (ε / 2) (1 / 2) - 0| < ε
    rw [sub_zero, abs_of_pos htpos]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine T.madsenTillmann_structMap_ne_base 0 t (fun e => ?_) (fun e => ?_) (hball ht)
  · exact htpos.ne' (congrArg Subtype.val e)
  · have e' : (t : ℝ) = 1 := congrArg Subtype.val e
    have : (t : ℝ) ≤ 1 / 2 := min_le_right _ _
    linarith

/-! ### The stabilisation maps are pinned: values and injectivity -/

/-- The stabilisation maps `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}` are injective on every space. -/
theorem suspensionMap_app_injective (k q : ℕ) :
    Function.Injective (SequentialSpectrum.Hom.app (T.suspensionMap k) q) :=
  Space.stab_injective (ρ := T.ρ k) (ρ' := T.ρ (k + 1)) (φ := T.incl k)
    (fun γ => congrArg Subtype.val (T.ρ_incl k γ))
    (fun γ p => MilnorJoin.mapFun_smul (T.incl k) γ p)
    (MilnorJoin.mapFun_injective (T.incl_injective k))
    fun _ _ _ h => MilnorJoin.Point.exists_of_smul_mapFun_eq (T.incl k) h

/-- The maps `Σᵐ MTH_m → MTH` are injective on every space: the colimit identifies no two points
of one stage. -/
theorem stabilization_app_injective (k q : ℕ) :
    Function.Injective (SequentialSpectrum.Hom.app (T.stabilization k) q) :=
  SequentialSpectrum.colimitIncl_app_injective T.madsenTillmannSuspension T.suspensionMap q
    (fun m => T.suspensionMap_app_injective m q) k

/-- The class in `MTH` of the point `[e, A, v]` of `Σᵐ MTH_m` is the class of the point
`[i_m e, (e₀, A), (v, 0)]` of `Σᵐ⁺¹ MTH_{m+1}`: the point of `EH_m` is moved along `i_m`, the new
coordinate vector is put in front of the frame, and the vector gets the new coordinate `0`. -/
theorem stabilization_succ_app_mk (k q : ℕ)
    (x : Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)) :
    ∃ y : Disc (MilnorJoin (T.group (k + 1))) true q (n + k + 1) (n + k + 1),
      y.1 = (MilnorJoin.mapFun (T.incl k) x.1.1, consFrame x.1.2.1, cons x.1.2.2 0) ∧
      SequentialSpectrum.Hom.app (T.stabilization (k + 1)) q (Space.mk (T.ρ (k + 1)) y) =
        SequentialSpectrum.Hom.app (T.stabilization k) q (Space.mk (T.ρ k) x) :=
  ⟨Disc.stab (MilnorJoin.mapFun (T.incl k)) x, rfl,
    congrArg (fun φ : T.madsenTillmannSuspension k ⟶ T.madsenTillmann =>
      SequentialSpectrum.Hom.app φ q (Space.mk (T.ρ k) x)) (T.suspensionMap_comp_stabilization k)⟩

/-- A point of `Σᵐ⁺¹ MTH_{m+1}` and a point of `Σᵐ MTH_m` have the same class in `MTH` exactly
when the first is the image of the second under the stabilisation map. -/
theorem stabilization_succ_app_eq_iff (k q : ℕ) (z : (T.madsenTillmannSuspension k).space q)
    (w : (T.madsenTillmannSuspension (k + 1)).space q) :
    SequentialSpectrum.Hom.app (T.stabilization (k + 1)) q w =
        SequentialSpectrum.Hom.app (T.stabilization k) q z ↔
      w = SequentialSpectrum.Hom.app (T.suspensionMap k) q z :=
  SequentialSpectrum.colimitIncl_succ_app_eq_iff T.madsenTillmannSuspension T.suspensionMap q
    (fun m => T.suspensionMap_app_injective m q) k z w

/-- Two points `[e, A, v]` and `[e', A', v']` of `Σᵐ MTH_m` with `|v| < 1` have the same class in
`MTH` exactly when `e' = h e` and `A' = A ρ_m(h)⁻¹` for some `h` in `H_m`, and `v' = v`. -/
theorem stabilization_app_mk_eq_iff (k q : ℕ)
    (x y : Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)) (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (T.stabilization k) q (Space.mk (T.ρ k) x) =
        SequentialSpectrum.Hom.app (T.stabilization k) q (Space.mk (T.ρ k) y) ↔
      ∃ h : T.group k, h • x.1.1 = y.1.1 ∧
        x.1.2.1 * ((T.ρ k h)⁻¹ : orthogonalGroup (Fin (n + k)) ℝ).1 = y.1.2.1 ∧
        x.1.2.2 = y.1.2.2 := by
  refine (T.stabilization_app_injective k q).eq_iff.trans
    ((Space.mk_eq_mk_iff (ρ := T.ρ k) (x := x) (y := y)).trans ?_)
  constructor
  · rintro (⟨h1, -⟩ | ⟨γ, rfl⟩)
    · exact absurd h1 hx
    · refine ⟨γ, rfl, ?_, rfl⟩
      rw [← map_inv]
      rfl
  · rintro ⟨γ, h1, h2, h3⟩
    refine Or.inr ⟨γ, Subtype.ext (Prod.ext h1 (Prod.ext ?_ h3))⟩
    rw [← h2, ← map_inv]
    rfl

end SymmetryType.Stabilization
