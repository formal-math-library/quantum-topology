import Canon.Lemmas.CategoryTheory.PositivitySpan
import Canon.Lemmas.StableHomotopy.EquivariantColimit
import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence
import Canon.Lemmas.SymmetryType.SpanProjection

/-!
# The stabilization spans of a symmetry type with a lift of the reflection

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type in dimension `n = m + 1` with a lift
of the reflection in the auxiliary direction. The splitting homomorphism gives, in every dimension
`n + k`, a span of `ℤ/2`-spectra

  `Σ^{n+k} MTH_{n+k}^β ← B → Ω^σ (Σ^{n+k-1} MTH_{n+k-1}[1])`.

Here `B` is the Thom spectrum of `H_{n+k-1} × {±1}` on the frames of `ℝ^{n+k}`, the line of the
last vector of a frame, oriented by the sign, is the loop coordinate, and `[1]` raises the level by
one, a model of the suspension, so that the target is a model of the twist by `γ = 1 - σ`. The span
stands for the first map of Freed–Hopkins (8.1); the spans of all dimensions form a sequence, whose
colimit is the stable span `MTH^β ← B → Ω^σ (MTH[1])`.

The spans are the restriction maps along which a reflection positive theory is glued from its
bulk and its positive part (Definition 8.8).

## Main definitions

* `SymmetryType.Stabilization.lowerToStable T k`: the map `Σ^{n+k-1} MTH_{n+k-1} → MTH`.
* `SymmetryType.Stabilization.madsenTillmannShift T`: the map `MTH ∧ S¹ → MTH[1]`.
* `SymmetryType.Stabilization.ReflectionLift.span L k`: the span in dimension `n + k`;
  `spanMap L k`: the stabilization map of spans.
* `SymmetryType.Stabilization.ReflectionLift.stableSpan L`: the colimit of the spans.
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The homomorphism `H_{n+k-1} → H_{n+k+3}` over `A ↦ diag(A, I₄)`. -/
def lowerToGroup (k : ℕ) : T.lowerGroup k →* T.group (k + 3) :=
  (T.extendedFst k).comp (T.lowerGroup k).subtype

theorem continuous_lowerToGroup (k : ℕ) : Continuous (T.lowerToGroup k) :=
  (T.continuous_extendedFst k).comp continuous_subtype_val

/-- The matrix of the image of `H_{n+k-1}` in `H_{n+k+3}` is `diag(ρ_{n+k-1}, I₄)`. -/
theorem ρ_lowerToGroup (k : ℕ) (g : T.lowerGroup k) :
    (T.ρ (k + 3) (T.lowerToGroup k g) :
        Matrix (Fin (m + 1 + (k + 3))) (Fin (m + 1 + (k + 3))) ℝ) =
      extendMatrix (by omega : m + k ≤ m + 1 + (k + 3)) (T.lowerRep k g) := by
  show (T.ρ (k + 3) (T.extendedFst k g.1) :
      Matrix (Fin (m + 1 + k + 3)) (Fin (m + 1 + k + 3)) ℝ) = _
  rw [T.ρ_extendedFst, coe_signBlock, g.2.1, Units.val_one, Int.cast_one]
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_castAdd_castAdd]
      by_cases hi : (i : ℕ) < m + k
      · by_cases hj : (j : ℕ) < m + k
        · simp [extendMatrix, hi, hj]
          rfl
        · rw [g.2.2 i j (Or.inr (by omega)), if_neg (by simp [Fin.ext_iff]; omega)]
          simp [extendMatrix, hi, hj]
      · rw [g.2.2 i j (Or.inl (by omega))]
        simp [extendMatrix, hi, Fin.ext_iff]
    | right j =>
      rw [blockDiagThree_castAdd_natAdd]
      simp only [extendMatrix, of_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> first | rfl | omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockDiagThree_natAdd_castAdd]
      have hne : m + 1 + k + i ≠ (j : ℕ) := by omega
      simp [extendMatrix, Fin.ext_iff, hne]
      omega
    | right j =>
      rw [blockDiagThree_natAdd_natAdd]
      simp [extendMatrix, Fin.ext_iff]
      omega

/-- The defining inclusion `i : Σ^{n+k-1} MTH_{n+k-1} → MTH` of (8.1), for `n = m + 1`; in the
homotopy category it is the inclusion of the stages of the tower into the colimit
(`lowerToStable_eq_stabilization`). The
inclusion of symmetry groups is that of Freed–Hopkins (3.19), (3.20) and (3.23): `H_{n+k-1}`, as a
subgroup of `Ĥ_{n+k}`, followed by `φ_{n+k} : Ĥ_{n+k} → H_{n+k+3}`, whose composite with `j` is by
(3.23) the inclusion of the sequence (2.20). Over it lies the map of Thom spectra, followed by the
map of the stage `n + k + 3` of the sequence (7.6) to its colimit `MTH`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
See more: freed-hopkins-reflection-positivity-invertible-phases p.23
See more: freed-hopkins-reflection-positivity-invertible-phases p.22
Convention: the top curved map of (3.23), `φ∘j`, is the source's inclusion of (2.20) and is over `A ↦ diag(A, I)` by (3.20), as here; the homomorphisms into `Ĥ` in (8.1) need just this one, and as a class of maps of spectra it is the inclusion of the tower. -/
def lowerToStable (k : ℕ) : T.lowerSpectrum k ⟶ T.madsenTillmann :=
  spectrumExtend (ρ := (T.lowerRep k).toMonoidHom) (ρ' := T.ρ (k + 3)) true
    (by omega : m + k ≤ m + 1 + (k + 3)) (φ := T.lowerToGroup k) (T.ρ_lowerToGroup k)
    (f := MilnorJoin.mapFun (T.lowerToGroup k)) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_lowerToGroup k)) ≫ T.stabilization (k + 3)

/-- The maps to `MTH` are compatible. -/
theorem lowerMap_lowerToStable (k : ℕ) :
    T.lowerMap k ≫ T.lowerToStable (k + 1) = T.lowerToStable k := by
  have hs : ∀ j, T.suspensionMap j ≫ T.stabilization (j + 1) = T.stabilization j := fun j =>
    SequentialSpectrum.hom_ext fun q x =>
      show Quot.mk (T.StageRel q) ⟨j + 1, SequentialSpectrum.Hom.app (T.suspensionMap j) q x⟩ =
        Quot.mk (T.StageRel q) ⟨j, x⟩ from (Quot.sound (show T.StageRel q ⟨j, x⟩ ⟨j + 1, _⟩ from rfl)).symm
  rw [lowerToStable, lowerToStable, ← hs (k + 3)]
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  refine congrArg (· ≫ T.stabilization (k + 3 + 1)) ?_
  exact spectrumExtend_stab (n := m + k) (N := m + 1 + (k + 3)) (by omega) (T.ρ_lowerToGroup k)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_lowerToGroup k)) (T.ρ_lowerToGroup (k + 1))
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_lowerToGroup (k + 1))) (T.lowerRep_lowerIncl k)
    (fun γ => congrArg Subtype.val (T.ρ_incl (k + 3) γ))
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.lowerIncl k).continuous_toFun)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.continuous_incl (k + 3))) fun _ => rfl

/-- Reading a time as the height on a new coordinate commutes with stabilization. -/
theorem insertLine_stageRel (q : ℕ) (t : unitInterval)
    (a b : Σ k, (T.madsenTillmannSuspension k).space q) (h : T.StageRel q a b) :
    (Quot.mk (T.StageRel (q + 1)) ⟨a.1, Space.insertLine (T.ρ a.1) (a.2, t)⟩ :
      T.madsenTillmann.space (q + 1)) =
      Quot.mk (T.StageRel (q + 1)) ⟨b.1, Space.insertLine (T.ρ b.1) (b.2, t)⟩ := by
  subst h
  refine Quot.sound (congrArg (Sigma.mk (a.1 + 1)) ?_)
  obtain ⟨k, x⟩ := a
  induction x using Quotient.inductionOn with
  | _ x =>
    rcases x with x | v
    · exact congrArg (Space.mk _) (Disc.insertLine_stab (MilnorJoin.mapFun (T.incl k)) t x)
    · rfl

/-- The points of `MTH` with a time, read as points one level up: the time becomes the height on a
new coordinate. -/
def madsenTillmannShiftFun (q : ℕ) (p : T.madsenTillmann.space q × unitInterval) :
    T.madsenTillmann.space (q + 1) :=
  Quot.liftOn p.1
    (fun a : Σ k, (T.madsenTillmannSuspension k).space q =>
      Quot.mk (T.StageRel (q + 1)) ⟨a.1, Space.insertLine (T.ρ a.1) (a.2, p.2)⟩)
    (T.insertLine_stageRel q p.2)

theorem madsenTillmannShiftFun_eq_base (q : ℕ) (z : T.madsenTillmann.space q) (t : unitInterval)
    (h : z = T.madsenTillmann.base q ∨ t ∈ ({0, 1} : Set unitInterval)) :
    T.madsenTillmannShiftFun q (z, t) = T.madsenTillmann.base (q + 1) := by
  rcases h with rfl | h
  · rfl
  induction z using Quot.ind with
  | _ a =>
    exact (congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨a.1, y⟩)
      (Space.insertLine_eq_base (T.ρ a.1) a.2 t (Or.inr h))).trans (T.stageRel_base (q + 1) a.1)

theorem continuous_madsenTillmannShiftFun (q : ℕ) : Continuous (T.madsenTillmannShiftFun q) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  have h : Continuous fun a : Σ k, (T.madsenTillmannSuspension k).space q × unitInterval =>
      Quot.mk (T.StageRel (q + 1)) ⟨a.1, Space.insertLine (T.ρ a.1) a.2⟩ :=
    continuous_sigma fun k => continuous_quot_mk.comp
      (continuous_sigmaMk.comp (Space.continuous_insertLine (T.ρ k)))
  exact h.comp Homeomorph.sigmaProdDistrib.continuous

/-- The canonical map `λ : MTH ∧ S¹ → MTH[1]` from the suspension of `MTH` to its shift, which
makes the circle a new coordinate, stage by stage.

See more: schwede-symmetric-spectra p.38
Convention: `λ` of (3.12) for `X = MTH`, read on the coordinate models of the stages: `(MTH[1])_q` is the level `q + 1`, with the circle, written on the right as `X ∧ S¹`, the new first coordinate of the vector, its time oriented by increasing height. -/
def madsenTillmannShift : T.madsenTillmann.suspension ⟶ T.madsenTillmann.shiftOne where
  app q := ⟨Quot.lift (T.madsenTillmannShiftFun q) fun _ _ h =>
      (T.madsenTillmannShiftFun_eq_base q _ _ h.1).trans
        (T.madsenTillmannShiftFun_eq_base q _ _ h.2).symm,
    continuous_quot_lift _ (T.continuous_madsenTillmannShiftFun q)⟩
  app_base q := T.madsenTillmannShiftFun_eq_base q _ _ (Or.inl rfl)
  app_structMap q u := Quot.ind fun ⟨z, t⟩ => by
    induction z using Quot.ind with
    | _ a =>
      exact congrArg (fun y => Quot.mk (T.StageRel (q + 2)) ⟨a.1, y⟩)
        ((suspensionToShift _ true (T.ρ a.1)).app_structMap q u (Quot.mk _ (a.2, t)))

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The span of the splitting together with the proof that its right leg is a Borel weak
equivalence, so that it is a fraction `incl ∘ proj⁻¹` of equivariant maps. -/
def roof (k : ℕ) : {X : PositivitySpan GSpectrum.signLoopFunctor //
    GSpectrum.borelWeakEquivalences ℤˣ X.proj} :=
  ⟨{ bulk := T.equivariantMadsenTillmannSuspension k
     boundary := L.splitSpectrum k
     positive := (T.lowerSpectrum k).shiftOne
     incl := L.splitToBulk k
     proj := L.splitToLoopShift k },
    L.borelWeakEquivalences_splitToLoopShift k⟩

/-- The zigzag `Σ^{n+k} MTH_{n+k}^β ← B → Ω^σ (Σ^{n+k-1} MTH_{n+k-1}[1])` of the splitting, for
`n = m + 1`, that stands for the first map of the equivariant stabilization sequence (8.1). The
middle spectrum `B` is the equivariant Thom spectrum of `H_{n+k-1} × {±1}`, acting on the frames of
`ℝ^{n+k}` by `(g, s) ↦ diag(g, s)`. The left leg is the map of Thom spectra over the map of
classifying spaces of the splitting homomorphism. The right leg drops the last vector of a frame
and makes its line, oriented by the sign, the loop coordinate, which the reflection reverses; it is
a Borel weak equivalence (`borelWeakEquivalences_span_proj`), by which `B` is a model of the twist
by `γ` of `Σ^{n+k-1} MTH_{n+k-1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
See more: freed-hopkins-reflection-positivity-invertible-phases p.63
Convention: of the two maps of (8.1) this is the first, as a roof `incl ∘ proj⁻¹` up to Borel equivalence (`toStableSpan` has both); `proj`, a weak equivalence, makes the Thom spectrum `B` of the splitting a model of `X ∧ S^{1-σ} = Ω^σ (X ∧ S¹)`, `X = Σ^{n+k-1}MTH_{n+k-1}`, `X[1]` for `X ∧ S¹`. -/
def span (k : ℕ) : PositivitySpan GSpectrum.signLoopFunctor :=
  (L.roof k).1

/-- The right leg of the span is a Borel weak equivalence. -/
theorem borelWeakEquivalences_span_proj (k : ℕ) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.span k).proj :=
  (L.roof k).2

/-- The stabilization map from the span in dimension `n + k` to the span in dimension `n + k + 1`,
along which the colimit of (8.1) is taken: the equivariant stabilization map of the bulk, the
stabilization map of the Thom spectra of `H_{n+k-1} × {±1} → H_{n+k} × {±1}`, and the
stabilization map of `Σ^{n+k-1} MTH_{n+k-1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
Convention: the transition map of the colimit `n → ∞` in the proof of Prop. 8.2, for (8.1)'s first map as the zigzag `span`: a morphism of consecutive zigzags; the source names no maps, so they are those that the group inclusions induce, new coordinate in front, the auxiliary last one fixed. -/
def spanMap (k : ℕ) : PositivitySpan.Hom (L.span k) (L.span (k + 1)) where
  bulk := T.equivariantSuspensionMap k
  boundary := L.splitMap k
  positive := SequentialSpectrum.shiftOneMap (T.lowerMap k)
  incl_comm := L.splitToBulk_stab k
  proj_comm := L.splitToLoopShift_stab k

/-- The legs to `Ω^σ (MTH[1])` are compatible. -/
theorem spanMap_proj_lowerToStable (k : ℕ) :
    (L.spanMap k).boundary ≫ ((L.span (k + 1)).proj ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable (k + 1)))) =
      (L.span k).proj ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable k)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (L.spanMap k).proj_comm.symm).trans
    ((Category.assoc _ _ _).trans (congrArg ((L.span k).proj ≫ ·) ?_)))
  exact (GSpectrum.signLoopFunctor.map_comp _ _).symm.trans (congrArg
    (fun φ => GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap φ))
    (T.lowerMap_lowerToStable k))

/-- The stable span `MTH^β ← B → Ω^σ (MTH[1])` of Proposition 8.2: the colimit, as `n → ∞`, of the
spans of the first map of (8.1). Its right leg identifies the colimit of the first terms with the
twist `MTH ∧ S^{1-σ}` and its left leg is that to `MTH^β`; both are Borel weak equivalences
(`borelWeakEquivalences_stableSpan_proj`, `borelWeakEquivalences_stableSpan_incl`), so the span is
the equivalence of the proposition.

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
See more: freed-hopkins-reflection-positivity-invertible-phases p.23
Convention: colimits are space by space along the inclusions of groups; `MTH[1]` models `MTH ∧ S¹`, so `Ω^σ (MTH[1])` models `MTH ∧ S^{1-σ}`; `proj` is induced by the inclusions `i` (`lowerToStable`), which are those of the tower in the homotopy category (`lowerToStable_eq_stabilization`), and is a Borel weak equivalence (`borelWeakEquivalences_stableSpan_proj`): this identifies the colimit of the first terms with the twist `MTH ∧ S^{1-σ}`. -/
def stableSpan : PositivitySpan GSpectrum.signLoopFunctor where
  bulk := GSpectrum.colimit (fun k => (L.span k).bulk) fun k => (L.spanMap k).bulk
  boundary := GSpectrum.colimit (fun k => (L.span k).boundary) fun k => (L.spanMap k).boundary
  positive := T.madsenTillmann.shiftOne
  incl := GSpectrum.colimitDesc _ _
    (fun k => (L.span k).incl ≫
      GSpectrum.colimitIncl (fun k => (L.span k).bulk) (fun k => (L.spanMap k).bulk) k)
    fun k => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (L.spanMap k).incl_comm.symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((L.span k).incl ≫ ·) (GSpectrum.colimitIncl_comp _ _ k))))
  proj := GSpectrum.colimitDesc _ _
    (fun k => (L.span k).proj ≫
      GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable k)))
    L.spanMap_proj_lowerToStable

end ReflectionLift

end SymmetryType.Stabilization
