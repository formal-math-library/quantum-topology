/-
Tests for the chains of a diagram with a disjoint circle added.
-/
import Canon.Khovanov.CircleTensor
import Canon.Khovanov.Resolution
import Canon.Diagram.Reidemeister
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Khovanov.Kink

/-!
# Tests for `KhovanovB.circleTensor`

The Khovanov bracket of a diagram together with a disjoint circle is the tensor product of the
bracket of the diagram with the graded module `V` with a basis element of degree `1` and one of
degree `-1`.  `KhovanovB.circleTensor` is this identification on chains, with `V` carried by the
dual numbers: `1` has degree `1` and `ε` has degree `-1`.

The tests give its values on the empty diagram (where it identifies `V` with the chains of the
circle), on the circle (where the added circle is the second circle, not the first) and on the
diagram of the unknot with one crossing.  The general tests say that `y ⊗ 1` and `y ⊗ ε` are the
chain `y` with the added circle labelled `1` and `x`; that the map is bijective and identifies
the bigrading of the chains of the larger diagram with that of `V ⊗ ⟦D⟧`; and that it commutes
with the differentials.  The last tests say where a diagram with an added circle arises in the
first Reidemeister move: it is the `0`-smoothing of a positive curl, and there the differential
towards the `1`-smoothing multiplies the two tensor factors as dual numbers.
-/

namespace KhovanovB

namespace CircleTensorSanity

open Diagram Diagram.Example TensorProduct

/-! ### Values -/

/-- Value.  The empty diagram has one enhanced state, and the empty diagram with a circle added
is the circle.  The chain `1 ⊗ 1` is the basis vector of the circle labelled `1`. -/
theorem circleTensor_empty_one :
    ∀ S : EnhancedState Example.empty.addLoop,
      circleTensor ℤ Example.empty ((fun _ => 1) ⊗ₜ[ℤ] (1 : DualNumber ℤ)) S =
        if S.label (Example.empty.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 0
        else 1 := by
  decide

/-- Value.  On the empty diagram the chain `1 ⊗ ε` is the basis vector of the circle labelled
`x`. -/
theorem circleTensor_empty_eps :
    ∀ S : EnhancedState Example.empty.addLoop,
      circleTensor ℤ Example.empty ((fun _ => 1) ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)) S =
        if S.label (Example.empty.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 1
        else 0 := by
  decide

/-- Value.  The circle with a circle added has two circles; the added circle is the second one.
Let `y` be the chain of the circle with the coefficient `3` at the label `1` and `5` at the label
`x`.  The chain `y ⊗ (2 + 7 ε)` has the coefficient of `y` at the label of the first circle
times `2` if the second circle is labelled `1`, and times `7` if it is labelled `x`: the
coefficients are `6`, `21`, `10` and `35` at the labels `(1, 1)`, `(1, x)`, `(x, 1)` and
`(x, x)`. -/
theorem circleTensor_unknot :
    ∀ S : EnhancedState unknot.addLoop,
      circleTensor ℤ unknot
          ((fun x => if x.label (unknot.loopCircle x.state ⟨0, by decide⟩) = true then 5 else 3)
            ⊗ₜ[ℤ] (2 + 7 • DualNumber.eps : DualNumber ℤ)) S =
        (if S.label (unknot.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
          (if S.label (unknot.addLoop.loopCircle S.state ⟨1, by decide⟩) = true then 7
          else 2) := by
  decide

/-- Fails.  The added circle is not the first circle: the chain `y ⊗ (2 + 7 ε)` on two circles
is not the chain with the coefficients of `y` at the label of the second circle and those of
`2 + 7 ε` at the label of the first. -/
theorem circleTensor_unknot_ne :
    ¬ ∀ S : EnhancedState unknot.addLoop,
      circleTensor ℤ unknot
          ((fun x => if x.label (unknot.loopCircle x.state ⟨0, by decide⟩) = true then 5 else 3)
            ⊗ₜ[ℤ] (2 + 7 • DualNumber.eps : DualNumber ℤ)) S =
        (if S.label (unknot.addLoop.loopCircle S.state ⟨1, by decide⟩) = true then 5 else 3) *
          (if S.label (unknot.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 7
          else 2) := by
  decide

set_option maxRecDepth 100000 in
/-- Value.  The diagram of the unknot with one crossing, with a circle added.  A chain that
depends on the smoothing of the crossing and on the label of the circle through the dart `0`,
tensor `2 + 7 ε`, has the same coefficient at the same smoothing and the same label of the circle
through the dart `0`, times `2` or `7` for the label `1` or `x` of the added circle. -/
theorem circleTensor_kink :
    ∀ S : EnhancedState kink.addLoop,
      circleTensor ℤ kink
          ((fun x => (if x.state (0 : Fin 1) = true then 11 else 1) *
              if x.label (kink.dartCircle x.state ((0 : Fin 1), (0 : ZMod 4))) = true then 5
              else 3) ⊗ₜ[ℤ] (2 + 7 • DualNumber.eps : DualNumber ℤ)) S =
        (if S.state (0 : Fin 1) = true then 11 else 1) *
          (if S.label (kink.addLoop.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = true then 5
          else 3) *
          (if S.label (kink.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 7
          else 2) := by
  decide +kernel

/-! ### The two labels of the added circle -/

/-- The chain `y ⊗ 1` is the chain `y` on the enhanced states whose added circle is labelled
`1`, and vanishes where it is labelled `x`. -/
theorem circleTensor_tmul_one_apply {R : Type*} [CommRing R] (D : PD) (y : EnhancedState D → R)
    (S : EnhancedState D.addLoop) :
    circleTensor R D (y ⊗ₜ[R] 1) S =
      if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true then 0
      else y S.removeLoop := by
  show y S.removeLoop * (if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
    then TrivSqZeroExt.snd (1 : DualNumber R) else TrivSqZeroExt.fst (1 : DualNumber R)) = _
  by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
  · rw [if_pos h, if_pos h, TrivSqZeroExt.snd_one, mul_zero]
  · rw [if_neg h, if_neg h, TrivSqZeroExt.fst_one, mul_one]

/-- The chain `y ⊗ ε` is the chain `y` on the enhanced states whose added circle is labelled
`x`, and vanishes where it is labelled `1`. -/
theorem circleTensor_tmul_eps_apply {R : Type*} [CommRing R] (D : PD) (y : EnhancedState D → R)
    (S : EnhancedState D.addLoop) :
    circleTensor R D (y ⊗ₜ[R] DualNumber.eps) S =
      if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true then y S.removeLoop
      else 0 := by
  show y S.removeLoop * (if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
    then TrivSqZeroExt.snd (DualNumber.eps : DualNumber R)
    else TrivSqZeroExt.fst (DualNumber.eps : DualNumber R)) = _
  by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
  · rw [if_pos h, if_pos h, DualNumber.snd_eps, mul_one]
  · rw [if_neg h, if_neg h, DualNumber.fst_eps, mul_zero]

/-- The chain `y ⊗ 1 + z ⊗ ε` has the coefficients of `y` at the enhanced states whose added
circle is labelled `1` and the coefficients of `z` at those whose added circle is labelled
`x`. -/
theorem circleTensor_add_apply {R : Type*} [CommRing R] (D : PD) (y z : EnhancedState D → R)
    (S : EnhancedState D.addLoop) :
    circleTensor R D (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps) S =
      if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true then z S.removeLoop
      else y S.removeLoop := by
  rw [map_add, Pi.add_apply, circleTensor_tmul_one_apply, circleTensor_tmul_eps_apply]
  by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
  · rw [if_pos h, if_pos h, if_pos h, zero_add]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

/-- Fails.  The basis vector of an enhanced state whose added circle is labelled `x` is not
`y ⊗ 1` for any chain `y`. -/
theorem circleTensor_tmul_one_ne_single {R : Type*} [CommRing R] [Nontrivial R] (D : PD)
    (y : EnhancedState D → R) (S : EnhancedState D.addLoop)
    (hS : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true) :
    circleTensor R D (y ⊗ₜ[R] 1) ≠ Pi.single S 1 := by
  intro h
  have h1 := congrFun h S
  rw [circleTensor_tmul_one_apply, if_pos hS, Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- A basis vector tensor `1` or `ε` is a basis vector: that of the enhanced state with the same
smoothing, the same labels on the circles through the crossings and on the components without
crossings of the diagram, and the label `1` or `x` on the added circle, which is the last
component without crossings. -/
theorem exists_circleTensor_single_tmul_eq_single {R : Type*} [CommRing R] (D : PD)
    (x : EnhancedState D) (ℓ : Bool) :
    ∃ S : EnhancedState D.addLoop, S.state = x.state ∧
      (∀ d : D.Dart, S.label (D.addLoop.dartCircle S.state d) =
        x.label (D.dartCircle x.state d)) ∧
      (∀ l : Fin D.loops, S.label (D.addLoop.loopCircle S.state l.castSucc) =
        x.label (D.loopCircle x.state l)) ∧
      S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = ℓ ∧
      circleTensor R D (Pi.single x 1 ⊗ₜ[R] if ℓ = true then DualNumber.eps else 1) =
        Pi.single S 1 := by
  have hx : (x.addLoop ℓ).removeLoop = x := EnhancedState.removeLoop_addLoop x ℓ
  refine ⟨x.addLoop ℓ, rfl, fun d => ?_, fun l => ?_, EnhancedState.loopLabel_addLoop x ℓ,
    funext fun S => ?_⟩
  · exact (EnhancedState.removeLoop_label_dartCircle (x.addLoop ℓ) d).symm.trans
      (congrArg (fun z : EnhancedState D => z.label (D.dartCircle z.state d)) hx)
  · exact (EnhancedState.removeLoop_label_loopCircle (x.addLoop ℓ) l).symm.trans
      (congrArg (fun z : EnhancedState D => z.label (D.loopCircle z.state l)) hx)
  · have hS : S = x.addLoop ℓ ↔ S.removeLoop = x ∧ S.loopLabel = ℓ :=
      ((EnhancedState.addLoopEquiv D).symm_apply_eq (x := S) (y := (x, ℓ))).symm.trans
        Prod.ext_iff
    have hl : S.loopLabel = S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) := rfl
    rw [Pi.single_apply, if_congr hS rfl rfl, hl]
    cases ℓ
    · rw [if_neg Bool.false_ne_true, circleTensor_tmul_one_apply, Pi.single_apply]
      by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
      · rw [if_pos h, if_neg fun hh => Bool.false_ne_true (hh.2.symm.trans h)]
      · rw [if_neg h]
        exact if_congr ⟨fun hh => ⟨hh, Bool.eq_false_iff.2 h⟩, fun hh => hh.1⟩ rfl rfl
    · rw [if_pos rfl, circleTensor_tmul_eps_apply, Pi.single_apply]
      by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
      · rw [if_pos h]
        exact if_congr ⟨fun hh => ⟨hh, h⟩, fun hh => hh.1⟩ rfl rfl
      · rw [if_neg h, if_neg fun hh => h hh.2]

/-- Every tensor is `y ⊗ 1 + z ⊗ ε` for two chains `y` and `z`. -/
theorem exists_eq_tmul_one_add_tmul_eps {R : Type*} [CommRing R] (D : PD)
    (t : (EnhancedState D → R) ⊗[R] DualNumber R) :
    ∃ y z : EnhancedState D → R, t = y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [zero_tmul, zero_tmul, add_zero]⟩
  | tmul y p =>
    refine ⟨TrivSqZeroExt.fst p • y, TrivSqZeroExt.snd p • y, ?_⟩
    have hp : p = TrivSqZeroExt.fst p • (1 : DualNumber R) +
        TrivSqZeroExt.snd p • (DualNumber.eps : DualNumber R) := by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp
    conv_lhs => rw [hp]
    rw [tmul_add, tmul_smul, tmul_smul, smul_tmul', smul_tmul']
  | add t t' ht ht' =>
    obtain ⟨y, z, rfl⟩ := ht
    obtain ⟨y', z', rfl⟩ := ht'
    exact ⟨y + y', z + z', by rw [add_tmul, add_tmul]; abel⟩

/-! ### The map is bijective -/

/-- The chains of the diagram with a circle added are the tensor product of the chains of the
diagram with the module on `1` and `ε`: the map is bijective. -/
theorem bijective_circleTensor (R : Type*) [CommRing R] (D : PD) :
    Function.Bijective (circleTensor R D) := by
  have key : ∀ (y z : EnhancedState D → R) (x : EnhancedState D) (ℓ : Bool),
      circleTensor R D (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps) (x.addLoop ℓ) =
        if ℓ = true then z x else y x := by
    intro y z x ℓ
    rw [circleTensor_add_apply, EnhancedState.removeLoop_addLoop]
    exact if_congr (iff_of_eq (congrArg (· = true) (EnhancedState.loopLabel_addLoop x ℓ))) rfl rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun f => ?_⟩
  · obtain ⟨y, z, rfl⟩ := exists_eq_tmul_one_add_tmul_eps D t
    have hy : y = 0 := funext fun x => by
      have h := congrFun ht (x.addLoop false)
      rwa [key, if_neg Bool.false_ne_true] at h
    have hz : z = 0 := funext fun x => by
      have h := congrFun ht (x.addLoop true)
      rwa [key, if_pos rfl] at h
    rw [hy, hz, zero_tmul, zero_tmul, add_zero]
  · refine ⟨(fun x => f (x.addLoop false)) ⊗ₜ[R] 1 +
      (fun x => f (x.addLoop true)) ⊗ₜ[R] DualNumber.eps, funext fun S => ?_⟩
    rw [← EnhancedState.addLoop_removeLoop S, key]
    cases S.loopLabel
    · rw [if_neg Bool.false_ne_true]
    · rw [if_pos rfl]

/-! ### The bigrading -/

/-- The element `1` has degree `1`: if `y` has height `i` and degree `j`, then `y ⊗ 1` has
height `i` and degree `j + 1`. -/
theorem circleTensor_tmul_one_mem_bracketPiece {R : Type*} [CommRing R] (D : PD)
    {y : EnhancedState D → R} {i j : ℤ} (hy : y ∈ bracketPiece R D i j) :
    circleTensor R D (y ⊗ₜ[R] 1) ∈ bracketPiece R D.addLoop i (j + 1) := by
  intro S hS
  rw [circleTensor_tmul_one_apply] at hS
  by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
  · rw [if_pos h] at hS
    exact absurd rfl hS
  · rw [if_neg h] at hS
    obtain ⟨h1, h2⟩ := hy _ hS
    refine ⟨h1, ?_⟩
    have h3 := EnhancedState.qDegree_eq_removeLoop S
    rw [show S.loopLabel = S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) from rfl,
      if_neg h, h2] at h3
    exact h3

/-- The element `ε` has degree `-1`: if `y` has height `i` and degree `j`, then `y ⊗ ε` has
height `i` and degree `j - 1`. -/
theorem circleTensor_tmul_eps_mem_bracketPiece {R : Type*} [CommRing R] (D : PD)
    {y : EnhancedState D → R} {i j : ℤ} (hy : y ∈ bracketPiece R D i j) :
    circleTensor R D (y ⊗ₜ[R] DualNumber.eps) ∈ bracketPiece R D.addLoop i (j - 1) := by
  intro S hS
  rw [circleTensor_tmul_eps_apply] at hS
  by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
  · rw [if_pos h] at hS
    obtain ⟨h1, h2⟩ := hy _ hS
    refine ⟨h1, ?_⟩
    have h3 := EnhancedState.qDegree_eq_removeLoop S
    rw [show S.loopLabel = S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) from rfl,
      if_pos h, h2] at h3
    exact h3
  · rw [if_neg h] at hS
    exact absurd rfl hS

/-- The bigrading of `V ⊗ ⟦D⟧`, with `V` of graded rank `q + q⁻¹`: the chains of height `i` and
degree `j` of the diagram with a circle added are the chains `y ⊗ 1 + z ⊗ ε` with `y` of height
`i` and degree `j - 1` and `z` of height `i` and degree `j + 1`. -/
theorem mem_bracketPiece_addLoop_iff {R : Type*} [CommRing R] (D : PD)
    (f : EnhancedState D.addLoop → R) (i j : ℤ) :
    f ∈ bracketPiece R D.addLoop i j ↔
      ∃ y ∈ bracketPiece R D i (j - 1), ∃ z ∈ bracketPiece R D i (j + 1),
        f = circleTensor R D (y ⊗ₜ[R] 1 + z ⊗ₜ[R] DualNumber.eps) := by
  constructor
  · intro hf
    have hq : ∀ (x : EnhancedState D) (ℓ : Bool),
        (x.addLoop ℓ).qDegree = x.qDegree + if ℓ = true then -1 else 1 := by
      intro x ℓ
      have h := EnhancedState.qDegree_eq_removeLoop (x.addLoop ℓ)
      rwa [EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop] at h
    refine ⟨fun x => f (x.addLoop false), fun x hx => ?_, fun x => f (x.addLoop true),
      fun x hx => ?_, funext fun S => ?_⟩
    · obtain ⟨h1, h2⟩ := hf _ hx
      rw [hq, if_neg Bool.false_ne_true] at h2
      exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := hf _ hx
      rw [hq, if_pos rfl] at h2
      exact ⟨h1, by omega⟩
    · rw [circleTensor_add_apply]
      have hS := EnhancedState.addLoop_removeLoop S
      by_cases h : S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true
      · rw [if_pos h]
        exact congrArg f (hS.symm.trans (congrArg S.removeLoop.addLoop h))
      · rw [if_neg h]
        exact congrArg f (hS.symm.trans (congrArg S.removeLoop.addLoop (Bool.eq_false_iff.2 h)))
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [map_add]
    refine add_mem ?_ ?_
    · have h := circleTensor_tmul_one_mem_bracketPiece D hy
      rwa [sub_add_cancel] at h
    · have h := circleTensor_tmul_eps_mem_bracketPiece D hz
      rwa [add_sub_cancel_right] at h

/-! ### The differential -/

/-- The map commutes with the differentials: the differential of the diagram with a circle added
is the differential of the diagram tensor the identity of `V`.  This holds for every code,
planar or not. -/
theorem differential_comp_circleTensor (R : Type*) [CommRing R] (D : PD) :
    differential R D.addLoop ∘ₗ circleTensor R D =
      circleTensor R D ∘ₗ (differential R D).rTensor (DualNumber R) := by
  refine TensorProduct.ext' fun y p => funext fun S => ?_
  show differential R D.addLoop (circleTensor R D (y ⊗ₜ[R] p)) S =
    circleTensor R D (differential R D y ⊗ₜ[R] p) S
  have hT : ∀ (z : EnhancedState D → R) (X : EnhancedState D.addLoop),
      circleTensor R D (z ⊗ₜ[R] p) X =
        z X.removeLoop * if X.loopLabel = true then TrivSqZeroExt.snd p
          else TrivSqZeroExt.fst p := fun z X => rfl
  rw [differential_apply, hT, differential_apply, EnhancedState.sum_addLoop, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hT, hT, incidence_addLoop, incidence_addLoop, EnhancedState.removeLoop_addLoop,
    EnhancedState.removeLoop_addLoop, EnhancedState.loopLabel_addLoop,
    EnhancedState.loopLabel_addLoop]
  cases S.loopLabel
  · rw [if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true,
      Int.cast_zero, mul_zero, add_zero]
    ring
  · rw [if_neg Bool.false_ne_true, if_neg (Bool.false_ne_true ∘ Eq.symm), if_pos rfl,
      if_pos rfl, Int.cast_zero, mul_zero, zero_add]
    ring

/-! ### The first Reidemeister move -/

/-- A diagram with an added circle arises at a positive curl: if an arc joins a dart `d` of the
under strand of a crossing to the next dart counterclockwise at the same crossing, then the
`0`-smoothing of the crossing is its `1`-smoothing with a circle added. -/
theorem resolve_false_eq_addLoop_of_curl (E : PD) (d : E.Dart) (hd : E.edge d = E.rot d)
    (hu : E.isOver d = false) : E.resolve d.1 false = (E.resolve d.1 true).addLoop := by
  have h := E.resolve_curl_eq_addLoop hd
  rwa [hu] at h

/-- The same for a diagram `D'` that is a diagram `D` with a positive curl added: at the
crossing of the curl the `0`-smoothing is the `1`-smoothing with a circle added, and the
`1`-smoothing is `D` up to a relabelling. -/
theorem exists_resolve_false_eq_addLoop_of_addsCurl (D D' : PD) (h : PD.AddsCurl true D D') :
    ∃ a : D'.Crossing, D'.resolve a false = (D'.resolve a true).addLoop ∧
      (D'.resolve a true).Iso D := by
  obtain ⟨d, hd, hover, hE⟩ := h
  have hu : D'.isOver d = false := hover
  refine ⟨d.1, resolve_false_eq_addLoop_of_curl D' d hd hu, ?_⟩
  have h1 := D'.iso_resolve_of_curl hd hE
  rwa [hu] at h1

/-- Value.  The diagram `kink` of the unknot with one crossing is a positive curl: its
`0`-smoothing, two circles, is its `1`-smoothing, one circle, with a circle added. -/
theorem kink_resolve_false_eq_addLoop :
    kink.resolve (0 : Fin 1) false = (kink.resolve (0 : Fin 1) true).addLoop :=
  resolve_false_eq_addLoop_of_curl kink ((0 : Fin 1), (0 : ZMod 4)) (by decide) (by decide)

/-- Fails.  The diagram `kinkNeg` is a negative curl: its `0`-smoothing is one circle and its
`1`-smoothing two circles, so the `0`-smoothing is not the `1`-smoothing with a circle added. -/
theorem kinkNeg_resolve_false_ne_addLoop :
    kinkNeg.resolve (0 : Fin 1) false ≠ (kinkNeg.resolve (0 : Fin 1) true).addLoop := by
  intro h
  have h1 : (kinkNeg.resolve (0 : Fin 1) false).loops =
      (kinkNeg.resolve (0 : Fin 1) true).addLoop.loops := congrArg PD.loops h
  revert h1
  decide

set_option maxRecDepth 100000 in
/-- Value.  In the first Reidemeister move.  The `1`-smoothing of the diagram `kink` is a circle
and its `0`-smoothing is two circles, the circle with a circle added.  Let `y` be the chain of
the circle with the coefficient `3` at the label `1` and `5` at the label `x`.  The chain
`y ⊗ (2 + 7 ε)`, as a chain of the `0`-smoothing and then of `kink`, has at an enhanced state
with the `0`-smoothing the coefficient of `y` at the label of the circle through the dart `0`
times the coefficient of `2 + 7 ε` at the label of the circle through the dart `2`, which is the
added circle; it vanishes at the enhanced states with the `1`-smoothing. -/
theorem resolveIncl_circleTensor_kink
    (h : kink.resolve (0 : Fin 1) false = (kink.resolve (0 : Fin 1) true).addLoop) :
    ∀ S : EnhancedState kink,
      resolveIncl ℤ kink (0 : Fin 1) false
          (h ▸ circleTensor ℤ (kink.resolve (0 : Fin 1) true)
            ((fun x => if x.label ((kink.resolve (0 : Fin 1) true).loopCircle x.state
                ⟨0, by decide⟩) = true then 5 else 3) ⊗ₜ[ℤ]
              (2 + 7 • DualNumber.eps : DualNumber ℤ))) S =
        if S.state (0 : Fin 1) = false then
          (if S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = true then 5
            else 3) *
            (if S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) = true then 7
            else 2)
        else 0 := by
  intro S
  have e0 : ∀ s : kink.State, s (0 : Fin 1) = false →
      resolveCircle kink (0 : Fin 1) false s
          ((kink.resolve (0 : Fin 1) false).loopCircle (fun k => s (PD.skip (0 : Fin 1) k))
            ⟨0, by decide⟩) = kink.dartCircle s ((0 : Fin 1), (0 : ZMod 4)) ∧
        resolveCircle kink (0 : Fin 1) false s
          ((kink.resolve (0 : Fin 1) false).loopCircle (fun k => s (PD.skip (0 : Fin 1) k))
            ⟨1, by decide⟩) = kink.dartCircle s ((0 : Fin 1), (2 : ZMod 4)) := by
    decide +kernel
  by_cases hS : S.state (0 : Fin 1) = false
  · rw [if_pos hS]
    refine (if_pos hS).trans ?_
    refine (eqRec_apply h _ (S.restrict (0 : Fin 1) false)).trans ?_
    have h0 := EnhancedState.kinkState_label_loopCircle h S ⟨0, by decide⟩ (by decide)
    have h1 := EnhancedState.kinkState_label_loopCircle h S ⟨1, by decide⟩ (by decide)
    rw [(e0 S.state hS).1] at h0
    rw [(e0 S.state hS).2] at h1
    show (if (S.kinkState h).label _ = true then (5 : ℤ) else 3) *
      (if (S.kinkState h).label _ = true then
        TrivSqZeroExt.snd (2 + 7 • DualNumber.eps : DualNumber ℤ)
        else TrivSqZeroExt.fst (2 + 7 • DualNumber.eps : DualNumber ℤ)) = _
    have e7 : TrivSqZeroExt.snd (2 + 7 • DualNumber.eps : DualNumber ℤ) = 7 := by decide
    have e2 : TrivSqZeroExt.fst (2 + 7 • DualNumber.eps : DualNumber ℤ) = 2 := by decide
    rw [e7, e2]
    exact congrArg₂ (· * ·) (if_congr (by rw [← h0]; rfl) rfl rfl)
      (if_congr (by rw [← h1]; rfl) rfl rfl)
  · rw [if_neg hS]
    exact if_neg hS

set_option maxRecDepth 100000 in
/-- Value.  In the first Reidemeister move the differential multiplies in `A`.  The `1`-smoothing
of the diagram `kink` is a circle and its `0`-smoothing is the circle with a circle added, so the
chains of the `0`-smoothing are `A ⊗ A` and the chains of the `1`-smoothing are `A`.  Let `p` and
`q` be dual numbers, and take the chain of the circle with the coefficients of `p`.  The
differential of `kink` sends the chain `p ⊗ q` of the `0`-smoothing to the chain of the
`1`-smoothing with the coefficients of the product `p q` of dual numbers: `1 ⊗ 1` goes to `1`,
`1 ⊗ ε` and `ε ⊗ 1` go to `x`, and `ε ⊗ ε` goes to `0`.  So the dual numbers carry the algebra
`A` with `x² = 0`, and not only its underlying module. -/
theorem differential_resolveIncl_circleTensor_kink {R : Type*} [CommRing R]
    (h : kink.resolve (0 : Fin 1) false = (kink.resolve (0 : Fin 1) true).addLoop)
    (p q : DualNumber R) :
    ∀ S : EnhancedState kink,
      differential R kink
          (resolveIncl R kink (0 : Fin 1) false
            (h ▸ circleTensor R (kink.resolve (0 : Fin 1) true)
              ((fun x => if x.label ((kink.resolve (0 : Fin 1) true).loopCircle x.state
                  ⟨0, by decide⟩) = true then TrivSqZeroExt.snd p else TrivSqZeroExt.fst p)
                ⊗ₜ[R] q))) S =
        if S.state (0 : Fin 1) = true then
          (if S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = true then
            TrivSqZeroExt.snd (p * q)
          else TrivSqZeroExt.fst (p * q))
        else 0 := by
  have e0 : ∀ s : kink.State, s (0 : Fin 1) = false →
      resolveCircle kink (0 : Fin 1) false s
          ((kink.resolve (0 : Fin 1) false).loopCircle (fun k => s (PD.skip (0 : Fin 1) k))
            ⟨0, by decide⟩) = kink.dartCircle s ((0 : Fin 1), (0 : ZMod 4)) ∧
        resolveCircle kink (0 : Fin 1) false s
          ((kink.resolve (0 : Fin 1) false).loopCircle (fun k => s (PD.skip (0 : Fin 1) k))
            ⟨1, by decide⟩) = kink.dartCircle s ((0 : Fin 1), (2 : ZMod 4)) := by
    decide +kernel
  -- the chain `p ⊗ q`, as a chain of `kink`
  have hF : resolveIncl R kink (0 : Fin 1) false
      (h ▸ circleTensor R (kink.resolve (0 : Fin 1) true)
        ((fun x => if x.label ((kink.resolve (0 : Fin 1) true).loopCircle x.state
            ⟨0, by decide⟩) = true then TrivSqZeroExt.snd p else TrivSqZeroExt.fst p)
          ⊗ₜ[R] q)) =
      fun S : EnhancedState kink => if S.state (0 : Fin 1) = false then
        (if S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = true then
          TrivSqZeroExt.snd p else TrivSqZeroExt.fst p) *
        (if S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) = true then
          TrivSqZeroExt.snd q else TrivSqZeroExt.fst q)
      else 0 := by
    funext S
    by_cases hS : S.state (0 : Fin 1) = false
    · rw [if_pos hS]
      refine (if_pos hS).trans ?_
      refine (eqRec_apply h _ (S.restrict (0 : Fin 1) false)).trans ?_
      have h0 := EnhancedState.kinkState_label_loopCircle h S ⟨0, by decide⟩ (by decide)
      have h1 := EnhancedState.kinkState_label_loopCircle h S ⟨1, by decide⟩ (by decide)
      rw [(e0 S.state hS).1] at h0
      rw [(e0 S.state hS).2] at h1
      show (if (S.kinkState h).label _ = true then TrivSqZeroExt.snd p
          else TrivSqZeroExt.fst p) *
        (if (S.kinkState h).label _ = true then TrivSqZeroExt.snd q
          else TrivSqZeroExt.fst q) = _
      exact congrArg₂ (· * ·) (if_congr (by rw [← h0]; rfl) rfl rfl)
        (if_congr (by rw [← h1]; rfl) rfl rfl)
    · rw [if_neg hS]
      exact if_neg hS
  -- the basis vectors with the `0`-smoothing, and their differentials over the integers
  obtain ⟨e, he⟩ : ∃ e : Bool → Bool → EnhancedState kink → ℤ, e = fun i j x =>
      if x.state (0 : Fin 1) = false ∧
        x.label (kink.dartCircle x.state ((0 : Fin 1), (0 : ZMod 4))) = i ∧
        x.label (kink.dartCircle x.state ((0 : Fin 1), (2 : ZMod 4))) = j then 1 else 0 :=
    ⟨_, rfl⟩
  have hd : ∀ (i j : Bool) (S : EnhancedState kink), differential ℤ kink (e i j) S =
      if S.state (0 : Fin 1) = true ∧ (i && j) = false ∧
        S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = (i || j) then 1
      else 0 := by
    subst he
    decide +kernel
  have hdR : ∀ (i j : Bool) (S : EnhancedState kink),
      differential R kink (fun x => ((e i j x : ℤ) : R)) S =
        if S.state (0 : Fin 1) = true ∧ (i && j) = false ∧
          S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = (i || j) then 1
        else 0 := by
    intro i j S
    have hc : differential R kink (fun x => ((e i j x : ℤ) : R)) S =
        ((differential ℤ kink (e i j) S : ℤ) : R) := by
      rw [differential_apply, differential_apply, Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_id]
    rw [hc, hd, Int.cast_ite, Int.cast_one, Int.cast_zero]
  -- the chain is a combination of the four basis vectors
  have hsum : (fun S : EnhancedState kink => if S.state (0 : Fin 1) = false then
        (if S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = true then
          TrivSqZeroExt.snd p else TrivSqZeroExt.fst p) *
        (if S.label (kink.dartCircle S.state ((0 : Fin 1), (2 : ZMod 4))) = true then
          TrivSqZeroExt.snd q else TrivSqZeroExt.fst q)
      else 0) =
      (TrivSqZeroExt.fst p * TrivSqZeroExt.fst q) • (fun x => ((e false false x : ℤ) : R)) +
        (TrivSqZeroExt.fst p * TrivSqZeroExt.snd q) • (fun x => ((e false true x : ℤ) : R)) +
        (TrivSqZeroExt.snd p * TrivSqZeroExt.fst q) • (fun x => ((e true false x : ℤ) : R)) +
        (TrivSqZeroExt.snd p * TrivSqZeroExt.snd q) • (fun x => ((e true true x : ℤ) : R)) := by
    subst he
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : x.state (0 : Fin 1) = false <;>
    by_cases h2 : x.label (kink.dartCircle x.state ((0 : Fin 1), (0 : ZMod 4))) = true <;>
    by_cases h3 : x.label (kink.dartCircle x.state ((0 : Fin 1), (2 : ZMod 4))) = true <;>
    simp [h1, h2, h3]
  intro S
  rw [hF, hsum, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdR]
  rw [TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
  by_cases h1 : S.state (0 : Fin 1) = true <;>
  by_cases h2 : S.label (kink.dartCircle S.state ((0 : Fin 1), (0 : ZMod 4))) = true <;>
  simp [h1, h2]

end CircleTensorSanity

end KhovanovB
