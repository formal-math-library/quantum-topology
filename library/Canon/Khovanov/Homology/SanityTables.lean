/-
Tables for the tests of Khovanov homology.
-/
import Canon.Khovanov.Basic.Sanity
import Canon.Lemmas.Khovanov.Subquotient

/-!
# Tables for the tests of Khovanov homology

For the empty diagram, the round circle, the two diagrams of the unknot with one crossing, the
Hopf link and Bar-Natan's diagram of the right-handed trefoil, this file lists the enhanced states
of every height and degree and the blocks of the matrix of the differential between them.  Each
list is proved to be complete by counting: the heights and degrees of all enhanced states of a
diagram are known as one multiset.
-/

namespace KhovanovB

namespace HomologySanity

open Diagram Diagram.Example BasicSanity

theorem empty_isPlanar : (unlink 0).IsPlanar := by decide

theorem unknot_isPlanar : unknot.IsPlanar := by decide

theorem kink_isPlanar : kink.IsPlanar := by decide

theorem kinkNeg_isPlanar : kinkNeg.IsPlanar := by decide

theorem hopf_isPlanar : hopf.IsPlanar := by decide

theorem trefoil_isPlanar : trefoil.IsPlanar := by decide

/-! ### Tables for the empty diagram -/

/-- The heights and degrees of the enhanced states of the empty diagram, with multiplicities. -/
theorem degrees_empty :
    (Finset.univ : Finset (EnhancedState (unlink 0))).val.map (fun x => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, 0) := by
  decide +kernel

/-- The enhanced states of the empty diagram of height `0` and degree `0`. -/
def emptyGens_0_0 : Fin 1 → EnhancedState (unlink 0) :=
  ![mk (unlink 0) (st0 0) [] []]

theorem emptyGens_0_0_injective : Function.Injective emptyGens_0_0 := by
  decide +kernel

theorem emptyGens_0_0_degree :
    ∀ s, (emptyGens_0_0 s).height = 0 ∧ (emptyGens_0_0 s).qDegree = 0 := by
  decide +kernel

theorem emptyGens_0_0_complete (x : EnhancedState (unlink 0)) :
    x.height = 0 ∧ x.qDegree = 0 ↔ ∃ s, emptyGens_0_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_empty 0 0 emptyGens_0_0 emptyGens_0_0_injective
    emptyGens_0_0_degree (by decide) x

/-! ### Tables for the round circle -/

/-- The heights and degrees of the enhanced states of the round circle, with multiplicities. -/
theorem degrees_unknot :
    (Finset.univ : Finset (EnhancedState unknot)).val.map (fun x => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, -1) +
        Multiset.replicate 1 (0, 1) := by
  decide +kernel

/-- The enhanced states of the round circle of height `0` and degree `-1`. -/
def unknotGens_0_neg1 : Fin 1 → EnhancedState unknot :=
  ![mk unknot (st0 1) [] [loop]]

theorem unknotGens_0_neg1_injective : Function.Injective unknotGens_0_neg1 := by
  decide +kernel

theorem unknotGens_0_neg1_degree :
    ∀ s, (unknotGens_0_neg1 s).height = 0 ∧ (unknotGens_0_neg1 s).qDegree = -1 := by
  decide +kernel

theorem unknotGens_0_neg1_complete (x : EnhancedState unknot) :
    x.height = 0 ∧ x.qDegree = -1 ↔ ∃ s, unknotGens_0_neg1 s = x :=
  forall_degree_iff_exists _ _ _ degrees_unknot 0 (-1) unknotGens_0_neg1 unknotGens_0_neg1_injective
    unknotGens_0_neg1_degree (by decide) x

/-- The enhanced states of the round circle of height `0` and degree `1`. -/
def unknotGens_0_1 : Fin 1 → EnhancedState unknot :=
  ![mk unknot (st0 1) [] []]

theorem unknotGens_0_1_injective : Function.Injective unknotGens_0_1 := by
  decide +kernel

theorem unknotGens_0_1_degree :
    ∀ s, (unknotGens_0_1 s).height = 0 ∧ (unknotGens_0_1 s).qDegree = 1 := by
  decide +kernel

theorem unknotGens_0_1_complete (x : EnhancedState unknot) :
    x.height = 0 ∧ x.qDegree = 1 ↔ ∃ s, unknotGens_0_1 s = x :=
  forall_degree_iff_exists _ _ _ degrees_unknot 0 1 unknotGens_0_1 unknotGens_0_1_injective
    unknotGens_0_1_degree (by decide) x

/-! ### Tables for the diagram `kink` -/

/-- The heights and degrees of the enhanced states of the diagram `kink`, with multiplicities. -/
theorem degrees_kink :
    (Finset.univ : Finset (EnhancedState kink)).val.map (fun x => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, -2) +
        Multiset.replicate 2 (0, 0) +
        Multiset.replicate 1 (0, 2) +
        Multiset.replicate 1 (1, 0) +
        Multiset.replicate 1 (1, 2) := by
  decide +kernel

/-- The enhanced states of the diagram `kink` of height `0` and degree `-2`. -/
def kinkGens_0_neg2 : Fin 1 → EnhancedState kink :=
  ![mk kink (kst false) [kd 0, kd 2] []]

theorem kinkGens_0_neg2_injective : Function.Injective kinkGens_0_neg2 := by
  decide +kernel

theorem kinkGens_0_neg2_degree :
    ∀ s, (kinkGens_0_neg2 s).height = 0 ∧ (kinkGens_0_neg2 s).qDegree = -2 := by
  decide +kernel

theorem kinkGens_0_neg2_complete (x : EnhancedState kink) :
    x.height = 0 ∧ x.qDegree = -2 ↔ ∃ s, kinkGens_0_neg2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kink 0 (-2) kinkGens_0_neg2 kinkGens_0_neg2_injective
    kinkGens_0_neg2_degree (by decide) x

/-- The enhanced states of the diagram `kink` of height `0` and degree `0`. -/
def kinkGens_0_0 : Fin 2 → EnhancedState kink :=
  ![mk kink (kst false) [kd 2] [],
    mk kink (kst false) [kd 0] []]

theorem kinkGens_0_0_injective : Function.Injective kinkGens_0_0 := by
  decide +kernel

theorem kinkGens_0_0_degree :
    ∀ s, (kinkGens_0_0 s).height = 0 ∧ (kinkGens_0_0 s).qDegree = 0 := by
  decide +kernel

theorem kinkGens_0_0_complete (x : EnhancedState kink) :
    x.height = 0 ∧ x.qDegree = 0 ↔ ∃ s, kinkGens_0_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kink 0 0 kinkGens_0_0 kinkGens_0_0_injective
    kinkGens_0_0_degree (by decide) x

/-- The enhanced states of the diagram `kink` of height `0` and degree `2`. -/
def kinkGens_0_2 : Fin 1 → EnhancedState kink :=
  ![mk kink (kst false) [] []]

theorem kinkGens_0_2_injective : Function.Injective kinkGens_0_2 := by
  decide +kernel

theorem kinkGens_0_2_degree :
    ∀ s, (kinkGens_0_2 s).height = 0 ∧ (kinkGens_0_2 s).qDegree = 2 := by
  decide +kernel

theorem kinkGens_0_2_complete (x : EnhancedState kink) :
    x.height = 0 ∧ x.qDegree = 2 ↔ ∃ s, kinkGens_0_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kink 0 2 kinkGens_0_2 kinkGens_0_2_injective
    kinkGens_0_2_degree (by decide) x

/-- The enhanced states of the diagram `kink` of height `1` and degree `0`. -/
def kinkGens_1_0 : Fin 1 → EnhancedState kink :=
  ![mk kink (kst true) [kd 0] []]

theorem kinkGens_1_0_injective : Function.Injective kinkGens_1_0 := by
  decide +kernel

theorem kinkGens_1_0_degree :
    ∀ s, (kinkGens_1_0 s).height = 1 ∧ (kinkGens_1_0 s).qDegree = 0 := by
  decide +kernel

theorem kinkGens_1_0_complete (x : EnhancedState kink) :
    x.height = 1 ∧ x.qDegree = 0 ↔ ∃ s, kinkGens_1_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kink 1 0 kinkGens_1_0 kinkGens_1_0_injective
    kinkGens_1_0_degree (by decide) x

/-- The enhanced states of the diagram `kink` of height `1` and degree `2`. -/
def kinkGens_1_2 : Fin 1 → EnhancedState kink :=
  ![mk kink (kst true) [] []]

theorem kinkGens_1_2_injective : Function.Injective kinkGens_1_2 := by
  decide +kernel

theorem kinkGens_1_2_degree :
    ∀ s, (kinkGens_1_2 s).height = 1 ∧ (kinkGens_1_2 s).qDegree = 2 := by
  decide +kernel

theorem kinkGens_1_2_complete (x : EnhancedState kink) :
    x.height = 1 ∧ x.qDegree = 2 ↔ ∃ s, kinkGens_1_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kink 1 2 kinkGens_1_2 kinkGens_1_2_injective
    kinkGens_1_2_degree (by decide) x

/-- The block of the matrix of the differential of the diagram `kink` from height `0` to height `1`,
in degree `0`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed enhanced
state of height `1` in the differential of the `r`-th of height `0`. -/
theorem kinkIncidence_0_0 :
    ∀ r s, differentialCoeff kink (kinkGens_1_0 s) (kinkGens_0_0 r) =
      (![![1], ![1]] : Fin 2 → Fin 1 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of the diagram `kink` from height `0` to height `1`,
in degree `2`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed enhanced
state of height `1` in the differential of the `r`-th of height `0`. -/
theorem kinkIncidence_0_2 :
    ∀ r s, differentialCoeff kink (kinkGens_1_2 s) (kinkGens_0_2 r) =
      (![![1]] : Fin 1 → Fin 1 → ℤ) r s := by
  decide +kernel

/-! ### Tables for the diagram `kinkNeg` -/

/-- The heights and degrees of the enhanced states of the diagram `kinkNeg`, with multiplicities. -/
theorem degrees_kinkNeg :
    (Finset.univ : Finset (EnhancedState kinkNeg)).val.map (fun x => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, -1) +
        Multiset.replicate 1 (0, 1) +
        Multiset.replicate 1 (1, -1) +
        Multiset.replicate 2 (1, 1) +
        Multiset.replicate 1 (1, 3) := by
  decide +kernel

/-- The enhanced states of the diagram `kinkNeg` of height `0` and degree `-1`. -/
def kinkNegGens_0_neg1 : Fin 1 → EnhancedState kinkNeg :=
  ![mk kinkNeg (nst false) [nd 0] []]

theorem kinkNegGens_0_neg1_injective : Function.Injective kinkNegGens_0_neg1 := by
  decide +kernel

theorem kinkNegGens_0_neg1_degree :
    ∀ s, (kinkNegGens_0_neg1 s).height = 0 ∧ (kinkNegGens_0_neg1 s).qDegree = -1 := by
  decide +kernel

theorem kinkNegGens_0_neg1_complete (x : EnhancedState kinkNeg) :
    x.height = 0 ∧ x.qDegree = -1 ↔ ∃ s, kinkNegGens_0_neg1 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kinkNeg 0 (-1) kinkNegGens_0_neg1
    kinkNegGens_0_neg1_injective
    kinkNegGens_0_neg1_degree (by decide) x

/-- The enhanced states of the diagram `kinkNeg` of height `0` and degree `1`. -/
def kinkNegGens_0_1 : Fin 1 → EnhancedState kinkNeg :=
  ![mk kinkNeg (nst false) [] []]

theorem kinkNegGens_0_1_injective : Function.Injective kinkNegGens_0_1 := by
  decide +kernel

theorem kinkNegGens_0_1_degree :
    ∀ s, (kinkNegGens_0_1 s).height = 0 ∧ (kinkNegGens_0_1 s).qDegree = 1 := by
  decide +kernel

theorem kinkNegGens_0_1_complete (x : EnhancedState kinkNeg) :
    x.height = 0 ∧ x.qDegree = 1 ↔ ∃ s, kinkNegGens_0_1 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kinkNeg 0 1 kinkNegGens_0_1 kinkNegGens_0_1_injective
    kinkNegGens_0_1_degree (by decide) x

/-- The enhanced states of the diagram `kinkNeg` of height `1` and degree `-1`. -/
def kinkNegGens_1_neg1 : Fin 1 → EnhancedState kinkNeg :=
  ![mk kinkNeg (nst true) [nd 0, nd 2] []]

theorem kinkNegGens_1_neg1_injective : Function.Injective kinkNegGens_1_neg1 := by
  decide +kernel

theorem kinkNegGens_1_neg1_degree :
    ∀ s, (kinkNegGens_1_neg1 s).height = 1 ∧ (kinkNegGens_1_neg1 s).qDegree = -1 := by
  decide +kernel

theorem kinkNegGens_1_neg1_complete (x : EnhancedState kinkNeg) :
    x.height = 1 ∧ x.qDegree = -1 ↔ ∃ s, kinkNegGens_1_neg1 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kinkNeg 1 (-1) kinkNegGens_1_neg1
    kinkNegGens_1_neg1_injective
    kinkNegGens_1_neg1_degree (by decide) x

/-- The enhanced states of the diagram `kinkNeg` of height `1` and degree `1`. -/
def kinkNegGens_1_1 : Fin 2 → EnhancedState kinkNeg :=
  ![mk kinkNeg (nst true) [nd 2] [],
    mk kinkNeg (nst true) [nd 0] []]

theorem kinkNegGens_1_1_injective : Function.Injective kinkNegGens_1_1 := by
  decide +kernel

theorem kinkNegGens_1_1_degree :
    ∀ s, (kinkNegGens_1_1 s).height = 1 ∧ (kinkNegGens_1_1 s).qDegree = 1 := by
  decide +kernel

theorem kinkNegGens_1_1_complete (x : EnhancedState kinkNeg) :
    x.height = 1 ∧ x.qDegree = 1 ↔ ∃ s, kinkNegGens_1_1 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kinkNeg 1 1 kinkNegGens_1_1 kinkNegGens_1_1_injective
    kinkNegGens_1_1_degree (by decide) x

/-- The enhanced states of the diagram `kinkNeg` of height `1` and degree `3`. -/
def kinkNegGens_1_3 : Fin 1 → EnhancedState kinkNeg :=
  ![mk kinkNeg (nst true) [] []]

theorem kinkNegGens_1_3_injective : Function.Injective kinkNegGens_1_3 := by
  decide +kernel

theorem kinkNegGens_1_3_degree :
    ∀ s, (kinkNegGens_1_3 s).height = 1 ∧ (kinkNegGens_1_3 s).qDegree = 3 := by
  decide +kernel

theorem kinkNegGens_1_3_complete (x : EnhancedState kinkNeg) :
    x.height = 1 ∧ x.qDegree = 3 ↔ ∃ s, kinkNegGens_1_3 s = x :=
  forall_degree_iff_exists _ _ _ degrees_kinkNeg 1 3 kinkNegGens_1_3 kinkNegGens_1_3_injective
    kinkNegGens_1_3_degree (by decide) x

/-- The block of the matrix of the differential of the diagram `kinkNeg` from height `0` to height
`1`, in degree `-1`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `1` in the differential of the `r`-th of height `0`. -/
theorem kinkNegIncidence_0_neg1 :
    ∀ r s, differentialCoeff kinkNeg (kinkNegGens_1_neg1 s) (kinkNegGens_0_neg1 r) =
      (![![1]] : Fin 1 → Fin 1 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of the diagram `kinkNeg` from height `0` to height
`1`, in degree `1`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `1` in the differential of the `r`-th of height `0`. -/
theorem kinkNegIncidence_0_1 :
    ∀ r s, differentialCoeff kinkNeg (kinkNegGens_1_1 s) (kinkNegGens_0_1 r) =
      (![![1, 1]] : Fin 1 → Fin 2 → ℤ) r s := by
  decide +kernel

/-! ### Tables for the Hopf link diagram -/

/-- The heights and degrees of the enhanced states of the Hopf link diagram, with multiplicities. -/
theorem degrees_hopf :
    (Finset.univ : Finset (EnhancedState hopf)).val.map (fun x => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, -2) +
        Multiset.replicate 2 (0, 0) +
        Multiset.replicate 1 (0, 2) +
        Multiset.replicate 2 (1, 0) +
        Multiset.replicate 2 (1, 2) +
        Multiset.replicate 1 (2, 0) +
        Multiset.replicate 2 (2, 2) +
        Multiset.replicate 1 (2, 4) := by
  decide +kernel

/-- The enhanced states of the Hopf link diagram of height `0` and degree `-2`. -/
def hopfGens_0_neg2 : Fin 1 → EnhancedState hopf :=
  ![mk hopf (hst false false) [hd 0 0, hd 0 2] []]

theorem hopfGens_0_neg2_injective : Function.Injective hopfGens_0_neg2 := by
  decide +kernel

theorem hopfGens_0_neg2_degree :
    ∀ s, (hopfGens_0_neg2 s).height = 0 ∧ (hopfGens_0_neg2 s).qDegree = -2 := by
  decide +kernel

theorem hopfGens_0_neg2_complete (x : EnhancedState hopf) :
    x.height = 0 ∧ x.qDegree = -2 ↔ ∃ s, hopfGens_0_neg2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 0 (-2) hopfGens_0_neg2 hopfGens_0_neg2_injective
    hopfGens_0_neg2_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `0` and degree `0`. -/
def hopfGens_0_0 : Fin 2 → EnhancedState hopf :=
  ![mk hopf (hst false false) [hd 0 2] [],
    mk hopf (hst false false) [hd 0 0] []]

theorem hopfGens_0_0_injective : Function.Injective hopfGens_0_0 := by
  decide +kernel

theorem hopfGens_0_0_degree :
    ∀ s, (hopfGens_0_0 s).height = 0 ∧ (hopfGens_0_0 s).qDegree = 0 := by
  decide +kernel

theorem hopfGens_0_0_complete (x : EnhancedState hopf) :
    x.height = 0 ∧ x.qDegree = 0 ↔ ∃ s, hopfGens_0_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 0 0 hopfGens_0_0 hopfGens_0_0_injective
    hopfGens_0_0_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `0` and degree `2`. -/
def hopfGens_0_2 : Fin 1 → EnhancedState hopf :=
  ![mk hopf (hst false false) [] []]

theorem hopfGens_0_2_injective : Function.Injective hopfGens_0_2 := by
  decide +kernel

theorem hopfGens_0_2_degree :
    ∀ s, (hopfGens_0_2 s).height = 0 ∧ (hopfGens_0_2 s).qDegree = 2 := by
  decide +kernel

theorem hopfGens_0_2_complete (x : EnhancedState hopf) :
    x.height = 0 ∧ x.qDegree = 2 ↔ ∃ s, hopfGens_0_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 0 2 hopfGens_0_2 hopfGens_0_2_injective
    hopfGens_0_2_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `1` and degree `0`. -/
def hopfGens_1_0 : Fin 2 → EnhancedState hopf :=
  ![mk hopf (hst false true) [hd 0 0] [],
    mk hopf (hst true false) [hd 0 0] []]

theorem hopfGens_1_0_injective : Function.Injective hopfGens_1_0 := by
  decide +kernel

theorem hopfGens_1_0_degree :
    ∀ s, (hopfGens_1_0 s).height = 1 ∧ (hopfGens_1_0 s).qDegree = 0 := by
  decide +kernel

theorem hopfGens_1_0_complete (x : EnhancedState hopf) :
    x.height = 1 ∧ x.qDegree = 0 ↔ ∃ s, hopfGens_1_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 1 0 hopfGens_1_0 hopfGens_1_0_injective
    hopfGens_1_0_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `1` and degree `2`. -/
def hopfGens_1_2 : Fin 2 → EnhancedState hopf :=
  ![mk hopf (hst false true) [] [],
    mk hopf (hst true false) [] []]

theorem hopfGens_1_2_injective : Function.Injective hopfGens_1_2 := by
  decide +kernel

theorem hopfGens_1_2_degree :
    ∀ s, (hopfGens_1_2 s).height = 1 ∧ (hopfGens_1_2 s).qDegree = 2 := by
  decide +kernel

theorem hopfGens_1_2_complete (x : EnhancedState hopf) :
    x.height = 1 ∧ x.qDegree = 2 ↔ ∃ s, hopfGens_1_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 1 2 hopfGens_1_2 hopfGens_1_2_injective
    hopfGens_1_2_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `2` and degree `0`. -/
def hopfGens_2_0 : Fin 1 → EnhancedState hopf :=
  ![mk hopf (hst true true) [hd 0 0, hd 0 1] []]

theorem hopfGens_2_0_injective : Function.Injective hopfGens_2_0 := by
  decide +kernel

theorem hopfGens_2_0_degree :
    ∀ s, (hopfGens_2_0 s).height = 2 ∧ (hopfGens_2_0 s).qDegree = 0 := by
  decide +kernel

theorem hopfGens_2_0_complete (x : EnhancedState hopf) :
    x.height = 2 ∧ x.qDegree = 0 ↔ ∃ s, hopfGens_2_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 2 0 hopfGens_2_0 hopfGens_2_0_injective
    hopfGens_2_0_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `2` and degree `2`. -/
def hopfGens_2_2 : Fin 2 → EnhancedState hopf :=
  ![mk hopf (hst true true) [hd 0 1] [],
    mk hopf (hst true true) [hd 0 0] []]

theorem hopfGens_2_2_injective : Function.Injective hopfGens_2_2 := by
  decide +kernel

theorem hopfGens_2_2_degree :
    ∀ s, (hopfGens_2_2 s).height = 2 ∧ (hopfGens_2_2 s).qDegree = 2 := by
  decide +kernel

theorem hopfGens_2_2_complete (x : EnhancedState hopf) :
    x.height = 2 ∧ x.qDegree = 2 ↔ ∃ s, hopfGens_2_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 2 2 hopfGens_2_2 hopfGens_2_2_injective
    hopfGens_2_2_degree (by decide) x

/-- The enhanced states of the Hopf link diagram of height `2` and degree `4`. -/
def hopfGens_2_4 : Fin 1 → EnhancedState hopf :=
  ![mk hopf (hst true true) [] []]

theorem hopfGens_2_4_injective : Function.Injective hopfGens_2_4 := by
  decide +kernel

theorem hopfGens_2_4_degree :
    ∀ s, (hopfGens_2_4 s).height = 2 ∧ (hopfGens_2_4 s).qDegree = 4 := by
  decide +kernel

theorem hopfGens_2_4_complete (x : EnhancedState hopf) :
    x.height = 2 ∧ x.qDegree = 4 ↔ ∃ s, hopfGens_2_4 s = x :=
  forall_degree_iff_exists _ _ _ degrees_hopf 2 4 hopfGens_2_4 hopfGens_2_4_injective
    hopfGens_2_4_degree (by decide) x

/-- The block of the matrix of the differential of the Hopf link diagram from height `0` to height
`1`, in degree `0`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `1` in the differential of the `r`-th of height `0`. -/
theorem hopfIncidence_0_0 :
    ∀ r s, differentialCoeff hopf (hopfGens_1_0 s) (hopfGens_0_0 r) =
      (![![1, 1], ![1, 1]] : Fin 2 → Fin 2 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of the Hopf link diagram from height `0` to height
`1`, in degree `2`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `1` in the differential of the `r`-th of height `0`. -/
theorem hopfIncidence_0_2 :
    ∀ r s, differentialCoeff hopf (hopfGens_1_2 s) (hopfGens_0_2 r) =
      (![![1, 1]] : Fin 1 → Fin 2 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of the Hopf link diagram from height `1` to height
`2`, in degree `0`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `2` in the differential of the `r`-th of height `1`. -/
theorem hopfIncidence_1_0 :
    ∀ r s, differentialCoeff hopf (hopfGens_2_0 s) (hopfGens_1_0 r) =
      (![![1], ![-1]] : Fin 2 → Fin 1 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of the Hopf link diagram from height `1` to height
`2`, in degree `2`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `2` in the differential of the `r`-th of height `1`. -/
theorem hopfIncidence_1_2 :
    ∀ r s, differentialCoeff hopf (hopfGens_2_2 s) (hopfGens_1_2 r) =
      (![![1, 1], ![-1, -1]] : Fin 2 → Fin 2 → ℤ) r s := by
  decide +kernel

/-! ### Tables for Bar-Natan's trefoil -/


/-- The enhanced states of Bar-Natan's trefoil of height `0` and degree `-2`. -/
def trefoilGens_0_neg2 : Fin 1 → EnhancedState trefoil :=
  ![gen (st false false false) [arc1, arc2]]

theorem trefoilGens_0_neg2_injective : Function.Injective trefoilGens_0_neg2 := by
  decide +kernel

theorem trefoilGens_0_neg2_degree :
    ∀ s, (trefoilGens_0_neg2 s).height = 0 ∧ (trefoilGens_0_neg2 s).qDegree = -2 := by
  decide +kernel

theorem trefoilGens_0_neg2_complete (x : EnhancedState trefoil) :
    x.height = 0 ∧ x.qDegree = -2 ↔ ∃ s, trefoilGens_0_neg2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 0 (-2) trefoilGens_0_neg2
    trefoilGens_0_neg2_injective
    trefoilGens_0_neg2_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `0` and degree `0`. -/
def trefoilGens_0_0 : Fin 2 → EnhancedState trefoil :=
  ![gen (st false false false) [arc2],
    gen (st false false false) [arc1]]

theorem trefoilGens_0_0_injective : Function.Injective trefoilGens_0_0 := by
  decide +kernel

theorem trefoilGens_0_0_degree :
    ∀ s, (trefoilGens_0_0 s).height = 0 ∧ (trefoilGens_0_0 s).qDegree = 0 := by
  decide +kernel

theorem trefoilGens_0_0_complete (x : EnhancedState trefoil) :
    x.height = 0 ∧ x.qDegree = 0 ↔ ∃ s, trefoilGens_0_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 0 0 trefoilGens_0_0 trefoilGens_0_0_injective
    trefoilGens_0_0_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `0` and degree `2`. -/
def trefoilGens_0_2 : Fin 1 → EnhancedState trefoil :=
  ![gen (st false false false) []]

theorem trefoilGens_0_2_injective : Function.Injective trefoilGens_0_2 := by
  decide +kernel

theorem trefoilGens_0_2_degree :
    ∀ s, (trefoilGens_0_2 s).height = 0 ∧ (trefoilGens_0_2 s).qDegree = 2 := by
  decide +kernel

theorem trefoilGens_0_2_complete (x : EnhancedState trefoil) :
    x.height = 0 ∧ x.qDegree = 2 ↔ ∃ s, trefoilGens_0_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 0 2 trefoilGens_0_2 trefoilGens_0_2_injective
    trefoilGens_0_2_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `1` and degree `0`. -/
def trefoilGens_1_0 : Fin 3 → EnhancedState trefoil :=
  ![gen (st false false true) [arc1],
    gen (st false true false) [arc1],
    gen (st true false false) [arc1]]

theorem trefoilGens_1_0_injective : Function.Injective trefoilGens_1_0 := by
  decide +kernel

theorem trefoilGens_1_0_degree :
    ∀ s, (trefoilGens_1_0 s).height = 1 ∧ (trefoilGens_1_0 s).qDegree = 0 := by
  decide +kernel

theorem trefoilGens_1_0_complete (x : EnhancedState trefoil) :
    x.height = 1 ∧ x.qDegree = 0 ↔ ∃ s, trefoilGens_1_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 1 0 trefoilGens_1_0 trefoilGens_1_0_injective
    trefoilGens_1_0_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `1` and degree `2`. -/
def trefoilGens_1_2 : Fin 3 → EnhancedState trefoil :=
  ![gen (st false false true) [],
    gen (st false true false) [],
    gen (st true false false) []]

theorem trefoilGens_1_2_injective : Function.Injective trefoilGens_1_2 := by
  decide +kernel

theorem trefoilGens_1_2_degree :
    ∀ s, (trefoilGens_1_2 s).height = 1 ∧ (trefoilGens_1_2 s).qDegree = 2 := by
  decide +kernel

theorem trefoilGens_1_2_complete (x : EnhancedState trefoil) :
    x.height = 1 ∧ x.qDegree = 2 ↔ ∃ s, trefoilGens_1_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 1 2 trefoilGens_1_2 trefoilGens_1_2_injective
    trefoilGens_1_2_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `2` and degree `0`. -/
def trefoilGens_2_0 : Fin 3 → EnhancedState trefoil :=
  ![gen (st false true true) [arc1, arc3],
    gen (st true false true) [arc1, arc2],
    gen (st true true false) [arc1, arc2]]

theorem trefoilGens_2_0_injective : Function.Injective trefoilGens_2_0 := by
  decide +kernel

theorem trefoilGens_2_0_degree :
    ∀ s, (trefoilGens_2_0 s).height = 2 ∧ (trefoilGens_2_0 s).qDegree = 0 := by
  decide +kernel

theorem trefoilGens_2_0_complete (x : EnhancedState trefoil) :
    x.height = 2 ∧ x.qDegree = 0 ↔ ∃ s, trefoilGens_2_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 2 0 trefoilGens_2_0 trefoilGens_2_0_injective
    trefoilGens_2_0_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `2` and degree `2`. -/
def trefoilGens_2_2 : Fin 6 → EnhancedState trefoil :=
  ![gen (st false true true) [arc3],
    gen (st false true true) [arc1],
    gen (st true false true) [arc2],
    gen (st true false true) [arc1],
    gen (st true true false) [arc2],
    gen (st true true false) [arc1]]

theorem trefoilGens_2_2_injective : Function.Injective trefoilGens_2_2 := by
  decide +kernel

theorem trefoilGens_2_2_degree :
    ∀ s, (trefoilGens_2_2 s).height = 2 ∧ (trefoilGens_2_2 s).qDegree = 2 := by
  decide +kernel

theorem trefoilGens_2_2_complete (x : EnhancedState trefoil) :
    x.height = 2 ∧ x.qDegree = 2 ↔ ∃ s, trefoilGens_2_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 2 2 trefoilGens_2_2 trefoilGens_2_2_injective
    trefoilGens_2_2_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `2` and degree `4`. -/
def trefoilGens_2_4 : Fin 3 → EnhancedState trefoil :=
  ![gen (st false true true) [],
    gen (st true false true) [],
    gen (st true true false) []]

theorem trefoilGens_2_4_injective : Function.Injective trefoilGens_2_4 := by
  decide +kernel

theorem trefoilGens_2_4_degree :
    ∀ s, (trefoilGens_2_4 s).height = 2 ∧ (trefoilGens_2_4 s).qDegree = 4 := by
  decide +kernel

theorem trefoilGens_2_4_complete (x : EnhancedState trefoil) :
    x.height = 2 ∧ x.qDegree = 4 ↔ ∃ s, trefoilGens_2_4 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 2 4 trefoilGens_2_4 trefoilGens_2_4_injective
    trefoilGens_2_4_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `3` and degree `0`. -/
def trefoilGens_3_0 : Fin 1 → EnhancedState trefoil :=
  ![gen (st true true true) [arc1, arc2, arc3]]

theorem trefoilGens_3_0_injective : Function.Injective trefoilGens_3_0 := by
  decide +kernel

theorem trefoilGens_3_0_degree :
    ∀ s, (trefoilGens_3_0 s).height = 3 ∧ (trefoilGens_3_0 s).qDegree = 0 := by
  decide +kernel

theorem trefoilGens_3_0_complete (x : EnhancedState trefoil) :
    x.height = 3 ∧ x.qDegree = 0 ↔ ∃ s, trefoilGens_3_0 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 3 0 trefoilGens_3_0 trefoilGens_3_0_injective
    trefoilGens_3_0_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `3` and degree `2`. -/
def trefoilGens_3_2 : Fin 3 → EnhancedState trefoil :=
  ![gen (st true true true) [arc2, arc3],
    gen (st true true true) [arc1, arc3],
    gen (st true true true) [arc1, arc2]]

theorem trefoilGens_3_2_injective : Function.Injective trefoilGens_3_2 := by
  decide +kernel

theorem trefoilGens_3_2_degree :
    ∀ s, (trefoilGens_3_2 s).height = 3 ∧ (trefoilGens_3_2 s).qDegree = 2 := by
  decide +kernel

theorem trefoilGens_3_2_complete (x : EnhancedState trefoil) :
    x.height = 3 ∧ x.qDegree = 2 ↔ ∃ s, trefoilGens_3_2 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 3 2 trefoilGens_3_2 trefoilGens_3_2_injective
    trefoilGens_3_2_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `3` and degree `4`. -/
def trefoilGens_3_4 : Fin 3 → EnhancedState trefoil :=
  ![gen (st true true true) [arc3],
    gen (st true true true) [arc2],
    gen (st true true true) [arc1]]

theorem trefoilGens_3_4_injective : Function.Injective trefoilGens_3_4 := by
  decide +kernel

theorem trefoilGens_3_4_degree :
    ∀ s, (trefoilGens_3_4 s).height = 3 ∧ (trefoilGens_3_4 s).qDegree = 4 := by
  decide +kernel

theorem trefoilGens_3_4_complete (x : EnhancedState trefoil) :
    x.height = 3 ∧ x.qDegree = 4 ↔ ∃ s, trefoilGens_3_4 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 3 4 trefoilGens_3_4 trefoilGens_3_4_injective
    trefoilGens_3_4_degree (by decide) x

/-- The enhanced states of Bar-Natan's trefoil of height `3` and degree `6`. -/
def trefoilGens_3_6 : Fin 1 → EnhancedState trefoil :=
  ![gen (st true true true) []]

theorem trefoilGens_3_6_injective : Function.Injective trefoilGens_3_6 := by
  decide +kernel

theorem trefoilGens_3_6_degree :
    ∀ s, (trefoilGens_3_6 s).height = 3 ∧ (trefoilGens_3_6 s).qDegree = 6 := by
  decide +kernel

theorem trefoilGens_3_6_complete (x : EnhancedState trefoil) :
    x.height = 3 ∧ x.qDegree = 6 ↔ ∃ s, trefoilGens_3_6 s = x :=
  forall_degree_iff_exists _ _ _ degrees_trefoil 3 6 trefoilGens_3_6 trefoilGens_3_6_injective
    trefoilGens_3_6_degree (by decide) x

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `0` to height
`1`, in degree `0`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `1` in the differential of the `r`-th of height `0`. -/
theorem trefoilIncidence_0_0 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_1_0 s) (trefoilGens_0_0 r) =
      (![![1, 1, 1], ![1, 1, 1]] : Fin 2 → Fin 3 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `0` to height
`1`, in degree `2`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `1` in the differential of the `r`-th of height `0`. -/
theorem trefoilIncidence_0_2 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_1_2 s) (trefoilGens_0_2 r) =
      (![![1, 1, 1]] : Fin 1 → Fin 3 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `1` to height
`2`, in degree `0`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `2` in the differential of the `r`-th of height `1`. -/
theorem trefoilIncidence_1_0 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_2_0 s) (trefoilGens_1_0 r) =
      (![![1, 1, 0], ![-1, 0, 1], ![0, -1, -1]] : Fin 3 → Fin 3 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `1` to height
`2`, in degree `2`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `2` in the differential of the `r`-th of height `1`. -/
theorem trefoilIncidence_1_2 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_2_2 s) (trefoilGens_1_2 r) =
      (![![1, 1, 1, 1, 0, 0], ![-1, -1, 0, 0, 1, 1], ![0, 0, -1, -1, -1, -1]] : Fin 3 → Fin 6 → ℤ) r
        s := by
  decide +kernel

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `2` to height
`3`, in degree `0`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `3` in the differential of the `r`-th of height `2`. -/
theorem trefoilIncidence_2_0 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_3_0 s) (trefoilGens_2_0 r) =
      (![![1], ![-1], ![1]] : Fin 3 → Fin 1 → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `2` to height
`3`, in degree `2`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `3` in the differential of the `r`-th of height `2`. -/
theorem trefoilIncidence_2_2 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_3_2 s) (trefoilGens_2_2 r) =
      (![![1, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, -1], ![1, 0, 1], ![0, 1, 0]] : Fin 6 → Fin 3
        → ℤ) r s := by
  decide +kernel

/-- The block of the matrix of the differential of Bar-Natan's trefoil from height `2` to height
`3`, in degree `4`: the entry in row `r` and column `s` is the coefficient of the `s`-th listed
enhanced state of height `3` in the differential of the `r`-th of height `2`. -/
theorem trefoilIncidence_2_4 :
    ∀ r s, differentialCoeff trefoil (trefoilGens_3_4 s) (trefoilGens_2_4 r) =
      (![![0, 1, 1], ![-1, -1, 0], ![1, 0, 1]] : Fin 3 → Fin 3 → ℤ) r s := by
  decide +kernel

end HomologySanity

end KhovanovB
