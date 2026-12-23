import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.BaseChange
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.PositiveRoots
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Weights

/-!
# Lifts of the elements of the Weyl group

The elements `x_i(1) x_{-i}(-1) x_i(1)` generate a group whose elements lift the elements of the
Weyl group. Conjugates of simple root groups by these lifts are the real root groups.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X) (R : Type*) [CommRing R]

/-- The pairs of an automorphism and an element of the Weyl group that it lifts. -/
def lifts : Subgroup ((Operators D R)ˣ × D.cartan.toCoxeterMatrix.Group) :=
  Subgroup.closure (Set.range fun i ↦
    (weylElt D i 1, D.cartan.toCoxeterMatrix.toCoxeterSystem.simple i))

variable {D R}

lemma weylElt_mem_lifts (i : I) :
    (weylElt D i (1 : Rˣ), D.cartan.toCoxeterMatrix.toCoxeterSystem.simple i) ∈ lifts D R :=
  Subgroup.subset_closure ⟨i, rfl⟩

lemma inv_mem_lifts {n : (Operators D R)ˣ} {w : D.cartan.toCoxeterMatrix.Group}
    (h : (n, w) ∈ lifts D R) : (n⁻¹, w⁻¹) ∈ lifts D R := inv_mem h

lemma mul_mem_lifts {n m : (Operators D R)ˣ} {v w : D.cartan.toCoxeterMatrix.Group}
    (h : (n, v) ∈ lifts D R) (h' : (m, w) ∈ lifts D R) : (n * m, v * w) ∈ lifts D R := mul_mem h h'

/-- The lifts act on the weights through the Weyl group. -/
lemma moves_of_mem_lifts {p : (Operators D R)ˣ × D.cartan.toCoxeterMatrix.Group}
    (h : p ∈ lifts D R) :
    Moves weight (fun a b ↦ b = (gradedRoots D).act p.2 a) (p.1 : Operators D R) ∧
      Moves weight (fun a b ↦ b = (gradedRoots D).act p.2⁻¹ a)
        ((p.1⁻¹ : (Operators D R)ˣ) : Operators D R) := by
  induction h using Subgroup.closure_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    dsimp only
    rw [CoxeterSystem.inv_simple, GradedRoots.act_simple, ← weylElt_neg]
    exact ⟨moves_weylElt i 1, moves_weylElt i (-1)⟩
  | one =>
    rw [Prod.fst_one, Prod.snd_one, inv_one, inv_one, map_one]
    exact ⟨.one fun a ↦ rfl, .one fun a ↦ rfl⟩
  | mul p q _ _ hp hq =>
    rw [Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_inv_rev, map_mul, map_mul]
    exact ⟨hp.1.mul hq.1 fun a b c h h' ↦ h'.trans (congrArg _ h),
      hq.2.mul hp.2 fun a b c h h' ↦ h'.trans (congrArg _ h)⟩
  | inv p _ hp =>
    rw [Prod.fst_inv, Prod.snd_inv, inv_inv, inv_inv]
    exact hp.symm

/-- Conjugation of unipotent automorphisms by lifts. -/
lemma conj_lift_mem {n : (Operators D R)ˣ} {w : D.cartan.toCoxeterMatrix.Group}
    (h : (n, w) ∈ lifts D R) {r r' : X × (I →₀ ℤ) → X × (I →₀ ℤ) → Prop} [IsTrans _ r]
    [IsTrans _ r']
    (hr : ∀ a b, r a b → r' ((gradedRoots D).act w a) ((gradedRoots D).act w b))
    {u : (Operators D R)ˣ} (hu : u ∈ unipotentGroup R weight r) :
    n * u * n⁻¹ ∈ unipotentGroup R weight r' := by
  refine conj_mem_unipotentGroup (moves_of_mem_lifts h).1 (moves_of_mem_lifts h).2 ?_ hu
  rintro a _ c _ rfl h' rfl
  have h1 := hr _ _ h'
  rwa [GradedRoots.act_act_inv] at h1

/-- The real root groups are unipotent. -/
lemma conj_rootElt_mem {n : (Operators D R)ˣ} {w : D.cartan.toCoxeterMatrix.Group}
    (h : (n, w) ∈ lifts D R) (s : ℤˣ) (j : I) (a : Multiplicative R) :
    n * rootElt D R s j a * n⁻¹ ∈ unipotentGroup R weight
      (Along ((s : ℤ) • (gradedRoots D).act w ((gradedRoots D).root j))) := by
  refine conj_lift_mem h ?_ (rootElt_mem_unipotentGroup s j a)
  rintro a _ ⟨n, rfl⟩
  exact ⟨n, by rw [map_add, map_nsmul, map_zsmul]⟩

lemma one_mem_lifts : ((1 : (Operators D R)ˣ), (1 : D.cartan.toCoxeterMatrix.Group)) ∈ lifts D R :=
  one_mem _

variable (D R) in
/-- Each element of the Weyl group has a lift. -/
lemma exists_mem_lifts (w : D.cartan.toCoxeterMatrix.Group) : ∃ n, (n, w) ∈ lifts D R := by
  induction w using D.cartan.toCoxeterMatrix.toCoxeterSystem.simple_induction with
  | simple i => exact ⟨_, weylElt_mem_lifts i⟩
  | one => exact ⟨1, one_mem_lifts⟩
  | mul v w hv hw =>
    obtain ⟨n, hn⟩ := hv
    obtain ⟨m, hm⟩ := hw
    exact ⟨n * m, mul_mem_lifts hn hm⟩

variable {R' : Type*} [CommRing R'] (f : R →+* R')

/-- Base change of the lifts. -/
lemma map_lifts : (lifts D R).map ((mapUnits f).prodMap (MonoidHom.id _)) = lifts D R' := by
  rw [lifts, lifts, MonoidHom.map_closure, ← Set.range_comp]
  exact congrArg (fun g ↦ Subgroup.closure (Set.range g))
    (funext fun i ↦ Prod.ext (mapUnits_weylElt f i) rfl)

lemma mapUnits_mem_lifts {n : (Operators D R)ˣ} {w : D.cartan.toCoxeterMatrix.Group}
    (h : (n, w) ∈ lifts D R) : (mapUnits f n, w) ∈ lifts D R' :=
  map_lifts (D := D) f ▸ ⟨_, h, rfl⟩

/-- Each lift comes from a lift over each ring. -/
lemma exists_mapUnits_eq {n : (Operators D R')ˣ} {w : D.cartan.toCoxeterMatrix.Group}
    (h : (n, w) ∈ lifts D R') : ∃ n', (n', w) ∈ lifts D R ∧ mapUnits f n' = n := by
  rw [← map_lifts f] at h
  obtain ⟨⟨n', w'⟩, h', h2⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
  exact ⟨n', h', rfl⟩

end ComplementaryLemmas.KacMoodyGroup
