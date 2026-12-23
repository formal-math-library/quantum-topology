/-
Pullbacks of bundles with weakly contractible total space.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.WeaklyContractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.CompactOpen

/-!
# Pullbacks of a bundle with weakly contractible total space

The criterion for the homotopy groups of a pullback to vanish needs only that the homotopy groups
of the total space vanish: a path in the total space, and a null homotopy of a loop, factor
through a contractible space.

## Main results

* `FusionFieldTheory.subsingleton_homotopyGroup_pullback_of_subsingleton`: the criterion.
-/

open Set Metric Topology unitInterval CobordismGeneral.StructureGroup
open scoped Topology.Homotopy

namespace FusionFieldTheory

variable {E : Type*} [TopologicalSpace E]

/-- The paths with a fixed end form a contractible space. -/
theorem contractibleSpace_pathsTo (e₀ : E) : ContractibleSpace {γ : C(I, E) // γ 1 = e₀} := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨ContinuousMap.const I e₀, rfl⟩, ⟨?_⟩⟩
  let m : C(I × I, I) :=
    ⟨fun z => ⟨max (z.1 : ℝ) z.2, le_max_of_le_left z.1.2.1, max_le z.1.2.2 z.2.2.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let H : C((I × {γ : C(I, E) // γ 1 = e₀}) × I, E) :=
    ⟨fun z => z.1.2.1 (m (z.1.1, z.2)),
      continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (m.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  have hH : ∀ z, H.curry z 1 = e₀ := fun z => by
    change z.2.1 (m (z.1, 1)) = e₀
    exact Eq.trans (congrArg z.2.1 (Subtype.ext (max_eq_right z.1.2.2))) z.2.2
  refine
    { toFun := fun z => ⟨H.curry z, hH z⟩
      continuous_toFun := H.curry.continuous.subtype_mk hH
      map_zero_left := fun γ => Subtype.ext (ContinuousMap.ext fun s => ?_)
      map_one_left := fun γ => Subtype.ext (ContinuousMap.ext fun s => ?_) }
  · exact congrArg γ.1 (Subtype.ext (max_eq_right s.2.1))
  · exact (congrArg γ.1 (Subtype.ext (max_eq_left s.2.2))).trans γ.2

variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F]

/-- **The criterion for a weakly contractible total space.** If maps of cubes into `X` compress
into the filtration and maps of spheres into a stage extend over discs compatibly with given
discs in `B`, the pullback of a locally trivial map whose total space has trivial homotopy groups
has trivial homotopy groups. -/
theorem subsingleton_homotopyGroup_pullback_of_subsingleton (p : C(E, B))
    (hE : ∀ (k : ℕ) (e : E), Subsingleton (HomotopyGroup.Pi k E e))
    (hp : ∀ b, ∃ e : Bundle.Trivialization F p, b ∈ e.baseSet)
    (f : C(X, B)) (S : ℕ → Set X) (hS : ∀ k, S 0 ⊆ S k)
    (hcomp : ∀ (k : ℕ) (a : C(Fin k → I, X)),
      ∃ a' : C(Fin k → I, X), range a' ⊆ S k ∧ a.HomotopicRel a' {y | a y ∈ S k})
    (hext : ∀ (k : ℕ) (a : C(sphere (0 : Fin (k + 1) → ℝ) 1, X))
      (b : C(closedBall (0 : Fin (k + 1) → ℝ) 1, B)), range a ⊆ S k →
      (∀ s, f (a s) = b ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ A : C(closedBall (0 : Fin (k + 1) → ℝ) 1, X),
        (∀ s : sphere (0 : Fin (k + 1) → ℝ) 1, A ⟨s.1, sphere_subset_closedBall s.2⟩ = a s) ∧
          ∀ y, f (A y) = b y)
    (k : ℕ) (q : {q : X × E // p q.2 = f q.1}) :
    Subsingleton (HomotopyGroup.Pi k {q : X × E // p q.2 = f q.1} q) := by
  obtain ⟨q₀, hq₀, hjq⟩ := exists_joined_of_compress hp (hcomp 0) q
  rcases k with _ | m
  · refine (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) q).subsingleton_congr.2 ⟨?_⟩
    intro u v
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        obtain ⟨u₀, hu₀, hu⟩ := exists_joined_of_compress hp (hcomp 0) u
        obtain ⟨v₀, hv₀, hv⟩ := exists_joined_of_compress hp (hcomp 0) v
        have := hE 0 u₀.1.2
        have : Subsingleton (ZerothHomotopy E) :=
          (HomotopyGroup.pi0EquivZerothHomotopy (X := E) (x := u₀.1.2)).symm.subsingleton
        obtain ⟨ω⟩ : Joined u₀.1.2 v₀.1.2 := Quotient.exact (this.elim
          (Quotient.mk _ u₀.1.2) (Quotient.mk _ v₀.1.2))
        -- the path factors through an interval
        let p' : C(I, B) := p.comp ω.toContinuousMap
        have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
        let u' : {z : X × I // p' z.2 = f z.1} :=
          ⟨(u₀.1.1, 0), (congrArg p ω.source).trans u₀.2⟩
        let v' : {z : X × I // p' z.2 = f z.1} :=
          ⟨(v₀.1.1, 1), (congrArg p ω.target).trans v₀.2⟩
        let μ : C({z : X × I // p' z.2 = f z.1}, {z : X × E // p z.2 = f z.1}) :=
          ⟨fun z => ⟨(z.1.1, ω z.1.2), z.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
        obtain ⟨γ⟩ := joined_of_mem (hext 0) (q := u') (q' := v') hu₀ hv₀
        have hμu : μ u' = u₀ := Subtype.ext (Prod.ext rfl ω.source)
        have hμv : μ v' = v₀ := Subtype.ext (Prod.ext rfl ω.target)
        have hj : Joined u₀ v₀ := ⟨(γ.map μ.continuous).cast hμu.symm hμv.symm⟩
        exact Quotient.sound ((hu.symm.trans hj).trans hv)
  refine HomotopyGroup.subsingleton_of_joined hjq (HomotopyGroup.subsingleton_iff.2 fun c => ?_)
  obtain ⟨c', hcc', hc'⟩ := exists_homotopic_mem hp (hcomp (m + 1)) (hS _ hq₀) c
  refine hcc'.trans ?_
  obtain ⟨N⟩ := HomotopyGroup.subsingleton_iff.1 (hE (m + 1) q₀.1.2)
    ⟨⟨fun y => (c' y).1.2, by fun_prop⟩, fun y hy => congrArg (fun z => z.1.2) (c'.2 y hy)⟩
  -- the null homotopy factors through the paths ending at the base point
  have := contractibleSpace_pathsTo q₀.1.2
  let T : C((Fin (m + 1) → I) × I, E) := ⟨fun z => N (z.2, z.1), by fun_prop⟩
  have hN1 : ∀ y, T.curry y 1 = q₀.1.2 := fun y => N.apply_one y
  let p' : C({γ : C(I, E) // γ 1 = q₀.1.2}, B) :=
    ⟨fun γ => p (γ.1 0), p.continuous.comp ((continuous_eval_const 0).comp continuous_subtype_val)⟩
  let μ : C({z : X × {γ : C(I, E) // γ 1 = q₀.1.2} // p' z.2 = f z.1},
      {z : X × E // p z.2 = f z.1}) :=
    ⟨fun z => ⟨(z.1.1, z.1.2.1 0), z.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let z₀ : {z : X × {γ : C(I, E) // γ 1 = q₀.1.2} // p' z.2 = f z.1} :=
    ⟨(q₀.1.1, ⟨ContinuousMap.const I q₀.1.2, rfl⟩), q₀.2⟩
  let d : Ω^ (Fin (m + 1)) {z : X × {γ : C(I, E) // γ 1 = q₀.1.2} // p' z.2 = f z.1} z₀ :=
    ⟨⟨fun y => ⟨((c' y).1.1, ⟨T.curry y, hN1 y⟩),
        (congrArg p (N.apply_zero y)).trans (c' y).2⟩,
      Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp c'.1.continuous)).prodMk
        (T.curry.continuous.subtype_mk hN1)) _⟩,
      fun y hy => Subtype.ext (Prod.ext (congrArg (fun z => z.1.1) (c'.2 y hy))
        (Subtype.ext (ContinuousMap.ext fun t =>
          (N.eq_snd t hy).trans rfl)))⟩
  obtain ⟨H⟩ := genLoop_homotopic_const_of_mem (hext (m + 1)) (q₀ := z₀) (hS _ hq₀) d hc'
  refine ⟨{
    toFun := fun z => μ (H z)
    continuous_toFun := μ.continuous.comp H.continuous
    map_zero_left := fun y =>
      (congrArg μ (H.apply_zero y)).trans (Subtype.ext (Prod.ext rfl (N.apply_zero y)))
    map_one_left := fun y => congrArg μ (H.apply_one y)
    prop' := fun t y hy => ?_ }⟩
  change μ (H (t, y)) = c' y
  exact (congrArg μ ((H.eq_fst t hy).trans (d.2 y hy))).trans (c'.2 y hy).symm

end FusionFieldTheory
