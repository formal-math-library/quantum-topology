import Canon.Lemmas.ConfigurationSpace.PuncturedPlaneHomotopy
import Canon.Lemmas.ConfigurationSpace.Transport

/-!
# Configurations of points of the plane have trivial higher homotopy groups

The space of ordered tuples of distinct points of the plane is path connected and its homotopy
groups of dimension at least two are trivial. The proof is by induction: a null homotopy of the
first `n` points is followed by the last point (`ConfigurationSpace.exists_transport`), which
then moves in the plane without `0, …, n - 1`, whose homotopy groups are trivial.

## Main results

* `ConfigurationSpace.pathConnectedSpace`: connectedness.
* `ConfigurationSpace.subsingleton_homotopyGroup`: the higher homotopy groups are trivial.
* `ConfigurationSpace.subsingleton_homotopyGroup_of_isCoveringMap`: so are those of a space that
  these configurations cover.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace ConfigurationSpace

variable {n : ℕ}

/-- The first `n` points of a configuration. -/
def init (q : Tuples (n + 1)) : Tuples n :=
  ⟨Fin.init q.1, fun _ _ h => Fin.castSucc_injective n (q.2 h)⟩

/-- The first points depend continuously on the configuration. -/
theorem continuous_init : Continuous (init (n := n)) :=
  continuous_induced_rng.2 (continuous_pi fun k : Fin n =>
    (continuous_apply k.castSucc).comp continuous_subtype_val)

/-- Forgetting the last point, as a bundled map. -/
def initMap (n : ℕ) : C(Tuples (n + 1), Tuples n) := ⟨init, continuous_init⟩

/-- A configuration with one more point. -/
def snoc (q : Tuples n) (w : ℂ) (h : ∀ k, w ≠ q.1 k) : Tuples (n + 1) :=
  ⟨Fin.snoc q.1 w, Fin.snoc_injective_iff.2 ⟨q.2, by rintro ⟨k, hk⟩; exact h k hk.symm⟩⟩

/-- A configuration is its first points and its last one. -/
theorem snoc_init (q : Tuples (n + 1)) (h : ∀ k, q.1 (Fin.last n) ≠ (init q).1 k) :
    snoc (init q) (q.1 (Fin.last n)) h = q :=
  Subtype.ext (Fin.snoc_init_self q.1)

/-- The last point differs from the first ones. -/
theorem last_ne (q : Tuples (n + 1)) (k : Fin n) : q.1 (Fin.last n) ≠ (init q).1 k := fun h =>
  (Fin.castSucc_lt_last k).ne' (q.2 h)

/-- Adding a point is continuous. -/
theorem continuous_snoc {Z : Type*} [TopologicalSpace Z] {q : Z → Tuples n} {w : Z → ℂ}
    (hq : Continuous q) (hw : Continuous w) (h : ∀ z k, w z ≠ (q z).1 k) :
    Continuous fun z => snoc (q z) (w z) (h z) :=
  (Continuous.finSnoc (continuous_subtype_val.comp hq) hw).subtype_mk _

/-- The configuration `0, …, n - 1`. -/
def standard (n : ℕ) : Tuples n :=
  ⟨fun k => ((k : ℕ) : ℂ), fun _ _ h => Fin.val_injective (Nat.cast_injective h)⟩

/-- The last point moving in the plane without `0, …, n - 1`. -/
def fibreMap (n : ℕ) : C(PuncturedPlane.Points n, Tuples (n + 1)) :=
  ⟨fun z => snoc (standard n) z.1 fun k => z.2 k k.isLt,
    continuous_snoc continuous_const continuous_subtype_val _⟩

/-- The base point of the fibre over the standard configuration. -/
def standardPoint (n : ℕ) : PuncturedPlane.Points n :=
  ⟨(n : ℂ), fun _ hk h => hk.ne' (Nat.cast_injective h)⟩

/-- The fibre map sends its base point to the standard configuration. -/
theorem fibreMap_standardPoint (n : ℕ) : fibreMap n (standardPoint n) = standard (n + 1) := by
  refine Subtype.ext (funext fun k => ?_)
  induction k using Fin.lastCases with
  | last => simp [fibreMap, snoc, standard, standardPoint]
  | cast k => simp [fibreMap, snoc, standard]

/-- The ordered configurations of `n` points of the plane form a path connected space. -/
theorem pathConnectedSpace : ∀ n, PathConnectedSpace (Tuples n)
  | 0 =>
    { nonempty := ⟨standard 0⟩
      joined := fun x y => by
        rw [Subtype.ext (funext fun k => k.elim0) (a1 := x) (a2 := y)] }
  | n + 1 => by
    have hn := pathConnectedSpace n
    refine { nonempty := ⟨standard (n + 1)⟩, joined := ?_ }
    suffices H : ∀ x, Joined x (standard (n + 1)) from fun x y => (H x).trans (H y).symm
    intro x
    obtain ⟨γ⟩ := hn.joined (init x) (standard n)
    obtain ⟨W, hW0, hW, -⟩ := exists_transport
      (⟨fun p : I × Unit => γ p.1, by fun_prop⟩ : C(I × Unit, Tuples n))
      (ContinuousMap.const Unit (x.1 (Fin.last n))) fun _ k => by
        simpa using last_ne x k
    let δ : C(I, Tuples (n + 1)) := ⟨fun s => snoc (γ s) (W (s, ())) fun k => hW (s, ()) k,
      continuous_snoc γ.continuous (by fun_prop) _⟩
    let z : PuncturedPlane.Points n := ⟨W (1, ()), fun k hk => by
      have h := hW (1, ()) ⟨k, hk⟩
      change W (1, ()) ≠ (γ 1).1 ⟨k, hk⟩ at h
      rw [γ.target] at h
      exact h⟩
    have hδ0 : δ 0 = x := by
      refine (Subtype.ext ?_).trans (snoc_init x (last_ne x))
      simp [δ, snoc, hW0]
    have hδ1 : δ 1 = fibreMap n z := Subtype.ext (by simp [δ, fibreMap, snoc, z])
    have h1 : Joined x (fibreMap n z) := ⟨⟨δ, hδ0, hδ1⟩⟩
    refine h1.trans ?_
    rw [← fibreMap_standardPoint n]
    exact ((PuncturedPlane.pathConnectedSpace n).joined z (standardPoint n)).map
      (fibreMap n).continuous

/-- The homotopy groups of dimension at least two of the ordered configurations of points of the
plane are trivial. -/
theorem subsingleton_homotopyGroup (N : Type*) [Fintype N] [DecidableEq N] [Nontrivial N] :
    ∀ (n : ℕ) (x : Tuples n), Subsingleton (HomotopyGroup N (Tuples n) x)
  | 0, x => by
    rw [HomotopyGroup.subsingleton_iff]
    intro g
    rw [show g = GenLoop.const from GenLoop.ext _ _ fun y => Subtype.ext (funext fun k => k.elim0)]
  | n + 1, x => by
    refine HomotopyGroup.subsingleton_of_joined ((pathConnectedSpace (n + 1)).joined _ x) ?_
      (x := standard (n + 1))
    rw [HomotopyGroup.subsingleton_iff]
    intro f
    let pf : Ω^ N (Tuples n) (standard n) :=
      ⟨⟨fun y => init (f y), continuous_init.comp f.1.continuous⟩, fun y hy => by
        change init (f y) = _
        rw [show f y = standard (n + 1) from f.2 y hy]
        exact Subtype.ext (funext fun k => by simp [init, standard, Fin.init])⟩
    obtain ⟨F⟩ := HomotopyGroup.subsingleton_iff.1
      (subsingleton_homotopyGroup N n (standard n)) pf
    obtain ⟨W, hW0, hW, hWrest⟩ := exists_transport (Y := N → I) F.toContinuousMap
      ⟨fun y => (f y).1 (Fin.last n),
        (continuous_apply _).comp (continuous_subtype_val.comp f.1.continuous)⟩
      fun y k => by
        simpa [F.apply_zero, pf] using last_ne (f y) k
    have hbd : ∀ y ∈ Cube.boundary N, ∀ s, W (s, y) = (n : ℂ) := fun y hy s => by
      rw [hWrest y (fun s => (F.eq_fst s hy).trans (F.eq_fst 0 hy).symm) s]
      show (f y).1 (Fin.last n) = _
      rw [show f y = standard (n + 1) from f.2 y hy]
      simp [standard]
    let g : Ω^ N (PuncturedPlane.Points n) (standardPoint n) :=
      ⟨⟨fun y => ⟨W (1, y), fun k hk => by
          simpa [F.apply_one, standard] using hW (1, y) ⟨k, hk⟩⟩,
        Continuous.subtype_mk (by fun_prop) _⟩, fun y hy => Subtype.ext (hbd y hy 1)⟩
    let G : C(I × (N → I), Tuples (n + 1)) := ⟨fun p => snoc (F p) (W p) fun k => hW p k,
      continuous_snoc F.continuous W.continuous _⟩
    have h1 : f.1.HomotopicRel ((fibreMap n).comp g.1) (Cube.boundary N) := by
      refine ⟨{ toFun := G, continuous_toFun := G.continuous, map_zero_left := fun y => ?_,
                map_one_left := fun y => ?_, prop' := fun s y hy => ?_ }⟩
      · refine (Subtype.ext ?_).trans (snoc_init (f y) (last_ne (f y)))
        simp [G, snoc, hW0, F.apply_zero, pf]
      · refine Subtype.ext ?_
        simp [G, snoc, fibreMap, g, F.apply_one]
      · change G (s, y) = f y
        rw [show f y = standard (n + 1) from f.2 y hy, ← fibreMap_standardPoint n]
        refine Subtype.ext ?_
        simp [G, snoc, fibreMap, standardPoint, hbd y hy s, F.eq_snd s hy]
    refine h1.trans ?_
    obtain ⟨K⟩ := HomotopyGroup.subsingleton_iff.1
      (PuncturedPlane.subsingleton_homotopyGroup n N (standardPoint n)) g
    exact ⟨(K.compContinuousMap (fibreMap n)).cast rfl
      (ContinuousMap.ext fun y => fibreMap_standardPoint n)⟩

/-- A space that the ordered configurations cover has trivial higher homotopy groups. -/
theorem subsingleton_homotopyGroup_of_isCoveringMap {X : Type*} [TopologicalSpace X]
    {p : Tuples n → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (N : Type*) [Fintype N] [DecidableEq N] [Nontrivial N] (x : X) :
    Subsingleton (HomotopyGroup N X x) := by
  obtain ⟨q, rfl⟩ := hs x
  exact (hp.subsingleton_homotopyGroup_iff q).2 (subsingleton_homotopyGroup N n q)

end ConfigurationSpace
