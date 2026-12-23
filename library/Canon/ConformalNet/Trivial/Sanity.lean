import Canon.ConformalNet.Trivial
import Canon.ConformalNet.Axioms
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# Tests for the trivial net

* Every element of every algebra is a number, and every embedding fixes the numbers.
* Reversing all intervals gives the trivial net back.
* It acts on a line, so it is not the sum of the two points of `SmallNets.twoPointNet`.
* Every net whose algebras consist of numbers is the trivial net.
-/

noncomputable section

namespace ConformalNet.TrivialTests

open VonNeumannAlgebra VonNeumannAlgebra.Plane SmallNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- All elements are numbers. -/
theorem exists_eq_smul_one (I : Interval) (x : (Net.trivial.alg I).Elements) :
    ∃ c : ℂ, x = c • 1 :=
  ScalarBimodule.isScalar x

/-- Embeddings fix the numbers. -/
theorem map_smul_one {I J : Interval} (f : Interval.Emb I J) (c : ℂ) :
    Net.trivial.map f (c • 1) = c • 1 :=
  rfl

/-- A line carries each algebra. -/
theorem finrank_space (I : Interval) : Module.finrank ℂ (Net.trivial.alg I).space = 1 :=
  Module.finrank_self ℂ

/-- The opposite of the trivial net is the trivial net. -/
theorem isDirectSum_reverse : Net.trivial.reverse.IsDirectSum fun _ : Fin 1 => Net.trivial :=
  ⟨fun _ _ => StarAlgHom.id ℂ _, fun _ _ _ _ _ => rfl, fun _ =>
    ⟨fun _ _ h => congrFun h 0, fun c => ⟨c 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩⟩⟩

/-- The trivial net is the only net whose algebras consist of numbers, up to isomorphism. -/
theorem isDirectSum_of_forall_smul_one (A : Net) [∀ I, Nontrivial (A.alg I).space]
    (h : ∀ I (x : (A.alg I).Elements), ∃ c : ℂ, x = c • 1) :
    Net.trivial.IsDirectSum fun _ : Fin 1 => A := by
  refine ⟨fun _ I => (ScalarBimodule.act (A.alg I).space).codRestrict _ fun x =>
    (A.alg I).alg.smul_one_mem _, fun _ I J f x => ?_, fun I => ⟨fun x y hxy => ?_, fun y => ?_⟩⟩
  · exact ((map_smul (A.map f) _ _).trans (congrArg _ (A.map_one f))).symm
  · have hc := smul_left_injective ℂ one_ne_zero (congrArg Subtype.val (congrFun hxy 0))
    rw [ScalarBimodule.eq_smul_one x, ScalarBimodule.eq_smul_one y, hc]
  · obtain ⟨c, hc⟩ := h I (y 0)
    refine ⟨c • 1, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0, hc]
    exact (map_smul _ c _).trans (congrArg _ (map_one _))

/-- The two-point net is not the trivial net. -/
theorem not_isDirectSum_twoPointNet :
    ¬ twoPointNet.IsDirectSum fun _ : Fin 1 => Net.trivial := by
  rintro ⟨π, -, hb⟩
  let I : Interval := ⟨0, 1, one_pos⟩
  let x : (twoPointNet.alg I).Elements := ⟨first, first_mem_diag⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_one I (π 0 I x)
  have hx : x = c • 1 := (hb I).1 <| funext fun i => by
    rw [Subsingleton.elim i 0]
    show π 0 I x = π 0 I (c • 1)
    rw [map_smul, map_one]
    exact hc
  have hv : first = c • (1 : Space →L[ℂ] Space) := congrArg Subtype.val hx
  have h0 := congrFun (congrFun (congrArg mat hv) 0) 0
  have h1 := congrFun (congrFun (congrArg mat hv) 1) 1
  simp [first, mat_smul] at h0 h1
  rw [← h1] at h0
  exact one_ne_zero h0

end ConformalNet.TrivialTests

end
