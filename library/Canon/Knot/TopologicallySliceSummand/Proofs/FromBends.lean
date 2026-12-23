/-
Hom's summand from bends of the grid function near zero.
-/
import Canon.KnotFloer.Upsilon.Proofs.TopologicallySliceSplit
import Canon.Knot.ConcordanceGroup
import Canon.TopManifold.SliceKnot

/-!
# Hom's summand, from bends

The least weights of the classes of grid diagrams of a knot give a piecewise linear function
without any count of discs, and it is a homomorphism of the concordance group.  So the subgroup of
topologically slice classes has a summand of infinite rank as soon as these functions bend
arbitrarily close to zero on topologically slice knots.

## Main results

* `Grid.exists_function_of_levelClass`: the function of a knot.
* `Knot.exists_topologicallySlice_summand_of_bends`: the summand.
-/

open scoped Manifold
open Metric

namespace Grid

/-- **The function of a knot on its grid diagrams**: piecewise linear, zero at zero, and minus
twice the least weight of a class on every diagram. -/
theorem exists_function_of_levelClass
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ f : Set.Icc (0 : ℝ) 2 → ℝ, f ∈ piecewiseLinearFunctions 0 2 ∧
      f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
      ∀ (n : ℕ) (G : Diagram n) (μ : Fin n), G.Presents K →
        ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
          IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2) := by
  obtain ⟨n, G, -, hG⟩ := Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨ν, hν, hleast⟩ := G.exists_continuous_isLeast_hasLevelClass hG.comp_eq 0
    ⟨1, ⟨zero_le_one, one_le_two⟩, _, hasLevelClass_fourBallGenus one_pos one_le_two hG 0⟩
  obtain ⟨L, hL⟩ := G.exists_lines_of_isLeast_hasLevelClass hG.comp_eq 0
  set f : Set.Icc (0 : ℝ) 2 → ℝ := fun t => -2 * ν t with hf
  have hfc : Continuous f := by fun_prop
  have hpl : f ∈ piecewiseLinearFunctions 0 2 := by
    refine mem_piecewiseLinearFunctions_of_selection hfc
      (L.image fun l : ℤ × ℤ => ((l.1 : ℝ), (l.2 : ℝ))) fun t => ?_
    obtain ⟨l, hl, he⟩ := hL t t.2 _ (hleast t t.2)
    exact ⟨_, Finset.mem_image_of_mem _ hl, he⟩
  refine ⟨f, hpl, ?_, fun n' G' μ' hG' t ht => ?_⟩
  · -- near zero the function is at most `t` times the four-ball genus in absolute value
    set g : ℝ := (Knot.fourBallGenus K : ℝ)
    have hb : ∀ t ∈ Set.Ioc (0 : ℝ) 2, |ν t| ≤ t / 2 * g := fun t ht => by
      have hl := hleast t ⟨ht.1.le, ht.2⟩
      have h1 := hl.2 (hasLevelClass_fourBallGenus ht.1 ht.2 hG 0)
      have h2 := neg_fourBallGenus_le_of_hasLevelClass ht.1 ht.2 hG hl.1
      rw [abs_le]
      exact ⟨by linarith, h1⟩
    have h0 : |ν 0| ≤ 0 / 2 * g := ContinuousWithinAt.closure_le
      (s := Set.Ioc (0 : ℝ) 2) (f := fun t => |ν t|) (g := fun t => t / 2 * g)
      (by rw [closure_Ioc two_ne_zero.symm]; exact Set.left_mem_Icc.2 zero_le_two)
      hν.abs.continuousWithinAt (by fun_prop) hb
    simpa [hf] using h0
  · rw [show -(f t) / 2 = ν t by simp only [hf]; ring,
      show {s | G'.HasLevelClass μ' t s} = {s | G.HasLevelClass 0 t s} from
        Set.ext fun s => hasLevelClass_iff_of_presents ht t.2.2 hG' hG μ' 0 s]
    exact hleast t t.2

end Grid

namespace Knot

/-- **Hom's summand**, given that the least weights of topologically slice knots bend arbitrarily
close to zero. -/
theorem exists_topologicallySlice_summand_of_bends
    (hbend : ∀ ε > 0, ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      TopManifold.IsTopologicallySliceKnot K.carrier ∧ ∃ (n : ℕ) (G : Grid.Diagram n) (μ : Fin n),
        G.Presents K ∧ ¬ ∃ a b : ℝ, ∀ t s : ℝ, 0 < t → t ≤ ε → t ≤ 2 →
          IsLeast {r | G.HasLevelClass μ t r} s → -2 * s = a * t + b) :
    (∃ (G : Type) (_ : AddCommGroup G)
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G), IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        IsConcordanceGroup G c →
        ∃ T : AddSubgroup G,
          (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier} ∧
            ∃ A B : AddSubgroup G, A ⊓ B = ⊥ ∧ A ⊔ B = T ∧ Nonempty (A ≃+ (ℕ →₀ ℤ)) := by
  obtain ⟨hex, hsplit⟩ := KnotFloer.exists_topologicallySlice_split_of_agreement
    (P := fun K f => f ∈ piecewiseLinearFunctions 0 2 ∧
      f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
      ∀ (n : ℕ) (G : Grid.Diagram n) (μ : Fin n), G.Presents K →
        ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
          IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2))
    (fun K n G μ hG => ⟨Grid.exists_function_of_levelClass K,
      fun f hf => ⟨hf.1, hf.2.1, hf.2.2 n G μ hG⟩⟩) hbend
  refine ⟨hex, fun G _ c hc => ?_⟩
  obtain ⟨Φ, -, T, hT, K, hK, ψ, -, -, hcompl, hbij⟩ := hsplit G c hc
  set A₀ : AddSubgroup T := AddSubgroup.closure (Set.range fun n => ⟨c (K n), hK n⟩)
  set φ : T →+ (ℕ →₀ ℤ) := ψ.comp (Φ.addSubgroupMap T)
  refine ⟨T, hT, A₀.map T.subtype, φ.ker.map T.subtype, ?_, ?_, ?_⟩
  · rw [← AddSubgroup.map_inf_eq _ _ _ T.subtype_injective, hcompl.inf_eq_bot, AddSubgroup.map_bot]
  · rw [← AddSubgroup.map_sup, hcompl.sup_eq_top, ← AddMonoidHom.range_eq_map,
      AddSubgroup.range_subtype]
  · exact ⟨(A₀.equivMapOfInjective T.subtype T.subtype_injective).symm.trans
      (AddEquiv.ofBijective (φ.comp A₀.subtype) hbij)⟩

end Knot
