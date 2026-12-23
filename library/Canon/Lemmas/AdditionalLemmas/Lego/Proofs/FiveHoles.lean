/-
Spheres with five holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FourLetters
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.OuterPieces

/-!
# Spheres with five holes

If the complexes of moves of the spheres with three and four holes and of the torus with one hole are
simply connected, then so is that of the sphere with five holes.

## Main results

* `AdditionalLemmas.Lego.isSimplyConnectedType_five`
-/

open scoped Manifold ContDiff Topology
open Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface SimpleGraph

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Ψ : ℂ → S}

/-- Functions of framed braids and bracketings are functions of classes of markings. -/
theorem exists_classFun {Γ : Type*} [One Γ] (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (F : FramedBraidGroup k → Bracketing Unit → Γ) :
    ∃ f : StandardMarkingClass X → Γ, ∀ v {t} (ht : size t = k),
      f (cls (wordStd hΨ hk v ht)) = F (framedBraid k v) t := by
  let c (y : FreeGroup (Fin (k - 1) ⊕ Fin k) × {t : Bracketing Unit // size t = k}) :=
    cls (wordStd hΨ hk y.1 y.2.2)
  have h : Function.FactorsThrough (fun y => F (framedBraid k y.1) y.2.1) c := fun y y' e => by
    obtain ⟨h1, h2⟩ := (cls_wordStd_eq_iff hΨ hk y.2.2 y'.2.2).1 e
    simp only [h1, h2]
  exact ⟨Function.extend c _ 1, fun v t ht => h.extend_apply 1 (v, ⟨t, ht⟩)⟩

/-- **Spheres with five holes.**  The complex of moves is simply connected, if those of the surfaces of
the types of moves are. -/
theorem isSimplyConnectedType_five (hm : SimpleMoves) : IsSimplyConnectedType 0 5 := by
  intro Y _ _ _ _ Z hY
  refine isSimplyConnectedWith_of_potentials hY (by norm_num) fun Γ _ θ hθ => ?_
  obtain ⟨Ψ, hΨ⟩ := exists_isParam Z hY (by norm_num)
  obtain ⟨F, hF⟩ := exists_isPotential hm hθ hY hΨ (by norm_num)
  obtain ⟨f, hf⟩ := exists_classFun hΨ (by norm_num) F
  have hF' : IsPotential hΨ (by norm_num) θ fun v _ ht => f (cls (wordStd hΨ (by norm_num) v ht)) := by
    simpa only [hf] using hF
  refine ⟨f, fun a b hab => ?_⟩
  obtain ⟨A, B, rfl, rfl, V, p, hV, hAB, hp, e⟩ := exists_insideWalk_of_adj hY hab
  rw [Walk.copy_rfl_rfl] at e
  have h1 : Joins θ V A B (θ (cls A) (cls B)) := ⟨p, hp, e ▸ mul_one _⟩
  exact h1.unique hm hθ hY hV hAB (hF'.fits hm hθ hY hAB.1 hV B hAB)

end AdditionalLemmas.Lego
