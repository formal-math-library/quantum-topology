/-
The surgery invariant and the direction in which a ribbon stands for its colour.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Surgery
import Canon.Lemmas.QuantumGroup.UnrolledDuality

/-!
# The direction in which a ribbon stands for its colour

In the surgery invariant `N(M, T, ω)` a ribbon stands for its colour where it is directed upwards.
The other convention gives the same invariant: every graph `T` has a graph `T'` with the same
ribbons directed the other way such that `N(M, T', -ω) = N(M, T, ω)` for all classes `ω`.

* `CGP.exists_reversal_isSurgeryValue_iff`: the graph `T'` and its colours.
-/

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CGP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} [NeZero r]

/-- The simple modules `V_α`, with `α` not an integer or an integer multiple of `r`, are
self-dual. -/
theorem isSelfDual_of_simple {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ReversedRibbons.IsSelfDual (typicalModule r α) := by
  have hr : 0 < r := NeZero.pos r
  let j : Fin r := ⟨r - 1, Nat.sub_lt hr one_pos⟩
  obtain ⟨e⟩ := WeightModuleB.nonempty_typicalModule_iso (β := -α)
    (hα.imp (fun h a ha => h (-a) (by rw [Int.cast_neg, ← ha, neg_neg]))
      fun ⟨a, ha⟩ => ⟨-a, by rw [ha, Int.cast_neg, neg_mul]⟩)
    ((typicalModule r α)ᘁ : WeightModuleB r)
    ((Subspace.dual_finrank_eq (K := ℂ) (V := Fin r → ℂ)).trans (Module.finrank_fin_fun ℂ))
    (x := (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)))
    (fun h => by simpa using LinearMap.congr_fun h (Pi.single j 1))
    (WeightModuleB.rightDual_typicalModule_E_proj_last α j (Nat.sub_add_cancel hr)) (by
      refine (WeightModuleB.rightDual_typicalModule_H_proj _ _).trans ?_
      rw [show (j : ℕ) = r - 1 from rfl, Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_one]
      congr 1
      ring)
  exact ⟨(WeightModuleB.nonempty_cartan_typicalModule_iso hα).some ≪≫ e⟩

/-- **The surgery invariant does not depend on the direction in which a ribbon stands for its
colour.**  For every ribbon graph `T` there is a graph `T'` with the ribbons of `T` directed the
other way and with the coupons of `T`, such that `N(M, T', -ω) = N(M, T, ω)` for all classes `ω`.
The colour `V` becomes the module `c V` whose dual is the twist of `V` by the Cartan involution;
this is `V` itself for the modules `V_α`, with `α` not an integer or an integer multiple of `r`.
The colours of the coupons are the twists of those of `T`. -/
theorem exists_reversal_isSurgeryValue_iff [Nonempty M]
    (T : RibbonGraphB.InManifold (WeightModuleB r) o) :
    ∃ (c : WeightModuleB r → WeightModuleB r) (T' : RibbonGraphB.InManifold (WeightModuleB r) o)
      (ι : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ)),
      (∀ V, Nonempty ((WeightModuleB.cartan r).obj V ≅ (c V)ᘁ)) ∧
      (∀ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
        c (typicalModule r α) = typicalModule r α) ∧
      T'.strands = (fun z => ⟨z.1, -z.2.1, z.2.2.1, c z.2.2.2⟩) '' T.strands ∧
      (∀ s f, (s, f) ∈ T'.coupons → ∃ g, (s, g) ∈ T.coupons ∧
        Nonempty (f ≅ (WeightModuleB.cartan r).mapArrow.obj g)) ∧
      (∀ s g, (s, g) ∈ T.coupons → ∃ f, (s, f) ∈ T'.coupons ∧
        Nonempty (f ≅ (WeightModuleB.cartan r).mapArrow.obj g)) ∧
      (∀ y, (ι y : M) = y) ∧
      ∀ (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ),
        IsSurgeryValue r T'
            (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x ↔
          IsSurgeryValue r T w x := by
  obtain ⟨c, hc, ⟨i⟩⟩ := ReversedRibbons.exists_colour (r := r)
  obtain ⟨T', h⟩ :=
    ReversedRibbons.exists_isReversed (ReversedRibbons.isRibbon_twist r) (WeightModuleB.cartan r) i
      T
  exact ⟨c, T', ⟨fun y => ⟨y, fun hy => y.2 (h.support_eq.ge hy)⟩, by fun_prop⟩, fun V => ⟨i V⟩,
    fun α hα => hc _ (isSelfDual_of_simple hα), h.strands_eq, fun s f hf => h.exists_mem_coupons hf,
    fun s g hg => h.exists_mem_coupons_reversed hg, fun _ => rfl,
    fun w x => h.isSurgeryValue_iff hc fun _ => rfl⟩

end CGP

end
