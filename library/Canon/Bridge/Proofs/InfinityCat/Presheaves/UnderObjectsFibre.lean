import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.Proofs.AdjunctionUnit

/-!
# The fibres of the objects under an object

The homotopy of a map into the objects under `x` determines the map, and over a vertex `z` it is a
family of arrows from `x` to `z`: the fibre over `z` is `Map(x, z)`.

## Main results

* `InfinityCat.altSliceUnder.mk_injective`
* `InfinityCat.altSliceUnder.exists_isIso_fibre`: the fibre is the mapping space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A fibre is the base change to the vertex. -/
theorem isPullback_fibre {E S : SSet.{u}} (q : E ⟶ S) (s : S _⦋0⦌) :
    IsPullback (fibre q s).ι (stdSimplex.isTerminalObj₀.from _) q
      (SSet.const s : Δ[0] ⟶ S) := by
  refine IsPullback.mk' (by rw [fibre_ι_comp, comp_const])
    (fun Z φ φ' h _ => (cancel_mono (fibre q s).ι).1 h) fun Z a b h => ?_
  exact ⟨Subcomplex.lift a (range_le_fibre q s a (by rw [h, comp_const])), Subcomplex.lift_ι _ _,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩

namespace altSliceUnder

variable {C Z : SSet.{u}} {x : C _⦋0⦌}

/-- The homotopy of a map into the objects under `x` is determined by the map. -/
theorem mk_injective {G G' : Z ⊗ Δ[1] ⟶ C} {h : ι₀ ≫ G = SSet.const x}
    {h' : ι₀ ≫ G' = SSet.const x} (e : mk G h = mk G' h') : G = G' := by
  have e' := congrArg
    (lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) ▷ Δ[1] ≫ ·) (altSlice.eq_of_lift_eq e).1
  simpa only [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp] using e'

/-- The fibre over `z` of the objects under `x` is the mapping space from `x` to `z`, by the
homotopy of its inclusion. -/
theorem exists_isIso_fibre {z : C _⦋0⦌} {F : SSet.{u}} {i : F ⟶ altSliceUnder x} {t : F ⟶ Δ[0]}
    (hF : IsPullback i t (altSlice.forget _) (SSet.const z)) (G : F ⊗ Δ[1] ⟶ C)
    (hG₀ : ι₀ ≫ G = SSet.const x) (hG : mk G hG₀ = i) :
    ∃ θ : F ⟶ SSet.mapSpace C x z, IsIso θ ∧ MapSpace.family θ = G := by
  have hG₁ : ι₁ ≫ G = SSet.const z := by
    rw [← mk_forget G hG₀, hG, hF.w, comp_const]
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq G hG₀ hG₁
  let ψ : SSet.mapSpace C x z ⟶ F := hF.lift (mk (mapSpaceEval C x z) MapSpace.ι₀_eval)
    (stdSimplex.isTerminalObj₀.from _) (by rw [mk_forget, MapSpace.ι₁_eval, comp_const])
  refine ⟨θ, ⟨ψ, ?_, ?_⟩, hθ⟩
  · refine hF.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hF.lift_fst, comp_mk, Category.id_comp, ← hG]
    congr 1
  · refine mapSpace_hom_ext ?_
    rw [comp_whiskerRight_assoc, id_whiskerRight, Category.id_comp,
      show θ ▷ Δ[1] ≫ mapSpaceEval C x z = G from hθ]
    refine mk_injective (h := ?_) (h' := MapSpace.ι₀_eval) ?_
    · rw [ι₀_comp_assoc, hG₀, comp_const]
    · rw [← comp_mk ψ G hG₀, hG, hF.lift_fst]

end altSliceUnder

end InfinityCat
