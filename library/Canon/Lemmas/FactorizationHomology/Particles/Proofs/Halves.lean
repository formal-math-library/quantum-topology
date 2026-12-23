import Canon.Lemmas.FactorizationHomology.Particles.Decay
import Canon.Lemmas.FactorizationHomology.Particles.FramedDirection
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.Examples

/-!
# Little planes decay into two points

## Main definitions

* `FactorizationHomology.ParticleKind.halves`: a plane that is embedded in a surface gives the
  images of the points `1 / 2` and `-1 / 2`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.ParticleKind

variable (s : Bool)

/-- The points `1 / 2` and `-1 / 2` of the plane are different. -/
theorem halfPoint_injective :
    Function.Injective fun a : Bool => Surface.halfPoint s (cond a 1 (-1)) := fun a b h => by
  have h' : (cond a 1 (-1) / 2 : ℝ) = cond b 1 (-1) / 2 :=
    congrArg (fun x => ModelDisk.toPlane x 0) h
  revert h'
  cases a <;> cases b <;> norm_num

/-- An embedded plane decays into the images of the points `1 / 2` and `-1 / 2`. -/
def halves : Decay (planes s) (points s) Bool where
  part a M := ⟨fun e => ⟨Surface.Hom.toContinuousMap e (Surface.halfPoint s (cond a 1 (-1))),
      Surface.mem_planePoints_iff.2 ⟨e, _, rfl⟩⟩,
    ((continuous_eval_const _).comp
      (Surface.continuous_hom_toContinuousMap _ M)).subtype_mk _⟩
  part_act a _ _ f e := Subtype.ext (DFunLike.congr_fun (Surface.Hom.toContinuousMap_comp e f) _)
  body_part_subset _ _ _ := Set.singleton_subset_iff.2 ⟨_, rfl⟩
  disjoint h _ e := Set.disjoint_singleton.2 fun h' =>
    h (halfPoint_injective s ((Surface.Hom.isEmbedding e).1 h'))

end FactorizationHomology.ParticleKind

end
