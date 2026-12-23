/-
The classes of handles of index zero and one.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.DiffeoClasses
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# Classes of handles

The morphisms of the category of closed surfaces which have a representative that is a handle of
index zero or one.  Relabelling the ends of a handle gives a handle, so this property is stable
under composition with classes of diffeomorphisms.

## Main definitions

* `BordismPresentation.Generation.handleClasses`: these morphisms.

## Main results

* `BordismPresentation.Handle.IsOneHandle.relabel`, `IsZeroHandle.relabel`: relabelling the ends.
* `BordismPresentation.Generation.handleClasses.translate`: the stability.
-/

open scoped Manifold ContDiff unitInterval
open Set Function CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

variable {L L' M M' : ClosedOrientedManifold 2} {W : BordismB L L'}
  (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hf : M.orientation.Preserves L.orientation f)
  (g : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : L'.orientation.Preserves M'.orientation g)

namespace Handle

/-- A cylinder on the incoming end becomes, read through a diffeomorphism of that end, one on
the incoming end of the relabelled bordism. -/
theorem IsEndCylinder.relabel {c : L.carrier × I → W.carrier} (hc : IsEndCylinder W c) :
    IsEndCylinder ((W.relabelOut g hg).relabelIn f hf) fun p => c (f p.1, p.2) where
  continuous := hc.continuous.comp
    ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  injective := fun p q hpq => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective hpq)
    exact Prod.ext (f.injective h₁) h₂
  apply_zero x := hc.apply_zero (f x)

/-- Relabelling the ends of a handle of index zero gives one. -/
theorem IsZeroHandle.relabel (hW : IsZeroHandle W) :
    IsZeroHandle ((W.relabelOut g hg).relabelIn f hf) := by
  obtain ⟨c, b, hc, hb, hbi, hcb⟩ := hW
  refine ⟨_, b, hc.relabel f hf g hg, hb, hbi, ?_⟩
  have hr : range (fun p : M.carrier × I => c (f p.1, p.2)) = range c :=
    (f.surjective.prodMap surjective_id).range_comp c
  exact (congrArg (IsCompl · (range b)) hr).mpr hcb

/-- Relabelling the ends of a handle of index one gives one, with the feet moved along. -/
theorem IsOneHandle.relabel {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    (hW : IsOneHandle W d) :
    IsOneHandle ((W.relabelOut g hg).relabelIn f hf) fun i => f.symm ∘ d i := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm⟩ := hW
  have hr : range (fun p : M.carrier × I => c (f p.1, p.2)) = range c :=
    (f.surjective.prodMap surjective_id).range_comp c
  refine ⟨⟨fun i =>
      (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff f.symm).2 (hd.isLocalDiffeomorph i),
    fun p q hpq => hd.injective (f.symm.injective hpq)⟩, _, h, hc.relabel f hf g hg, hh, hhi,
    ?_, fun z => (h0 z).trans ?_, fun z => (h1 z).trans ?_, fun q hq => hm q (hr ▸ hq)⟩
  · exact (congrArg (· ∪ range h) hr).trans hu
  all_goals exact congrArg (fun x => c (x, 1)) (f.apply_symm_apply _).symm

end Handle

namespace Generation

/-- The morphisms of the category of closed surfaces represented by a handle of index zero or
one. -/
def handleClasses : MorphismProperty (ClosedOrientedManifold 2) :=
  fun L L' x => ∃ W : BordismB L L', x = Hom.mk W ∧
    (Handle.IsZeroHandle W ∨ ∃ d, Handle.IsOneHandle W d)

/-- The property is stable under composition with classes of diffeomorphisms. -/
theorem handleClasses.translate {x : L ⟶ L'} (hx : handleClasses x) {a : M ⟶ L} {b : L' ⟶ M'}
    (ha : diffeoClasses 2 a) (hb : diffeoClasses 2 b) : handleClasses (a ≫ x ≫ b) := by
  obtain ⟨W, rfl, hW⟩ := hx
  obtain ⟨f, hf, g, hg, e⟩ := diffeoClasses.exists_eq_relabel W ha hb
  exact ⟨_, e, hW.imp (fun h => h.relabel f hf g hg) fun ⟨d, hd⟩ => ⟨_, hd.relabel f hf g hg⟩⟩

end Generation

end BordismPresentation
