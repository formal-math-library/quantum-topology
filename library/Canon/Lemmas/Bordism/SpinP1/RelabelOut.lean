/-
Reading the outgoing end of a spin bordism with p₁-structure through a diffeomorphism.
-/
import Canon.Lemmas.Bordism.SpinP1.MappingCylinder

/-!
# The outgoing end of a spin bordism with `p₁`-structure

The outgoing end of a bordism may be read through a diffeomorphism `g` that carries both structures.
This is gluing with the mapping cylinder of `g`.

## Main definitions

* `BordismB.SpinP1Bordism.relabelOut`: a bordism, its outgoing end read through a diffeomorphism.

## Main results

* `BordismB.SpinP1Bordism.exists_isGluing_relabelOut`: gluing with a mapping cylinder.
* `BordismB.SpinP1Bordism.equiv_relabel_of_diffeomorph`: a diffeomorphism of bordisms over
  diffeomorphisms of the ends.
-/

open Set Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

/-- Frames pushed along a diffeomorphism and back. -/
theorem Manifold.OrientedFrameBundle.push_push_of_rightInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] {o : Orientation I M} {o' : Orientation I M'}
    {f : M → M'} {g : M' → M} (hf : o.Preserves o' f) (hg : o'.Preserves o g)
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 g) (h : ∀ y, f (g y) = y)
    (p : OrientedFrameBundle o') : push hf hc (push hg hd p) = p := by
  have e : f ∘ g = id := funext h
  refine (push_push hg hf (e ▸ Orientation.Preserves.id o') hd hc p).trans
    ((isImageFrame_push _ _ p).eq ⟨(h _).symm, fun i => ?_⟩)
  rw [e, tangentMap_id]
  rfl

namespace BordismB

section Frames

variable {M N P : ClosedOrientedManifold 2} {W : BordismB M N}
  {g : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.carrier} (hg : N.orientation.Preserves P.orientation g)
include hg

/-- Frames of the outgoing end, read through a diffeomorphism. -/
theorem isEndFrame_relabelOut_iff (hd : ContMDiff (𝓡 2) (𝓡 2) 1 g.symm) {s : ℝ}
    {p : OrientedFrameBundle P.orientation} {a : OrientedFrameBundle W.orientation} :
    (W.relabelOut g hg).IsEndFrame (W.relabelOut g hg).outCollar s p a ↔
      W.IsEndFrame W.outCollar s (push hg.diffeomorph_symm hd p) a := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  refine Eq.congr_right (tangentMap_comp_at (g := fun x => W.outCollar (halfLineMk 0, x))
    (f := g.symm) (p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i))
    ((W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) (hd.mdifferentiable (by simp) _))

/-- The frames of the ends are not changed when the outgoing end is read through a
diffeomorphism. -/
theorem endFrames_relabelOut : (W.relabelOut g hg).endFrames = W.endFrames := by
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 g := g.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡 2) (𝓡 2) 1 g.symm := g.symm.contMDiff.of_le (by simp)
  refine Set.ext fun a => or_congr_right
    ⟨fun ⟨_, hp⟩ => ⟨_, (isEndFrame_relabelOut_iff hg hd).1 hp⟩,
      fun ⟨p, hp⟩ => ⟨push hg hc p, (isEndFrame_relabelOut_iff hg hd).2 ?_⟩⟩
  rwa [push_push_of_rightInverse hg.diffeomorph_symm hg hd hc g.symm_apply_apply]

end Frames

namespace SpinP1Bordism

variable {R S T U : SpinP1Surface} {g : T.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.manifold.carrier}
  {hg : T.manifold.orientation.Preserves U.manifold.orientation g}

/-- The bordism `W`, its outgoing end read through a diffeomorphism `g` that carries both
structures. -/
def relabelOut (W : SpinP1Bordism S T) (g : T.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.manifold.carrier)
    (hg : T.manifold.orientation.Preserves U.manifold.orientation g)
    (h : T.spin.IsPullback g U.spin univ ∧ T.p1Structure.IsPullback g U.p1Structure) :
    SpinP1Bordism S U where
  bordism := W.bordism.relabelOut g hg
  p1Structure := W.p1Structure
  p1_inCollar := W.p1_inCollar
  p1_outCollar := (W.toP1Cobordism.relabelOut (N' := U.toP1Surface) g
    ⟨hg, fun y u => (h.2 y u).symm⟩).restrict_outCollar
  spin := W.spin
  spin_inCollar := W.spin_inCollar
  spin_outCollar := fun p₁ p₂ γ => by
    have hc : ContMDiff (𝓡 2) (𝓡 2) 1 g := g.contMDiff.of_le (by simp)
    have hd : ContMDiff (𝓡 2) (𝓡 2) 1 g.symm := g.symm.contMDiff.of_le (by simp)
    obtain ⟨a, b, δ, hδ, e⟩ := W.spin_outCollar _ _ (γ.map (push hg.diffeomorph_symm hd).continuous)
    refine ⟨a, b, δ, fun t => (isEndFrame_relabelOut_iff hg hd).2 (hδ t), e.trans ?_⟩
    have h' : U.spin.IsPullback g.symm T.spin univ :=
      (h.1.symm hg hg.diffeomorph_symm hc hd g.apply_symm_apply g.symm_apply_apply).mono fun p _ =>
        ⟨_, mem_univ _, push_push_of_rightInverse hg hg.diffeomorph_symm hc hd g.apply_symm_apply p⟩
    rw [← h'.comap_eq hg.diffeomorph_symm hd]
    rfl

/-- Gluing a bordism, its outgoing end read through `g`, is gluing to a bordism whose incoming end
is read through `g`. -/
theorem IsGluing.relabelIn_of_relabelOut {W₁ : SpinP1Bordism S T} {W₂ : SpinP1Bordism U R}
    {X : SpinP1Bordism S R} {j₁ j₂} (h)
    (e : (W₁.relabelOut g hg h).IsGluing W₂ X j₁ j₂) :
    W₁.IsGluing (W₂.relabelIn g hg h) X j₁ j₂ :=
  ⟨⟨(BordismB.IsGluing.relabelOut_left_iff g hg).1 e.1.1,
    e.1.2.1.mono (endFrames_relabelOut hg).ge, e.1.2.2.mono (endFrames_relabelIn_subset hg)⟩, e.2⟩

/-- **Gluing the mapping cylinder of `g` at the outgoing end** reads this end through `g`. -/
theorem exists_isGluing_relabelOut (W : SpinP1Bordism S T) (h) :
    ∃ X j₁ j₂, W.IsGluing ((cylinder U).relabelIn g hg h) X j₁ j₂ ∧
      X.Equiv (W.relabelOut g hg h) := by
  obtain ⟨X, j₁, j₂, e, hX⟩ := exists_isGluing_self_cylinder (W.relabelOut g hg h)
  exact ⟨X, j₁, j₂, e.relabelIn_of_relabelOut h, hX⟩

/-- A diffeomorphism of bordisms that carries both structures, over diffeomorphisms `f` and `g` of
the ends: the bordisms represent one morphism when their ends are read through `f` and `g`. -/
theorem equiv_relabel_of_diffeomorph {X : SpinP1Bordism S T} {Y : SpinP1Bordism R U}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.manifold.carrier}
    {hf : S.manifold.orientation.Preserves R.manifold.orientation f}
    (ψ : X.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y.bordism.carrier)
    (hψ : X.bordism.orientation.Preserves Y.bordism.orientation ψ)
    (hin : ∀ t y, ψ (X.bordism.inCollar (t, y)) = Y.bordism.inCollar (t, f y))
    (hout : ∀ t y, ψ (X.bordism.outCollar (t, y)) = Y.bordism.outCollar (t, g y))
    (hσ : X.spin.IsPullback ψ Y.spin X.bordism.endFrames)
    (hα : X.p1Structure.IsPullback ψ Y.p1Structure) (h h') :
    (X.relabelOut g hg h).Equiv (Y.relabelIn f hf h') :=
  ⟨ψ, hψ, ⟨1, one_pos, fun p _ => hin p.1 p.2⟩, ⟨1, one_pos, fun p _ => (hout p.1 _).trans
    (congrArg (fun y => Y.bordism.outCollar (p.1, y)) (g.apply_symm_apply p.2))⟩,
    hσ.mono (endFrames_relabelOut hg).le, _, P1Lift.homotopic_equivalence.refl _, hα⟩

end SpinP1Bordism

end BordismB
