import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# The points of a stackification

A set of points of a derived stack that contains the target of every edge starting in it and is
local along the descent cones spans a derived stack.  Hence, if a universal map to a derived stack
takes all its values in such a set, the set contains every point: the points of a stackification
are locally those of the original simplicial set.

## Main results

* `DerivedGeometry.isDerivedStack_fullSubcomplex`: local sets of points span derived stacks.
* `DerivedGeometry.forall_point_of_isUniversalMapTo`: the principle of locality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k)}

/-- The points in a set that contains targets of edges and is local along the descent cones form
a derived stack. -/
theorem isDerivedStack_fullSubcomplex (hW : IsDerivedStack W) (P : Set (W.left _⦋0⦌))
    (hedge : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (hcone : ∀ (c : DescentCone k) (f : c.cone ⟶ W),
      (∀ t, f.left.app _ (c.inclusion.left.app _ t) ∈ P) → ∀ t, f.left.app (op ⦋0⦌) t ∈ P) :
    IsDerivedStack (Over.mk ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom)) := by
  have hV : leftFibrations ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι P hedge) hW.1
  refine (isDerivedStack_iff hV).2 fun c => isLocalAlong_of_restricts hV ?_
  intro A B a ha
  refine LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  obtain ⟨w, hw, hwu, hwv⟩ := LeftLocalization.exists_extension
    ((isLocalAlong_iff_restricts c.inclusion hW.1).1 ((isDerivedStack_iff hW.1).1 hW c) a ha)
    (u ≫ (InfinityCat.fullSubcomplex W.left P).ι) (v ≫ (InfinityCat.fullSubcomplex W.left P).ι)
    ((Category.assoc _ _ _).trans hu) ((Category.assoc _ _ _).trans hv)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) huv).trans (Category.assoc _ _ _)))
  have hP : ∀ x : (c.cone.left ⊗ B) _⦋0⦌, w.app _ x ∈ P := by
    rintro ⟨t, q⟩
    let f : c.cone ⟶ W := Over.homMk (lift (𝟙 _) (SSet.const q) ≫ w) (by
      rw [Category.assoc, hw, lift_fst_assoc, Category.id_comp])
    have hval : ∀ t', f.left.app _ t' = w.app (op ⦋0⦌) (t', q) := fun t' =>
      congrArg (w.app _) (Prod.ext rfl (InitialVertex.const_app_zero q t'))
    refine hval t ▸ hcone c f (fun s => ?_) t
    rw [hval]
    have e : w.app (op ⦋0⦌) (c.inclusion.left.app _ s, q) = (v.app (op ⦋0⦌) (s, q)).1 :=
      congrArg (fun φ : c.diagram.left ⊗ B ⟶ W.left => φ.app (op ⦋0⦌) (s, q)) hwv
    rw [e]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (v.app (op ⦋0⦌) (s, q)).2
  refine ⟨Subcomplex.lift w (InfinityCat.range_le_fullSubcomplex w hP), ?_, ?_, ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Subcomplex.lift_ι _ _))).trans hw
  · exact (cancel_mono (InfinityCat.fullSubcomplex W.left P).ι).1
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans hwu)
  · exact (cancel_mono (InfinityCat.fullSubcomplex W.left P).ι).1
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans hwv)

/-- **The principle of locality for stackifications.** A set of points of a stackification that
contains the values of the universal map and the targets of edges starting in it, and is local
along the descent cones, contains every point. -/
theorem forall_point_of_isUniversalMapTo {T : Over (animatedAlgebras k)} {η : T ⟶ W}
    (hη : IsUniversalMapTo IsDerivedStack η) (P : Set (W.left _⦋0⦌))
    (hedge : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (hcone : ∀ (c : DescentCone k) (f : c.cone ⟶ W),
      (∀ t, f.left.app _ (c.inclusion.left.app _ t) ∈ P) → ∀ t, f.left.app (op ⦋0⦌) t ∈ P)
    (hT : ∀ t, η.left.app (op ⦋0⦌) t ∈ P) : ∀ w, w ∈ P := by
  let f : Over.mk ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom) ⟶ W :=
    Over.homMk (InfinityCat.fullSubcomplex W.left P).ι
  have hstack := isDerivedStack_fullSubcomplex hη.2.1 P hedge hcone
  have hι : leftFibrations f.left := leftFibrations_fullSubcomplex_ι P hedge
  have hweak := IsLocalAlong.isWeakEquivalence_precomp_lift hη.1 hstack.1 f hι
    (hη.2.2 W hη.1 hη.2.1) (hη.2.2 _ hstack.1 hstack) (𝟙 W)
  have := hι.kanComplex_mapOver (η.left ≫ (𝟙 W : W ⟶ W).left)
  have := hι.kanComplex_mapOver (𝟙 W : W ⟶ W).left
  obtain ⟨-, -, G, -⟩ := (isEquivalence_iff_isWeakEquivalence _).2 hweak
  have hl : Subcomplex.lift η.left (InfinityCat.range_le_fullSubcomplex η.left hT) ≫ f.left =
      η.left ≫ (𝟙 W : W ⟶ W).left :=
    (Subcomplex.lift_ι _ _).trans (Category.comp_id _).symm
  let z := G.app (op ⦋0⦌)
    ⟨fst _ _ ≫ Subcomplex.lift η.left (InfinityCat.range_le_fullSubcomplex η.left hT),
    by rw [Category.assoc, hl]⟩
  intro w
  have e : (z.1.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 0)).1 = w :=
    congrArg (fun φ => φ.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 0)) z.2
  exact e ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
    (z.1.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 0)).2

end DerivedGeometry
