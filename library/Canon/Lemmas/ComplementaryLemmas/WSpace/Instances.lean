import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.Lemmas.ComplementaryLemmas.WSpace.FiniteCW

/-!
# Finite based CW-spaces are compact Hausdorff spaces

The objects of the category `PointedTop.FiniteCW` are compact Hausdorff spaces, and its spaces of
based maps, with the compact-open topology, are compactly generated.
-/

universe w u

open CategoryTheory PointedTop Topology

namespace ComplementaryLemmas

instance t2Space_finiteCW (K : FiniteCW.{u}) : T2Space K.obj := K.property.1

instance compactSpace_finiteCW (K : FiniteCW.{u}) : CompactSpace K.obj := by
  obtain ⟨-, _, _⟩ := K.property
  exact compactSpace_of_finiteCW K.obj

/-- The spaces of based maps of the category of finite based CW-spaces, with the compact-open
topology, are compactly generated. -/
instance uCompactlyGeneratedSpace_finiteCW (K L : FiniteCW.{u}) :
    UCompactlyGeneratedSpace.{w} (K.obj ⟶ L.obj) := by
  obtain ⟨_, _, _⟩ := K.property
  obtain ⟨_, _, _⟩ := L.property
  exact uCompactlyGeneratedSpace_basedMaps K.obj.base L.obj.base

end ComplementaryLemmas
