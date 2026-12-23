import Canon.AlgebraicTopology.Bordism.Genus
import Canon.AlgebraicTopology.Bordism.Genus.Sanity

section

noncomputable section

open OnePoint BordismGenusSanity

namespace HT.Witnesses.AlgebraicTopology.Bordism.Genus

/-- `SO(3) ↪ O(3)` models `O(3)⟨1⟩`: the oriented 3-plane bundles. -/
def soThreeModel : OrthogonalCoverModel 3 1 := soModel 3

/-- `MSO` is a `ConnectedCoverThomSpectrum 1`. -/
def orientedBordismSpectrum : ConnectedCoverThomSpectrum 1 := orientedBordism

end HT.Witnesses.AlgebraicTopology.Bordism.Genus

end
end
