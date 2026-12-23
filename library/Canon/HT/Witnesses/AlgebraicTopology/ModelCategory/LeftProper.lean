import Canon.AlgebraicTopology.ModelCategory.LeftProper
import Canon.AlgebraicTopology.ModelCategory.LeftProper.Sanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.LeftProper

def acyclicCWPairGeneratorsAleph0 :
    (TopPair.Sanity.constTheory (AddCommGrpCat.of PUnit)).AcyclicCWPairGenerators
      Cardinal.aleph0 :=
  TopPair.Sanity.acyclicCWPairGeneratorsAleph0

end HT.Witnesses.AlgebraicTopology.ModelCategory.LeftProper
