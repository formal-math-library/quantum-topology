import Canon.AlgebraicTopology.DoldKan.GammaLax
import Canon.CategoryTheory.Enriched.DGNerve.TruncAssoc
import Canon.CategoryTheory.Enriched.DGNerve.Vertex

universe w u

namespace DGNerve

open CategoryTheory

theorem laxLaws : LaxLaws truncData where
  pinμ := truncData_muPin
  pinε := truncData_epsPin
  laws := truncLaws
  nLaws := nLaws

theorem dgLaws (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C] :
    DGLaws k C where
  comm := DGComp.dgCompComm k
  idComp := DGComp.dgIdComp k
  compId := DGComp.dgCompId k
  assoc := DGComp.dgCompAssoc k

@[instance_reducible]
noncomputable def cDelta (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C] :
    EnrichedCategory SSet.{0} (CDelta k C) :=
  cDeltaEnriched k C truncData laxLaws (dgLaws k C)

theorem underlyingLaws (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{0} k C] :
    UnderlyingLaws k truncData laxLaws (dgLaws k C) :=
  underlyingLaws_of k truncData laxLaws (dgLaws k C)

end DGNerve
