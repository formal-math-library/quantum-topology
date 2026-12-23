import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Canon.AlgebraicTopology.Quasicategory.Operad.Btop


universe u

open CategoryTheory Topology

namespace ContAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

def OrbitTopCat : Type u := OrbitCat G

namespace OrbitTopCat

noncomputable instance : Category.{u} (OrbitTopCat G) := inferInstanceAs (Category (OrbitCat G))

variable {G}

noncomputable instance (H K : OrbitTopCat G) : TopologicalSpace (H ⟶ K) :=
  .induced (fun φ : H ⟶ K => φ.hom.hom.hom.hom) inferInstance

noncomputable instance (K : OrbitTopCat G) : LocallyCompactSpace (orbit G K).obj.V :=
  inferInstanceAs (LocallyCompactSpace
    ((G ⧸ ClosedSubgroup.toSubgroup (K : ClosedSubgroup G)) × PUnit.{u + 1}))

variable (G)

noncomputable instance : EnrichedCategory TopCat.{u} (OrbitTopCat G) :=
  EnrichedCategory.ofContinuousComp _ fun H K L => by
    refine continuous_induced_rng.2 ?_
    have hc : Continuous fun p : (H ⟶ K) × (K ⟶ L) =>
        p.2.hom.hom.hom.hom.comp p.1.hom.hom.hom.hom :=
      ContinuousMap.continuous_comp'.comp
        (((continuous_induced_dom (f := fun φ : H ⟶ K => φ.hom.hom.hom.hom)).comp
          continuous_fst).prodMk
        ((continuous_induced_dom (f := fun φ : K ⟶ L => φ.hom.hom.hom.hom)).comp continuous_snd))
    exact hc.congr fun _ => rfl

end OrbitTopCat

noncomputable abbrev orbitInfinityCategory : SSet.{u} := topCoherentNerve (OrbitTopCat G)

end ContAction
