import Canon.Bordism.Higher.StructureGroup.Proofs.Cells
import Canon.Bordism.Higher.StructureGroup.Proofs.Compression
import Canon.Bordism.Higher.StructureGroup.Proofs.WeaklyContractible

/-!
# A CW base for a universal bundle

For every topological group there is a principal bundle over a CW complex whose total space is
weakly contractible: Milnor's bundle is pulled back to a CW complex over its base in which every
disc of the base has been filled.

## Main results

* `CobordismGeneral.StructureGroup.exists_classifyingBase`: the principal bundle.
-/

open Set Topology

namespace CobordismGeneral.StructureGroup

/-- **A universal bundle over a CW complex.** Every topological group has a principal bundle over
a Hausdorff CW complex with a weakly contractible total space. -/
theorem exists_classifyingBase (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∃ (X P : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CWComplex (univ : Set X)) (_ : TopologicalSpace P) (_ : MulAction G P) (pr : P → X),
      IsPrincipalBundle G pr ∧ Nonempty P ∧
        ∀ (k : ℕ) (p : P), Subsingleton (HomotopyGroup.Pi k P p) := by
  obtain ⟨X, _, _, _, f, hsurj, hext⟩ := exists_cwComplex_extensions (MilnorJoin.Base G)
  let p : C(MilnorJoin.Point G, MilnorJoin.Base G) :=
    ⟨MilnorJoin.proj G, MilnorJoin.continuous_proj⟩
  have hp : IsPrincipalBundle G p := MilnorJoin.isPrincipalBundle_proj (G := G)
  obtain ⟨e₀⟩ := (inferInstance : Nonempty (MilnorJoin.Point G))
  obtain ⟨x₀, -, hx₀⟩ := hsurj (p e₀)
  refine ⟨X, {q : X × MilnorJoin.Point G // p q.2 = f q.1}, inferInstance, inferInstance,
    inferInstance, inferInstance, pullbackAction hp f, fun q => q.1.1,
    isPrincipalBundle_pullback hp f, ⟨⟨(x₀, e₀), hx₀.symm⟩⟩, fun k q => ?_⟩
  exact subsingleton_homotopyGroup_pullback p (fun b => (hp b).imp fun _ he => he.1) f
    (fun k => (RelCWComplex.skeleton (univ : Set X) (k : ℕ∞) : Set X))
    (fun k => RelCWComplex.skeleton_mono (by simp)) (fun k a => exists_homotopicRel_skeleton a)
    hext k q

end CobordismGeneral.StructureGroup
