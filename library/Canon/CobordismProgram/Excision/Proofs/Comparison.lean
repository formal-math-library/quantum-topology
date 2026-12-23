import Canon.CobordismLow.Structured.Proofs.Assembly.Cylinder
import Canon.Lemmas.CobordismLow.CW.Induction
import Canon.Lemmas.CobordismLow.CW.Finite

/-!
# Continuous and excisive families of subdiagrams over a base

A family of subdiagrams indexed by the subsets of a CW complex is continuous when it is invariant
under equivariant deformations and exhausted by finite subcomplexes up to local maps, and
excisive when it moreover glues along two open sets up to local maps. A map that respects two
continuous families is local as soon as it is local over every finite subcomplex.

## Main definitions

* `CobordismProgram.Excision.IsContinuousFamily G π s`: deformation and exhaustion of a family.
* `CobordismProgram.Excision.IsExcisive G π s`: these and gluing.

## Main results

* `CobordismProgram.Excision.isLocal_of_cellUnion`
-/

open CategoryTheory Simplicial Opposite Set Topology CobordismLow
open Topology.RelCWComplex (cell)

namespace CobordismProgram.Excision

variable {N : ℕ} {G P X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace P]
  [TopologicalSpace X] [MulAction G P]

/-- An equivariant deformation of the part of `P` over `V` into the part over `A`, keeping the
part over `A` there. -/
def DeformsInto (G : Type) [Group G] [MulAction G P] (π : P → X) (A V : Set X) : Prop :=
  A ⊆ V ∧ ∃ L : unitInterval × {p : P // π p ∈ V} → P, Continuous L ∧
    (∀ t (g : G) (p : P) (hp : π p ∈ V) (hgp : π (g • p) ∈ V),
      L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) ∧
    (∀ q, π (L q) ∈ V) ∧ (∀ p, L (0, p) = p.1) ∧ (∀ p, π (L (1, p)) ∈ A) ∧
      ∀ q, π q.2.1 ∈ A → π (L q) ∈ A

variable [CWComplex (univ : Set X)]

/-- A family of subdiagrams over the subsets of a CW complex is continuous: it is monotone and
keeps intersections, is invariant under equivariant deformations and is exhausted by the finite
subcomplexes, the latter two up to local maps. -/
structure IsContinuousFamily {F : Local.Diagram N} (G : Type) [Group G] [MulAction G P] (π : P → X)
    (s : Set X → Local.Sub F) : Prop where
  mono : Monotone s
  inter : ∀ S T, s (S ∩ T) = Local.Sub.inter (s S) (s T)
  deform : ∀ A V, DeformsInto G π A V → ∀ hle : s A ≤ s V,
    Local.IsLocal (Local.Sub.homOfLE hle)
  exhaust : Local.IsLocal (Local.Sub.iUnion
    fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} => s (cellUnion S.1)).ι

/-- A family of subdiagrams over the subsets of a CW complex is excisive: it is continuous and
glues along two open sets up to local maps. -/
structure IsExcisive {F : Local.Diagram N} (G : Type) [Group G] [MulAction G P] (π : P → X)
    (s : Set X → Local.Sub F) : Prop extends IsContinuousFamily G π s where
  cover : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
    ∀ hle : Local.Sub.union (s (U ∩ T)) (s (V ∩ T)) ≤ s T,
      Local.IsLocal (Local.Sub.homOfLE hle)

variable [IsTopologicalGroup G] [T2Space X] {π : P → X} {F F' : Local.Diagram N} {φ : F ⟶ F'}
  {a : Set X → Local.Sub F} {b : Set X → Local.Sub F'}

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space X] in
/-- A map that respects two continuous families is local when it is local over every finite
subcomplex. -/
theorem isLocal_of_cellUnion (ha : IsContinuousFamily G π a) (hb : IsContinuousFamily G π b)
    (hφ : ∀ T, Local.Sub.MapsInto φ (a T) (b T))
    (hfin : ∀ S : Finset (Σ m, cell (univ : Set X) m), IsClosedCells S →
      Local.IsLocal (Local.Sub.restrictMap φ _ _ (hφ (cellUnion S)))) :
    Local.IsLocal φ := by
  classical
  let _ : SemilatticeInf {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} :=
    Subtype.semilatticeInf fun {_ _} hS hT => hS.inter hT
  let W := fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} => cellUnion S.1
  have hW : Monotone W := fun _ _ hST => cellUnion_mono hST
  have hinf : ∀ K K', W K ∩ W K' ⊆ W (K ⊓ K') := fun K K' =>
    (cellUnion_inter K.1 K'.1).symm.subset
  have hab : Local.Sub.MapsInto φ (Local.Sub.iUnion fun K => a (W K))
      (Local.Sub.iUnion fun K => b (W K)) := fun z ⟨K, hK⟩ => ⟨K, hφ _ z hK⟩
  have hu := Local.Sub.isLocal_restrictMap_of_family (φ := φ)
    (s := fun K => a (W K)) (t := fun K => b (W K)) (fun _ _ hK => ha.mono (hW hK))
    (fun _ _ hK => hb.mono (hW hK))
    (fun K K' => by rw [← ha.inter]; exact ha.mono (hinf K K'))
    (fun K K' => by rw [← hb.inter]; exact hb.mono (hinf K K'))
    (fun K => hφ (W K)) (fun K => hfin K.1 K.2) hab
    (fun K _ _ z hz => ⟨K, hz⟩) (fun K _ _ z hz => ⟨K, hz⟩) (fun _ hz => hz) fun _ hz => hz
  exact Local.IsLocal.of_square (u := (Local.Sub.iUnion fun K => a (W K)).ι)
    (v := (Local.Sub.iUnion fun K => b (W K)).ι) rfl ha.exhaust hb.exhaust hu

end CobordismProgram.Excision
