import Canon.CobordismLow.Structured.Proofs.Assembly.Cylinder
import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.CobordismSingularities.Structured.Proofs.Descent.OrbitsLocal
import Canon.Lemmas.CobordismLow.CW.Induction

/-!
# Descent over the base of a bundle of frames

Let the orthogonal group act on a diagram `F` of spaces and let `π : P → X` be a principal bundle
over a Hausdorff CW complex.  A map `φ` from the orbits of `F` and `P` to a diagram `B` with a
part over every subset of `X`, kept by `φ`, is local as soon as

* it is local over the empty set and over contractible sets with a section,
* the parts of `B` over two open pieces include locally in the part over their union,
* the part over `A` includes locally in the part over `V` when the bundle over `V` deforms
  equivariantly onto the bundle over `A`, and
* the parts over the finite subcomplexes include locally in `B`.

Over a finite subcomplex this is an induction over its cells.

## Main definitions

* `CobordismSingularities.Descent.overMap`: the map over a subset of the base.

## Main results

* `CobordismSingularities.Descent.isLocal_overMap_union`: the parts over two subsets.
* `CobordismSingularities.Descent.isLocal_overMap_cover`: gluing over two open sets.
* `CobordismSingularities.Descent.isLocal_overMap_of_deformation`: passing along a deformation.
* `CobordismSingularities.Descent.isLocal_of_descent`: descent over the whole base.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord CobordismLow Topology
open scoped unitInterval
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismSingularities.Descent

variable {N d : ℕ} {F : Local.Diagram N}
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index N) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]
  {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] {π : C(P, X)}
  {B : Local.Diagram N} {φ : orbits (d := d) F P ⟶ B} {part : Set X → Local.Sub B}
  (hmaps : ∀ S, Local.Sub.MapsInto φ (orbitsOver F π (extSub S)) (part S))

/-- The map over a subset of the base. -/
def overMap (S : Set X) :
    (orbitsOver (d := d) F π (extSub S)).toDiagram ⟶ (part S).toDiagram :=
  Local.Sub.restrictMap φ _ _ (hmaps S)

variable (hmono : Monotone part)
  (hinter : ∀ S T, Local.Sub.inter (part S) (part T) ≤ part (S ∩ T))

include hmono in
omit [TopologicalSpace X] in
/-- The parts over two traces on `T` lie in the part over `T`. -/
theorem part_cover_le (U V T : Set X) :
    Local.Sub.union (part (U ∩ T)) (part (V ∩ T)) ≤ part T := fun _ _ z h =>
  h.elim (hmono inter_subset_right z) (hmono inter_subset_right z)

include hmono hinter in
/-- **Two parts.** The map is local over two subsets together when it is so over each and over
their intersection. -/
theorem isLocal_overMap_union (hπ : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, π (g • p) = π p)
    (S T : Set X) (hS : Local.IsLocal (overMap hmaps S)) (hT : Local.IsLocal (overMap hmaps T))
    (hST : Local.IsLocal (overMap hmaps (S ∩ T))) :
    Local.IsLocal (Local.Sub.restrictMap φ
      (Local.Sub.union (orbitsOver F π (extSub S)) (orbitsOver F π (extSub T)))
      (Local.Sub.union (part S) (part T)) fun z h => h.imp (hmaps S z) (hmaps T z)) := by
  have e : orbitsOver (d := d) F π (extSub (S ∩ T)) =
      Local.Sub.inter (orbitsOver F π (extSub S)) (orbitsOver F π (extSub T)) := by
    rw [extSub_inter, orbitsOver_inf hπ]
  have e' : part (S ∩ T) = Local.Sub.inter (part S) (part T) :=
    le_antisymm (fun _ _ z h => ⟨hmono inter_subset_left z h, hmono inter_subset_right z h⟩)
      (hinter S T)
  refine Local.Sub.isLocal_restrictMap_union _ _ _ hS hT ?_
  have key : ∀ (a : Local.Sub (orbits (d := d) F P)) (b : Local.Sub B)
      (h : Local.Sub.MapsInto φ a b) {a' b'} (h' : Local.Sub.MapsInto φ a' b'), a = a' → b = b' →
      Local.IsLocal (Local.Sub.restrictMap φ a b h) →
      Local.IsLocal (Local.Sub.restrictMap φ a' b' h') := by
    rintro a b h a' b' h' rfl rfl hl
    exact hl
  exact key _ _ _ _ e e' hST

include hinter in
/-- **Gluing over two open sets.** The map is local over `T` when it is over the traces of two
open sets covering `T` and of their intersection, and the parts over the two traces include
locally into the part over `T`. -/
theorem isLocal_overMap_cover (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
    {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V) (hT : T ⊆ U ∪ V)
    (hUT : Local.IsLocal (overMap hmaps (U ∩ T))) (hVT : Local.IsLocal (overMap hmaps (V ∩ T)))
    (hUVT : Local.IsLocal (overMap hmaps (U ∩ V ∩ T)))
    (hex : Local.IsLocal (Local.Sub.homOfLE (part_cover_le hmono U V T))) :
    Local.IsLocal (overMap hmaps T) := by
  have hle : Local.Sub.union (orbitsOver (d := d) F π (extSub (U ∩ T)))
      (orbitsOver F π (extSub (V ∩ T))) ≤ orbitsOver F π (extSub T) := by
    rw [← orbitsOver_sup]
    exact orbitsOver_mono F π (extSub_cover_le U V T)
  rw [inter_inter_distrib_right] at hUVT
  exact Local.Sub.isLocal_restrictMap_of_homOfLE φ hle (part_cover_le hmono U V T) _ (hmaps T)
    (isLocal_orbitsOver_cover F h hU hV hT hle) hex
    (isLocal_overMap_union hmaps hmono hinter h.map_smul _ _ hUT hVT hUVT)

/-- **Along a deformation.** The map that is local over `A` is local over `V` when the bundle
over `V` deforms equivariantly onto that over `A` and the part over `A` includes locally into
that over `V`. -/
theorem isLocal_overMap_of_deformation
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π) {A V : Set X} (hAV : A ⊆ V)
    {L : I × {p : P // π p ∈ V} → P} (hLc : Continuous L)
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩))
    (hV : ∀ q, π (L q) ∈ V) (h₀ : ∀ p, L (0, p) = p.1) (h₁ : ∀ p, π (L (1, p)) ∈ A)
    (hA : ∀ q, π q.2.1 ∈ A → π (L q) ∈ A)
    (hB : Local.IsLocal (Local.Sub.homOfLE (hmono hAV)))
    (hl : Local.IsLocal (overMap hmaps A)) : Local.IsLocal (overMap hmaps V) := by
  have hle : extSub A ≤ extSub V := fun _ _ hσ s => hAV (hσ s)
  have := kanComplex_extSub V
  exact Local.Sub.isLocal_restrictMap_of_homOfLE φ (orbitsOver_mono F π hle) (hmono hAV) _ _
    (isLocal_orbitsOver F h hle
      (isWeakEquivalence_extSub_of_deformation h hAV hLc hL hV h₀ h₁ hA)) hB hl

include hmaps hmono hinter in
/-- **Exhaustion.** The map is local when it is local over the members of a well-founded family
closed under intersections which absorbs the compact sets, and the parts over the members
together include locally into the whole. -/
theorem isLocal_of_family (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
    {ι : Type} [SemilatticeInf ι] [WellFoundedLT ι] [Nonempty ι] (W : ι → Set X)
    (hW : Monotone W) (hinf : ∀ K K', W K ∩ W K' ⊆ W (K ⊓ K')) (hdir : Directed (· ⊆ ·) W)
    (hcompact : ∀ C : Set X, IsCompact C → ∃ K, C ⊆ W K)
    (hloc : ∀ K, Local.IsLocal (overMap hmaps (W K)))
    (hexhaust : Local.IsLocal (Local.Sub.iUnion fun K => part (W K)).ι) :
    Local.IsLocal φ := by
  have hab : Local.Sub.MapsInto φ
      (Local.Sub.iUnion fun K => orbitsOver F π (extSub (W K)))
      (Local.Sub.iUnion fun K => part (W K)) := fun z ⟨K, hK⟩ => ⟨K, hmaps _ z hK⟩
  have hsub : ∀ {S T : Set X}, S ⊆ T → extSub S ≤ extSub T := fun hST _ _ hσ s => hST (hσ s)
  have hu := Local.Sub.isLocal_restrictMap_of_family (φ := φ)
    (s := fun K => orbitsOver F π (extSub (W K))) (t := fun K => part (W K))
    (fun _ _ hK => orbitsOver_mono F π (hsub (hW hK)))
    (fun _ _ hK => hmono (hW hK))
    (fun K K' => by
      rw [← orbitsOver_inf h.map_smul, ← extSub_inter]
      exact orbitsOver_mono F π (hsub (hinf K K')))
    (fun K K' => le_trans (hinter _ _) (hmono (hinf K K')))
    (fun K => hmaps (W K)) hloc hab
    (fun K _ _ z hz => ⟨K, hz⟩) (fun K _ _ z hz => ⟨K, hz⟩) (fun _ hz => hz) fun _ hz => hz
  exact Local.IsLocal.of_square (u := (Local.Sub.iUnion fun K =>
    orbitsOver F π (extSub (W K))).ι) (v := (Local.Sub.iUnion fun K => part (W K)).ι) rfl
    (isLocal_orbitsOver_exhaust F h W hdir hcompact) hexhaust hu

variable [T2Space X] [CWComplex (univ : Set X)]
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
  (hempty : Local.IsLocal (overMap hmaps ∅))
  (hcontr : ∀ T : Set X, ContractibleSpace T →
    (∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x) → Local.IsLocal (overMap hmaps T))
  (hex : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
    Local.IsLocal (Local.Sub.homOfLE (part_cover_le hmono U V T)))
  (hdeform : ∀ (A V : Set X) (hAV : A ⊆ V) (L : I × {p : P // π p ∈ V} → P), Continuous L →
    (∀ t (g : Matrix.orthogonalGroup (Fin d) ℝ) (p : P) (hp : π p ∈ V) (hgp : π (g • p) ∈ V),
      L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) →
    (∀ q, π (L q) ∈ V) → (∀ p, L (0, p) = p.1) → (∀ p, π (L (1, p)) ∈ A) →
    (∀ q, π q.2.1 ∈ A → π (L q) ∈ A) → Local.IsLocal (Local.Sub.homOfLE (hmono hAV)))

include hmono hinter h hempty hcontr hex hdeform in
/-- The map is local over every finite subcomplex. -/
theorem isLocal_overMap_cellUnion {S : Finset (Σ m, cell (univ : Set X) m)}
    (hS : IsClosedCells S) : Local.IsLocal (overMap hmaps (cellUnion S)) := by
  refine cellUnion_induction (Q := fun T => Local.IsLocal (overMap hmaps T)) h hempty hcontr
    ?_ ?_ hS
  · intro T U V hU hV hT hTU hTV hTUV
    rw [inter_comm] at hTU hTV hTUV
    exact isLocal_overMap_cover hmaps hmono hinter h hU hV hT hTU hTV hTUV (hex T U V hU hV hT)
  · intro A V hAV L hLc hL hV h₀ h₁ hA hl
    exact isLocal_overMap_of_deformation hmaps hmono h hAV hLc hL hV h₀ h₁ hA
      (hdeform A V hAV L hLc hL hV h₀ h₁ hA) hl

include hmono hinter h hempty hcontr hex hdeform in
/-- **Descent over the base.** A map out of the orbits of `F` and the frames over a CW complex is
local when it is local over the empty set and over contractible sets with a section, and the
parts of the target glue over two open sets, pass along deformations and exhaust the target. -/
theorem isLocal_of_descent
    (hexhaust : Local.IsLocal (Local.Sub.iUnion
      fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} =>
        part (cellUnion S.1)).ι) :
    Local.IsLocal φ := by
  classical
  let _ : SemilatticeInf {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} :=
    Subtype.semilatticeInf fun {_ _} hS hT => hS.inter hT
  have : Nonempty {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} :=
    ⟨⟨∅, fun _ he => absurd he (Finset.notMem_empty _)⟩⟩
  refine isLocal_of_family hmaps hmono hinter h
    (fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} => cellUnion S.1)
    (fun S T hST => cellUnion_mono hST) (fun S T => (cellUnion_inter S.1 T.1).symm.subset)
    (fun S T => ?_) (fun K hK => ?_)
    (fun S => isLocal_overMap_cellUnion hmaps hmono hinter h hempty hcontr hex hdeform S.2)
    hexhaust
  · obtain ⟨R, hR, hsub⟩ := exists_isClosedCells_superset (S.1 ∪ T.1)
    exact ⟨⟨R, hR⟩, (cellUnion_mono Finset.subset_union_left).trans hsub,
      (cellUnion_mono Finset.subset_union_right).trans hsub⟩
  · obtain ⟨S, hS, hKS⟩ := exists_isClosedCells_of_isCompact hK (Set.subset_univ K)
    exact ⟨⟨S, hS⟩, hKS⟩

end CobordismSingularities.Descent
