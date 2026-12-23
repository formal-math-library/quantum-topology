import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Ends

/-!
# The kernel at the common boundary of the two sides of a move

A triangle of the common boundary of the sides lies in one tetrahedron of either side, and both
induce its sign.  So in the state sum of a side the factors of the end are the kernel of the dual
of the common boundary, and the two sides have the same one.

Everything here serves the proof that Turaev–Viro theory is an orbifold of the trivial
Reshetikhin–Turaev theory.

## Main definitions

* `DefectTQFT.Comparison.surfaceKernel`: the coefficient at colours of indices on a dual surface.

## Main results

* `DefectTQFT.endKernels_side`: the factors of the end of a side.
* `DefectTQFT.seamSign_compl`: the two sides put the same signs on their common boundary.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

open Diagonal DualCells Comparison

/-- The increasing listing of a set of vertices of the simplex. -/
theorem sort_eq_filter_finRange {N : ℕ} (s : Finset (Fin N)) :
    s.sort (· ≤ ·) = (List.finRange N).filter (· ∈ s) :=
  List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    (((List.sortedLT_finRange N).pairwise.imp le_of_lt).filter _)
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_finRange N).filter _)).2
      fun x => by simp)

/-- The sign that the tetrahedron omitting `a` induces on its face omitting `a.succAbove i`. -/
theorem simplexBoundaryOrientation_face : ∀ (a : Fin 5) (i : Fin 4) (ε : ℤˣ),
    simplexBoundaryOrientation 3 ε ((univ.erase a).sort (· ≤ ·)) * (-1) ^ (i : ℕ) =
      simplexBoundaryOrientation 3 ε
        ([a.succAbove i] ++ ((univ.erase a).erase (a.succAbove i)).sort (· ≤ ·)) := by
  simp only [simplexBoundaryOrientation, sort_eq_filter_finRange]
  decide +kernel

/-- The two tetrahedra at a triangle in the boundary of the simplex give it opposite signs. -/
theorem simplexBoundaryOrientation_neighbours : ∀ (a b : Fin 5) (ε : ℤˣ), a ≠ b →
    simplexBoundaryOrientation 3 (-ε) ([a] ++ ((univ.erase a).erase b).sort (· ≤ ·)) =
      simplexBoundaryOrientation 3 ε ([b] ++ ((univ.erase a).erase b).sort (· ≤ ·)) := by
  simp only [simplexBoundaryOrientation, sort_eq_filter_finRange]
  decide +kernel

/-- A triangle of the common boundary omits one vertex on either side. -/
theorem exists_seam_omitted {T f : Finset (Fin 5)}
    (hf : f ∈ (simplexBoundarySeam 3 T).faces) (h3 : f.card = 3) :
    ∃ a ∈ T, ∃ b ∈ Tᶜ, a ≠ b ∧ f = (univ.erase a).erase b ∧
      Tᶜ \ f = {b} ∧ T \ f = {a} := by
  obtain ⟨⟨-, a, ha, haf⟩, -, b, hb, hbf⟩ := hf
  have hab : a ≠ b := fun h => mem_compl.1 hb (h ▸ ha)
  have he : ((univ.erase a).erase b).card = 3 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  have hfe : f = (univ.erase a).erase b := eq_of_subset_of_card_le
    (fun x hx => mem_erase.2 ⟨fun h => hbf (h ▸ hx),
      mem_erase.2 ⟨fun h => haf (h ▸ hx), mem_univ x⟩⟩) (by omega)
  refine ⟨a, ha, b, hb, hab, hfe, ?_, ?_⟩ <;> ext x <;>
    simp only [hfe, mem_sdiff, mem_compl, mem_erase, mem_univ, and_true, mem_singleton]
  · exact ⟨fun h => by_contra fun hx => h.2 ⟨hx, fun h' => h.1 (h' ▸ ha)⟩,
      by rintro rfl; exact ⟨mem_compl.1 hb, fun h' => h'.1 rfl⟩⟩
  · exact ⟨fun h => by_contra fun hx => h.2 ⟨fun h' => mem_compl.1 hb (h' ▸ h.1), hx⟩,
      by rintro rfl; exact ⟨ha, fun h' => h'.2 rfl⟩⟩

/-- The two sides put the same sign on a triangle of their common boundary. -/
theorem seamSign_compl {T : Finset (Fin 5)} (ε : ℤˣ) {f : Finset (Fin 5)}
    (hf : f ∈ (simplexBoundarySeam 3 T).faces) (h3 : f.card = 3) :
    seamSign 3 Tᶜ (-ε) f = seamSign 3 T ε f := by
  obtain ⟨a, -, b, -, hab, hfe, hb, ha⟩ := exists_seam_omitted hf h3
  rw [seamSign, seamSign, compl_compl, ha, hb, sort_singleton, sort_singleton, hfe]
  exact simplexBoundaryOrientation_neighbours a b ε hab

/-- A triangle of the common boundary lies in one tetrahedron of a side, which induces its
sign. -/
theorem exists_side_tetrahedron (T : Finset (Fin 5)) (ε : ℤˣ) :
    ∀ r ∈ (simplexBoundarySeam 3 T).faces, r.card = 3 →
      ∃ σ ∈ (simplexBoundaryBall 3 T).faces, ∃ h4 : σ.card = 4,
        (∀ ρ ∈ (simplexBoundaryBall 3 T).faces, ρ.card = 4 → (r.image id ⊆ ρ ↔ ρ = σ)) ∧
        ∀ i : Fin 4, σ.erase (σ.orderEmbOfFin h4 i) = r.image id →
          simplexBoundaryOrientation 3 ε (σ.sort (· ≤ ·)) * (-1) ^ (i : ℕ) =
            1 * seamSign 3 T ε r := by
  intro r hr h3
  obtain ⟨a, ha, b, hbT, hab, hre, hb, hta⟩ := exists_seam_omitted hr h3
  simp only [image_id, one_mul]
  have h4 : (univ.erase a).card = 4 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  refine ⟨univ.erase a, ⟨card_pos.1 (by omega), a, ha, notMem_erase _ _⟩, h4,
    fun ρ hρ hρ4 => ⟨fun h => ?_, fun h => h ▸ hre ▸ erase_subset _ _⟩, fun i hi => ?_⟩
  · obtain ⟨-, x, hx, hxρ⟩ := hρ
    have hxa : x = a := mem_singleton.1 (hta ▸ mem_sdiff.2 ⟨hx, fun h' => hxρ (h h')⟩)
    exact eq_of_subset_of_card_le
      (fun y hy => mem_erase.2 ⟨fun h' => hxρ (hxa.trans h'.symm ▸ hy), mem_univ y⟩) (by omega)
  · have hemb : ⇑((univ.erase a).orderEmbOfFin h4) = a.succAbove :=
      (orderEmbOfFin_unique h4 (fun j => mem_erase.2 ⟨Fin.succAbove_ne a j, mem_univ _⟩)
        (Fin.strictMono_succAbove a)).symm
    rw [hemb] at hi
    have hib : a.succAbove i = b := by
      by_contra h
      have : b ∈ (univ.erase a).erase (a.succAbove i) :=
        mem_erase.2 ⟨Ne.symm h, mem_erase.2 ⟨hab.symm, mem_univ b⟩⟩
      rw [hi, hre] at this
      exact notMem_erase _ _ this
    rw [seamSign, hb, sort_singleton, hre, simplexBoundaryOrientation_face a i ε, hib]

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}
  {A : OrbifoldLabels (_root_.trivialRTData k)}

/-- The coefficient at colours of indices on the dual of a surface with signs `s`. -/
def Comparison.surfaceKernel {N : ℕ} {L : PreAbstractSimplicialComplex (Fin N)} (ψ : Fin n → kˣ)
    (φ : kˣ) (s : Finset (Fin N) → ℤˣ) {O : StratifiedComplex (trivialRTLabel k) 1}
    (y : ObjectColouring O)
    (c : Colouring k (simples hS) L fun _ => (univ : Finset (Fin n))) : k :=
  (∏ᶠ q : {q : SurfaceCell O × L.OrdEdge //
      dualCell (chainOf N q.1.cell) = {q.2.1.1, q.2.1.2}},
      flagCoord n (y.1 q.1.1) (c.1 q.1.2).1) *
    ∏ᶠ q : {q : LineCell O × L.OrdTriangle //
        q.1.cell = chainCell {{q.2.1.1, q.2.1.2.1, q.2.1.2.2}}},
      if s {q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2} = 1 then
        lineCoord ψ φ S (y.2 q.1.1) (triangleColour c q.1.2)
      else lineVec ψ φ S (y.2 q.1.1) (triangleColour c q.1.2)

/-- The factors of the end in the state sum of a side are the kernel of the common boundary. -/
theorem endKernels_side {T : Finset (Fin 5)} (ε : ℤˣ)
    {fo : ℕ → ℕ} (hfo : Set.EqOn fo id (A.seamComplex T ε).vertices)
    (c : Colouring k (simples hS) (simplexBoundaryBall 3 T) fun _ => (univ : Finset (Fin n)))
    (c₁ : Colouring k (simples hS) (simplexBoundarySeam 3 T) fun _ => (univ : Finset (Fin n)))
    (hc : Restricts id c c₁) (y : ObjectColouring (A.seamComplex T ε)) :
    (∏ᶠ q : EndFlag (A.ballComplex T ε) fo (A.seamComplex T ε),
        flagCoord n (y.1 q.1.1) (surfaceColours c q.1.2)) *
      (∏ᶠ q : EndIncidence (A.ballComplex T ε) fo (A.seamComplex T ε),
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (y.2 q.1.1) (lineColours c q.1.2.1)) =
      surfaceKernel ψ φ (seamSign 3 T ε) y c₁ := by
  classical
  have hmem : ∀ r ∈ (simplexBoundarySeam 3 T).faces, r.image id ∈ (simplexBoundaryBall 3 T).faces :=
    fun r hr => by
      rw [image_id]
      exact hr.1
  have hfo' : ∀ v ∈ (A.dualComplex 1 (simplexBoundarySeam 3 T) (seamSign 3 T ε)).vertices,
      fo v = barycentreNumber ((vertexSetOf 5 v).image id) := by
    intro v hv
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
    change A.dualLabel 1 (simplexBoundarySeam 3 T) (seamSign 3 T ε) {v} = some x at hx
    rw [OrbifoldLabels.dualLabel] at hx
    split_ifs at hx with h
    rw [image_id, h.1.1 v (mem_singleton_self v)]
    exact hfo hv
  refine congrArg₂ (· * ·) (finprod_endFlag (A := A) strictMono_id hmem hfo'
    (exists_side_tetrahedron T ε) hc fun s j => flagCoord n (y.1 s) j)
    ((finprod_endIncidence (A := A) (ψ := ψ) (φ := φ) strictMono_id hmem hfo'
      (exists_side_tetrahedron T ε) hc fun p => y.2 p).trans (finprod_congr fun q => ?_))
  rw [one_mul]

end DefectTQFT

end
