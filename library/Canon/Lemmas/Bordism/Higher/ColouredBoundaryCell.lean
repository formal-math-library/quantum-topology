/-
A bordism with coloured boundary all of whose faces are empty is a closed cell.
-/
import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.HigherCat.ClosedCellsStrict

/-!
# Bordisms with coloured boundary and empty faces are closed cells

In the `Γ`-object of bordisms with coloured boundary and an `(X, E)`-structure, the value at
`⟨0⟩` consists of the empty tuples, which carry their intervals only, and the morphism
`⟨0⟩ ⟶ ⟨1⟩` of `Γ` sends an empty tuple to the bordism with no points over its intervals. So a
bordism `p` with coloured boundary of multi-index `(1, …, 1, K)`, with `k` entries `1`, whose
faces in the first `k` directions have no points has there the faces of the image of the empty
tuple over its intervals: `p`, with the faces of the empty tuple and constant paths, is a closed
cell of dimension `k` (`HigherCat.closedCells`), and the cell under it is `p`. A compact manifold
with its whole boundary coloured, a bordism in as many directions as its dimension that lies
strictly between its intervals in each of them, is such a bordism: its coloured boundary does
not meet any face.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle

namespace HigherBord

variable {X : Type} (F : Type) (E : X → Type) [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

variable {F E} in
/-- A bordism with coloured boundary that has no points is the empty structured bordism over
its intervals, taken as a bordism with empty coloured boundary. -/
theorem StableBdryTuple.eq_toBdry_empty_of_eq_empty {n d l : ℕ} {k : Fin d → ℕ}
    (p : StableBdryTuple F E n d 1 k l) (h : p.1.2 0 = ∅) :
    p = (StableStrTuple.empty F E n 1 p.1.1).toBdry :=
  Subtype.ext (Prod.ext rfl (funext fun β => by
    obtain rfl : β = 0 := Subsingleton.elim _ _
    exact h.trans (Set.image_empty _).symm))

/-- A bordism `p` with coloured boundary of multi-index `(1, …, 1, K)`, with `k` entries `1`,
whose faces in the first `k` directions have no points has there the faces of the image of the
empty tuple over its intervals: every structure map that is constant at one of the first `k`
places sends `p` to a bordism with no points, and then to the image of that empty tuple under
the same structure map. -/
theorem PBordStrBdryGamma.haveSameFaces_empty (n k : ℕ) {m : ℕ} (K : Fin m → SimplexCategory)
    (p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    HaveSameFaces k ((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)) K p
      ((((PBordStrBdryGamma F E n (m + k)).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex k K))).app (op ⦋0⦌) (StableStrTuple.empty F E n 0 p.1.1).toBdry) := by
  intro L φ i hi hφ
  refine (StableBdryTuple.eq_toBdry_empty_of_eq_empty _ (hp L φ i hi hφ)).trans (Eq.symm ?_)
  refine (congrArg (StableBdryTuple.reindex fun i => (φ i).toOrderHom)
    ((StableStrTuple.toBdry_gamma _ _).symm.trans
      (congrArg StableStrTuple.toBdry (StableStrTuple.empty_gamma n p.1.1 _)))).trans ?_
  exact (StableStrTuple.toBdry_reindex _ _).symm.trans
    (congrArg StableStrTuple.toBdry (StableStrTuple.empty_reindex n 1 p.1.1 _))

variable {F E} in
/-- A map of pointed sets to the one-point set sends a tuple of bordisms with coloured boundary
to the empty tuple over its intervals. -/
theorem StableBdryTuple.gamma_eq_toBdry_empty {n d m l : ℕ} {k : Fin d → ℕ}
    (f : Fin (m + 1) → Fin (0 + 1)) (p : StableBdryTuple F E n d m k l) :
    p.gamma f = (StableStrTuple.empty F E n 0 p.1.1).toBdry :=
  Subtype.ext (Prod.ext rfl (funext fun j => j.elim0))

/-- A bordism `p` with coloured boundary of multi-index `(1, …, 1, K)`, with `k` entries `1`,
whose faces in the first `k` directions have no points has there the faces of its own unit cell:
the image, under the morphism `⟨0⟩ ⟶ ⟨1⟩` of `Γ`, of the image of `p` under a morphism
`r : ⟨1⟩ ⟶ ⟨0⟩` of `Γ`, which is the empty tuple over the intervals of `p`. -/
theorem PBordStrBdryGamma.haveSameFaces_map_map (n k : ℕ) {m : ℕ}
    (K : Fin m → SimplexCategory)
    (p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅)
    (r : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)) :
    HaveSameFaces k ((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)) K p
      ((((PBordStrBdryGamma F E n (m + k)).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex k K))).app (op ⦋0⦌)
          ((((PBordStrBdryGamma F E n (m + k)).map r).app (op (loopIndex k K))).app
            (op ⦋0⦌) p)) := by
  have e : (((PBordStrBdryGamma F E n (m + k)).map r).app (op (loopIndex k K))).app (op ⦋0⦌) p =
      (StableStrTuple.empty F E n 0 p.1.1).toBdry := StableBdryTuple.gamma_eq_toBdry_empty _ p
  rw [e]
  exact PBordStrBdryGamma.haveSameFaces_empty F E n k K p hp

/-- The faces of a 4-dimensional bordism with coloured boundary all of whose faces are empty,
in the form of the multi-index `(1, 1, 1, 1)`. Let `p` be a vertex of the level `(1, 1, 1, 1)`
of the value at `⟨1⟩` of the `Γ`-object of bordisms with coloured boundary and four simplicial
directions, such that every structure map that is constant in one direction sends `p` to a
bordism with no points. Then `p`, carried to the multi-index obtained by putting four entries
`⦋1⦌` in front of the empty multi-index, has the faces of its unit cell: of the image of the
empty tuple that a morphism `r : ⟨1⟩ ⟶ ⟨0⟩` of `Γ` makes of it. -/
theorem PBordStrBdryGamma.haveSameFaces_map_map_of_faces_eq_empty (n : ℕ)
    (p : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (hp : ∀ (L : Fin 4 → SimplexCategory) (φ : L ⟶ fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))
      (i : Fin 4), (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅)
    (r : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)) :
    HaveSameFaces 4 ((PBordStrBdryGamma F E n 4).obj (1 : ℕ)) (zeroIndex 0)
      ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p)
      ((((PBordStrBdryGamma F E n 4).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex 4 (zeroIndex 0)))).app (op ⦋0⦌)
          ((((PBordStrBdryGamma F E n 4).map r).app (op (loopIndex 4 (zeroIndex 0)))).app
            (op ⦋0⦌)
            ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
              (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p))) :=
  PBordStrBdryGamma.haveSameFaces_map_map F E n 4 (zeroIndex 0)
    ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
      (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p) (fun L φ i _ hφ => by
    have h := hp L (φ ≫ eqToHom (loopIndex_zeroIndex 4)) i fun a b =>
      congrArg (eqToHom (loopIndex_zeroIndex 4) i).toOrderHom (hφ a b)
    rw [op_comp, Functor.map_comp] at h
    exact h) r

/-- A 4-dimensional bordism with coloured boundary all of whose faces are empty is a closed cell
of dimension 4. Let `p` be a vertex of the level `(1, 1, 1, 1)` of the value at `⟨1⟩` of the
`Γ`-object of bordisms with coloured boundary and four simplicial directions, such that every
structure map that is constant in one direction sends `p` to a bordism with no points. Then some
closed cell of dimension 4 of the `Γ`-object has `p` as the cell under it: `p` itself, with the
faces of the empty tuple over its intervals on its faces and constant paths. The multi-index
`(1, 1, 1, 1)` is the one obtained by putting four entries `⦋1⦌` in front of the empty
multi-index, and `p` is carried along that equality. -/
theorem PBordStrBdryGamma.exists_toCell_app_eq_of_faces_eq_empty (n : ℕ)
    (p : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (hp : ∀ (L : Fin 4 → SimplexCategory) (φ : L ⟶ fun _ : Fin 4 => (⦋1⦌ : SimplexCategory))
      (i : Fin 4), (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    ∃ c : ((closedCells 4 (PBordStrBdryGamma F E n 4)).obj (op (zeroIndex 0))) _⦋0⦌,
      (closedCells.toCell 4 (PBordStrBdryGamma F E n 4) (zeroIndex 0)).app (op ⦋0⦌) c =
        (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
          (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p := by
  have hs := PBordStrBdryGamma.haveSameFaces_empty F E n 4 (zeroIndex 0)
    ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
      (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p) fun L φ i _ hφ => by
    have h := hp L (φ ≫ eqToHom (loopIndex_zeroIndex 4)) i fun a b =>
      congrArg (eqToHom (loopIndex_zeroIndex 4) i).toOrderHom (hφ a b)
    rw [op_comp, Functor.map_comp] at h
    exact h
  exact ⟨closedCells.ofParallel 4 (PBordStrBdryGamma F E n 4) (zeroIndex 0) _ _ hs,
    closedCells.toCell_ofParallel 4 (PBordStrBdryGamma F E n 4) (zeroIndex 0) _ _ hs⟩

end HigherBord
