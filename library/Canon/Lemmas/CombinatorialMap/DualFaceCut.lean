import Canon.Lemmas.CombinatorialMap.DualPeriod
import Canon.Lemmas.CombinatorialMap.FaceSetInvariance

/-!
# A set of vertices of a map on the sphere as a face cut of the dual map

The faces of the dual map are the vertices of the map, and the two faces on the sides of an edge of
the dual map are the two ends of the edge. So a set of vertices that is connected by paths inside
it, with a complement that is connected by paths inside it, is a face cut of the dual map, with one
cut edge for each edge of the map that leaves the set.

## Main results

* `CombinatorialMapB.IsPath.reflTransGen_faceStep_dual`: a path inside a set of vertices joins its
  ends through faces of the dual map in the set.
* `CombinatorialMapB.isFaceCut_dual`: the face cut of the dual map.
-/

universe u

namespace CombinatorialMapB

variable {D V E F : Type u} [Finite D] {M : CombinatorialMapB D V E F}

/-- A path with all its edges inside a set of vertices joins its ends through faces of the dual
map in the set. -/
theorem IsPath.reflTransGen_faceStep_dual {S : Set V} :
    ∀ {γ : List D} {v w : V}, M.IsPath γ v w →
      (∀ x ∈ γ, M.vert x ∈ S ∧ M.vert (M.flip x) ∈ S) →
        Relation.ReflTransGen (M.dual.FaceStep S) v w
  | [], v, w, h, _ => by
    obtain rfl : v = w := h
    exact .refl
  | d :: γ, v, w, h, hS => by
    obtain ⟨rfl, hγ⟩ : M.vert d = v ∧ M.IsPath γ (M.vert (M.flip d)) w := h
    obtain ⟨h1, h2⟩ := hS d List.mem_cons_self
    refine .head ⟨M.flip d, ?_, ?_, h1, h2⟩
      (IsPath.reflTransGen_faceStep_dual hγ fun x hx => hS x (List.mem_cons_of_mem d hx))
    · exact congrArg M.vert (M.flip_flip d)
    · exact congrArg (fun x => M.vert (M.flip x)) (M.flip_flip d)

/-- The darts of the cut of the dual map are the other ends of those that leave the set. -/
theorem ncard_cutDarts_dual (R : Set V) :
    (M.dual.cutDarts R).ncard = {h : D | M.vert h ∈ R ∧ M.vert (M.flip h) ∉ R}.ncard := by
  rw [← Set.ncard_image_of_injective {h : D | M.vert h ∈ R ∧ M.vert (M.flip h) ∉ R}
    M.flip.injective]
  refine congrArg Set.ncard (Set.ext fun z => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : M.vert (M.flip (M.flip z)) ∉ R := h2
    exact ⟨M.flip z, ⟨h1, h2'⟩, M.flip_flip z⟩
  · rintro ⟨h, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change M.vert (M.flip (M.flip h)) ∈ R
      rwa [M.flip_flip]
    · change M.vert (M.flip (M.flip (M.flip h))) ∉ R
      rwa [M.flip_flip]

/-- **The face cut of a disc of vertices.** For a map on the sphere, a set `R` of vertices and its
complement, both non-empty and connected by paths inside them, with `n ≥ 2` edges from `R` to its
complement, form a face cut of the dual map. -/
theorem isFaceCut_dual (hM : M.HasGenus 0) {R : Set V} (hne : R.Nonempty) (hne' : Rᶜ.Nonempty)
    (hR : ∀ v ∈ R, ∀ w ∈ R, ∃ γ, M.IsPath γ v w ∧
      ∀ x ∈ γ, M.vert x ∈ R ∧ M.vert (M.flip x) ∈ R)
    (hR' : ∀ v ∉ R, ∀ w ∉ R, ∃ γ, M.IsPath γ v w ∧
      ∀ x ∈ γ, M.vert x ∉ R ∧ M.vert (M.flip x) ∉ R)
    {n : ℕ} (hn : n = {h : D | M.vert h ∈ R ∧ M.vert (M.flip h) ∉ R}.ncard) (h2 : 2 ≤ n) :
    M.dual.IsFaceCut R n where
  hasGenus := hM.dual
  nonempty := hne
  compl_nonempty := hne'
  connected v hv w hw := by
    obtain ⟨γ, hγ, hS⟩ := hR v hv w hw
    exact hγ.reflTransGen_faceStep_dual hS
  connected_compl v hv w hw := by
    obtain ⟨γ, hγ, hS⟩ := hR' v hv w hw
    exact hγ.reflTransGen_faceStep_dual hS
  ncard_cutDarts := (ncard_cutDarts_dual R).trans hn.symm
  two_le := h2

end CombinatorialMapB
