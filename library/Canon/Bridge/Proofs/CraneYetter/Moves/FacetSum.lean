import Canon.Bridge.Proofs.CraneYetter.Moves.Facets
import Canon.Bridge.Proofs.CraneYetter.Moves.Frame

/-!
# The Crane–Yetter sum of an oriented family of 4-simplices

The state sum of Crane, Yetter and Kauffman makes sense for any finite oriented family of
4-simplices: one sums over a label of every triangle and an index of every tetrahedron, the
indices running through one frame of the maps of the tetrahedron for every choice of its four
labels. All frames have one size, so the sum is an iterated sum of scalars.

## Main definitions

* `CraneYetter.Bridge.term`: the network of one simplex on chosen frame vectors, as a scalar.
* `CraneYetter.Bridge.facetSumWith`: the sum for given frames.
* `CraneYetter.Bridge.facetSum`: the sum for padded bases.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

/-- The sum over the values on `T` of a function, the other values being those of `g`. -/
def sumOn {α : Type*} {β : Type*} {A : Type*} [DecidableEq α] [Fintype β] [AddCommMonoid A]
    (T : Finset α) (F : (α → β) → A) (g : α → β) : A :=
  ∑ x : T → β, F (Function.updateFinset g T x)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  (J : ι → C) {M : ℕ}

/-- Frames of the maps from `x ⊗ y` to `z ⊗ w` for all labels `x`, `y`, `z`, `w`, of size `M`. -/
abbrev FrameFamily (M : ℕ) : Type _ :=
  ∀ x y z w : ι, Frame k (J x ⊗ J y) (J z ⊗ J w) (Fin M)

variable {k J}

/-- The network of a positive simplex on the vectors and dual vectors of frames of the faces
omitting `4`, `2`, `0`, `3`, `1`. -/
noncomputable def posTerm (E : Fin 5 → FrameFamily k J M)
    (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : ι) (x : Fin 5 → Fin M) : k :=
  fifteenJPos k ((E 4 a023 a012 a123 a013).vec (x 4)) ((E 2 a034 a013 a134 a014).vec (x 2))
    ((E 0 a134 a123 a234 a124).vec (x 0)) ((E 3 a024 a012 a124 a014).dual (x 3))
    ((E 1 a034 a023 a234 a024).dual (x 1))

/-- The network of a negative simplex on the vectors and dual vectors of frames of the faces
omitting `1`, `3`, `0`, `2`, `4`. -/
noncomputable def negTerm (E : Fin 5 → FrameFamily k J M)
    (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : ι) (x : Fin 5 → Fin M) : k :=
  fifteenJNeg k ((E 1 a034 a023 a234 a024).vec (x 1)) ((E 3 a024 a012 a124 a014).vec (x 3))
    ((E 0 a134 a123 a234 a124).dual (x 0)) ((E 2 a034 a013 a134 a014).dual (x 2))
    ((E 4 a023 a012 a123 a013).dual (x 4))

variable {V : Type t}

/-- The factor of a simplex: its network, by its orientation, on the labels `f` of its triangles
and the indices `j` of its tetrahedra. -/
noncomputable def term (pos : Bool) (E : (Fin 4 → V) → FrameFamily k J M)
    (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M) (t : Fin 5 → V) : k :=
  (bif pos then posTerm else negTerm) (fun i => E (t ∘ i.succAbove))
    (f ![t 0, t 1, t 2]) (f ![t 0, t 1, t 3]) (f ![t 0, t 1, t 4]) (f ![t 0, t 2, t 3])
    (f ![t 0, t 2, t 4]) (f ![t 0, t 3, t 4]) (f ![t 1, t 2, t 3]) (f ![t 1, t 2, t 4])
    (f ![t 1, t 3, t 4]) (f ![t 2, t 3, t 4]) fun i => j (t ∘ i.succAbove)

variable (k J) in
/-- The maximum over four labels of the dimensions of the maps of a tetrahedron, plus one. -/
noncomputable def frameSize [Fintype ι] : ℕ :=
  (Finset.univ.sup fun p : ι × ι × ι × ι =>
    finrank k (J p.1 ⊗ J p.2.1 ⟶ J p.2.2.1 ⊗ J p.2.2.2)) + 1

variable (k J) in
/-- The padded bases of the maps of the tetrahedra. -/
noncomputable def canonicalFrames [Fintype ι] : FrameFamily k J (frameSize k J) :=
  fun x y z w => Frame.padded <| Nat.le_succ_of_le <|
    Finset.le_sup (f := fun p : ι × ι × ι × ι =>
      finrank k (J p.1 ⊗ J p.2.1 ⟶ J p.2.2.1 ⊗ J p.2.2.2)) (Finset.mem_univ (x, y, z, w))

variable [Fintype ι] [LinearOrder V]

/-- The state sum of an oriented family for given frames: the power of the dimension of the
category by the numbers of vertices and edges, times the sum over labels of the triangles and
indices of the tetrahedra of the dimensions of the labels and the factors of the simplices. -/
noncomputable def facetSumWith [Nonempty ι] [NeZero M] (E : (Fin 4 → V) → FrameFamily k J M)
    (P : Finset (Fin 5 → V)) : k :=
  familyDimension k J ^ (((Facets.faces P 1).card : ℤ) - (Facets.faces P 2).card) *
    sumOn (Facets.faces P 3) (fun f => (∏ σ ∈ Facets.faces P 3, qdim k (J (f σ))) *
      sumOn (Facets.faces P 4) (fun j => ∏ t ∈ Facets.faces P 5,
        term (decide (t ∈ P)) E f j t) fun _ => 0) fun _ => Classical.arbitrary ι

instance : NeZero (frameSize k J) := ⟨Nat.succ_ne_zero _⟩

variable (k J) in
/-- The Crane–Yetter sum of an oriented family of 4-simplices. -/
noncomputable def facetSum [Nonempty ι] (P : Finset (Fin 5 → V)) : k :=
  facetSumWith (fun _ => canonicalFrames k J) P

end CraneYetter.Bridge
