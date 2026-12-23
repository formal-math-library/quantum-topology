/-
Deleting and fusing walls that are not drawn keeps what is drawn.
-/
import Canon.DefectTQFT.Proofs.RTDefect.AllowedLabels
import Canon.DefectTQFT.RTDefect.Clauses

/-!
# Essential walls

An allowed wall is essential when its algebra is not the unit up to isomorphism of Frobenius
objects; only essential walls are drawn.  A function of the labels of strata that takes one value
on all labels that a deletion or a fusion of walls exchanges does not see these operations: the
simplices, the ends and the values on all of them stay, and so do the orientations of tetrahedra
and of all simplices with another value.  Taken at the label of an essential wall and the class
of a region this says that the drawn walls, their sides and the classes stay.

## Main definitions and results

* `DefectTQFT.RTDefect.IsSameUnder`: two bordisms that differ invisibly for a function of labels.
* `DefectTQFT.RTDefect.exists_isSameUnder_of_isWallDeletion`,
  `DefectTQFT.RTDefect.exists_isSameUnder_of_isSlabReplacement`.
* `DefectTQFT.RTDefect.IsEssentialWall`, `DefectTQFT.RTDefect.isEssentialWall_sideLabel_iff`,
  `DefectTQFT.RTDefect.not_isEssentialWall_unitWall`.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect

section SameUnder

open StratifiedComplex

variable {D : DefectData.{u} 3} {M N : DefectObj D} {β : Type w}

/-- The bordism `P'` has the simplices and ends of `P`, the same values of `f` on their strata,
and the orientations of `P` on the tetrahedra and wherever the value is not `b`. -/
structure IsSameUnder (f : (Σ i, D.Label i) → β) (b : β) (P P' : DefectBordism M N) : Prop where
  faces_eq : P'.complex.faces = P.complex.faces
  inMap_eq : P'.inMap = P.inMap
  outMap_eq : P'.outMap = P.outMap
  map_label : ∀ s, (P'.complex.label s).map f = (P.complex.label s).map f
  orient_eq : ∀ s, (s.card = 4 ∨ (P.complex.label s).map f ≠ some b) →
    P'.complex.orient s = P.complex.orient s

/-- Bordisms with the same values on all simplices have the same simplices. -/
theorem faces_eq_of_map_label {f : (Σ i, D.Label i) → β} {P P' : DefectBordism M N}
    (h : ∀ s, (P'.complex.label s).map f = (P.complex.label s).map f) :
    P'.complex.faces = P.complex.faces := by
  ext s
  rw [mem_faces, mem_faces, ← Option.isSome_map (f := f), h s, Option.isSome_map]

variable {W W' : DefectBordism M N} {x y z : D.Label 2} {r q : D.Label 3}

/-- Deleting a wall is not seen by a function that does not tell it from the regions beside it. -/
theorem exists_isSameUnder_of_isWallDeletion (f : (Σ i, D.Label i) → β)
    (hx : f ⟨2, x⟩ = f ⟨3, r⟩) (h : IsWallDeletion W W' x r) :
    ∃ P P' : DefectBordism M N, W.Equivalent P ∧ W'.Equivalent P' ∧
      IsSameUnder f (f ⟨3, r⟩) P P' := by
  obtain ⟨P, P', F, hP, hP', ⟨-, hlabel, -⟩, -, hin, hout, hfill, horient⟩ := h
  have key : ∀ s, (P'.complex.label s).map f = (P.complex.label s).map f := fun s => by
    rw [hfill]
    split_ifs with hs
    · rw [hlabel s hs, Option.map_some, Option.map_some, hx]
    · rfl
  refine ⟨P, P', hP, hP', faces_eq_of_map_label key, hin, hout, key, fun s hs => horient s ?_⟩
  exact hs.symm.imp_left fun hne hF => hne (by rw [hlabel s hF, Option.map_some, hx])

/-- Replacing a slab between two walls by one wall is not seen by a function that takes one
value on the three walls, the slab and the regions outside it. -/
theorem exists_isSameUnder_of_isSlabReplacement {χ : ℤ} (f : (Σ i, D.Label i) → β)
    (hx : f ⟨2, x⟩ = f ⟨3, r⟩) (hy : f ⟨2, y⟩ = f ⟨3, r⟩) (hz : f ⟨2, z⟩ = f ⟨3, r⟩)
    (hq : f ⟨3, q⟩ = f ⟨3, r⟩) (h : IsSlabReplacement W W' x y z r q χ) :
    ∃ P P' : DefectBordism M N, W.Equivalent P ∧ W'.Equivalent P' ∧
      IsSameUnder f (f ⟨3, r⟩) P P' := by
  obtain ⟨P, P', F₀, F₁, G, up, hP, hP', ⟨-, h₀, -⟩, ⟨-, h₁, -⟩, -, -, -, -, -, hG, -, -, hin,
    hout, hfill, horient⟩ := h
  have key : ∀ s, (P'.complex.label s).map f = (P.complex.label s).map f := fun s => by
    rw [hfill]
    split_ifs with hs hs'
    · rw [h₀ s hs, Option.map_some, Option.map_some, hz, hx]
    · rcases Finset.mem_union.1 hs' with hs' | hs'
      · rw [hG s hs', Option.map_some, Option.map_some, hq]
      · rw [h₁ s hs', Option.map_some, Option.map_some, hy]
    · rfl
  refine ⟨P, P', hP, hP', faces_eq_of_map_label key, hin, hout, key, fun s hs => horient s ?_⟩
  refine hs.symm.imp_left fun hne hs' => hne ?_
  rcases Finset.mem_union.1 hs' with hs' | hs'
  · rw [h₁ s hs', Option.map_some, hy]
  · rw [hG s hs', Option.map_some, hq]

end SameUnder

attribute [local instance] FrobeniusObj.instTensorUnit

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (P : ∀ i j, FoldedProduct k (θ i) (θ j))

/-- The wall label is essential: it is `A ⊠ 𝟙` for an algebra `A` that is not the unit up to
isomorphism of Frobenius objects. -/
def IsEssentialWall (W : WallLabel P) : Prop :=
  ∃ (i : ι) (h : IsTwist (θ i)) (A : C i) (_ : FrobeniusObj A)
    (hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric A),
    W = ⟨i, i, sideLabel P i h A hA⟩ ∧ ¬ ∃ φ : A ≅ 𝟙_ (C i), IsFrobeniusHom φ.hom

omit [∀ i, RigidCategory (C i)] in
/-- Equal wall labels between the same regions have equal algebras. -/
theorem eq_of_wallLabel_eq {i j : ι} {X Y : SurfaceLabel (P i j)}
    (h : (⟨i, j, X⟩ : WallLabel P) = ⟨i, j, Y⟩) : X = Y :=
  eq_of_heq (WallLabel.mk.inj h).2.2

variable {P}

/-- The wall of an algebra is essential exactly when the algebra is not the unit. -/
theorem isEssentialWall_sideLabel_iff (hθ : ∀ i, IsModular k (θ i)) {i : ι} {h : IsTwist (θ i)}
    {A : C i} [FrobeniusObj A] {hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric A} :
    IsEssentialWall P ⟨i, i, sideLabel P i h A hA⟩ ↔
      ¬ ∃ φ : A ≅ 𝟙_ (C i), IsFrobeniusHom φ.hom := by
  refine ⟨?_, fun hne => ⟨i, h, A, _, hA, rfl, hne⟩⟩
  rintro ⟨j, h', B, _, hB, e, hne⟩ ⟨φ, hφ⟩
  obtain rfl := congrArg WallLabel.source e
  obtain ⟨ψ, hψ⟩ := exists_iso_of_sideLabel_eq (hθ i) (eq_of_wallLabel_eq P e).symm
  exact hne ⟨ψ ≪≫ φ, IsFrobeniusHom.comp _ _⟩

/-- The unit is no essential wall, between whatever regions. -/
theorem not_isEssentialWall_unitWall (hθ : ∀ i, IsModular k (θ i)) (i j : ι) :
    ¬ IsEssentialWall P ⟨i, j, unitWall P i j⟩ := by
  rintro ⟨l, h, A, _, hA, e, hne⟩
  obtain rfl := congrArg WallLabel.source e
  obtain rfl : j = i := congrArg WallLabel.target e
  exact hne (exists_iso_of_sideLabel_eq_unitWall (hθ j) (eq_of_wallLabel_eq P e).symm)

/-- The wall of the unit algebra is not essential. -/
theorem not_isEssentialWall_sideLabel_unit (hθ : ∀ i, IsModular k (θ i)) (i : ι)
    {h : IsTwist (θ i)}
    {hA : letI := twistPivotal (θ i) h; IsDeltaSeparableSymmetric (𝟙_ (C i))} :
    ¬ IsEssentialWall P ⟨i, i, sideLabel P i h (𝟙_ (C i)) hA⟩ := fun he =>
  (isEssentialWall_sideLabel_iff hθ).1 he ⟨Iso.refl _, IsFrobeniusHom.id⟩

end DefectTQFT.RTDefect

end
