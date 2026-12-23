/-
Disjoint unions of the representatives of 2-morphisms of the componentwise-signature bordism
bicategory.
-/
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.Bordism.TwoSumHGluing
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Bordism.SeamReplace

/-!
# Disjoint unions of representatives of 2-morphisms

The disjoint union of two representatives of 2-morphisms of the componentwise-signature bordism
bicategory is a representative of a 2-morphism between the disjoint unions of their sources and
of their targets.  Its bordism, its closed-up 3-manifold and its bounding 4-manifold are those
of the two, side by side.  The only point to check is that closing up commutes with disjoint
unions: each of the four gluings of a closed-up 3-manifold is the disjoint union of the two,
after the cylinder over a disjoint union is read as the disjoint union of the cylinders.

## Main definitions

* `BordismB.CSig.TwoHom.sum x y`: the disjoint union of two representatives.

## Main results

* `BordismB.CSig.IsClosedUpBordism.sum`: closing up bordisms with corners commutes with disjoint
  unions.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M M' N N' : ClosedOrientedManifold m} {S T : BordismB M N}

/-- A bordism with corners over an incoming end without points, seen over another manifold
without points in its place. -/
def relabelEmptyIn [IsEmpty M.carrier] [IsEmpty M'.carrier] (W : TwoBordism S T)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) (hf : M'.orientation.Preserves M.orientation f) :
    TwoBordism (S.relabelIn f hf) (T.relabelIn f hf) :=
  haveI := isEmpty_cylinder_carrier M
  haveI := isEmpty_cylinder_carrier M'
  { carrier := W.carrier
    orientation := W.orientation
    sourceCollar := W.sourceCollar
    targetCollar := W.targetCollar
    inCollar := fun p => isEmptyElim p.2
    outCollar := W.outCollar
    isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
    injective_sourceCollar := W.injective_sourceCollar
    preserves_sourceCollar := W.preserves_sourceCollar
    isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
    injective_targetCollar := W.injective_targetCollar
    reverses_targetCollar := W.reverses_targetCollar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
    injective_outCollar := W.injective_outCollar
    disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
    boundary_eq := by
      refine W.boundary_eq.trans (congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) ?_ rfl))
      exact (image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)).trans
        (image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)).symm }

/-- A bordism with corners over an outgoing end without points, seen over another manifold
without points in its place. -/
def relabelEmptyOut [IsEmpty N.carrier] [IsEmpty N'.carrier] (W : TwoBordism S T)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) (hg : N.orientation.Preserves N'.orientation g) :
    TwoBordism (S.relabelOut g hg) (T.relabelOut g hg) :=
  haveI := isEmpty_cylinder_carrier N
  haveI := isEmpty_cylinder_carrier N'
  { carrier := W.carrier
    orientation := W.orientation
    sourceCollar := W.sourceCollar
    targetCollar := W.targetCollar
    inCollar := W.inCollar
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
    injective_sourceCollar := W.injective_sourceCollar
    preserves_sourceCollar := W.preserves_sourceCollar
    isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
    injective_targetCollar := W.injective_targetCollar
    reverses_targetCollar := W.reverses_targetCollar
    isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
    injective_inCollar := W.injective_inCollar
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_right]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      refine W.boundary_eq.trans (congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) rfl ?_))
      exact (image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)).trans
        (image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)).symm }

/-- A bordism with corners between surfaces without points, over ends without points, has no
boundary. -/
theorem boundarylessManifold_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier]
    [IsEmpty S.carrier] [IsEmpty T.carrier] (W : TwoBordism S T) :
    BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
  rw [W.boundary_eq]
  refine eq_empty_of_forall_notMem ?_
  rintro _ ((⟨p, -⟩ | ⟨p, -⟩) | (⟨p, -⟩ | ⟨p, -⟩)) <;> exact isEmptyElim p.2

end TwoBordism

namespace CSig

open ClosedOrientedManifold (empty)

variable {A B A' B' : Obj}

/-- Two copies of the 1-manifold without points have no points. -/
instance isEmpty_empty_sum_empty : IsEmpty ((empty 1).sum (empty 1)).carrier :=
  inferInstanceAs (IsEmpty (Empty ⊕ Empty))

/-- The diffeomorphism from the cylinder over a disjoint union of two surfaces onto the disjoint
union of the cylinders. -/
def cylinderPieces (F F' : Type) [TopologicalSpace F] [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace (1 + 1)) F] [ChartedSpace (EuclideanHalfSpace (1 + 1)) F'] :
    (Icc (0 : ℝ) 1 × (F ⊕ F')) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      ((Icc (0 : ℝ) 1 × F) ⊕ (Icc (0 : ℝ) 1 × F')) :=
  Diffeomorph.prodSumDistrib (𝓡∂ (1 + 1)) (𝓡∂ 1) F F' (Icc (0 : ℝ) 1) ∞

/-- A horizontal gluing with the cylinder over a surface is one with the cylinder over an equal
surface. -/
theorem isHorizontalGluing_cylinder_congr {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {W W' : BordismB N P} {C D : BordismB M P} (h : W = W')
    {V : TwoBordism S T} {X : TwoBordism C D} {a₁ : S.carrier → C.carrier}
    {a₂ : W.carrier → C.carrier} {a₂' : W'.carrier → C.carrier} {b₁ : T.carrier → D.carrier}
    {b₂ : W.carrier → D.carrier} {b₂' : W'.carrier → D.carrier} {j : V.carrier → X.carrier}
    {k : (TwoBordism.cylinder W).carrier → X.carrier}
    {k' : (TwoBordism.cylinder W').carrier → X.carrier} (ha : HEq a₂ a₂') (hb : HEq b₂ b₂')
    (hk : HEq k k')
    (hX : TwoBordism.IsHorizontalGluing V (TwoBordism.cylinder W) X a₁ a₂ b₁ b₂ j k) :
    TwoBordism.IsHorizontalGluing V (TwoBordism.cylinder W') X a₁ a₂' b₁ b₂' j k' := by
  subst h
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hk
  exact hX

/-- The closed 3-manifold made of two closed 3-manifolds side by side. -/
def closedUpSum
    (C C' : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))) :
    TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)) :=
  haveI := C.boundarylessManifold_of_isEmpty
  haveI := C'.boundarylessManifold_of_isEmpty
  TwoBordism.ofClosed _ _ (C.carrier ⊕ C'.carrier) (C.orientation.sum C'.orientation)

variable {f f' : Hom A B} {g g' : Hom A' B'}

/-- Closing up bordisms with corners commutes with disjoint unions. -/
theorem IsClosedUpBordism.sum {X : TwoBordism f.bordism f'.bordism}
    {C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : f'.bounding.carrier → C.carrier}
    {X' : TwoBordism g.bordism g'.bordism}
    {C' : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
    {iS' : g.bounding.carrier → C'.carrier}
    {iIn' : (TwoBordism.cylinder A'.bounding).carrier → C'.carrier}
    {iX' : X'.carrier → C'.carrier}
    {iOut' : (TwoBordism.cylinder B'.bounding.reverse).carrier → C'.carrier}
    {iT' : g'.bounding.carrier → C'.carrier}
    (h : IsClosedUpBordism X C iS iIn iX iOut iT)
    (h' : IsClosedUpBordism X' C' iS' iIn' iX' iOut' iT') :
    IsClosedUpBordism (f := f.sum g) (g := f'.sum g') (X.sum X') (closedUpSum C C')
      (Sum.map iS iS') (Sum.map iIn iIn' ∘ cylinderPieces A.bounding.carrier A'.bounding.carrier)
      (Sum.map iX iX')
      (Sum.map iOut iOut' ∘
        cylinderPieces B.bounding.reverse.carrier B'.bounding.reverse.carrier)
      (Sum.map iT iT') := by
  obtain ⟨G, G₂, P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    hP, hQ, ⟨eI, eS, eI₂, eS₂⟩, hR, hC, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨G', G₂', P', Q', R', a₁', a₂', b₁', b₂', c', d', j₁', j₂', k₁', k₂', l₁', l₂', n',
    hP', hQ', ⟨eI', eS', eI₂', eS₂'⟩, hR', hC', rfl, rfl, rfl, rfl⟩ := h'
  have := isEmpty_cylinder_carrier (empty 1)
  let p := emptyDiffeomorph
  let hp := preserves_emptyDiffeomorph
  let hp' := preserves_emptyDiffeomorph_symm
  let P'' := (P.sum P').relabelEmptyIn p hp
  let Q'' := ((Q.sum Q').relabelEmptyIn p hp).relabelEmptyOut p.symm hp'
  let R'' := boundingSum R R'
  refine ⟨(G.sum G').relabelIn p hp, (G₂.sum G₂').relabelIn p hp, P'', Q'', R'',
    Sum.map a₁ a₁', Sum.map a₂ a₂', Sum.map b₁ b₁', Sum.map b₂ b₂', Sum.map c c', Sum.map d d',
    Sum.map j₁ j₁' ∘ cylinderPieces A.bounding.carrier A'.bounding.carrier, Sum.map j₂ j₂',
    Sum.map k₁ k₁',
    Sum.map k₂ k₂' ∘ cylinderPieces B.bounding.reverse.carrier B'.bounding.reverse.carrier,
    Sum.map l₁ l₁', Sum.map l₂ l₂', Sum.map n n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hA, hB, hs, -, hout, ⟨ε, hε, hsrc⟩, ε', hε', htgt⟩ := hP.sum hP'
    refine ⟨hA.relabelIn p hp, hB.relabelIn p hp,
      hs.comp_diffeomorph_left (cylinderPieces _ _)
        (preserves_prodSumDistrib A.bounding.orientation A'.bounding.orientation) ?_,
      ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩, hout, ⟨ε, hε, fun t ht => ⟨?_, (hsrc t ht).2⟩⟩,
      ε', hε', fun t ht => ⟨?_, (htgt t ht).2⟩⟩
    · rintro ⟨t, q⟩
      obtain ⟨⟨u, x | x⟩, rfl⟩ :=
        (cylinderDiffeomorph (A.manifold.sum A'.manifold)).symm.surjective q <;> rfl
    · rintro (q | q)
      · exact (hsrc t ht).1 (Sum.inl q)
      · exact (hsrc t ht).1 (Sum.inr q)
    · rintro (q | q)
      · exact (htgt t ht).1 (Sum.inl q)
      · exact (htgt t ht).1 (Sum.inr q)
  · obtain ⟨hA, hB, hs, -, -, ⟨ε, hε, hsrc⟩, ε', hε', htgt⟩ := hQ.sum hQ'
    refine isHorizontalGluing_cylinder_congr (X := Q'') (V := P'')
      (W := (B.bounding.reverse.sum B'.bounding.reverse).relabelOut p.symm hp')
      (a₂ := Sum.map f.inclOut g.inclOut) (b₂ := Sum.map f'.inclOut g'.inclOut)
      (k := Sum.map k₂ k₂' ∘ cylinderPieces B.bounding.reverse.carrier B'.bounding.reverse.carrier)
      (reverse_relabelIn_sum B.bounding B'.bounding p hp hp').symm HEq.rfl HEq.rfl HEq.rfl ?_
    refine ⟨(hA.relabelIn p hp).relabelOut p.symm hp', (hB.relabelIn p hp).relabelOut p.symm hp',
      hs.comp_diffeomorph_right (cylinderPieces _ _)
        (preserves_prodSumDistrib B.bounding.reverse.orientation
          B'.bounding.reverse.orientation) ?_,
      ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩, ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩,
      ⟨ε, hε, fun t ht => ⟨(hsrc t ht).1, ?_⟩⟩, ε', hε', fun t ht => ⟨(htgt t ht).1, ?_⟩⟩
    · rintro ⟨t, q⟩
      obtain ⟨⟨u, x | x⟩, rfl⟩ :=
        (cylinderDiffeomorph (B.manifold.sum B'.manifold)).symm.surjective q <;> rfl
    · rintro (q | q)
      · exact (hsrc t ht).2 (Sum.inl q)
      · exact (hsrc t ht).2 (Sum.inr q)
    · rintro (q | q)
      · exact (htgt t ht).2 (Sum.inl q)
      · exact (htgt t ht).2 (Sum.inr q)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Sum.map_comp_map c c' a₁ a₁').trans (congrArg₂ Sum.map eI eI')
    · exact (Sum.map_comp_map c c' a₂ a₂').trans (congrArg₂ Sum.map eS eS')
    · exact (Sum.map_comp_map d d' b₁ b₁').trans (congrArg₂ Sum.map eI₂ eI₂')
    · exact (Sum.map_comp_map d d' b₂ b₂').trans (congrArg₂ Sum.map eS₂ eS₂')
  · obtain ⟨hs, -, ⟨ε₂, hε₂, htgt⟩, -⟩ := hR
    obtain ⟨hs', -, ⟨ε₂', hε₂', htgt'⟩, -⟩ := hR'
    refine ⟨hs.sum hs', ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩,
      ⟨min ε₂ ε₂', lt_min hε₂ hε₂', ?_⟩, id, id, 1, one_pos,
      fun _ _ x => isEmptyElim x, fun _ _ y => isEmptyElim y⟩
    rintro ⟨t, q | q⟩ hq
    · exact congrArg Sum.inl (htgt (t, q) (lt_of_lt_of_le hq (min_le_left _ _)))
    · exact congrArg Sum.inr (htgt' (t, q) (lt_of_lt_of_le hq (min_le_right _ _)))
  · have hn := hC.sum hC'
    rw [← Manifold.Orientation.neg_sum] at hn
    exact hn
  · funext q
    rcases q with q | q <;> rfl
  · funext ⟨u, q⟩
    rcases q with q | q <;> rfl
  · funext q
    rcases q with q | q <;> rfl
  · funext ⟨u, q⟩
    rcases q with q | q <;> rfl

/-- The disjoint union of two representatives of 2-morphisms, from the disjoint union of the
sources to that of the targets: the bordisms, the closed-up 3-manifolds and the bounding
4-manifolds side by side, with the collars of both. -/
def TwoHom.sum (x : TwoHom f f') (y : TwoHom g g') : TwoHom (f.sum g) (f'.sum g') where
  bordism := x.bordism.sum y.bordism
  closed := closedUpSum x.closed y.closed
  inclSource := Sum.map x.inclSource y.inclSource
  inclIn := Sum.map x.inclIn y.inclIn ∘ cylinderPieces A.bounding.carrier A'.bounding.carrier
  inclBordism := Sum.map x.inclBordism y.inclBordism
  inclOut := Sum.map x.inclOut y.inclOut ∘
    cylinderPieces B.bounding.reverse.carrier B'.bounding.reverse.carrier
  inclTarget := Sum.map x.inclTarget y.inclTarget
  isClosedUp := x.isClosedUp.sum y.isClosedUp
  bounding := x.bounding.sum y.bounding
  componentwise := Bounding.isComponentwise_sum _ _ x.componentwise y.componentwise

end CSig

end BordismB
