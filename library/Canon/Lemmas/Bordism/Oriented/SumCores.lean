/-
The canonical diffeomorphisms between disjoint unions of bordisms, over those of their ends.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.Bordism.Oriented.TwoSideRelabel

/-!
# Disjoint unions of bordisms over the canonical diffeomorphisms of their ends

The disjoint union of oriented bordisms, and of oriented bordisms between bordisms, is associative,
commutative and
has the cylinders over the empty manifold as units, up to diffeomorphisms which lie over the
canonical diffeomorphisms of the disjoint unions of the ends.  These diffeomorphisms are
compatible with gluing and with cylinders.  They are the geometry behind the associativity, the
unitors and the symmetry of the bordism bicategory as natural families.

## Main definitions

* `BordismB.TwoBordism.IsOver φ ψ p q e`: the diffeomorphism `e` of bordisms between
  bordisms lies over `p`, `q` on the source and the target and over the products of the segment
  with `φ`, `ψ` on the two sides.
* `BordismB.sumAssocBordism`, `BordismB.sumCommBordism`,
  `BordismB.emptySumBordism`, `BordismB.sumEmptyBordism`: the four
  diffeomorphisms of bordisms.

## Main results

* `BordismB.isOver_sumAssocBordism` and its three companions: they lie over the
  canonical diffeomorphisms of the ends.
* `BordismB.TwoBordism.exists_isOver_sumAssoc` and its three companions: disjoint
  unions of bordisms between bordisms correspond over them.
* `BordismB.sumAssocBordism_sumGlueDiffeo_glueL`, `…_glueR` and their companions:
  compatibility with gluing.
* `BordismB.sumAssocBordism_cylinder` and its companions: compatibility with
  cylinders.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M N P M' N' P' M'' N'' P'' : ClosedOrientedManifold m}

/-! ### Diffeomorphisms over diffeomorphisms of the ends -/

/-- `cylinderCongrDiffeomorph φ` keeps the segment coordinate and applies `φ`. -/
@[simp]
theorem cylinderCongrDiffeomorph_apply (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    cylinderCongrDiffeomorph φ ((cylinderDiffeomorph M).symm (u, x)) =
      (cylinderDiffeomorph N).symm (u, φ x) :=
  rfl

namespace TwoBordism

variable {S T : BordismB M N} {S' T' : BordismB M' N'}

/-- The diffeomorphism `e` from `W` onto `W'` preserves orientation and lies over `p` and `q` on
the sources and the targets and over the products of the segment with `φ` and `ψ` on the two
sides, near the boundary. -/
def IsOver (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier)
    (ψ : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (p : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S'.carrier)
    (q : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    {W : TwoBordism S T} {W' : TwoBordism S' T'}
    (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier) :
    Prop :=
  W.orientation.Preserves W'.orientation e ∧ ∃ ε : ℝ, 0 < ε ∧
    (∀ z : EuclideanHalfSpace 1 × S.carrier, z.1.1 0 < ε →
      e (W.sourceCollar z) = W'.sourceCollar (z.1, p z.2)) ∧
    (∀ z : EuclideanHalfSpace 1 × T.carrier, z.1.1 0 < ε →
      e (W.targetCollar z) = W'.targetCollar (z.1, q z.2)) ∧
    (∀ z : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, z.1.1 0 < ε →
      e (W.inCollar z) = W'.inCollar (z.1, cylinderCongrDiffeomorph φ z.2)) ∧
    ∀ z : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, z.1.1 0 < ε →
      e (W.outCollar z) = W'.outCollar (z.1, cylinderCongrDiffeomorph ψ z.2)

end TwoBordism

/-! ### The four diffeomorphisms of bordisms -/

/-- `(W ⊔ W') ⊔ W'' ≃ W ⊔ (W' ⊔ W'')` for bordisms. -/
def sumAssocBordism (W : BordismB M N) (W' : BordismB M' N') (W'' : BordismB M'' N'') :
    ((W.sum W').sum W'').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (W.sum (W'.sum W'')).carrier :=
  Diffeomorph.sumAssoc (𝓡∂ (m + 1)) W.carrier ∞ W'.carrier W''.carrier

/-- `W ⊔ W' ≃ W' ⊔ W` for bordisms. -/
def sumCommBordism (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (W'.sum W).carrier :=
  Diffeomorph.sumComm (𝓡∂ (m + 1)) W.carrier ∞ W'.carrier

/-- The disjoint union of the cylinder over the empty manifold and `W` is `W`. -/
def emptySumBordism (W : BordismB M N) :
    ((cylinder (empty m)).sum W).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier :=
  haveI := isEmpty_cylinder_empty m
  Diffeomorph.emptySum (𝓡∂ (m + 1)) W.carrier (cylinder (empty m)).carrier ∞

/-- The disjoint union of `W` and the cylinder over the empty manifold is `W`. -/
def sumEmptyBordism (W : BordismB M N) :
    (W.sum (cylinder (empty m))).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier :=
  haveI := isEmpty_cylinder_empty m
  Diffeomorph.sumEmpty (𝓡∂ (m + 1)) W.carrier ∞

/-- The associativity of disjoint unions of bordisms preserves orientation. -/
theorem preserves_sumAssocBordism (W : BordismB M N) (W' : BordismB M' N')
    (W'' : BordismB M'' N'') : ((W.sum W').sum W'').orientation.Preserves
      (W.sum (W'.sum W'')).orientation (sumAssocBordism W W' W'') :=
  Manifold.Orientation.preserves_sumAssoc _ _ _

/-- The symmetry of disjoint unions of bordisms preserves orientation. -/
theorem preserves_sumCommBordism (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').orientation.Preserves (W'.sum W).orientation (sumCommBordism W W') :=
  Manifold.Orientation.preserves_sumSwap _ _

/-- The left unit of disjoint unions of bordisms preserves orientation. -/
theorem preserves_emptySumBordism (W : BordismB M N) :
    ((cylinder (empty m)).sum W).orientation.Preserves W.orientation (emptySumBordism W) :=
  haveI := isEmpty_cylinder_empty m
  Manifold.Orientation.preserves_emptySum _ _

/-- The right unit of disjoint unions of bordisms preserves orientation. -/
theorem preserves_sumEmptyBordism (W : BordismB M N) :
    (W.sum (cylinder (empty m))).orientation.Preserves W.orientation (sumEmptyBordism W) :=
  haveI := isEmpty_cylinder_empty m
  Manifold.Orientation.preserves_sumEmpty _ _

/-- The associativity of disjoint unions of bordisms lies over that of the ends. -/
theorem isOver_sumAssocBordism (W : BordismB M N) (W' : BordismB M' N')
    (W'' : BordismB M'' N'') :
    IsOver (sumAssoc M M' M'') (sumAssoc N N' N'') (sumAssocBordism W W' W'') :=
  ⟨preserves_sumAssocBordism W W' W'', 1, one_pos, fun ⟨_, x⟩ _ => by rcases x with (x | x) | x <;>
      rfl,
    fun ⟨_, x⟩ _ => by rcases x with (x | x) | x <;> rfl⟩

/-- The symmetry of disjoint unions of bordisms lies over that of the ends. -/
theorem isOver_sumCommBordism (W : BordismB M N) (W' : BordismB M' N') :
    IsOver (sumComm M M') (sumComm N N') (sumCommBordism W W') :=
  ⟨preserves_sumCommBordism W W', 1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl,
    fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩

/-- The left unit of disjoint unions of bordisms lies over that of the ends. -/
theorem isOver_emptySumBordism (W : BordismB M N) :
    IsOver (emptySum M) (emptySum N) (emptySumBordism W) :=
  ⟨preserves_emptySumBordism W, 1, one_pos, fun ⟨_, x⟩ _ => by
      rcases x with x | x
      · exact isEmptyElim (α := (empty m).carrier) x
      · rfl,
    fun ⟨_, x⟩ _ => by
      rcases x with x | x
      · exact isEmptyElim (α := (empty m).carrier) x
      · rfl⟩

/-- The right unit of disjoint unions of bordisms lies over that of the ends. -/
theorem isOver_sumEmptyBordism (W : BordismB M N) :
    IsOver (sumEmpty M) (sumEmpty N) (sumEmptyBordism W) :=
  ⟨preserves_sumEmptyBordism W, 1, one_pos, fun ⟨_, x⟩ _ => by
      rcases x with x | x
      · rfl
      · exact isEmptyElim (α := (empty m).carrier) x,
    fun ⟨_, x⟩ _ => by
      rcases x with x | x
      · rfl
      · exact isEmptyElim (α := (empty m).carrier) x⟩

/-! ### Bordisms between bordisms -/

namespace TwoBordism

variable {S T : BordismB M N} {S' T' : BordismB M' N'} {S'' T'' : BordismB M'' N''}

/-- Disjoint unions of bordisms between bordisms are associative over the associativity of their
faces. -/
theorem exists_isOver_sumAssoc (W : TwoBordism S T) (W' : TwoBordism S' T')
    (W'' : TwoBordism S'' T'') :
    ∃ e, IsOver (W := (W.sum W').sum W'') (W' := W.sum (W'.sum W''))
      (ClosedOrientedManifold.sumAssoc M M' M'') (ClosedOrientedManifold.sumAssoc N N' N'')
      (sumAssocBordism S S' S'') (sumAssocBordism T T' T'') e := by
  refine ⟨Diffeomorph.sumAssoc ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ W'.carrier W''.carrier,
    Manifold.Orientation.preserves_sumAssoc _ _ _, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, (x | x) | x⟩ _ <;> rfl
  · rintro ⟨t, (x | x) | x⟩ _ <;> rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, (x | x) | x⟩, rfl⟩ :=
      (cylinderDiffeomorph ((M.sum M').sum M'')).symm.surjective c <;> rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, (x | x) | x⟩, rfl⟩ :=
      (cylinderDiffeomorph ((N.sum N').sum N'')).symm.surjective c <;> rfl

/-- Disjoint unions of bordisms between bordisms are symmetric over the symmetry of their
faces. -/
theorem exists_isOver_sumComm (W : TwoBordism S T) (W' : TwoBordism S' T') :
    ∃ e, IsOver (W := W.sum W') (W' := W'.sum W)
      (ClosedOrientedManifold.sumComm M M') (ClosedOrientedManifold.sumComm N N')
      (sumCommBordism S S') (sumCommBordism T T') e := by
  refine ⟨Diffeomorph.sumComm ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ W'.carrier,
    Manifold.Orientation.preserves_sumSwap _ _, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x | x⟩ _ <;> rfl
  · rintro ⟨t, x | x⟩ _ <;> rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ :=
      (cylinderDiffeomorph (M.sum M')).symm.surjective c <;> rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ :=
      (cylinderDiffeomorph (N.sum N')).symm.surjective c <;> rfl

/-- The cylinder over the cylinder over the empty manifold is empty. -/
theorem isEmpty_cylinder_cylinder_empty (m : ℕ) :
    IsEmpty (TwoBordism.cylinder (BordismB.cylinder (ClosedOrientedManifold.empty m))).carrier :=
  ⟨fun z => (isEmpty_cylinder_empty m).false z.2⟩

/-- The identity of the cylinder over the empty manifold is a left unit for disjoint unions of
bordisms between bordisms, over the left units of the faces. -/
theorem exists_isOver_emptySum (W : TwoBordism S T) :
    ∃ e, IsOver (W := (TwoBordism.cylinder (BordismB.cylinder (ClosedOrientedManifold.empty m))).sum
        W)
      (W' := W) (ClosedOrientedManifold.emptySum M) (ClosedOrientedManifold.emptySum N)
      (emptySumBordism S) (emptySumBordism T) e := by
  have := isEmpty_cylinder_cylinder_empty m
  have := isEmpty_cylinder_empty m
  refine ⟨Diffeomorph.emptySum ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier
    (TwoBordism.cylinder (BordismB.cylinder (ClosedOrientedManifold.empty m))).carrier ∞,
    Manifold.Orientation.preserves_emptySum _ _, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x | x⟩ _
    · exact isEmptyElim x
    · rfl
  · rintro ⟨t, x | x⟩ _
    · exact isEmptyElim x
    · rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ :=
      (cylinderDiffeomorph ((ClosedOrientedManifold.empty m).sum M)).symm.surjective c
    · exact isEmptyElim x
    · rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ :=
      (cylinderDiffeomorph ((ClosedOrientedManifold.empty m).sum N)).symm.surjective c
    · exact isEmptyElim x
    · rfl

/-- The identity of the cylinder over the empty manifold is a right unit for disjoint unions of
bordisms between bordisms, over the right units of the faces. -/
theorem exists_isOver_sumEmpty (W : TwoBordism S T) :
    ∃ e, IsOver (W := W.sum (TwoBordism.cylinder
        (BordismB.cylinder (ClosedOrientedManifold.empty m))))
      (W' := W) (ClosedOrientedManifold.sumEmpty M) (ClosedOrientedManifold.sumEmpty N)
      (sumEmptyBordism S) (sumEmptyBordism T) e := by
  have := isEmpty_cylinder_cylinder_empty m
  have := isEmpty_cylinder_empty m
  refine ⟨Diffeomorph.sumEmpty ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞,
    Manifold.Orientation.preserves_sumEmpty _ _, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x | x⟩ _
    · rfl
    · exact isEmptyElim x
  · rintro ⟨t, x | x⟩ _
    · rfl
    · exact isEmptyElim x
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ :=
      (cylinderDiffeomorph (M.sum (ClosedOrientedManifold.empty m))).symm.surjective c
    · rfl
    · exact isEmptyElim x
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ :=
      (cylinderDiffeomorph (N.sum (ClosedOrientedManifold.empty m))).symm.surjective c
    · rfl
    · exact isEmptyElim x

end TwoBordism

/-! ### Compatibility with gluing -/

section Glue

variable (S : BordismB M N) (T : BordismB N P) (S' : BordismB M' N') (T' : BordismB N' P')
  (S'' : BordismB M'' N'') (T'' : BordismB N'' P'')

/-- On the first piece of a gluing of triple disjoint unions, reassociating the summands after
splitting the gluing is splitting it after reassociating the summands. -/
theorem sumAssocBordism_sumGlueDiffeo_glueL (w : ((S.sum S').sum S'').carrier) :
    sumAssocBordism (glue S T) (glue S' T') (glue S'' T'')
        (Sum.map (sumGlueDiffeo S S' T T') id
          (sumGlueDiffeo (S.sum S') S'' (T.sum T') T''
            (glueL ((S.sum S').sum S'') ((T.sum T').sum T'') w))) =
      Sum.map id (sumGlueDiffeo S' S'' T' T'')
        (sumGlueDiffeo S (S'.sum S'') T (T'.sum T'')
          (glueL (S.sum (S'.sum S'')) (T.sum (T'.sum T'')) (sumAssocBordism S S' S'' w))) := by
  rw [sumGlueDiffeo_glueL, sumGlueDiffeo_glueL]
  rcases w with (w | w) | w
  · exact congrArg _ (congrArg Sum.inl (sumGlueDiffeo_glueL_inl S S' T T' w))
  · exact (congrArg _ (congrArg Sum.inl (sumGlueDiffeo_glueL_inr S S' T T' w))).trans
      (congrArg Sum.inr (sumGlueDiffeo_glueL_inl S' S'' T' T'' w).symm)
  · exact congrArg Sum.inr (sumGlueDiffeo_glueL_inr S' S'' T' T'' w).symm

/-- On the second piece of a gluing of triple disjoint unions, reassociating the summands after
splitting the gluing is splitting it after reassociating the summands. -/
theorem sumAssocBordism_sumGlueDiffeo_glueR (w : ((T.sum T').sum T'').carrier) :
    sumAssocBordism (glue S T) (glue S' T') (glue S'' T'')
        (Sum.map (sumGlueDiffeo S S' T T') id
          (sumGlueDiffeo (S.sum S') S'' (T.sum T') T''
            (glueR ((S.sum S').sum S'') ((T.sum T').sum T'') w))) =
      Sum.map id (sumGlueDiffeo S' S'' T' T'')
        (sumGlueDiffeo S (S'.sum S'') T (T'.sum T'')
          (glueR (S.sum (S'.sum S'')) (T.sum (T'.sum T'')) (sumAssocBordism T T' T'' w))) := by
  rw [sumGlueDiffeo_glueR, sumGlueDiffeo_glueR]
  rcases w with (w | w) | w
  · exact congrArg _ (congrArg Sum.inl (sumGlueDiffeo_glueR_inl S S' T T' w))
  · exact (congrArg _ (congrArg Sum.inl (sumGlueDiffeo_glueR_inr S S' T T' w))).trans
      (congrArg Sum.inr (sumGlueDiffeo_glueR_inl S' S'' T' T'' w).symm)
  · exact congrArg Sum.inr (sumGlueDiffeo_glueR_inr S' S'' T' T'' w).symm

/-- On the first piece of a gluing of disjoint unions, exchanging the summands commutes with
splitting the gluing. -/
theorem sumCommBordism_sumGlueDiffeo_glueL (w : (S.sum S').carrier) :
    sumCommBordism (glue S T) (glue S' T')
        (sumGlueDiffeo S S' T T' (glueL (S.sum S') (T.sum T') w)) =
      sumGlueDiffeo S' S T' T (glueL (S'.sum S) (T'.sum T) (sumCommBordism S S' w)) := by
  rw [sumGlueDiffeo_glueL, sumGlueDiffeo_glueL]
  rcases w with w | w <;> rfl

/-- On the second piece of a gluing of disjoint unions, exchanging the summands commutes with
splitting the gluing. -/
theorem sumCommBordism_sumGlueDiffeo_glueR (w : (T.sum T').carrier) :
    sumCommBordism (glue S T) (glue S' T')
        (sumGlueDiffeo S S' T T' (glueR (S.sum S') (T.sum T') w)) =
      sumGlueDiffeo S' S T' T (glueR (S'.sum S) (T'.sum T) (sumCommBordism T T' w)) := by
  rw [sumGlueDiffeo_glueR, sumGlueDiffeo_glueR]
  rcases w with w | w <;> rfl

/-- On the first piece, removing an empty first summand before or after gluing gives the same
point: whatever isomorphism `q` turns the gluing of the two empty cylinders into one. -/
theorem emptySumBordism_sumGlueDiffeo_glueL
    (q : CollarDiffeo (glue (cylinder (empty m)) (cylinder (empty m))) (cylinder (empty m)))
    (w : ((cylinder (empty m)).sum S).carrier) :
    emptySumBordism (glue S T)
        (Sum.map q id (sumGlueDiffeo (cylinder (empty m)) S (cylinder (empty m)) T
          (glueL ((cylinder (empty m)).sum S) ((cylinder (empty m)).sum T) w))) =
      glueL S T (emptySumBordism S w) := by
  rw [sumGlueDiffeo_glueL]
  rcases w with w | w
  · exact ((isEmpty_cylinder_empty m).false w).elim
  · rfl

/-- On the second piece, removing an empty first summand before or after gluing gives the same
point. -/
theorem emptySumBordism_sumGlueDiffeo_glueR
    (q : CollarDiffeo (glue (cylinder (empty m)) (cylinder (empty m))) (cylinder (empty m)))
    (w : ((cylinder (empty m)).sum T).carrier) :
    emptySumBordism (glue S T)
        (Sum.map q id (sumGlueDiffeo (cylinder (empty m)) S (cylinder (empty m)) T
          (glueR ((cylinder (empty m)).sum S) ((cylinder (empty m)).sum T) w))) =
      glueR S T (emptySumBordism T w) := by
  rw [sumGlueDiffeo_glueR]
  rcases w with w | w
  · exact ((isEmpty_cylinder_empty m).false w).elim
  · rfl

/-- On the first piece, removing an empty second summand before or after gluing gives the same
point. -/
theorem sumEmptyBordism_sumGlueDiffeo_glueL
    (q : CollarDiffeo (glue (cylinder (empty m)) (cylinder (empty m))) (cylinder (empty m)))
    (w : (S.sum (cylinder (empty m))).carrier) :
    sumEmptyBordism (glue S T)
        (Sum.map id q (sumGlueDiffeo S (cylinder (empty m)) T (cylinder (empty m))
          (glueL (S.sum (cylinder (empty m))) (T.sum (cylinder (empty m))) w))) =
      glueL S T (sumEmptyBordism S w) := by
  rw [sumGlueDiffeo_glueL]
  rcases w with w | w
  · rfl
  · exact ((isEmpty_cylinder_empty m).false w).elim

/-- On the second piece, removing an empty second summand before or after gluing gives the same
point. -/
theorem sumEmptyBordism_sumGlueDiffeo_glueR
    (q : CollarDiffeo (glue (cylinder (empty m)) (cylinder (empty m))) (cylinder (empty m)))
    (w : (T.sum (cylinder (empty m))).carrier) :
    sumEmptyBordism (glue S T)
        (Sum.map id q (sumGlueDiffeo S (cylinder (empty m)) T (cylinder (empty m))
          (glueR (S.sum (cylinder (empty m))) (T.sum (cylinder (empty m))) w))) =
      glueR S T (sumEmptyBordism T w) := by
  rw [sumGlueDiffeo_glueR]
  rcases w with w | w
  · rfl
  · exact ((isEmpty_cylinder_empty m).false w).elim

end Glue

/-! ### Compatibility with cylinders -/

/-- On cylinders the associativity is the product of the segment with the associativity of the
manifolds. -/
theorem sumAssocBordism_cylinder (w : (((cylinder M).sum (cylinder M')).sum
    (cylinder M'')).carrier) :
    cylinderSumIso M (M'.sum M'') (Sum.map id (cylinderSumIso M' M'')
        (sumAssocBordism (cylinder M) (cylinder M') (cylinder M'') w)) =
      cylinderCongrDiffeomorph (sumAssoc M M' M'')
        (cylinderSumIso (M.sum M') M'' (Sum.map (cylinderSumIso M M') id w)) := by
  rcases w with (w | w) | w <;> rfl

/-- On cylinders the symmetry is the product of the segment with the symmetry of the
manifolds. -/
theorem sumCommBordism_cylinder (w : ((cylinder M).sum (cylinder M')).carrier) :
    cylinderSumIso M' M (sumCommBordism (cylinder M) (cylinder M') w) =
      cylinderCongrDiffeomorph (sumComm M M') (cylinderSumIso M M' w) := by
  rcases w with w | w <;> rfl

/-- On cylinders the left unit is the product of the segment with the left unit of the
manifold. -/
theorem emptySumBordism_cylinder (w : ((cylinder (empty m)).sum (cylinder M)).carrier) :
    emptySumBordism (cylinder M) w =
      cylinderCongrDiffeomorph (emptySum M) (cylinderSumIso (empty m) M w) := by
  rcases w with w | w
  · exact ((isEmpty_cylinder_empty m).false w).elim
  · rfl

/-- On cylinders the right unit is the product of the segment with the right unit of the
manifold. -/
theorem sumEmptyBordism_cylinder (w : ((cylinder M).sum (cylinder (empty m))).carrier) :
    sumEmptyBordism (cylinder M) w =
      cylinderCongrDiffeomorph (sumEmpty M) (cylinderSumIso M (empty m) w) := by
  rcases w with w | w
  · rfl
  · exact ((isEmpty_cylinder_empty m).false w).elim

end BordismB

end
