/-
Tests for smooth hypercoverings with all their levels.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering.Sanity
import Canon.Lemmas.DeligneWeight.SheafForm.Existence
import Canon.Models.FurtherNotions.DoubleCoverHypercovering
import Canon.Models.FurtherNotions.SmoothHypercovering
import Canon.FurtherNotions.DeligneWeight.Hypercovering

/-!
# Tests for smooth hypercoverings

* The levels `0, …, r` are one of the hypercoverings with finitely many levels of the library.
* The smooth varieties `U_p` are open and dense in their compactifications and map to `X` by proper
  maps, with which the faces are compatible.
* As a set `X` is the quotient of `U_0` by the pairs of faces of the points of `U_1`.  So `X` is
  finite if `U_0` is, and `U_0` is `X` if the two faces of each point of `U_1` agree.
* The projective line with its two ends is a hypercovering of the punctured line, the same in every
  level.  The three sides of a triangle in the plane give one of the triangle, in which a corner has
  `2 ^ (p + 1)` points in the level `p`.
* Every variety has a smooth hypercovering.
* Points over infinity that fit together need not be the faces of a point: over the ends of the
  double cover `z ↦ z²` of the punctured line the two sheets come together.
-/

namespace ComparisonTheorems.DeligneWeight.HypercoveringSanity

open CategoryTheory FurtherTheory Module Module.Grassmannian FurtherNotions Set Topology

attribute [local instance] Grassmannian.classicalTopology

section Properties

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (S : SmoothHypercovering X)

/-- The levels `0, …, r`, with their faces and their maps to `X`, are one of the hypercoverings of
the library with finitely many levels. -/
theorem exists_compactifiedHypercovering (r : ℕ) : ∃ (H : CompactifiedHypercovering X r)
    (e : ∀ p : Fin (r + 1), (H.levels.obj p).points ≃ (S.level p).points),
    (∀ p, IsRegularPairMap _ _ (e p) ∧ IsRegularPairMap _ _ (e p).symm) ∧
      (∀ p x, H.toBase p x = S.toBase p (e p x)) ∧
        ∀ p hp i x, e ⟨p, Nat.lt_of_succ_lt hp⟩ (H.levels.face p hp i x) =
          S.face p i (e ⟨p + 1, hp⟩ x) :=
  ⟨S.truncate r, fun _ => .refl _, fun _ => ⟨WeightFiltration.isRegularPairMap_id,
    WeightFiltration.isRegularPairMap_id⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The points of `U_p` are those of `X_p` that do not lie over infinity. -/
theorem range_inclusion (p : ℕ) :
    range (S.inclusion p) = (S.toBase p ⁻¹' {OnePoint.infty})ᶜ := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩ h
    exact OnePoint.coe_ne_infty y.1.2 (y.2.symm.trans h)
  · intro h
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h
    exact ⟨⟨(s, x), hx.symm⟩, rfl⟩

/-- The smooth variety `U_p` is open in its compactification. -/
theorem isOpenEmbedding_inclusion (p : ℕ) : IsOpenEmbedding (S.inclusion p) := by
  refine ⟨.of_comp (S.inclusion p).hom.continuous
    (continuous_id.prodMk (S.toBase p).continuous) ?_, ?_⟩
  · convert (IsEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe.isEmbedding).comp
      (IsEmbedding.subtypeVal (p := fun y : (S.level p).points × M => S.toBase p y.1 = y.2)) using 1
    exact funext fun y => Prod.ext rfl y.2
  · rw [range_inclusion]
    exact (OnePoint.isClosed_infty.preimage (S.toBase p).continuous).isOpen_compl

/-- The smooth variety `U_p` is dense in its compactification. -/
theorem denseRange_inclusion (p : ℕ) : DenseRange (S.inclusion p) := by
  rw [DenseRange, range_inclusion]
  exact interior_eq_empty_iff_dense_compl.1 (S.isNormalCrossing p).interior_eq_empty

/-- The map of `U_p` to `X` is proper. -/
theorem isProperMap_augmentation (p : ℕ) : IsProperMap (S.augmentation p) := by
  have := X.t2Space
  have := ComplexVarietySanity.locallyCompactSpace X
  have := (S.level p).isZariskiClosed.compactSpace
  have h : IsClosed {y : (S.level p).points × M | S.toBase p y.1 = y.2} :=
    isClosed_eq ((S.toBase p).continuous.comp continuous_fst)
      (OnePoint.continuous_coe.comp continuous_snd)
  exact isProperMap_snd_of_compactSpace.comp h.isClosedEmbedding_subtypeVal.isProperMap

/-- The faces of the `U_p` are those of their compactifications. -/
theorem openFace_inclusion (p : ℕ) (j : Fin (p + 2)) :
    S.openFace p j ≫ S.inclusion p = S.inclusion (p + 1) ≫ TopCat.ofHom (S.face p j) :=
  rfl

/-- The faces of the `U_p` commute with the maps to `X`. -/
theorem openFace_augmentation (p : ℕ) (j : Fin (p + 2)) :
    S.openFace p j ≫ S.augmentation p = S.augmentation (p + 1) :=
  rfl

/-- The faces of the `U_p` satisfy the simplicial identities. -/
theorem openFace_openFace (p : ℕ) {i j : Fin (p + 2)} (h : i ≤ j) :
    S.openFace (p + 1) j.succ ≫ S.openFace p i = S.openFace (p + 1) i.castSucc ≫ S.openFace p j :=
  TopCat.hom_ext (ContinuousMap.ext fun y =>
    Subtype.ext (Prod.ext (S.face_face p i j h y.1.1) rfl))

/-- As a set `X` is the quotient of `U_0` by the pairs of faces of the points of `U_1`. -/
theorem augmentation_eq_iff {y y' : S.openPart 0} : S.augmentation 0 y = S.augmentation 0 y' ↔
    ∃ x, S.openFace 0 0 x = y ∧ S.openFace 0 1 x = y' := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := S.exists_face_zero_eq ![y.1.1, y'.1.1]
      (y.2.trans ((congrArg _ h).trans y'.2.symm)) (ne_of_eq_of_ne y.2 (OnePoint.coe_ne_infty _))
    refine ⟨⟨(x, y.1.2), (S.toBase_face 0 0 x).symm.trans ((congrArg _ (hx 0)).trans y.2)⟩,
      Subtype.ext (Prod.ext (hx 0) rfl), Subtype.ext (Prod.ext (hx 1) h)⟩
  · rintro ⟨x, rfl, rfl⟩
    rfl

/-- If the two faces of each point of `U_1` agree, `U_0` maps injectively to `X`. -/
theorem injective_augmentation (h : S.openFace 0 0 = S.openFace 0 1) :
    Function.Injective (S.augmentation 0) := fun y y' hy => by
  obtain ⟨x, rfl, rfl⟩ := (augmentation_eq_iff S).1 hy
  exact congrArg (fun f => f x) h

/-- Over each point of `X` there are points of all the `U_p` of which each is all the faces of the
next one.  So all the `U_p` map onto `X`. -/
theorem exists_face_eq (x : M) : ∃ z : ∀ p, S.openPart p,
    (∀ p, S.augmentation p (z p) = x) ∧ ∀ p j, S.openFace p j (z (p + 1)) = z p := by
  let Q : ∀ p, S.openPart p → Prop
    | 0, z => S.augmentation 0 z = x
    | p + 1, z => S.augmentation (p + 1) z = x ∧ ∀ i j, S.openFace p i z = S.openFace p j z
  have hQ : ∀ p z, Q p z → S.augmentation p z = x
    | 0, _, h => h
    | _ + 1, _, h => h.1
  have step (p) (z : {z // Q p z}) : ∃ z' : {z // Q (p + 1) z}, ∀ j, S.openFace p j z' = z := by
    have h0 : S.toBase p z.1.1.1 ≠ OnePoint.infty :=
      ne_of_eq_of_ne z.1.2 (OnePoint.coe_ne_infty _)
    obtain ⟨y, hy⟩ : ∃ y, ∀ j, S.face p j y = z.1.1.1 := by
      cases p with
      | zero => exact S.exists_face_zero_eq _ rfl h0
      | succ p =>
        exact S.exists_face_succ_eq p _ (fun i j _ => congrArg (fun y => y.1.1) (z.2.2 i j)) h0
    let z' : S.openPart (p + 1) :=
      ⟨(y, z.1.1.2), (S.toBase_face p 0 y).symm.trans ((congrArg _ (hy 0)).trans z.1.2)⟩
    have hz' (j) : S.openFace p j z' = z.1 := Subtype.ext (Prod.ext (hy j) rfl)
    exact ⟨⟨z', hQ p z.1 z.2, fun i j => (hz' i).trans (hz' j).symm⟩, hz'⟩
  choose next hnext using step
  obtain ⟨y, hy⟩ := S.exists_toBase_eq x
  let z (p : ℕ) : {z // Q p z} := Nat.rec ⟨⟨(y, x), hy⟩, rfl⟩ next p
  exact ⟨fun p => (z p).1, fun p => hQ p _ (z p).2, fun p => hnext p (z p)⟩

end Properties

/-! ## Examples -/

/-- The punctured line has a smooth hypercovering whose levels are all the projective line, with the
two ends over infinity. -/
theorem exists_puncturedLine : ∃ S : SmoothHypercovering ComplexVariety.puncturedLine, ∀ p,
    S.level p = CompactifiedHypercovering.projectiveLine ∧ Function.Bijective (S.augmentation p) :=
  ⟨.puncturedLine, fun p => ⟨rfl, injective_augmentation .puncturedLine rfl, fun x =>
    (exists_face_eq .puncturedLine x).elim fun z hz => ⟨z p, hz.1 p⟩⟩⟩

/-- The triangle of lines in the plane has a smooth hypercovering by its sides and their
intersections: a point that lies on `s` sides has `s ^ (p + 1)` points of the level `p` over it. -/
theorem exists_triangle :
    ∃ S : SmoothHypercovering (ComplexVariety.ofPair isZariskiClosedPair_triangle),
      ∀ p (x : triangle),
        Nat.card {y // S.toBase p y = x} = Nat.card {k // x.1 ∈ side k} ^ (p + 1) :=
  exists_cechNerve isZariskiClosedPair_side isNonsingularPair_iInter_side (by norm_num) iUnion_side _

/-- The points of `U_0` are not in general points of `X`: two sides of the triangle meet. -/
theorem exists_not_injective_augmentation :
    ∃ (M : Type) (_ : TopologicalSpace M) (X : ComplexVariety M) (S : SmoothHypercovering X),
      ¬ Function.Injective (S.augmentation 0) := by
  obtain ⟨S, hS⟩ := exists_triangle
  obtain ⟨W, h0, h1⟩ := nonempty_side_inter (i := 0) (j := 1) (by decide)
  let x : triangle := ⟨W, side_subset_triangle 0 h0⟩
  have hx : 1 < Nat.card {y // S.toBase 0 y = x} := by
    rw [hS 0 x, pow_one, Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨0, h0⟩, ⟨1, h1⟩, by simp⟩
  have := Nat.finite_of_card_ne_zero (zero_lt_one.trans hx).ne'
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩, hbc⟩ := Finite.one_lt_card_iff_nontrivial.1 hx
  refine ⟨_, _, _, S, fun h => hbc (Subtype.ext ?_)⟩
  exact congrArg (fun y => y.1.1) (@h ⟨(b, x), hb⟩ ⟨(c, x), hc⟩ rfl)

/-- Every variety has a smooth hypercovering. -/
theorem nonempty_smoothHypercovering {M : Type} [TopologicalSpace M] (X : ComplexVariety M) :
    Nonempty (SmoothHypercovering X) :=
  DeligneWeight.nonempty_smoothHypercovering X

/-- Points of `X_1` over infinity that fit together like the faces of a simplex need not be the
faces of a point. -/
theorem exists_matching_infty :
    ∃ (S : SmoothHypercovering ComplexVariety.puncturedLine) (y : Fin 3 → (S.level 1).points),
      (∀ i j : Fin 2, i ≤ j → S.face 0 i (y j.succ) = S.face 0 j (y i.castSucc)) ∧
        ∀ x, ∃ i, S.face 1 i x ≠ y i :=
  exists_smoothHypercovering_matching_infty

end ComparisonTheorems.DeligneWeight.HypercoveringSanity
