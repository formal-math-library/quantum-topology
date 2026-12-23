/-
The disjoint union of classes of oriented bordisms between bordisms.
-/
import Canon.Bordism.TwoSum
import Canon.Lemmas.Bordism.TwoSumVGlue
import Canon.Lemmas.Bordism.TwoSumHGluing
import Canon.Bordism.CobBicat

/-!
# The disjoint union of classes of bordisms between bordisms

The disjoint union of oriented bordisms between bordisms respects their equivalence, hence
descends to classes.  On classes it is functorial for the vertical composition, it interchanges with
the
horizontal composition, and it sends the classes of mapping cylinders to classes of mapping
cylinders.  These are the facts from which disjoint union becomes a homomorphism of bicategories
on the bordism bicategory.

## Main definitions

* `BordismB.CollarDiffeo.sum p p'`: the disjoint union of two isomorphisms of bordisms.
* `BordismB.cylinderSumIso M M'`: the isomorphism from the disjoint union of the
  cylinders over `M` and `M'` onto the cylinder over `M ⊔ M'`.
* `BordismB.sumGlueDiffeo S S' T T'`: the isomorphism between the gluing of two
  disjoint unions and the disjoint union of the two gluings which respects the four pieces.
* `BordismB.TwoBordism.Class.sum f g`: the disjoint union of two classes.

## Main results

* `BordismB.TwoBordism.Class.sum_vcomp`: interchange with the vertical composition.
* `BordismB.TwoBordism.Class.hcomp_sum`: interchange with the horizontal composition.
* `BordismB.TwoBordism.Class.sum_ofDiffeo`: the disjoint union of two mapping
  cylinders.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m}

namespace CollarDiffeo

variable {S T U : BordismB M N} {S' T' U' : BordismB M' N'}

/-- The disjoint union of two diffeomorphisms of bordisms agrees with the incoming collars of the
disjoint unions. -/
theorem sum_inCollar (p : CollarDiffeo S T) (p' : CollarDiffeo S' T') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × (M.sum M').carrier, q.1.1 0 < ε →
      Diffeomorph.sumCongr p.toDiffeomorph p'.toDiffeomorph ((S.sum S').inCollar q) =
        (T.sum T').inCollar q := by
  obtain ⟨ε, hε, h⟩ := p.inCollar
  obtain ⟨ε', hε', h'⟩ := p'.inCollar
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  rintro ⟨t, x | x⟩ hq
  · exact congrArg Sum.inl (h (t, x) (lt_of_lt_of_le hq (min_le_left _ _)))
  · exact congrArg Sum.inr (h' (t, x) (lt_of_lt_of_le hq (min_le_right _ _)))

/-- The disjoint union of two diffeomorphisms of bordisms agrees with the outgoing collars of the
disjoint unions. -/
theorem sum_outCollar (p : CollarDiffeo S T) (p' : CollarDiffeo S' T') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × (N.sum N').carrier, q.1.1 0 < ε →
      Diffeomorph.sumCongr p.toDiffeomorph p'.toDiffeomorph ((S.sum S').outCollar q) =
        (T.sum T').outCollar q := by
  obtain ⟨ε, hε, h⟩ := p.outCollar
  obtain ⟨ε', hε', h'⟩ := p'.outCollar
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  rintro ⟨t, x | x⟩ hq
  · exact congrArg Sum.inl (h (t, x) (lt_of_lt_of_le hq (min_le_left _ _)))
  · exact congrArg Sum.inr (h' (t, x) (lt_of_lt_of_le hq (min_le_right _ _)))

/-- The disjoint union of two isomorphisms of bordisms. -/
def sum (p : CollarDiffeo S T) (p' : CollarDiffeo S' T') : CollarDiffeo (S.sum S') (T.sum T') :=
  ⟨Diffeomorph.sumCongr p.toDiffeomorph p'.toDiffeomorph,
    Manifold.Orientation.Preserves.sumMap p.preserves p'.preserves,
    sum_inCollar p p', sum_outCollar p p'⟩

@[simp]
theorem sum_apply_inl (p : CollarDiffeo S T) (p' : CollarDiffeo S' T') (x : S.carrier) :
    p.sum p' (Sum.inl x) = Sum.inl (p x) := rfl

@[simp]
theorem sum_apply_inr (p : CollarDiffeo S T) (p' : CollarDiffeo S' T') (x : S'.carrier) :
    p.sum p' (Sum.inr x) = Sum.inr (p' x) := rfl

/-- The disjoint union of two identities is the identity. -/
theorem refl_sum_refl (S : BordismB M N) (S' : BordismB M' N') :
    (refl S).sum (refl S') = refl (S.sum S') :=
  ext fun x => by rcases x with x | x <;> rfl

/-- The disjoint union of two composites is the composite of the disjoint unions. -/
theorem trans_sum_trans (p : CollarDiffeo S T) (q : CollarDiffeo T U) (p' : CollarDiffeo S' T')
    (q' : CollarDiffeo T' U') : (p.trans q).sum (p'.trans q') = (p.sum p').trans (q.sum q') :=
  ext fun x => by rcases x with x | x <;> rfl

end CollarDiffeo

/-- The distribution of a product over a disjoint union preserves the orientations. -/
theorem preserves_prodSumDistrib {k : ℕ} [NeZero k] {A A' : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace k) A] [IsManifold (𝓡∂ k) ∞ A] [TopologicalSpace A']
    [ChartedSpace (EuclideanHalfSpace k) A'] [IsManifold (𝓡∂ k) ∞ A']
    (o : Manifold.Orientation (𝓡∂ k) A) (o' : Manifold.Orientation (𝓡∂ k) A') :
    ((Manifold.Orientation.icc 0 1).prod (o.sum o')).Preserves
      (((Manifold.Orientation.icc 0 1).prod o).sum ((Manifold.Orientation.icc 0 1).prod o'))
      (Diffeomorph.prodSumDistrib (𝓡∂ k) (𝓡∂ 1) A A' (Icc (0 : ℝ) 1) ∞) := by
  have hd : (Manifold.sumCollar id id :
      Icc (0 : ℝ) 1 × (A ⊕ A') → (Icc (0 : ℝ) 1 × A) ⊕ (Icc (0 : ℝ) 1 × A')) =
      Diffeomorph.prodSumDistrib (𝓡∂ k) (𝓡∂ 1) A A' (Icc (0 : ℝ) 1) ∞ := by
    funext q
    rcases q with ⟨u, p | p⟩ <;> rfl
  exact hd ▸ Manifold.Orientation.preserves_sumCollar (f := id) (g := id)
    (Manifold.Orientation.Preserves.id _) (Manifold.Orientation.Preserves.id _)

/-- The comparison of the cylinder over a disjoint union with the disjoint union of the cylinders
preserves the orientations. -/
theorem preserves_cylinderSumDiffeomorph (M M' : ClosedOrientedManifold m) :
    (cylinder (M.sum M')).orientation.Preserves
      ((cylinder M).orientation.sum (cylinder M').orientation) (cylinderSumDiffeomorph M M') := by
  have hd : (Manifold.sumCollar (cylinderDiffeomorph M).symm (cylinderDiffeomorph M').symm :
      Icc (0 : ℝ) 1 × (M.sum M').carrier → (cylinder M).carrier ⊕ (cylinder M').carrier) =
      (Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier M'.carrier (Icc (0 : ℝ) 1) ∞).trans
        (Diffeomorph.sumCongrModel (cylinderDiffeomorph M).symm
          (cylinderDiffeomorph M').symm) := by
    funext q
    rcases q with ⟨u, x | x⟩ <;> rfl
  exact (preserves_cylinderDiffeomorph (M.sum M')).diffeomorph_trans
    (hd ▸ Manifold.Orientation.preserves_sumCollar (preserves_cylinderDiffeomorph_symm M)
      (preserves_cylinderDiffeomorph_symm M'))

/-- The isomorphism from the disjoint union of the cylinders over `M` and `M'` onto the cylinder
over their disjoint union: `(u, x)` in either summand goes to `(u, x)`. -/
def cylinderSumIso (M M' : ClosedOrientedManifold m) :
    CollarDiffeo ((cylinder M).sum (cylinder M')) (cylinder (M.sum M')) :=
  ⟨(cylinderSumDiffeomorph M M').symm,
    (preserves_cylinderSumDiffeomorph M M').of_inverse
      (cylinderSumDiffeomorph M M').apply_symm_apply
      ((cylinderSumDiffeomorph M M').mdifferentiable (by simp))
      ((cylinderSumDiffeomorph M M').symm.mdifferentiable (by simp)),
    ⟨1, one_pos, by rintro ⟨t, x | x⟩ _ <;> rfl⟩,
    ⟨1, one_pos, by rintro ⟨t, x | x⟩ _ <;> rfl⟩⟩

/-- On the first summand, `cylinderSumIso` keeps the two coordinates of a point. -/
theorem cylinderSumIso_inl (M M' : ClosedOrientedManifold m) (c : (cylinder M).carrier) :
    cylinderSumIso M M' (Sum.inl c) = (cylinderDiffeomorph (M.sum M')).symm
      ((cylinderDiffeomorph M c).1, Sum.inl (cylinderDiffeomorph M c).2) := rfl

/-- On the second summand, `cylinderSumIso` keeps the two coordinates of a point. -/
theorem cylinderSumIso_inr (M M' : ClosedOrientedManifold m) (c : (cylinder M').carrier) :
    cylinderSumIso M M' (Sum.inr c) = (cylinderDiffeomorph (M.sum M')).symm
      ((cylinderDiffeomorph M' c).1, Sum.inr (cylinderDiffeomorph M' c).2) := rfl

section SumGlue

variable (S : BordismB M N) (S' : BordismB M' N') (T : BordismB N P) (T' : BordismB N' P')

/-- The gluing of two disjoint unions is isomorphic to the disjoint union of the two gluings by
an isomorphism which respects the four pieces. -/
theorem exists_sumGlueDiffeo :
    ∃ p : CollarDiffeo (glue (S.sum S') (T.sum T')) ((glue S T).sum (glue S' T')),
      (∀ w, p (glueL (S.sum S') (T.sum T') w) = Sum.map (glueL S T) (glueL S' T') w) ∧
      ∀ w, p (glueR (S.sum S') (T.sum T') w) = Sum.map (glueR S T) (glueR S' T') w :=
  (isGluing_glueL_glueR (S.sum S') (T.sum T')).exists_collarDiffeo
    ((isGluing_glueL_glueR S T).sum (isGluing_glueL_glueR S' T')) (CollarDiffeo.refl _)
    (CollarDiffeo.refl _)

/-- The isomorphism from the gluing of two disjoint unions onto the disjoint union of the two
gluings which respects the four pieces. -/
def sumGlueDiffeo : CollarDiffeo (glue (S.sum S') (T.sum T')) ((glue S T).sum (glue S' T')) :=
  Classical.choose (exists_sumGlueDiffeo S S' T T')

@[simp]
theorem sumGlueDiffeo_glueL (w : (S.sum S').carrier) :
    sumGlueDiffeo S S' T T' (glueL (S.sum S') (T.sum T') w) =
      Sum.map (glueL S T) (glueL S' T') w :=
  (Classical.choose_spec (exists_sumGlueDiffeo S S' T T')).1 w

@[simp]
theorem sumGlueDiffeo_glueR (w : (T.sum T').carrier) :
    sumGlueDiffeo S S' T T' (glueR (S.sum S') (T.sum T') w) =
      Sum.map (glueR S T) (glueR S' T') w :=
  (Classical.choose_spec (exists_sumGlueDiffeo S S' T T')).2 w

/-- On the first summand of the first piece. -/
theorem sumGlueDiffeo_glueL_inl (w : S.carrier) :
    sumGlueDiffeo S S' T T' (glueL (S.sum S') (T.sum T') (Sum.inl w)) =
      Sum.inl (glueL S T w) :=
  sumGlueDiffeo_glueL S S' T T' (Sum.inl w)

/-- On the second summand of the first piece. -/
theorem sumGlueDiffeo_glueL_inr (w : S'.carrier) :
    sumGlueDiffeo S S' T T' (glueL (S.sum S') (T.sum T') (Sum.inr w)) =
      Sum.inr (glueL S' T' w) :=
  sumGlueDiffeo_glueL S S' T T' (Sum.inr w)

/-- On the first summand of the second piece. -/
theorem sumGlueDiffeo_glueR_inl (w : T.carrier) :
    sumGlueDiffeo S S' T T' (glueR (S.sum S') (T.sum T') (Sum.inl w)) =
      Sum.inl (glueR S T w) :=
  sumGlueDiffeo_glueR S S' T T' (Sum.inl w)

/-- On the second summand of the second piece. -/
theorem sumGlueDiffeo_glueR_inr (w : T'.carrier) :
    sumGlueDiffeo S S' T T' (glueR (S.sum S') (T.sum T') (Sum.inr w)) =
      Sum.inr (glueR S' T' w) :=
  sumGlueDiffeo_glueR S S' T T' (Sum.inr w)

end SumGlue

namespace TwoBordism

variable {S T U : BordismB M N} {S' T' U' : BordismB M' N'}

/-- The disjoint union respects the equivalence of bordisms between bordisms. -/
theorem Equiv.sum {W V : TwoBordism S T} {W' V' : TwoBordism S' T'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  obtain ⟨ψ', hψ', ε', hε', hs', ht', hi', ho'⟩ := h'
  refine ⟨Diffeomorph.sumCongr ψ ψ', Manifold.Orientation.Preserves.sumMap hψ hψ', min ε ε',
    lt_min hε hε', ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hs (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hs' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (ht (t, p) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (ht' (t, p) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Diffeomorph.sumCongr ψ ψ' (Manifold.sumCollar W.inCollar W'.inCollar
      (p.1, cylinderSumDiffeomorph M M' p.2)) =
        Manifold.sumCollar V.inCollar V'.inCollar (p.1, cylinderSumDiffeomorph M M' p.2)
    rcases cylinderSumDiffeomorph M M' p.2 with c | c
    · exact congrArg Sum.inl (hi (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hi' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))
  · intro p hp
    show Diffeomorph.sumCongr ψ ψ' (Manifold.sumCollar W.outCollar W'.outCollar
      (p.1, cylinderSumDiffeomorph N N' p.2)) =
        Manifold.sumCollar V.outCollar V'.outCollar (p.1, cylinderSumDiffeomorph N N' p.2)
    rcases cylinderSumDiffeomorph N N' p.2 with c | c
    · exact congrArg Sum.inl (ho (p.1, c) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (ho' (p.1, c) (lt_of_lt_of_le hp (min_le_right _ _)))

namespace Class

/-- The disjoint union of two classes of bordisms between bordisms: the class of the disjoint
union of any two representatives. -/
def sum (f : Class S T) (g : Class S' T') : Class (S.sum S') (T.sum T') :=
  Quotient.liftOn₂ f g (fun W W' => Class.mk (W.sum W'))
    fun _ _ _ _ h h' => Class.mk_eq_mk_iff.2 (TwoBordism.Equiv.sum h h')

/-- The disjoint union of the classes of two bordisms is the class of their disjoint union. -/
theorem sum_mk (W : TwoBordism S T) (W' : TwoBordism S' T') :
    sum (Class.mk W) (Class.mk W') = Class.mk (W.sum W') := rfl

/-- The disjoint union interchanges with the vertical composition of classes. -/
theorem sum_vcomp (f : Class S T) (g : Class T U) (f' : Class S' T') (g' : Class T' U') :
    sum (vcomp f g) (vcomp f' g') = vcomp (sum f f') (sum g g') := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  obtain ⟨W₁', rfl⟩ := exists_rep f'
  obtain ⟨W₂', rfl⟩ := exists_rep g'
  obtain ⟨X, j₁, j₂, X', j₁', j₂', h, h', hh⟩ := exists_isVerticalGluing_sum W₁ W₂ W₁' W₂'
  rw [← IsVComp.eq_vcomp ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, h⟩,
    ← IsVComp.eq_vcomp ⟨W₁', W₂', X', j₁', j₂', rfl, rfl, rfl, h'⟩, sum_mk, sum_mk, sum_mk]
  exact IsVComp.eq_vcomp ⟨_, _, _, _, _, rfl, rfl, rfl, hh⟩

variable {S₂ T₂ : BordismB N P} {S₂' T₂' : BordismB N' P'} {A B : BordismB M P}
  {A' B' : BordismB M' P'} {a₁ : S.carrier → A.carrier} {a₂ : S₂.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T₂.carrier → B.carrier} {a₁' : S'.carrier → A'.carrier}
  {a₂' : S₂'.carrier → A'.carrier} {b₁' : T'.carrier → B'.carrier} {b₂' : T₂'.carrier → B'.carrier}

/-- The disjoint union interchanges with the horizontal composition of classes. -/
theorem hcomp_sum (hA : IsGluing S S₂ A a₁ a₂) (hB : IsGluing T T₂ B b₁ b₂)
    (hA' : IsGluing S' S₂' A' a₁' a₂') (hB' : IsGluing T' T₂' B' b₁' b₂') (f : Class S T)
    (g : Class S₂ T₂) (f' : Class S' T') (g' : Class S₂' T₂') :
    hcomp (hA.sum hA') (hB.sum hB') (sum f f') (sum g g') =
      sum (hcomp hA hB f g) (hcomp hA' hB' f' g') := by
  obtain ⟨W, W₂, X, j, j₂, rfl, rfl, hX, h⟩ := isHComp_hcomp hA hB f g
  obtain ⟨V, V₂, Y, i, i₂, rfl, rfl, hY, h'⟩ := isHComp_hcomp hA' hB' f' g'
  rw [← hX, ← hY, sum_mk, sum_mk, sum_mk]
  exact (IsHComp.eq_hcomp ⟨_, _, _, _, _, rfl, rfl, rfl, h.sum h'⟩ _ _).symm

/-- The cylinder over a disjoint union of bordisms is equivalent to the disjoint union of the
cylinders. -/
theorem cylinder_sum_equiv_cylinder (S : BordismB M N) (S' : BordismB M' N') :
    ((TwoBordism.cylinder S).sum (TwoBordism.cylinder S')).Equiv
      (TwoBordism.cylinder (S.sum S')) := by
  refine ⟨(Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1) S.carrier S'.carrier
    (Set.Icc (0 : ℝ) 1) ∞).symm,
    (preserves_prodSumDistrib S.orientation S'.orientation).of_inverse
      (Diffeomorph.apply_symm_apply _) ((Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1)
        S.carrier S'.carrier (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
      ((Diffeomorph.prodSumDistrib (𝓡∂ (m + 1)) (𝓡∂ 1)
        S.carrier S'.carrier (Icc (0 : ℝ) 1) ∞).symm.mdifferentiable (by simp)),
    1, one_pos, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, p | p⟩ _ <;> rfl
  · rintro ⟨t, p | p⟩ _ <;> rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ := (cylinderDiffeomorph (M.sum M')).symm.surjective c <;> rfl
  · rintro ⟨t, c⟩ _
    obtain ⟨⟨u, x | x⟩, rfl⟩ := (cylinderDiffeomorph (N.sum N')).symm.surjective c <;> rfl

/-- The disjoint union of two identity classes is the identity class. -/
theorem sum_id_id (S : BordismB M N) (S' : BordismB M' N') :
    sum (Class.id S) (Class.id S') = Class.id (S.sum S') :=
  Class.mk_eq_mk_iff.2 (cylinder_sum_equiv_cylinder S S')

/-- The disjoint union of the classes of two mapping cylinders is the class of the mapping
cylinder of the disjoint union of the isomorphisms. -/
theorem sum_ofDiffeo (p : CollarDiffeo S T) (p' : CollarDiffeo S' T') :
    sum (ofDiffeo p) (ofDiffeo p') = ofDiffeo (p.sum p') := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := cylinder_sum_equiv_cylinder S S'
  refine Class.mk_eq_mk_iff.2 ⟨ψ, hψ, ε, hε, hs, ?_, hi, ho⟩
  rintro ⟨t, q | q⟩ hq
  · exact ht (t, Sum.inl (p.toDiffeomorph.symm q)) hq
  · exact ht (t, Sum.inr (p'.toDiffeomorph.symm q)) hq

end Class

end TwoBordism

end BordismB

end
