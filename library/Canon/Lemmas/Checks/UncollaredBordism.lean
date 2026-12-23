/-
Bordisms with parametrised boundary and no collars, and the collared bordisms.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Manifold.OrientedCobordism

/-!
# Collared bordisms are the bordisms with parametrised boundary

Carqueville and Runkel define a bordism from `M` to `N` without collars: a compact oriented
manifold with two smooth maps `M → W ← N` which together identify `M̄ ⊔ N` with the boundary, as
oriented manifolds; two of them are equivalent when an orientation-preserving diffeomorphism
commutes with the two maps.  The bordisms `BordismB M N` carry collars, and their equivalence
respects the collars near the boundary.  Forgetting the collars is a bijection between the two
kinds of equivalence classes, in every dimension.

## Main definitions

* `Checks.UncollaredBordism M N`: a bordism without collars.
* `Checks.UncollaredBordism.Equivalent V V'`: the equivalence of two of them.
* `Checks.UncollaredBordism.ofBordism W`: the collared bordism `W` without its collars.

## Main results

* `Checks.isOrientedCobordism_ends`: the two ends of a collared bordism identify `M̄ ⊔ N` with the
  oriented boundary.
* `Checks.UncollaredBordism.exists_ofBordism_eq`: every bordism has collars.
* `Checks.UncollaredBordism.ofBordism_equivalent_iff`: the two equivalences agree.
* `Checks.UncollaredBordism.bijective_ofBordism`: the bijection of classes.
-/

open scoped Manifold ContDiff
open Module Set Manifold

noncomputable section

namespace Checks

variable {m : ℕ}

/-- In dimension zero a point of the outgoing end is positive as soon as an outward vector at its
image is. -/
theorem exists_orientation_eq_of_dim_zero {M N : BordismB.ClosedOrientedManifold 0}
    (W : BordismB M N) (y : N.carrier)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))))
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))))) ℝ
      (TangentSpace (𝓡∂ (0 + 1)) (W.outEnd y)))
    (hc : c.orientation = W.orientation.toFun (W.outEnd y))
    (hc0 : IsOutwardPointing (𝓡∂ (0 + 1)) (W.outEnd y) (c (Fin.cast h 0))) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) y),
      b.orientation = N.orientation.toFun y := by
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin 0))
  refine ⟨b, by_contra fun hne => ?_⟩
  have hb : b.orientation = N.reverse.orientation.toFun y := by
    have h1 : (N.orientation.toFun y : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) _) =
        -b.orientation := (b.orientation_ne_iff_eq_neg _).1 (Ne.symm hne)
    exact ((congrArg Neg.neg h1).trans (_root_.Orientation.neg_neg_eq _)).symm
  obtain ⟨C, hC, hC0, -⟩ := W.reverse.mate.exists_outward_basis y h b hb
  have hout : ∀ v : EuclideanSpace ℝ (Fin (0 + 1)),
      IsOutwardPointing (𝓡∂ (0 + 1)) (W.outEnd y) v → v 0 < 0 := fun v hv =>
    ((isOutwardPointing_iff_apply_zero_neg _ _).1 hv).2
  have hall : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1)))), i = Fin.cast h 0 := fun i =>
    Fin.ext (by have := i.2; simp only [finrank_euclideanSpace_fin] at this; simp; omega)
  have hcC := Basis.orientation_eq_of_forall_ne (V := EuclideanSpace ℝ (Fin (0 + 1))) c C
    (Fin.cast h 0) (fun i hi => absurd (hall i) hi)
    (EuclideanSpace.proj (0 : Fin (0 + 1))).toLinearMap (fun i hi => absurd (hall i) hi)
    (hout _ hc0) (hout _ hC0)
  exact Module.Ray.ne_neg_self _ ((hc.symm.trans hcC).trans hC)

/-- **The boundary of a collared bordism**, condition (2.15) of the source: the two ends of a
bordism from `M` to `N` identify `M̄ ⊔ N` with its oriented boundary. -/
theorem isOrientedCobordism_ends {M N : BordismB.ClosedOrientedManifold m} (W : BordismB M N) :
    IsOrientedCobordism M.orientation N.orientation W.orientation
      (Sum.elim W.inEnd W.outEnd) := by
  refine ⟨W.contMDiff_sumElim_ends, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 =
        finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1))) := by simp
    have hi : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
      rw [finrank_euclideanSpace_fin]
      infer_instance
    refine Manifold.Orientation.IsBoundary.of_forall_exists_basis
      (W.contMDiff_sumElim_ends.of_le (by simp)) W.isClosedEmbedding_sumElim_ends.isEmbedding
      W.range_sumElim_ends h (fun z b hb => ?_) (fun _ z c hc hc0 => ?_)
    · rcases z with x | y
      · obtain ⟨C, hC, hC0, -⟩ := W.mate.exists_outward_basis x h b hb
        exact ⟨C, hC, hC0, fun i => isEmptyElim i⟩
      · obtain ⟨C, hC, hC0, -⟩ := W.exists_outward_basis y h b hb
        exact ⟨C, hC, hC0, fun i => isEmptyElim i⟩
    · rcases z with x | y
      · exact exists_orientation_eq_of_dim_zero W.mate x h c hc hc0
      · exact exists_orientation_eq_of_dim_zero W y h c hc hc0
  · have : NeZero m := ⟨hm.ne'⟩
    exact W.isBoundary_sumElim_ends

variable (M N : BordismB.ClosedOrientedManifold m)

/-- A bordism from `M` to `N` without collars: a compact oriented manifold `W` with boundary and
two smooth maps `M → W` and `N → W` which together are an orientation-preserving diffeomorphism
of `M̄ ⊔ N` onto the boundary. -/
structure UncollaredBordism where
  /-- The set of points of the bordism. -/
  carrier : Type
  /-- The topology of the bordism. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The charts of the bordism. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (m + 1)) carrier]
  [isManifold : IsManifold (𝓡∂ (m + 1)) ∞ carrier]
  /-- The orientation of the bordism. -/
  orientation : Manifold.Orientation (𝓡∂ (m + 1)) carrier
  /-- The incoming end. -/
  inEnd : M.carrier → carrier
  /-- The outgoing end. -/
  outEnd : N.carrier → carrier
  isOrientedCobordism :
    IsOrientedCobordism M.orientation N.orientation orientation (Sum.elim inEnd outEnd)

namespace UncollaredBordism

variable {M N}

instance (V : UncollaredBordism M N) : TopologicalSpace V.carrier := V.topologicalSpace

instance (V : UncollaredBordism M N) : T2Space V.carrier := V.t2Space

instance (V : UncollaredBordism M N) : CompactSpace V.carrier := V.compactSpace

instance (V : UncollaredBordism M N) : ChartedSpace (EuclideanHalfSpace (m + 1)) V.carrier :=
  V.chartedSpace

instance (V : UncollaredBordism M N) : IsManifold (𝓡∂ (m + 1)) ∞ V.carrier := V.isManifold

/-- Two bordisms without collars are equivalent when an orientation-preserving diffeomorphism
commutes with the maps of the two ends, diagram (2.16) of the source. -/
def Equivalent (V V' : UncollaredBordism M N) : Prop :=
  ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier,
    V.orientation.Preserves V'.orientation ψ ∧
      (∀ x, ψ (V.inEnd x) = V'.inEnd x) ∧ ∀ y, ψ (V.outEnd y) = V'.outEnd y

/-- A collared bordism without its collars. -/
def ofBordism (W : BordismB M N) : UncollaredBordism M N where
  carrier := W.carrier
  orientation := W.orientation
  inEnd := W.inEnd
  outEnd := W.outEnd
  isOrientedCobordism := isOrientedCobordism_ends W

/-- Two collared bordisms are equivalent exactly when they are without their collars. -/
theorem ofBordism_equivalent_iff {W W' : BordismB M N} :
    (ofBordism W).Equivalent (ofBordism W') ↔ W.Equiv W' :=
  BordismB.equiv_iff_exists_boundary.symm

/-- A bordism with a collar of its two ends, as a collared bordism. -/
@[reducible] def withCollar (V : UncollaredBordism M N)
    {c : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Function.Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = Sum.elim V.inEnd V.outEnd x)
    (hrev : (BordismB.halfLine.prod ((-M.orientation).sum N.orientation)).Reverses
      V.orientation c) :
    BordismB M N where
  carrier := V.carrier
  orientation := V.orientation
  inCollar := c ∘ Prod.map id Sum.inl
  outCollar := c ∘ Prod.map id Sum.inr
  isLocalDiffeomorph_inCollar p :=
    (((isLocalDiffeomorphAt_inl p).comp ((𝓡∂ 1).prod (𝓡 m)) _
      ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
        ∞).symm.isLocalDiffeomorph _))).comp (𝓡∂ (m + 1)) V.carrier (hc _)
  injective_inCollar := hci.comp (Function.injective_id.prodMap Sum.inl_injective)
  preserves_inCollar := by
    have h1 : (BordismB.halfLine.prod (-M.orientation)).Reverses V.orientation
        (c ∘ Prod.map id Sum.inl) :=
      ((Orientation.preserves_prod_sum_iff BordismB.halfLine (-M.orientation) N.orientation
        (-V.orientation) c).1 hrev).1
    rw [Orientation.prod_neg] at h1
    exact Orientation.neg_reverses_iff.1 h1
  isLocalDiffeomorph_outCollar p :=
    (((isLocalDiffeomorphAt_inr p).comp ((𝓡∂ 1).prod (𝓡 m)) _
      ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
        ∞).symm.isLocalDiffeomorph _))).comp (𝓡∂ (m + 1)) V.carrier (hc _)
  injective_outCollar := hci.comp (Function.injective_id.prodMap Sum.inr_injective)
  reverses_outCollar :=
    ((Orientation.preserves_prod_sum_iff BordismB.halfLine (-M.orientation) N.orientation
      (-V.orientation) c).1 hrev).2
  disjoint_range := Set.disjoint_left.2 fun z ⟨p, hp⟩ ⟨q, hq⟩ =>
    Sum.inl_ne_inr (congrArg Prod.snd (hci (hp.trans hq.symm)))
  boundary_eq := by
    rw [← V.isOrientedCobordism.2.2.2.1]
    have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
      halfLine_ext (by
        show t.1 0 = _
        rw [ht]
        simp [halfLineCoord, halfLineMk])
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
    · rintro _ ⟨x | y, rfl⟩
      · exact Or.inl ⟨(halfLineMk 0, x), by simp [halfLineMk], hc0 _⟩
      · exact Or.inr ⟨(halfLineMk 0, y), by simp [halfLineMk], hc0 _⟩
    · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
      exact ⟨Sum.inl x, by rw [hz t ht]; exact (hc0 _).symm⟩
    · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
      exact ⟨Sum.inr y, by rw [hz t ht]; exact (hc0 _).symm⟩

/-- **Every bordism has collars**: it is a collared bordism without its collars. -/
theorem exists_ofBordism_eq (V : UncollaredBordism M N) : ∃ W : BordismB M N, ofBordism W = V := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ :=
    V.isOrientedCobordism.2.exists_collar_reverses V.isOrientedCobordism.1
  refine ⟨V.withCollar hc hci hc0 hrev, ?_⟩
  obtain ⟨X, o, i, j, h⟩ := V
  simp only [ofBordism, mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun x => hc0 (Sum.inl x), funext fun y => hc0 (Sum.inr y)⟩

/-- Equivalence of bordisms without collars is an equivalence relation. -/
theorem equivalence_equivalent :
    Equivalence (Equivalent : UncollaredBordism M N → UncollaredBordism M N → Prop) := by
  refine ⟨fun V => ?_, fun {V V'} h => ?_, fun {V V' V''} h h' => ?_⟩
  · obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
    exact ofBordism_equivalent_iff.2 (BordismB.Equiv.refl W)
  · obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
    obtain ⟨W', rfl⟩ := V'.exists_ofBordism_eq
    exact ofBordism_equivalent_iff.2 (ofBordism_equivalent_iff.1 h).symm
  · obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
    obtain ⟨W', rfl⟩ := V'.exists_ofBordism_eq
    obtain ⟨W'', rfl⟩ := V''.exists_ofBordism_eq
    exact ofBordism_equivalent_iff.2
      ((ofBordism_equivalent_iff.1 h).trans (ofBordism_equivalent_iff.1 h'))

/-- **Collared bordisms up to equivalence are the bordisms of the source up to equivalence**: to
forget the collars is a bijection of the classes. -/
theorem bijective_ofBordism : Function.Bijective
    (Quot.map ofBordism fun _ _ => ofBordism_equivalent_iff.2 :
      Quot (BordismB.Equiv (M := M) (N := N)) → Quot (Equivalent (M := M) (N := N))) := by
  constructor
  · rintro ⟨W⟩ ⟨W'⟩ h
    exact Quot.sound (ofBordism_equivalent_iff.1 ((equivalence_equivalent.quot_mk_eq_iff _ _).1 h))
  · rintro ⟨V⟩
    obtain ⟨W, rfl⟩ := V.exists_ofBordism_eq
    exact ⟨Quot.mk _ W, rfl⟩

end UncollaredBordism

end Checks
