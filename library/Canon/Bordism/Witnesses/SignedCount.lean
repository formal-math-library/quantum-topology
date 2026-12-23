/-
Closed oriented manifolds of dimension zero with the same signed count are bordant.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Glue
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Bordism classes of points are counted with signs

A closed oriented manifold of dimension zero is a finite set of points with signs.  Two such
manifolds are bordant as soon as they have the same signed count, and every integer is a signed
count: together with the invariance of the signed count under bordism this identifies the
oriented bordism group of dimension zero with the integers.

## Main definitions

* `BordismB.positivePoints k`: the manifold made of `k` positive points.
* `BordismB.diffeomorphOfEquiv e`: a bijection between closed manifolds of dimension zero, as a
  diffeomorphism.

## Main statements

* `BordismB.nonempty_bordism_of_equiv`: a bijection which keeps the signs of the points gives a
  bordism.
* `BordismB.nonempty_bordism_of_bordism_reverse_sum`: an end of a bordism to the empty manifold
  can be bent back to the outgoing side.
* `BordismB.nonempty_bordism_of_signedCount_eq`: manifolds of dimension zero with the same signed
  count are bordant.
* `BordismB.exists_signedCount_eq`: every integer is a signed count.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The closed oriented manifold of dimension zero made of `k` positive points: the finite set
`Fin k` with its discrete topology, every point with the standard orientation of `ℝ⁰`. -/
def positivePoints (k : ℕ) : ClosedOrientedManifold 0 :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin k) := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 0) ∞ (Fin k) := IsManifold.of_discreteTopology _
  { carrier := Fin k
    orientation :=
      { toFun := fun _ => (Manifold.Orientation.euclidean 0).toFun 0
        locally_const := fun _ => Filter.Eventually.of_forall fun _ =>
          ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), fun _ =>
            Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
            DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
              (M := EuclideanSpace ℝ (Fin 0))
              (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) _⟩ } }

/-- Every point of the manifold of `k` positive points has sign `1`. -/
theorem pointSign_positivePoints (k : ℕ) (x : (positivePoints k).carrier) :
    pointSign (positivePoints k) x = 1 :=
  if_pos rfl

/-- The signed count of the manifold of `k` positive points is `k`. -/
theorem signedCount_positivePoints (k : ℕ) : signedCount (positivePoints k) = k := by
  unfold signedCount
  rw [finsum_congr (pointSign_positivePoints k)]
  show ∑ᶠ _ : Fin k, (1 : ℤ) = k
  rw [finsum_eq_sum_of_fintype]
  simp

/-- Every integer is the signed count of a closed oriented manifold of dimension zero. -/
theorem exists_signedCount_eq (n : ℤ) : ∃ M : ClosedOrientedManifold 0, signedCount M = n := by
  rcases le_total 0 n with h | h
  · exact ⟨positivePoints n.toNat, by rw [signedCount_positivePoints, Int.toNat_of_nonneg h]⟩
  · refine ⟨(positivePoints (-n).toNat).reverse, ?_⟩
    refine (signedCount_neg (positivePoints (-n).toNat)).trans ?_
    rw [signedCount_positivePoints, Int.toNat_of_nonneg (neg_nonneg.mpr h), neg_neg]

/-- In dimension zero a map which carries a point to a point of the same sign preserves
orientation at this point. -/
theorem preservesAt_of_pointSign_eq {M N : ClosedOrientedManifold 0} {f : M.carrier → N.carrier}
    {x : M.carrier} (h : pointSign N (f x) = pointSign M x) :
    M.orientation.PreservesAt N.orientation f x := by
  classical
  have key : ∀ a b e : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))),
      (if a = e then (1 : ℤ) else -1) = (if b = e then 1 else -1) → a = b := by
    intro a b e hab
    by_cases h1 : a = e
    · by_cases h2 : b = e
      · exact h1.trans h2.symm
      · rw [if_pos h1, if_neg h2] at hab
        norm_num at hab
    · by_cases h2 : b = e
      · rw [if_neg h1, if_pos h2] at hab
        norm_num at hab
      · exact ((_root_.Orientation.eq_or_eq_neg a e (Fintype.card_fin _)).resolve_left h1).trans
          ((_root_.Orientation.eq_or_eq_neg b e (Fintype.card_fin _)).resolve_left h2).symm
  have h' : (N.orientation.toFun (f x) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) = M.orientation.toFun x :=
    key _ _ _ h
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), fun _ =>
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, ?_⟩
  refine ((_root_.Orientation.reindex_finCongr_rfl _ _).trans ?_).trans h'.symm
  exact _root_.Orientation.map_eq_self_of_subsingleton (V := EuclideanSpace ℝ (Fin 0)) _
    (M.orientation.toFun x)

/-- A bijection between two closed manifolds of dimension zero, as a diffeomorphism: the
manifolds are discrete, so every map between them is smooth. -/
def diffeomorphOfEquiv {M N : ClosedOrientedManifold 0} (e : M.carrier ≃ N.carrier) :
    M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ N.carrier :=
  haveI := Manifold.discreteTopology_of_chartedSpace_euclidean_zero M.carrier
  haveI := Manifold.discreteTopology_of_chartedSpace_euclidean_zero N.carrier
  { toEquiv := e
    contMDiff_toFun := contMDiff_of_discreteTopology
    contMDiff_invFun := contMDiff_of_discreteTopology }

/-- Two closed oriented manifolds of dimension zero with a bijection between them which keeps
the sign of every point are bordant, by the bordism attached to the bijection. -/
theorem nonempty_bordism_of_equiv {M N : ClosedOrientedManifold 0} (e : M.carrier ≃ N.carrier)
    (h : ∀ x, pointSign N (e x) = pointSign M x) : Nonempty (BordismB M N) :=
  ⟨ofDiffeo (diffeomorphOfEquiv e) fun x => preservesAt_of_pointSign_eq (h x)⟩

/-- The signed count of a closed oriented manifold of dimension zero is the number of its
positive points minus the number of its other points. -/
theorem signedCount_eq_natCard_sub_natCard (Z : ClosedOrientedManifold 0) :
    signedCount Z = (Nat.card {x : Z.carrier // pointSign Z x = 1} : ℤ) -
      Nat.card {x : Z.carrier // ¬ pointSign Z x = 1} := by
  classical
  have : Finite Z.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have := Fintype.ofFinite Z.carrier
  have h : ∀ x : Z.carrier, pointSign Z x = if pointSign Z x = 1 then 1 else -1 := fun x => by
    rcases pointSign_eq_one_or Z x with h | h <;> simp [h]
  unfold signedCount
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  simp
  ring

/-- A closed oriented manifold of dimension zero with signed count zero bounds: it is bordant to
the empty manifold.  Its positive points are matched with its negative points, and the bordism
is made of one segment for each matched pair. -/
theorem nonempty_bordism_empty_of_signedCount_eq_zero {Z : ClosedOrientedManifold 0}
    (h : signedCount Z = 0) : Nonempty (BordismB Z (ClosedOrientedManifold.empty 0)) := by
  classical
  have hfin : Finite Z.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.card {x : Z.carrier // pointSign Z x = 1} = k := ⟨_, rfl⟩
  have hk' : Nat.card {x : Z.carrier // ¬ pointSign Z x = 1} = k := by
    have h1 := signedCount_eq_natCard_sub_natCard Z
    rw [h, hk] at h1
    omega
  let ep : {x : Z.carrier // pointSign Z x = 1} ≃ Fin k := (Finite.equivFin _).trans (finCongr hk)
  let en : {x : Z.carrier // ¬ pointSign Z x = 1} ≃ Fin k :=
    (Finite.equivFin _).trans (finCongr hk')
  let E : Z.carrier ≃ Fin k ⊕ Fin k :=
    (Equiv.sumCompl fun x : Z.carrier => pointSign Z x = 1).symm.trans
      ((Equiv.sumCongr ep en).trans (Equiv.sumComm _ _))
  have hp : ∀ (x : Z.carrier) (hx : pointSign Z x = 1), E x = Sum.inr (ep ⟨x, hx⟩) :=
    fun x hx => by
      show ((Equiv.sumCongr ep en).trans (Equiv.sumComm _ _))
        ((Equiv.sumCompl fun x : Z.carrier => pointSign Z x = 1).symm x) = _
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x : Z.carrier => pointSign Z x = 1) hx]
      rfl
  have hn : ∀ (x : Z.carrier) (hx : ¬ pointSign Z x = 1), E x = Sum.inl (en ⟨x, hx⟩) :=
    fun x hx => by
      show ((Equiv.sumCongr ep en).trans (Equiv.sumComm _ _))
        ((Equiv.sumCompl fun x : Z.carrier => pointSign Z x = 1).symm x) = _
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x : Z.carrier => pointSign Z x = 1) hx]
      rfl
  have hE : ∀ x : Z.carrier,
      pointSign ((positivePoints k).reverse.sum (positivePoints k)) (E x) = pointSign Z x := by
    intro x
    by_cases hx : pointSign Z x = 1
    · exact (congrArg (pointSign ((positivePoints k).reverse.sum (positivePoints k)))
        (hp x hx)).trans ((pointSign_positivePoints k (ep ⟨x, hx⟩)).trans hx.symm)
    · refine (congrArg (pointSign ((positivePoints k).reverse.sum (positivePoints k)))
        (hn x hx)).trans ?_
      rw [(pointSign_eq_one_or Z x).resolve_left hx]
      exact (pointSign_neg (positivePoints k) (en ⟨x, hx⟩)).trans
        (congrArg Neg.neg (pointSign_positivePoints k (en ⟨x, hx⟩)))
  obtain ⟨W⟩ := nonempty_bordism_of_equiv (M := Z)
    (N := (positivePoints k).reverse.sum (positivePoints k)) E hE
  exact ⟨glue W (bendOut (cylinder (positivePoints k)))⟩

/-- An incoming end of a bordism to the empty manifold can be bent back to the outgoing side: a
bordism from `N̄ ⊔ M` to the empty manifold gives a bordism from `M` to `N`. -/
theorem nonempty_bordism_of_bordism_reverse_sum {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB (N.reverse.sum M) (ClosedOrientedManifold.empty m)) : Nonempty (BordismB M N) :=
  ⟨glue (ofDiffeo (ClosedOrientedManifold.emptySum M).symm
      (ClosedOrientedManifold.preserves_emptySum M).diffeomorph_symm)
    (glue ((bendIn (cylinder N)).sum (cylinder M))
      (glue (ofDiffeo (ClosedOrientedManifold.sumAssoc N N.reverse M)
          (ClosedOrientedManifold.preserves_sumAssoc N N.reverse M))
        (glue ((cylinder N).sum W)
          (ofDiffeo (ClosedOrientedManifold.sumEmpty N)
            (ClosedOrientedManifold.preserves_sumEmpty N)))))⟩

/-- Two closed oriented manifolds of dimension zero with the same signed count are bordant. -/
theorem nonempty_bordism_of_signedCount_eq {M N : ClosedOrientedManifold 0}
    (h : signedCount M = signedCount N) : Nonempty (BordismB M N) := by
  have h0 : signedCount (N.reverse.sum M) = 0 := by
    refine (signedCount_sum N.reverse M).trans ?_
    rw [show signedCount N.reverse = -signedCount N from signedCount_neg N, h]
    exact neg_add_cancel _
  obtain ⟨W⟩ := nonempty_bordism_empty_of_signedCount_eq_zero h0
  exact nonempty_bordism_of_bordism_reverse_sum W

end BordismB
