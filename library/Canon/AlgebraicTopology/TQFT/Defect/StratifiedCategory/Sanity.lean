/-
Tests for the category of stratified bordisms.
-/
import Canon.AlgebraicTopology.TQFT.Defect.StratifiedCategory
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels.Sanity
import Canon.Geometry.Manifold.Stratified.Oriented.Gluing.Sanity
import Canon.Lemmas.OrientedStratified.PartStrata

/-!
# The category of stratified bordisms

Composition glues, cylinders are identities, the exchange of two points is an involution
different from the identity, disjoint union is the tensor product and the braiding exchanges the
summands without being trivial. Equal classes have strata in the same dimensions and points of the
same signs: a circle with a signed point is an endomorphism of the empty manifold that is neither
the identity nor that of the opposite sign. Ordinary bordisms, without strata of lower dimension,
form a subcategory closed under disjoint union and braiding, and it is not full.
-/

noncomputable section

namespace OrientedStratified.CategorySanity

open Set Filter Topology CategoryTheory MonoidalCategory

variable {n : ℕ}

/-- A bordism as a morphism. -/
def arrow {M N : Closed.{0} n} (W : Bord M N) : M ⟶ N := Bord.Class.mk W

theorem id_is_cylinder (M : Closed.{0} n) : 𝟙 M = Bord.Class.mk (Bord.cylinder M) := rfl

theorem comp_is_gluing {M N P : Closed.{0} n} (W : Bord M N) (W' : Bord N P) :
    arrow W ≫ arrow W' = arrow (W.comp W') := rfl

theorem twisted_ne_id :
    arrow Sanity.twistedCylinder ≠ 𝟙 Sanity.twoPoints :=
  fun h => Sanity.not_equiv_twisted (Bord.Class.mk_eq_mk.1 h.symm)

theorem twisted_comp_twisted :
    arrow Sanity.twistedCylinder ≫ arrow Sanity.twistedCylinder = 𝟙 Sanity.twoPoints :=
  Bord.Class.sound GluingSanity.twisted_comp_twisted

theorem isomorphic_manifolds {M N : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier)
    (he : Closed.IsIso e) : Nonempty (M ≅ N) :=
  ⟨homeoIso e he⟩

theorem tensor_is_disjoint_union (M N : Closed.{0} n) :
    (M ⊗ N).carrier = (M.carrier ⊕ N.carrier) ∧ (M ⊗ N) = M.sum N := ⟨rfl, rfl⟩

theorem tensor_of_classes {M N M' N' : Closed.{0} n} (W : Bord M N) (W' : Bord M' N') :
    arrow W ⊗ₘ arrow W' = (arrow (W.sum W') : M ⊗ M' ⟶ N ⊗ N') := rfl

theorem unit_is_empty : IsEmpty (𝟙_ (Closed.{0} n)).carrier := inferInstanceAs (IsEmpty PEmpty)

/-- An automorphism whose cylinder is an identity moves no point of a manifold with totally
disconnected underlying space. -/
theorem eq_of_homeoHom_eq_id {M : Closed.{0} n} [TotallyDisconnectedSpace M.carrier]
    {e : M.carrier ≃ₜ M.carrier} {he : Closed.IsIso e} (h : homeoHom e he = 𝟙 M)
    (y : M.carrier) : e y = y := by
  obtain ⟨f, -, δ, hδ, hin, hout⟩ := Bord.Class.mk_eq_mk.1 h
  let k : M.carrier × unitInterval ≃ₜ M.carrier × unitInterval := f
  have h0 := hin (y, halfLineZero) hδ
  have h1 := hout (e y, halfLineZero) hδ
  change k (Cylinder.collarMap M.toMfd false (y, Cylinder.zeroLine)) =
    Cylinder.collarMap M.toMfd false (y, Cylinder.zeroLine) at h0
  change k (Cylinder.collarMap M.toMfd true (e.symm (e y), Cylinder.zeroLine)) =
    Cylinder.collarMap M.toMfd true (e y, Cylinder.zeroLine) at h1
  rw [Cylinder.collarMap_zero] at h0
  rw [e.symm_apply_apply, Cylinder.collarMap_zero, Cylinder.collarMap_zero] at h1
  have hc : Continuous fun s : unitInterval => (k (y, s)).1 :=
    continuous_fst.comp (k.continuous.comp (Continuous.prodMk_right _))
  have := (isPreconnected_range hc).subsingleton (x := (k (y, 0)).1) ⟨0, rfl⟩
    (y := (k (y, 1)).1) ⟨1, rfl⟩
  simp only [cond_false, cond_true] at h0 h1
  rw [h0, h1] at this
  exact this.symm

theorem braiding_nontrivial :
    (β_ Sanity.twoPoints Sanity.twoPoints).hom ≠ 𝟙 _ := by
  intro h
  have : TotallyDisconnectedSpace (Sanity.twoPoints.sum Sanity.twoPoints).carrier :=
    inferInstanceAs (TotallyDisconnectedSpace (Bool ⊕ Bool))
  exact absurd (eq_of_homeoHom_eq_id h (Sum.inl true)) (fun h' => Sum.inr_ne_inl h')

/-- Equal classes have strata in the same dimensions. -/
theorem stratum_nonempty_iff_of_eq {M N : Closed.{0} n} {W W' : Bord M N}
    (h : arrow W = arrow W') (j : ℕ) :
    (W.strat.stratum j).Nonempty ↔ (W'.strat.stratum j).Nonempty := by
  obtain ⟨f, hf, -⟩ := Bord.Class.mk_eq_mk.1 h
  exact ⟨fun ⟨x, hx⟩ => ⟨f x, (Stratification.mem_stratum_iff (hf x).1.self_of_nhds j).2 hx⟩,
    fun ⟨y, hy⟩ => ⟨f.symm y, (Stratification.mem_stratum_iff (hf (f.symm y)).1.self_of_nhds j).1
      ((f.apply_symm_apply y).symm ▸ hy)⟩⟩

/-- The signed point of the marked circle is a 0-stratum of its bordism from nothing to
nothing. -/
theorem markedCircle_stratum_zero (ε : ℤˣ) :
    ((Sanity.closedBord (Sanity.markedClosed ε)).strat.stratum 0).Nonempty :=
  ⟨Circle.point 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- The marked circle is not the empty cylinder. -/
theorem markedCircle_ne_id (ε : ℤˣ) :
    arrow (Sanity.closedBord (Sanity.markedClosed ε)) ≠ 𝟙 (Closed.empty.{0} 0) := fun h => by
  obtain ⟨x, -⟩ := (stratum_nonempty_iff_of_eq h 0).1 (markedCircle_stratum_zero ε)
  exact PEmpty.elim x.1

/-- Bord is not full: a marked circle is the class of no bordism without 0-strata, in particular
not that of the circle with one stratum. -/
theorem markedCircle_ne_unstratified (ε : ℤˣ) :
    (∀ W : Bord (Closed.empty.{0} 0) (Closed.empty.{0} 0), W.strat.stratum 0 = ∅ →
        arrow (Sanity.closedBord (Sanity.markedClosed ε)) ≠ arrow W) ∧
      arrow (Sanity.closedBord (Sanity.markedClosed ε)) ≠
        arrow (Sanity.closedBord Sanity.circle) := by
  refine ⟨fun W hW h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := (stratum_nonempty_iff_of_eq h 0).1 (markedCircle_stratum_zero ε)
    exact (hW ▸ hx : x ∈ (∅ : Set W.carrier))
  · obtain ⟨x, hx⟩ := (stratum_nonempty_iff_of_eq h 0).1 (markedCircle_stratum_zero ε)
    exact hx.1

/-- Equal classes have points of the same signs. -/
theorem exists_sign_of_eq {M N : Closed.{0} n} {W W' : Bord M N} (h : arrow W = arrow W')
    {e : OpenPartialHomeomorph (W.strat.stratum 0) _} (he : e ∈ (W.strat.strataAtlas 0).charts)
    {x : W.strat.stratum 0} (hx : x ∈ e.source) :
    ∃ e' ∈ (W'.strat.strataAtlas 0).charts, ∃ x' ∈ e'.source, (e' x').1 = (e x).1 := by
  obtain ⟨f, hf, -⟩ := Bord.Class.mk_eq_mk.1 h
  obtain ⟨φ, -, hφ⟩ := (hf x.1).2 0 x.2
  obtain ⟨e', he', hxe, hev⟩ := Sanity.exists_chart_at_image hφ he hx
  exact ⟨e', he', φ x, hxe, congrArg Prod.fst hev.self_of_nhds⟩

/-- Circles with a positive and with a negative point are different endomorphisms of the empty
manifold: the orientations of the strata count. -/
theorem markedCircle_ne_neg :
    arrow (Sanity.closedBord (Sanity.markedClosed 1)) ≠
      arrow (Sanity.closedBord (Sanity.markedClosed (-1))) :=
  fun h => Sanity.not_equiv_markedClosed_neg (Bord.Class.mk_eq_mk.1 h)

/-- A morphism of ordinary bordisms: it has a representative without strata of lower dimension. -/
def IsPlain {M N : Closed.{0} n} (f : M ⟶ N) : Prop :=
  ∃ W : Bord M N, arrow W = f ∧ ∀ j ≤ n, W.strat.stratum j = ∅

/-- Ordinary bordisms form a subcategory closed under disjoint union, whose objects are the closed
manifolds without strata of lower dimension. -/
theorem isPlain_subcategory {M N P M' N' : Closed.{0} n} {f : M ⟶ N} {g : N ⟶ P} {f' : M' ⟶ N'}
    (hf : IsPlain f) (hg : IsPlain g) (hf' : IsPlain f') :
    IsPlain (f ≫ g) ∧ IsPlain (f ⊗ₘ f' : M ⊗ M' ⟶ N ⊗ N') := by
  obtain ⟨W, rfl, hW⟩ := hf
  obtain ⟨V, rfl, hV⟩ := hg
  obtain ⟨W', rfl, hW'⟩ := hf'
  refine ⟨⟨W.comp V, rfl, fun j hj => eq_empty_of_forall_notMem fun x hx => ?_⟩,
    ⟨W.sum W', rfl, fun j hj => eq_empty_of_forall_notMem ?_⟩⟩
  · rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (hW j hj).le ((Bord.inl_mem_stratum_comp_iff W V p j).1 hx)
    · exact (hV j hj).le ((Bord.inr_mem_stratum_comp_iff W V p j).1 hx)
  · rintro (p | p) hx
    · exact (hW j hj).le ((Bord.inl_mem_stratum_sum_iff W W' p j).1 hx)
    · exact (hW' j hj).le ((Bord.inr_mem_stratum_sum_iff W W' p j).1 hx)

/-- The identity of a closed manifold is an ordinary bordism exactly when the manifold has no
strata of lower dimension. -/
theorem isPlain_id_iff (M : Closed.{0} n) : IsPlain (𝟙 M) ↔ ∀ j < n, M.strat.stratum j = ∅ := by
  constructor
  · rintro ⟨W, hW, h⟩ j hj
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨y, hy⟩ := (stratum_nonempty_iff_of_eq hW (j + 1)).2
      ⟨(x, 0), (Cylinder.mem_stratum_iff M.toMfd (j + 1) (x, 0)).2 ⟨j, rfl, hx⟩⟩
    exact (h (j + 1) hj).le hy
  · refine fun h => ⟨Bord.cylinder M, rfl, fun j hj => eq_empty_of_forall_notMem fun x hx => ?_⟩
    obtain ⟨i, rfl, hi⟩ := (Cylinder.mem_stratum_iff M.toMfd j x).1 hx
    exact (h i hj).le hi

/-- The subcategory of ordinary bordisms is not full: the empty manifold is an object of it, and
the circle with a point is no morphism of it. -/
theorem exists_not_isPlain (ε : ℤˣ) :
    IsPlain (𝟙 (Closed.empty.{0} 0)) ∧ IsPlain (arrow (Sanity.closedBord Sanity.circle)) ∧
      ¬ IsPlain (arrow (Sanity.closedBord (Sanity.markedClosed ε))) := by
  refine ⟨(isPlain_id_iff _).2 fun j hj => absurd hj (Nat.not_lt_zero j), ⟨_, rfl, fun j hj => ?_⟩,
    fun ⟨W, hW, h⟩ => (markedCircle_ne_unstratified ε).1 W (h 0 le_rfl) hW.symm⟩
  obtain rfl := Nat.le_zero.1 hj
  exact eq_empty_of_forall_notMem fun x hx => hx.1

/-- The braiding of two ordinary closed manifolds is an ordinary bordism. -/
theorem isPlain_braiding {M N : Closed.{0} n} (hM : ∀ j < n, M.strat.stratum j = ∅)
    (hN : ∀ j < n, N.strat.stratum j = ∅) : IsPlain (β_ M N).hom := by
  refine ⟨Bord.ofHomeo (commHomeo M N) (Closed.isIso_sumComm M N), rfl,
    fun j hj => eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨i, rfl, hi⟩ := (Cylinder.mem_stratum_iff (M.sum N).toMfd j x).1 hx
  rcases hx1 : x.1 with y | y <;> rw [hx1] at hi
  · exact (hM i hj).le ((Stratification.mem_stratum_iff
      (Stratification.isOrientedIsoAt_inl (S' := N.strat) y).2.1.self_of_nhds i).1 hi)
  · exact (hN i hj).le ((Stratification.mem_stratum_iff
      (Stratification.isOrientedIsoAt_inr (S := M.strat) y).2.1.self_of_nhds i).1 hi)

/-- For a discrete object the braiding with itself is trivial only when it has no point. -/
theorem isEmpty_of_braiding_eq_id {M : Closed.{0} n} [TotallyDisconnectedSpace M.carrier]
    (h : (β_ M M).hom = 𝟙 (M ⊗ M)) : IsEmpty M.carrier :=
  ⟨fun x =>
    have : TotallyDisconnectedSpace (M.sum M).carrier :=
      inferInstanceAs (TotallyDisconnectedSpace (M.carrier ⊕ M.carrier))
    absurd (eq_of_homeoHom_eq_id h (Sum.inl x)) (fun h' => Sum.inr_ne_inl h')⟩

theorem braiding_involutive (M N : Closed.{0} n) : (β_ M N).hom ≫ (β_ N M).hom = 𝟙 _ :=
  SymmetricCategory.symmetry M N

theorem braiding_natural {M N : Closed.{0} n} (f : M ⟶ N) (P : Closed.{0} n) :
    f ▷ P ≫ (β_ N P).hom = (β_ M P).hom ≫ P ◁ f :=
  BraidedCategory.braiding_naturality_left f P

/-- In dimension two the sphere with a signed point is an endomorphism of the empty manifold that
is not the identity, and its union with itself is not the identity either. -/
theorem exists_sphere_morphism :
    ∃ W : Bord (Closed.empty.{0} 1) (Closed.empty.{0} 1), (W.strat.stratum 0).Nonempty ∧
      arrow W ≠ 𝟙 (Closed.empty.{0} 1) ∧
      arrow W ⊗ₘ arrow W ≠ 𝟙 ((Closed.empty.{0} 1).sum (Closed.empty.{0} 1)) := by
  obtain ⟨M, hne, -⟩ := Sanity.exists_sphere_object 1
  refine ⟨Sanity.closedBord (n := 1) M, hne, fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, -⟩ := (stratum_nonempty_iff_of_eq h 0).1 hne
    exact PEmpty.elim x.1
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, -⟩ := (stratum_nonempty_iff_of_eq h 0).1 ⟨Sum.inl x,
      (Stratification.mem_stratum_iff
        (Stratification.isOrientedIsoAt_inl (S := (Sanity.closedBord (n := 1) M).strat)
          (S' := (Sanity.closedBord (n := 1) M).strat) x).2.1.self_of_nhds 0).2 hx⟩
    rcases y.1 with a | a <;> exact PEmpty.elim a

end OrientedStratified.CategorySanity

end
