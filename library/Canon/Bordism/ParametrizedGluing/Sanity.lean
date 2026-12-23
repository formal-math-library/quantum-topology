/-
Tests for disjoint unions, gluings and standard models of parametrised surfaces.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Bordism.ParametrizedSurface.Sanity
import Canon.Lemmas.Bordism.ParametrizedGluingUnique
import Canon.Lemmas.Bordism.ParametrizedSum
import Canon.Lemmas.Bordism.StereographicRotation
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferentiable
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.TorusPlug
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Unique
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twists

/-!
# Tests for the operations on parametrised surfaces

* Standard spheres: the sphere with `n` holes is one for `n` and for no other number; the torus
  is none; the two halves have the real line and infinity in common and cover the sphere, and the
  marked points lie in the lower one.  Any two with the same number of holes are homeomorphic, and
  up to isotopy the standard structures of one surface form a torsor over its mapping class group.
* Disjoint unions: every two surfaces have one, with the empty surface it is the surface itself;
  the Lagrangian subspace is read on the two
  parts, as on two tori; the sphere with two holes is not the disjoint union of two spheres with
  one hole.  Disjoint unions of morphisms are represented side by side and their integers add;
  two identities give the identity, and two composites give the composite.
* Gluing: two discs glue to the sphere without holes, the point `w` of one circle meeting the
  point `-conj w` of the other and no other point; a circle is not glued to itself and two
  circles fewer remain; a torus with a hole and a line of classes glues with a disc to the torus
  with that line and with no other.  The glued surface is unique, and homeomorphisms extend to it.
  Two circles of one sphere glue to a torus with a hole.  The class of the seam lies in the
  Lagrangian subspace.
* Twists: a turn of a round annulus away from the holes is a twist about its core; it moves
  points; the identity is no twist.  A twist about a line of the torus adds the class of one
  coordinate to that of the other, and its inverse is no twist.
-/

namespace BordismB.ParametrizedGluingSanity

open scoped Manifold Topology unitInterval
open AlgebraicTopology Metric Set ParametrizedSurface ParametrizedSurfaceSanity StereoSphere
open BordismPresentation.ModularFunctor (classesVanishingOn coordinateLine subsetIncl)

section Spheres

/-- The sphere with `n` holes is the standard one. -/
noncomputable def standard (n : ℕ) : StandardSphere (holes n) n where
  order := _root_.Equiv.refl (Fin n)
  model := StereoSphere.model
  preserves := preservesOrientationAt_model
  disc_eq _ _ _ := rfl

/-- There is a standard sphere with any number of holes. -/
theorem exists_standardSphere (n : ℕ) :
    ∃ S : ParametrizedSurface, Nonempty (StandardSphere S n) :=
  ⟨holes n, ⟨standard n⟩⟩

/-- It is standard for no other number of holes. -/
theorem isEmpty_standardSphere {n m : ℕ} (h : n ≠ m) : IsEmpty (StandardSphere (holes n) m) :=
  ⟨fun P => h (by simpa using (Nat.card_congr P.order).symm)⟩

/-- The torus is not a standard sphere. -/
theorem isEmpty_standardSphere_torus (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hv : v ≠ 0) (n : ℕ) :
    IsEmpty (StandardSphere (ParametrizedSurfaceSanity.ofClosed (extendedTorus v hv)) n) := by
  refine ⟨fun P => ?_⟩
  let e : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ Manifold.FlatTorus 2 :=
    StereoSphere.model.symm.trans P.model
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h0 := Subsingleton.elim
    (singularCohomologyB.map ℝ ℝ 1
      (e : C((ClosedOrientedManifold.sphere 2).carrier, Manifold.FlatTorus 2)) v) 0
  have h1 := congrArg (singularCohomologyB.map ℝ ℝ 1
    (e.symm : C(Manifold.FlatTorus 2, (ClosedOrientedManifold.sphere 2).carrier))) h0
  rw [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show (e : C((ClosedOrientedManifold.sphere 2).carrier, Manifold.FlatTorus 2)).comp
      (e.symm : C(Manifold.FlatTorus 2, (ClosedOrientedManifold.sphere 2).carrier)) =
      ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply,
    singularCohomologyB.map_id] at h1
  exact hv h1

/-- Real points and infinity are in both halves, `-i` only in the lower one. -/
theorem lower_upper {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (x : ℝ) :
    P.model ((x : ℂ) : OnePoint ℂ) ∈ P.lower ∩ P.upper ∧
      P.model OnePoint.infty ∈ P.lower ∩ P.upper ∧
      P.model ((-Complex.I : ℂ) : OnePoint ℂ) ∈ P.lower \ P.upper ∧
      P.model ((Complex.I : ℂ) : OnePoint ℂ) ∈ P.upper \ P.lower := by
  simp [StandardSphere.lower, StandardSphere.upper]

/-- The two halves cover the sphere. -/
theorem lower_union_upper {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) :
    P.lower ∪ P.upper = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨x, rfl⟩ := P.model.surjective p
  induction x using OnePoint.rec with
  | infty => simp [StandardSphere.lower]
  | coe z => rcases le_total z.im 0 with h | h <;>
      simp [StandardSphere.lower, StandardSphere.upper, h]

/-- The centre of the `k`-th cap is `2k`. -/
theorem disc_centre {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (k : Fin n) :
    S.disc (P.order k) 0 = P.model ((2 * (k : ℕ) : ℂ) : OnePoint ℂ) := by
  rw [P.disc_eq k 0 (by simp)]
  simp

/-- **Standard spheres with the same number of holes are the same**: a homeomorphism carries one
to the other, the holes in their order. -/
theorem standardSphere_unique {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (Q : StandardSphere T n) : ∃ h : DiscHomeo (P.order.symm.trans Q.order),
      ∀ x, h.1 (P.model x) = Q.model x := by
  have hx : ∀ x, (P.model.symm.trans Q.model) (P.model x) = Q.model x := fun x =>
    congrArg Q.model (P.model.symm_apply_apply x)
  refine ⟨⟨P.model.symm.trans Q.model, Surface.homeomorphPreserves_of_forall_isOpen
    fun V hV hne => ?_, fun i w hw => ?_⟩, hx⟩
  · obtain ⟨z, hz⟩ := OnePoint.denseRange_coe.exists_mem_open
      (hV.preimage P.model.continuous) (hne.preimage P.model.surjective)
    exact ⟨fun w => P.model (w : OnePoint ℂ), univ, z, isOpen_univ, mem_univ z,
      (P.model.continuous.comp OnePoint.continuous_coe).continuousOn,
      (P.model.injective.comp OnePoint.coe_injective).injOn, hz, P.preserves z,
      (Q.preserves z).congr (Filter.Eventually.of_forall fun w => (hx w).symm)⟩
  · obtain ⟨k, rfl⟩ := P.order.surjective i
    rw [P.disc_eq k w hw, hx, ← Q.disc_eq k w hw, _root_.Equiv.trans_apply,
      _root_.Equiv.symm_apply_apply]

/-- The point `-i` of each circle, which marks it, lies in the lower half. -/
theorem disc_neg_I {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (k : Fin n) :
    S.disc (P.order k) (-Complex.I) ∈ P.lower \ P.upper := by
  rw [P.disc_eq k _ (by simp)]
  norm_num [StandardSphere.lower, StandardSphere.upper]

end Spheres

section Torsor

variable {S : ParametrizedSurface} {n : ℕ}

/-- A homeomorphism which respects the circles carries a standard structure to another one. -/
noncomputable def move {T : ParametrizedSurface} (P : StandardSphere S n) {s : S.index ≃ T.index}
    (h : DiscHomeo s) : StandardSphere T n where
  order := P.order.trans s
  model := P.model.trans h.1
  preserves z := (P.preserves z).comp_homeomorph
    (P.model.continuous.comp OnePoint.continuous_coe).continuousAt h.2.1
  disc_eq k w hw := by
    rw [_root_.Equiv.trans_apply, ← h.2.2 _ w hw, P.disc_eq k w hw]
    rfl

/-- The standard structures with the same order of the circles. -/
abbrev Alike (P : StandardSphere S n) : Type :=
  {Q : StandardSphere S n // Q.order = P.order}

theorem alike_ext {P : StandardSphere S n} {Q R : Alike P} (h : ∀ x, Q.1.model x = R.1.model x) :
    Q = R := by
  obtain ⟨⟨o, m, p, d⟩, e⟩ := Q
  obtain ⟨⟨o', m', p', d'⟩, e'⟩ := R
  obtain rfl : o = o' := e.trans e'.symm
  obtain rfl : m = m' := Homeomorph.ext h
  rfl

/-- Two standard structures with one order of the circles are isotopic: a path of such structures
joins them. -/
def IsotopicModels (P : StandardSphere S n) (Q R : Alike P) : Prop :=
  ∃ H : C(unitInterval × OnePoint ℂ, S.surface.carrier),
    (∀ x, H (0, x) = Q.1.model x) ∧ (∀ x, H (1, x) = R.1.model x) ∧
      ∀ t, ∃ K : Alike P, ∀ x, H (t, x) = K.1.model x

/-- The homeomorphisms which fix the circles act simply transitively on the standard structures
with a given order of the circles. -/
noncomputable def moveEquiv (P : StandardSphere S n) :
    DiscHomeo (_root_.Equiv.refl S.index) ≃ Alike P where
  toFun h := ⟨move P h, rfl⟩
  invFun Q := ⟨(standardSphere_unique P Q.1).choose.1,
    Eq.subst (motive := fun s => IsDiscHomeo s (standardSphere_unique P Q.1).choose.1)
      ((congrArg P.order.symm.trans Q.2).trans P.order.symm_trans_self)
      (standardSphere_unique P Q.1).choose.2⟩
  left_inv h := Subtype.ext (Homeomorph.ext fun y => by
    obtain ⟨x, rfl⟩ := P.model.surjective y
    exact (standardSphere_unique P (move P h)).choose_spec x)
  right_inv Q := alike_ext (standardSphere_unique P Q.1).choose_spec

theorem isotopic_iff (P : StandardSphere S n) (h k : DiscHomeo (_root_.Equiv.refl S.index)) :
    Isotopic h k ↔ IsotopicModels P (moveEquiv P h) (moveEquiv P k) := by
  constructor
  · rintro ⟨H, h0, h1, ht⟩
    exact ⟨H.comp ((ContinuousMap.id _).prodMap (P.model : C(OnePoint ℂ, S.surface.carrier))),
      fun x => h0 _, fun x => h1 _, fun t => (ht t).imp' (moveEquiv P) fun m hm x => hm _⟩
  · rintro ⟨H, h0, h1, ht⟩
    refine ⟨H.comp ((ContinuousMap.id _).prodMap
        (P.model.symm : C(S.surface.carrier, OnePoint ℂ))), fun y => ?_, fun y => ?_, fun t => ?_⟩
    · exact (h0 _).trans (congrArg h.1 (P.model.apply_symm_apply y))
    · exact (h1 _).trans (congrArg k.1 (P.model.apply_symm_apply y))
    · obtain ⟨K, hK⟩ := ht t
      obtain ⟨m, rfl⟩ := (moveEquiv P).surjective K
      exact ⟨m, fun y => (hK _).trans (congrArg m.1 (P.model.apply_symm_apply y))⟩

/-- **The standard structures form a torsor over the mapping class group**: with one of them
chosen, the isotopy classes of those with its order of the circles correspond to the mapping classes
which fix the circles. -/
theorem standardSphere_torsor (P : StandardSphere S n) :
    ∃ e : Quot (@Isotopic S S (_root_.Equiv.refl S.index)) ≃ Quot (IsotopicModels P),
      ∀ h, e (Quot.mk _ h) = Quot.mk _ ⟨move P h, rfl⟩ :=
  ⟨Quot.congr (moveEquiv P) (isotopic_iff P), fun _ => rfl⟩

/-- Two homeomorphisms act one after the other. -/
theorem move_move {T U : ParametrizedSurface} (P : StandardSphere S n) {s : S.index ≃ T.index}
    {t : T.index ≃ U.index} (h : DiscHomeo s) (k : DiscHomeo t) :
    move (move P h) k = move P ⟨h.1.trans k.1, h.2.trans k.2⟩ :=
  rfl

end Torsor

section Unions

variable (S T : ParametrizedSurface)

/-- The discs of a disjoint union. -/
noncomputable def sumDisc : S.index ⊕ T.index → ℂ → (S.surface.sum T.surface).carrier :=
  Sum.elim (fun i => Sum.inl ∘ S.disc i) (fun i => Sum.inr ∘ T.disc i)

theorem sumDisc_props (i : S.index ⊕ T.index) :
    ContinuousOn (sumDisc S T i) (closedBall 0 1) ∧
      InjOn (sumDisc S T i) (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Surface.PreservesOrientationAt
        (S.surface.sum T.surface).orientation (sumDisc S T i) z := by
  rcases i with i | i
  · exact ⟨continuous_inl.comp_continuousOn (S.continuousOn_disc i),
      Sum.inl_injective.comp_injOn (S.injOn_disc i), fun z hz => (S.preserves_disc i z hz).inl⟩
  · exact ⟨continuous_inr.comp_continuousOn (T.continuousOn_disc i),
      Sum.inr_injective.comp_injOn (T.injOn_disc i), fun z hz => (T.preserves_disc i z hz).inr⟩

/-- The disjoint union of two surfaces. -/
noncomputable abbrev unionSurface : ParametrizedSurface where
  toExtendedSurface := S.toExtendedSurface.sum T.toExtendedSurface
  index := S.index ⊕ T.index
  disc := sumDisc S T
  continuousOn_disc i := (sumDisc_props S T i).1
  injOn_disc i := (sumDisc_props S T i).2.1
  disjoint_disc i j hij := disjoint_left.2 fun x ⟨w, hw, hx⟩ ⟨v, hv, hx'⟩ => by
    rcases i with i | i <;> rcases j with j | j <;> subst hx
    · exact hij (congrArg _ ((disc_eq_iff S (by simpa using hv) (by simpa using hw)).1
        (Sum.inl_injective hx')).1.symm)
    · exact Sum.inr_ne_inl hx'
    · exact Sum.inl_ne_inr hx'
    · exact hij (congrArg _ ((disc_eq_iff T (by simpa using hv) (by simpa using hw)).1
        (Sum.inr_injective hx')).1.symm)
  preserves_disc i := (sumDisc_props S T i).2.2

/-- It is a disjoint union. -/
noncomputable def union : Union S T (unionSurface S T) where
  homeo := Homeomorph.refl _
  preserves := Manifold.Orientation.homeomorphPreserves_id _
  indexEquiv := _root_.Equiv.refl _
  disc_inl _ _ _ := rfl
  disc_inr _ _ _ := rfl
  lagrangian_eq := by
    change sumLagrangian S.lagrangian T.lagrangian = _
    refine ((congrArg (fun f => Submodule.map f _) ?_).trans (Submodule.map_id _)).symm
    exact singularCohomologyB.map_id ..

variable {S T}

/-- The Lagrangian subspace of a disjoint union is read on the two parts. -/
theorem union_mem_lagrangian_iff {U : ParametrizedSurface} (P : Union S T U)
    (a : singularCohomologyB ℝ (S.surface.sum T.surface).carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1
        (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier)) a ∈ U.lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInl : C(S.surface.carrier, (S.surface.sum T.surface).carrier)) a ∈
          S.lagrangian ∧
        singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInr : C(T.surface.carrier, (S.surface.sum T.surface).carrier)) a ∈
          T.lagrangian := by
  have hinj : Function.Injective (singularCohomologyB.map ℝ ℝ 1
      (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier))) := by
    refine Function.LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ 1
      (P.homeo.symm : C((S.surface.sum T.surface).carrier, U.surface.carrier))) fun b => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier)).comp
        (P.homeo.symm : C((S.surface.sum T.surface).carrier, U.surface.carrier)) =
          ContinuousMap.id _ from ContinuousMap.ext P.homeo.apply_symm_apply,
      singularCohomologyB.map_id]
    rfl
  rw [P.lagrangian_eq, ← mem_sumLagrangian_iff (L := S.lagrangian) (L' := T.lagrangian),
    ← SetLike.mem_coe, Submodule.map_coe, hinj.mem_set_image, SetLike.mem_coe]

/-- The circles of the first part lie on it. -/
theorem union_disc_left {U : ParametrizedSurface} (P : Union S T U) (i : S.index) :
    P.homeo (U.disc (P.indexEquiv.symm (.inl i)) 0) ∈ range Sum.inl :=
  ⟨_, (P.disc_inl i 0 (by simp)).symm⟩

/-- The circles of the second part lie on it. -/
theorem union_disc_right {U : ParametrizedSurface} (P : Union S T U) (i : T.index) :
    P.homeo (U.disc (P.indexEquiv.symm (.inr i)) 0) ∈ range Sum.inr :=
  ⟨_, (P.disc_inr i 0 (by simp)).symm⟩

/-- The circles of a union are those of the parts. -/
theorem union_card {U : ParametrizedSurface} (P : Union S T U) :
    Nat.card U.index = Nat.card S.index + Nat.card T.index := by
  rw [Nat.card_congr P.indexEquiv, Nat.card_sum]

/-- **The disjoint union with the empty surface is the surface itself**, with its circles as they
are parametrised. -/
theorem exists_union_empty (S : ParametrizedSurface) :
    ∃ (E : ParametrizedSurface) (P : Union S E S), IsEmpty E.surface.carrier ∧
      ∀ x, P.homeo x = Sum.inl x := by
  let E : ParametrizedSurface :=
    { surface := ClosedOrientedManifold.empty 2
      lagrangian := ⊤
      isLagrangian := ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
      index := Empty
      disc := Empty.elim
      continuousOn_disc := fun i => i.elim
      injOn_disc := fun i => i.elim
      disjoint_disc := fun i => i.elim
      preserves_disc := fun i => i.elim }
  have hE : IsEmpty E.surface.carrier := inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  let h : S.surface.carrier ≃ₜ (S.surface.sum E.surface).carrier :=
    (Homeomorph.sumEmpty S.surface.carrier E.surface.carrier).symm
  have hpre := (Manifold.Orientation.preserves_inl_comp_iff S.surface.orientation
    E.surface.orientation S.surface.orientation id).2 S.surface.orientation.preservesAt_id
  refine ⟨E, ⟨h, Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt (fun x _ => ?_)
    fun x _ => hpre x, (_root_.Equiv.sumEmpty S.index Empty).symm, fun i z hz => rfl,
    fun i => i.elim, le_antisymm (fun a ha => ?_) ?_⟩, hE, fun x => rfl⟩
  · exact (Manifold.mdifferentiableAt_inl_comp id x).2 mdifferentiableAt_id
  · let r : C((S.surface.sum E.surface).carrier, S.surface.carrier) :=
      ⟨Sum.elim id isEmptyElim, continuous_id.sumElim
        (continuous_iff_continuousAt.2 fun x => isEmptyElim x)⟩
    have hb : ∀ f : C(S.surface.carrier, (S.surface.sum E.surface).carrier), (∀ x, r (f x) = x) →
        singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 r a) = a := by
      intro f hf
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show r.comp f = ContinuousMap.id _ from ContinuousMap.ext hf, singularCohomologyB.map_id]
      rfl
    refine ⟨singularCohomologyB.map ℝ ℝ 1 r a, ?_, hb _ fun x => rfl⟩
    refine ⟨?_, trivial⟩
    change singularCohomologyB.map ℝ ℝ 1 _ _ ∈ S.lagrangian
    rwa [hb _ fun x => rfl]
  · rintro _ ⟨b, hb, rfl⟩
    exact (mem_sumLagrangian_iff.1 hb).1

/-- The sphere with two holes is not the disjoint union of two spheres with one hole. -/
theorem isEmpty_union_holes : IsEmpty (Union (holes 1) (holes 1) (holes 2)) := by
  refine ⟨fun P => ?_⟩
  have : PreconnectedSpace (holes 2).surface.carrier := by
    refine ⟨?_⟩
    change IsPreconnected (univ : Set (ClosedOrientedManifold.sphere 2).carrier)
    rw [← StereoSphere.model.surjective.range_eq]
    exact isPreconnected_range StereoSphere.model.continuous
  have hpre : IsPreconnected (range (P.homeo : (holes 2).surface.carrier → _)) :=
    isPreconnected_range P.homeo.continuous
  rw [P.homeo.surjective.range_eq] at hpre
  have hsub := hpre.subset_left_of_subset_union isOpen_range_inl isOpen_range_inr
    isCompl_range_inl_range_inr.disjoint
    (fun x _ => by rcases x with x | x <;> simp)
    ⟨(Sum.inl (StereoSphere.model OnePoint.infty) :
      ((holes 1).surface.sum (holes 1).surface).carrier), mem_univ _, mem_range_self _⟩
  obtain ⟨x, hx⟩ := hsub (mem_univ (Sum.inr (StereoSphere.model OnePoint.infty) :
    ((holes 1).surface.sum (holes 1).surface).carrier))
  exact Sum.inl_ne_inr hx

/-- On a disjoint union of two tori with one line, the class of the line on both is in the
Lagrangian subspace, and the class of another line is not; such unions exist. -/
theorem exists_union_tori (u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hu : u ≠ 0)
    (hv : v ∉ Submodule.span ℝ {u}) :
    ∃ (X : ParametrizedSurface) (P : Union (TorusPlug.bare u hu) (TorusPlug.bare u hu) X),
      singularCohomologyB.map ℝ ℝ 1
          (P.homeo : C(X.surface.carrier, (flatTorus.sum flatTorus).carrier))
          (singularCohomologyB.map ℝ ℝ 1
            (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ :
              C((flatTorus.sum flatTorus).carrier, Manifold.FlatTorus 2)) u) ∈ X.lagrangian ∧
        singularCohomologyB.map ℝ ℝ 1
          (P.homeo : C(X.surface.carrier, (flatTorus.sum flatTorus).carrier))
          (singularCohomologyB.map ℝ ℝ 1
            (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ :
              C((flatTorus.sum flatTorus).carrier, Manifold.FlatTorus 2)) v) ∉ X.lagrangian := by
  let F : C((flatTorus.sum flatTorus).carrier, Manifold.FlatTorus 2) :=
    ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩
  have h1 : ∀ a, singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier))
      (singularCohomologyB.map ℝ ℝ 1 F a) = a := fun a =>
    (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1
      F (ContinuousMap.sumInl :
        C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier))) a).symm.trans
      (LinearMap.congr_fun (singularCohomologyB.map_id ..) a)
  have h2 : ∀ a, singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier))
      (singularCohomologyB.map ℝ ℝ 1 F a) = a := fun a =>
    (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1
      F (ContinuousMap.sumInr :
        C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier))) a).symm.trans
      (LinearMap.congr_fun (singularCohomologyB.map_id ..) a)
  refine ⟨_, union (TorusPlug.bare u hu) (TorusPlug.bare u hu),
    (union_mem_lagrangian_iff (union (TorusPlug.bare u hu) (TorusPlug.bare u hu)) _).2
      ⟨(h1 u).symm ▸ Submodule.mem_span_singleton_self u,
        (h2 u).symm ▸ Submodule.mem_span_singleton_self u⟩, fun h => hv (h1 v ▸ ?_)⟩
  exact ((union_mem_lagrangian_iff (union (TorusPlug.bare u hu) (TorusPlug.bare u hu)) _).1 h).1

/-- **Disjoint unions are unique**: two surfaces which are the disjoint union of the same two are
carried to each other by a homeomorphism which respects the parts, orientations, discs and
Lagrangian subspaces. -/
theorem union_unique {U U' : ParametrizedSurface} (P : Union S T U) (P' : Union S T U') :
    ∃ h : DiscHomeo (P.indexEquiv.trans P'.indexEquiv.symm),
      (∀ x, P'.homeo (h.1 x) = P.homeo x) ∧
        U.lagrangian = U'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
          (h.1 : C(U.surface.carrier, U'.surface.carrier))) := by
  have hσ : P.indexEquiv.trans ((_root_.Equiv.sumCongr (_root_.Equiv.refl S.index)
      (_root_.Equiv.refl T.index)).trans P'.indexEquiv.symm) =
        P.indexEquiv.trans P'.indexEquiv.symm := by
    ext i
    simp
  have h := hσ ▸ Union.isDiscHomeo_homeoMap P P' isDiscHomeo_refl isDiscHomeo_refl
  have hval : ∀ x, P'.homeo (Union.homeoMap P P' (Homeomorph.refl _) (Homeomorph.refl _) x) =
      P.homeo x := fun x => by
    refine (P'.homeo.apply_symm_apply _).trans ?_
    change (Homeomorph.refl S.surface.carrier).sumCongr (Homeomorph.refl T.surface.carrier)
      (P.homeo x) = _
    cases P.homeo x <;> rfl
  refine ⟨⟨_, h⟩, hval, ?_⟩
  rw [P.lagrangian_eq, P'.lagrangian_eq, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
  exact congrArg (fun f => Submodule.map (singularCohomologyB.map ℝ ℝ 1 f) _)
    (ContinuousMap.ext fun x => (hval x).symm)

/-- A disjoint union of morphisms is represented by the two homeomorphisms side by side. -/
theorem union_morphism_isRepresentedBy {U S' T' U' : ParametrizedSurface} (P : Union S T U)
    (P' : Union S' T' U') {f : Morphism S S'} {g : Morphism T T'}
    {h : S.surface.carrier ≃ₜ S'.surface.carrier} {k : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy k) :
    (P.morphism P' f g).IsRepresentedBy (Union.homeoMap P P' h k) ∧
      ∀ x, P'.homeo (Union.homeoMap P P' h k x) = Sum.map h k (P.homeo x) := by
  obtain ⟨hh, eh⟩ := hf
  obtain ⟨hk, ek⟩ := hg
  refine ⟨⟨Union.isDiscHomeo_homeoMap P P' hh hk, ?_⟩, fun x => P'.homeo.apply_symm_apply _⟩
  simp only [Union.morphism]
  rw [← eh, ← ek]
  rfl

/-- The integers of two central morphisms add. -/
theorem union_morphism_weight {U : ParametrizedSurface} (P : Union S T U) (n m : ℤ) :
    (P.morphism P { Morphism.id S with weight := n } { Morphism.id T with weight := m }).weight =
      n + m :=
  rfl

/-- Two identities give the identity. -/
theorem union_morphism_id :
    (union S T).morphism (union S T) (Morphism.id S) (Morphism.id T) =
      Morphism.id (unionSurface S T) := by
  have hperm : _root_.Equiv.trans (_root_.Equiv.refl (S.index ⊕ T.index))
      ((_root_.Equiv.sumCongr (_root_.Equiv.refl S.index) (_root_.Equiv.refl T.index)).trans
        (_root_.Equiv.refl (S.index ⊕ T.index)).symm) = _root_.Equiv.refl _ := by
    ext (i | i) <;> rfl
  have hhomeo : Union.homeoMap (union S T) (union S T) (Homeomorph.refl _) (Homeomorph.refl _) =
      Homeomorph.refl (unionSurface S T).surface.carrier :=
    Homeomorph.ext (by rintro (x | x) <;> rfl)
  have key : ∀ {U : ParametrizedSurface} (F : Morphism U U) (p : U.index ≃ U.index)
      (h : DiscHomeo p), p = _root_.Equiv.refl _ → h.1 = Homeomorph.refl _ →
      F = ⟨p, Quot.mk _ h, 0⟩ → F = Morphism.id U := by
    rintro U F p ⟨h, hh⟩ rfl rfl rfl
    rfl
  exact key _ _ ⟨_, Union.isDiscHomeo_homeoMap (union S T) (union S T) isDiscHomeo_refl
    isDiscHomeo_refl⟩ hperm hhomeo rfl

/-- A half twist beside another sphere exchanges the two holes and keeps the others. -/
theorem union_morphism_braid (i : Fin 1) :
    ((union (holes 2) (holes 1)).morphism (union (holes 2) (holes 1)) braid
        (Morphism.id (holes 1))).perm (Sum.inl (0 : Fin 2)) = Sum.inl (1 : Fin 2) ∧
      ((union (holes 2) (holes 1)).morphism (union (holes 2) (holes 1)) braid
        (Morphism.id (holes 1))).perm (Sum.inr i) = Sum.inr i :=
  ⟨rfl, rfl⟩

open FurtherNotions.ParametrizedSum in
/-- Disjoint unions of morphisms respect composition: the Maslov indices which correct the integers
of the two composites add up to that of the disjoint unions. -/
theorem union_morphism_comp {S T U S' T' U' S'' T'' U'' : ParametrizedSurface} (P : Union S T U)
    (P' : Union S' T' U') (P'' : Union S'' T'' U'') (f' : Morphism S' S'') (f : Morphism S S')
    (g' : Morphism T' T'') (g : Morphism T T') :
    P.morphism P'' (f'.comp f) (g'.comp g) =
      (P'.morphism P'' f' g').comp (P.morphism P' f g) := by
  have h : (identify P'').comp (P.morphism P'' (f'.comp f) (g'.comp g)) =
      (identify P'').comp ((P'.morphism P'' f' g').comp (P.morphism P' f g)) := by
    rw [identify_comp_morphism, comp_sum_comp, ← comp_assoc, identify_comp_morphism, comp_assoc,
      comp_assoc, identify_comp_morphism]
  simpa only [← comp_assoc, FurtherTheory.ParametrizedMorphism.inverse_comp,
    FurtherTheory.ParametrizedMorphism.id_comp] using
      congrArg (fun m => (FurtherTheory.ParametrizedMorphism.inverse (identify P'')).comp m) h

end Unions

section Glue

/-- The sphere with the unit disc as its one cap. -/
noncomputable abbrev discOne : ParametrizedSurface where
  toExtendedSurface := extended
  index := Unit
  disc _ w := StereoSphere.model (w : OnePoint ℂ)
  continuousOn_disc _ := (StereoSphere.model.continuous.comp OnePoint.continuous_coe).continuousOn
  injOn_disc _ := (StereoSphere.model.injective.comp OnePoint.coe_injective).injOn
  disjoint_disc i j hij := absurd (Subsingleton.elim i j) hij
  preserves_disc _ z _ := preservesOrientationAt_model z

/-- Two discs. -/
noncomputable abbrev two : ParametrizedSurface :=
  unionSurface discOne discOne

/-- The surface of a disc is where the height is not positive. -/
theorem mem_body_discOne (p : discOne.surface.carrier) :
    (p ∈ discOne.body ↔ height p ≤ 0) ∧ (p ∈ discOne.openBody ↔ height p < 0) := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty =>
    rw [height_model_infty]
    refine ⟨iff_of_true ?_ (by norm_num), iff_of_true ?_ (by norm_num)⟩ <;>
    · intro h
      obtain ⟨_, w, -, e⟩ := mem_iUnion.1 h
      exact OnePoint.coe_ne_infty w (StereoSphere.model.injective e)
  | coe z =>
    have hi : ∀ A : Set ℂ, StereoSphere.model (z : OnePoint ℂ) ∈
        (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ)) '' A ↔ z ∈ A := fun A =>
      (StereoSphere.model.injective.comp OnePoint.coe_injective).mem_set_image
    constructor
    · refine Iff.trans ?_ ((height_model_pos z).not.symm.trans not_lt)
      exact not_congr (mem_iUnion.trans ((exists_const _).trans ((hi _).trans mem_ball_zero_iff)))
    · refine Iff.trans ?_ ((height_model_nonneg z).not.symm.trans not_le)
      exact not_congr
        (mem_iUnion.trans ((exists_const _).trans ((hi _).trans mem_closedBall_zero_iff)))

theorem mem_iUnion_two (p : discOne.surface.carrier) (A : Set ℂ) :
    ((Sum.inl p : two.surface.carrier) ∈ ⋃ j, two.disc j '' A ↔ p ∈ ⋃ j, discOne.disc j '' A) ∧
      ((Sum.inr p : two.surface.carrier) ∈ ⋃ j, two.disc j '' A ↔
        p ∈ ⋃ j, discOne.disc j '' A) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨i | i, w, hw, e⟩ := mem_iUnion.1 h
    · exact mem_iUnion.2 ⟨i, w, hw, Sum.inl_injective e⟩
    · exact absurd e Sum.inr_ne_inl
  · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inl i, w, hw, congrArg Sum.inl e⟩
  · obtain ⟨i | i, w, hw, e⟩ := mem_iUnion.1 h
    · exact absurd e Sum.inl_ne_inr
    · exact mem_iUnion.2 ⟨i, w, hw, Sum.inr_injective e⟩
  · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inr i, w, hw, congrArg Sum.inr e⟩

theorem mem_two (p : discOne.surface.carrier) :
    ((Sum.inl p : two.surface.carrier) ∈ two.body ↔ height p ≤ 0) ∧
      ((Sum.inr p : two.surface.carrier) ∈ two.body ↔ height p ≤ 0) ∧
      ((Sum.inl p : two.surface.carrier) ∈ two.openBody ↔ height p < 0) ∧
      ((Sum.inr p : two.surface.carrier) ∈ two.openBody ↔ height p < 0) := by
  rw [← (mem_body_discOne p).1, ← (mem_body_discOne p).2]
  exact ⟨not_congr (mem_iUnion_two p _).1, not_congr (mem_iUnion_two p _).2,
    not_congr (mem_iUnion_two p _).1, not_congr (mem_iUnion_two p _).2⟩

/-- The map of two discs onto the sphere. -/
noncomputable def glueMap : two.surface.carrier → (holes 0).surface.carrier :=
  Sum.elim invert negate

theorem invert_circle {w : ℂ} (hw : ‖w‖ = 1) :
    invert (StereoSphere.model (w : OnePoint ℂ)) =
      StereoSphere.model ((starRingEnd ℂ w : ℂ) : OnePoint ℂ) := by
  rw [invert_model (norm_pos_iff.1 (hw ▸ one_pos)), Complex.inv_eq_conj hw]

theorem invert_invert (p : S2) : invert (invert p) = p := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty => exact (congrArg invert invert_model_infty).trans invert_model_zero
  | coe z =>
    by_cases hz : z = 0
    · subst hz; exact (congrArg invert invert_model_zero).trans invert_model_infty
    · rw [invert_model hz, invert_model (inv_ne_zero hz), inv_inv]

theorem negate_negate (p : S2) : negate (negate p) = p := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty => exact (congrArg negate negate_model_infty).trans negate_model_infty
  | coe z => rw [negate_model, negate_model, neg_neg]

/-- Only corresponding points of the two circles meet. -/
theorem invert_eq_negate {p q : S2} (hp : height p ≤ 0) (hq : height q ≤ 0)
    (h : invert p = negate q) :
    ∃ w ∈ Metric.sphere (0 : ℂ) 1, p = StereoSphere.model (w : OnePoint ℂ) ∧
      q = StereoSphere.model ((-starRingEnd ℂ w : ℂ) : OnePoint ℂ) := by
  have h0 : height p = 0 := by
    have e := congrArg height h
    rw [height_invert, height_negate] at e
    linarith
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty => rw [height_model_infty] at h0; norm_num at h0
  | coe w =>
    have hw : ‖w‖ = 1 := le_antisymm ((height_model_nonneg w).1 h0.ge)
      (not_lt.1 fun hlt => ((height_model_pos w).2 hlt).ne' h0)
    refine ⟨w, by simpa using hw, rfl, ?_⟩
    rw [← negate_negate q, ← h, invert_circle hw, negate_model]

theorem collapse_aux {w : ℂ} (hw : ‖w‖ ≤ 1) :
    two.pinch (.inl ()) (.inr ()) (Sum.inl (StereoSphere.model (w : OnePoint ℂ))) =
      two.pinch (.inl ()) (.inr ()) (Sum.inr (StereoSphere.model ((0 : ℂ) : OnePoint ℂ))) :=
  Quot.sound ⟨Or.inl ⟨w, by simpa using hw, rfl⟩, Or.inr ⟨0, by simp, rfl⟩⟩

theorem collapse_aux' {w : ℂ} (hw : ‖w‖ ≤ 1) :
    two.pinch (.inl ()) (.inr ()) (Sum.inr (StereoSphere.model (w : OnePoint ℂ))) =
      two.pinch (.inl ()) (.inr ()) (Sum.inr (StereoSphere.model ((0 : ℂ) : OnePoint ℂ))) :=
  Quot.sound ⟨Or.inr ⟨w, by simpa using hw, rfl⟩, Or.inr ⟨0, by simp, rfl⟩⟩

/-- A point of height zero has its two images in the caps. -/
theorem pinch_of_height_zero {p : S2} (hp : height p = 0) :
    two.pinch (.inl ()) (.inr ()) (Sum.inl (invert p)) =
      two.pinch (.inl ()) (.inr ()) (Sum.inr (negate p)) := by
  obtain ⟨x, rfl⟩ := StereoSphere.model.surjective p
  induction x using OnePoint.rec with
  | infty => rw [height_model_infty] at hp; norm_num at hp
  | coe z =>
    have hz : ‖z‖ = 1 := le_antisymm ((height_model_nonneg z).1 hp.ge)
      (not_lt.1 fun hlt => ((height_model_pos z).2 hlt).ne' hp)
    rw [invert_circle hz, negate_model]
    exact (collapse_aux (by simp [hz])).trans (collapse_aux' (by simp [hz])).symm

open Classical in
/-- The function of the sphere to the pinched discs. -/
noncomputable def collapseFun (p : S2) : two.Pinched (.inl ()) (.inr ()) :=
  if 0 ≤ height p then two.pinch (.inl ()) (.inr ()) (Sum.inl (invert p))
  else two.pinch (.inl ()) (.inr ()) (Sum.inr (negate p))

theorem continuous_collapseFun : Continuous collapseFun := by
  classical
  exact continuous_if_le continuous_const continuous_height
    ((two.pinch _ _).continuous.comp (continuous_inl.comp invert.continuous)).continuousOn
    ((two.pinch _ _).continuous.comp (continuous_inr.comp negate.continuous)).continuousOn
    fun _ h => pinch_of_height_zero h.symm

/-- The map of the sphere onto the pinched discs. -/
noncomputable def collapseMap : C((holes 0).surface.carrier, two.Pinched (.inl ()) (.inr ())) :=
  ⟨collapseFun, continuous_collapseFun⟩

/-- **Two discs glue to a sphere.** -/
noncomputable def glueDiscs : Gluing two (.inl ()) (.inr ()) (holes 0) where
  ne := Sum.inl_ne_inr
  keep := Fin.elim0
  injective_keep := fun i => i.elim0
  range_keep := by
    ext (i | i) <;> simp
  toFun := glueMap
  continuousOn_toFun := (invert.continuous.sumElim negate.continuous).continuousOn
  image_body := by
    rw [body_holes_zero.1]
    refine eq_univ_of_forall fun p => ?_
    rcases le_total 0 (height p) with h | h
    · exact ⟨Sum.inl (invert p), (mem_two _).1.2 ((height_invert p).trans_le (neg_nonpos.2 h)),
        invert_invert p⟩
    · exact ⟨Sum.inr (negate p), (mem_two _).2.1.2 ((height_negate p).trans_le h),
        negate_negate p⟩
  toFun_eq_iff := by
    rintro (p | p) hp (q | q) hq
    · refine ⟨fun h => Or.inl (congrArg Sum.inl (invert.injective h)), ?_⟩
      rintro (h | ⟨w, -, -, h⟩ | ⟨w, -, -, h⟩)
      · rw [h]
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inl_ne_inr
    · have hp' := (mem_two p).1.1 hp
      have hq' := (mem_two q).2.1.1 hq
      refine ⟨fun h => Or.inr (Or.inl ?_), ?_⟩
      · obtain ⟨w, hw, rfl, rfl⟩ := invert_eq_negate hp' hq' h
        exact ⟨w, hw, rfl, rfl⟩
      · rintro (h | ⟨w, hw, h1, h2⟩ | ⟨w, -, h1, -⟩)
        · exact absurd h Sum.inl_ne_inr
        · obtain rfl := Sum.inl_injective h1
          obtain rfl := Sum.inr_injective h2
          change invert _ = negate _
          rw [invert_circle (by simpa using hw), negate_model, neg_neg]
        · exact absurd h1 Sum.inr_ne_inl
    · have hp' := (mem_two p).2.1.1 hp
      have hq' := (mem_two q).1.1 hq
      refine ⟨fun h => Or.inr (Or.inr ?_), ?_⟩
      · obtain ⟨w, hw, rfl, rfl⟩ := invert_eq_negate hq' hp' h.symm
        exact ⟨w, hw, rfl, rfl⟩
      · rintro (h | ⟨w, -, h1, -⟩ | ⟨w, hw, h1, h2⟩)
        · exact absurd h Sum.inr_ne_inl
        · exact absurd h1 Sum.inr_ne_inl
        · obtain rfl := Sum.inl_injective h1
          obtain rfl := Sum.inr_injective h2
          change negate _ = invert _
          rw [invert_circle (by simpa using hw), negate_model, neg_neg]
    · refine ⟨fun h => Or.inl (congrArg Sum.inr (negate.injective h)), ?_⟩
      rintro (h | ⟨w, -, h, -⟩ | ⟨w, -, h, -⟩)
      · rw [h]
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inr_ne_inl
  toFun_disc j := j.elim0
  preserves φ z hz hc h := by
    cases hz' : φ z with
    | inl p =>
      have hev : ∀ᶠ w in 𝓝 z, φ w ∈ range Sum.inl :=
        hc.preimage_mem_nhds (isOpen_range_inl.mem_nhds (by rw [hz']; exact mem_range_self p))
      let ψ : ℂ → discOne.surface.carrier := fun w => Sum.elim id (fun _ => p) (φ w)
      have hψ : φ =ᶠ[𝓝 z] Sum.inl ∘ ψ := hev.mono fun w ⟨q, hq⟩ => by
        change φ w = Sum.inl (Sum.elim id (fun _ => p) (φ w))
        rw [← hq]; rfl
      have hψc : ContinuousAt ψ z :=
        (continuous_id.sumElim continuous_const).continuousAt.comp hc
      have hψo : Surface.PreservesOrientationAt discOne.surface.orientation ψ z := by
        obtain ⟨A, hA, hd⟩ := h.congr hψ
        exact ⟨A, hA, hd.congr (Filter.Eventually.of_forall fun w =>
          congrArg _ extChartAt_inl_apply)⟩
      refine ((hψo.comp_homeomorph hψc preserves_invert).congr ?_)
      exact hψ.mono fun w hw => (congrArg glueMap hw).symm
    | inr p =>
      have hev : ∀ᶠ w in 𝓝 z, φ w ∈ range Sum.inr :=
        hc.preimage_mem_nhds (isOpen_range_inr.mem_nhds (by rw [hz']; exact mem_range_self p))
      let ψ : ℂ → discOne.surface.carrier := fun w => Sum.elim (fun _ => p) id (φ w)
      have hψ : φ =ᶠ[𝓝 z] Sum.inr ∘ ψ := hev.mono fun w ⟨q, hq⟩ => by
        change φ w = Sum.inr (Sum.elim (fun _ => p) id (φ w))
        rw [← hq]; rfl
      have hψc : ContinuousAt ψ z :=
        (continuous_const.sumElim continuous_id).continuousAt.comp hc
      have hψo : Surface.PreservesOrientationAt discOne.surface.orientation ψ z := by
        obtain ⟨A, hA, hd⟩ := h.congr hψ
        exact ⟨A, hA, hd.congr (Filter.Eventually.of_forall fun w =>
          congrArg _ extChartAt_inr_apply)⟩
      refine ((hψo.comp_homeomorph hψc preserves_negate).congr ?_)
      exact hψ.mono fun w hw => (congrArg glueMap hw).symm
  collapse := collapseMap
  collapse_toFun := by
    rintro (p | p) hp
    · have hp' := (mem_two p).1.1 hp
      change collapseFun (invert p) = _
      refine (if_pos ?_).trans (congrArg (fun q : S2 =>
        two.pinch (.inl ()) (.inr ()) (Sum.inl q)) (invert_invert p))
      exact (neg_nonneg.2 hp').trans_eq (height_invert p).symm
    · have hp' := (mem_two p).2.1.1 hp
      change collapseFun (negate p) = _
      have hn := congrArg (fun q : S2 => two.pinch (.inl ()) (.inr ()) (Sum.inr q))
        (negate_negate p)
      rcases hp'.lt_or_eq with h | h
      · exact (if_neg (not_le.2 ((height_negate p).trans_lt h))).trans hn
      · exact (if_pos ((height_negate p).trans h).ge).trans
          ((pinch_of_height_zero ((height_negate p).trans h)).trans hn)
  collapse_disc j := j.elim0
  lagrangian_eq := by
    have : Subsingleton (singularCohomologyB ℝ (holes 0).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact Subsingleton.elim _ _

open TorusPlug in
/-- A map to the pinched pair which is the pinching outside the disc carries the line of the
holed torus to the same line. -/
theorem map_comap_pinch_holedTorus (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hv : v ≠ 0) (c : C(Manifold.FlatTorus 2, (pair v hv).Pinched (.inl ()) (.inr ())))
    (h : ∀ q ∉ TorusPlug.disc '' ball 0 1,
      c q = (pair v hv).pinch (.inl ()) (.inr ()) (Sum.inl q)) :
    ((pair v hv).lagrangian.comap
        (singularCohomologyB.map ℝ ℝ 1 ((pair v hv).pinch (.inl ()) (.inr ())))).map
      (singularCohomologyB.map ℝ ℝ 1 c) = Submodule.span ℝ {v} := by
  let ι : C(Manifold.FlatTorus 2, (pair v hv).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
  have hc : ∀ b, singularCohomologyB.map ℝ ℝ 1 c b = singularCohomologyB.map ℝ ℝ 1 ι
      (singularCohomologyB.map ℝ ℝ 1 ((pair v hv).pinch (.inl ()) (.inr ())) b) := fun b => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact TorusPlug.map_eq_of_eqOn
      (fun q hq => h q fun hb => hq (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) hb)) b
  let r : C((pair v hv).Pinched (.inl ()) (.inr ()), Manifold.FlatTorus 2) :=
    ⟨Quot.lift (unplug v hv) fun x y hxy => by
      have hcap : ∀ z ∈ (pair v hv).disc (.inl ()) '' closedBall 0 1 ∪
          (pair v hv).disc (.inr ()) '' closedBall 0 1, unplug v hv z = TorusPlug.disc 0 := by
        rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> exact unplug_disc v hv _ hz
      rw [hcap x hxy.1, hcap y hxy.2],
      continuous_quot_lift _ (unplug v hv).continuous⟩
  have : Subsingleton (singularCohomologyB ℝ capped.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have hmem : ∀ y : singularCohomologyB ℝ ((holed v hv).surface.sum capped.surface).carrier ℝ 1,
      y ∈ sumLagrangian (holed v hv).lagrangian capped.lagrangian ↔
        singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C((holed v hv).surface.carrier,
          ((holed v hv).surface.sum capped.surface).carrier)) y ∈ (holed v hv).lagrangian :=
    fun y => mem_sumLagrangian_iff.trans ⟨And.left, fun hy => ⟨hy, by
      rw [Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(capped.surface.carrier,
          ((holed v hv).surface.sum capped.surface).carrier)) y) 0]
      exact Submodule.zero_mem _⟩⟩
  refine le_antisymm ?_ fun a ha => ?_
  · rintro _ ⟨b, hb, rfl⟩
    rw [hc b]
    exact (hmem _).1 hb
  · have hr : singularCohomologyB.map ℝ ℝ 1 ι (singularCohomologyB.map ℝ ℝ 1
        ((pair v hv).pinch (.inl ()) (.inr ())) (singularCohomologyB.map ℝ ℝ 1 r a)) = a := by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
        ← singularCohomologyB.map_comp]
      exact map_shrink a
    exact ⟨singularCohomologyB.map ℝ ℝ 1 r a,
      (hmem _).2 ((congrArg (fun x : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 =>
        x ∈ Submodule.span ℝ {v}) hr).mpr ha), (hc _).trans hr⟩

open TorusPlug in
/-- **A torus with a hole and any line of classes glues with a disc to the torus with that
line.** -/
theorem exists_gluing_holedTorus (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hv : v ≠ 0) : ∃ G : Gluing (pair v hv) (.inl ()) (.inr ()) (bare v hv),
      G.toFun = plug v hv := by
  let g : ℂ → (pair v hv).Pinched (.inl ()) (.inr ()) := fun z =>
    (pair v hv).pinch (.inl ()) (.inr ())
      (Sum.inr (invert.symm (negate.symm (StereoSphere.model (z : OnePoint ℂ)))))
  have hback : ∀ {z : ℂ} {p : S2}, negate (invert p) = StereoSphere.model (z : OnePoint ℂ) →
      g z = (pair v hv).pinch (.inl ()) (.inr ()) (Sum.inr p) := fun {z p} h => by
    simp only [g, ← h, Homeomorph.symm_apply_apply]
  have hedge : ∀ {z : ℂ}, ‖z‖ = 1 →
      g z = (pair v hv).pinch (.inl ()) (.inr ()) (Sum.inl (TorusPlug.disc z)) := fun {z} hz => by
    rw [hback (invert_negate_model_of_norm hz)]
    exact Quot.sound ⟨mem_caps v hv (.inr ()) (z := -starRingEnd ℂ z) (by simp [hz]),
      mem_caps v hv (.inl ()) (by simp [hz])⟩
  let f : Manifold.FlatTorus 2 → (pair v hv).Pinched (.inl ()) (.inr ()) := fun q =>
    (pair v hv).pinch (.inl ()) (.inr ()) (Sum.inl q)
  let c : C(Manifold.FlatTorus 2, (pair v hv).Pinched (.inl ()) (.inr ())) :=
    ⟨paste 1 g f,
      continuous_paste one_lt_two
        (((pair v hv).pinch _ _).continuous.comp (continuous_inr.comp (invert.symm.continuous.comp
          (negate.symm.continuous.comp (StereoSphere.model.continuous.comp
            OnePoint.continuous_coe))))).continuousOn
        (((pair v hv).pinch _ _).continuous.comp continuous_inl)
        fun z hz => hedge (mem_sphere_zero_iff_norm.1 hz)⟩
  have hc : ∀ q ∉ TorusPlug.disc '' ball 0 1,
      c q = (pair v hv).pinch (.inl ()) (.inr ()) (Sum.inl q) := by
    intro q hq
    by_cases hq' : q ∈ TorusPlug.disc '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hq'
      show paste 1 g f _ = _
      refine (paste_disc one_lt_two g _ hz).trans (hedge (le_antisymm (by simpa using hz) ?_))
      exact not_lt.1 fun h => hq ⟨z, by simpa using h, rfl⟩
    · show paste 1 g f _ = _
      exact paste_of_notMem 1 g _ hq'
  exact ⟨{
    ne := Sum.inl_ne_inr
    keep := Empty.elim
    injective_keep := fun i => i.elim
    range_keep := by ext (i | i) <;> simp
    toFun := plug v hv
    continuousOn_toFun := continuousOn_plug v hv
    image_body := (image_plug v hv).trans
      (eq_univ_of_forall fun _ h => (mem_iUnion.1 h).choose.elim).symm
    toFun_eq_iff := fun x hx y hy => plug_eq_iff v hv hx hy
    toFun_disc := fun j => j.elim
    preserves := fun φ z hz hc h => preserves_plug v hv
      (fun hb => hz (iUnion_mono (fun _ => image_mono ball_subset_closedBall) hb)) hc h
    collapse := c
    collapse_toFun := by
      rintro (q | p) hx
      · exact hc q ((mem_body_inl v hv q).1 hx)
      · obtain ⟨z, hz, hm, e⟩ := exists_coord v hv ((mem_body_inr v hv p).1 hx)
        rw [e]
        show paste 1 g f _ = _
        exact (paste_disc one_lt_two g _ (by simpa using hz)).trans (hback hm)
    collapse_disc := fun j => j.elim
    lagrangian_eq := (map_comap_pinch_holedTorus v hv c hc).symm }, rfl⟩

open TorusPlug in
/-- It glues with a disc to the torus with no other line. -/
theorem gluing_holedTorus_line (u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hu : u ≠ 0) (hv : v ≠ 0) (G : Gluing (pair v hv) (.inl ()) (.inr ()) (bare u hu))
    (hG : G.toFun = plug v hv) : Submodule.span ℝ {u} = Submodule.span ℝ {v} := by
  refine G.lagrangian_eq.trans (map_comap_pinch_holedTorus v hv G.collapse fun q hq => ?_)
  have h := G.collapse_toFun (Sum.inl q) ((mem_body_inl v hv q).2 hq)
  rwa [hG] at h

/-- The classes of the Lagrangian subspace of a glued surface vanish on the glued circle. -/
theorem gluing_lagrangian_le {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) :
    T.lagrangian ≤ classesVanishingOn (G.toFun '' (S.disc a '' Metric.sphere 0 1)) := by
  intro v hv
  rw [G.lagrangian_eq] at hv
  obtain ⟨u, -, rfl⟩ := hv
  have hc : G.collapse.comp (subsetIncl (G.toFun '' (S.disc a '' Metric.sphere 0 1))) =
      ContinuousMap.const _ (S.pinch a b (S.disc a 0)) := by
    refine ContinuousMap.ext ?_
    rintro ⟨_, _, ⟨w, hw, rfl⟩, rfl⟩
    refine (G.collapse_toFun _
      ((circles_mem_body_and_disjoint S).1 a w (mem_sphere_zero_iff_norm.1 hw))).trans ?_
    exact Quot.sound ⟨Or.inl ⟨w, sphere_subset_closedBall hw, rfl⟩, Or.inl ⟨0, by simp, rfl⟩⟩
  rw [classesVanishingOn, LinearMap.mem_ker, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, hc, singularCohomologyB.map_const ℝ ℝ one_ne_zero]
  rfl

open FurtherTheory.SMoveTorus in
/-- **Two circles of a sphere glue to a handle**: the sphere with three holes, glued at its second
and third circles, is a torus with one hole, and its Lagrangian subspace is the line of all
classes which vanish on the glued circle. -/
theorem exists_gluing_handle :
    ∃ (T : ParametrizedSurface) (_ : T.surface.carrier ≃ₜ Manifold.FlatTorus 2)
      (G : Gluing (holes 3) (1 : Fin 3) (2 : Fin 3) T), T.lagrangian ≠ ⊥ ∧
        T.lagrangian = classesVanishingOn
          (G.toFun '' ((holes 3).disc (1 : Fin 3) '' Metric.sphere 0 1)) :=
  ⟨oneHoled, Homeomorph.refl _, gluing,
    Submodule.span_singleton_eq_bot.not.2 (Manifold.FlatTorus.windingClassOne_ne_zero ℝ),
    BordismPresentation.ModularFunctor.classesVanishingOn_line_zero.symm.trans
      (congrArg classesVanishingOn seam_image.symm)⟩

/-- A circle point `w` is glued to `-conj w`, for `w = i` again `i`. -/
theorem glue_seam {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) {w : ℂ}
    (hw : ‖w‖ = 1) (ha : S.disc a w ∈ S.body)
    (hb : S.disc b (-starRingEnd ℂ w) ∈ S.body) :
    G.toFun (S.disc a w) = G.toFun (S.disc b (-starRingEnd ℂ w)) :=
  (G.toFun_eq_iff _ ha _ hb).2 (Or.inr (Or.inl ⟨w, by simpa using hw, rfl, rfl⟩))

/-- The two points `1` of two glued circles stay apart, the points `i` meet. -/
theorem glueDiscs_values :
    glueDiscs.toFun (two.disc (.inl ()) 1) ≠ glueDiscs.toFun (two.disc (.inr ()) 1) ∧
      glueDiscs.toFun (two.disc (.inl ()) Complex.I) =
        glueDiscs.toFun (two.disc (.inr ()) Complex.I) := by
  refine ⟨fun h => ?_, ?_⟩
  · change invert _ = negate _ at h
    rw [invert_circle (by simp), negate_model] at h
    have := OnePoint.coe_injective (StereoSphere.model.injective h)
    norm_num at this
  · change invert _ = negate _
    rw [invert_circle (by simp), negate_model]
    simp only [Complex.conj_I]
    rfl

/-- **Gluings are unique**: two surfaces obtained from one by gluing the same two circles are
carried to each other by a homeomorphism which respects orientations and discs, the gluing maps,
the collapses and the Lagrangian subspaces. -/
theorem gluing_unique {S T T' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (G' : Gluing S a b T') :
    ∃ (τ : T.index ≃ T'.index) (h : DiscHomeo τ), (∀ j, G'.keep (τ j) = G.keep j) ∧
      (∀ x ∈ S.body, h.1 (G.toFun x) = G'.toFun x) ∧
      (∀ y, G'.collapse (h.1 y) = G.collapse y) ∧
      T.lagrangian = T'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        (h.1 : C(T.surface.carrier, T'.surface.carrier))) :=
  G.exists_discHomeo G'

/-- Two different circles are glued and two fewer remain. -/
theorem gluing_card {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) :
    a ≠ b ∧ Nat.card T.index + 2 = Nat.card S.index := by
  refine ⟨G.ne, ?_⟩
  rw [← Nat.card_range_of_injective G.injective_keep, G.range_keep, Nat.card_coe_set_eq,
    ← ncard_pair G.ne, add_comm, ncard_add_ncard_compl]

/-- A surface with one circle has no gluing. -/
theorem isEmpty_gluing_discOne (a b : discOne.index) (T : ParametrizedSurface) :
    IsEmpty (Gluing discOne a b T) :=
  ⟨fun G => G.ne (Subsingleton.elim a b)⟩

/-- The mirror image of a standard sphere is none: two models never differ by conjugation. -/
theorem standardSphere_ne_mirror {S : ParametrizedSurface} {n : ℕ} (P Q : StandardSphere S n) :
    ¬ ∀ z : ℂ, Q.model (z : OnePoint ℂ) = P.model ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) := by
  intro h
  let D : ParametrizedSurface :=
    { toExtendedSurface := S.toExtendedSurface
      index := Unit
      disc := fun _ w => P.model (w : OnePoint ℂ)
      continuousOn_disc := fun _ => (P.model.continuous.comp OnePoint.continuous_coe).continuousOn
      injOn_disc := fun _ => (P.model.injective.comp OnePoint.coe_injective).injOn
      disjoint_disc := fun i j hij => absurd (Subsingleton.elim i j) hij
      preserves_disc := fun _ z _ => P.preserves z }
  exact not_preservesOrientationAt_disc_conj D ()
    ((Q.preserves 0).congr (Filter.Eventually.of_forall h))

/-- **The class of the seam lies in the Lagrangian subspace** of a glued surface: the classes of
the subspace, which is kept in cohomology, vanish on the glued circle. -/
theorem gluing_seam {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (γ : C(Circle, T.surface.carrier)) (hγ : ∀ w : Circle, γ w = G.toFun (S.disc a w))
    {c : singularCohomologyB ℝ T.surface.carrier ℝ 1} (hc : c ∈ T.lagrangian) :
    singularCohomologyB.map ℝ ℝ 1 γ c = 0 := by
  rw [G.lagrangian_eq] at hc
  obtain ⟨d, -, rfl⟩ := hc
  have h : G.collapse.comp γ = ContinuousMap.const Circle (S.pinch a b (S.disc a 0)) := by
    ext w
    refine (congrArg G.collapse (hγ w)).trans ((G.collapse_toFun _
      ((circles_mem_body_and_disjoint S).1 a w w.norm_coe)).trans (Quot.sound ⟨?_, ?_⟩))
    · exact Or.inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 w.norm_coe.le))
    · exact Or.inl (mem_image_of_mem _ (by simp))
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h,
    singularCohomologyB.map_const _ _ one_ne_zero]
  rfl

open FurtherTheory.SMoveTorus in
/-- **Two circles of one surface glue too**, and the genus grows: the sphere with three holes,
glued at the second and the third, is a torus with one hole.  The glued circle is the line
`x = 1/2`, and the subspace is spanned by the class of `dx`, which vanishes there. -/
theorem exists_gluing_threeHoled :
    ∃ G : Gluing threeHoled (threeHoledStandard.order 1) (threeHoledStandard.order 2) oneHoled,
      G.toFun '' (threeHoled.disc (threeHoledStandard.order 1) '' Metric.sphere 0 1) =
          {q : Manifold.FlatTorus 2 | q 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} ∧
        oneHoled.lagrangian = Submodule.span ℝ {Manifold.FlatTorus.windingClassOne ℝ} :=
  ⟨gluing, seam_image, rfl⟩

end Glue

section Transport

variable {S S' T T' : ParametrizedSurface} {s : S.index ≃ S'.index} {a b : S.index}

/-- A homeomorphism which respects the discs carries one surface onto the other. -/
theorem mem_body_iff (h : DiscHomeo s) (x : S.surface.carrier) :
    h.1 x ∈ S'.body ↔ x ∈ S.body := by
  refine not_congr ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := s.surjective i
    exact mem_iUnion.2 ⟨i, z, hz, h.1.injective ((h.2.2 i z (ball_subset_closedBall hz)).trans e)⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨s i, z, hz, (h.2.2 i z (ball_subset_closedBall hz)).symm⟩

/-- The same for the inside of the surface. -/
theorem mem_openBody_iff (h : DiscHomeo s) (x : S.surface.carrier) :
    h.1 x ∈ S'.openBody ↔ x ∈ S.openBody := by
  refine not_congr ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := s.surjective i
    exact mem_iUnion.2 ⟨i, z, hz, h.1.injective ((h.2.2 i z hz).trans e)⟩
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨s i, z, hz, (h.2.2 i z hz).symm⟩

/-- It carries the seam to the seam. -/
theorem seam_iff (h : DiscHomeo s) (c d : S.index) (x y : S.surface.carrier) :
    S'.Seam (s c) (s d) (h.1 x) (h.1 y) ↔ S.Seam c d x y := by
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hw' := sphere_subset_closedBall hw
  have hw'' : -starRingEnd ℂ w ∈ closedBall (0 : ℂ) 1 := by simpa using hw'
  rw [← h.2.2 c w hw', ← h.2.2 d _ hw'', h.1.injective.eq_iff, h.1.injective.eq_iff]

/-- It carries the two caps to the two caps. -/
theorem capRel_iff (h : DiscHomeo s) (x y : S.surface.carrier) :
    S'.CapRel (s a) (s b) (h.1 x) (h.1 y) ↔ S.CapRel a b x y := by
  have key : ∀ (c : S.index) (x : S.surface.carrier),
      h.1 x ∈ S'.disc (s c) '' closedBall 0 1 ↔ x ∈ S.disc c '' closedBall 0 1 := fun c x =>
    exists_congr fun z => and_congr_right fun hz => by
      rw [← h.2.2 c z hz, h.1.injective.eq_iff]
  simp only [CapRel, mem_union, key]

/-- The pinched surfaces correspond. -/
noncomputable def pinchMap (h : DiscHomeo s) : C(S'.Pinched (s a) (s b), S.Pinched a b) where
  toFun := Quot.map h.1.symm fun x y hxy => by
    rw [← capRel_iff h, h.1.apply_symm_apply, h.1.apply_symm_apply]
    exact hxy
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp h.1.symm.continuous)

/-- A gluing of the second surface gives one of the first, if the Lagrangian subspaces correspond. -/
theorem exists_gluing_comp (h : DiscHomeo s)
    (hL : S.lagrangian = S'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (h.1 : C(S.surface.carrier, S'.surface.carrier)))) (G : Gluing S' (s a) (s b) T') :
    ∃ H : Gluing S a b T', ∀ x, H.toFun x = G.toFun (h.1 x) := by
  have hmaps : MapsTo h.1 S.body S'.body := fun x hx => (mem_body_iff h x).2 hx
  have hpinch : ∀ x, pinchMap h (S'.pinch (s a) (s b) (h.1 x)) = S.pinch a b x := fun x =>
    congrArg (Quot.mk _) (h.1.symm_apply_apply x)
  have hdisc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      h.1 (S.disc (s.symm (G.keep j)) z) = S'.disc (G.keep j) z := fun j z hz => by
    rw [h.2.2 _ z hz, s.apply_symm_apply]
  refine ⟨⟨fun e => G.ne (congrArg s e), fun j => s.symm (G.keep j),
    s.symm.injective.comp G.injective_keep, ?_, fun x => G.toFun (h.1 x),
    G.continuousOn_toFun.comp h.1.continuous.continuousOn hmaps, ?_, fun x hx y hy => ?_,
    fun j w hw => ?_, fun φ z hz hc hφ => ?_, (pinchMap h).comp G.collapse, fun x hx => ?_,
    fun j z hz => ?_, ?_⟩, fun _ => rfl⟩
  · ext i
    have hi : s i ∈ range G.keep ↔ s i ∈ ({s a, s b}ᶜ : Set S'.index) := by rw [G.range_keep]
    simp only [mem_range, mem_compl_iff, mem_insert_iff, mem_singleton_iff, s.injective.eq_iff]
      at hi ⊢
    rw [← hi]
    exact exists_congr fun j => s.symm_apply_eq
  · rw [← G.image_body]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hmaps hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := h.1.surjective y
      exact ⟨x, (mem_body_iff h x).1 hy, rfl⟩
  · rw [G.toFun_eq_iff _ (hmaps hx) _ (hmaps hy), seam_iff, seam_iff, h.1.injective.eq_iff]
  · rw [← G.toFun_disc j w hw, hdisc j w (sphere_subset_closedBall hw)]
  · exact G.preserves (h.1 ∘ φ) z ((mem_openBody_iff h _).2 hz) (h.1.continuous.continuousAt.comp hc)
      (hφ.comp_homeomorph hc h.2.1)
  · exact (congrArg (pinchMap h) (G.collapse_toFun _ (hmaps hx))).trans (hpinch x)
  · refine (congrArg (pinchMap h) (G.collapse_disc j z hz)).trans ?_
    rw [← hdisc j z hz]
    exact hpinch _
  · -- the pull-back along the map of the pinched surfaces carries one condition to the other
    let q : C(S.Pinched a b, S'.Pinched (s a) (s b)) :=
      ⟨Quot.map h.1 fun x y hxy => (capRel_iff h x y).2 hxy,
        continuous_quot_lift _ (continuous_quot_mk.comp h.1.continuous)⟩
    have hq : q.comp (pinchMap h) = ContinuousMap.id _ := ContinuousMap.ext fun y => by
      obtain ⟨x, rfl⟩ := Quot.exists_rep y
      exact congrArg (Quot.mk _) (h.1.apply_symm_apply x)
    have hq' : q.comp (S.pinch a b) =
        (S'.pinch (s a) (s b)).comp (h.1 : C(S.surface.carrier, S'.surface.carrier)) := rfl
    have hp : ((pinchMap h).comp (S'.pinch (s a) (s b))).comp
        (h.1 : C(S.surface.carrier, S'.surface.carrier)) = S.pinch a b := ContinuousMap.ext hpinch
    rw [G.lagrangian_eq, singularCohomologyB.map_comp, Submodule.map_comp]
    refine congrArg _ (le_antisymm (fun c hc => ?_) ?_)
    · refine ⟨singularCohomologyB.map ℝ ℝ 1 q c, ?_, ?_⟩
      · change singularCohomologyB.map ℝ ℝ 1 (S.pinch a b) (singularCohomologyB.map ℝ ℝ 1 q c) ∈
          S.lagrangian
        rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hq',
          singularCohomologyB.map_comp, hL]
        exact ⟨_, hc, rfl⟩
      · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hq, singularCohomologyB.map_id,
          LinearMap.id_apply]
    · rintro _ ⟨c, hc, rfl⟩
      change singularCohomologyB.map ℝ ℝ 1 (S.pinch a b) c ∈ S.lagrangian at hc
      rw [← hp, singularCohomologyB.map_comp, hL] at hc
      obtain ⟨l, hl, e⟩ := hc
      have e' := (FurtherTheory.ParametrizedMorphism.map_bijective h.1).1 e
      change singularCohomologyB.map ℝ ℝ 1 (S'.pinch (s a) (s b))
        (singularCohomologyB.map ℝ ℝ 1 (pinchMap h) c) ∈ S'.lagrangian
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← e']
      exact hl

/-- **Gluing extends to homeomorphisms**: if `h` respects discs and Lagrangian subspaces, the two
surfaces which are glued from corresponding circles are carried to each other by a homeomorphism
which is `h` on the surface. -/
theorem gluing_extends (h : DiscHomeo s)
    (hL : S.lagrangian = S'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (h.1 : C(S.surface.carrier, S'.surface.carrier)))) (G : Gluing S a b T)
    (G' : Gluing S' (s a) (s b) T') :
    ∃ (t : T.index ≃ T'.index) (k : DiscHomeo t),
      (∀ x ∈ S.body, k.1 (G.toFun x) = G'.toFun (h.1 x)) ∧
      T.lagrangian = T'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        (k.1 : C(T.surface.carrier, T'.surface.carrier))) := by
  obtain ⟨H, hH⟩ := exists_gluing_comp h hL G'
  obtain ⟨t, k, -, hk, -, hkL⟩ := gluing_unique G H
  exact ⟨t, k, fun x hx => (hk x hx).trans (hH x), hkL⟩

end Transport

section Twist

open Surface.Planar (turn turn_of_le turn_of_ge)

/-- A turn of the annulus `1 ≤ |z - 10| ≤ 2`. -/
noncomputable def farTwist : (holes 1).surface.carrier ≃ₜ (holes 1).surface.carrier :=
  turnMap 10 (2 * Real.pi) 1 2

/-- It is a twist about the circle of radius `3/2` about `10`. -/
theorem isTwistAlong_farTwist : (holes 1).IsTwistAlong
    ((fun z : ℂ => StereoSphere.model ((10 + z : ℂ) : OnePoint ℂ)) '' Metric.sphere 0 (3 / 2))
    farTwist := by
  have hval : ∀ u : ℂ, farTwist (StereoSphere.model (u : OnePoint ℂ)) =
      StereoSphere.model (turn 10 (2 * Real.pi) 1 2 u : OnePoint ℂ) := sphereMap_model _
  refine ⟨fun z => StereoSphere.model ((10 + z : ℂ) : OnePoint ℂ),
    (StereoSphere.model.continuous.comp
      (OnePoint.continuous_coe.comp (continuous_const.add continuous_id))).continuousOn,
    (StereoSphere.model.injective.comp
      (OnePoint.coe_injective.comp (add_right_injective (10 : ℂ)))).injOn,
    fun z _ => ?_, fun z hz => ?_, rfl, fun z _ => ?_, fun x hx => ?_⟩
  · exact (preservesOrientationAt_model (10 + z)).comp_right (g := fun w : ℂ => 10 + w)
      (isOrientationPreservingAt_add_left 10 z)
  · intro h
    obtain ⟨k, w, hw, e⟩ := mem_iUnion.1 h
    have e' := OnePoint.coe_injective (StereoSphere.model.injective e)
    have hz2 : ‖z‖ ≤ 2 := by simpa using hz.1
    rw [mem_closedBall_zero_iff] at hw
    fin_cases k
    simp at e'
    have h10 : ‖(10 : ℂ)‖ ≤ ‖w / 2‖ + ‖z‖ := by
      rw [show (10 : ℂ) = w / 2 - z by linear_combination -e']
      exact norm_sub_le _ _
    norm_num at h10
    linarith
  · rw [hval]
    congr 2
    simp only [turn, add_sub_cancel_left, sub_zero, zero_add]
  · obtain ⟨y, rfl⟩ := StereoSphere.model.surjective x
    induction y using OnePoint.rec with
    | infty => exact sphereMap_infty _
    | coe u =>
      rw [hval]
      congr 2
      by_cases h2 : 2 ≤ ‖u - 10‖
      · exact turn_of_ge (by norm_num) h2
      · have h1 : ‖u - 10‖ ≤ 1 := by
          by_contra h1
          exact hx ⟨u - 10, ⟨by simpa using (not_le.1 h2).le, by simpa using (not_le.1 h1).le⟩,
            congrArg (fun v : ℂ => StereoSphere.model (v : OnePoint ℂ)) (add_sub_cancel 10 u)⟩
        rw [turn_of_le (by norm_num) h1, exp_two_pi]
        ring

/-- It turns the middle circle by a half turn. -/
theorem farTwist_value : farTwist (StereoSphere.model ((23 / 2 : ℂ) : OnePoint ℂ)) =
    StereoSphere.model ((17 / 2 : ℂ) : OnePoint ℂ) := by
  refine (sphereMap_model _ _).trans ?_
  congr 2
  change turn 10 (2 * Real.pi) 1 2 (23 / 2) = _
  have hp : Surface.Planar.profile 1 2 ‖(23 / 2 : ℂ) - 10‖ = 1 / 2 := by
    norm_num [Surface.Planar.profile]
  rw [turn, hp, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I]
  norm_num

/-- The identity is not a twist. -/
theorem not_isTwistAlong_refl (T : ParametrizedSurface) (c : Set T.surface.carrier) :
    ¬ T.IsTwistAlong c (Homeomorph.refl _) := by
  rintro ⟨φ, -, hinj, -, -, -, h, -⟩
  have hm : ∀ z : ℂ, ‖z‖ = 3 / 2 → z ∈ closedBall (0 : ℂ) 2 \ ball 0 1 := fun z hz => by
    simp [hz]; norm_num
  have hv : turn 0 (2 * Real.pi) 1 2 (3 / 2) = (-3 / 2 : ℂ) := by
    have hp : Surface.Planar.profile 1 2 ‖(3 / 2 : ℂ) - 0‖ = 1 / 2 := by
      norm_num [Surface.Planar.profile]
    rw [turn, hp, show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi by push_cast; ring,
      Complex.exp_pi_mul_I]
    norm_num
  have e := h (3 / 2) (hm _ (by norm_num))
  rw [hv] at e
  have e' := hinj (hm _ (by norm_num)) (hm _ (by norm_num)) e
  norm_num at e'

open FurtherTheory.SMoveTorus Manifold.FlatTorus in
/-- Every Dehn twist about the line `y = 1/2` of the torus pulls `dx` back to `dx + dy` and `dy` to
itself: its class does not depend on the annulus. -/
theorem map_twist_torus {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (ht : oneHoled.IsTwistAlong (coordinateLine 1) h) :
    singularCohomologyB.map ℝ ℝ 1 (h : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        (windingClassOne ℝ) = windingClassOne ℝ + windingClassTwo ℝ ∧
      singularCohomologyB.map ℝ ℝ 1 (h : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        (windingClassTwo ℝ) = windingClassTwo ℝ := by
  obtain ⟨H, h0, h1, -⟩ := BordismPresentation.ModularFunctor.isotopic_of_isTwistAlong
    (segment_image ▸ isTwistAlong_longitude) ht
  have hh : (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).Homotopic h :=
    ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩
  rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
    ((BordismPresentation.ModularFunctor.homotopic_bandShear _ _).trans hh)]
  exact ⟨map_dehnTwist_windingClassOne ℝ, map_dehnTwist_windingClassTwo ℝ⟩

open FurtherTheory.SMoveTorus Manifold.FlatTorus in
/-- **Twists turn one way**: there is one about this line, and its inverse is none. -/
theorem exists_twist_torus : ∃ h, oneHoled.IsTwistAlong (coordinateLine 1) h ∧
    ¬ oneHoled.IsTwistAlong (coordinateLine 1) h.symm := by
  have ht : oneHoled.IsTwistAlong (coordinateLine 1) longitudeTwist :=
    segment_image ▸ isTwistAlong_longitude
  refine ⟨_, ht, fun hs => ?_⟩
  have h1 := congrArg (singularCohomologyB.map ℝ ℝ 1
    (longitudeTwist : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)))
    (map_twist_torus (h := longitudeTwist.symm) hs).1
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, map_add, (map_twist_torus ht).1,
    (map_twist_torus ht).2, show (longitudeTwist.symm :
      C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).comp longitudeTwist = ContinuousMap.id _ from
        ContinuousMap.ext longitudeTwist.symm_apply_apply, singularCohomologyB.map_id] at h1
  have h2 := congrArg (periodTwo ℝ) h1
  norm_num [periodTwo_windingClassOne, periodTwo_windingClassTwo] at h2

end Twist

end BordismB.ParametrizedGluingSanity
