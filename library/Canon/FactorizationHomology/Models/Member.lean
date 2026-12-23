import Canon.FactorizationHomology.Models.PushStrict

/-!
# The members of a finite family of manifolds

For a finite family `x` of manifolds and an index `j`, the one-member family of the member of
index `j` is a retract of `x` in the category of families: there is a morphism from `x` to it
that is the identity on this member and sends the other members to the base point, and a
morphism back that includes the member.

## Main definitions and results

* `FactorizationHomology.MfldOp.Fam.memberHom x j`: the morphism from `x` to the one-member
  family of its member of index `j`, over the map of pointed sets `ρ^j`.
* `FactorizationHomology.MfldOp.Fam.memberIncl x j`: the inclusion of this one-member family.
* `FactorizationHomology.MfldOp.Fam.memberIncl_comp_memberHom`: the member is a retract.
* `FactorizationHomology.MfldOp.Fam.memberHom_comp_memberIncl_comp`: the idempotent of `y`
  given by the member of index `jy` is absorbed by a morphism `f : y ⟶ z` followed by the
  morphism to the member of index `jz` of `z`, when `jy` is the only index that `f` sends to
  `jz`.
* `FactorizationHomology.MfldOp.Fam.hom_ext_memberHom`: a morphism to a family is determined by
  its composites with the morphisms to the members.
* `FactorizationHomology.MfldOp.Fam.isStrictlyCoCartesian_memberHom`: the morphism to a member
  is strictly coCartesian for the functor to pointed finite sets.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite Topology

namespace FactorizationHomology

namespace MfldOp.Fam

variable {n : ℕ}

/-- The family with the `m` members `X i`. -/
abbrev ofFn {m : ℕ} (X : Fin m → Mfld.{u} n) : MfldOp.Fam.{u} n :=
  ⟨m, X⟩

/-- The point of the pointed one-member family of the member of index `j` that a point `p` of
the member of index `i` is sent to: the point `p` itself if `i = j`, the base point
otherwise. -/
def memberPt (x : MfldOp.Fam.{u} n) (j i : Fin x.1) (p : x.2 i) : (singleObj (x.2 j)).pointed :=
  if h : i = j then Sum.inl ⟨0, h ▸ p⟩ else Sum.inr PUnit.unit

/-- A point of the member of index `j` is sent to itself. -/
theorem memberPt_self (x : MfldOp.Fam.{u} n) (j : Fin x.1) (p : x.2 j) :
    memberPt x j j p = Sum.inl ⟨0, p⟩ :=
  dif_pos rfl

/-- A point of a member of index other than `j` is sent to the base point. -/
theorem memberPt_of_ne (x : MfldOp.Fam.{u} n) {j i : Fin x.1} (h : i ≠ j) (p : x.2 i) :
    memberPt x j i p = Sum.inr PUnit.unit :=
  dif_neg h

/-- The map from a member of a family to the pointed one-member family of the member of index
`j` is continuous. -/
theorem continuous_memberPt (x : MfldOp.Fam.{u} n) (j i : Fin x.1) :
    Continuous (memberPt x j i) := by
  by_cases h : i = j
  · subst h
    have h1 : memberPt x i i = fun p => Sum.inl ⟨0, p⟩ := funext fun p => memberPt_self x i p
    rw [h1]
    exact continuous_inl.comp
      (continuous_sigmaMk (σ := fun _ : Fin 1 => (x.2 i : Type u)) (i := 0))
  · have h1 : memberPt x j i = fun _ => Sum.inr PUnit.unit :=
      funext fun p => memberPt_of_ne x h p
    rw [h1]
    exact continuous_const

/-- The map of pointed disjoint unions from a family to the one-member family of its member of
index `j`: the identity on this member, and the other members go to the base point. -/
def toMemberMap (x : MfldOp.Fam.{u} n) (j : Fin x.1) : C(x.pointed, (singleObj (x.2 j)).pointed) :=
  ⟨Sum.elim (fun p : x.total => memberPt x j p.1 p.2) fun _ => Sum.inr PUnit.unit,
    Continuous.sumElim
      (continuous_sigma (σ := fun i => (x.2 i : Type u)) fun i => continuous_memberPt x j i)
      continuous_const⟩

/-- The map of pointed disjoint unions from the one-member family of the member of index `j`
of a family back to the family. -/
def memberInclMap (x : MfldOp.Fam.{u} n) (j : Fin x.1) :
    C((singleObj (x.2 j)).pointed, x.pointed) :=
  ⟨Sum.elim (fun q : (singleObj (x.2 j)).total => Sum.inl (⟨j, q.2⟩ : x.total))
      fun _ => Sum.inr PUnit.unit,
    Continuous.sumElim
      (continuous_sigma (σ := fun _ : Fin 1 => (x.2 j : Type u)) fun _ =>
        continuous_inl.comp (continuous_sigmaMk (σ := fun i => (x.2 i : Type u)) (i := j)))
      continuous_const⟩

/-- The map back from the one-member family of a member is a section of the map to it. -/
theorem toMemberMap_memberInclMap (x : MfldOp.Fam.{u} n) (j : Fin x.1)
    (q : (singleObj (x.2 j)).pointed) : toMemberMap x j (memberInclMap x j q) = q := by
  rcases q with ⟨k, q⟩ | q
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact memberPt_self x j q
  · rfl

/-- The morphism from a family to the one-member family of its member of index `j`: the
identity on this member, and the other members go to the base point. -/
def memberHom (x : MfldOp.Fam.{u} n) (j : Fin x.1) : x ⟶ singleObj (x.2 j) :=
  ⟨(fun i => if i = j then some 0 else none, toMemberMap x j), fun p => by
      rcases p with ⟨i, p⟩ | p
      · change (singleObj (x.2 j)).indexPt (memberPt x j i p) = _
        by_cases h : i = j
        · subst h
          rw [memberPt_self]
          simp [indexPt]
        · rw [memberPt_of_ne x h]
          simp [indexPt, h]
      · rfl, by
      refine IsEmbedding.of_comp (toMemberMap x j).continuous.restrictPreimage
        ((memberInclMap x j).continuous.comp continuous_subtype_val) ?_
      have h : ((memberInclMap x j) ∘ Subtype.val) ∘
          (Set.range (Sum.inl : (singleObj (x.2 j)).total → _)).restrictPreimage
            (toMemberMap x j) = Subtype.val := by
        funext p
        obtain ⟨p, hp⟩ := p
        rcases p with ⟨i, p⟩ | p
        · by_cases h : i = j
          · subst h
            change memberInclMap x i (memberPt x i i p) = _
            rw [memberPt_self]
            rfl
          · obtain ⟨y, hy⟩ := hp
            have : toMemberMap x j (Sum.inl ⟨i, p⟩) = Sum.inr PUnit.unit := memberPt_of_ne x h p
            rw [this] at hy
            exact (Sum.inl_ne_inr hy).elim
        · obtain ⟨y, hy⟩ := hp
          exact (Sum.inl_ne_inr hy).elim
      rw [h]
      exact IsEmbedding.subtypeVal⟩

/-- The total space of a one-member family is homeomorphic to its member. -/
def memberHomeomorph (M : Mfld.{u} n) : (singleObj M).total ≃ₜ (M : Type u) where
  toFun q := q.2
  invFun p := ⟨0, p⟩
  left_inv q := by
    obtain ⟨k, q⟩ := q
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma (σ := fun _ : Fin 1 => (M : Type u)) fun _ => continuous_id
  continuous_invFun := continuous_sigmaMk (σ := fun _ : Fin 1 => (M : Type u)) (i := 0)

/-- The morphism from the one-member family of the member of index `j` of a family `x` to
`x`: the inclusion of this member. -/
def memberIncl (x : MfldOp.Fam.{u} n) (j : Fin x.1) : singleObj (x.2 j) ⟶ x :=
  homOfEmbedding (X := singleObj (x.2 j)) (Y := x) (fun _ => j)
    ⟨fun q => ⟨j, q.2⟩, continuous_sigma (σ := fun _ : Fin 1 => (x.2 j : Type u)) fun _ =>
      continuous_sigmaMk (σ := fun i => (x.2 i : Type u)) (i := j)⟩
    (fun _ => rfl) ((IsEmbedding.sigmaMk (σ := fun i => (x.2 i : Type u)) (i := j)).comp
      (memberHomeomorph (x.2 j)).isEmbedding)

/-- The index map of the morphism to the member of index `j`: it sends `j` to the one index
and every other index to the base point. -/
theorem index_memberHom (x : MfldOp.Fam.{u} n) (j i : Fin x.1) :
    Hom.index (memberHom x j) i = if i = j then some 0 else none :=
  rfl

/-- The member of index `j` is a retract of the family: the inclusion of the member followed by
the morphism to the member is the identity. -/
theorem memberIncl_comp_memberHom (x : MfldOp.Fam.{u} n) (j : Fin x.1) :
    memberIncl x j ≫ memberHom x j = 𝟙 (singleObj (x.2 j)) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun q => ?_))
  · change (some j).bind (fun i => if i = j then some (0 : Fin 1) else none) = some i
    rw [Option.bind_some, if_pos rfl]
    exact congrArg some (Subsingleton.elim _ _)
  · refine Eq.trans ?_ (toMemberMap_memberInclMap x j q)
    rcases q with q | q <;> rfl

/-- Let `f : y ⟶ z` be a morphism of families such that `jy` is the only index of `y` that the
index map of `f` sends to the index `jz` of `z`.  Then `f` followed by the morphism to the
member of index `jz` does not change when it is preceded by the idempotent of `y` that keeps
the member of index `jy` and sends the other members to the base point. -/
theorem memberHom_comp_memberIncl_comp {y z : MfldOp.Fam.{u} n} (f : y ⟶ z) (jy : Fin y.1)
    (jz : Fin z.1) (hf : ∀ i, Hom.index f i = some jz ↔ i = jy) :
    (memberHom y jy ≫ memberIncl y jy) ≫ f ≫ memberHom z jz = f ≫ memberHom z jz := by
  have hne : ∀ i, i ≠ jy → ∀ p : y.2 i,
      toMemberMap z jz (Hom.map f (Sum.inl ⟨i, p⟩)) = Sum.inr PUnit.unit := by
    intro i hi p
    have h1 : z.indexPt (Hom.map f (Sum.inl ⟨i, p⟩)) = Hom.index f i := f.2.1 (Sum.inl ⟨i, p⟩)
    generalize Hom.map f (Sum.inl ⟨i, p⟩) = w at h1
    rcases w with ⟨k, q⟩ | w
    · have hk : k ≠ jz := fun hk => hi ((hf i).1 (h1.symm.trans (congrArg some hk)))
      exact memberPt_of_ne z hk q
    · rfl
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun p => ?_))
  · change ((if i = jy then some (0 : Fin 1) else none).bind fun _ => some jy).bind
      (fun k => (Hom.index f k).bind (fun k => if k = jz then some (0 : Fin 1) else none)) =
        (Hom.index f i).bind (fun k => if k = jz then some (0 : Fin 1) else none)
    by_cases h : i = jy
    · subst h
      rw [if_pos rfl, Option.bind_some, Option.bind_some]
    · rw [if_neg h]
      cases hk : Hom.index f i with
      | none => rfl
      | some k =>
        have hkz : k ≠ jz := fun hkz => h ((hf i).1 (hk.trans (congrArg some hkz)))
        exact (if_neg hkz).symm
  · rcases p with ⟨i, p⟩ | p
    · by_cases h : i = jy
      · subst h
        change toMemberMap z jz (Hom.map f (memberInclMap y i (memberPt y i i p))) = _
        rw [memberPt_self]
        rfl
      · change toMemberMap z jz (Hom.map f (memberInclMap y jy (memberPt y jy i p))) =
          toMemberMap z jz (Hom.map f (Sum.inl ⟨i, p⟩))
        rw [memberPt_of_ne y h, hne i h p]
        have h2 : Hom.map f (Sum.inr PUnit.unit) = Sum.inr PUnit.unit :=
          eq_inr_of_indexPt_eq_none z (f.2.1 (Sum.inr PUnit.unit))
        change toMemberMap z jz (Hom.map f (Sum.inr PUnit.unit)) = _
        rw [h2]
        rfl
    · rfl

/-- A point of the pointed disjoint union of a family is determined by its images in the
pointed one-member families of the members. -/
theorem pointed_ext_toMemberMap (y : MfldOp.Fam.{u} n) (a b : y.pointed)
    (h : ∀ j : Fin y.1, toMemberMap y j a = toMemberMap y j b) : a = b := by
  rcases a with ⟨k, q⟩ | a
  · have h1 : (Sum.inl ⟨0, q⟩ : (singleObj (y.2 k)).pointed) = toMemberMap y k b :=
      (memberPt_self y k q).symm.trans (h k)
    rcases b with ⟨k', q'⟩ | b
    · by_cases hk : k' = k
      · subst hk
        have h2 : (Sum.inl ⟨0, q⟩ : (singleObj (y.2 k')).pointed) = Sum.inl ⟨0, q'⟩ :=
          h1.trans (memberPt_self y k' q')
        have h3 := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h2)).2
        rw [h3]
      · have h2 : (Sum.inl ⟨0, q⟩ : (singleObj (y.2 k)).pointed) = Sum.inr PUnit.unit :=
          h1.trans (memberPt_of_ne y hk q')
        exact absurd h2 Sum.inl_ne_inr
    · exact absurd h1 Sum.inl_ne_inr
  · rcases b with ⟨k', q'⟩ | b
    · have h1 : (Sum.inr PUnit.unit : (singleObj (y.2 k')).pointed) = Sum.inl ⟨0, q'⟩ :=
        (h k').trans (memberPt_self y k' q')
      exact absurd h1 Sum.inr_ne_inl
    · rfl

/-- A morphism of families is determined by its composites with the morphisms from its target
to the one-member families of the members of the target. -/
theorem hom_ext_memberHom {x y : MfldOp.Fam.{u} n} (f g : x ⟶ y)
    (h : ∀ j : Fin y.1, f ≫ memberHom y j = g ≫ memberHom y j) : f = g := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun p => ?_))
  · have h1 : ∀ j : Fin y.1,
        (Hom.index f i).bind (fun k => if k = j then some (0 : Fin 1) else none) =
          (Hom.index g i).bind (fun k => if k = j then some (0 : Fin 1) else none) :=
      fun j => congrArg (fun F : x ⟶ singleObj (y.2 j) => Hom.index F i) (h j)
    change Hom.index f i = Hom.index g i
    cases hf : Hom.index f i with
    | none =>
      cases hg : Hom.index g i with
      | none => rfl
      | some k =>
        have h2 := h1 k
        rw [hf, hg, Option.bind_some, if_pos rfl] at h2
        exact absurd h2 (by simp)
    | some k =>
      have h2 := h1 k
      rw [hf, Option.bind_some, if_pos rfl] at h2
      cases hg : Hom.index g i with
      | none =>
        rw [hg] at h2
        exact absurd h2 (by simp)
      | some k' =>
        rw [hg, Option.bind_some] at h2
        by_cases hk : k' = k
        · rw [hk]
        · rw [if_neg hk] at h2
          exact absurd h2 (by simp)
  · exact pointed_ext_toMemberMap y _ _ fun j =>
      congrArg (fun F : x ⟶ singleObj (y.2 j) => Hom.map F p) (h j)

/-- A morphism out of a family that sends all members but the one of index `j` to the base
point does not change when it is preceded by the idempotent of the member of index `j`. -/
theorem memberHom_comp_memberIncl_comp_of_index_eq_none {x z : MfldOp.Fam.{u} n} (f : x ⟶ z)
    (j : Fin x.1) (hf : ∀ i, i ≠ j → Hom.index f i = none) :
    (memberHom x j ≫ memberIncl x j) ≫ f = f := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun p => ?_))
  · change ((if i = j then some (0 : Fin 1) else none).bind fun _ => some j).bind
      (Hom.index f) = Hom.index f i
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, Option.bind_some, Option.bind_some]
    · rw [if_neg h, hf i h]
      rfl
  · rcases p with ⟨i, p⟩ | p
    · by_cases h : i = j
      · subst h
        change Hom.map f (memberInclMap x i (memberPt x i i p)) = _
        rw [memberPt_self]
        rfl
      · change Hom.map f (memberInclMap x j (memberPt x j i p)) = Hom.map f (Sum.inl ⟨i, p⟩)
        rw [memberPt_of_ne x h]
        have h1 : z.indexPt (Hom.map f (Sum.inl ⟨i, p⟩)) = none :=
          (f.2.1 (Sum.inl ⟨i, p⟩)).trans (hf i h)
        rw [eq_inr_of_indexPt_eq_none z h1]
        exact eq_inr_of_indexPt_eq_none z (f.2.1 (Sum.inr PUnit.unit))
    · rfl

/-- The morphism from a family to the one-member family of its member of index `j` is strictly
coCartesian for the functor to pointed finite sets: a continuous family of morphisms out of
the family that sends all members but the one of index `j` to the base point is the composite
of this morphism and a unique continuous family of morphisms out of the member. -/
theorem isStrictlyCoCartesian_memberHom (x : MfldOp.Fam.{u} n) (j : Fin x.1) :
    CoherentNerve.IsStrictlyCoCartesian (indexFunctor.{u} n) (memberHom x j) := by
  intro Z β d w hw
  have hidx : ∀ t i, Hom.index (simplexMap w t) i =
      (if i = j then some (0 : Fin 1) else none).bind β := fun t i =>
    congrFun ((over_indexFunctor_iff _ w).1 hw t) i
  refine ⟨CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl x j) d) w, ⟨?_, ?_⟩, ?_⟩
  · refine (over_indexFunctor_iff β _).2 fun t => ?_
    rw [simplexMap_sComp, simplexMap_constSimplex]
    funext i
    change (some j).bind (Hom.index (simplexMap w t)) = β i
    rw [Option.bind_some, hidx t j, if_pos rfl]
    exact congrArg β (Subsingleton.elim (α := Fin 1) _ _)
  · refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [simplexMap_sComp, simplexMap_constSimplex, simplexMap_sComp, simplexMap_constSimplex,
      ← Category.assoc]
    refine memberHom_comp_memberIncl_comp_of_index_eq_none (simplexMap w t) j fun i hi => ?_
    rw [hidx t i, if_neg hi]
    rfl
  · rintro y ⟨-, hy2⟩
    refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
    rw [← hy2, simplexMap_sComp, simplexMap_constSimplex, simplexMap_sComp,
      simplexMap_constSimplex, ← Category.assoc, memberIncl_comp_memberHom, Category.id_comp]

/-! ### Continuous families of morphisms -/

/-- The absorption of the idempotent of a member, for a continuous family of morphisms: if `jy`
is the only index that the morphisms of a simplex `w` of a mapping object send to `jz`, then
`w` followed by the morphism to the member of index `jz` does not change when it is preceded
by the idempotent of the member of index `jy`. -/
theorem sComp_memberHom_absorb {y z : MfldOp.Fam.{u} n} {d : SimplexCategoryᵒᵖ}
    (w : (sHom y z).obj d) (jy : Fin y.1) (jz : Fin z.1)
    (hw : ∀ t i, Hom.index (simplexMap w t) i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (memberHom y jy ≫ memberIncl y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) d) := by
  refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
  rw [simplexMap_sComp, simplexMap_sComp, simplexMap_constSimplex, simplexMap_constSimplex]
  exact memberHom_comp_memberIncl_comp (simplexMap w t) jy jz (hw t)

/-- A simplex of a mapping object of the simplicial category of families is determined by its
composites with the morphisms from the target to its members. -/
theorem sHom_ext_memberHom {x y : MfldOp.Fam.{u} n} {d : SimplexCategoryᵒᵖ}
    (w w' : (sHom x y).obj d)
    (h : ∀ j : Fin y.1, CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom y j) d) =
      CoherentNerve.sComp w' (CoherentNerve.constSimplex (memberHom y j) d)) : w = w' := by
  refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
  refine hom_ext_memberHom _ _ fun j => ?_
  have h1 := congrArg (fun z => simplexMap z t) (h j)
  simp only [simplexMap_sComp, simplexMap_constSimplex] at h1
  exact h1

end MfldOp.Fam

end FactorizationHomology
