import Canon.FactorizationHomology.MfldOperad
import Canon.FactorizationHomology.Manifold.Sanity

/-!
# Disjoint unions of the members of a family along a map of pointed sets

For a finite family `X` of finitary manifolds with `k` members and a map of pointed sets
`α : ⟨k⟩ → ⟨l⟩`, the family `MfldOp.Fam.push X α` has `l` members: the member of index `j` is
the disjoint union of the members of `X` whose index is sent to `j`.  The morphism
`MfldOp.Fam.pushHom X α` from `X` to `push X α` lies over `α`, and every morphism out of `X`
whose index map factors through `α` factors uniquely through it
(`MfldOp.Fam.existsUnique_pushHom_comp_eq`).
-/

namespace FactorizationHomology

universe u

open CategoryTheory Topology

namespace MfldOp.Fam

variable {n : ℕ}

/-- The only point of the pointed disjoint union of a family that has no index is the base
point. -/
theorem eq_inr_of_indexPt_eq_none (Z : MfldOp.Fam.{u} n) {y : Z.pointed}
    (h : Z.indexPt y = none) : y = Sum.inr PUnit.unit := by
  rcases y with y | y
  · exact absurd h (by simp [indexPt])
  · rfl

/-- The family obtained from a family `X = (M_i)_{i < k}` and a map of pointed sets
`α : ⟨k⟩ → ⟨l⟩`: its member of index `j` is the disjoint union of the `M_i` with `α i = j`. -/
def push (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) : MfldOp.Fam.{u} n :=
  ⟨l, fun j => ⟨TopCat.of (Σ i : {i : Fin X.1 // α i = some j}, X.2 i),
    isFinitaryManifold_sigma fun i => (X.2 i).2⟩⟩

/-- The point of the pointed disjoint union of `push X α` that a point `x` of the member `M i`
is sent to, given the value `o` of `α` at `i`: the point `x` of the summand `M i` of the member
of index `j` if `o = some j`, and the base point if `o = none`. -/
def pushPt (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) (i : Fin X.1)
    (o : Option (Fin l)) (h : α i = o) (x : X.2 i) : (push X α).pointed :=
  match o, h with
  | some j, h => Sum.inl ⟨j, ⟨⟨i, h⟩, x⟩⟩
  | none, _ => Sum.inr PUnit.unit

/-- The map that sends a point of a member to its point of the pointed disjoint union of
`push X α` is continuous. -/
theorem continuous_pushPt (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (i : Fin X.1) (o : Option (Fin l)) (h : α i = o) : Continuous (pushPt X α i o h) := by
  rcases o with _ | j
  · exact continuous_const
  · have h1 : Continuous fun x : X.2 i =>
        (⟨⟨i, h⟩, x⟩ : Σ i : {i : Fin X.1 // α i = some j}, X.2 i) :=
      continuous_sigmaMk (σ := fun i : {i : Fin X.1 // α i = some j} => (X.2 i : Type u))
        (i := ⟨i, h⟩)
    have h2 : Continuous fun y : (Σ i : {i : Fin X.1 // α i = some j}, X.2 i) =>
        (⟨j, y⟩ : (push X α).total) :=
      continuous_sigmaMk (σ := fun j => ((push X α).2 j : Type u)) (i := j)
    exact continuous_inl.comp (h2.comp h1)

/-- The map of pointed disjoint unions underlying the morphism from `X` to `push X α`. -/
def pushMap (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) :
    C(X.pointed, (push X α).pointed) :=
  ⟨Sum.elim (fun p : X.total => pushPt X α p.1 (α p.1) rfl p.2) fun _ => Sum.inr PUnit.unit,
    Continuous.sumElim
      (continuous_sigma (σ := fun i => (X.2 i : Type u))
        fun i => continuous_pushPt X α i (α i) rfl) continuous_const⟩

/-- The map of pointed disjoint unions from `push X α` back to `X` that sends a point of a
summand `M i` of a member to itself. -/
def pullMap (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) :
    C((push X α).pointed, X.pointed) :=
  ⟨Sum.elim (fun q : (push X α).total => Sum.inl (⟨q.2.1.1, q.2.2⟩ : X.total))
      fun _ => Sum.inr PUnit.unit,
    Continuous.sumElim
      (continuous_sigma (σ := fun j => ((push X α).2 j : Type u)) fun j =>
        continuous_sigma (σ := fun i : {i : Fin X.1 // α i = some j} => (X.2 i : Type u))
          fun i => continuous_inl.comp
            (continuous_sigmaMk (σ := fun i => (X.2 i : Type u)) (i := i.1)))
      continuous_const⟩

/-- The index of the image of a point of the member `M i` is the value of `α` at `i`. -/
theorem indexPt_pushPt (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (i : Fin X.1) (o : Option (Fin l)) (h : α i = o) (x : X.2 i) :
    (push X α).indexPt (pushPt X α i o h x) = o := by
  rcases o with _ | j <;> rfl

/-- The map back to `X` sends the image of a point of a member, when it is not the base
point, to this point. -/
theorem pullMap_pushPt (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (i : Fin X.1) (o : Option (Fin l)) (h : α i = o) (x : X.2 i)
    (hx : pushPt X α i o h x ∈ Set.range (Sum.inl : (push X α).total → (push X α).pointed)) :
    pullMap X α (pushPt X α i o h x) = Sum.inl ⟨i, x⟩ := by
  rcases o with _ | j
  · obtain ⟨y, hy⟩ := hx
    exact (Sum.inl_ne_inr hy).elim
  · rfl

/-- The morphism from a family `X = (M_i)_{i < k}` to the family `push X α` over a map of
pointed sets `α : ⟨k⟩ → ⟨l⟩`: it sends the member `M i` to the base point if `α i` is the base
point, and identically onto the summand `M i` of the member of index `α i` otherwise. -/
def pushHom (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) : X ⟶ push X α :=
  ⟨(α, pushMap X α), fun x => by
      rcases x with ⟨i, x⟩ | x
      · exact indexPt_pushPt X α i (α i) rfl x
      · rfl, by
      refine IsEmbedding.of_comp (pushMap X α).continuous.restrictPreimage
        ((pullMap X α).continuous.comp continuous_subtype_val) ?_
      have h : ((pullMap X α) ∘ Subtype.val) ∘
          (Set.range (Sum.inl : (push X α).total → (push X α).pointed)).restrictPreimage
            (pushMap X α) = Subtype.val := by
        funext p
        obtain ⟨p, hp⟩ := p
        rcases p with ⟨i, x⟩ | x
        · exact pullMap_pushPt X α i (α i) rfl x hp
        · obtain ⟨y, hy⟩ := hp
          exact (Sum.inl_ne_inr hy).elim
      rw [h]
      exact IsEmbedding.subtypeVal⟩

/-- The index map of the morphism from `X` to `push X α` is `α`. -/
theorem index_pushHom (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) :
    Hom.index (pushHom X α) = α :=
  rfl

/-- The morphism from `X` to `push X α` sends a point `x` of a member `M i` with `α i = j` to
the point `x` of the summand `M i` of the member of index `j`. -/
theorem pushHom_map_apply (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    {i : Fin X.1} {j : Fin l} (h : α i = some j) (x : X.2 i) :
    Hom.map (pushHom X α) (Sum.inl ⟨i, x⟩) = Sum.inl ⟨j, ⟨⟨i, h⟩, x⟩⟩ := by
  have key : ∀ (o : Option (Fin l)) (ho : α i = o),
      pushPt X α i (α i) rfl x = pushPt X α i o ho x := fun o ho => by
    subst ho
    rfl
  exact key (some j) h

/-- The map of pointed disjoint unions underlying the morphism from `X` to `push X α` on a
point of the member `M i`, for any name `o` of the value of `α` at `i`. -/
theorem pushMap_inl (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) {i : Fin X.1}
    (o : Option (Fin l)) (ho : α i = o) (x : X.2 i) :
    pushMap X α (Sum.inl ⟨i, x⟩) = pushPt X α i o ho x := by
  subst ho
  rfl

/-- The map back to `X` is a section of the map of pointed disjoint unions from `X` to
`push X α`. -/
theorem pushMap_pullMap (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (q : (push X α).pointed) : pushMap X α (pullMap X α q) = q := by
  rcases q with ⟨j, ⟨i, h⟩, x⟩ | q
  · exact pushMap_inl X α (some j) h x
  · rfl

/-- The morphism from `X` to `push X α` is a coCartesian lift of `α`: a morphism `g` from `X` to
a family `Z` whose index map is `β ∘ α` is the composite of the morphism from `X` to `push X α`
and exactly one morphism from `push X α` to `Z` with index map `β`.  So the morphisms from
`push X α` over `β` are the morphisms from `X` over `β ∘ α`: the members of `push X α`, which
are the disjoint unions of the members of `X` along `α`, are the tensor products. -/
theorem existsUnique_pushHom_comp_eq (X : MfldOp.Fam.{u} n) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) {Z : MfldOp.Fam.{u} n} (β : Fin l → Option (Fin Z.1))
    (g : X ⟶ Z) (hg : ∀ i, Hom.index g i = (α i).bind β) :
    ∃! g' : push X α ⟶ Z, Hom.index g' = β ∧ pushHom X α ≫ g' = g := by
  have hpull : IsEmbedding (pullMap X α) :=
    Function.LeftInverse.isEmbedding (pushMap_pullMap X α) (pushMap X α).continuous
      (pullMap X α).continuous
  have hcomp : ∀ p : X.pointed, Hom.map g (pullMap X α (pushMap X α p)) = Hom.map g p := by
    rintro (⟨i, x⟩ | p)
    · rcases hα : α i with _ | j
      · rw [pushMap_inl X α none hα x]
        have hi : Hom.index g i = none := by rw [hg, hα]; rfl
        exact (eq_inr_of_indexPt_eq_none Z (g.2.1 (Sum.inr PUnit.unit))).trans
          (eq_inr_of_indexPt_eq_none Z ((g.2.1 (Sum.inl ⟨i, x⟩)).trans hi)).symm
      · rw [pushMap_inl X α (some j) hα x]
        rfl
    · rfl
  have hidx : ∀ q : (push X α).pointed,
      Z.indexPt (Hom.map g (pullMap X α q)) = ((push X α).indexPt q).bind β := by
    rintro (⟨j, ⟨i, h⟩, x⟩ | q)
    · refine (g.2.1 (Sum.inl ⟨i, x⟩)).trans ?_
      change Hom.index g i = β j
      rw [hg, h]
      rfl
    · exact g.2.1 (Sum.inr q)
  refine ⟨⟨(β, (Hom.map g).comp (pullMap X α)), hidx, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact g.2.2.comp (hpull.restrictPreimage _)
  · refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext hcomp))
    exact (hg i).symm
  · rintro g'' ⟨h1, h2⟩
    refine Subtype.ext (Prod.ext h1 (ContinuousMap.ext fun q => ?_))
    change Hom.map g'' q = Hom.map g (pullMap X α q)
    rw [← h2]
    change Hom.map g'' q = Hom.map g'' (pushMap X α (pullMap X α q))
    rw [pushMap_pullMap]

end MfldOp.Fam

end FactorizationHomology
