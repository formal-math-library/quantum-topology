/-
The members of a morphism of finite families of manifolds.
-/
import Canon.FactorizationHomology.Models.DiskEdges
import Canon.HomologyTheories.Proofs.Model.Openness

/-!
# Morphisms of families of manifolds, member by member

A morphism of families of manifolds is the same as a map of index sets together with continuous
injections of the kept members with disjoint images, one for each kept member; the openness of
these injections gives the embedding condition.

* `HomologyTheories.exists_hom_of_members`: injections with disjoint images make a morphism.
* `HomologyTheories.hom_ext`: a morphism is determined by its index map and its members.
* `HomologyTheories.continuous_member`: the members depend continuously on the morphism.
-/

universe u v

open CategoryTheory TopologicalSpace Topology FactorizationHomology
open FactorizationHomology.MfldOp.Fam (memberMap)

namespace HomologyTheories

variable {n : ℕ} {X Y : MfldOp.Fam.{u} n}

/-- The inclusion of a member in the pointed union of a family is an open embedding. -/
theorem isOpenEmbedding_memberMap (X : MfldOp.Fam.{u} n) (i : Fin X.1) :
    IsOpenEmbedding (memberMap X i) :=
  IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk

/-- Two points of members that are equal in the pointed union lie in the same member. -/
theorem memberMap_eq_iff {i i' : Fin X.1} {x : X.2 i} {x' : X.2 i'} :
    memberMap X i x = memberMap X i' x' ↔ i = i' ∧ x ≍ x' := by
  simp [memberMap]

/-- A morphism of families is injective on the points that it keeps. -/
theorem eq_of_map_eq_memberMap (f : X ⟶ Y) {p p' : X.pointed} {j : Fin Y.1} {y : Y.2 j}
    (hp : f.1.2 p = memberMap Y j y) (hp' : f.1.2 p' = memberMap Y j y) : p = p' :=
  MfldOp.Fam.hom_injOn f ⟨_, hp.symm⟩ ⟨_, hp'.symm⟩ (hp.trans hp'.symm)

/-- Two distinct members with the same target have disjoint images. -/
theorem disjoint_range_member (f : X ⟶ Y) {i i' : Fin X.1} (hii' : i ≠ i') {j : Fin Y.1}
    {g : X.2 i → Y.2 j} {g' : X.2 i' → Y.2 j}
    (hg : ∀ x, f.1.2 (memberMap X i x) = memberMap Y j (g x))
    (hg' : ∀ x, f.1.2 (memberMap X i' x) = memberMap Y j (g' x)) :
    Disjoint (Set.range g) (Set.range g') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨x', hx⟩
  exact hii' (memberMap_eq_iff.1
    (eq_of_map_eq_memberMap f (hg x) ((hg' x').trans (congrArg _ hx)))).1

/-- A morphism of families is determined by its index map and its values on the members. -/
theorem hom_ext {f f' : X ⟶ Y} (h₁ : f.1.1 = f'.1.1)
    (h₂ : ∀ i x, f.1.2 (memberMap X i x) = f'.1.2 (memberMap X i x)) : f = f' :=
  Subtype.ext <| Prod.ext h₁ <| ContinuousMap.ext fun p => by
    rcases p with ⟨i, x⟩ | u
    · exact h₂ i x
    · exact (MfldOp.Fam.hom_apply_inr f u).trans (MfldOp.Fam.hom_apply_inr f' u).symm

/-- A map of index sets and, for every kept member, a continuous injection into the member of
its index, with disjoint images for distinct members with one target, make a morphism of
families. -/
theorem exists_hom_of_members (α : Fin X.1 → Option (Fin Y.1))
    (g : ∀ i j, α i = some j → C(X.2 i, Y.2 j))
    (hinj : ∀ i j h, Function.Injective (g i j h))
    (hdisj : ∀ i i' j h h', i ≠ i' → Disjoint (Set.range (g i j h)) (Set.range (g i' j h'))) :
    ∃ f : X ⟶ Y, f.1.1 = α ∧
      ∀ i j h x, f.1.2 (memberMap X i x) = memberMap Y j (g i j h x) := by
  classical
  let φ : X.pointed → Y.pointed := Sum.elim (fun p =>
    if h : ∃ j, α p.1 = some j then memberMap Y h.choose (g p.1 h.choose h.choose_spec p.2)
    else Sum.inr PUnit.unit) fun _ => Sum.inr PUnit.unit
  have hφ : ∀ i j (h : α i = some j) x, φ (memberMap X i x) = memberMap Y j (g i j h x) := by
    intro i j h x
    have he : ∃ j, α i = some j := ⟨j, h⟩
    have hj : j = he.choose := by
      simpa only [h, Option.some.injEq] using he.choose_spec
    subst hj
    simp [φ, memberMap, he]
  have hnone : ∀ i x, α i = none → φ (memberMap X i x) = Sum.inr PUnit.unit := by
    intro i x h
    simp [φ, memberMap, h]
  have hc : Continuous φ := by
    refine continuous_sum_dom.2 ⟨continuous_sigma fun i => ?_, continuous_const⟩
    cases h : α i with
    | none =>
      exact continuous_const.congr fun x => (hnone i x h).symm
    | some j =>
      exact ((isOpenEmbedding_memberMap Y j).continuous.comp (g i j h).continuous).congr
        fun x => (hφ i j h x).symm
  have hover : ∀ p, Y.indexPt (φ p) = (X.indexPt p).bind α := by
    rintro (⟨i, x⟩ | _)
    · change Y.indexPt (φ (memberMap X i x)) = α i
      cases h : α i with
      | none => rw [hnone i x h]; rfl
      | some j => rw [hφ i j h x]; rfl
    · rfl
  let T : Set Y.pointed := Set.range (Sum.inl : Y.total → Y.pointed)
  -- the points that are kept
  have hkept : ∀ p, φ p ∈ T → ∃ i j, ∃ h : α i = some j, ∃ x, p = memberMap X i x := by
    rintro (⟨i, x⟩ | _) hp
    · cases h : α i with
      | none =>
        obtain ⟨y, hy⟩ := hp
        exact absurd (hy.trans (hnone i x h)) Sum.inl_ne_inr
      | some j => exact ⟨i, j, h, x, rfl⟩
    · obtain ⟨y, hy⟩ := hp
      exact absurd hy Sum.inl_ne_inr
  have hemb : IsEmbedding (T.restrictPreimage φ) := by
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap hc.restrictPreimage ?_ ?_).isEmbedding
    · rintro ⟨p, hp⟩ ⟨p', hp'⟩ hpp
      have hv : φ p = φ p' := congrArg Subtype.val hpp
      obtain ⟨i, j, h, x, rfl⟩ := hkept p hp
      obtain ⟨i', j', h', x', rfl⟩ := hkept p' hp'
      rw [hφ i j h, hφ i' j' h', memberMap_eq_iff] at hv
      obtain ⟨rfl, hv⟩ := hv
      by_cases hi : i = i'
      · subst hi
        exact Subtype.ext (congrArg (memberMap X i) (hinj i j h (eq_of_heq hv)))
      · exact absurd ⟨x', (eq_of_heq hv).symm⟩
          (Set.disjoint_left.1 (hdisj i i' j h h' hi) ⟨x, rfl⟩)
    · intro W hW
      have hW' : IsOpen (Subtype.val '' W) :=
        ((isOpen_range_inl.preimage hc).isOpenEmbedding_subtypeVal).isOpenMap W hW
      refine (IsInducing.subtypeVal (t := T)).isOpen_iff.2
        ⟨⋃ i, ⋃ j, ⋃ h : α i = some j, memberMap Y j '' (g i j h '' (memberMap X i ⁻¹'
          (Subtype.val '' W))), ?_, ?_⟩
      · exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun h =>
          (isOpenEmbedding_memberMap Y j).isOpenMap _
            ((isOpenEmbedding_of_injective (X.2 i).2 (Y.2 j).2 (g i j h).continuous
              (hinj i j h)).isOpenMap _
                (hW'.preimage (isOpenEmbedding_memberMap X i).continuous))
      · ext q
        simp only [Set.mem_preimage, Set.mem_iUnion]
        constructor
        · rintro ⟨i, j, h, _, ⟨x, ⟨w, hw, hwx⟩, rfl⟩, hq⟩
          refine ⟨w, hw, Subtype.ext ?_⟩
          change φ w.1 = q.1
          rw [hwx, hφ i j h, hq]
        · rintro ⟨⟨p, hp⟩, hpW, rfl⟩
          obtain ⟨i, j, h, x, rfl⟩ := hkept p hp
          exact ⟨i, j, h, g i j h x, ⟨x, ⟨⟨_, hp⟩, hpW, rfl⟩, rfl⟩, (hφ i j h x).symm⟩
  exact ⟨⟨(α, ⟨φ, hc⟩), hover, hemb⟩, rfl, hφ⟩

/-- The member of a morphism of families at given indices depends continuously on the
morphism. -/
theorem continuous_member {T : Type v} [TopologicalSpace T] {F : T → (X ⟶ Y)}
    (hF : Continuous F) {i : Fin X.1} {j : Fin Y.1} {G : T → C(X.2 i, Y.2 j)}
    (hG : ∀ t x, (F t).1.2 (memberMap X i x) = memberMap Y j (G t x)) : Continuous G := by
  have : LocallyCompactSpace X.pointed := MfldOp.Fam.locallyCompactSpace_pointed X
  refine ContinuousMap.continuous_of_continuous_uncurry G ?_
  refine (isOpenEmbedding_memberMap Y j).isInducing.continuous_iff.2 ?_
  exact (continuous_eval.comp ((((MfldOp.Fam.continuous_hom_map X Y).comp hF).comp
    continuous_fst).prodMk ((isOpenEmbedding_memberMap X i).continuous.comp
      continuous_snd))).congr fun p => hG p.1 p.2

end HomologyTheories
