/-
Embeddings into unions of tagged pieces split over the parts.
-/
import Canon.Lemmas.FactorizationHomology.Properties.Lift
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Selections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedCubes

/-!
# Selections for unions of tagged pieces

An embedding into a disjoint union of tagged unions splits its source over the parts, and one
with image in a part factors through it.  A disjoint union is split exactly when its parts are.

See more: Ayala–Francis, *Factorization homology of topological manifolds*, proof of Lemma 2.16.

## Main results

* `FieldTheoryResults.DefectTriple.TaggedCubes.hasSelections_points`
* `FieldTheoryResults.DefectTriple.TaggedCubes.isSplit_iff_of_isDisjointUnion`
-/

open CategoryTheory Set Topology InfinityCat FactorizationHomology ChainFactorization
open FactorizationHomology.CubeDeformation

noncomputable section

namespace FieldTheoryResults.DefectTriple.TaggedCubes

variable {d n : ℕ} {ι : Type} [Finite ι] (M : ι → TaggedCubes d n)

/-- All cubes of a family, numbered. -/
def sumEquiv : (Σ i, Fin (M i).toMarked.card) ≃ Fin (Nat.card (Σ i, Fin (M i).toMarked.card)) :=
  Finite.equivFin _

/-- The union of a family. -/
def sumObj : TaggedCubes d n :=
  ⟨⟨Nat.card (Σ i, Fin (M i).toMarked.card),
    fun c => (M ((sumEquiv M).symm c).1).toMarked.marked ((sumEquiv M).symm c).2⟩,
    fun c => (M ((sumEquiv M).symm c).1).split ((sumEquiv M).symm c).2⟩

theorem marked_sumObj (i : ι) (c : Fin (M i).toMarked.card) :
    (sumObj M).toMarked.marked (sumEquiv M ⟨i, c⟩) = (M i).toMarked.marked c :=
  congrArg (fun p : Σ i, Fin (M i).toMarked.card => (M p.1).toMarked.marked p.2) ((sumEquiv M).symm_apply_apply ⟨i, c⟩)

theorem split_sumObj (i : ι) (c : Fin (M i).toMarked.card) :
    (sumObj M).split (sumEquiv M ⟨i, c⟩) = (M i).split c :=
  congrArg (fun p : Σ i, Fin (M i).toMarked.card => (M p.1).split p.2) ((sumEquiv M).symm_apply_apply ⟨i, c⟩)

/-- A part inside the union. -/
abbrev sumIncl (i : ι) : M i ⟶ sumObj M :=
  inclOf (sumEquiv M) (marked_sumObj M) (split_sumObj M) i

/-- The union is a disjoint union. -/
theorem isDisjointUnion_sumIncl : IsDisjointUnion (points d n) M (sumObj M) (sumIncl M) :=
  isDisjointUnion_inclOf _ _ _

variable {M} {A : TaggedCubes d n}

/-- Having image in a part is a condition on the cubes hit. -/
theorem range_subset_sumIncl_iff (f : A ⟶ sumObj M) (i : ι) :
    range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i)) ↔
      ∀ c, ((sumEquiv M).symm (target f.1.1 c)).1 = i := by
  refine ⟨fun h c => ?_, fun h => ?_⟩
  · obtain ⟨⟨a, z⟩, ha⟩ := h ⟨(c, origin), rfl⟩
    have e : sumEquiv M ⟨i, a⟩ = target f.1.1 c := congrArg Prod.fst ha
    exact (congrArg (fun t => ((sumEquiv M).symm t).1) e.symm).trans
      (congrArg Sigma.fst ((sumEquiv M).symm_apply_apply ⟨i, a⟩))
  · rintro _ ⟨⟨c, y⟩, rfl⟩
    obtain ⟨⟨j, a⟩, ha⟩ := (sumEquiv M).surjective (target f.1.1 c)
    obtain rfl : j = i := by
      have := h c
      rwa [← ha, Equiv.symm_apply_apply] at this
    exact ⟨(a, (f.1.1.map (c, y)).2),
      Prod.ext (ha.trans (fst_map_eq_target f.1.1 c y).symm) rfl⟩

/-- An embedding with image in a part, as an embedding in the part. -/
def sumLift (f : A ⟶ sumObj M) (i : ι)
    (hf : range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i))) : A ⟶ M i :=
  have he := (Emb1.isUnion_inclCubes (sumEquiv M)).hasSmoothInverse i
  have hr : range f.1.1.map ⊆ range (Emb1.inclCubes (n := n) (sumEquiv M) i).map := hf
  have hc : (Emb1.inclCubes (sumEquiv M) i).comp (Emb1.lift he f.1.1 hr) = f.1.1 :=
    Emb1.comp_lift he f.1.1 hr
  ⟨⟨Emb1.lift he f.1.1 hr, by
    have hm := fun q => DFunLike.congr_fun (congrArg Emb1.map hc) q
    refine ⟨fun q => ?_, fun q hq t => ?_⟩
    · refine ((sumIncl M i).1.2.1 _).symm.trans ?_
      refine Iff.trans ?_ (f.1.2.1 q)
      exact iff_of_eq (congrArg (fun x => x ∈ (sumObj M).toMarked.submanifold) (hm q))
    · have hp := DFunLike.congr_fun (congrArg Emb1.path hc) (q, t)
      change (1 : GLn n) * _ = _ at hp
      rw [one_mul] at hp
      exact hp ▸ f.1.2.2 q hq t⟩, fun c h => by
    have ht : target f.1.1 c = sumEquiv M ⟨i, target (Emb1.lift he f.1.1 hr) c⟩ :=
      (congrArg (fun k => target k c) hc).symm.trans rfl
    obtain ⟨h₁, h₂⟩ := f.2 c (ht ▸ (split_sumObj M i _).trans h)
    exact ⟨h₁, h₂.trans (ht ▸ marked_sumObj M i _)⟩⟩

/-- The lift followed by the inclusion is the embedding. -/
theorem sumLift_comp (f : A ⟶ sumObj M) (i : ι)
    (hf : range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i))) :
    sumLift f i hf ≫ sumIncl M i = f :=
  Subtype.ext (Subtype.ext
    (Emb1.comp_lift ((Emb1.isUnion_inclCubes (sumEquiv M)).hasSmoothInverse i) f.1.1 hf))

/-- The embeddings in a part are embedded in those in the union. -/
theorem isEmbedding_comp_sumIncl (i : ι) :
    IsEmbedding fun g : A ⟶ M i => g ≫ sumIncl M i := by
  let R := {f : A ⟶ sumObj M //
    range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i))}
  have hmem : ∀ g : A ⟶ M i, range ((points d n).map (g ≫ sumIncl M i)) ⊆
      range ((points d n).map (sumIncl M i)) := fun g => by
    rintro _ ⟨p, rfl⟩
    exact ⟨(points d n).map g p, ((points d n).map_comp_apply g (sumIncl M i) p).symm⟩
  let H : (A ⟶ M i) ≃ₜ R :=
    { toFun := fun g => ⟨g ≫ sumIncl M i, hmem g⟩
      invFun := fun f => sumLift f.1 i f.2
      left_inv := fun g => Subtype.ext (Subtype.ext
        (Emb1.comp_left_injective (sumIncl M i).1.1
          (congrArg (fun k : A ⟶ sumObj M => k.1.1) (sumLift_comp (g ≫ sumIncl M i) i (hmem g)))))
      right_inv := fun f => Subtype.ext (sumLift_comp f.1 i f.2)
      continuous_toFun := ((continuous_comp A (M i) (sumObj M)).comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (Emb1.continuous_lift _ _ (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val)) fun f => f.2) _) _ }
  exact IsEmbedding.subtypeVal.comp H.isEmbedding

/-- Two disjoint unions of a family are isomorphic over the parts. -/
theorem exists_iso_sumObj {S : TaggedCubes d n} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion (points d n) M S inc) :
    ∃ φ : sumObj M ≅ S, ∀ i, sumIncl M i ≫ φ.hom = inc i := by
  have h₀ := isDisjointUnion_sumIncl M
  obtain ⟨u, hu⟩ := h₀.2.2.2.2 S inc h.1 h.2.1
  obtain ⟨v, hv⟩ := h.2.2.2.2 _ (sumIncl M) h₀.1 h₀.2.1
  exact ⟨⟨u, v, h₀.hom_ext fun i => by rw [← Category.assoc, hu, hv, Category.comp_id],
    h.hom_ext fun i => by rw [← Category.assoc, hv, hu, Category.comp_id]⟩, hu⟩

/-- A union mapping to a split one is split. -/
theorem isSplit_of_hom {B : TaggedCubes d n} (f : A ⟶ B) (hB : IsSplit B) : IsSplit A :=
  fun c => (f.2 c (hB _)).1

/-- **A disjoint union is split exactly when its parts are.** -/
theorem isSplit_iff_of_isDisjointUnion {S : TaggedCubes d n} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion (points d n) M S inc) : IsSplit S ↔ ∀ i, IsSplit (M i) := by
  refine ⟨fun hS i => isSplit_of_hom (inc i) hS, fun hM => ?_⟩
  obtain ⟨φ, -⟩ := exists_iso_sumObj h
  refine isSplit_of_hom φ.inv fun c => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := (sumEquiv M).surjective c
  exact (split_sumObj M i a).trans (hM i a)

/-- The cubes landing in a part. -/
theorem isClopen_range_subset_sumIncl (i : ι) :
    IsClopen {f : A ⟶ sumObj M |
      range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i))} := by
  have e : {f : A ⟶ sumObj M |
      range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i))} =
      (fun f : A ⟶ sumObj M => fun c => target f.1.1 c) ⁻¹'
        {t | ∀ c, ((sumEquiv M).symm (t c)).1 = i} :=
    Set.ext fun f => range_subset_sumIncl_iff f i
  rw [e]
  exact (isClopen_discrete _).preimage (continuous_pi fun c => (continuous_target c).comp
    (continuous_subtype_val.comp continuous_subtype_val))

/-- An embedding into the union splits its source over the parts. -/
theorem exists_decomposition_sumObj (f : A ⟶ sumObj M) :
    ∃ (M' : ι → TaggedCubes d n) (inc' : ∀ i, M' i ⟶ A),
      IsDisjointUnion (points d n) M' A inc' ∧
        ∀ i, range ((points d n).map (inc' i ≫ f)) ⊆ range ((points d n).map (sumIncl M i)) := by
  classical
  let p : Fin A.toMarked.card → ι := fun c => ((sumEquiv M).symm (target f.1.1 c)).1
  let idx : ∀ i, Fin (Fintype.card {c // p c = i}) → Fin A.toMarked.card :=
    fun i c => ((Fintype.equivFin {c // p c = i}).symm c).1
  let M' : ι → TaggedCubes d n := fun i =>
    ⟨⟨Fintype.card {c // p c = i}, fun c => A.toMarked.marked (idx i c)⟩,
      fun c => A.split (idx i c)⟩
  let e : (Σ i, Fin (M' i).toMarked.card) ≃ Fin A.toMarked.card :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {c // p c = i}).symm).trans
      (Equiv.sigmaFiberEquiv p)
  refine ⟨M', inclOf (M := M') (S := A) e (fun _ _ => rfl) (fun _ _ => rfl),
    isDisjointUnion_inclOf (M := M') (S := A) e _ _, fun i => ?_⟩
  refine (range_subset_sumIncl_iff _ i).2 fun c => ?_
  refine (congrArg (fun t => ((sumEquiv M).symm t).1)
    (target_comp_marked (inclOf (M := M') (S := A) e (fun _ _ => rfl) (fun _ _ => rfl) i).1
      f.1 c)).trans ?_
  exact ((Fintype.equivFin {c // p c = i}).symm c).2

variable (d n) in
/-- **Embeddings of tagged unions have selections.** -/
theorem hasSelections_points : HasSelections (points d n) := by
  have hpre : ∀ {ι : Type} [Finite ι] {M : ι → TaggedCubes d n} {S : TaggedCubes d n}
      {inc : ∀ i, M i ⟶ S} (φ : sumObj M ≅ S), (∀ i, sumIncl M i ≫ φ.hom = inc i) →
      ∀ (i : ι) {A : TaggedCubes d n} (f : A ⟶ S),
        range ((points d n).map f) ⊆ range ((points d n).map (inc i)) ↔
          range ((points d n).map (f ≫ φ.inv)) ⊆ range ((points d n).map (sumIncl M i)) := by
    intro ι _ M S inc φ hφ i A f
    rw [← hφ i, range_map_comp', range_map_comp']
    have hb := bijective_map_iso (U := points d n) φ
    have hinv : ∀ x, (points d n).map φ.hom ((points d n).map φ.inv x) = x := fun x => by
      rw [← (points d n).map_comp_apply, φ.inv_hom_id, (points d n).map_id_apply]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := h hx
      exact hb.1 (hyx.trans (hinv x).symm) ▸ hy
    · intro h x hx
      exact ⟨_, h ⟨x, hx, rfl⟩, hinv x⟩
  refine
    { injective_map := fun f => f.1.1.injective_map
      exists_isDisjointUnion := fun ι _ M => ⟨_, _, isDisjointUnion_sumIncl M⟩
      isEmbedding_comp := fun {ι} _ {M S inc} h i A => ?_
      exists_comp_eq := fun {ι} _ {M S inc} h i {A} f hf => ?_
      isClopen_range_subset := fun {ι} _ {M S inc} h i A => ?_
      exists_decomposition := fun {ι} _ {M S inc} h {Z} f => ?_ }
  · obtain ⟨φ, hφ⟩ := exists_iso_sumObj h
    let H : (A ⟶ sumObj M) ≃ₜ (A ⟶ S) :=
      { toFun := fun f => f ≫ φ.hom
        invFun := fun f => f ≫ φ.inv
        left_inv := fun f => by simp
        right_inv := fun f => by simp
        continuous_toFun := (continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)
        continuous_invFun := (continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const) }
    convert H.isEmbedding.comp (isEmbedding_comp_sumIncl (A := A) (M := M) i) using 1
    funext g
    exact ((congrArg (g ≫ ·) (hφ i)).symm.trans (Category.assoc _ _ _).symm)
  · obtain ⟨φ, hφ⟩ := exists_iso_sumObj h
    refine ⟨sumLift (f ≫ φ.inv) i ((hpre φ hφ i f).1 hf), ?_⟩
    exact (congrArg (_ ≫ ·) (hφ i)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ.hom) (sumLift_comp _ i _)).trans (by simp)))
  · obtain ⟨φ, hφ⟩ := exists_iso_sumObj h
    rw [show {f : A ⟶ S | range ((points d n).map f) ⊆ range ((points d n).map (inc i))} =
      (fun f : A ⟶ S => f ≫ φ.inv) ⁻¹' {f : A ⟶ sumObj M |
        range ((points d n).map f) ⊆ range ((points d n).map (sumIncl M i))} from
      Set.ext fun f => hpre φ hφ i f]
    exact (isClopen_range_subset_sumIncl i).preimage
      ((continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const))
  · obtain ⟨φ, hφ⟩ := exists_iso_sumObj h
    obtain ⟨M', inc', h', hr⟩ := exists_decomposition_sumObj (f ≫ φ.inv)
    refine ⟨M', inc', h', fun i => (hpre φ hφ i (inc' i ≫ f)).2 ?_⟩
    rw [Category.assoc]
    exact hr i

end FieldTheoryResults.DefectTriple.TaggedCubes

end
