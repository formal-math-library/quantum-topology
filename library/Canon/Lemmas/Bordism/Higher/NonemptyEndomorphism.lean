import Canon.Bordism.Higher.Structured
import Canon.HigherCat.InvertibleTheory
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# A non-empty 1-morphism from the empty manifold is not invertible

In bordisms cut along two directions, a family at a level with a single interval in the second
direction is empty as soon as it is empty over one parameter.  Hence being empty is constant on
the path components of the 1-morphisms, and a 1-morphism that is not empty and has an empty
source is not invertible: in a composite of two 1-morphisms both factors are parts of the
composite, which cannot be an identity of the empty manifold.

## Main results

* `HigherBord.PBordSimplex.M_eq_empty_of_spatial_two`: the statement about families.
* `HigherBord.not_isInvertible_cellLine_of_nonempty`: the statement about 1-morphisms.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat

namespace HigherBord

/-- A family of bordisms cut along two directions with a single interval in the second one is
empty if one of its pullbacks along maps of vertex sets is.  A point over the first or the last
interval of the first direction spreads over that interval and the second box direction; without
such points the family stays in a compact part of the first direction. -/
theorem PBordSimplex.M_eq_empty_of_spatial_two {r n l m : ℕ} {k : Fin (1 + 1) → ℕ}
    (hk : k 1 = 0) (σ : PBordSimplex r n (1 + 1) k l) (f : Fin (m + 1) → Fin (l + 1))
    (h : (σ.spatial f).M = ∅) : σ.M = ∅ := by
  have single : ∀ j : Fin (k 0 + 1), ∀ x ∈ σ.M,
      ¬ ((σ.I 0).a j x.2.2 < x.2.1 0 ∧ x.2.1 0 < (σ.I 0).b j x.2.2) := by
    intro j x hx hbetween
    let k' : Fin (1 + 1) → ℕ := fun _ => 0
    let g : ∀ i : Fin (1 + 1), Fin (k' i + 1) →o Fin (k i + 1) := fun i =>
      OrderHom.const _ (if hi : i = 0 then hi ▸ j else 0)
    have hg0 : ∀ t, g 0 t = j := fun t => by simp [g]
    have hmem : x ∈ (σ.reindex g).M := by
      refine ⟨hx, fun i => ?_⟩
      fin_cases i
      · change (σ.I 0).a (g 0 0) x.2.2 < x.2.1 0 ∧ x.2.1 0 < (σ.I 0).b (g 0 _) x.2.2
        rw [hg0, hg0]
        exact hbetween
      · have hb := σ.subset_box x hx 1
        have h0 : ∀ t : Fin (k 1 + 1), t = 0 := fun t => Fin.ext (by have := t.2; omega)
        change (σ.I 1).a (g 1 0) x.2.2 < x.2.1 1 ∧ x.2.1 1 < (σ.I 1).b (g 1 _) x.2.2
        rw [h0 (g 1 0), h0 (g 1 (Fin.last (k' 1)))]
        rw [h0 (Fin.last (k 1))] at hb
        exact hb
    have hempty : ((σ.reindex g).spatial f).M = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have hy' : y ∈ (σ.spatial f).M := hy.1
      rw [h] at hy'
      exact hy'
    have := ((σ.reindex g).spatial_M_eq_empty_iff (Nat.succ_pos _) rfl f).1 hempty
    exact (this ▸ hmem : x ∈ (∅ : Set (Total r (1 + 1) l)))
  refine σ.eq_empty_of_spatial_eq_empty 1 (fun x hx => ⟨0, ?_⟩) (fun x hx i' hi' => ?_) f h
  · have hb := σ.subset_box x hx 1
    have h0 : Fin.last (k 1) = 0 := Fin.ext (by simp [hk])
    rw [h0] at hb
    exact ⟨hb.1.le, hb.2.le⟩
  · obtain rfl : i' = 0 := Fin.ext (by
      have : (i' : ℕ) < 1 := hi'
      simp only [Fin.val_zero]
      omega)
    have hb := σ.subset_box x hx 0
    constructor
    · by_contra hlt
      exact single 0 x hx ⟨hb.1, not_le.1 hlt⟩
    · by_contra hlt
      exact single (Fin.last _) x hx ⟨not_le.1 hlt, hb.2⟩

section Invertible

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

/-- At a level with a single interval in the second direction, a pullback of a tuple of
structured bordisms along a map of vertex sets is empty exactly when the tuple is. -/
theorem StableStrTuple.spatial_eq_empty_iff_two {l m : ℕ} {k : Fin (1 + 1) → ℕ} (hk : k 1 = 0)
    (p : StableStrTuple F E n (1 + 1) 1 k l) (f : Fin (m + 1) → Fin (l + 1)) :
    (p.spatial f).1.2 0 = ∅ ↔ p.1.2 0 = ∅ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨r, hr⟩, -⟩ := p.2
    obtain ⟨σ, -, hG⟩ := hr 0
    have hG' : (σ.spatial f).graphInf = ∅ := by
      rw [σ.graphInf_spatial f, hG]
      exact h
    have h1 : (σ.toPBordSimplex.spatial f).M = ∅ := by
      have := (σ.spatial f).image_graphInf
      rw [hG', Set.image_empty] at this
      exact Set.image_eq_empty.1 this.symm
    have h2 := σ.toPBordSimplex.M_eq_empty_of_spatial_two hk f h1
    have h3 := σ.image_graphInf
    rw [h2, Set.image_empty, Set.image_eq_empty, hG] at h3
    exact h3
  · change GraphInf.map f ⁻¹' p.1.2 0 = ∅
    rw [h]
    rfl

/-- Along a path of 1-morphisms being empty is constant. -/
theorem eq_empty_iff_of_eqvGen
    {u v : ((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) _⦋1⦌) _⦋0⦌}
    (h : Relation.EqvGen SSet.π₀Rel u v) : u.1.2 0 = ∅ ↔ v.1.2 0 = ∅ := by
  induction h with
  | rel u v e =>
    obtain ⟨e⟩ := e
    have hs := fun f : Fin (0 + 1) → Fin (1 + 1) => StableStrTuple.spatial_eq_empty_iff_two
      (k := fun i => ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌) i).len) rfl e.edge f
    exact (iff_of_eq (congrArg (fun w => w.1.2 0 = ∅) e.src_eq)).symm.trans
      (((hs (SimplexCategory.δ 1).toOrderHom).trans (hs (SimplexCategory.δ 0).toOrderHom).symm).trans
        (iff_of_eq (congrArg (fun w => w.1.2 0 = ∅) e.tgt_eq)))
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two points of a space of arrows in one path component have both an empty or both a non-empty
1-morphism. -/
theorem eq_empty_iff_of_π₀_mk_eq
    {x y : ((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) _⦋0⦌) _⦋0⦌}
    {p q : (mapSpace (NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) x y) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    ((hoPullback.fst _ _).app (op ⦋0⦌) p).1.2 0 = ∅ ↔
      ((hoPullback.fst _ _).app (op ⦋0⦌) q).1.2 0 = ∅ := by
  refine eq_empty_iff_of_eqvGen ((SSet.π₀.mk_eq_mk_iff _ _).1 ?_)
  have h' := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h
  exact (SSet.mapπ₀_mk _ _).symm.trans (h'.trans (SSet.mapπ₀_mk _ _))

/-- A composable pair of 1-morphisms whose composite is empty is empty: the composite keeps the
whole box. -/
theorem inter_box_δ_one (t : ((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) _⦋2⦌) _⦋0⦌)
    (h : (((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))).δ 1).app (op ⦋0⦌) t).1.2 0 = ∅) :
    t.1.2 0 = ∅ := by
  obtain ⟨⟨r, hr⟩, -⟩ := t.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  rw [← hG] at hz
  obtain ⟨x, hx, hxz⟩ : z.1.1 ∈ Total.toInf '' σ.M := σ.image_graphInf ▸ ⟨z, hz, rfl⟩
  have hbox : z.1.1.2 ∈ boxFamily t.1.1 := by
    rw [← hI, ← hxz]
    exact σ.subset_box x hx
  rw [hG] at hz
  have hmem : z ∈ (((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))).δ 1).app
      (op ⦋0⦌) t).1.2 0 := by
    refine ⟨hz, fun i => ?_⟩
    fin_cases i
    · exact hbox 0
    · exact hbox 1
  rw [h] at hmem
  exact hmem

/-- A 1-morphism of bordisms cut along two directions that is not empty and whose source is
empty is not invertible. -/
theorem not_isInvertible_cellLine_of_nonempty
    (e : ((NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) _⦋1⦌) _⦋0⦌)
    (he : (e.1.2 0).Nonempty)
    (hs : (edgeSource (NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) e).1.2 0 = ∅) :
    ¬ IsInvertible (NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))) e := by
  rintro ⟨⟨g, t, h1, -, h3⟩, -⟩
  let L := NUpleSimplicialSpace.cellLine 1 ((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ))
  have ht := eq_empty_iff_of_π₀_mk_eq h1
  have ht' := eq_empty_iff_of_π₀_mk_eq h3
  let T := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have hfirst : (hoPullback.fst _ _).app (op ⦋0⦌)
      ((compSpace.first L _ _ _).app (op ⦋0⦌) t) = (L.δ 2).app (op ⦋0⦌) T :=
    congrArg (fun φ : compSpace L _ _ _ ⟶ L _⦋1⦌ => φ.app (op ⦋0⦌) t)
      (show compSpace.first L _ _ _ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ L.δ 2 by
        unfold compSpace.first
        exact hoPullback.map_fst _ _ _ _ _)
  have hcomp : (hoPullback.fst _ _).app (op ⦋0⦌)
      ((compSpace.composite L _ _ _).app (op ⦋0⦌) t) = (L.δ 1).app (op ⦋0⦌) T :=
    congrArg (fun φ : compSpace L _ _ _ ⟶ L _⦋1⦌ => φ.app (op ⦋0⦌) t)
      (show compSpace.composite L _ _ _ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ L.δ 1 by
        unfold compSpace.composite
        exact hoPullback.map_fst _ _ _ _ _)
  have hedge : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.ofEdge L e) = e := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [hoPullback.lift_fst, SSet.yonedaEquiv_const]
  have hid : (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.idPoint L (edgeSource L e)) =
      (L.σ 0).app (op ⦋0⦌) (edgeSource L e) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [hoPullback.lift_fst, SSet.yonedaEquiv_const]
  rw [hfirst, hedge] at ht
  rw [hcomp, hid] at ht'
  have hσ : ((L.σ 0).app (op ⦋0⦌) (edgeSource L e)).1.2 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz => (hs ▸ hz.1 : z ∈ (∅ : Set _))
  have hT : T.1.2 0 = ∅ := inter_box_δ_one T (ht'.2 hσ)
  have hδ : ((L.δ 2).app (op ⦋0⦌) T).1.2 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz => (hT ▸ hz.1 : z ∈ (∅ : Set _))
  exact he.ne_empty (ht.1 hδ)

end Invertible

end HigherBord
