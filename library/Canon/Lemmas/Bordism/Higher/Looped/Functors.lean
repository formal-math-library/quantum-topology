import Canon.Lemmas.Bordism.Higher.LoopedEmptyBoundary
import Canon.Lemmas.Bordism.Higher.Looped.Tuples

/-!
# Cells with empty boundary and bordisms cut along one direction

The cells of multi-index `(1, …, 1, K)` with empty boundary of the bordisms cut along `1 + k`
directions are, up to a natural homotopy, the bordisms cut along one direction: these are held
at height `0` in `k` new directions, and such cells are folded back.

## Main definitions

* `HigherBord.PBordGamma.emptySlice k`: the `Γ`-object of these cells.
* `HigherBord.PBordGamma.heightGamma k`, `HigherBord.PBordGamma.foldSlice k`: the two maps.
* `HigherBord.PBordGamma.mixHomotopy k`: the homotopy from the identity to the composite.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherBord

variable {k l l' d d' : ℕ}

/-- The multi-index `(1, …, 1, K)` has in the last direction the length of `K`. -/
theorem len_loopIndex_lastDir (k : ℕ) (K : Fin 1 → SimplexCategory) :
    (loopIndex k K (lastDir k)).len = (K 0).len :=
  congrArg SimplexCategory.len (loopIndex_addNat k K 0)

/-- A map of multi-indices `(1, …, 1, K)` is the identity in the first `k` directions. -/
theorem val_loopIndexMap_of_lt :
    ∀ (k : ℕ) {n : ℕ} {K K' : Fin n → SimplexCategory} (f : K ⟶ K') (i : Fin (n + k)),
      (i : ℕ) < k → ∀ x, (((loopIndexMap k f i).toOrderHom x : Fin _) : ℕ) = x
  | 0, _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, _, _, ⟨0, _⟩, _, _ => rfl
  | k + 1, _, _, _, f, ⟨v + 1, hv⟩, hi, x =>
      val_loopIndexMap_of_lt k f ⟨v, Nat.lt_of_succ_lt_succ hv⟩ (Nat.lt_of_succ_lt_succ hi) x

/-- A map of multi-indices `(1, …, 1, K)` continues with the map of `K`. -/
theorem val_loopIndexMap_addNat :
    ∀ (k : ℕ) {n : ℕ} {K K' : Fin n → SimplexCategory} (f : K ⟶ K') (j : Fin n)
      (x : Fin ((loopIndex k K (Fin.addNat j k)).len + 1)) (y : Fin ((K j).len + 1)),
      (x : ℕ) = y →
        (((loopIndexMap k f (Fin.addNat j k)).toOrderHom x : Fin _) : ℕ) = (f j).toOrderHom y
  | 0, _, _, _, f, j, x, y, h => by
    obtain rfl : x = y := Fin.ext h
    rfl
  | k + 1, _, _, _, f, j, x, y, h => val_loopIndexMap_addNat k f j x y h

/-- The intervals on either side of `0` in `k` new directions, and given intervals in the
last. -/
noncomputable def heightIntervals (K : Fin 1 → SimplexCategory) (I : IntSimplex (K 0).len l)
    (i : Fin (1 + k)) : IntSimplex (loopIndex k K i).len l :=
  if h : (i : ℕ) < k then (IntSimplex.gap 1 l).reindex (castHom (len_loopIndex_of_lt k K i h))
  else I.reindex (castHom (by rw [eq_lastDir_of_not_lt h, len_loopIndex_lastDir k K]))

/-- The new intervals in the first `k` directions. -/
theorem heightIntervals_of_lt (K : Fin 1 → SimplexCategory) (I : IntSimplex (K 0).len l)
    (i : Fin (1 + k)) (h : (i : ℕ) < k) :
    heightIntervals K I i =
      (IntSimplex.gap 1 l).reindex (castHom (len_loopIndex_of_lt k K i h)) :=
  dif_pos h

/-- The intervals in the last direction are kept. -/
theorem heightIntervals_lastDir (K : Fin 1 → SimplexCategory) (I : IntSimplex (K 0).len l) :
    heightIntervals (k := k) K I (lastDir k) =
      I.reindex (castHom (len_loopIndex_lastDir k K)) :=
  dif_neg (lastDir_not_lt k)

/-- The new intervals contain no `0` and span it. -/
theorem heightIntervals_avoid (K : Fin 1 → SimplexCategory) (I : IntSimplex (K 0).len l)
    (i : Fin (1 + k)) (h : (i : ℕ) < k) (s : ExtSimplex l) :
    ((heightIntervals K I i).a 0 s < 0 ∧
      0 < (heightIntervals K I i).b (Fin.last _) s) ∧
    ∀ j, ¬((heightIntervals K I i).a j s ≤ 0 ∧ 0 ≤ (heightIntervals K I i).b j s) := by
  rw [heightIntervals_of_lt K I i h]
  refine ⟨by simp [IntSimplex.gap], fun j => ?_⟩
  rw [IntSimplex.reindex_a, IntSimplex.reindex_b]
  by_cases hj : castHom (len_loopIndex_of_lt k K i h) j = 0 <;>
    simp [IntSimplex.gap, hj]

/-- The image of a preimage along a map of vertex sets under a map that keeps the parameter and
commutes with it is the preimage of the image. -/
theorem image_preimage_map (f : Fin (l' + 1) → Fin (l + 1))
    {F : TotalInf d l → TotalInf d' l} {G : TotalInf d l' → TotalInf d' l'}
    (h : ∀ y, TotalInf.map f (G y) = F (TotalInf.map f y)) (hF : ∀ x, (F x).2.2 = x.2.2)
    (hG : ∀ y, (G y).2.2 = y.2.2) (X : Set (TotalInf d l)) :
    G '' (TotalInf.map f ⁻¹' X) = TotalInf.map f ⁻¹' (F '' X) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, (h y).symm⟩
  · rintro ⟨x, hx, hxz⟩
    have hy : TotalInf.map f (x.1, x.2.1, z.2.2) = x :=
      Prod.ext rfl (Prod.ext rfl ((congrArg (fun w => w.2.2) hxz).symm.trans (hF x)))
    refine ⟨(x.1, x.2.1, z.2.2), show _ ∈ X from hy.symm ▸ hx, ?_⟩
    have e : TotalInf.map f (G (x.1, x.2.1, z.2.2)) = TotalInf.map f z := by rw [h, hy, hxz]
    exact Prod.ext (congrArg (fun w : TotalInf d' l => w.1) e)
      (Prod.ext (congrArg (fun w : TotalInf d' l => w.2.1) e) (hG _))

/-- The image of the part of a set over a box is the part of the image over a box that
corresponds to it. -/
theorem image_inter_box {F : TotalInf d l → TotalInf d' l}
    {B : Set ((Fin d → ℝ) × ExtSimplex l)} {B' : Set ((Fin d' → ℝ) × ExtSimplex l)}
    {X : Set (TotalInf d l)} (h : ∀ x ∈ X, ((F x).2 ∈ B' ↔ x.2 ∈ B)) :
    F '' (X ∩ Prod.snd ⁻¹' B) = F '' X ∩ Prod.snd ⁻¹' B' := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h x hx).2 hB⟩
  · rintro ⟨⟨x, hx, rfl⟩, hB⟩
    exact ⟨x, ⟨hx, (h x hx).1 hB⟩, rfl⟩

/-- The weight depends only on the first and the last interval. -/
theorem IntSimplex.weight_reindex {a b : ℕ} (I : IntSimplex a l) (g : Fin (b + 1) →o Fin (a + 1))
    (h0 : g 0 = 0) (h1 : g (Fin.last b) = Fin.last a) : (I.reindex g).weight = I.weight := by
  funext s
  simp only [IntSimplex.weight, IntSimplex.reindex_a, IntSimplex.reindex_b, h0, h1]

/-- Selection in the last direction after reading at `(1, …, 1, K)`. -/
theorem reindex_castHom_loopIndexMap {K K' : Fin 1 → SimplexCategory} (g : K ⟶ K')
    (I : IntSimplex (K' 0).len l) :
    (I.reindex (castHom (len_loopIndex_lastDir k K'))).reindex
        (loopIndexMap k g (lastDir k)).toOrderHom =
      (I.reindex (g 0).toOrderHom).reindex (castHom (len_loopIndex_lastDir k K)) := by
  rw [← IntSimplex.reindex_comp, ← IntSimplex.reindex_comp]
  congr 1
  ext x
  exact val_loopIndexMap_addNat k g 0 x _ rfl

/-- Selection in the last direction before reading at `K`. -/
theorem reindex_loopIndexMap_castHom {K K' : Fin 1 → SimplexCategory} (g : K ⟶ K')
    (I : IntSimplex (loopIndex k K' (lastDir k)).len l) :
    (I.reindex (loopIndexMap k g (lastDir k)).toOrderHom).reindex
        (castHom (len_loopIndex_lastDir k K).symm) =
      (I.reindex (castHom (len_loopIndex_lastDir k K').symm)).reindex (g 0).toOrderHom := by
  rw [← IntSimplex.reindex_comp, ← IntSimplex.reindex_comp]
  congr 1
  ext x
  exact val_loopIndexMap_addNat k g 0 _ x rfl

/-- The outer end points of selected intervals in the last direction. -/
theorem ends_reindex_loopIndexMap {K K' : Fin 1 → SimplexCategory} (g : K ⟶ K')
    (I : IntSimplex (loopIndex k K' (lastDir k)).len l) (s : ExtSimplex l) :
    ((I.reindex (castHom (len_loopIndex_lastDir k K').symm)).reindex (g 0).toOrderHom).a 0 s =
        (I.reindex (loopIndexMap k g (lastDir k)).toOrderHom).a 0 s ∧
      ((I.reindex (castHom (len_loopIndex_lastDir k K').symm)).reindex (g 0).toOrderHom).b
          (Fin.last _) s =
        (I.reindex (loopIndexMap k g (lastDir k)).toOrderHom).b (Fin.last _) s := by
  rw [← reindex_loopIndexMap_castHom g I, IntSimplex.reindex_a, IntSimplex.reindex_b,
    castHom_zero, castHom_last]
  exact ⟨rfl, rfl⟩

namespace PBordGamma

/-- The cells of multi-index `(1, …, 1, K)` with empty boundary of the tuples of bordisms cut
along `1 + k` directions. -/
noncomputable abbrev emptySlice (k : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  emptyBoundary (n := 1) k (PBordGamma (1 + k) (1 + k)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (loopIndexFunctor k).op

/-- The maps of cells that keep the first and the last interval in a direction. -/
theorem loopIndexMap_of_lt {K K' : Fin 1 → SimplexCategory} (g : K ⟶ K') (i : Fin (1 + k))
    (hi : (i : ℕ) < k) :
    (loopIndexMap k g i).toOrderHom 0 = 0 ∧
      (loopIndexMap k g i).toOrderHom (Fin.last _) = Fin.last _ := by
  refine ⟨Fin.ext (val_loopIndexMap_of_lt k g i hi 0), Fin.ext ?_⟩
  rw [val_loopIndexMap_of_lt k g i hi, Fin.val_last, Fin.val_last, len_loopIndex_of_lt k K i hi,
    len_loopIndex_of_lt k K' i hi]

/-- A tuple cut along one direction, held at height `0` in `k` new directions. -/
noncomputable def heightTuple {m : ℕ} (K : (Fin 1 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : (((PBordGamma (1 + k) 1).obj m).obj K).obj L) :
    (((emptySlice k).obj m).obj K).obj L :=
  ⟨⟨(heightIntervals K.unop (intervals p 0), fun β => heightInf k '' total p β),
      IsPBordTuple.height p.2 (len_loopIndex_lastDir k K.unop) (heightIntervals_lastDir _ _)
        (fun i hi s => (heightIntervals_avoid _ _ i hi s).1)
        fun i hi j s => (heightIntervals_avoid _ _ i hi s).2 j⟩,
    (hasEmptyBoundary_iff _).2 fun i hi j β x hx h => by
      obtain ⟨y, -, rfl⟩ := hx
      have hy : (heightInf k y).2.1 i = 0 := if_pos hi
      rw [hy] at h
      exact (heightIntervals_avoid _ _ i hi y.2.2).2 j ⟨h.1.le, h.2.le⟩⟩

/-- Tuples cut along one direction, held at height `0` in `k` new directions. -/
noncomputable def heightGamma (k : ℕ) : PBordGamma (1 + k) (1 + 0) ⟶ emptySlice k where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (heightTuple (k := k) (m := m) K L)
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
            · change heightIntervals K.unop ((intervals p 0).spatial _) i =
                (heightIntervals K.unop (intervals p 0) i).spatial _
              unfold heightIntervals
              split_ifs <;> rfl
            · exact image_preimage_map f.unop.toOrderHom (F := heightInf k) (G := heightInf k)
                (fun y => rfl) (fun _ => rfl) (fun _ => rfl) _ }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
        · change heightIntervals K'.unop ((intervals p 0).reindex (g.unop 0).toOrderHom) i =
            (heightIntervals K.unop (intervals p 0) i).reindex
              (loopIndexMap k g.unop i).toOrderHom
          by_cases hi : (i : ℕ) < k
          · rw [heightIntervals_of_lt _ _ i hi, heightIntervals_of_lt _ _ i hi,
              ← IntSimplex.reindex_comp]
            congr 1
            ext x
            exact (val_loopIndexMap_of_lt k g.unop i hi x).symm
          · obtain rfl := eq_lastDir_of_not_lt hi
            rw [heightIntervals_lastDir, heightIntervals_lastDir]
            exact (reindex_castHom_loopIndexMap g.unop _).symm
        · change heightInf k '' (total p β ∩ Prod.snd ⁻¹' boxFamily
              fun i => (intervals p i).reindex (g.unop i).toOrderHom) =
            heightInf k '' total p β ∩ Prod.snd ⁻¹' boxFamily fun i =>
              (heightIntervals K.unop (intervals p 0) i).reindex
                (loopIndexMap k g.unop i).toOrderHom
          refine image_inter_box fun x _ => ⟨fun hb a => ?_, fun hb i => ?_⟩
          · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
            have h := hb (lastDir k)
            dsimp only at h
            rw [heightIntervals_lastDir, reindex_castHom_loopIndexMap, IntSimplex.reindex_a,
              IntSimplex.reindex_b, castHom_zero, castHom_last] at h
            simp only [heightInf, if_neg (lastDir_not_lt k)] at h
            exact h
          · by_cases hi : (i : ℕ) < k
            · obtain ⟨h0, h1⟩ := loopIndexMap_of_lt g.unop i hi
              have ht : (heightInf k x).2.1 i = 0 := if_pos hi
              rw [IntSimplex.reindex_a, IntSimplex.reindex_b, h0, h1, ht]
              exact (heightIntervals_avoid _ _ i hi _).1
            · obtain rfl := eq_lastDir_of_not_lt hi
              have h := hb 0
              dsimp only at h ⊢
              rw [heightIntervals_lastDir, reindex_castHom_loopIndexMap, IntSimplex.reindex_a,
                IntSimplex.reindex_b, castHom_zero, castHom_last]
              simp only [heightInf, if_neg (lastDir_not_lt k)]
              exact h }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    change heightInf k '' (⋃ b, ⋃ (_ : f.hom.toFun b.succ = β.succ), total p b) =
      ⋃ b, ⋃ (_ : f.hom.toFun b.succ = β.succ), heightInf k '' total p b
    simp only [Set.image_iUnion]

/-- The points of a cell with empty boundary lie over no interval in the first `k` directions. -/
theorem avoidsLower_emptySlice {m : ℕ} {K : (Fin 1 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((emptySlice k).obj m).obj K).obj L) (β : Fin m) :
    AvoidsLower (intervals (n := 1 + k) (d := 1 + k) p.1)
      (total (n := 1 + k) (d := 1 + k) p.1 β) :=
  IsPBordTuple.avoidsLower p.1.2 ((hasEmptyBoundary_iff p.1).1 p.2) β

/-- The weights of a cell. -/
noncomputable def cellWeight {K : (Fin 1 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((emptySlice k).obj (1 : ℕ)).obj K).obj L) (a : Fin k) : ExtSimplex L.unop.len → ℝ :=
  (intervals (n := 1 + k) (d := 1 + k) p.1 (lowerDir a)).weight

/-- The weights commute with the structure maps in `K`. -/
theorem cellWeight_map {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {L : SimplexCategoryᵒᵖ}
    (p : (((emptySlice k).obj (1 : ℕ)).obj K).obj L) :
    cellWeight ((((emptySlice k).obj (1 : ℕ)).map g).app L p) = cellWeight p :=
  funext fun a => by
    obtain ⟨h0, h1⟩ := loopIndexMap_of_lt g.unop (lowerDir a) a.isLt
    exact IntSimplex.weight_reindex _ _ h0 h1

/-- A cell with empty boundary, folded. -/
noncomputable def foldTuple (K : (Fin 1 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : (((emptySlice k).obj (1 : ℕ)).obj K).obj L) :
    (((PBordGamma (1 + k) 1).obj (1 : ℕ)).obj K).obj L :=
  ⟨(fun i => (intervals (n := 1 + k) (d := 1 + k) p.1 (lastDir k)).reindex
      (castHom (by rw [Subsingleton.elim i 0]; exact (len_loopIndex_lastDir k K.unop).symm)),
    fun β => foldInf (cellWeight p) '' total (n := 1 + k) (d := 1 + k) p.1 β),
    IsPBordTuple.fold p.1.2 (avoidsLower_emptySlice p)
      (len_loopIndex_lastDir k K.unop).symm rfl⟩

/-- Cells with empty boundary, folded. -/
noncomputable def foldSlice (k : ℕ) :
    (emptySlice k).obj (1 : ℕ) ⟶ (PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ) where
  app K :=
    { app := fun L => TypeCat.ofHom (foldTuple (k := k) K L)
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext (funext fun i => rfl) (funext fun β => ?_))
        exact image_preimage_map f.unop.toOrderHom (F := foldInf (cellWeight p))
          (G := foldInf (cellWeight ((((emptySlice k).obj (1 : ℕ)).obj K).map f p)))
          (fun y => rfl) (fun _ => rfl) (fun _ => rfl) _ }
  naturality K K' g := by
    ext L p : 4
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      change ((intervals (n := 1 + k) (d := 1 + k) p.1 (lastDir k)).reindex
          (loopIndexMap k g.unop (lastDir k)).toOrderHom).reindex (castHom _) =
        ((intervals (n := 1 + k) (d := 1 + k) p.1 (lastDir k)).reindex (castHom _)).reindex
          (g.unop 0).toOrderHom
      exact reindex_loopIndexMap_castHom g.unop _
    · change foldInf (cellWeight ((((emptySlice k).obj (1 : ℕ)).map g).app L p)) ''
          (total (n := 1 + k) (d := 1 + k) p.1 β ∩ Prod.snd ⁻¹' boxFamily fun i =>
            (intervals (n := 1 + k) (d := 1 + k) p.1 i).reindex
              (loopIndexMap k g.unop i).toOrderHom) =
        foldInf (cellWeight p) '' total (n := 1 + k) (d := 1 + k) p.1 β ∩
          Prod.snd ⁻¹' boxFamily fun i =>
            (((foldTuple K L p).1.1 i).reindex (g.unop i).toOrderHom)
      rw [cellWeight_map]
      refine image_inter_box fun x hx => ⟨fun hb i => ?_, fun hb a => ?_⟩
      · by_cases hi : (i : ℕ) < k
        · obtain ⟨h0, h1⟩ := loopIndexMap_of_lt g.unop i hi
          obtain ⟨σ, hI, hM⟩ := p.1.2.1.choose_spec β
          obtain ⟨y, hy, rfl⟩ := hM.symm.subset hx
          have h := σ.subset_box y hy i
          rw [hI] at h
          exact ⟨(congrArg (fun j => (p.1.1.1 i).a j y.2.2) h0).trans_lt h.1,
            h.2.trans_eq (congrArg (fun j => (p.1.1.1 i).b j y.2.2) h1).symm⟩
        · obtain rfl := eq_lastDir_of_not_lt hi
          obtain ⟨e0, e1⟩ := ends_reindex_loopIndexMap g.unop (p.1.1.1 (lastDir k)) x.2.2
          exact ⟨e0.symm.trans_lt (hb 0).1, (hb 0).2.trans_eq e1⟩
      · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨e0, e1⟩ := ends_reindex_loopIndexMap g.unop (p.1.1.1 (lastDir k)) x.2.2
        exact ⟨e0.trans_lt (hb (lastDir k)).1, (hb (lastDir k)).2.trans_eq e1.symm⟩

/-- The intervals of a folded cell are those of the last direction. -/
theorem intervals_foldSlice {K : (Fin 1 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((emptySlice k).obj (1 : ℕ)).obj K).obj L) :
    intervals (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app L p) 0 =
      (intervals (n := 1 + k) (d := 1 + k) p.1 (lastDir k)).reindex
        (castHom (len_loopIndex_lastDir k K.unop).symm) :=
  rfl

/-- The manifold of a folded cell. -/
theorem total_foldSlice {K : (Fin 1 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((emptySlice k).obj (1 : ℕ)).obj K).obj L) :
    total (n := 1 + k) (d := 1 + 0) (((foldSlice k).app K).app L p) 0 =
      foldInf (fun a => (intervals (n := 1 + k) (d := 1 + k) p.1 (lowerDir a)).weight) ''
        total (n := 1 + k) (d := 1 + k) p.1 0 :=
  rfl

/-- The weights of the vertices of a simplex of `Δ^1`. -/
def edgeValues {L : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → ℝ :=
  fun j => (((SSet.stdSimplex.objEquiv a).toOrderHom j : ℕ) : ℝ)

/-- A cell with empty boundary, moved towards the copy at height `0` of its folding. -/
noncomputable def mixTuple (K : (Fin 1 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (c : Fin (L.unop.len + 1) → ℝ) (p : (((emptySlice k).obj (1 : ℕ)).obj K).obj L) :
    (((emptySlice k).obj (1 : ℕ)).obj K).obj L :=
  ⟨⟨(fun i => if (i : ℕ) < k then
        IntSimplex.conv c (intervals (n := 1 + k) (d := 1 + k) p.1 i) (IntSimplex.gap _ _)
      else intervals (n := 1 + k) (d := 1 + k) p.1 i,
      fun β => mixInf (fun s => Real.smoothTransition (ExtSimplex.affine c s)) (cellWeight p) ''
        total (n := 1 + k) (d := 1 + k) p.1 β),
      IsPBordTuple.mix p.1.2 (fun i hi => len_loopIndex_of_lt k K.unop i hi)
        (avoidsLower_emptySlice p) c⟩,
    (hasEmptyBoundary_iff _).2 fun i hi j β x hx h => by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨σ, hI, hM⟩ := p.1.2.1.choose_spec β
      obtain ⟨z, hz, rfl⟩ := hM.symm.subset hy
      have hb := between_of_avoidsLower (avoidsLower_emptySlice p β) hy
        (show (Total.toInf z).2 ∈ boxFamily (intervals (n := 1 + k) (d := 1 + k) p.1) from
          fun a => by
            have h' := σ.subset_box z hz a
            rw [hI] at h'
            exact h') hi
      have hI' : (if (i : ℕ) < k then
          IntSimplex.conv c (intervals (n := 1 + k) (d := 1 + k) p.1 i) (IntSimplex.gap _ _)
        else intervals (n := 1 + k) (d := 1 + k) p.1 i) =
          IntSimplex.conv c (intervals (n := 1 + k) (d := 1 + k) p.1 i) (IntSimplex.gap _ _) :=
        if_pos hi
      have ht : (mixInf (fun s => Real.smoothTransition (ExtSimplex.affine c s)) (cellWeight p)
          (Total.toInf z)).2.1 i =
          (1 - Real.smoothTransition (ExtSimplex.affine c z.2.2)) * z.2.1 i := if_pos hi
      rw [ht] at h
      change (if (i : ℕ) < k then _ else _ : IntSimplex _ _).a j z.2.2 < _ ∧
        _ < (if (i : ℕ) < k then _ else _ : IntSimplex _ _).b j z.2.2 at h
      rw [hI'] at h
      exact IsPBordTuple.not_mem_conv_gap c (len_loopIndex_of_lt k K.unop i hi) hb j
        ⟨h.1.le, h.2.le⟩⟩

/-- The homotopy from the identity of the cells with empty boundary to folding followed by
holding at height `0`. -/
noncomputable def mixHomotopy (k : ℕ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Δ[1] ⊗ ((emptySlice k).obj (1 : ℕ)).obj K ⟶ ((emptySlice k).obj (1 : ℕ)).obj K where
  app L := TypeCat.ofHom fun q => mixTuple K L (edgeValues q.1) q.2
  naturality L L' f := by
    ext q : 3
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
    · change (if (i : ℕ) < k then IntSimplex.conv (edgeValues q.1 ∘ f.unop.toOrderHom)
          ((intervals (n := 1 + k) (d := 1 + k) q.2.1 i).spatial _) (IntSimplex.gap _ _)
        else (intervals (n := 1 + k) (d := 1 + k) q.2.1 i).spatial _) =
        (if (i : ℕ) < k then IntSimplex.conv (edgeValues q.1)
          (intervals (n := 1 + k) (d := 1 + k) q.2.1 i) (IntSimplex.gap _ _)
        else intervals (n := 1 + k) (d := 1 + k) q.2.1 i).spatial f.unop.toOrderHom
      split_ifs
      · exact (IntSimplex.conv_spatial f.unop.toOrderHom (edgeValues q.1) _
          (IntSimplex.gap _ _)).symm
      · rfl
    · refine image_preimage_map f.unop.toOrderHom
        (F := mixInf (fun s => Real.smoothTransition (ExtSimplex.affine (edgeValues q.1) s))
          (cellWeight q.2))
        (G := mixInf (fun s => Real.smoothTransition (ExtSimplex.affine
            (edgeValues q.1 ∘ f.unop.toOrderHom) s))
          (cellWeight ((((emptySlice k).obj (1 : ℕ)).obj K).map f q.2)))
        (fun y => ?_) (fun _ => rfl) (fun _ => rfl) _
      simp only [TotalInf.map, mixInf, foldInf, ExtSimplex.affine_map]
      rfl

/-- The homotopy is natural. -/
theorem mixHomotopy_naturality (k : ℕ) {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K') :
    (Δ[1] ◁ ((emptySlice k).obj (1 : ℕ)).map φ) ≫ mixHomotopy k K' =
      mixHomotopy k K ≫ ((emptySlice k).obj (1 : ℕ)).map φ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun q => ?_
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change (if (i : ℕ) < k then IntSimplex.conv (edgeValues q.1)
        ((intervals (n := 1 + k) (d := 1 + k) q.2.1 i).reindex _) (IntSimplex.gap _ _)
      else (intervals (n := 1 + k) (d := 1 + k) q.2.1 i).reindex _) =
      (if (i : ℕ) < k then IntSimplex.conv (edgeValues q.1)
        (intervals (n := 1 + k) (d := 1 + k) q.2.1 i) (IntSimplex.gap _ _)
      else intervals (n := 1 + k) (d := 1 + k) q.2.1 i).reindex
        (loopIndexMap k φ.unop i).toOrderHom
    split_ifs with hi
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      all_goals
        have hj : j = 0 ↔ (loopIndexMap k φ.unop i).toOrderHom j = 0 := by
          simp only [Fin.ext_iff, val_loopIndexMap_of_lt k φ.unop i hi, Fin.val_zero]
        exact congrArg₂ (· + ·) rfl (congrArg (_ * ·) (if_congr hj rfl rfl))
    · rfl
  · change mixInf _ (cellWeight ((((emptySlice k).obj (1 : ℕ)).map φ).app L q.2)) ''
        (total (n := 1 + k) (d := 1 + k) q.2.1 β ∩ Prod.snd ⁻¹' boxFamily fun i =>
          (intervals (n := 1 + k) (d := 1 + k) q.2.1 i).reindex
            (loopIndexMap k φ.unop i).toOrderHom) =
      mixInf _ (cellWeight q.2) '' total (n := 1 + k) (d := 1 + k) q.2.1 β ∩
        Prod.snd ⁻¹' boxFamily fun i =>
          ((mixTuple K L (edgeValues q.1) q.2).1.1.1 i).reindex
            (loopIndexMap k φ.unop i).toOrderHom
    rw [cellWeight_map]
    refine image_inter_box fun x hx => ⟨fun hb i => ?_, fun hb i => ?_⟩
    · by_cases hi : (i : ℕ) < k
      · obtain ⟨h0, h1⟩ := loopIndexMap_of_lt φ.unop i hi
        obtain ⟨σ, hI, hM⟩ := q.2.1.2.1.choose_spec β
        obtain ⟨y, hy, rfl⟩ := hM.symm.subset hx
        have h := σ.subset_box y hy i
        rw [hI] at h
        exact ⟨(congrArg (fun j => (q.2.1.1.1 i).a j y.2.2) h0).trans_lt h.1,
          h.2.trans_eq (congrArg (fun j => (q.2.1.1.1 i).b j y.2.2) h1).symm⟩
      · have h := hb i
        simp only [mixTuple, mixInf, if_neg hi] at h
        exact h
    · by_cases hi : (i : ℕ) < k
      · obtain ⟨h0, h1⟩ := loopIndexMap_of_lt φ.unop i hi
        have hbox : (mixInf (fun s => Real.smoothTransition (ExtSimplex.affine (edgeValues q.1) s))
            (cellWeight q.2) x).2 ∈ boxFamily (mixTuple K L (edgeValues q.1) q.2).1.1.1 := by
          obtain ⟨σ, hI, hM⟩ := (mixTuple K L (edgeValues q.1) q.2).1.2.1.choose_spec β
          obtain ⟨y, hy, hyx⟩ := hM.symm.subset (Set.mem_image_of_mem
            (mixInf (fun s => Real.smoothTransition (ExtSimplex.affine (edgeValues q.1) s))
              (cellWeight q.2)) hx)
          rw [← hyx]
          exact Eq.mp (congrArg (fun J => y.2 ∈ boxFamily J) hI) (σ.subset_box y hy)
        exact ⟨(congrArg (fun j => ((mixTuple K L (edgeValues q.1) q.2).1.1.1 i).a j _) h0).trans_lt
            (hbox i).1,
          (hbox i).2.trans_eq
            (congrArg (fun j => ((mixTuple K L (edgeValues q.1) q.2).1.1.1 i).b j _) h1).symm⟩
      · have h := hb i
        simp only [mixTuple, mixInf, if_neg hi]
        exact h

/-- The homotopy starts at the identity. -/
theorem incl_zero_mixHomotopy (k : ℕ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    pathSpace.incl (((emptySlice k).obj (1 : ℕ)).obj K) 0 ≫ mixHomotopy k K = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have hc : ∀ j, edgeValues ((pathSpace.incl _ 0).app L p).1 j = 0 := fun _ => Nat.cast_zero
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change (if (i : ℕ) < k then IntSimplex.conv _ (intervals (n := 1 + k) (d := 1 + k) p.1 i)
      (IntSimplex.gap _ _) else intervals (n := 1 + k) (d := 1 + k) p.1 i) = _
    split_ifs
    · exact IntSimplex.conv_eq_left (fun j => hc j) _ _
    · rfl
  · change mixInf (fun s => Real.smoothTransition (ExtSimplex.affine _ s)) _ '' _ = _
    refine (Set.image_congr fun x _ => mixInf_of_eq_zero _ x ?_).trans (Set.image_id' _)
    refine (congrArg Real.smoothTransition (?_ : _ = (0 : ℝ))).trans Real.smoothTransition.zero
    exact (congrArg (ExtSimplex.affine · x.2.2) (funext hc)).trans (ExtSimplex.affine_zero _)

/-- The homotopy ends at folding followed by holding at height `0`. -/
theorem incl_one_mixHomotopy (k : ℕ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    pathSpace.incl (((emptySlice k).obj (1 : ℕ)).obj K) 1 ≫ mixHomotopy k K =
      (foldSlice k).app K ≫ ((heightGamma k).app (1 : ℕ)).app K := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have hc : ∀ j, edgeValues ((pathSpace.incl _ 1).app L p).1 j = 1 := fun _ => Nat.cast_one
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · change (if (i : ℕ) < k then IntSimplex.conv _ (intervals (n := 1 + k) (d := 1 + k) p.1 i)
        (IntSimplex.gap _ _) else intervals (n := 1 + k) (d := 1 + k) p.1 i) =
      heightIntervals K.unop ((intervals (n := 1 + k) (d := 1 + k) p.1 (lastDir k)).reindex
        (castHom (len_loopIndex_lastDir k K.unop).symm)) i
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, heightIntervals_of_lt _ _ i hi]
      refine (IntSimplex.conv_eq_right (fun j => hc j) _ _).trans ?_
      refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;> funext s <;>
        exact if_congr ⟨fun h => by subst h; exact castHom_zero _,
          fun h => Fin.ext (congrArg Fin.val h :)⟩ rfl rfl
    · obtain rfl := eq_lastDir_of_not_lt hi
      rw [if_neg (lastDir_not_lt k), heightIntervals_lastDir]
      exact IntSimplex.ext rfl rfl
  · change mixInf (fun s => Real.smoothTransition (ExtSimplex.affine _ s)) _ '' _ =
      heightInf k '' (foldInf (cellWeight p) '' _)
    rw [Set.image_image]
    refine Set.image_congr fun x _ => mixInf_of_eq_one _ x ?_
    refine (congrArg Real.smoothTransition (?_ : _ = (1 : ℝ))).trans Real.smoothTransition.one
    exact (congrArg (ExtSimplex.affine · x.2.2) (funext hc)).trans (ExtSimplex.affine_one _)

end PBordGamma

end HigherBord
