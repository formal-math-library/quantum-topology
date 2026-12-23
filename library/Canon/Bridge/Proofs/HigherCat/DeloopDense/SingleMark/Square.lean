import Canon.Bridge.Proofs.HigherCat.DeloopDense.Marks
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Union
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# A single mark in a multi-index with entries one

Let `B` be a multi-index whose first `m` entries are `⦋1⦌`, so that it has one cell, and let `P` be
the diagram of sets of morphisms out of its image in `Γ × Δᵏ`.  The elements of `P` that miss the
cells form a corepresentable subdiagram.  The rest come uniquely from morphisms out of `B`, and the
morphisms out of `B` that miss the cells are the union of the faces, where one of the first `m`
coordinates is constant.  So `P` is a pushout.

## Main results

* `HigherCat.Bridge.isPushout_markSquare`: the pushout.
* `HigherCat.Bridge.preimage_markBase_eq`: the union of the faces.
-/

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

open InfinityCat

variable {m k : ℕ} (B : Fin (m + k) → SimplexCategory)

/-- The diagram of morphisms out of the image of a multi-index. -/
abbrev markDiagram : PointedIndex m k ⥤ Type :=
  pointedIndex m k ⋙ coyoneda.obj (op ((pointedIndex m k).obj ((1 : Fin 2), op B)))

/-- The morphisms out of a multi-index, mapped to the morphisms out of its image. -/
def markMap : coyoneda.obj (op (((1 : Fin 2), op B) : PointedIndex m k)) ⟶ markDiagram B where
  app d := ↾fun g => (pointedIndex m k).map g
  naturality _ _ f := by
    ext g
    exact (pointedIndex m k).map_comp g f

/-- The morphisms that send every point to the base point. -/
def markBase : Subfunctor (markDiagram B) where
  obj _ := {f | ∀ i j, f.1.hom.toFun i = f.1.hom.toFun j}
  map g _ h i j := congrArg ((pointedIndex m k).map g).1.hom.toFun (h i j)

/-- The morphisms out of a multi-index whose coordinate `i` is constant at `e`. -/
def markFace (v : Fin m × Fin 2) :
    Subfunctor (coyoneda.obj (op (((1 : Fin 2), op B) : PointedIndex m k))) where
  obj d := {g | ∀ x : Fin ((d.2.unop (Fin.castAdd k v.1)).len + 1),
    ((g.2.unop (Fin.castAdd k v.1)).toOrderHom x : ℕ) = v.2}
  map f _ h x := h ((f.2.unop (Fin.castAdd k v.1)).toOrderHom x)

open Classical in
/-- The multi-index with the entries in a set replaced by `⦋0⦌`. -/
noncomputable def collapseIndex (S : Set (Fin (m + k))) : Fin (m + k) → SimplexCategory :=
  fun i => if i ∈ S then ⦋0⦌ else B i

variable {B}

/-- The entries outside the set stay. -/
theorem collapseIndex_of_notMem {S : Set (Fin (m + k))} {i : Fin (m + k)} (h : i ∉ S) :
    collapseIndex B S i = B i :=
  if_neg h

/-- The entries in the set are points. -/
theorem collapseIndex_of_mem {S : Set (Fin (m + k))} {i : Fin (m + k)} (h : i ∈ S) :
    collapseIndex B S i = ⦋0⦌ :=
  if_pos h

/-- The morphisms into a multi-index whose coordinates in a set are at given vertices are the
morphisms into the collapsed multi-index. -/
theorem exists_collapse_lift (S : Set (Fin (m + k))) (v : ∀ i, Fin ((B i).len + 1)) :
    ∃ (t : collapseIndex B S ⟶ B) (r : B ⟶ collapseIndex B S), t ≫ r = 𝟙 _ ∧
      (∀ i ∈ S, ∀ x, (t i).toOrderHom x = v i) ∧
      ∀ (K : Fin (m + k) → SimplexCategory) (σ : K ⟶ B),
        (∀ i ∈ S, ∀ x, (σ i).toOrderHom x = v i) → σ ≫ r ≫ t = σ := by
  classical
  refine ⟨fun i => if h : i ∈ S then (collapseIndex B S i).const (B i) (v i)
      else eqToHom (collapseIndex_of_notMem h),
    fun i => if h : i ∈ S then eqToHom (collapseIndex_of_mem h).symm |> fun e =>
      (B i).const ⦋0⦌ 0 ≫ e else eqToHom (collapseIndex_of_notMem h).symm,
    funext fun i => ?_, fun i hi x => ?_, fun K σ hσ => funext fun i => ?_⟩
  · by_cases h : i ∈ S
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have : Subsingleton (Fin ((collapseIndex B S i).len + 1)) := by
        rw [collapseIndex_of_mem h]
        exact inferInstanceAs (Subsingleton (Fin 1))
      exact Subsingleton.elim _ _
    · simp only [Pi.comp_apply, Pi.id_apply, dif_neg h, eqToHom_trans, eqToHom_refl]
  · simp only [dif_pos hi]
    rfl
  · by_cases h : i ∈ S
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      simp only [Pi.comp_apply, dif_pos h]
      exact (hσ i h x).symm
    · simp only [Pi.comp_apply, dif_neg h, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The only cell of a multi-index whose first entries are `⦋1⦌`. -/
def soleCell (hB : ∀ i : Fin m, (B (Fin.castAdd k i)).len = 1) : DeltaN.Cell (head B).shape :=
  fun i => ⟨0, by rw [head_shape, hB i]; exact Nat.one_pos⟩

variable (hB : ∀ i : Fin m, (B (Fin.castAdd k i)).len = 1)

include hB

/-- Every cell is the only one. -/
theorem eq_soleCell (c : DeltaN.Cell (head B).shape) : c = soleCell hB :=
  funext fun i => Fin.ext (by
    have h : (c i : ℕ) < (B (Fin.castAdd k i)).len := (c i).isLt
    have := hB i
    change (c i : ℕ) = 0
    omega)

/-- Two morphisms out of the image agree on the cells when they agree at the only one. -/
theorem markHom_ext {a : SegalGamma} {f f' : ((pointedIndex m k).obj ((1 : Fin 2), op B)).1 ⟶ a}
    (h : f.hom.toFun (cellMark (soleCell hB)) = f'.hom.toFun (cellMark (soleCell hB))) :
    f = f' := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  rcases eq_zero_or_exists_cellMark x with rfl | ⟨c, rfl⟩
  · exact f.hom.map_point.trans f'.hom.map_point.symm
  · rwa [eq_soleCell hB c]

/-- A morphism out of the image misses the cells when it sends the only cell to the base point. -/
theorem mem_markBase_iff {d : PointedIndex m k} (f : (markDiagram B).obj d) :
    f ∈ (markBase B).obj d ↔
      f.1.hom.toFun (cellMark (soleCell hB)) = f.1.hom.toFun (0 : Fin (cellCount B + 1)) := by
  refine ⟨fun h => h _ _, fun h => ?_⟩
  have key : ∀ i, f.1.hom.toFun i = f.1.hom.toFun (0 : Fin (cellCount B + 1)) := fun i => by
    rcases eq_zero_or_exists_cellMark i with rfl | ⟨c, rfl⟩
    · rfl
    · rwa [eq_soleCell hB c]
  exact fun i j => (key i).trans (key j).symm

/-- A coordinate covers the only interval at `d` exactly when it is `0` up to `d` and `1` after. -/
theorem covers_soleCell_iff {K : Fin (m + k) → SimplexCategory} (σ : K ⟶ B)
    (d : DeltaN.Cell (head K).shape) :
    DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB) = some d ↔
      ∀ i x, ((σ (Fin.castAdd k i)).toOrderHom x : ℕ) = if (x : ℕ) ≤ d i then 0 else 1 := by
  rw [DeltaN.cutCell_eq_some_iff]
  constructor
  · intro h i x
    obtain ⟨h₁, h₂⟩ := h i
    have hlt := ((σ (Fin.castAdd k i)).toOrderHom x).isLt
    have hBi := hB i
    change ((σ (Fin.castAdd k i)).toOrderHom (d i).castSucc : ℕ) ≤ 0 at h₁
    change 0 + 1 ≤ ((σ (Fin.castAdd k i)).toOrderHom (d i).succ : ℕ) at h₂
    split_ifs with hx
    · have hm : ((σ (Fin.castAdd k i)).toOrderHom x : ℕ) ≤
          (σ (Fin.castAdd k i)).toOrderHom (d i).castSucc :=
        (σ (Fin.castAdd k i)).toOrderHom.monotone (show (x : ℕ) ≤ (d i).castSucc by simpa using hx)
      omega
    · have hm : ((σ (Fin.castAdd k i)).toOrderHom (d i).succ : ℕ) ≤
          (σ (Fin.castAdd k i)).toOrderHom x :=
        (σ (Fin.castAdd k i)).toOrderHom.monotone (show ((d i).succ : ℕ) ≤ x by
          simp only [Fin.val_succ]; omega)
      omega
  · intro h i
    have h₁ := (h i (d i).castSucc).trans (if_pos (le_of_eq (Fin.val_castSucc _)))
    have h₂ := (h i (d i).succ).trans (if_neg (by simp))
    exact ⟨h₁.le, h₂.ge⟩

/-- No cell covers the only one exactly when a coordinate is constant. -/
theorem cutCell_soleCell_eq_none_iff {K : Fin (m + k) → SimplexCategory} (σ : K ⟶ B) :
    DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB) = none ↔
      ∃ (i : Fin m) (e : Fin 2), ∀ x, ((σ (Fin.castAdd k i)).toOrderHom x : ℕ) = e := by
  constructor
  · intro hn
    by_contra hc
    simp only [not_exists, not_forall] at hc
    have hd : ∀ i : Fin m, ∃ d : Fin (K (Fin.castAdd k i)).len,
        ((σ (Fin.castAdd k i)).toOrderHom d.castSucc : ℕ) = 0 ∧
          ((σ (Fin.castAdd k i)).toOrderHom d.succ : ℕ) = 1 := by
      intro i
      by_contra h
      simp only [not_exists, not_and] at h
      have hlt : ∀ x, ((σ (Fin.castAdd k i)).toOrderHom x : ℕ) ≤ 1 := fun x => by
        have := ((σ (Fin.castAdd k i)).toOrderHom x).isLt
        have := hB i
        omega
      obtain ⟨x, hx⟩ := hc i 1
      have h0 : ∀ y, ((σ (Fin.castAdd k i)).toOrderHom y : ℕ) = 0 := by
        have base : ((σ (Fin.castAdd k i)).toOrderHom 0 : ℕ) = 0 := by
          have hm : ((σ (Fin.castAdd k i)).toOrderHom 0 : ℕ) ≤
              (σ (Fin.castAdd k i)).toOrderHom x :=
            (σ (Fin.castAdd k i)).toOrderHom.monotone (Fin.zero_le _)
          have := hlt x
          simp only [Fin.val_one] at hx
          omega
        intro y
        induction y using Fin.induction with
        | zero => exact base
        | succ y ih =>
          have := h y ih
          have := hlt y.succ
          omega
      obtain ⟨y, hy⟩ := hc i 0
      exact hy (h0 y)
    choose d h₀ h₁ using hd
    have e := (DeltaN.cutCell_eq_some_iff ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ)
      (soleCell hB) (fun i => d i)).2 fun i => ⟨(h₀ i).le, (h₁ i).ge⟩
    rw [hn] at e
    exact absurd e (by simp)
  · rintro ⟨i, e, he⟩
    cases hd : DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB) with
    | none => rfl
    | some d =>
      have h₀ := (covers_soleCell_iff hB σ d).1 hd i (d i).castSucc
      have h₁ := (covers_soleCell_iff hB σ d).1 hd i (d i).succ
      have e₀ := (he _).symm.trans (h₀.trans (if_pos (le_of_eq (Fin.val_castSucc _))))
      have e₁ := (he _).symm.trans (h₁.trans (if_neg (by simp)))
      omega

/-- The value at the only cell of the map of a morphism out of the multi-index. -/
theorem markMap_app_cell {K : Fin (m + k) → SimplexCategory} (σ : K ⟶ B) :
    ((markMap B).app ((1 : Fin 2), op K) (𝟙 _, σ.op)).1.hom.toFun (cellMark (soleCell hB)) =
      (DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB)).elim 0
        cellMark :=
  pointedIndex_map_cellMark σ _

/-- A morphism out of the multi-index misses the cells exactly on the faces. -/
theorem mem_preimage_markBase_iff {K : Fin (m + k) → SimplexCategory} (σ : K ⟶ B) :
    ((𝟙 _, σ.op) : ((1 : Fin 2), op B) ⟶ ((1 : Fin 2), op K)) ∈
        ((markBase B).preimage (markMap B)).obj ((1 : Fin 2), op K) ↔
      ∃ v : Fin m × Fin 2, ((𝟙 _, σ.op) : ((1 : Fin 2), op B) ⟶ ((1 : Fin 2), op K)) ∈
        (markFace B v).obj ((1 : Fin 2), op K) := by
  refine (mem_markBase_iff hB _).trans ?_
  rw [markMap_app_cell]
  erw [Pointed.Hom.map_point]
  refine Iff.trans ?_ ((cutCell_soleCell_eq_none_iff hB σ).trans
    ⟨fun ⟨i, e, h⟩ => ⟨(i, e), h⟩, fun ⟨v, h⟩ => ⟨v.1, v.2, h⟩⟩)
  cases DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB) with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some d => exact ⟨fun h => absurd h (Fin.succ_ne_zero _), fun h => by simp at h⟩

omit hB in
/-- Morphisms out of the multi-index live over the cells. -/
theorem exists_hom_eq {ε : Fin 2} {K : (Fin (m + k) → SimplexCategory)ᵒᵖ}
    (g : (((1 : Fin 2), op B) : PointedIndex m k) ⟶ (ε, K)) :
    ∃ h : ε = 1, ∃ σ : K.unop ⟶ B, g = (eqToHom h.symm, σ.op) := by
  have h : ε = 1 := le_antisymm (Fin.le_last ε) (leOfHom g.1)
  exact ⟨h, g.2.unop, Prod.ext (Subsingleton.elim _ _) rfl⟩

/-- The morphisms that miss the cells form the union of the faces. -/
theorem preimage_markBase_eq :
    (markBase B).preimage (markMap B) = Finset.univ.sup (markFace B) := by
  refine Subfunctor.ext (funext fun ⟨ε, K⟩ => Set.ext fun g => ?_)
  obtain ⟨rfl, σ, rfl⟩ := exists_hom_eq g
  refine (mem_preimage_markBase_iff hB σ).trans ?_
  rw [Canon.mapSpace.mem_finset_sup]
  exact ⟨fun ⟨v, h⟩ => ⟨v, Finset.mem_univ v, h⟩, fun ⟨v, _, h⟩ => ⟨v, h⟩⟩

/-- The pushout of the mark. -/
theorem isPushout_markSquare :
    IsPushout ((markBase B).preimage (markMap B)).ι ((markBase B).fromPreimage (markMap B))
      (markMap B) (markBase B).ι := by
  refine (IsPushout.of_forall_isPushout_app fun d => ?_).flip
  have : Mono ((markBase B).ι.app d) := inferInstance
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun x y h => Subtype.ext h.2, fun f g h => ?_⟩) ?_ ?_
  · refine ⟨⟨g, ?_⟩, Subtype.ext h.symm, rfl⟩
    change (markMap B).app d g ∈ (markBase B).obj d
    exact h ▸ f.2
  · refine Set.eq_univ_of_forall fun f => ?_
    by_cases hf : f ∈ (markBase B).obj d
    · exact Or.inl ⟨⟨f, hf⟩, rfl⟩
    refine Or.inr ?_
    obtain ⟨ε, ⟨K⟩⟩ := d
    obtain rfl | rfl : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp
    · exact absurd ((mem_markBase_iff hB f).2 (Subsingleton.elim (α := Fin 1) _ _)) hf
    rw [mem_markBase_iff hB] at hf
    erw [Pointed.Hom.map_point] at hf
    obtain hz | ⟨c, hc⟩ := eq_zero_or_exists_cellMark (f.1.hom.toFun (cellMark (soleCell hB)))
    · exact absurd hz hf
    let σ : K ⟶ B := Fin.addCases
      (fun i => SimplexCategory.Hom.mk
        ⟨fun x => if (x : ℕ) ≤ c i then 0 else Fin.last _, fun x y hxy => by
          dsimp only
          split_ifs with h₁ h₂ h₂
          · exact le_rfl
          · exact Fin.zero_le _
          · exact absurd ((Fin.le_def.1 hxy).trans h₂) h₁
          · exact le_rfl⟩)
      fun j => f.2.unop j
    have hh : DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB) =
        some c := (covers_soleCell_iff hB σ c).2 fun i x => by
      rw [show σ (Fin.castAdd k i) = _ from Fin.addCases_left i]
      change (((if (x : ℕ) ≤ c i then 0 else Fin.last _) :
        Fin ((B (Fin.castAdd k i)).len + 1)) : ℕ) = _
      split_ifs
      · rfl
      · exact hB i
    refine ⟨((𝟙 _, σ.op) : ((1 : Fin 2), op B) ⟶ ((1 : Fin 2), op K)), ?_⟩
    refine CategoryTheory.Prod.hom_ext (markHom_ext hB ?_) ?_
    · exact ((markMap_app_cell hB σ).trans (congrArg (fun o => Option.elim o 0 cellMark) hh)).trans
        hc
    · refine (pointedIndex_map_snd_one σ.op).trans (Quiver.Hom.unop_inj (funext fun j => ?_))
      change σ (Fin.natAdd m j) = _
      exact Fin.addCases_right j
  · rintro x y hx hy h
    obtain ⟨ε, ⟨K⟩⟩ := d
    obtain ⟨rfl, σ, rfl⟩ := exists_hom_eq x
    obtain ⟨_, τ, rfl⟩ := exists_hom_eq y
    have hc := congrArg (fun f : (markDiagram B).obj ((1 : Fin 2), op K) =>
      f.1.hom.toFun (cellMark (soleCell hB))) h
    have hσ : DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map σ) (soleCell hB) ≠ none := by
      intro hn
      refine hx ⟨⟨_, (mem_markBase_iff hB _).2 ?_⟩, rfl⟩
      erw [markMap_app_cell hB σ, hn, Pointed.Hom.map_point]
      rfl
    obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.1 hσ
    erw [markMap_app_cell hB σ, markMap_app_cell hB τ, hc'] at hc
    have hτ : DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map τ) (soleCell hB) =
        some c := by
      cases hτ : DeltaN.cutCell ((headIndex m k ⋙ DeltaN.lift.{0} m).map τ) (soleCell hB) with
      | none => rw [hτ] at hc; exact absurd hc (Fin.succ_ne_zero _)
      | some c' =>
        rw [hτ] at hc
        exact congrArg some ((DeltaN.cellEquiv _).injective (Fin.succ_injective _ hc)).symm
    have ht := congrArg (fun f : (markDiagram B).obj ((1 : Fin 2), op K) => f.2) h
    erw [pointedIndex_map_snd_one, pointedIndex_map_snd_one] at ht
    refine Prod.ext rfl (congrArg Quiver.Hom.op (funext fun i => ?_))
    induction i using Fin.addCases with
    | left i =>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z => Fin.ext
        (((covers_soleCell_iff hB σ c).1 hc' i z).trans
          ((covers_soleCell_iff hB τ c).1 hτ i z).symm)))
    | right j => exact congrFun (congrArg Quiver.Hom.unop ht) j

end HigherCat.Bridge
