import Canon.CobordismGeneral.Generation.Proofs.Cap.Cap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Ends
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Sides
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SidesMap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TriangleFace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.CollapsingPrism

/-!
# The boundary of the cap is given by its top triangle

Bordisms without points differ by their intervals only, which move linearly from one to the other.
So two maps into a subdiagram holding the bordisms without points which at every simplex agree or
are both without points give homotopic restrictions.  The boundary of the cap and the map given by
its top triangle are such maps: on top they agree, and elsewhere no point of the configuration
lies over the box.

## Main definitions

* `CobordismGeneral.Values.blendEmpty`: between two families which agree or have no points.

## Main results

* `CobordismGeneral.Values.isHomotopic_precomp_of_eq_or_forall_notMem`: such maps are homotopic.
* `CobordismGeneral.Values.notMem_cubeCapBoundary`: off the top the boundary of the cap is empty.
* `CobordismGeneral.Values.isHomotopic_precomp_cubeCapBoundary`: it is given by the triangle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Matrix
open CobordismLow (MovingGrid Local.Index Local.Diagram Local.Sub Local.Face)
open CobordismLow.Local (part face vertexMap)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Sites (pairGrid pairProfile singReading)
open CobordismGeneral.Generation (cubePairIndex cubeCornerBoundary cubeCapBoundary filtration
  prefixIndex lastFace cubeRegion pairFamilies)

noncomputable section

namespace CobordismGeneral.Values

/-! ### Families without points -/

section Blend

variable {N m m' : ℕ} {D : FieldType N} {k k' : Fin N → ℕ} {a b : SimplexCategory}

/-- The family without points over a grid. -/
def emptyFields (m : ℕ) (J : IntervalGrid k a.len) : StructuredFamily (fieldStructure D) m k a :=
  ⟨BordismFamily.empty m J, ({
    value := fun p ↦ ((mem_iUnion.1 p.2).choose_spec : False).elim
    continuous_value := continuous_iff_continuousAt.2 fun p ↦
      ((mem_iUnion.1 p.2).choose_spec : False).elim
    isAdmissible := fun p ↦ ((mem_iUnion.1 p.2).choose_spec : False).elim } :
      TangentField D (BordismFamily.empty m J).total)⟩

/-- It has no points. -/
theorem notMem_emptyFields (J : IntervalGrid k a.len) (p : Point N a.len) :
    p ∉ (emptyFields (D := D) m J).family.total :=
  fun hp ↦ (mem_iUnion.1 hp).choose_spec

/-- Reindexings of a family without points have none. -/
theorem notMem_reindex_of_forall_notMem {σ : StructuredFamily (fieldStructure D) m k b}
    (h : ∀ p, p ∉ σ.family.total) (φ : Fin m → Option (Fin m'))
    (g : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) (f : a ⟶ b) (p : Point N a.len) :
    p ∉ (σ.reindex φ g f).family.total := fun hp ↦ by
  obtain ⟨β, -, γ, -, hq⟩ := mem_iUnion.1 hp
  exact h _ (BordismFamily.mem_total_of_mem_part _ hq)

open Classical in
/-- Between two families: their common value if they agree, else no points, with the intervals
mixed. -/
def blendEmpty (σ σ' : StructuredFamily (fieldStructure D) m k a)
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) :
    StructuredFamily (fieldStructure D) m k a :=
  if σ = σ' then σ else emptyFields m (σ.family.intervals.combine σ'.family.intervals u)

variable {σ σ' : StructuredFamily (fieldStructure D) m k a}
  (h : σ = σ' ∨ (∀ p, p ∉ σ.family.total) ∧ ∀ p, p ∉ σ'.family.total)
include h

omit h in
/-- A blend is the first family or has no points. -/
theorem blendEmpty_induction {P : StructuredFamily (fieldStructure D) m k a → Prop}
    (u : C(Canon.TopologicalSimplex a.len, unitInterval)) (h₀ : P σ)
    (h₁ : ∀ J : IntervalGrid k a.len, P (emptyFields m J)) : P (blendEmpty σ σ' u) := by
  unfold blendEmpty
  split_ifs
  · exact h₀
  · exact h₁ _

/-- At time zero it is the first family. -/
theorem blendEmpty_zero {u : C(Canon.TopologicalSimplex a.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 0) :
    blendEmpty σ σ' u = σ := by
  unfold blendEmpty
  split_ifs with e
  · rfl
  refine CobordismLow.Slices.eq_of_forall_notMem_total (funext fun r ↦ ?_)
    (notMem_emptyFields _) (h.resolve_left e).1
  ext j s
  · change (1 - (u s : ℝ)) * _ + (u s : ℝ) * _ = _
    rw [hu s, sub_zero, one_mul, zero_mul, add_zero]
  · change (1 - (u s : ℝ)) * _ + (u s : ℝ) * _ = _
    rw [hu s, sub_zero, one_mul, zero_mul, add_zero]

/-- At time one it is the second family. -/
theorem blendEmpty_one {u : C(Canon.TopologicalSimplex a.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 1) :
    blendEmpty σ σ' u = σ' := by
  unfold blendEmpty
  split_ifs with e
  · exact e
  refine CobordismLow.Slices.eq_of_forall_notMem_total (funext fun r ↦ ?_)
    (notMem_emptyFields _) (h.resolve_left e).2
  ext j s
  · change (1 - (u s : ℝ)) * _ + (u s : ℝ) * _ = _
    rw [hu s, sub_self, zero_mul, one_mul, zero_add]
  · change (1 - (u s : ℝ)) * _ + (u s : ℝ) * _ = _
    rw [hu s, sub_self, zero_mul, one_mul, zero_add]

omit h in
/-- **It is natural.** -/
theorem reindex_blendEmpty {σ σ' : StructuredFamily (fieldStructure D) m k b}
    (h : σ = σ' ∨ (∀ p, p ∉ σ.family.total) ∧ ∀ p, p ∉ σ'.family.total)
    (u : C(Canon.TopologicalSimplex b.len, unitInterval)) (φ : Fin m → Option (Fin m'))
    (g : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) (f : a ⟶ b) :
    (blendEmpty σ σ' u).reindex φ g f =
      blendEmpty (σ.reindex φ g f) (σ'.reindex φ g f)
        (u.comp (Canon.TopologicalSimplex.map f)) := by
  by_cases e : σ = σ'
  · subst e
    simp [blendEmpty]
  obtain ⟨h₁, h₂⟩ := h.resolve_left e
  rw [blendEmpty, if_neg e, blendEmpty]
  split_ifs with e'
  · refine CobordismLow.Slices.eq_of_forall_notMem_total ?_
      (notMem_reindex_of_forall_notMem (notMem_emptyFields _) _ _ _)
      (notMem_reindex_of_forall_notMem h₁ _ _ _)
    have eI : σ.family.intervals.reindex g f = σ'.family.intervals.reindex g f :=
      congrArg (fun τ : StructuredFamily (fieldStructure D) m' k' a ↦ τ.family.intervals) e'
    refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_)
    · have el := congrFun (congrFun (congrArg IntervalFamily.lo (congrFun eI r)) j) s
      change (1 - (u _ : ℝ)) * _ + (u _ : ℝ) * _ = _
      rw [show (σ'.family.intervals r).lo (g r j) (Canon.TopologicalSimplex.map f s) =
        (σ.family.intervals r).lo (g r j) (Canon.TopologicalSimplex.map f s) from el.symm,
        ← add_mul, sub_add_cancel, one_mul]
      rfl
    · have el := congrFun (congrFun (congrArg IntervalFamily.hi (congrFun eI r)) j) s
      change (1 - (u _ : ℝ)) * _ + (u _ : ℝ) * _ = _
      rw [show (σ'.family.intervals r).hi (g r j) (Canon.TopologicalSimplex.map f s) =
        (σ.family.intervals r).hi (g r j) (Canon.TopologicalSimplex.map f s) from el.symm,
        ← add_mul, sub_add_cancel, one_mul]
      rfl
  · exact CobordismLow.Slices.eq_of_forall_notMem_total rfl
      (notMem_reindex_of_forall_notMem (notMem_emptyFields _) _ _ _) (notMem_emptyFields _)

end Blend

section Homotopy

variable {N : ℕ} {D : FieldType N} {Q : Local.Sub (fieldBord D)}
  (hQ : ∀ (d : Local.Index N) (l : SimplexCategoryᵒᵖ) (σ : ((fieldBord D).obj d).obj l),
    (∀ p, p ∉ (σ : StructuredFamily (fieldStructure D) _ (fun i ↦ (d.2.unop i).len)
      l.unop).family.total) → Q.Mem σ)
  {W : Local.Diagram N} {u v : W ⟶ Q.toDiagram}
  (h : ∀ (d : Local.Index N) (l : SimplexCategoryᵒᵖ) (z : (W.obj d).obj l),
    (((u.app d).app l z).1 : StructuredFamily (fieldStructure D) _ (fun i ↦ (d.2.unop i).len)
        l.unop) = ((v.app d).app l z).1 ∨
      (∀ p, p ∉ (((u.app d).app l z).1 : StructuredFamily (fieldStructure D) _
        (fun i ↦ (d.2.unop i).len) l.unop).family.total) ∧
      ∀ p, p ∉ (((v.app d).app l z).1 : StructuredFamily (fieldStructure D) _
        (fun i ↦ (d.2.unop i).len) l.unop).family.total)

include hQ in
/-- A blend of the values lies in the subdiagram. -/
theorem blendEmpty_mem {d : Local.Index N} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l)
    (t : C(Canon.TopologicalSimplex l.unop.len, unitInterval)) :
    Q.Mem (d := d) (l := l) (blendEmpty
      (((u.app d).app l z).1 : StructuredFamily (fieldStructure D) _ (fun i ↦ (d.2.unop i).len)
        l.unop) ((v.app d).app l z).1 t) := by
  exact blendEmpty_induction (P := fun x ↦ Q.Mem (d := d) (l := l) x) t ((u.app d).app l z).2
    fun J ↦ hQ d l _ (notMem_emptyFields J)

/-- The moving values. -/
def blendHomotopy : W ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Q.toDiagram where
  app d :=
    { app := fun l ↦ ↾fun y ↦ ⟨blendEmpty
          (((u.app d).app l y.1).1 : StructuredFamily (fieldStructure D) _
            (fun i ↦ (d.2.unop i).len) l.unop) ((v.app d).app l y.1).1 (edgeParam y.2),
        blendEmpty_mem hQ y.1 _⟩
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (by
        have eu := congrArg Subtype.val (NatTrans.naturality_apply (u.app d) f y.1)
        have ev := congrArg Subtype.val (NatTrans.naturality_apply (v.app d) f y.1)
        change blendEmpty ((u.app d).app l' ((W.obj d).map f y.1)).1
            ((v.app d).app l' ((W.obj d).map f y.1)).1 (edgeParam ((Δ[1] : SSet.{0}).map f y.2)) = _
        rw [eu, ev, edgeParam_map]
        exact (reindex_blendEmpty (h d l y.1) (edgeParam y.2) some (fun _ ↦ OrderHom.id)
          f.unop).symm) }
  naturality d d' g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (by
    have eu := congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality g) l) y.1)
    have ev := congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality g) l) y.1)
    change blendEmpty ((u.app d').app l ((W.map g).app l y.1)).1
        ((v.app d').app l ((W.map g).app l y.1)).1 (edgeParam y.2) =
      ((fieldBord D).map g).app l (blendEmpty _ _ (edgeParam y.2))
    rw [show ((u.app d').app l ((W.map g).app l y.1)).1 = _ from eu,
      show ((v.app d').app l ((W.map g).app l y.1)).1 = _ from ev]
    refine Eq.trans ?_ (fieldBord_map_apply g _).symm
    change blendEmpty (((fieldBord D).map g).app l ((u.app d).app l y.1).1)
        (((fieldBord D).map g).app l ((v.app d).app l y.1).1) (edgeParam y.2) = _
    rw [fieldBord_map_apply, fieldBord_map_apply]
    refine Eq.trans ?_ (reindex_blendEmpty (h d l y.1) (edgeParam y.2) _ _ _).symm
    congr 1
    exact ContinuousMap.ext fun s ↦ by simp [Canon.TopologicalSimplex.map_id])

include hQ h in
/-- **Maps which agree or are without points give homotopic restrictions.** -/
theorem isHomotopic_precomp_of_eq_or_forall_notMem (G : Local.Diagram N) :
    Canon.IsHomotopic (Canon.mapSpace.precomp u G) (Canon.mapSpace.precomp v G) := by
  refine .of_homotopy _
    (Canon.mapSpace.ι₀_precompHomotopy (H := blendHomotopy hQ h) (fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_) G)
    (Canon.mapSpace.ι₁_precompHomotopy (H := blendHomotopy hQ h) (fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_) G)
  · exact blendEmpty_zero (h d l z) fun s ↦ edgeParam_ι₀ z s
  · exact blendEmpty_one (h d l z) fun s ↦ edgeParam_ι₁ z s

end Homotopy

/-! ### The vertices of faces on top -/

variable {p q : Fin 2 → SimplexCategory}

/-- A map extended along the cube keeps the vertices of the cube. -/
theorem prefixMap_val_of_lt (f : ∀ i, p i ⟶ q i) : ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j →
    ∀ x, ((prefixMap f j i).toOrderHom x : ℕ) = x := by
  intro j
  induction j with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h x
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (by simp at h; omega) x

/-- In the last two directions it is the given map. -/
theorem prefixMap_val_of_eq (f : ∀ i, p i ⟶ q i) : ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2),
    (i : ℕ) = j + r → ∀ (x : Fin ((prefixIndex j p i).len + 1)) (y : Fin ((p r).len + 1)),
      (y : ℕ) = x → ((prefixMap f j i).toOrderHom x : ℕ) = (f r).toOrderHom y := by
  intro j
  induction j with
  | zero =>
    intro i r h x y hy
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    obtain rfl : y = x := Fin.ext hy
    rfl
  | succ j ih =>
    intro i r h x y hy
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega) x y hy

/-- A vertex of a face is one of its part in the last two directions. -/
theorem exists_mem_lastFace_of_mem {l : ℕ} : ∀ (j : ℕ) (G : Local.Face l (prefixIndex j p))
    (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r → ∀ x ∈ G.1 i,
      ∃ y ∈ (lastFace j G).1 r, (y : ℕ) = x := by
  intro j
  induction j with
  | zero =>
    intro G i r h x hx
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨x, hx, rfl⟩
  | succ j ih =>
    intro G i r h x hx
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih (fun i ↦ G.1 i.succ, G.2) i r (by simp at h; omega) x hx

variable {n : ℕ} {d : Local.Index (n + 1 + 1)}

/-- **Faces on top are faces of the top triangle.** -/
theorem topTriangleCube_comp_cutBack {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d}
    (hz : face z ∈ cubeCornerBoundary n) (htop : IsTopFace n (face z)) :
    topTriangleCube n ≫ cutBack n ≫ cubeClip n ≫ z = z := by
  obtain ⟨⟨⟨hrow, -⟩, -⟩, -⟩ := hz
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun r ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))))
  · change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ z.1 = z.1
    rw [Category.id_comp, Category.id_comp, Category.id_comp]
  refine Fin.ext ?_
  change topVertex n r (((prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) n r).toOrderHom
    (vertexMap z r x) : ℕ)) = (vertexMap z r x : ℕ)
  have hm : vertexMap z r x ∈ (face z).1 r := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  generalize vertexMap z r x = w at hm ⊢
  induction r using Fin.lastCases with
  | last =>
    obtain ⟨y, hy, e⟩ := exists_mem_lastFace_of_mem n _ (Fin.last (n + 1)) 1 (by simp) w hm
    rw [← e, htop y hy]
    simp [topVertex]
  | cast r =>
    induction r using Fin.lastCases with
    | last =>
      obtain ⟨y, hy, e⟩ := exists_mem_lastFace_of_mem n _ (Fin.last n).castSucc 0 (by simp) w hm
      rw [prefixMap_val_of_eq _ n (Fin.last n).castSucc 0 (by simp) w y e, ← e]
      simp only [topVertex, Fin.lastCases_castSucc, Fin.lastCases_last]
      exact (by decide : ∀ y : Fin 4, y ∈ ({1, 2, 3} : Finset (Fin 4)) →
        ((CobordismLow.Slices.clipTop.2.unop 0).toOrderHom y : ℕ) + 1 = y) y (hrow hy)
    | cast r =>
      rw [prefixMap_val_of_lt _ n r.castSucc.castSucc (by simp) w]
      simp [topVertex]

/-! ### Off the top -/

/-- At an end of the cube no point of the configuration of index one lies over the box. -/
theorem profileTimes_notMem_span_of_mem_cubeEnds
    {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d}
    (hz : face z ∈ Generation.cubeEnds n CobordismLow.Local.pairIndex)
    {P : Type} [TopologicalSpace P] (B : C(P, Generation.FramingSpace 1 (n + 2)))
    (v : Generation.Coord (n + 2)) (s : P) :
    Generation.profileTimes (Generation.timedRows B)
        (Generation.foldProfile n fun q : ℝ × P ↦ pairProfile 0 q.1)
        (Generation.modelForm B 0) (v, s) ∉
      (Generation.faceGrid (Generation.pairCubeGrid P n) z).span s := by
  intro hv
  obtain ⟨i, hi, hno⟩ := Generation.exists_zero_notMem_of_mem_cubeEnds (pairGrid P) z hz s
  refine hno ?_
  have h := hv i
  have e : i = (⟨i, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
  rw [e] at h ⊢
  rw [Generation.profileTimes_castSucc, Generation.timedRows_apply,
    Generation.timedRow_apply_untimed _ _ (by simp; omega)] at h
  exact h

/-- **Off the top no point of the configuration of index one lies over the box.** -/
theorem profileTimes_notMem_span_of_not_isTopFace
    {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d} (hz : face z ∈ cubeCornerBoundary n)
    (hnot : ¬ IsTopFace n (face z)) (hl : (0 : Fin 1) ∈ (face z).2) {P : Type} [TopologicalSpace P]
    (B : C(P, Generation.FramingSpace 1 (n + 2))) (v : Generation.Coord (n + 2)) (s : P) :
    Generation.profileTimes (Generation.timedRows B)
        (Generation.foldProfile n fun q : ℝ × P ↦ pairProfile 0 q.1)
        (Generation.modelForm B 0) (v, s) ∉
      (Generation.faceGrid (Generation.pairCubeGrid P n) z).span s := by
  intro hv
  rcases hz.2 with hG | hends
  swap
  · exact profileTimes_notMem_span_of_mem_cubeEnds hends B v s hv
  set X := (B s).1 0 ⬝ᵥ v
  have hX := hv (Fin.last n).castSucc
  rw [Generation.profileTimes_castSucc, Generation.timedRows_apply,
    Generation.timedRow_apply_row (B s).1 v (i := (0 : Fin 1)) (by simp)] at hX
  have hμ := (hv (Fin.last (n + 1))).2
  rw [Generation.profileTimes_last, Generation.modelForm_apply, Generation.foldProfile,
    Generation.timedRows_apply] at hμ
  dsimp only at hμ
  rw [Generation.timedRow_apply_row (B s).1 v (i := (0 : Fin 1)) (by simp)] at hμ
  have hsq := Generation.modelBilin_zero_nonneg (B s) v
  have hmem : ∀ i x, vertexMap z i x ∈ (face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := Generation.exists_lastVertices (l := 1) (pairGrid P) n
    (Fin.last n).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := Generation.exists_lastVertices (l := 1) (pairGrid P) n
    (Fin.last (n + 1)) 1 rfl
  simp only [MovingGrid.reindex, Generation.pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).2] at hX hμ
  have ha := g₀ _ _ (hmem (Fin.last n).castSucc 0)
  have hb := g₀ _ _ (hmem (Fin.last n).castSucc (Fin.last _))
  have hd := g₁ _ _ (hmem (Fin.last (n + 1)) (Fin.last _))
  obtain ⟨⟨⟨hsub, hsub'⟩, hno⟩, hsquare⟩ := hG
  have hl' : (0 : Fin 1) ∈ (lastFace n (face z)).2 := by rwa [Generation.lastFace_snd]
  generalize φ₀ (vertexMap z (Fin.last n).castSucc 0) = a at hX ha
  generalize φ₀ (vertexMap z (Fin.last n).castSucc (Fin.last _)) = b at hX hb
  generalize φ₁ (vertexMap z (Fin.last (n + 1)) (Fin.last _)) = c at hμ hd
  change Fin 4 at a b
  change Fin 3 at c
  replace hX : X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) a)
    ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) b) := hX
  replace hμ : pairProfile 0 X + Generation.modelBilin 0 (B s).1 v v <
    (![-2, 1 / 8, 3] : Fin 3 → ℝ) c := hμ
  generalize Generation.modelBilin 0 (B s).1 v v = m at hμ hsq
  have three : ∀ w : Fin 4, w ∈ ({1, 2, 3} : Finset (Fin 4)) → w = 1 ∨ w = 2 ∨ w = 3 := by decide
  have low : -5 / 8 ≤ X := by
    rcases three a (hsub ha) with rfl | rfl | rfl <;> simp at hX <;> linarith [hX.1]
  rcases (by decide : ∀ w : Fin 3, w ∈ ({0, 1} : Finset (Fin 3)) → w = 0 ∨ w = 1) c (hsub' hd)
    with rfl | rfl
  · have : -1 ≤ pairProfile 0 X := by
      rw [pairProfile]
      nlinarith [mul_nonneg (sq_nonneg (X - 1)) (by linarith : (0 : ℝ) ≤ X + 2)]
    simp at hμ
    linarith
  obtain ⟨w, hw, hne⟩ := not_forall₂.1 hnot
  have hzero : (0 : Fin 3) ∈ (lastFace n (face z)).1 1 := by
    rcases Finset.mem_insert.1 (hsub' hw) with e | e
    · exact e ▸ hw
    · exact absurd (Finset.mem_singleton.1 e) hne
  have h2 : (2 : Fin 4) ∉ (lastFace n (face z)).1 0 := fun hc ↦
    hno ⟨hl', Finset.singleton_subset_iff.2 hc, Finset.singleton_subset_iff.2 hzero⟩
  have h13 : (1 : Fin 4) ∈ (lastFace n (face z)).1 0 →
      (3 : Fin 4) ∈ (lastFace n (face z)).1 0 → False := fun e₁ e₃ ↦
    hsquare ⟨hl', Finset.insert_subset e₁ (Finset.singleton_subset_iff.2 e₃),
      Finset.insert_subset hzero (Finset.singleton_subset_iff.2 hd)⟩
  simp at hμ
  rcases three a (hsub ha) with rfl | rfl | rfl <;>
    rcases three b (hsub hb) with rfl | rfl | rfl <;>
    first
      | exact absurd ha h2
      | exact absurd hb h2
      | exact (h13 ha hb).elim
      | exact (h13 hb ha).elim
      | skip
  · simp at hX
    linarith [(CobordismLow.Sites.pairProfile_cut_left (X := X) (by linarith [hX.1])
      (by linarith [hX.2])).1]
  · simp at hX
    linarith [CobordismLow.Sites.pairProfile_right (t := 0) le_rfl (X := X) (by linarith [hX.1])]

/-- **Off the top the boundary of the cap has no point.** -/
theorem notMem_cubeCapBoundary {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeCornerBoundary n)).toDiagram.obj d).obj l)
    (hnot : ¬ IsTopFace n (face (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)))
    (p : Point (n + 1 + 1) l.unop.len) :
    p ∉ (((((cubeCapBoundary n).app d).app l z).1) : StructuredFamily
      (fieldStructure (labelType (n + 1 + 1))) _ (fun i ↦ (d.2.unop i).len)
        l.unop).family.total := by
  have key : ∀ y : (((part (cubeRegion n)).toDiagram ⋙
      tensorRight (Generation.framingSimplices 1 (n + 2))).obj d).obj l,
      y.1.1 = z.1 → p ∉ (((pairFamilies n 0 (Nat.le_add_left 1 (n + 1))).app d).app l y :
        StructuredFamily (fieldStructure (labelType (n + 2))) _ (fun i ↦ (d.2.unop i).len)
          l.unop).family.total := by
    intro y hy hp
    rw [Generation.pairFamilies_app] at hp
    have hmodel := (Generation.isBirthModel_pairFamilies n 0 y.1).isProfileModel_standardFrame
      (Generation.pairFraming n 0) le_rfl (by omega)
    obtain ⟨i, v, hv, -⟩ := (hmodel.isPlaced.mem_total_family_iff _ p).1 hp
    refine profileTimes_notMem_span_of_not_isTopFace (hy ▸ z.2) (hy ▸ hnot) ?_ _ v _ hv
    refine (Generation.isSome_colour_iff _).1 ?_
    cases hc : Generation.colour (y.1.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d) with
    | none => exact (Fin.cast (congrArg (fun o ↦ o.toList.length) hc) i).elim0
    | some _ => rfl
  have e : (((cubeCapBoundary n).app d).app l z).1 =
      (((Local.Sub.homOfLE (CobordismLow.Local.part_mono (Generation.cubeCornerBoundary_le n)) ≫
        Generation.cubeCap n ≫ (filtration (n + 1) 1).ι).app d).app l z) := rfl
  rw [e, Generation.cubeCap_ι]
  exact key _ rfl

/-- A composition at a degenerate vertex is the constant map on the image of the vertex. -/
theorem comp_app_const {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X _⦋0⦌)
    (l : SimplexCategoryᵒᵖ) (q : (Δ[0] : SSet.{0}).obj l) :
    (f ≫ g).app l (X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op x) =
      (SSet.const (g.app _ (f.app _ x)) : Δ[0] ⟶ Z).app l q :=
  NatTrans.naturality_apply (f ≫ g) _ x

/-- **The boundary of the cap is given by its top triangle, up to homotopy.** -/
theorem isHomotopic_precomp_cubeCapBoundary
    (τ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋0⦌)
    (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋0⦌))
    (h : ((cubeCapBoundary n).app (collarIndex n)).app (op ⦋0⦌)
      ⟨topTriangleCube n, face_topTriangleCube_mem⟩ = τ)
    (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (cubeCapBoundary n) G)
      (Canon.mapSpace.precomp (boundarySides hτ) G) := by
  refine isHomotopic_precomp_of_eq_or_forall_notMem (Q := filtration (n + 1) 0)
    (fun d l σ hσ ↦ fun p ↦ absurd p.2 (hσ p.1)) (fun d l z ↦ ?_) G
  rw [show ((boundarySides hτ).app d).app l z = _ from cubeSidesAt_app _ z]
  unfold cubeSidesValue
  split
  case isTrue htop =>
    refine Or.inl (congrArg Subtype.val ?_)
    let g : collarIndex n ⟶ d :=
      cutBack n ≫ cubeClip n ≫ (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)
    have hz : z = ((part (cubeCornerBoundary n)).toDiagram.map g).app l
        (((part (cubeCornerBoundary n)).toDiagram.obj (collarIndex n)).map
          (SimplexCategory.const l.unop ⦋0⦌ 0).op
            ⟨topTriangleCube n, face_topTriangleCube_mem⟩) :=
      Subtype.ext (topTriangleCube_comp_cutBack z.2 htop).symm
    refine ((congrArg (((cubeCapBoundary n).app d).app l) hz).trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((cubeCapBoundary n).naturality g) l) _)).trans ?_
    refine (congrArg (((filtration (n + 1) 0).toDiagram.map g).app l)
      ((NatTrans.naturality_apply ((cubeCapBoundary n).app (collarIndex n))
        (SimplexCategory.const l.unop ⦋0⦌ 0).op _).trans (congrArg _ h))).trans ?_
    rw [SSet.const_comp, Functor.map_comp]
    exact comp_app_const _ _ τ l _
  case isFalse hnot =>
    refine Or.inr ⟨notMem_cubeCapBoundary z hnot, fun p hp ↦ ?_⟩
    rw [SSet.const_comp] at hp
    obtain ⟨_, -, _, -, hq⟩ := mem_iUnion.1 hp
    obtain ⟨_, -, _, -, hq'⟩ := mem_iUnion.1 (BordismFamily.mem_total_of_mem_part _ hq)
    obtain ⟨β, -, γ₃, hγ₃, -⟩ := mem_iUnion.1 (BordismFamily.mem_total_of_mem_part _ hq')
    have hnone : Generation.colour
        (cubeClip n ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)) = none := by
      rw [Generation.colour_comp]
      cases Generation.colour (cubeClip n) with
      | none => rfl
      | some γ => exact toFun_eq_none_of_notMem (notMem_face_unlabel_comp _) γ
    have hmap := toFun_eq_none_of_notMem
      (f := cubeClip n ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d))
      fun hc ↦ by
        have := (Generation.isSome_colour_iff _).2 hc
        rw [hnone] at this
        exact absurd this Bool.false_ne_true
    exact Option.some_ne_none β (hγ₃.symm.trans (hmap γ₃))

end CobordismGeneral.Values
