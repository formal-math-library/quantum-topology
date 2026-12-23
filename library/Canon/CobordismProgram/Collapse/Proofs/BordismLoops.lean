import Canon.CobordismProgram.Collapse.Proofs.BordismMember
import Canon.CobordismProgram.Collapse.Proofs.BordismScan
import Canon.CobordismProgram.Excision.Proofs.RealisedSub
import Canon.CobordismLow.Structured.Proofs.Assembly.Over

/-!
# From realised bordisms to loops of closed submanifolds

On the diagonal, a simplex of bordisms has in each direction as many intervals as the parameter
has vertices; the means of their ends by the barycentric coordinates bound a window inside the
box which commutes strictly with the simplicial structure.  The simplex, pulled back from the
window and scanned along the heights, is a simplex of loops of closed submanifolds, compatibly
with adding heights, the simplicial structure, the labels and the subsets of the base.

## Main definitions

* `CobordismProgram.Collapse.meanLo`, `CobordismProgram.Collapse.meanHi`: the window.
* `CobordismProgram.Collapse.bordismLoop`: the loop at a stage.
* `CobordismProgram.Collapse.bordismToLoops θ`: the map of diagrams.

## Main results

* `CobordismProgram.Collapse.mapsInto_bordismToLoops`: it respects subsets of the base.
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon Canon.Bordism CobordismProgram.Submanifolds
  CobordismProgram.Stages
open CobordismLow.Opens (fieldBord value basePoint fieldBord_map_apply)
open CobordismProgram.Excision (realise realisedSub)

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {a b : SimplexCategory}

/-- The mean of the left ends by barycentric coordinates. -/
def meanLo (I : IntervalGrid (fun _ : Fin d ↦ a.len) a.len) (i : Fin d) :
    C(TopologicalSimplex a.len, ℝ) where
  toFun s := ∑ j, s j * (I i).lo j s
  continuous_toFun := continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_subtype_val).mul ((I i).continuous_lo j)

/-- The mean of the right ends by barycentric coordinates. -/
def meanHi (I : IntervalGrid (fun _ : Fin d ↦ a.len) a.len) (i : Fin d) :
    C(TopologicalSimplex a.len, ℝ) where
  toFun s := ∑ j, s j * (I i).hi j s
  continuous_toFun := continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_subtype_val).mul ((I i).continuous_hi j)

/-- The window is non-empty in every direction. -/
theorem meanLo_lt_meanHi (I : IntervalGrid (fun _ : Fin d ↦ a.len) a.len) (i : Fin d)
    (s : TopologicalSimplex a.len) : meanLo I i s < meanHi I i s := by
  show ∑ j, s j * (I i).lo j s < ∑ j, s j * (I i).hi j s
  refine Finset.sum_lt_sum
    (fun j _ ↦ mul_le_mul_of_nonneg_left ((I i).lo_lt_hi j s).le (s.2.1 j)) ?_
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < s j := by
    by_contra! h
    exact zero_lt_one.not_ge (s.2.2 ▸ Finset.sum_nonpos h)
  exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left ((I i).lo_lt_hi j s) hj⟩

/-- The window starts after the first interval starts. -/
theorem lo_zero_le_meanLo (I : IntervalGrid (fun _ : Fin d ↦ a.len) a.len) (i : Fin d)
    (s : TopologicalSimplex a.len) : (I i).lo 0 s ≤ meanLo I i s := by
  have h : (I i).lo 0 s = ∑ j, s j * (I i).lo 0 s := by
    rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  exact h.le.trans (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ((I i).monotone_lo s (Fin.zero_le j)) (s.2.1 j))

/-- The window ends before the last interval ends. -/
theorem meanHi_le_hi_last (I : IntervalGrid (fun _ : Fin d ↦ a.len) a.len) (i : Fin d)
    (s : TopologicalSimplex a.len) : meanHi I i s ≤ (I i).hi (Fin.last _) s := by
  have h : (I i).hi (Fin.last _) s = ∑ j, s j * (I i).hi (Fin.last _) s := by
    rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  exact (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ((I i).monotone_hi s (Fin.le_last j)) (s.2.1 j)).trans h.ge

/-- A mean over the vertices is one over their images. -/
theorem sum_mul_map (f : a ⟶ b) (s : TopologicalSimplex a.len) (F : Fin (b.len + 1) → ℝ) :
    ∑ j, s j * F (f.toOrderHom j) = ∑ i, TopologicalSimplex.map f s i * F i := by
  have h : ∀ i, TopologicalSimplex.map f s i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ f.toOrderHom j = i), s j := fun i ↦ by
    show (stdSimplex.map f.toOrderHom s : Fin _ → ℝ) i = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [h, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f.toOrderHom fun j ↦ s j * F (f.toOrderHom j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- The window commutes with the simplicial structure of the diagonal. -/
theorem meanLo_reindex (I : IntervalGrid (fun _ : Fin d ↦ b.len) b.len) (f : a ⟶ b) (i : Fin d) :
    meanLo (IntervalGrid.reindex (k' := fun _ ↦ a.len) I (fun _ ↦ f.toOrderHom) f) i =
      (meanLo I i).comp (TopologicalSimplex.map f) :=
  ContinuousMap.ext fun s ↦ sum_mul_map f s fun j ↦ (I i).lo j (TopologicalSimplex.map f s)

/-- The window commutes with the simplicial structure of the diagonal. -/
theorem meanHi_reindex (I : IntervalGrid (fun _ : Fin d ↦ b.len) b.len) (f : a ⟶ b) (i : Fin d) :
    meanHi (IntervalGrid.reindex (k' := fun _ ↦ a.len) I (fun _ ↦ f.toOrderHom) f) i =
      (meanHi I i).comp (TopologicalSimplex.map f) :=
  ContinuousMap.ext fun s ↦ sum_mul_map f s fun j ↦ (I i).hi j (TopologicalSimplex.map f s)

variable {m : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  (σ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m
    (fun _ ↦ a.len) a)

/-- The members of a simplex on the diagonal, in `q` heights. -/
def diagonalMember (q : ℕ) :
    TopologicalSimplex a.len → Member (kind (colours θ m) (d + q)) :=
  windowMember σ q (meanLo σ.family.intervals) (meanHi σ.family.intervals)

variable {σ} in
/-- With enough heights the member of a simplex is confined in the box. -/
theorem isMember_diagonalMember {q : ℕ} (hq : HasHeights σ q) :
    (confinedClass (kind (colours θ m) (d + q)) d d).IsMember (diagonalMember σ q) :=
  isMember_windowMember hq (meanLo_lt_meanHi _) (lo_zero_le_meanLo _) (meanHi_le_hi_last _)

/-- The loop of a simplex at a stage. -/
def bordismLoop (q : ℕ) (hq : HasHeights σ q) :
    (closedStage (colours θ m) q).obj (op a) :=
  ⟨fun s ↦ scanFrom (colours θ m) d q le_rfl (diagonalMember σ q s),
    have h := isMember_scanFrom d q le_rfl _ (isMember_diagonalMember hq)
    ⟨h.1.1, h.2⟩⟩

/-- The loops at successive stages agree along the step. -/
theorem closedStep_bordismLoop (q : ℕ) (hq : HasHeights σ q) (hq' : HasHeights σ (q + 1)) :
    (closedStep (colours θ m) q).app (op a) (bordismLoop σ q hq) = bordismLoop σ (q + 1) hq' := by
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  have h : diagonalMember σ (q + 1) s = stabilise (colours θ m) (d + q) (diagonalMember σ q s) :=
    windowMember_succ hq _ _ s
  show stepMember (colours θ m) (d + q) (y 0)
      (scanFrom (colours θ m) d q le_rfl (diagonalMember σ q s) fun i ↦ y i.succ) =
    scan (axis ⟨d + q, _⟩) (y 0)
      (scanFrom (colours θ m) d q _ (diagonalMember σ (q + 1) s) fun i ↦ y i.succ)
  rw [h]
  exact congrArg (scan _ _) (scanFrom_stabilise d q le_rfl _ _).symm

/-- A number of heights for a simplex and all larger ones. -/
def heightBound : ℕ :=
  (exists_forall_hasHeights σ).choose

/-- Beyond the bound of the heights there are enough of them. -/
theorem hasHeights_of_le {q : ℕ} (h : heightBound σ ≤ q) : HasHeights σ q :=
  (exists_forall_hasHeights σ).choose_spec q h

/-- The class of the loops of a simplex. -/
def bordismClass : ((loopGamma θ).obj m).obj (op a) :=
  (stageIncl θ m (heightBound σ)).app (op a) (bordismLoop σ _ (hasHeights_of_le σ le_rfl))

/-- Any stage from the bound on gives the class. -/
theorem stageIncl_bordismLoop {q : ℕ} (h : heightBound σ ≤ q) :
    (stageIncl θ m q).app (op a) (bordismLoop σ q (hasHeights_of_le σ h)) = bordismClass σ := by
  induction q, h using Nat.le_induction with
  | base => rfl
  | succ q h ih =>
    rw [← ih, ← closedStep_bordismLoop σ q (hasHeights_of_le σ h)]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (closedStep_stageIncl θ m q) (op a)) (bordismLoop σ q _)

variable {σ}

/-- Reindexing along the diagonal recolours the loop and pulls it back. -/
theorem bordismLoop_reindex {m' : ℕ} (α : @Quiver.Hom HigherCat.SegalGamma _ m m')
    {c : SimplexCategory} (f : c ⟶ a)
    (τ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m'
      (fun _ ↦ c.len) c)
    (hτ : τ = StructuredFamily.reindex σ (HigherCat.Bridge.toCanonGamma.map α).toFun
      (fun _ ↦ f.toOrderHom) f) {q : ℕ} (hq : HasHeights σ q) (hq' : HasHeights τ q) :
    bordismLoop τ q hq' = (closedStage (colours θ m') q).map f.op
      ((recolourStage θ α q).app (op a) (bordismLoop σ q hq)) := by
  subst hτ
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  refine Eq.trans ?_ (recolour_scanFrom α d q le_rfl _ y).symm
  refine congrArg (scanFrom (colours θ m') d q le_rfl · y) ?_
  have hlo : meanLo (IntervalGrid.reindex (k' := fun _ ↦ c.len) σ.family.intervals
      (fun _ ↦ f.toOrderHom) f) =
      fun i ↦ (meanLo σ.family.intervals i).comp (TopologicalSimplex.map f) :=
    funext (meanLo_reindex _ f)
  have hhi : meanHi (IntervalGrid.reindex (k' := fun _ ↦ c.len) σ.family.intervals
      (fun _ ↦ f.toOrderHom) f) =
      fun i ↦ (meanHi σ.family.intervals i).comp (TopologicalSimplex.map f) :=
    funext (meanHi_reindex _ f)
  refine Eq.trans ?_ (windowMember_reindex q σ α (fun _ ↦ f.toOrderHom) f
    (fun i t ↦ meanLo_lt_meanHi _ i _) (fun i t ↦ ?_) (fun i t ↦ ?_) s)
  · show windowMember _ q (meanLo (IntervalGrid.reindex σ.family.intervals _ f))
      (meanHi (IntervalGrid.reindex σ.family.intervals _ f)) s = _
    rw [hlo, hhi]
    rfl
  · exact (lo_zero_le_meanLo _ i t).trans_eq
      (congrArg (fun A ↦ A t) (meanLo_reindex σ.family.intervals f i))
  · exact (congrArg (fun B ↦ B t) (meanHi_reindex σ.family.intervals f i)).symm.trans_le
      (meanHi_le_hi_last _ i t)

/-- Reindexing along the diagonal moves the classes as the functor does. -/
theorem bordismClass_reindex {m' : ℕ} (α : @Quiver.Hom HigherCat.SegalGamma _ m m')
    {c : SimplexCategory} (f : c ⟶ a)
    (τ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m'
      (fun _ ↦ c.len) c)
    (hτ : τ = StructuredFamily.reindex σ (HigherCat.Bridge.toCanonGamma.map α).toFun
      (fun _ ↦ f.toOrderHom) f) :
    bordismClass τ = ((loopGamma θ).obj m').map f.op
      (((loopGamma θ).map α).app (op a) (bordismClass σ)) := by
  let q := max (heightBound σ) (heightBound τ)
  rw [← stageIncl_bordismLoop τ (le_max_right _ _ : _ ≤ q),
    ← stageIncl_bordismLoop σ (le_max_left _ _ : _ ≤ q),
    bordismLoop_reindex α f τ hτ (hasHeights_of_le σ (le_max_left _ _))]
  refine (NatTrans.naturality_apply (stageIncl θ m' q) f.op _).trans (congrArg _ ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (recolourStage_stageIncl θ α q) (op a)) _

variable (θ)

/-- Maps of the realisation between levels of the diagonal reindex. -/
theorem realise_map_apply (i : CobordismLow.Local.Index 0) {l l' : SimplexCategoryᵒᵖ} (u : l ⟶ l')
    (σ : (((realise d).obj (fieldBord (structureClassType d (Frames θ)))).obj i).obj l) :
    (((realise d).obj (fieldBord (structureClassType d (Frames θ)))).obj i).map u σ =
      StructuredFamily.reindex σ
        (HigherCat.Bridge.toCanonGamma.map (𝟙 i.1)).toFun
        (fun _ ↦ u.unop.toOrderHom) u.unop := by
  refine (fieldBord_map_apply _ _).trans ((StructuredFamily.reindex_reindex σ _ _ _ _ _ _).trans ?_)
  rw [Category.id_comp]
  congr 1
  all_goals exact funext fun _ ↦ OrderHom.ext _ _ rfl

/-- The map of the bordisms to the loops of closed submanifolds. -/
def bordismToLoops : (realise d).obj (fieldBord (structureClassType d (Frames θ))) ⟶
    CategoryTheory.Prod.fst _ (Fin 0 → SimplexCategory)ᵒᵖ ⋙ loopGamma θ where
  app i :=
    { app := fun l ↦ ↾fun σ ↦ bordismClass (θ := θ) (m := i.1) (a := l.unop) σ
      naturality := fun l l' u ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (bordismClass_reindex (θ := θ) (m := i.1) (a := l.unop) (σ := σ) (𝟙 i.1) u.unop _
          (realise_map_apply θ i u σ)).trans (congrArg _ (ConcreteCategory.congr_hom
            (NatTrans.congr_app ((loopGamma θ).map_id i.1) l) _)) }
  naturality i i' v := NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine (bordismClass_reindex (θ := θ) (m := i.1) (a := l.unop) (σ := σ) v.1 (𝟙 l.unop) _
      ((fieldBord_map_apply _ _).trans rfl)).trans ?_
    exact ConcreteCategory.congr_hom (((loopGamma θ).obj i'.1).map_id l) _)

/-- The map sends the bordisms over a subset of the base to the loops over it. -/
theorem mapsInto_bordismToLoops (T : Set X) :
    CobordismLow.Local.Sub.MapsInto (bordismToLoops θ)
      (realisedSub (CobordismLow.valuesOver
        (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X))
        (fun _ _ ↦ rfl) T))
      (overSub θ T) := by
  intro i l σ hσ
  refine ⟨_, bordismLoop (θ := θ) (m := i.1) (a := l.unop) σ _ (hasHeights_of_le _ le_rfl),
    fun s y ↦ ValuesIn.scanFrom (fun w e he ↦ ?_) d _ le_rfl y, rfl⟩
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
  unfold boxMember at he'
  split_ifs at he' with h
  obtain rfl := Option.some_injective _ he'
  have key : ∀ (N : ℕ) c, (classValue θ (toCoords d N) c).1 =
      CobordismLow.classBase (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ :
        C(Frames θ, X)) (fun _ _ ↦ rfl) c := fun N c ↦ Quotient.inductionOn c fun z ↦ rfl
  show (classValue θ _ _).1 ∈ T
  rw [key]
  exact hσ _

end CobordismProgram.Collapse
