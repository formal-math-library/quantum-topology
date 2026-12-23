import Canon.CobordismLow.Structured.Proofs.Stage.Deformations

/-!
# Weak equivalences from lifts after collapsing a collar of the boundary

Let the simplices of the target of a map of Kan complexes have pullbacks along continuous maps of
parameters.  The map is a weak equivalence when each simplex of the target with a lift on its
boundary has, after a pullback along a map of the simplex to itself fixing the boundary, a lift
which extends the given one.  Such a map may collapse a collar of the boundary onto the boundary.

## Main results

* `CobordismSingularities.Collar.exists_boundaryCollapse`: a map fixing the boundary and taking a
  closed collar of each face into that face.
* `CobordismSingularities.Collar.isWeakEquivalence_of_collapsed_lifts`: the criterion.
* `CobordismSingularities.Collar.isWeakEquivalence_of_collar_extensions`: it is enough that lifts
  given on a collar of the boundary, pulled back from the faces, extend from the boundary.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- A map of a topological simplex to itself which fixes the boundary and takes the points at
which a coordinate is least, and at most half of that of the barycentre, to the points at which
this coordinate vanishes. -/
theorem exists_boundaryCollapse (l : ℕ) :
    ∃ ρ : C(TopologicalSimplex l, TopologicalSimplex l),
      (∀ s, (∃ j, s.1 j = 0) → ρ s = s) ∧
        ∀ s j, (∀ i, s.1 j ≤ s.1 i) → s.1 j ≤ (2 * ((l : ℝ) + 1))⁻¹ → (ρ s).1 j = 0 := by
  let μ : TopologicalSimplex l → ℝ := fun s ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ s.1 i
  have hμc : Continuous μ := Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    (continuous_apply i).comp continuous_subtype_val
  have hμle : ∀ s i, μ s ≤ s.1 i := fun s i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hμ0 : ∀ s, 0 ≤ μ s := fun s ↦ Finset.le_inf' _ _ fun i _ ↦ s.2.1 i
  set N : ℝ := (l : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hμN : ∀ s, N * μ s ≤ 1 := fun s ↦ by
    rw [← s.2.2]
    exact (le_of_eq (by simp [hN])).trans (Finset.sum_le_sum fun i _ ↦ hμle s i)
  -- the amount subtracted from all coordinates before normalising
  let κ : TopologicalSimplex l → ℝ := fun s ↦ min (μ s) (N⁻¹ - μ s)
  have hκN : ∀ s, N * κ s ≤ 1 / 2 := fun s ↦ by
    have h1 : N * κ s ≤ N * μ s := mul_le_mul_of_nonneg_left (min_le_left _ _) hN0.le
    have h2 : N * κ s ≤ N * (N⁻¹ - μ s) := mul_le_mul_of_nonneg_left (min_le_right _ _) hN0.le
    rw [mul_sub, mul_inv_cancel₀ hN0.ne'] at h2
    linarith
  let ρ : C(TopologicalSimplex l, TopologicalSimplex l) :=
    ⟨fun s ↦ ⟨fun j ↦ (s.1 j - κ s) / (1 - N * κ s),
      fun j ↦ div_nonneg (sub_nonneg.2 ((min_le_left _ _).trans (hμle s j)))
        (by linarith [hκN s]),
      by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, s.2.2]
        have : ∑ _j : Fin (l + 1), κ s = N * κ s := by simp [hN]
        rw [this, div_self]
        linarith [hκN s]⟩,
    Continuous.subtype_mk (continuous_pi fun j ↦
      (((continuous_apply j).comp continuous_subtype_val).sub
        (hμc.min (continuous_const.sub hμc))).div
        (continuous_const.sub (continuous_const.mul (hμc.min (continuous_const.sub hμc))))
        fun s ↦ (by linarith [hκN s] : (0 : ℝ) < 1 - N * κ s).ne') _⟩
  refine ⟨ρ, fun s ⟨j, hj⟩ ↦ ?_, fun s j hj hle ↦ ?_⟩
  · have hμs : μ s = 0 := le_antisymm (hj ▸ hμle s j) (hμ0 s)
    have hκs : κ s = 0 := by simp [κ, hμs, hN0.le]
    exact Subtype.ext (funext fun i ↦ by simp [ρ, hκs])
  · have hμs : μ s = s.1 j :=
      le_antisymm (hμle s j) (Finset.le_inf' _ _ fun i _ ↦ hj i)
    have hκs : κ s = s.1 j := by
      rw [mul_inv] at hle
      simp only [κ, hμs]
      exact min_eq_left (by linarith)
    show (s.1 j - κ s) / (1 - N * κ s) = 0
    rw [hκs, sub_self, zero_div]

/-- The segments from the identity to a map of a topological simplex to itself. -/
theorem exists_segments {l : ℕ} (ρ : C(TopologicalSimplex l, TopologicalSimplex l)) :
    ∃ h : C(unitInterval × TopologicalSimplex l, TopologicalSimplex l),
      (∀ s, h (0, s) = s) ∧ (∀ s, h (1, s) = ρ s) ∧ ∀ t s, ρ s = s → h (t, s) = s := by
  refine ⟨⟨fun q ↦ ⟨(1 - (q.1 : ℝ)) • q.2.1 + (q.1 : ℝ) • (ρ q.2).1,
    convex_stdSimplex ℝ _ q.2.2 (ρ q.2).2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩, fun s ↦ ?_, fun s ↦ ?_, fun t s hs ↦ ?_⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · refine Subtype.ext ?_
    show (1 - (t : ℝ)) • s.1 + (t : ℝ) • (ρ s).1 = s.1
    rw [hs, ← add_smul, sub_add_cancel, one_smul]

variable {A B : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B]

/-- **Lifts after a collapse give weak equivalences.** A map of Kan complexes is a weak equivalence
when each simplex of the target with a lift of its boundary has a pullback, along a map fixing
the boundary, with a lift extending that one. -/
theorem isWeakEquivalence_of_collapsed_lifts (f : A ⟶ B)
    (pull : ∀ {a b : ℕ}, C(TopologicalSimplex a, TopologicalSimplex b) → B _⦋b⦌ → B _⦋a⦌)
    (pull_map : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (y : B _⦋b⦌),
      pull (TopologicalSimplex.map α) y = B.map α.op y)
    (pull_pull : ∀ {a b c : ℕ} (v : C(TopologicalSimplex a, TopologicalSimplex b))
      (u : C(TopologicalSimplex b, TopologicalSimplex c)) (y : B _⦋c⦌),
      pull v (pull u y) = pull (u.comp v) y)
    (h : ∀ (l : ℕ) (σ : (∂Δ[l] : SSet.{0}) ⟶ A) (y : B _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌)
        (hα : SSet.stdSimplex.objEquiv.{0}.symm α ∈ (SSet.boundary.{0} l).obj (op ⦋a⦌)),
        f.app _ (σ.app _ ⟨_, hα⟩) = B.map α.op y) →
      ∃ (ρ : C(TopologicalSimplex l, TopologicalSimplex l)) (x : A _⦋l⦌),
        (∀ s, (∃ j, s.1 j = 0) → ρ s = s) ∧
        (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌)
          (hα : SSet.stdSimplex.objEquiv.{0}.symm α ∈ (SSet.boundary.{0} l).obj (op ⦋a⦌)),
          A.map α.op x = σ.app _ ⟨_, hα⟩) ∧
        f.app _ x = pull ρ y) :
    Canon.IsWeakEquivalence f := by
  refine isWeakEquivalence_of_deformed_lifts f (fst _ _) (fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀]) rfl fun l σ τ hστ ↦ ?_
  let y : B _⦋l⦌ := SSet.yonedaEquiv τ
  have hτ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Δ[l] : SSet.{0}).obj L),
      τ.app L z = B.map (SSet.stdSimplex.objEquiv z).op y := fun {L} z ↦ by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  have hbd : ∀ {L : SimplexCategoryᵒᵖ} (z : (∂Δ[l] : SSet.{0}).obj L),
      f.app L (σ.app L z) = B.map (SSet.stdSimplex.objEquiv z.1).op y := fun {L} z ↦
    (congrArg (fun g ↦ g.app L z) hστ).trans (hτ z.1)
  obtain ⟨ρ, x, hρ, hx, hfx⟩ := h l σ y fun α hα ↦
    (hbd ⟨_, hα⟩).trans (by rw [Equiv.apply_symm_apply])
  obtain ⟨seg, seg₀, seg₁, segfix⟩ := exists_segments ρ
  let param : ∀ {L : SimplexCategoryᵒᵖ}, ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L →
      C(TopologicalSimplex L.unop.len, TopologicalSimplex l) := fun z ↦
    seg.comp ((edgeParam z.2).prodMk (TopologicalSimplex.map (SSet.stdSimplex.objEquiv z.1)))
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ B :=
    { app := fun L ↦ ↾fun z ↦ pull (a := L.unop.len) (param z) y
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Eq.trans ?_
          (pull_map (a := L'.unop.len) (b := L.unop.len) g.unop (pull (param z) y))
        rw [pull_pull]
        refine congrArg (fun w ↦ pull w y) (ContinuousMap.ext fun s ↦ congrArg seg ?_)
        refine Prod.ext (DFunLike.congr_fun (edgeParam_map g z.2) s) ?_
        exact DFunLike.congr_fun (TopologicalSimplex.map_comp g.unop
          (SSet.stdSimplex.objEquiv z.1)) s }
  refine ⟨SSet.yonedaEquiv.symm x, G, fst _ _ ≫ σ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SSet.ι₀, SSet.ι₁]
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
    refine (hx (a := L.unop.len) α hz).symm.trans ?_
    change A.map α.op x =
      A.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.symm α)).op x
    rw [Equiv.apply_symm_apply]
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Eq.trans ?_ ((pull_map (a := L.unop.len) (b := l)
      (SSet.stdSimplex.objEquiv z) y).trans ?_)
    · refine congrArg (fun w ↦ pull w y) (ContinuousMap.ext fun s ↦ ?_)
      refine Eq.trans (congrArg seg ?_) (seg₀ _)
      exact Prod.ext (Subtype.ext (edgeParam_ι₀ z s)) rfl
    · refine (hτ z).symm.trans ?_
      simp [SSet.ι₁]
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
    refine Eq.trans ?_ (((congrArg (B.map α.op) hfx).trans
      ((pull_map (a := L.unop.len) (b := l) α _).symm.trans
        (pull_pull _ _ _))).symm.trans (NatTrans.naturality_apply f α.op x).symm)
    refine congrArg (fun w ↦ pull w y) (ContinuousMap.ext fun s ↦ ?_)
    refine (congrArg seg (Prod.ext (Subtype.ext (edgeParam_ι₁ _ s)) ?_)).trans (seg₁ _)
    exact congrArg (fun β ↦ TopologicalSimplex.map β s) (Equiv.apply_symm_apply _ α)
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨z, hz⟩, t⟩ ↦ ?_
    refine Eq.trans ?_ ((pull_map (a := L.unop.len) (b := l)
      (SSet.stdSimplex.objEquiv z) y).trans (hbd ⟨z, hz⟩).symm)
    refine congrArg (fun w ↦ pull w y) (ContinuousMap.ext fun s ↦ segfix _ _ (hρ _ ?_))
    obtain ⟨j, hj⟩ : ∃ j, j ∉ range (SSet.stdSimplex.objEquiv z).toOrderHom := not_forall.1 hz
    exact ⟨j, (TopologicalSimplex.face_eq_map _ s ▸
      TopologicalSimplex.face_apply_eq_zero _ s hj : _)⟩

/-- **Extensions from collars give weak equivalences.** A map of Kan complexes is a weak
equivalence when its vertices lift and each simplex of the target whose members over a closed
collar of the boundary are those of the faces, pulled back along a retraction, of lifts agreeing
there has a lift with these faces. -/
theorem isWeakEquivalence_of_collar_extensions (f : A ⟶ B)
    (pull : ∀ {a b : ℕ}, C(TopologicalSimplex a, TopologicalSimplex b) → B _⦋b⦌ → B _⦋a⦌)
    (pull_map : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (y : B _⦋b⦌),
      pull (TopologicalSimplex.map α) y = B.map α.op y)
    (pull_pull : ∀ {a b c : ℕ} (v : C(TopologicalSimplex a, TopologicalSimplex b))
      (u : C(TopologicalSimplex b, TopologicalSimplex c)) (y : B _⦋c⦌),
      pull v (pull u y) = pull (u.comp v) y)
    (member : ∀ {l : ℕ}, A _⦋l⦌ → TopologicalSimplex l → A _⦋0⦌)
    (member_map : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (x : A _⦋b⦌) (s : TopologicalSimplex a),
      member (A.map α.op x) s = member x (TopologicalSimplex.map α s))
    (app_member : ∀ {l : ℕ} (x : A _⦋l⦌) (s : TopologicalSimplex l),
      f.app _ (member x s) = pull (ContinuousMap.const _ s) (f.app _ x))
    (h₀ : Function.Surjective (f.app (op ⦋0⦌)))
    (h : ∀ (l : ℕ) (y : B _⦋l + 1⦌) (C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)))
      (r : ∀ j, C(C j, TopologicalSimplex l)) (x : Fin (l + 2) → A _⦋l⦌),
      (∀ j, IsClosed (C j)) →
      (∀ s, (∃ j, s.1 j = 0) → (⋃ j, C j) ∈ nhds s) →
      (∀ j t, ∃ hs : TopologicalSimplex.map (SimplexCategory.δ j) t ∈ C j, r j ⟨_, hs⟩ = t) →
      (∀ j, f.app _ (x j) = B.map (SimplexCategory.δ j).op y) →
      (∀ j (s : C j), f.app _ (member (x j) (r j s)) = pull (ContinuousMap.const _ s.1) y) →
      (∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
        member (x j) (r j ⟨s, hs⟩) = member (x j') (r j' ⟨s, hs'⟩)) →
      ∃ x', f.app _ x' = y ∧ ∀ j, A.map (SimplexCategory.δ j).op x' = x j) :
    Canon.IsWeakEquivalence f := by
  classical
  refine isWeakEquivalence_of_collapsed_lifts f pull pull_map pull_pull fun l σ y hσ ↦ ?_
  cases l with
  | zero =>
    obtain ⟨x, hx⟩ := h₀ y
    refine ⟨ContinuousMap.id _, x, fun _ _ ↦ rfl, fun α hα ↦ ?_, ?_⟩
    · exact absurd (fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ i⟩) hα
    · rw [hx, show ContinuousMap.id _ = TopologicalSimplex.map (𝟙 (⦋0⦌ : SimplexCategory)) from
        ContinuousMap.ext fun s ↦ by simp, pull_map]
      simp
  | succ l =>
    obtain ⟨ρ, hρ, hcollar⟩ := exists_boundaryCollapse (l + 1)
    set c : ℝ := (2 * (((l + 1 : ℕ) : ℝ) + 1))⁻¹ with hc
    let C : Fin (l + 2) → Set (TopologicalSimplex (l + 1)) := fun j ↦
      {s | (∀ i, s.1 j ≤ s.1 i) ∧ s.1 j ≤ c}
    have hC : ∀ j, IsClosed (C j) := fun j ↦ by
      have hj : ∀ i, Continuous fun s : TopologicalSimplex (l + 1) ↦ s.1 i := fun i ↦
        (continuous_apply i).comp continuous_subtype_val
      simp only [C, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i ↦ isClosed_le (hj j) (hj i)).inter
        (isClosed_le (hj j) continuous_const)
    have hδ : ∀ (j : Fin (l + 2)) (t : TopologicalSimplex l),
        (TopologicalSimplex.map (SimplexCategory.δ j) t).1 j = 0 := fun j t ↦ by
      rw [← TopologicalSimplex.face_eq_map]
      exact TopologicalSimplex.face_apply_eq_zero _ t fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi
    have hinj : ∀ j : Fin (l + 2), Function.Injective (SimplexCategory.δ j).toOrderHom :=
      fun j ↦ Fin.succAbove_right_injective
    -- the retractions of the collars onto the faces
    choose t ht using fun j (s : C j) ↦
      TopologicalSimplex.exists_map_δ_eq j (ρ s.1) (hcollar s.1 j s.2.1 s.2.2)
    have ht' : ∀ j s i, (t j s).1 i = (ρ s.1).1 (j.succAbove i) := fun j s i ↦ by
      rw [← ht j s, ← TopologicalSimplex.face_eq_map]
      exact (TopologicalSimplex.face_apply _ (hinj j) _ i).symm
    let r : ∀ j, C(C j, TopologicalSimplex l) := fun j ↦ ⟨t j, continuous_induced_rng.2 <|
      continuous_pi fun i ↦ by
        simp only [Function.comp_apply, ht']
        exact (continuous_apply _).comp
          (continuous_subtype_val.comp (ρ.continuous.comp continuous_subtype_val))⟩
    have hδb : ∀ {a : ℕ} (γ : ⦋a⦌ ⟶ ⦋l⦌) (j : Fin (l + 2)),
        SSet.stdSimplex.objEquiv.{0}.symm (γ ≫ SimplexCategory.δ j) ∈
          (SSet.boundary.{0} (l + 1)).obj (op ⦋a⦌) := fun γ j hs ↦ by
      obtain ⟨i, hi⟩ := hs j
      exact Fin.succAbove_ne j _ hi
    let x : Fin (l + 2) → A _⦋l⦌ := fun j ↦
      σ.app _ ⟨_, hδb (𝟙 _) j⟩
    have hx : ∀ {a : ℕ} (γ : ⦋a⦌ ⟶ ⦋l⦌) (j : Fin (l + 2)) (α : ⦋a⦌ ⟶ ⦋l + 1⦌)
        (hα : SSet.stdSimplex.objEquiv.symm α ∈ (SSet.boundary.{0} (l + 1)).obj (op ⦋a⦌)),
        γ ≫ SimplexCategory.δ j = α → A.map γ.op (x j) = σ.app _ ⟨_, hα⟩ := fun γ j α hα e ↦ by
      refine (NatTrans.naturality_apply σ γ.op _).symm.trans
        (congrArg (σ.app _) (Subtype.ext ?_))
      refine SSet.stdSimplex.objEquiv.injective ?_
      refine Eq.trans ?_ (e.trans (Equiv.apply_symm_apply _ α).symm)
      exact congrArg (γ ≫ ·) (Category.id_comp _)
    have hfx : ∀ j, f.app _ (x j) = B.map (SimplexCategory.δ j).op y := fun j ↦ by
      rw [show x j = _ from rfl, hσ, Category.id_comp]
    have hnbhd : ∀ s : TopologicalSimplex (l + 1), (∃ j, s.1 j = 0) → (⋃ j, C j) ∈ nhds s :=
        fun s ⟨j, hj⟩ ↦ by
      -- a point with a small coordinate is in a collar
      refine Filter.mem_of_superset
        ((isOpen_lt ((continuous_apply j).comp continuous_subtype_val) continuous_const).mem_nhds
          (show s.1 j < c by rw [hj]; positivity)) fun s' hs' ↦ ?_
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ s'.1 Finset.univ_nonempty
      exact mem_iUnion.2 ⟨i, fun i' ↦ hi i' (Finset.mem_univ _),
        (hi j (Finset.mem_univ _)).trans (le_of_lt hs')⟩
    have hfix : ∀ j t, ∃ hs : TopologicalSimplex.map (SimplexCategory.δ j) t ∈ C j,
        r j ⟨_, hs⟩ = t := fun j u ↦ by
      refine ⟨⟨fun i ↦ (hδ j u).trans_le ((TopologicalSimplex.map _ u).2.1 i),
        (hδ j u).trans_le (by positivity)⟩, ?_⟩
      refine TopologicalSimplex.face_injective (SimplexCategory.δ j) (hinj j) ?_
      rw [TopologicalSimplex.face_eq_map, TopologicalSimplex.face_eq_map]
      exact (ht j _).trans (hρ _ ⟨j, hδ j u⟩)
    have hface : ∀ j, f.app _ (x j) = B.map (SimplexCategory.δ j).op (pull ρ y) := fun j ↦ by
      rw [hfx, ← pull_map, ← pull_map, pull_pull]
      exact congrArg (pull · y) (ContinuousMap.ext fun u ↦ (hρ _ ⟨j, hδ j u⟩).symm)
    have hmem : ∀ j (s : C j),
        f.app _ (member (x j) (r j s)) = pull (ContinuousMap.const _ s.1) (pull ρ y) :=
        fun j s ↦ by
      rw [app_member, hfx, ← pull_map, pull_pull, pull_pull]
      exact congrArg (pull · y) (ContinuousMap.ext fun _ ↦ ht j s)
    have hagree : ∀ j j' s (hs : s ∈ C j) (hs' : s ∈ C j'),
        member (x j) (r j ⟨s, hs⟩) = member (x j') (r j' ⟨s, hs'⟩) := fun j j' s hs hs' ↦ by
      -- both are the member of the boundary at the face of the non-zero coordinates
      obtain ⟨a, α, hα, hαr⟩ := TopologicalSimplex.exists_face_range
        (Finset.univ.filter fun i ↦ (ρ s).1 i ≠ 0) (by
          obtain ⟨i, hi⟩ := TopologicalSimplex.exists_pos (ρ s)
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
      obtain ⟨z, hz⟩ := TopologicalSimplex.exists_face_eq α hα (ρ s) fun i hi ↦ by
        by_contra hne
        exact hi (hαr.symm.le (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)))
      have hout : ∀ j, s ∈ C j → j ∉ range α.toOrderHom := fun j hs hj ↦
        (Finset.mem_filter.1 (hαr.le hj)).2 (hcollar s j hs.1 hs.2)
      have key : ∀ j (hs : s ∈ C j) hb,
          member (x j) (r j ⟨s, hs⟩) = member (σ.app _ ⟨_, hb⟩ : A _⦋a⦌) z := fun j hs hb ↦ by
        obtain ⟨γ, hγ⟩ := TopologicalSimplex.exists_factor (SimplexCategory.δ j) (hinj j) α
          fun i hi ↦ by
            obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (x := i) (y := j)
              fun e ↦ hout j hs (e ▸ hi)
            exact ⟨i', hi'⟩
        rw [← hx γ j α hb hγ, member_map]
        refine congrArg (member (x j)) (TopologicalSimplex.face_injective (SimplexCategory.δ j)
          (hinj j) ?_)
        rw [← TopologicalSimplex.face_eq_map γ, TopologicalSimplex.face_comp, hγ, hz,
          TopologicalSimplex.face_eq_map]
        exact ht j ⟨s, hs⟩
      have hb : SSet.stdSimplex.objEquiv.{0}.symm α ∈
          (SSet.boundary.{0} (l + 1)).obj (op ⦋a⦌) := fun hs'' ↦ hout j hs (hs'' j)
      rw [key j hs hb, key j' hs' hb]
    obtain ⟨x', hx', hfaces⟩ := h l (pull ρ y) C r x hC hnbhd hfix hface hmem hagree
    refine ⟨ρ, x', hρ, fun α hα ↦ ?_, hx'⟩
    obtain ⟨j, γ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α hα
    rw [← hx γ j _ hα rfl, ← hfaces, op_comp, Functor.map_comp]
    rfl

end CobordismSingularities.Collar
