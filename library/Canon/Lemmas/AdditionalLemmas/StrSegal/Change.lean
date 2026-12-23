import Canon.Lemmas.AdditionalLemmas.PlanePullback.Framing
import Canon.Lemmas.AdditionalLemmas.StrSegal.Basic
import Canon.Lemmas.AdditionalLemmas.StrSegal.Projection

/-!
# Changes of coordinates in families of structured bordisms

A family of bordisms with a structure on its vertical tangent bundle is pulled back along a change
of coordinates. The vertical tangent vectors of the pullback go to the family by the orthogonal
projection onto its vertical tangent spaces. This identifies the tangent spaces if the coordinates
never fall, and it depends on no choice.

## Main definitions

* `AdditionalLemmas.StrSegal.IsSteady`: the orthogonal projections identify the tangent spaces.
* `AdditionalLemmas.StrSegal.strChange`: the pullback of a structured family.
* `AdditionalLemmas.StrSegal.hat`: the structure of a family on all vectors.

## Main results

* `AdditionalLemmas.StrSegal.isSteady_of_deriv_nonneg`: the coordinates that never fall.
-/

open Set HigherBord Bundle AdditionalLemmas.PBordSegal Filter Topology
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.StrSegal

variable {r n d l m : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] {i : Fin d} {K : ∀ j, IntSimplex (k' j) m}
  {φ : Fin d → ℝ → ExtSimplex m → ℝ} {γ : ℝ → ExtSimplex m → ExtSimplex l}

/-- The derivative of a map which sends `M` to `N` near `x` sends tangent vectors to tangent
vectors. -/
theorem map_mem_tangentSpace {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set V} {N : Set W} {x : V}
    {c : ℕ} {G : V → Fin c → ℝ} (hG : IsLocalEquation M x G) (hx : x ∈ M) {f : V → W}
    {f' : V →L[ℝ] W} (hf : HasFDerivAt f f' x) (hfN : ∀ᶠ y in 𝓝 x, y ∈ M → f y ∈ N) {v : V}
    (hv : v ∈ tangentSpace M x) : f' v ∈ tangentSpace N (f x) := by
  rw [tangentSpace_eq_ker hG hx] at hv
  obtain ⟨γ, hγ, h0, hM⟩ := hG.exists_curve hx (by simpa using hv)
  have hf' : HasFDerivAt f f' (γ 0) := h0 ▸ hf
  refine mem_tangentSpace_of_hasDerivAt (γ := f ∘ γ) (hf'.comp_hasDerivAt 0 hγ)
    (by rw [Function.comp_apply, h0]) ?_
  filter_upwards [hM, hγ.continuousAt.tendsto.eventually (h0.symm ▸ hfN)] with t ht h using h ht

/-- The image of a point of the family after a change of coordinates. -/
def changeTotal (i : Fin d) (φ : Fin d → ℝ → ExtSimplex m → ℝ) (γ : ℝ → ExtSimplex m → ExtSimplex l)
    (x : Total r d m) : Total r d l :=
  (x.1, changeMap i φ γ x.2)

/-- After a change of coordinates the orthogonal projections onto the vertical tangent spaces of a
family are injective on the new vertical tangent spaces. -/
def IsSteady (σ : PBordSimplex r n d k l) (h : IsChange i σ.I K φ γ) : Prop :=
  ∀ x ∈ (change σ h).M, ∀ v ∈ verticalSpace (change σ h).M x,
    proj (verticalSpace σ.M (changeTotal i φ γ x)) v = 0 → v = 0

/-- The derivative of a change of coordinates sends vertical tangent vectors of the pullback to
tangent vectors of the family. -/
theorem mem_tangentSpace_of_mem_change {σ : PBordSimplex r n d k l} {h : IsChange i σ.I K φ γ}
    {x : Total r d m} (hx : x ∈ (change σ h).M) {v : (Fin r → ℝ) × (Fin d → ℝ)}
    (hv : v ∈ verticalSpace (change σ h).M x) :
    (v.1, fun j => v.2 j * deriv (φ j · x.2.2) (x.2.1 j),
      v.2 i • deriv (fun t => (γ t x.2.2).1) (x.2.1 i)) ∈
        tangentSpace (Total.toAmbient '' σ.M) (changeTotal i φ γ x).toAmbient := by
  choose f hf hfφ using h.smooth_φ
  obtain ⟨g, hg, hgγ⟩ := h.smooth_γ
  obtain ⟨c, G, -, hG, -⟩ := exists_equation_change σ h hx.1 hx.2
  have hΦ := contDiff_ambientChange (r := r) (i := i) hf hg
  have hv' := map_mem_tangentSpace hG ⟨x, hx, rfl⟩
    (hΦ.differentiable (by simp) x.toAmbient).hasFDerivAt (N := Total.toAmbient '' σ.M)
    (Eventually.of_forall fun y hy => by
      obtain ⟨y, hy, rfl⟩ := hy
      rw [ambientChange_toAmbient hfφ hgγ]
      exact ⟨_, hy.2, rfl⟩) hv
  have h₁ : ∀ j, fderiv ℝ (f j) (x.2.1 j, x.2.2.1) (v.2 j, 0) =
      v.2 j * deriv (φ j · x.2.2) (x.2.1 j) := fun j => by
    have h₀ := map_zero (fderiv ℝ (f j) (x.2.1 j, x.2.2.1))
    rw [fderiv_track (hf j), show ((0, 0) : ℝ × (Fin (m + 1) → ℝ)) = 0 from rfl, h₀]
    simp only [hfφ, add_zero, smul_eq_mul]
  have h₂ : fderiv ℝ g (x.2.1 i, x.2.2.1) (v.2 i, 0) =
      v.2 i • deriv (fun t => (γ t x.2.2).1) (x.2.1 i) := by
    have h₀ := map_zero (fderiv ℝ g (x.2.1 i, x.2.2.1))
    rw [fderiv_track hg, show ((0, 0) : ℝ × (Fin (m + 1) → ℝ)) = 0 from rfl, h₀]
    simp only [hgγ, add_zero]
  have h₃ : ∑ j, deriv (fun t => (γ t x.2.2).1) (x.2.1 i) j = 0 := by
    have hd : DifferentiableAt ℝ (fun t => (γ t x.2.2).1) (x.2.1 i) := by
      simp only [← hgγ]
      exact (hg.differentiable (by simp) _).comp _ (by fun_prop)
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hasDerivAt_pi.1 hd.hasDerivAt j
    simp only [ExtSimplex.sum_eq_one] at h
    exact h.unique (hasDerivAt_const _ _)
  have e : fderiv ℝ (ambientChange i f g r) x.toAmbient (v.1, v.2, 0) =
      (v.1, fun j => v.2 j * deriv (φ j · x.2.2) (x.2.1 j),
        v.2 i • deriv (fun t => (γ t x.2.2).1) (x.2.1 i)) := by
    rw [fderiv_ambientChange hf hg]
    refine Prod.ext rfl (Prod.ext (funext h₁) ?_)
    change fderiv ℝ g (x.2.1 i, x.2.2.1) (v.2 i, 0) + (∑ j : Fin (m + 1), (0 : ℝ) -
      ∑ j, fderiv ℝ g (x.2.1 i, x.2.2.1) (v.2 i, 0) j) • _ = _
    rw [h₂]
    simp [← Finset.mul_sum, h₃]
  rw [← e]
  change _ ∈ tangentSpace _ (Total.toAmbient (x.1, changeMap i φ γ x.2))
  rw [← ambientChange_toAmbient hfφ hgγ]
  exact hv'

/-- Changes of coordinates that never fall, at fixed parameters, are steady. -/
theorem isSteady_of_deriv_nonneg {K : ∀ j, IntSimplex (k' j) l} {φ : Fin d → ℝ → ExtSimplex l → ℝ}
    {σ : PBordSimplex r n d k l} {h : IsChange i σ.I K φ fun _ s => s}
    (hφ : ∀ q ∈ boxFamily K, ∀ j, 0 ≤ deriv (φ j · q.2) (q.1 j)) : IsSteady σ h := by
  intro x hx v hv hv₀
  have hv' := mem_tangentSpace_of_mem_change hx hv
  rw [deriv_const, smul_zero] at hv'
  have h₀ := sum_eq_zero_of_proj_eq_zero hv₀ (w := (v.1, fun j => v.2 j * deriv (φ j · x.2.2)
    (x.2.1 j))) (mem_verticalSpace_iff.2 hv')
  have h₁ : ∀ j, 0 ≤ v.2 j * (v.2 j * deriv (φ j · x.2.2) (x.2.1 j)) := fun j => by
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hφ _ hx.1 j)
  have h₂ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (v.1 j))
    (Finset.sum_nonneg fun j _ => h₁ j)).1 h₀
  have h₃ : v.1 = 0 := funext fun j => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v.1 j)).1 h₂.1 j
      (Finset.mem_univ j))
  -- where a direction does not vanish, the family is cut
  have h₄ : ∀ j, v.2 j ≠ 0 → φ j (x.2.1 j) x.2.2 ∈ cuts (σ.I j) x.2.2 := fun j hj => by
    have h₅ := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h₁ j).1 h₂.2 j (Finset.mem_univ j)
    exact h.rise _ hx.1 j (by simpa [hj] using h₅)
  refine Prod.ext h₃ (by_contra fun hv₂ => ?_)
  obtain ⟨j₀, hj₀, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin d)) {j | v.2 j ≠ 0}
    (Function.ne_iff.1 hv₂)
  obtain ⟨c, G, -, hG, -, hdir⟩ := exists_equation σ
    (x := changeTotal i φ (fun _ s => s) x) hx.2
  obtain ⟨e, he, he₂, he₁⟩ := hdir v.2 0 (by simp)
  have h₆ : (e.1, e.2.1) ∈ verticalSpace σ.M (changeTotal i φ (fun _ s => s) x) := by
    rw [mem_verticalSpace_iff, tangentSpace_eq_ker hG ⟨_, hx.2, rfl⟩, ← he₂]
    exact he
  have h₇ := sum_eq_zero_of_proj_eq_zero hv₀ h₆
  rw [h₃] at h₇
  have h₈ : ∑ j, v.2 j * v.2 j = 0 := by
    rw [← h₇]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : v.2 j = 0
    · rw [hj, zero_mul, zero_mul]
    · rw [he₁ j j₀ (not_lt.1 (hmin j hj)) (h₄ j₀ hj₀)]
  exact hj₀ (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg (v.2 j)).1 h₈ j₀ (Finset.mem_univ j₀)))

/-- The map of total spaces given by a change of coordinates is continuous. -/
theorem continuous_changeTotal (σ : PBordSimplex r n d k l) (h : IsChange i σ.I K φ γ) :
    Continuous fun x : (change σ h).M => (⟨changeTotal i φ γ x, x.2.2⟩ : σ.M) :=
  ((continuous_fst.prodMk (h.continuous.comp continuous_snd)).comp
    continuous_subtype_val).subtype_mk _

/-- The orthogonal projections of the vertical tangent vectors are continuous. -/
theorem continuous_proj_change (σ : PBordSimplex r n d k l) (h : IsChange i σ.I K φ γ) :
    Continuous fun q : verticalBundle (change σ h).M =>
      proj (verticalSpace σ.M (changeTotal i φ γ q.1.1)) q.1.2 := by
  have h₁ : Continuous fun q : verticalBundle (change σ h).M => (⟨q.1.1, q.2.1⟩ : (change σ h).M) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have h₂ := ((continuous_changeTotal σ h).comp h₁).prodMk
    (continuous_snd.comp (continuous_subtype_val (p := (· ∈ verticalBundle (change σ h).M))))
  exact ((continuous_proj σ).comp h₂).congr fun q => rfl

/-- **The pullback of a family** of structured bordisms along a change of coordinates. -/
def strChange (σ : StrSimplex F E r n d k l) (h : IsChange i σ.I K φ γ)
    (hs : IsSteady σ.toPBordSimplex h) : StrSimplex F E r n d k' m :=
  strPullback σ (change σ.toPBordSimplex h) (continuous_changeTotal σ.toPBordSimplex h)
    (A := fun x => ((proj (verticalSpace σ.M (changeTotal i φ γ x.1))).codRestrict _
      (proj_mem _)).domRestrict _)
    (fun x => (injective_iff_map_eq_zero _).2 fun v hv =>
      Subtype.ext (hs x x.2 v v.2 (congrArg Subtype.val hv)))
    (continuous_proj_change σ.toPBordSimplex h)

/-- The structure of a family at a point, extended to all vectors by the orthogonal projection onto
the vertical tangent space. -/
def hat (σ : StrSimplex F E r n d k l) (x : σ.M) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    TotalSpace F E :=
  σ.total ⟨(x.1, proj (verticalSpace σ.M x.1) v), x.2, proj_mem _ _⟩

/-- On vertical tangent vectors nothing changes. -/
theorem hat_eq_total (σ : StrSimplex F E r n d k l) (q : verticalBundle σ.M) :
    hat σ ⟨q.1.1, q.2.1⟩ q.1.2 = σ.total q :=
  σ.total_congr (Prod.ext rfl (proj_of_mem q.2.2))

/-- The structure at equal points. -/
theorem hat_congr (σ : StrSimplex F E r n d k l) {x y : σ.M} (h : x.1 = y.1)
    (v : (Fin r → ℝ) × (Fin d → ℝ)) : hat σ x v = hat σ y v := by
  rw [Subtype.ext h]

/-- The structure of a family under a change of the parameters. -/
theorem hat_spatial (σ : StrSimplex F E r n d k l) (f : Fin (m + 1) → Fin (l + 1))
    (x : (σ.spatial f).M) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    hat (σ.spatial f) x v = hat σ ⟨Total.map f x.1, x.2⟩ v :=
  (σ.spatial_total f _).trans (σ.total_congr (Prod.ext rfl
    (congrArg (proj · v) (σ.toPBordSimplex.verticalSpace_spatial f x.1 x.2))))

/-- The structure of a part of a family. -/
theorem hat_reindex (σ : StrSimplex F E r n d k l) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (x : (σ.reindex g).M) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    hat (σ.reindex g) x v = hat σ ⟨x.1, x.2.1⟩ v :=
  (σ.reindex_total g _).trans (σ.total_congr (Prod.ext rfl
    (congrArg (proj · v) (verticalSpace_inter_box σ.M _ x.2.2))))

/-- The structure of the pullback. -/
theorem total_strChange {σ : StrSimplex F E r n d k l} {h : IsChange i σ.I K φ γ}
    {hs : IsSteady σ.toPBordSimplex h} (q : verticalBundle (strChange σ h hs).M) :
    (strChange σ h hs).total q = hat σ ⟨changeTotal i φ γ q.1.1, q.2.1.2⟩ q.1.2 := rfl

end AdditionalLemmas.StrSegal
