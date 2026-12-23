import Canon.Bridge.Proofs.HigherBord.Comparison.FramedModel
import Canon.Bridge.Proofs.HigherBord.Smoothing.Intervals

/-!
# Smoothing the intervals of a family of framed bordisms

Affine changes of time carry framings along by their derivatives, and moving inner end points
keeps them.  So smoothings of framed families with smooth end points give smoothings of all
framed families.

## Main definitions

* `HigherBord.timeScale`, `HigherBord.FramedMember.affineTime`

## Main results

* `HigherBord.IsFramedMemberFamily.affineTime`
* `HigherBord.hasFramedSmoothing_of_smoothIntervals`
-/

open Set Filter
open scoped Topology

namespace HigherBord

/-- The linear part of an affine change of time. -/
noncomputable def timeScale {d : ℕ} (a : Fin d → ℝ) :
    Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i ↦
    a i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem timeScale_apply {d : ℕ} (a : Fin d → ℝ) (e : Canon.Bordism.Ambient d) :
    timeScale a e = (e.1, fun i ↦ a i * e.2 i) :=
  rfl

/-- The inverse of an affine change of time. -/
theorem affinePointTime_inv {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, a i ≠ 0)
    (e : Canon.Bordism.Ambient d) :
    affinePointTime a⁻¹ (-(b / a)) (affinePointTime a b e) = e := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  simp only [affinePointTime, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
  field_simp [ha i]
  ring

/-- The tangent spaces of an affine image are the images under the linear part. -/
theorem span_tangentConeAt_affinePointTime {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, a i ≠ 0)
    (A : Set (Canon.Bordism.Ambient d)) (e : Canon.Bordism.Ambient d) :
    Submodule.span ℝ (tangentConeAt ℝ (affinePointTime a b '' A) (affinePointTime a b e)) =
      (Submodule.span ℝ (tangentConeAt ℝ A e)).map (timeScale a).toLinearMap := by
  have key : ∀ (a b : Fin d → ℝ) (A : Set (Canon.Bordism.Ambient d)) (e : Canon.Bordism.Ambient d),
      timeScale a '' tangentConeAt ℝ A e ⊆
        tangentConeAt ℝ (affinePointTime a b '' A) (affinePointTime a b e) := fun a b A e ↦ by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨α, Fl, hFl, c, y, hy, hyA, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hFl
    refine mem_tangentConeAt_of_seq Fl c (fun t ↦ timeScale a (y t))
      (by simpa [Function.comp_def] using ((timeScale a).continuous.tendsto 0).comp hy)
      (hyA.mono fun t ht ↦ ⟨e + y t, ht, ?_⟩) ?_
    · refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [affinePointTime, timeScale_apply]
      ring
    · simpa [Function.comp_def] using ((timeScale a).continuous.tendsto v).comp hlim
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.2 fun v hv ↦ ⟨timeScale a⁻¹ v, ?_, ?_⟩
    · refine Submodule.subset_span ?_
      have h := key a⁻¹ (-(b / a)) _ _ ⟨v, hv, rfl⟩
      rwa [affinePointTime_inv ha, ← image_comp,
        show affinePointTime a⁻¹ (-(b / a)) ∘ affinePointTime a b = id from
          funext (affinePointTime_inv ha), image_id] at h
    · exact Prod.ext rfl (funext fun i ↦ mul_inv_cancel_left₀ (ha i) _)
  · rw [Submodule.map_span]
    exact Submodule.span_mono (key a b A e)

variable {n m l : ℕ} {k : Fin n → ℕ} {P : Type} [TopologicalSpace P]

/-- A framed member with its times moved by an affine map and its vectors by the linear part. -/
noncomputable def FramedMember.affineTime (a b : Fin n → ℝ) (μ : FramedMember n m k) :
    FramedMember n m k :=
  ⟨μ.base.affineTime a b, fun e ↦ timeScale a ∘ μ.vec (affinePointTime a⁻¹ (-(b / a)) e)⟩

/-- The identical change of time. -/
theorem FramedMember.affineTime_one (μ : FramedMember n m k) : μ.affineTime 1 0 = μ := by
  refine FramedMember.ext μ.base.affineTime_one (funext fun e ↦ funext fun a ↦ ?_)
  simp [FramedMember.affineTime, timeScale_apply, affinePointTime]

/-- Affine changes of time carry framed families to framed families. -/
theorem IsFramedMemberFamily.affineTime {v : P → FramedMember n m k} (hv : IsFramedMemberFamily v)
    (a b : C(P, Fin n → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsFramedMemberFamily fun s ↦ (v s).affineTime (a s) (b s) := by
  have ha' : ∀ s i, a s i ≠ 0 := fun s i ↦ (ha s i).ne'
  have hunion : ∀ s, ((v s).base.affineTime (a s) (b s)).union =
      affinePointTime (a s) (b s) '' (v s).base.union := fun s ↦ by
    simp [FamilyMember.union, FamilyMember.affineTime, image_iUnion]
  refine (hv.isMemberFamily.affineTime a b ha).framed ?_ (fun s e he ↦ ?_) fun s e he ↦ ?_
  · have hinv : Continuous fun p : Canon.Bordism.Ambient n × P ↦
        (affinePointTime (a p.2)⁻¹ (-(b p.2 / a p.2)) p.1, p.2) := by
      refine ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ ?_)).prodMk
        continuous_snd
      have hai : Continuous fun p : Canon.Bordism.Ambient n × P ↦ a p.2 i :=
        (continuous_apply i).comp (a.continuous.comp continuous_snd)
      exact ((hai.inv₀ fun p ↦ ha' p.2 i).mul ((continuous_apply i).comp
        (continuous_snd.comp continuous_fst))).add
          (((continuous_apply i).comp (b.continuous.comp continuous_snd)).div hai
            fun p ↦ ha' p.2 i).neg
    have hmaps : MapsTo (fun p : Canon.Bordism.Ambient n × P ↦
        (affinePointTime (a p.2)⁻¹ (-(b p.2 / a p.2)) p.1, p.2))
        {p | p.1 ∈ ((v p.2).base.affineTime (a p.2) (b p.2)).union}
        {p | p.1 ∈ (v p.2).base.union} := fun p hp ↦ by
      obtain ⟨e₀, he₀, he⟩ := (hunion p.2).le hp
      show affinePointTime _ _ p.1 ∈ (v p.2).base.union
      rw [← he, affinePointTime_inv (ha' p.2)]
      exact he₀
    have hw := hv.continuousOn_vec.comp hinv.continuousOn hmaps
    refine continuousOn_pi.2 fun j ↦ ContinuousOn.prodMk ?_ (continuousOn_pi.2 fun i ↦ ?_)
    · exact continuous_fst.comp_continuousOn ((continuous_apply j).comp_continuousOn hw)
    · exact (((continuous_apply i).comp (a.continuous.comp continuous_snd)).continuousOn).mul
        ((continuous_apply i).comp_continuousOn
          (continuous_snd.comp_continuousOn ((continuous_apply j).comp_continuousOn hw)))
  · obtain ⟨e₀, he₀, rfl⟩ := (hunion s).le he
    rw [affinePointTime_inv (ha' s), hunion, span_tangentConeAt_affinePointTime (ha' s)]
    obtain ⟨hli, hspan⟩ := hv.isBasis_vec he₀
    refine ⟨hli.map' (timeScale (a s)).toLinearMap (LinearMap.ker_eq_bot.2 fun x y h ↦ ?_), ?_⟩
    · have h' : (x.1, fun i ↦ a s i * x.2 i) = ((y.1, fun i ↦ a s i * y.2 i) :
          Canon.Bordism.Ambient n) := h
      rw [Prod.ext_iff] at h'
      exact Prod.ext h'.1 (funext fun i ↦ mul_left_cancel₀ (ha' s i) (congrFun h'.2 i))
    · rw [← hspan, Submodule.map_span, ← range_comp]
      rfl
  · refine funext fun j ↦ ?_
    have h0 : affinePointTime (a s)⁻¹ (-(b s / a s)) e ∉ (v s).base.union := fun h ↦ he (by
      rw [hunion]
      refine ⟨_, h, Prod.ext rfl (funext fun i ↦ ?_)⟩
      simp only [affinePointTime, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
      field_simp [ha' s i]
      ring)
    show timeScale (a s) ((v s).vec _ j) = 0
    rw [hv.vec_eq_zero h0]
    exact map_zero _

/-- Smoothings of framed families with smooth end points give smoothings of all framed
families. -/
theorem hasFramedSmoothing_of_smoothIntervals
    (h : ∀ {l : ℕ} (F : Finset (Fin (l + 1))) (v : ExtSimplex l → FramedMember n m k),
      IsFramedMemberFamily v → IsRoomyFamily (fun s ↦ (v s).base) →
      IsSmoothOnFaces n F (fun s ↦ (v s).base) →
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).base.lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (v s).base.hi i j) →
      ∃ W : ExtSimplex l × unitInterval → FramedMember n m k, IsFramedMemberFamily W ∧
        (∀ s, W (s, 0) = v s) ∧
        (∃ p : StablePBordTuple n n m k l, p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
        IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
        ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s) :
    HasFramedSmoothing n m k := by
  intro l F v hv hr hF'
  have hF : IsSmoothOnFaces n F fun s ↦ (v s).base := hF'
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ := exists_smoothOuterEnds hv.isMemberFamily hr hF
  let W₁ : ExtSimplex l × unitInterval → FramedMember n m k :=
    fun q ↦ (v q.1).affineTime (a q) (b q)
  have hW₁ : IsFramedMemberFamily W₁ := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    show (v s).affineTime (a (s, 0)) (b (s, 0)) = v s
    rw [(hab0 s).1, (hab0 s).2, FramedMember.affineTime_one]
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      show (v s).affineTime (a (s, t)) (b (s, t)) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2, FramedMember.affineTime_one]
  have hF₁ : IsSmoothOnFaces n F fun s ↦ (W₁ (s, 1)).base :=
    IsSmoothOnFaces.congr hF fun j hj s hs ↦ congrArg FramedMember.base (h₁F j hj s 1 hs)
  have hv₁ : IsFramedMemberFamily fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨B₂, hB₂, h₂0, h₂r, h₂s, h₂part, h₂F⟩ :=
    exists_smoothInnerEnds hv₁.isMemberFamily h₁r hF₁ h₁s
  let W₂ : ExtSimplex l × unitInterval → FramedMember n m k :=
    fun q ↦ ⟨B₂ q, (W₁ (q.1, 1)).vec⟩
  have hunion : ∀ q, (B₂ q).union = (W₁ (q.1, 1)).base.union := fun q ↦
    congrArg (fun p : Fin m → Set (Canon.Bordism.Ambient n) ↦ ⋃ β, p β) (h₂part q)
  have hv₁' : IsFramedMemberFamily fun q : ExtSimplex l × unitInterval ↦ W₁ (q.1, 1) :=
    hv₁.comp ⟨Prod.fst, continuous_fst⟩
  have hW₂ : IsFramedMemberFamily W₂ := hB₂.framed
    (by simp only [hunion]; exact hv₁'.continuousOn_vec)
    (fun q e he ↦ by
      rw [hunion] at he ⊢
      exact hv₁'.isBasis_vec (s := q) he)
    fun q e he ↦ hv₁'.vec_eq_zero (s := q) (by rwa [hunion] at he)
  have h₂0' : ∀ s, W₂ (s, 0) = W₁ (s, 1) := fun s ↦ FramedMember.ext (h₂0 s) rfl
  have h₂F' : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 →
      W₂ (s, t) = W₁ (s, 1) := fun j hj s t hs ↦ FramedMember.ext (h₂F j hj s t hs) rfl
  have hF₂ : IsSmoothOnFaces n F fun s ↦ (W₂ (s, 1)).base :=
    IsSmoothOnFaces.congr hF₁ fun j hj s hs ↦ congrArg FramedMember.base (h₂F' j hj s 1 hs)
  obtain ⟨W₃, hW₃, h₃0, h₃s, h₃r, h₃F⟩ :=
    h F _ (hW₂.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) h₂r hF₂ h₂s
  have concat : ∀ {U₁ U₂ : ExtSimplex l × unitInterval → FramedMember n m k},
      IsFramedMemberFamily U₁ → IsFramedMemberFamily U₂ → (∀ s, U₂ (s, 0) = U₁ (s, 1)) →
      ∃ U : ExtSimplex l × unitInterval → FramedMember n m k, IsFramedMemberFamily U ∧
        (∀ s, U (s, 0) = U₁ (s, 0)) ∧ (∀ s, U (s, 1) = U₂ (s, 1)) ∧
        ∀ s t, ∃ t', U (s, t) = U₁ (s, t') ∨ U (s, t) = U₂ (s, t') := fun h₁ h₂ h ↦
    exists_concat (IsFam := fun Q _ (v : Q → FramedMember n m k) ↦ IsFramedMemberFamily v)
      (fun hv φ ↦ hv.comp φ)
      (fun C hC hcov hv ↦ IsFramedMemberFamily.of_closedCover C hC hcov hv) h₁ h₂ h
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := concat hW₁ hW₂ h₂0'
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ := concat hW₁₂ hW₃ fun s ↦ (h₃0 s).trans (h1 s).symm
  refine ⟨W, hW, fun s ↦ by rw [hW0, h0, h₁0], ?_, ?_, fun j hj s t hs ↦ ?_⟩
  · simpa only [hW1] using h₃s
  · simpa only [hW1] using h₃r
  · have hA : ∀ t, W₁ (s, t) = v s := fun t ↦ h₁F j hj s t hs
    have hB : ∀ t, W₂ (s, t) = v s := fun t ↦ (h₂F' j hj s t hs).trans (hA 1)
    obtain ⟨t', ht' | ht'⟩ := hWmem s t
    · obtain ⟨t'', h | h⟩ := hmem s t'
      · rw [ht', h, hA]
      · rw [ht', h, hB]
    · rw [ht', h₃F j hj s t' hs]
      exact hB 1

end HigherBord
