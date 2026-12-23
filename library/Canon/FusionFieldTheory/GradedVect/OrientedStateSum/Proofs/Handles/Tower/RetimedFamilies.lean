/-
Families of retimed graphs of a height.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.NormalLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Retime

/-!
# Families of retimed heights

For a family of parameters `a` and of values `c` the equations `T q = (1 - a) t + a c` cut out,
with the frames corrected by the gradient as much as the height is retimed, a family which
contains the retimings of the height and, at the parameter one, the products of its levels.

## Main definitions

* `FusionFieldTheory.Handles.Tower.retimedGraph`: the graph of the family.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_retimedFamily`: **the simplex of the family.**
* `FusionFieldTheory.Handles.Tower.NormalFrames.liftGraph_eq_retimedGraph`: the products of
  levels with the frames of normal vectors at the time zero are such a family.
-/

open Bundle Module Set Function HigherBord
open scoped ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {l m : ℕ}

/-- The graph of the family of retimings of the height `T` by the parameters `a` to the values
`c`: over the points `q` and times `t` in the boxes with `T q = (1 - a) t + a c` the tangent
vectors `(u, τ)`, with the frames `f` at `u + τ a ∇T`. -/
def retimedGraph (T : EuclideanSpace ℝ (Fin 3) → ℝ) (a c : ExtSimplex l → ℝ) {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) l) (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l) :=
  {z | ∃ (s : ExtSimplex l) (q u : EuclideanSpace ℝ (Fin 3)) (t τ : ℝ),
    T q = (1 - a s) * t + a s * c s ∧ fderiv ℝ T q u = (1 - a s) * τ ∧
    (![q 1, q 0, t], s) ∈ boxFamily I ∧
    z = ((Total.toInf ((fun _ => q 2, ![q 1, q 0, t], s) : Total 1 3 l),
      (extendZero 1 fun _ => u 2, ![u 1, u 0, τ])),
      (⟨(f q).proj, (f q).basis.repr.symm (u + (τ * a s) • ∇ T q)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E))}

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)] in
/-- The graph of the family is natural in the simplex. -/
theorem preimage_retimedGraph (g : Fin (m + 1) → Fin (l + 1)) (a c : ExtSimplex l → ℝ)
    {K : Fin 3 → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E) :
    GraphInf.map g ⁻¹' retimedGraph T a c I f =
      retimedGraph T (fun s => a (ExtSimplex.map g s)) (fun s => c (ExtSimplex.map g s))
        (fun i => (I i).spatial g) f := by
  ext ⟨⟨⟨v, b, s⟩, w⟩, e⟩
  constructor
  · rintro ⟨_, q, u, t, τ, h₁, h₂, hb, hz⟩
    simp only [GraphInf.map, TotalInf.map, Total.toInf, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hz
    exact ⟨s, q, u, t, τ, h₁, h₂, hb, rfl⟩
  · rintro ⟨_, q, u, t, τ, h₁, h₂, hb, hz⟩
    simp only [Total.toInf, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hz
    exact ⟨ExtSimplex.map g s, q, u, t, τ, h₁, h₂, hb, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)] in
/-- The part of the graph of a family in smaller boxes is the graph in these boxes. -/
theorem retimedGraph_inter (a c : ExtSimplex l → ℝ) {K K' : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) l) (J : ∀ i, IntSimplex (K' i) l)
    (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E) (h : boxFamily J ⊆ boxFamily I) :
    retimedGraph T a c I f ∩ {z | z.1.1.2 ∈ boxFamily J} = retimedGraph T a c J f := by
  ext z
  constructor
  · rintro ⟨⟨s, q, u, t, τ, h₁, h₂, -, rfl⟩, hb⟩
    exact ⟨s, q, u, t, τ, h₁, h₂, hb, rfl⟩
  · rintro ⟨s, q, u, t, τ, h₁, h₂, hb, rfl⟩
    exact ⟨⟨s, q, u, t, τ, h₁, h₂, h hb, rfl⟩, hb⟩

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)] in
/-- A retiming is the family of the smooth step towards one value. -/
theorem retimeGraph_eq_retimedGraph (hT : ContDiff ℝ ∞ T) (c : ℝ) {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) 1) (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E) :
    retimeGraph T c I f =
      retimedGraph T (fun s => Real.smoothTransition (s.1 1)) (fun _ => c) I f := by
  ext z
  constructor
  · rintro ⟨x, v, hb, he, hv, rfl⟩
    have hq : ![(heightSpace 1 x.toAmbient) 1, (heightSpace 1 x.toAmbient) 0, x.2.1 2] = x.2.1 := by
      funext i
      fin_cases i <;> simp [heightSpace, heightProjection, Total.toAmbient]
    have hu : ![(heightProjection v) 1, (heightProjection v) 0, v.2 2] = v.2 := by
      funext i
      fin_cases i <;> simp [heightProjection]
    refine ⟨x.2.2, heightSpace 1 x.toAmbient, heightProjection v, x.2.1 2, v.2 2, sub_eq_zero.1 he,
      sub_eq_zero.1 ((fderiv_retimeEquation hT x.toAmbient v).symm.trans hv),
      by rw [hq]; exact hb, ?_⟩
    rw [hq, hu]
    have hx1 : (fun _ => heightSpace 1 x.toAmbient 2) = x.1 := funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightSpace, heightProjection, Total.toAmbient]
    have hv1 : (fun _ => heightProjection v 2) = v.1 := funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightProjection]
    rw [hx1, hv1]
    refine Prod.ext rfl ?_
    simp [retimeProjection, retimeStep, Total.toAmbient, smul_smul]
  · rintro ⟨s, q, u, t, τ, h₁, h₂, hb, rfl⟩
    let x : Total 1 3 1 := (fun _ => q 2, ![q 1, q 0, t], s)
    have hq : heightSpace 1 x.toAmbient = q := by
      ext i
      fin_cases i <;> simp [x, heightSpace, heightProjection, Total.toAmbient]
    have hu : heightProjection (fun _ => u 2, ![u 1, u 0, τ]) = u := by
      ext i
      fin_cases i <;> simp [heightProjection]
    refine ⟨x, (fun _ => u 2, ![u 1, u 0, τ]), hb, ?_, ?_, ?_⟩
    · rw [retimeEquation, hq, sub_eq_zero]
      exact h₁
    · rw [fderiv_retimeEquation hT x.toAmbient (fun _ => u 2, ![u 1, u 0, τ]), hq, hu, sub_eq_zero]
      exact h₂
    · have hr : retimeProjection T x.toAmbient (fun _ => u 2, ![u 1, u 0, τ]) =
          u + (τ * Real.smoothTransition (s.1 1)) • ∇ T q := by
        rw [← hu, ← hq]
        simp [retimeProjection, hu, smul_smul, x, retimeStep, Total.toAmbient]
      rw [hr, hq]

/-- **The simplex of a family of retimings.** For smooth parameters in `[0, 1]`, intervals of
the last direction and values in `[lo, hi]`, a compact band over it, regular in the boxes and
submersive to the free coordinates at every cut, the family of retimings is a simplex. -/
theorem exists_retimedFamily (hT : ContDiff ℝ ∞ T) {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) l) {a c : (Fin (l + 1) → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (ha01 : ∀ s : ExtSimplex l, a s.1 ∈ Icc (0 : ℝ) 1) {lo hi : ℝ}
    (hI : ∀ s, lo ≤ (I 2).a 0 s ∧ (I 2).b (Fin.last _) s ≤ hi)
    (hcs : ∀ s : ExtSimplex l, c s.1 ∈ Icc lo hi) (hK : IsCompact {q | T q ∈ Icc lo hi})
    (hreg : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) t,
      (![q 1, q 0, t], s) ∈ boxFamily I → T q ∈ Icc lo hi → fderiv ℝ T q ≠ 0)
    (hcut : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) t,
      (![q 1, q 0, t], s) ∈ boxFamily I → T q ∈ Icc lo hi → ∀ i j,
      (I i).a j s ≤ ![q 1, q 0, t] i → ![q 1, q 0, t] i ≤ (I i).b j s →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T q u ≠ 0 ∧ ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0)
    (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E 1 3 3 K l, σ.I = I ∧
      σ.graphInf = retimedGraph T (fun s => a s.1) (fun s => c s.1) I f := by
  let sp : Ambient 1 3 l →L[ℝ] Fin (l + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let F : Ambient 1 3 l → ℝ := fun v =>
    T (heightSpace l v) - ((1 - a (sp v)) * v.2.1 2 + a (sp v) * c (sp v))
  have has : ContDiff ℝ ∞ fun v : Ambient 1 3 l => a (sp v) := ha.comp sp.contDiff
  have hF : ContDiff ℝ ∞ F := (hT.comp (heightSpace l).contDiff).sub
    (((contDiff_const.sub has).mul (coordT 1 3 l 2).contDiff).add
      (has.mul (hc.comp sp.contDiff)))
  have hdF : ∀ (y : Ambient 1 3 l) (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
      fderiv ℝ F y (v.1, v.2, 0) =
        fderiv ℝ T (heightSpace l y) (heightProjection v) - (1 - a (sp y)) * v.2 2 := fun y v => by
    have h₁ : HasFDerivAt (fun v => a (sp v)) ((fderiv ℝ a (sp y)).comp sp) y :=
      ((ha.differentiable (by simp)) _).hasFDerivAt.comp y sp.hasFDerivAt
    have h₂ : HasFDerivAt (fun v => c (sp v)) ((fderiv ℝ c (sp y)).comp sp) y :=
      ((hc.differentiable (by simp)) _).hasFDerivAt.comp y sp.hasFDerivAt
    have h : HasFDerivAt F _ y :=
      (((hT.differentiable (by simp)) _).hasFDerivAt.comp y (heightSpace l).hasFDerivAt).sub
        (((h₁.const_sub 1).mul (coordT 1 3 l 2).hasFDerivAt).add (h₁.mul h₂))
    rw [h.fderiv]
    simp [heightSpace, sp]
  have hcoord : ∀ x : Total 1 3 l,
      (![(heightSpace l x.toAmbient) 1, (heightSpace l x.toAmbient) 0, x.2.1 2], x.2.2) = x.2 :=
    fun x => Prod.ext (funext fun i => by
      fin_cases i <;> simp [heightSpace, heightProjection, Total.toAmbient]) rfl
  have hband : ∀ x : Total 1 3 l, x.2 ∈ boxFamily I → F x.toAmbient = 0 →
      T (heightSpace l x.toAmbient) ∈ Icc lo hi := by
    intro x hx h
    have h2 := hx 2
    have hmem : x.2.1 2 ∈ Icc lo hi := ⟨(hI _).1.trans h2.1.le, h2.2.le.trans (hI _).2⟩
    rw [show T (heightSpace l x.toAmbient) =
      (1 - a x.2.2.1) • x.2.1 2 + a x.2.2.1 • c x.2.2.1 from sub_eq_zero.1 h]
    exact (convex_Icc lo hi) hmem (hcs _) (sub_nonneg.2 (ha01 _).2) (ha01 _).1 (by ring)
  have hlift : ∀ u : EuclideanSpace ℝ (Fin 3),
      heightProjection (fun _ => u 2, ![u 1, u 0, 0]) = u := fun u => by
    ext i
    fin_cases i <;> simp [heightProjection]
  have hstep : ∀ (x : Total 1 3 l) (u : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ F x.toAmbient ((fun _ => u 2 : Fin 1 → ℝ), ![u 1, u 0, 0], 0) =
        fderiv ℝ T (heightSpace l x.toAmbient) u := fun x u => by
    rw [hdF x.toAmbient (fun _ => u 2, ![u 1, u 0, 0]), hlift]
    simp
  have hbox : ∀ x : Total 1 3 l, x.2 ∈ boxFamily I →
      (![(heightSpace l x.toAmbient) 1, (heightSpace l x.toAmbient) 0, x.2.1 2], x.2.2) ∈
        boxFamily I := fun x h => by rw [hcoord]; exact h
  let L : Ambient 1 3 l → (Fin 1 → ℝ) × (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun y =>
    heightProjection + ((ContinuousLinearMap.proj 2).comp
      (ContinuousLinearMap.snd ℝ _ _)).smulRight (a (sp y) • ∇ T (heightSpace l y))
  have hamb : Continuous (Total.toAmbient : Total 1 3 l → Ambient 1 3 l) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  obtain ⟨σ, hσI, -, hσ⟩ := exists_equationSimplex hF I (by
      have hp : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (fun _ : Fin 1 => q 2) :=
        continuous_pi fun _ => by fun_prop
      refine (hK.image hp).isBounded.subset ?_
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, hband x h1 h2, funext fun i => ?_⟩
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightSpace, heightProjection, Total.toAmbient])
    (fun x h1 h2 => by
      obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace l x.toAmbient) u ≠ 0 := by
        by_contra h
        push Not at h
        exact hreg _ _ _ (hbox x h1) (hband x h1 h2) (ContinuousLinearMap.ext h)
      exact ⟨_, _, (hstep x u).trans_ne hu⟩)
    (fun x h1 h2 i j h3 h4 => by
      have e := congrArg (fun p => p.1 i) (hcoord x)
      obtain ⟨u, hu, hu'⟩ := hcut _ _ _ (hbox x h1) (hband x h1 h2) i j (h3.trans_eq e.symm)
        (e.trans_le h4)
      exact ⟨_, _, hu', (hstep x u).trans_ne hu⟩)
    L (by
      refine ((heightProjection.continuous.comp continuous_snd).add
        (((continuous_apply (2 : Fin 3)).comp (continuous_snd.comp continuous_snd)).smul
          ((has.continuous.comp continuous_fst).smul
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
              ((hT.continuous_fderiv (by simp)).comp ((heightSpace l).continuous.comp
                continuous_fst)))))).congr fun z => ?_
      simp [L, gradient])
    (fun x h1 h2 v hv h => by
      set q := heightSpace l x.toAmbient
      set α := a (sp x.toAmbient)
      rw [hdF, sub_eq_zero] at hv
      have h' : heightProjection v = -((v.2 2 * α) • ∇ T q) := by
        have h0 : heightProjection v + v.2 2 • α • ∇ T q = 0 := h
        rw [smul_smul] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hne : ∇ T q ≠ 0 := fun h0 => hreg _ _ _ (hbox x h1) (hband x h1 h2) (by
        rw [gradient] at h0
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0)
      have hw : v.2 2 * ((1 - α) + α * ‖∇ T q‖ ^ 2) = 0 := by
        rw [h', map_neg, map_smul, gradient, ← InnerProductSpace.toDual_symm_apply,
          real_inner_self_eq_norm_sq, ← gradient, smul_eq_mul] at hv
        linear_combination -hv
      have h0α : 0 ≤ α := (ha01 x.2.2).1
      have hpos : (1 - α) + α * ‖∇ T q‖ ^ 2 ≠ 0 := by
        rcases h0α.eq_or_lt with h00 | h00
        · simp [← h00]
        · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 (ha01 x.2.2).2)
            (mul_pos h00 (by positivity))).ne'
      obtain h0 := (mul_eq_zero.1 hw).resolve_right hpos
      rw [h0, zero_mul, zero_smul, neg_zero] at h'
      have h3 := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h'
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simpa [heightProjection] using h3 2
      · fin_cases i
        · simpa [heightProjection] using h3 1
        · simpa [heightProjection] using h3 0
        · exact h0)
    (f.comp ⟨fun x => heightSpace l x.1.toAmbient,
      (heightSpace l).continuous.comp (hamb.comp continuous_subtype_val)⟩)
  refine ⟨σ, hσI, hσ.trans (Set.ext fun z => ⟨?_, ?_⟩)⟩
  · rintro ⟨x, v, hv, rfl⟩
    rw [hdF, sub_eq_zero] at hv
    refine ⟨x.1.2.2, heightSpace l x.1.toAmbient, heightProjection v, x.1.2.1 2, v.2 2,
      sub_eq_zero.1 x.2.2, hv, hbox _ x.2.1, ?_⟩
    have hu : ![(heightProjection v) 1, (heightProjection v) 0, v.2 2] = v.2 := by
      funext i
      fin_cases i <;> simp [heightProjection]
    have hq : ![(heightSpace l x.1.toAmbient) 1, (heightSpace l x.1.toAmbient) 0, x.1.2.1 2] =
        x.1.2.1 := congrArg Prod.fst (hcoord x.1)
    have hx1 : (fun _ => heightSpace l x.1.toAmbient 2) = x.1.1 := funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightSpace, heightProjection, Total.toAmbient]
    have hv1 : (fun _ => heightProjection v 2) = v.1 := funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightProjection]
    rw [hu, hq, hx1, hv1]
    refine Prod.ext rfl ?_
    have hr : L x.1.toAmbient v = heightProjection v +
        (v.2 2 * a x.1.2.2.1) • ∇ T (heightSpace l x.1.toAmbient) := by
      simp [L, sp, Total.toAmbient, smul_smul]
    rw [hr]
    rfl
  · rintro ⟨s, q, u, t, τ, h₁, h₂, hb, rfl⟩
    let x : Total 1 3 l := (fun _ => q 2, ![q 1, q 0, t], s)
    have hq : heightSpace l x.toAmbient = q := by
      ext i
      fin_cases i <;> simp [x, heightSpace, heightProjection, Total.toAmbient]
    have hu : heightProjection (fun _ => u 2, ![u 1, u 0, τ]) = u := by
      ext i
      fin_cases i <;> simp [heightProjection]
    have h0 : F x.toAmbient = 0 := by
      simp only [F, hq, sub_eq_zero]
      exact h₁
    refine ⟨⟨x, hb, h0⟩, (fun _ => u 2, ![u 1, u 0, τ]), ?_, ?_⟩
    · rw [hdF x.toAmbient (fun _ => u 2, ![u 1, u 0, τ]), hq, hu, sub_eq_zero]
      exact h₂
    · have hr : L x.toAmbient (fun _ => u 2, ![u 1, u 0, τ]) = u + (τ * a s.1) • ∇ T q := by
        rw [← hu, ← hq]
        simp [L, hu, smul_smul, x, sp, Total.toAmbient]
      refine Prod.ext rfl ?_
      show _ = (⟨(f (heightSpace l x.toAmbient)).proj, (f (heightSpace l x.toAmbient)).basis.repr.symm
        (L x.toAmbient (fun _ => u 2, ![u 1, u 0, τ]))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E)
      rw [hr, hq]

section Frames

variable {X₂ Q Q' : Type} [TopologicalSpace X₂] {E₂ : X₂ → Type}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  {φ : Q → OrthonormalFrameB 2 E₂} {φ' : Q' → OrthonormalFrameB 3 E}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E} {h : EuclideanSpace ℝ (Fin 3) → ℝ}

omit [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- **The products of levels at the time zero.** With the angle of a chain and the frames of
normal vectors at a time not after zero the products of the levels `c` of `h` are the family of
the turned height at the parameter one. -/
theorem NormalFrames.liftGraph_eq_retimedGraph (N : NormalFrames φ φ' Φ f) (i : Fin 2)
    (hh : ContDiff ℝ ∞ h) (hR : ∀ q, h (chainTurn i q) = h q)
    (hT : T = fun q => chainSign i * h q) {c c' : ExtSimplex l → ℝ}
    (hc : ∀ s, c' s = chainSign i * c s) {θ τ : ExtSimplex l → ℝ}
    (hθ : ∀ s, θ s = chainAngle i) (hτ : ∀ s, τ s ≤ 0) {K : Fin 3 → ℕ}
    (I : ∀ k, IntSimplex (K k) l)
    (hne : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) t,
      (![q 1, q 0, t], s) ∈ boxFamily I → h q = c s → ∇ h q ≠ 0) :
    N.liftGraph i (fun s q => h q - c s) θ τ I = retimedGraph T (fun _ => 1) c' I f := by
  obtain ⟨hiso, hinv, hplane⟩ := chainTurn_properties i
  have hs : chainSign i ≠ 0 := by fin_cases i <;> norm_num [chainSign]
  have hgr : ∀ s q, ∇ (fun q => h q - c s) q = ∇ h q := fun s q => by
    rw [gradient, gradient, fderiv_sub_const]
  have hgT : ∀ q, ∇ T (chainTurn i q) = chainSign i • chainTurn i (∇ h q) :=
    hT ▸ gradient_chainTurn i hh hR
  have hdT : ∀ q a, fderiv ℝ T (chainTurn i q) (chainTurn i a) = chainSign i * fderiv ℝ h q a :=
    fun q a => by
      rw [← InnerProductSpace.toDual_symm_apply (y := fderiv ℝ T _), ← gradient, hgT,
        inner_smul_left, RCLike.conj_to_real, hiso, gradient, InnerProductSpace.toDual_symm_apply]
  have hpoint : ∀ (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (s : ExtSimplex l),
      Total.toInf (((turnedLift (θ s) q).1, ![q 1, q 0, t], s) : Total 2 3 l) =
        Total.toInf ((fun _ => chainTurn i q 2, ![chainTurn i q 1, chainTurn i q 0, t], s) :
          Total 1 3 l) := fun q t s => by
    rw [hθ, (hplane q).1, (hplane q).2]
    have h1 := congrArg Prod.fst (extendZeroProd_turnedLift_chainAngle i q)
    exact Prod.ext h1 rfl
  have hvec : ∀ (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (s : ExtSimplex l),
      extendZeroProd 2 3 ((turnedLift (θ s) a).1, ![a 1, a 0, t]) =
        (extendZero 1 fun _ => chainTurn i a 2, ![chainTurn i a 1, chainTurn i a 0, t]) :=
    fun a t s => by
    rw [hθ, (hplane a).1, (hplane a).2]
    have h1 := congrArg Prod.fst (extendZeroProd_turnedLift_chainAngle i a)
    exact Prod.ext h1 rfl
  ext z
  constructor
  · rintro ⟨s, q, a, t, d, hw, hq, hb, ha, rfl⟩
    rw [fderiv_sub_const] at ha
    refine ⟨s, chainTurn i q, chainTurn i a, t, d, ?_, by rw [hdT, ha]; ring, ?_,
      Prod.ext (Prod.ext (hpoint q t s) (hvec a d s)) ?_⟩
    · rw [hT, hc]
      simp [hR, sub_eq_zero.1 hq]
    · rwa [(hplane q).1, (hplane q).2]
    · refine (N.space_start i (τ s) q _ a d (inner_gradient_eq_zero (T := fun q => h q - c s)
        (by rw [fderiv_sub_const]; exact ha)) (hτ s)).trans ?_
      simp only [hgT, hgr, smul_smul, mul_one]
  · rintro ⟨s, q, u, t, d, hTq, hu, hb, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ r, chainTurn i r = q := ⟨_, hinv q⟩
    obtain ⟨a, rfl⟩ : ∃ a, chainTurn i a = u := ⟨_, hinv u⟩
    have hq : h q = c s := by
      rw [hT, hc] at hTq
      simpa [hR, hs] using hTq
    rw [hdT, sub_self, zero_mul, mul_eq_zero] at hu
    have ha := hu.resolve_left hs
    rw [(hplane q).1, (hplane q).2] at hb
    have hw : ∇ (fun q => h q - c s) q ≠ 0 := by rw [hgr]; exact hne s q t hb hq
    refine ⟨s, q, a, t, d, hw, sub_eq_zero.2 hq, hb,
      by rw [fderiv_sub_const]; exact ha,
      Prod.ext (Prod.ext (hpoint q t _).symm (hvec a d _).symm) ?_⟩
    refine ((N.space_start i (τ _) q ⟨_, hw⟩ a d (inner_gradient_eq_zero (T := fun q => h q - c s)
      (by rw [fderiv_sub_const]; exact ha)) (hτ _)).trans ?_).symm
    simp only [hgT, hgr, smul_smul, mul_one]

end Frames

end FusionFieldTheory.Handles.Tower
