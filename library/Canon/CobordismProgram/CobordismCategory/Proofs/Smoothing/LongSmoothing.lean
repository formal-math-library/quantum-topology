import Canon.CobordismProgram.Submanifolds.Proofs.Confined
import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.Bridge.Proofs.HigherBord.Comparison.Criterion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates

/-!
# Smoothing continuous families of long manifolds with a field

A long manifold in `ℝ^(r+1)` is confined from the first coordinate on: over bounded intervals
of the zeroth coordinate, the height, the others are bounded.  Continuous families of long
manifolds with a field deform to families which are smooth jointly in the point and the parameter,
keeping them where they are smooth already: projections onto the new tangent spaces carry the
values at nearest old points to values at the new points.  Regularity of the height at the levels
in a closed set is an open condition and is kept.

## Main definitions

* `CobordismProgram.Smoothing.longClass`: the long manifolds regular at the given levels.

## Main results

* `CobordismProgram.Smoothing.exists_longSmoothing`
-/

open Set Filter Canon.Bordism HigherBord CobordismProgram.Submanifolds
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Smoothing

/-- Along a smooth map of parameters a smooth family is a smooth family. -/
theorem isSmoothFamilyOn_preimage {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {n : ℕ}
    {S : Set (E × V)} (hS : IsSmoothFamilyOn n S univ) {ψ : V' → V} (hψ : ContDiff ℝ ∞ ψ) :
    IsSmoothFamilyOn n ((fun x : E × V' ↦ (x.1, ψ x.2)) ⁻¹' S) univ := by
  intro p hp _
  obtain ⟨c, f, W, hW, hpW, hc, hf, hsurj, hfW⟩ := hS (p.1, ψ p.2) hp trivial
  have hm : ContDiff ℝ ∞ fun x : E × V' ↦ (x.1, ψ x.2) :=
    contDiff_fst.prodMk (hψ.comp contDiff_snd)
  exact ⟨c, f ∘ fun x ↦ (x.1, ψ x.2), _, hW.preimage hm.continuous, hpW, hc,
    hf.comp hm.contDiffOn fun x hx ↦ hx, fun q hq ↦ hsurj _ hq, fun q hq ↦ hfW _ hq⟩

variable {r d l : ℕ}

/-- A point of `ℝ^(r+1)` as its coordinates after the zeroth and the zeroth. -/
def splitCoords (r : ℕ) :
    EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun e ↦ (fun i ↦ e i.succ, fun _ ↦ e 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ WithLp.toLp 2 (Fin.cons (x.2 0) x.1)
      left_inv := fun e ↦ PiLp.ext (Fin.cases (by simp) fun i ↦ by simp)
      right_inv := fun x ↦ Prod.ext (funext fun i ↦ by simp)
        (funext fun i ↦ by simp [Fin.fin_one_eq_zero i]) }

/-- The tangent space of the image of a set in split coordinates. -/
theorem tangentSpan_preimage_splitCoords (A : Set ((Fin r → ℝ) × (Fin 1 → ℝ)))
    (e : EuclideanSpace ℝ (Fin (r + 1))) :
    tangentSpan (splitCoords r ⁻¹' A) e =
      (tangentSpan A (splitCoords r e)).map (splitCoords r).symm.toLinearMap := by
  have h := tangentConeAt_image (splitCoords r).symm.toContinuousLinearMap
    (splitCoords r).toContinuousLinearMap (fun x ↦ (splitCoords r).apply_symm_apply x) A
    (splitCoords r e)
  have hA : (splitCoords r).symm.toContinuousLinearMap '' A = splitCoords r ⁻¹' A :=
    Set.ext fun x ↦ ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ by simpa using ha,
      fun hx ↦ ⟨splitCoords r x, hx, (splitCoords r).symm_apply_apply x⟩⟩
  rw [hA] at h
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [tangentSpan, h, Submodule.map_span]
  rfl

/-- The height component of an endomorphism in split coordinates. -/
def heightRow (r : ℕ) (P : (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ)) :
    (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ((EuclideanSpace.proj 0).comp (splitCoords r).symm.toContinuousLinearMap).comp P

/-- The height component is continuous in the endomorphism. -/
theorem continuous_heightRow (r : ℕ) : Continuous (heightRow r) :=
  continuous_const.clm_comp continuous_id

variable {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))}

/-- The height is regular on the member at the levels in `B`. -/
def IsRegularAt (B : Set ℝ) (μ : Member D) : Prop :=
  ∀ e ∈ carrier μ, e 0 ∈ B → ∃ w ∈ tangentSpan (carrier μ) e, w 0 ≠ 0

/-- Without levels every member is regular. -/
theorem isRegularAt_empty (μ : Member D) : IsRegularAt ∅ μ := fun _ _ h ↦ h.elim

/-- The continuous families of long manifolds with a field, regular at the levels in `B`: for
`B = ∅` these are all families confined from the first coordinate on. -/
def longClass (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) (B : Set ℝ) :
    FamilyClass (Member D) :=
  (confinedClass D d 1).sub (IsRegularAt B)

/-- The long manifolds without prescribed levels are all those confined from the first
coordinate on. -/
theorem isMember_longClass_empty_iff {P : Type} [TopologicalSpace P] {v : P → Member D} :
    (longClass D d ∅).IsMember v ↔ (confinedClass D d 1).IsMember v :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s ↦ isRegularAt_empty (v s)⟩⟩

/-- The graph of a family over an extended simplex, in split coordinates and in the chart of the
simplex. -/
def coordGraph (v : ExtSimplex l → Member D) :
    Set (((Fin r → ℝ) × (Fin 1 → ℝ)) × (Fin l → ℝ)) :=
  {x | ((splitCoords r).symm x.1, (ExtSimplex.chart l).symm x.2) ∈ familyGraph v}

/-- The graph in split coordinates and charts. -/
theorem mem_coordGraph {v : ExtSimplex l → Member D} {e : EuclideanSpace ℝ (Fin (r + 1))}
    {s : ExtSimplex l} :
    (splitCoords r e, ExtSimplex.chart l s) ∈ coordGraph v ↔ (e, s) ∈ familyGraph v := by
  show ((splitCoords r).symm _, (ExtSimplex.chart l).symm _) ∈ familyGraph v ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- The graph of a family in coordinates is a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_coordGraph {v : ExtSimplex l → Member D}
    (hv : Submanifolds.IsFamily D d univ v) :
    IsFibrewiseSubmanifold d (coordGraph v) :=
  (hv.isSubmanifold.preimage (ExtSimplex.chart l).symm.continuous).preimage_continuousLinearEquiv
    (splitCoords r).symm

/-- The tangent space of a member, in coordinates. -/
theorem tangentSpan_carrier {v : ExtSimplex l → Member D} (e : EuclideanSpace ℝ (Fin (r + 1)))
    (s : ExtSimplex l) :
    tangentSpan (carrier (v s)) e =
      (tangentSpan {x | (x, ExtSimplex.chart l s) ∈ coordGraph v} (splitCoords r e)).map
        (splitCoords r).symm.toLinearMap := by
  rw [← tangentSpan_preimage_splitCoords]
  exact congrArg (tangentSpan · e) (Set.ext fun x ↦ (mem_coordGraph (v := v)).symm)

/-- The smooth families: the continuous ones whose graph in coordinates is a smooth family. -/
def IsSmoothLongFamily (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) (B : Set ℝ)
    (v : ExtSimplex l → Member D) : Prop :=
  (longClass D d B).IsMember v ∧ IsSmoothFamilyOn d (coordGraph v) univ

/-- Smooth families pull back along the affine maps of extended simplices. -/
theorem IsSmoothLongFamily.comp {l' : ℕ} {B : Set ℝ} {v : ExtSimplex l → Member D}
    (hv : IsSmoothLongFamily D d B v) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsSmoothLongFamily D d B (v ∘ ExtSimplex.map f) := by
  refine ⟨(longClass D d B).comp hv.1 ⟨_, ExtSimplex.continuous_map f⟩, ?_⟩
  have hψ : ContDiff ℝ ∞ fun x : Fin l' → ℝ ↦
      ExtSimplex.chart l (ExtSimplex.map f ((ExtSimplex.chart l').symm x)) :=
    contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp
      ((ExtSimplex.pushforward f).contDiff.comp ExtSimplex.contDiff_chart_symm)
  convert isSmoothFamilyOn_preimage hv.2 hψ using 1
  ext x
  show ((splitCoords r).symm x.1, _) ∈ familyGraph _ ↔
    ((splitCoords r).symm x.1, (ExtSimplex.chart l).symm _) ∈ familyGraph v
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- A family smooth on some faces is smooth along smooth maps into their hyperplanes. -/
theorem isSmoothFamilyOn_faces {F : Finset (Fin (l + 1))} {B : Set ℝ}
    {v : ExtSimplex l → Member D}
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothLongFamily D d B (v ∘ ExtSimplex.map f))
    {j : Fin (l + 1)} (hj : j ∈ F) {γ : (Fin l → ℝ) → ExtSimplex l}
    (hγ : ContDiff ℝ ∞ fun x ↦ (γ x).1) (hγj : ∀ x, (γ x).1 j = 0) :
    IsSmoothFamilyOn d ((fun x : ((Fin r → ℝ) × (Fin 1 → ℝ)) × (Fin l → ℝ) ↦
      (x.1, ExtSimplex.chart l (γ x.2))) ⁻¹' coordGraph v) univ := by
  rcases l with _ | l
  · exact absurd ((γ 0).2.symm.trans ((Fin.sum_univ_one _).trans
      (Fin.fin_one_eq_zero j ▸ hγj 0))) one_ne_zero
  have h := (hF j hj l (Fin.succAboveOrderEmb j).toOrderHom
    fun ⟨i, hi⟩ ↦ Fin.succAbove_ne j i hi).2
  choose γ' h1 h2 using fun x ↦ ExtSimplex.exists_map_eq
    (f := ⇑(Fin.succAboveOrderEmb j).toOrderHom) (Fin.succAboveOrderEmb j).injective (γ x)
    fun i hi ↦ by
      obtain rfl : i = j := by
        by_contra h
        exact hi (Fin.exists_succAbove_eq h)
      exact hγj x
  have hψ : ContDiff ℝ ∞ fun x ↦ ExtSimplex.chart l (γ' x) := by
    rw [show (fun x ↦ ExtSimplex.chart l (γ' x)) = fun x i ↦ (γ x).1 (j.succAbove i.succ) from
      funext fun x ↦ funext fun i ↦ congrFun (h2 x) i.succ]
    exact contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ _).comp hγ
  convert isSmoothFamilyOn_preimage h hψ using 1
  ext x
  show ((splitCoords r).symm x.1, (ExtSimplex.chart (l + 1)).symm _) ∈ familyGraph v ↔
    ((splitCoords r).symm x.1, (ExtSimplex.chart l).symm _) ∈ familyGraph _
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, ← h1 x.2]
  rfl

/-- A continuous family of long manifolds has, over each height and parameter, a strict bound
which depends continuously on them. -/
theorem exists_continuous_bound {v : ExtSimplex l → Member D} (hv : IsConfined 1 v) :
    ∃ ρ : C((Fin 1 → ℝ) × (Fin l → ℝ), ℝ),
      ∀ x ∈ coordGraph v, ‖x.1.1‖ < ρ (x.1.2, x.2) := by
  obtain ⟨ρ, hρ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : (Fin 1 → ℝ) × (Fin l → ℝ) ↦
      {c : ℝ | ∀ u, ((u, q.1), q.2) ∈ coordGraph v → ‖u‖ < c})
    (fun q ↦ OrdConnected.convex
      ⟨fun a ha b _ c hc u hu ↦ (ha u hu).trans_le hc.1⟩) fun q ↦ by
    obtain ⟨C, hC⟩ := hv ((ExtSimplex.chart l).symm q.2) (|q.1 0| + 1)
    refine ⟨|C| + 1, ?_⟩
    have h₁ : ∀ᶠ y in 𝓝 q, |y.1 0| ≤ |q.1 0| + 1 :=
      (((continuous_apply 0).comp continuous_fst).abs.continuousAt.eventually_le_const
        (lt_add_one _))
    filter_upwards [h₁, ((ExtSimplex.chart l).symm.continuous.comp
      continuous_snd).continuousAt.eventually hC] with y hy hC u hu
    have h0 : ((splitCoords r).symm (u, y.1)) 0 = y.1 0 := rfl
    refine ((pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i ↦ ?_).trans_lt (lt_add_one _)
    have hb := hC _ hu (fun j hj ↦ by
      rw [Fin.ext (Nat.lt_one_iff.1 hj) (b := (0 : Fin (r + 1))), h0]
      exact hy) i.succ (Nat.succ_le_succ (Nat.zero_le _))
    rw [show ((splitCoords r).symm (u, y.1)) i.succ = u i by simp [splitCoords]] at hb
    exact (Real.norm_eq_abs _).trans_le (hb.trans (le_abs_self C))
  exact ⟨ρ, fun x hx ↦ hρ (x.1.2, x.2) x.1.1 hx⟩

/-- A continuous family of long manifolds with a field, smooth on some faces, deforms to a smooth
one, keeping it over the hyperplanes of these faces and keeping it regular at a closed set of
levels which may vary with the parameter. -/
theorem exists_longSmoothing (F : Finset (Fin (l + 1))) {B : Set (ExtSimplex l × ℝ)}
    (hB : IsClosed B) {v : ExtSimplex l → Member D} (hv : (confinedClass D d 1).IsMember v)
    (hreg : ∀ s, IsRegularAt {x | (s, x) ∈ B} (v s))
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothLongFamily D d ∅ (v ∘ ExtSimplex.map f)) :
    ∃ W : ExtSimplex l × I → Member D, (confinedClass D d 1).IsMember W ∧ (∀ s, W (s, 0) = v s) ∧
      IsSmoothLongFamily D d ∅ (fun s ↦ W (s, 1)) ∧
      (∀ q, IsRegularAt {x | (q.1, x) ∈ B} (W q)) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  classical
  let sp := splitCoords r
  let ch := ExtSimplex.chart l
  set S := coordGraph v with hSdef
  have hS : IsFibrewiseSubmanifold d S := isFibrewiseSubmanifold_coordGraph hv.1
  have hcl : ∀ x ∈ closure S, x ∈ (univ : Set _) → x ∈ S := fun x hx _ ↦
    hv.1.isClosed _ (map_mem_closure (f := fun x : ((Fin r → ℝ) × (Fin 1 → ℝ)) × (Fin l → ℝ) ↦
      (sp.symm x.1, ch.symm x.2)) ((sp.symm.continuous.comp continuous_fst).prodMk
        (ch.symm.continuous.comp continuous_snd)) hx fun _ h ↦ h) trivial
  obtain ⟨U, ret, T₀, hT₀, hretc, hretS, hretid, hST₀, hT₀inj⟩ :=
    CobordismLow.exists_isOpen_injOn_tangent hS isOpen_univ (subset_univ _) hcl
  obtain ⟨ρ, hρ⟩ := exists_continuous_bound hv.2
  let T : Set ((((Fin r → ℝ) × (Fin 1 → ℝ)) × (Fin l → ℝ)) ×
      ((Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ))) :=
    T₀ ∩ {z | ‖z.1.1.1‖ < ρ (z.1.1.2, z.1.2)} ∩
      {z | ((ExtSimplex.chart l).symm z.1.2, z.1.1.2 0) ∉ B ∨ heightRow r z.2 ≠ 0}
  have hT : IsOpen T := (hT₀.inter (isOpen_lt (by fun_prop) (by fun_prop))).inter
    ((hB.isOpen_compl.preimage (((ExtSimplex.chart l).symm.continuous.comp (by fun_prop)).prodMk
      (by fun_prop))).union (isOpen_compl_singleton.preimage
      ((continuous_heightRow r).comp continuous_snd)))
  obtain ⟨Z, Pr, hZ⟩ := CobordismLow.exists_familySmoothing_faces (F := F) hS isOpen_univ
    (subset_univ _) hcl (fun j hj γ hγ hγj ↦ isSmoothFamilyOn_faces hF hj hγ hγj) hT
    fun x hx P hP hrange ↦ ⟨⟨hST₀ x hx P hP hrange, hρ x hx⟩, or_iff_not_imp_left.2 fun h0 ↦ by
      obtain ⟨w, hw, hw0⟩ := hreg (ch.symm x.2) _ hx (not_not.1 h0)
      rw [tangentSpan_carrier, Homeomorph.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, tangentSpan, ← hrange] at hw
      obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hw
      exact fun h ↦ hw0 (DFunLike.congr_fun h u)⟩
  -- coordinates of the points over the simplex and the time of deformation
  let co : EuclideanSpace ℝ (Fin (r + 1)) × (ExtSimplex l × I) →
      ((Fin r → ℝ) × (Fin 1 → ℝ)) × ((Fin l → ℝ) × I) :=
    fun p ↦ (sp p.1, (ch p.2.1, p.2.2))
  have hco : Continuous co := (sp.continuous.comp continuous_fst).prodMk
    ((ch.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  let π : ((Fin r → ℝ) × (Fin 1 → ℝ)) × ((Fin l → ℝ) × I) →
      ((Fin r → ℝ) × (Fin 1 → ℝ)) × (Fin l → ℝ) := fun z ↦ (z.1, z.2.1)
  have hπ : Continuous π := continuous_fst.prodMk continuous_snd.fst
  have hπU : ∀ z ∈ Z, π z ∈ U := fun z hz ↦ (hT₀inj _ (hZ.mem z hz).2.1.1).1
  let old : ∀ p, co p ∈ Z → familyGraph v := fun p hp ↦
    ⟨(sp.symm (ret (π (co p))), ch.symm (ch p.2.1)), hretS _ (hπU _ hp)⟩
  let L : EuclideanSpace ℝ (Fin (r + 1)) × (ExtSimplex l × I) →
      EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) := fun p ↦
    sp.symm.toContinuousLinearMap.comp ((Pr (co p)).comp sp.toContinuousLinearMap)
  let W : ExtSimplex l × I → Member D := fun q e ↦
    if h : co (e, q) ∈ Z then some (D.map (L (e, q)) (fieldValue v (old (e, q) h))) else none
  have hW : ∀ p, p ∈ familyGraph W ↔ co p ∈ Z := fun p ↦ by
    show (W p.2 p.1).isSome = true ↔ _
    by_cases h : co p ∈ Z <;> simp [W, h]
  have hWval : ∀ p : familyGraph W,
      fieldValue W p = D.map (L p.1) (fieldValue v (old p.1 ((hW _).1 p.2))) := fun p ↦ by
    refine Option.some_injective _ ((some_fieldValue W p).trans ?_)
    exact dif_pos ((hW _).1 p.2)
  -- the old and the new tangent space at a point
  have htanOld : ∀ p (hp : co p ∈ Z), tangentSpan (carrier (v (old p hp).1.2)) (old p hp).1.1 =
      (tangentSpan {x | (x, ch p.2.1) ∈ S} (ret (π (co p)))).map sp.symm.toLinearMap := by
    intro p hp
    rw [tangentSpan_carrier]
    show (tangentSpan {x | (x, ch (ch.symm (ch p.2.1))) ∈ S}
        (sp (sp.symm (ret (π (co p)))))).map _ =
      _
    rw [Homeomorph.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htanNew : ∀ p, tangentSpan (carrier (W p.2)) p.1 =
      (tangentSpan {x | (x, (co p).2) ∈ Z} (co p).1).map sp.symm.toLinearMap := fun p ↦ by
    rw [show carrier (W p.2) = sp ⁻¹' {x | (x, (co p).2) ∈ Z} from
      Set.ext fun e ↦ hW (e, p.2), tangentSpan_preimage_splitCoords]
  have hWsub : IsFibrewiseSubmanifold d (familyGraph W) := by
    convert (hZ.isFibrewiseSubmanifold.preimage
      ((ch.continuous.comp continuous_fst).prodMk continuous_snd)).preimage_continuousLinearEquiv sp
      using 1
    exact Set.ext hW
  have hWfam : Submanifolds.IsFamily D d univ W :=
    { subset := fun _ ↦ subset_univ _
      isSubmanifold := hWsub
      isClosed := fun p hp _ ↦ (hW p).2 (hZ.isClosed _
        (map_mem_closure hco hp fun q hq ↦ (hW q).1 hq) trivial)
      continuous_value := by
        have hmem : ∀ p : familyGraph W, co p.1 ∈ Z := fun p ↦ (hW _).1 p.2
        have hc : Continuous fun p : familyGraph W ↦ co p.1 := hco.comp continuous_subtype_val
        have hold : Continuous fun p : familyGraph W ↦ old p.1 (hmem p) :=
          ((sp.symm.continuous.comp (hretc.comp_continuous (hπ.comp hc)
            fun p ↦ hπU _ (hmem p))).prodMk (ch.symm.continuous.comp (ch.continuous.comp
              (continuous_subtype_val.snd.fst)))).subtype_mk _
        have hL : Continuous fun p : familyGraph W ↦ L p.1 :=
          continuous_const.clm_comp ((hZ.continuousOn_proj.comp_continuous hc hmem).clm_comp
            continuous_const)
        exact (D.continuous_map.comp (hL.prodMk (hv.1.continuous_value.comp hold))).congr
          fun p ↦ (hWval p).symm
      isAdmissible := fun p ↦ by
        have hp : co p.1 ∈ Z := (hW _).1 p.2
        rw [hWval]
        have hadm := hv.1.isAdmissible (old p.1 hp)
        rw [htanOld p.1 hp] at hadm
        have hinj := (hT₀inj _ (hZ.mem _ hp).2.1.1).2
        set A := tangentSpan {x | (x, ch p.1.2.1) ∈ S} (ret (π (co p.1))) with hA
        have hinj' : InjOn (L p.1) (A.map sp.symm.toLinearMap : Set _) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
          have h' : Pr (co p.1) (sp (sp.symm a)) = Pr (co p.1) (sp (sp.symm b)) :=
            sp.symm.injective h
          rw [sp.apply_symm_apply, sp.apply_symm_apply] at h'
          exact congrArg _ (hinj ha hb h')
        have h := D.isAdmissible_map hadm hinj'
        have hrange : A.map (Pr (co p.1)).toLinearMap =
            tangentSpan {x | (x, (co p.1).2) ∈ Z} (co p.1).1 := by
          rw [tangentSpan, ← hZ.range_eq _ hp]
          refine Submodule.eq_of_le_of_finrank_eq LinearMap.map_le_range ?_
          rw [← (LinearEquiv.ofBijective ((Pr (co p.1)).toLinearMap.submoduleMap A)
            ⟨fun x y h ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)),
              LinearMap.submoduleMap_surjective _ _⟩).finrank_eq, hZ.range_eq _ hp,
            hZ.isFibrewiseSubmanifold.finrank_span_tangentConeAt hp]
          exact hS.finrank_span_tangentConeAt (p := (ret (π (co p.1)), ch p.1.2.1))
            (hretS _ (hπU _ hp))
        rw [htanNew, ← hrange, ← Submodule.map_comp]
        rw [← Submodule.map_comp] at h
        rwa [show (L p.1).toLinearMap ∘ₗ sp.symm.toLinearMap =
            sp.symm.toLinearMap ∘ₗ (Pr (co p.1)).toLinearMap from LinearMap.ext fun x ↦
          congrArg (fun y ↦ sp.symm (Pr (co p.1) y)) (sp.apply_symm_apply x)] at h }
  have hWbd : IsConfined 1 W := by
    rintro ⟨s, t⟩ R
    obtain ⟨K, hK, hKs⟩ := exists_compact_mem_nhds (ch s)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin 1 → ℝ) |R|).prod hK).bddAbove_image
      (f := ρ) ρ.continuous.continuousOn
    refine ⟨|C|, eventually_of_mem
      (((ch.continuous.comp continuous_fst).continuousAt (x := (s, t))).preimage_mem_nhds hKs)
      fun q hq e he hR i hi ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 ↦ by simp [h] at hi
    have hz : co (e, q) ∈ Z := (hW (e, q)).1 he
    have h2 : ‖(sp e).2‖ ≤ |R| := (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2
      fun _ ↦ (hR 0 (Nat.one_pos)).trans (le_abs_self R)
    have hmem : ((sp e).2, ch q.1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) |R| ×ˢ K :=
      ⟨by simpa using h2, hq⟩
    exact ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (sp e).1 i)).trans
      (((hZ.mem _ hz).2.1.2.le.trans (hC ⟨_, hmem, rfl⟩)).trans (le_abs_self C))
  have hWreg : ∀ q, IsRegularAt {x | (q.1, x) ∈ B} (W q) := fun q e he h0 ↦ by
    have hz : co (e, q) ∈ Z := (hW (e, q)).1 he
    have hne : heightRow r (Pr (co (e, q))) ≠ 0 :=
      (hZ.mem _ hz).2.2.resolve_left (not_not.2 (by
        show ((ExtSimplex.chart l).symm (ch q.1), e 0) ∈ B
        rw [Homeomorph.symm_apply_apply]
        exact h0))
    obtain ⟨u, hu⟩ : ∃ u, heightRow r (Pr (co (e, q))) u ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    refine ⟨sp.symm (Pr (co (e, q)) u), ?_, hu⟩
    rw [htanNew (e, q), tangentSpan, ← hZ.range_eq _ hz]
    exact Submodule.mem_map_of_mem ⟨u, rfl⟩
  have hfix : ∀ s t, (t = 0 ∨ ∃ j ∈ F, s.1 j = 0) → W (s, t) = v s := by
    intro s t hst
    have hkey : ∀ x, ((x, (ch s, t)) ∈ Z ↔ (x, ch s) ∈ S) ∧
        ((x, ch s) ∈ S → Pr (x, (ch s, t)) = Pr (x, (ch s, 0))) := by
      intro x
      rcases hst with rfl | ⟨j, hj, hjs⟩
      · exact ⟨hZ.mem_zero_iff _ _, fun _ ↦ rfl⟩
      · have hH : ch s ∈ faceUnion F := ⟨j, hj, by rwa [Homeomorph.symm_apply_apply]⟩
        exact ⟨hZ.mem_iff_of_mem _ hH _ _, hZ.proj_eq_of_mem _ hH _ _⟩
    funext e
    by_cases hz : co (e, (s, t)) ∈ Z
    · refine (dif_pos hz).trans ?_
      have hx : (sp e, ch s) ∈ S := (hkey _).1.1 hz
      have hes : (e, s) ∈ familyGraph v := mem_coordGraph.1 hx
      rw [show v s e = some (fieldValue v ⟨(e, s), hes⟩) from (some_fieldValue v ⟨_, hes⟩).symm]
      have hz0 : (sp e, (ch s, (0 : I))) ∈ Z := (hZ.mem_zero_iff _ _).2 hx
      have hold : old (e, (s, t)) hz = ⟨(e, s), hes⟩ := Subtype.ext (Prod.ext (by
        show sp.symm (ret (sp e, ch s)) = e
        rw [hretid _ hx, sp.symm_apply_apply]) (ch.symm_apply_apply s))
      rw [hold, D.map_congr (L' := ContinuousLinearMap.id ℝ _) (hv.1.isAdmissible ⟨_, hes⟩) ?_,
        D.map_id]
      intro a ha
      rw [SetLike.mem_coe, tangentSpan_carrier] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have hb' : b ∈ LinearMap.range (Pr (sp e, (ch s, (0 : I)))).toLinearMap := by
        rw [hZ.range_eq _ hz0]
        simp only [hZ.mem_zero_iff]
        exact hb
      obtain ⟨u, rfl⟩ := hb'
      show sp.symm (Pr (sp e, (ch s, t)) (sp (sp.symm (Pr (sp e, (ch s, (0 : I))) u)))) =
        sp.symm (Pr (sp e, (ch s, (0 : I))) u)
      rw [(hkey _).2 hx, sp.apply_symm_apply]
      exact congrArg sp.symm (DFunLike.congr_fun (hZ.isIdempotentElem _ hz0).eq u)
    · refine (dif_neg hz).trans (eq_none_of_notMem fun he ↦ hz ((hkey _).1.2 ?_)).symm
      exact mem_coordGraph.2 he
  let c₁ : C(ExtSimplex l, ExtSimplex l × I) :=
    ⟨fun s ↦ (s, 1), continuous_id.prodMk continuous_const⟩
  refine ⟨W, ⟨hWfam, hWbd⟩, fun s ↦ hfix s 0 (Or.inl rfl),
    ⟨⟨⟨hWfam.comp c₁, hWbd.comp c₁⟩, fun s ↦ isRegularAt_empty _⟩, ?_⟩, hWreg,
    fun j hj s t hs ↦ hfix s t (Or.inr ⟨j, hj, hs⟩)⟩
  convert hZ.isSmoothFamilyOn_one using 1
  ext x
  refine (hW (sp.symm x.1, (ch.symm x.2, 1))).trans ?_
  show (sp (sp.symm x.1), (ch (ch.symm x.2), (1 : I))) ∈ Z ↔ _
  rw [sp.apply_symm_apply, Homeomorph.apply_symm_apply]
  rfl

end CobordismProgram.Smoothing
