import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedClauses
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlue
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies

/-!
# The walls of the family given by an identification are regular

The walls over a point of a lower stratum are those of a link put into those of the identified
representative.  The frame up to rotation and the point of the link depend continuously on the
point, and near a point they are functions of every nearby point of the space through a projection
onto the family, so the composites of the two smooth families give the walls.

## Main results

* `CobordismSingularities.Collar.eventually_linkData_identifiedFamily`: continuity of the data.
* `CobordismSingularities.Collar.isRegularWalls_identifiedFamily`: the walls are regular.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (coordPart fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls IsLinkData
  IsLinkFamily IsRegularWalls IsOver collarType forgetCollar mkValue wallGraph boxComb changeDim
  exists_projection_part extendZero_changeDim changeDim_apply)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω) (hX : IsLinkData X)
  (hL : IsLinkFamily X) {β : Fin m}

/-- **The data over a point are continuous.** Near a point of the stratum `i + 1` the frames and
points of links over the points of that stratum can be chosen near those over it. -/
theorem eventually_linkData_identifiedFamily {p₀ : (identifiedFamily hk hσ hω hX hL).family.total}
    {i : Fin k} {r : StratumRep X i.castSucc.succ}
    {w : StratumRep X (Fin.last k).succ} {e : ℕ → ℝ}
    (hw : (Excision.collarPoint k p₀.1, w) ∈ identifiedReps σ ω β k) {pt : ℕ → ℝ}
    {r₀ : StratumRep (X.cutLength (Fin.last k)) i.succ}
    (hover : IsOver w e r₀ pt r)
    (hpt : pt = fun t ↦ fold (k + 1 - ((i : ℕ) + 1)) (coordPart n p₀.1.1.1) t -
      (Excision.collarPoint k p₀.1).1.1 t)
    {A : Set ((Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ))}
    (hA : A ∈ 𝓝 ((Excision.collarPoint k p₀.1, w.frame), e)) :
    ∀ᶠ q in 𝓝 p₀.1, ∀ (hq : q ∈ (identifiedFamily hk hσ hω hX hL).family.part β)
      (r' : StratumRep X i.castSucc.succ),
      (value (identifiedFamily hk hσ hω hX hL)
          ⟨q, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq⟩).1 =
        mkValue i.castSucc.succ r' →
        ∃ w' e', ∃ r₀' : StratumRep (X.cutLength (Fin.last k)) i.succ,
          (Excision.collarPoint k q, w') ∈ identifiedReps σ ω β k ∧
          (e', r₀') ∈ X.link (Fin.last k) w'.frame i.succ ∧ ∃ pt', IsOver w' e' r₀' pt' r' ∧
            (pt' = fun t ↦ fold (k + 1 - ((i : ℕ) + 1)) (coordPart n q.1.1) t -
              (Excision.collarPoint k q).1.1 t) ∧
            ((Excision.collarPoint k q, w'.frame), e') ∈ A := by
  obtain ⟨B, hB, C, hC, hBC⟩ := mem_nhds_prod_iff.1 hA
  obtain ⟨Z, hZ, F, hF, hZF⟩ := mem_nhds_prod_iff.1 hB
  obtain ⟨D, hD, P, hP, hDP⟩ := mem_nhds_prod_iff.1
    (hω.eventually_offset_mem (j := i.succ) hL hw hover.offset hC)
  obtain ⟨Z', hZ', F', hF', hDZ⟩ := mem_nhds_prod_iff.1 hD
  have hsmul := IsClassConfigPart.eventually_exists_smul_mem hk hσ hw
    (Structured.Excision.Rep.continuous_frame_vec.fst.continuousAt.preimage_mem_nhds
      (x := w) (inter_mem hF hF'))
  let off : Point n a.len → (ℕ → ℝ) := fun q t ↦
    fold (k + 1 - ((i : ℕ) + 1)) (coordPart n q.1.1) t - (Excision.collarPoint k q).1.1 t
  have hcol := continuous_collarPointBelow (n := n) (l := a.len) k
  have hoff : Continuous off := continuous_pi fun t ↦ by
    refine Continuous.sub ?_ ((continuous_apply t).comp (continuous_fst.comp
      (continuous_fst.comp hcol)))
    simp only [fold, coordPart]
    split_ifs <;> fun_prop
  filter_upwards [hcol.continuousAt.preimage_mem_nhds (inter_mem hZ hZ'),
    hcol.continuousAt.eventually hsmul,
    hoff.continuousAt.preimage_mem_nhds (show P ∈ 𝓝 (off p₀.1) by
      rw [show off p₀.1 = pt from hpt.symm]; exact hP)] with q hqZ hqs hqP
  intro hq r' hr'
  obtain ⟨w', hw', e', r₀', hr₀', pt', hover', hpos⟩ :=
    exists_over_of_value hk hσ hω hX hL (j := i.succ)
      (p := ⟨q, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq⟩) hq hr'
  obtain ⟨g, hgF⟩ := hqs β _ hw' rfl
  have hw'' := hω.smul_mem hw' g
  have hover'' := hover'.smul_base g
  have hpt' : pt' = off q := funext fun t ↦ by
    have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) hpos) t
    rw [hr'] at h
    exact eq_sub_of_add_eq h.symm
  refine ⟨g • w', e', r₀'.rotDirections g, hw'',
    Structured.Excision.rotDirections_mem_link hr₀' g, pt', hover'', hpt',
    hBC (mk_mem_prod (hZF (mk_mem_prod hqZ.1 hgF.1)) ?_)⟩
  exact hDP (mk_mem_prod (hDZ (mk_mem_prod hqZ.2 hgF.2)) hqP) β _ hw'' rfl rfl e'
    (by rw [show off q = pt' from hpt'.symm]; exact hover''.offset)

include hk hσ hω in
/-- The frame up to rotation and the point of the link over a point do not depend on the choice. -/
theorem linkData_unique {q : Point n a.len} {i : Fin k}
    {w w' : StratumRep X (Fin.last k).succ} {e e' pt : ℕ → ℝ}
    {r r' : StratumRep (X.cutLength (Fin.last k)) i.succ} {r₁ r₁' : StratumRep X i.castSucc.succ}
    (hw : (q, w) ∈ identifiedReps σ ω β k) (hw' : (q, w') ∈ identifiedReps σ ω β k)
    (h : IsOver w e r pt r₁) (h' : IsOver w' e' r' pt r₁') :
    (Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
      (X.Frame (Fin.last k).succ)) w.frame) = Quotient.mk _ w'.frame ∧ e = e' := by
  obtain ⟨g, hg⟩ := hω.exists_smul_eq hk hσ hw hw' rfl
  change g • w = w' at hg
  subst hg
  exact ⟨(Quotient.sound (MulAction.mem_orbit w.frame g) :
      Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
        (X.Frame (Fin.last k).succ)) (g • w.frame) = Quotient.mk _ w.frame).symm,
    ((hω.walls β k _ hw').eq_of_isOver (j := ((i.succ : Fin (k + 1)) : ℕ)) (h.smul_base g) h')⟩

/-- **The walls over the points of a lower stratum are continuous.** -/
theorem exists_continuousOn_wallGraph (i : Fin k) (j : ℕ) :
    ∃ G, ContinuousOn G
        (Prod.fst '' wallGraph (forgetCollar (identifiedFamily hk hσ hω hX hL)) β i.castSucc j) ∧
      ∀ x ∈ wallGraph (forgetCollar (identifiedFamily hk hσ hω hX hL)) β i.castSucc j,
        x.2 = G x.1 := by
  classical
  obtain ⟨G₀, hG₀, hG₀e⟩ := (hω.regular j).1
  obtain ⟨G₁, hG₁, hG₁e⟩ := (hω.regular ((i : ℕ) + 1)).1
  obtain ⟨Gl, hGL, hGLe⟩ := (hL.regular (Fin.last k) i j).1
  obtain ⟨Gv, hGv, hGve⟩ := hL.continuous_vec (Fin.last k) i.succ
  set S := wallGraph (forgetCollar (identifiedFamily hk hσ hω hX hL)) β i.castSucc j
  let G : (Point n a.len × X.Frame i.castSucc.succ) × ((ℕ → ℝ) × Ambient n) →
      (ℕ → ℝ) × (ℕ → ℝ) := fun x ↦ if h : ∃ o, (x, o) ∈ S then h.choose else 0
  have huniq : ∀ x o o', (x, o) ∈ S → (x, o') ∈ S → o = o' := by
    rintro x o o' ⟨hp, r, hr, hf, hm⟩ ⟨_, r', hr', hf', hm'⟩
    obtain ⟨g, hg⟩ := Structured.Excision.mkValue_eq_iff.1 (hr.symm.trans hr')
    subst hg
    obtain rfl : g = 1 := hX.eq_one_of_smul_eq i.castSucc.succ g r'.frame (hf.trans hf'.symm)
    rw [one_smul] at hm
    exact (walls_identifiedFamily hk hσ hω hX hL
      ⟨x.1.1, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hp⟩ hp
      i.castSucc r' hr').1.unique j _ hm _ hm' rfl
  have hGeq : ∀ x ∈ S, x.2 = G x.1 := fun x hx ↦ by
    have h : ∃ o, (x.1, o) ∈ S := ⟨x.2, hx⟩
    simp only [G, dif_pos h]
    exact huniq _ _ _ hx h.choose_spec
  refine ⟨G, ?_, hGeq⟩
  rintro _ ⟨⟨⟨⟨q₀, f₁⟩, e'', U⟩, o₀⟩, hx₀, rfl⟩
  obtain ⟨hq₀, r, hr, hfr, hm⟩ := id hx₀
  obtain ⟨w, hw, e, r₀, hr₀, pt, hover, hpos⟩ :=
    exists_over_of_value hk hσ hω hX hL (j := i.succ)
      (p := ⟨q₀, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq₀⟩) hq₀ hr
  have hpt : pt = fun t ↦ fold (k + 1 - ((i : ℕ) + 1)) (coordPart n q₀.1.1) t -
      (Excision.collarPoint k q₀).1.1 t := funext fun t ↦ by
    have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) hpos) t
    rw [show (value (identifiedFamily hk hσ hω hX hL) ⟨q₀,
        (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq₀⟩).1 = _ from hr] at h
    exact eq_sub_of_add_eq h.symm
  -- the composite of the three graphs
  let Y := ((Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ)) ×
    (X.Frame i.castSucc.succ × ((ℕ → ℝ) × Ambient n))
  let inL : Y → ((MulAction.orbitRel.Quotient
      (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) (X.Frame (Fin.last k).succ) ×
        (ℕ → ℝ)) × X.Frame i.castSucc.succ) × ((ℕ → ℝ) × Ambient n) :=
    fun y ↦ (((Quotient.mk _ y.1.1.2, y.1.2), y.2.1), y.2.2)
  let B : Y → Ambient n := fun y ↦
    boxComb ((i.succ : Fin (k + 1)) : ℕ) (Gv ((y.1.1.2, y.1.2), y.2.1)) y.2.2.2.2
  let in₁ : Y → (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) :=
    fun y ↦ (y.1.1, (y.1.2, B y))
  let in₀ : Y → (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) :=
    fun y ↦ (y.1.1, (y.1.2 + (Gl (inL y)).1, ((Gl (inL y)).2, 0) + B y))
  let SL : Set ((((MulAction.orbitRel.Quotient
      (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) (X.Frame (Fin.last k).succ) ×
        (ℕ → ℝ)) × X.Frame i.castSucc.succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) :=
    {x | ∃ f e, ∃ r : StratumRep (X.cutLength (Fin.last k)) i.succ,
      x.1.1.1 = (Quotient.mk _ f, e) ∧ (e, r) ∈ X.link (Fin.last k) f i.succ ∧
        r.frame = x.1.1.2 ∧ (x.1.2, x.2) ∈ r.walls j}
  let Sω : ℕ → Set (((Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) ×
      ((ℕ → ℝ) × (ℕ → ℝ))) := fun j ↦
    {x | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
      z.1 = x.1.1.1 ∧ z.2.frame = x.1.1.2 ∧ (x.1.2, x.2) ∈ z.2.walls j}
  let T : Set Y := {y | inL y ∈ Prod.fst '' SL ∧
    ((y.1.1.2, y.1.2), y.2.1) ∈ {x : (X.Frame (Fin.last k).succ × (ℕ → ℝ)) ×
      X.Frame (i.succ.castLE (Nat.le_succ _)) | ∃ r, (x.1.2, r) ∈ X.link (Fin.last k) x.1.1 i.succ ∧
        r.frame = x.2} ∧
    in₁ y ∈ Prod.fst '' Sω ((i : ℕ) + 1) ∧ in₀ y ∈ Prod.fst '' Sω j}
  let Θ : Y → (ℕ → ℝ) × (ℕ → ℝ) := fun y ↦
    ((G₀ (in₀ y)).1 - (G₁ (in₁ y)).1, (G₀ (in₀ y)).2 - (G₁ (in₁ y)).2)
  have hΘ : ContinuousOn Θ T := by
    have hinL : Continuous inL := ((((continuous_quot_mk.comp (continuous_snd.comp
      (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
    have hGL' : ContinuousOn (fun y ↦ Gl (inL y)) T :=
      hGL.comp hinL.continuousOn fun y hy ↦ hy.1
    have hB : ContinuousOn B T := by
      refine continuous_boxComb.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
      exact hGv.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦ hy.2.1
    have h₁ : ContinuousOn (fun y ↦ G₁ (in₁ y)) T :=
      hG₁.comp ((Continuous.continuousOn (by fun_prop)).prodMk
        ((Continuous.continuousOn (by fun_prop)).prodMk hB)) fun y hy ↦ hy.2.2.1
    have h₀ : ContinuousOn (fun y ↦ G₀ (in₀ y)) T :=
      hG₀.comp ((Continuous.continuousOn (by fun_prop)).prodMk
        (((Continuous.continuousOn (by fun_prop)).add
          (continuous_fst.comp_continuousOn hGL')).prodMk
            (((continuous_snd.comp_continuousOn hGL').prodMk continuousOn_const).add hB)))
        fun y hy ↦ hy.2.2.2
    exact ((continuous_fst.comp_continuousOn h₀).sub (continuous_fst.comp_continuousOn h₁)).prodMk
      ((continuous_snd.comp_continuousOn h₀).sub (continuous_snd.comp_continuousOn h₁))
  -- the data over a point give the point of the composite
  have hdata : ∀ (q : Point n a.len) (f : X.Frame i.castSucc.succ) (z : (ℕ → ℝ) × Ambient n) o
      (w' : StratumRep X (Fin.last k).succ) e' (r₀' : StratumRep (X.cutLength (Fin.last k)) i.succ)
      (r' : StratumRep X i.castSucc.succ) pt',
      (Excision.collarPoint k q, w') ∈ identifiedReps σ ω β k →
      (e', r₀') ∈ X.link (Fin.last k) w'.frame i.succ → IsOver w' e' r₀' pt' r' →
      r'.frame = f → (z, o) ∈ r'.walls j →
      (((Excision.collarPoint k q, w'.frame), e'), (f, z)) ∈ T ∧
        Θ (((Excision.collarPoint k q, w'.frame), e'), (f, z)) = o := by
    rintro q f z o w' e' r₀' r' pt' hw' hr₀' hover' rfl hz
    rw [hover'.walls] at hz
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hpu, h₀, h₁, ho⟩ := hz
    let y : Y := (((Excision.collarPoint k q, w'.frame), e'), (r'.frame, z))
    have hL' : ((inL y, (p, u)) : _ × ((ℕ → ℝ) × (ℕ → ℝ))) ∈ SL :=
      ⟨w'.frame, e', r₀', rfl, hr₀', hover'.frame.symm, hpu⟩
    have hLv : Gl (inL y) = (p, u) := (hGLe _ hL').symm
    have hBv : B y = boxComb ((i.succ : Fin (k + 1)) : ℕ) r₀'.vec z.2.2 := by
      show boxComb _ (Gv ((w'.frame, e'), r'.frame)) _ = _
      rw [hover'.frame, ← hGve _ _ _ hr₀']
    have h₁' : ((in₁ y, (pt₀, V₀)) : _ × ((ℕ → ℝ) × (ℕ → ℝ))) ∈ Sω ((i : ℕ) + 1) := by
      refine ⟨β, k, _, hw', rfl, rfl, ?_⟩
      show ((e', B y), (pt₀, V₀)) ∈ w'.walls ((i : ℕ) + 1)
      rw [hBv]
      exact h₀
    have h₀' : ((in₀ y, (pt₁, V₁)) : _ × ((ℕ → ℝ) × (ℕ → ℝ))) ∈ Sω j := by
      refine ⟨β, k, _, hw', rfl, rfl, ?_⟩
      show ((e' + (Gl (inL y)).1, ((Gl (inL y)).2, 0) + B y), (pt₁, V₁)) ∈ w'.walls j
      rw [hBv, hLv]
      exact h₁
    refine ⟨⟨⟨_, hL', rfl⟩, ⟨r₀', hr₀', hover'.frame.symm⟩, ⟨_, h₁', rfl⟩, ⟨_, h₀', rfl⟩⟩, ?_⟩
    show ((G₀ (in₀ y)).1 - (G₁ (in₁ y)).1, (G₀ (in₀ y)).2 - (G₁ (in₁ y)).2) = o
    rw [← hG₀e _ h₀', ← hG₁e _ h₁']
    exact ho.symm
  obtain ⟨hy₀, hΘ₀⟩ := hdata q₀ f₁ (e'', U) o₀ w e r₀ r pt hw hr₀ hover hfr hm
  intro N hN
  rw [← hGeq _ hx₀] at hN
  have hev := eventually_nhdsWithin_iff.1
    ((hΘ _ hy₀).preimage_mem_nhdsWithin (t := N) (by rw [hΘ₀]; exact hN))
  obtain ⟨A, hA, A', hA', hAA⟩ := mem_nhds_prod_iff.1 hev
  have hlink := eventually_linkData_identifiedFamily hk hσ hω hX hL
    (p₀ := ⟨q₀, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq₀⟩)
    hw hover hpt hA
  show ∀ᶠ x in 𝓝[Prod.fst '' S] _, G x ∈ N
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuous_fst.comp continuous_fst).continuousAt.eventually hlink),
    mem_nhdsWithin_of_mem_nhds (((continuous_snd.comp continuous_fst).prodMk
      continuous_snd).continuousAt.preimage_mem_nhds hA')] with x hx hxl hxA
  obtain ⟨⟨x', o⟩, hxS, rfl⟩ := hx
  obtain ⟨hq, r', hr', hfr', hm'⟩ := id hxS
  obtain ⟨w', e', r₀', hw', hr₀', pt', hover', -, hA''⟩ := hxl hq r' hr'
  obtain ⟨hT, hΘ'⟩ := hdata x'.1.1 x'.1.2 x'.2 o w' e' r₀' r' pt' hw' hr₀' hover' hfr' hm'
  have hmem : Θ (((Excision.collarPoint k x'.1.1, w'.frame), e'), (x'.1.2, x'.2)) ∈ N :=
    hAA (mk_mem_prod hA'' hxA) hT
  show G x' ∈ N
  rw [← hGeq _ hxS]
  rw [hΘ'] at hmem
  exact hmem

/-- **The walls over the points of a lower stratum are smooth along the links.** -/
theorem exists_smooth_wallGraph (i : Fin k) (j : ℕ) :
    ∀ x₀ ∈ wallGraph (forgetCollar (identifiedFamily hk hσ hω hX hL)) β i.castSucc j,
      ∃ U : Set (Point n a.len), IsOpen U ∧
      x₀.1.1.1 ∈ U ∧ ∃ (r r' : ℕ) (Ψ : Point n a.len → (Fin r → ℝ) → (Fin r' → ℝ)),
        IsSmoothFamily U Ψ ∧
        ∀ x ∈ wallGraph (forgetCollar (identifiedFamily hk hσ hω hX hL)) β i.castSucc j,
          x.1.1.1 ∈ U → x.1.2.2.2 = 0 → ∃ e u : Fin r → ℝ,
            x.1.2.1 = extendZero r e ∧ x.1.2.2.1 = extendZero r u ∧
              x.2 = (extendZero r' (Ψ x.1.1.1 e),
                extendZero r' (fderiv ℝ (Ψ x.1.1.1) e u)) := by
  classical
  rintro ⟨⟨⟨q₀, f₁⟩, e'', U₀⟩, o₀⟩ hx₀
  obtain ⟨hq₀, r, hr, hfr, hm⟩ := id hx₀
  obtain ⟨w, hw, e, r₀, hr₀, pt, hover, hpos⟩ :=
    exists_over_of_value hk hσ hω hX hL (j := i.succ)
      (p := ⟨q₀, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq₀⟩) hq₀ hr
  have hm' := hover.walls ▸ hm
  obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hpu, h₀, h₁, -⟩ := hm'
  -- the smooth families near the data
  obtain ⟨UL, hUL, hULmem, rL, rL', ΨL, hΨL, hΨLrep⟩ := (hL.regular (Fin.last k) i j).2
    ((((Quotient.mk _ w.frame, e), f₁), (e'', U₀)), (p, u))
    ⟨w.frame, e, r₀, rfl, hr₀, hover.frame.symm.trans hfr, hpu⟩
  obtain ⟨Uω, hUω, hUωmem, r₂, r₂', Ψω, hΨω, hΨωrep⟩ := (hω.regular j).2
    (((Excision.collarPoint k q₀, w.frame), (e + p, (u, 0) + boxComb _ r₀.vec U₀.2)), (pt₁, V₁))
    ⟨β, k, _, hw, rfl, rfl, h₁⟩
  obtain ⟨U₁, hU₁, hU₁mem, r₁, r₁', Ψ₁, -, hΨ₁rep⟩ := (hω.regular ((i : ℕ) + 1)).2
    (((Excision.collarPoint k q₀, w.frame), (e, boxComb _ r₀.vec U₀.2)), (pt₀, V₀))
    ⟨β, k, _, hw, rfl, rfl, h₀⟩
  -- the points of the stratum
  let D : Set (Point n a.len) := {q | ∃ hq : q ∈ (identifiedFamily hk hσ hω hX hL).family.part β,
    Structured.Excision.codim
      (value (identifiedFamily hk hσ hω hX hL) ⟨q,
          (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq⟩).1 = (i : ℕ) + 1}
  have hDr : ∀ q : D, ∃ r : StratumRep X i.castSucc.succ,
      (value (identifiedFamily hk hσ hω hX hL) ⟨q.1,
          (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part q.2.choose⟩).1 =
        mkValue i.castSucc.succ r := fun q ↦ by
    obtain ⟨j', r', hr'⟩ := Structured.Excision.exists_mkValue
      (value (identifiedFamily hk hσ hω hX hL) ⟨q.1,
          (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part q.2.choose⟩).1
    obtain rfl : j' = i.castSucc.succ := Fin.ext (by
      have h := q.2.choose_spec
      rw [← hr'] at h
      exact h)
    exact ⟨r', hr'.symm⟩
  choose rD hrD using hDr
  choose wD hwD eD r₀D hr₀D ptD hoverD hposD using fun q : D ↦
    exists_over_of_value hk hσ hω hX hL (j := i.succ)
      (p := ⟨q.1, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part q.2.choose⟩)
      q.2.choose (hrD q)
  have hptD : ∀ q : D, ptD q = fun t ↦ fold (k + 1 - ((i : ℕ) + 1)) (coordPart n q.1.1.1) t -
      (Excision.collarPoint k q.1).1.1 t := fun q ↦ funext fun t ↦ by
    have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) (hposD q)) t
    rw [hrD q] at h
    exact eq_sub_of_add_eq h.symm
  let base : D → MulAction.orbitRel.Quotient
      (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) (X.Frame (Fin.last k).succ) ×
        (ℕ → ℝ) := fun q ↦ (Quotient.mk _ (wD q).frame, eD q)
  have hbase : Continuous base := continuous_iff_continuousAt.2 fun q N hN ↦ by
    have hpair : Continuous fun x : (Point n a.len × X.Frame (Fin.last k).succ) × (ℕ → ℝ) ↦
        ((Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
          (X.Frame (Fin.last k).succ)) x.1.2, x.2)) :=
      (continuous_quot_mk.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have hev := eventually_linkData_identifiedFamily hk hσ hω hX hL
      (p₀ := ⟨q.1, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part q.2.choose⟩)
      (hwD q) (hoverD q) (hptD q) (hpair.continuousAt.preimage_mem_nhds
        (x := ((Excision.collarPoint k q.1, (wD q).frame), eD q)) hN)
    show ∀ᶠ q' in 𝓝 q, base q' ∈ N
    filter_upwards [(continuous_subtype_val.continuousAt (x := q)).eventually hev] with q' hq'
    obtain ⟨w', e', r₀', hw', -, pt', hover', hpt', hN'⟩ := hq' q'.2.choose _ (hrD q')
    rw [← hptD q'] at hpt'
    subst hpt'
    obtain ⟨h₁, h₂⟩ := linkData_unique hk hσ hω (hwD q') hw' (hoverD q') hover'
    show (Quotient.mk _ (wD q').frame, eD q') ∈ N
    rw [h₁, h₂]
    exact hN'
  obtain ⟨Uπ, hUπ, hqπ, π, hπ, hπmem, hπfix⟩ :=
    exists_projection_part (fieldTuple (forgetCollar (identifiedFamily hk hσ hω hX hL)))
      (β := β) hq₀
  -- the neighbourhood
  let G : Set (Point n a.len) :=
    {q | q.1.1 0 ∈ Ioo (((i : ℕ) : ℝ) + 1 - 1) (((i : ℕ) : ℝ) + 1 + 1)}
  have hG : IsOpen G := isOpen_Ioo.preimage (by fun_prop)
  have hGD : ∀ q, q ∈ (identifiedFamily hk hσ hω hX hL).family.part β →
      (q ∈ G ↔ q ∈ D) := fun q hq ↦ by
    have htag := (isIdentifiedValue_value hk hσ hω hX hL
      ⟨q, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq⟩).1.tag
    refine ⟨fun h ↦ ⟨hq, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ : q.1.1 0 ∈ Ioo _ _ := h
      rw [htag] at h₁ h₂
      have h₁' := sub_lt_iff_lt_add.1 h₁
      norm_cast at h₁' h₂
      omega
    · show q.1.1 0 ∈ Ioo _ _
      rw [htag, h]
      push_cast
      exact ⟨by linarith, by linarith⟩
  let U' : Set (Point n a.len) := Uπ ∩ π ⁻¹' G
  have hU' : IsOpen U' := hπ.isOpen_inter_preimage hUπ hG
  have hπD : ∀ q : U', π q.1 ∈ D := fun q ↦ (hGD _ (hπmem _ q.2.1)).1 q.2.2
  let βU : Point n a.len → MulAction.orbitRel.Quotient
      (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) (X.Frame (Fin.last k).succ) ×
        (ℕ → ℝ) := fun q ↦ if h : q ∈ U' then base ⟨_, hπD ⟨q, h⟩⟩ else (Quotient.mk _ w.frame, e)
  have hβU : ContinuousOn βU U' := continuousOn_iff_continuous_domRestrict.2 <| by
    have h : Continuous fun q : U' ↦ base ⟨_, hπD q⟩ :=
      hbase.comp (((hπ.mono inter_subset_left).comp_continuous continuous_subtype_val
        fun q ↦ q.2).subtype_mk _)
    refine h.congr fun q ↦ ?_
    simp only [domRestrict_apply, βU, dif_pos q.2]
  have hq₀G : q₀ ∈ G := (hGD q₀ hq₀).2 ⟨hq₀, by
    rw [show (value (identifiedFamily hk hσ hω hX hL) ⟨q₀,
        (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq₀⟩).1 = _ from hr]; rfl⟩
  have hq₀U : q₀ ∈ U' := ⟨hqπ, by rw [mem_preimage, hπfix q₀ hqπ hq₀]; exact hq₀G⟩
  have hval₀ : βU q₀ = (Quotient.mk _ w.frame, e) := by
    simp only [βU, dif_pos hq₀U]
    set q₁ : D := ⟨π q₀, hπD ⟨q₀, hq₀U⟩⟩
    have hq₁ : q₁.1 = q₀ := hπfix q₀ hqπ hq₀
    have hpos' : pt = ptD q₁ := by
      rw [hptD q₁, hq₁]
      funext t
      have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) hpos) t
      rw [show (value (identifiedFamily hk hσ hω hX hL) ⟨q₀,
          (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq₀⟩).1 = _ from hr] at h
      exact eq_sub_of_add_eq h.symm
    obtain ⟨h₁, h₂⟩ := linkData_unique hk hσ hω (hwD q₁) (hq₁.symm ▸ hw) (hoverD q₁)
      (hpos' ▸ hover)
    exact Prod.ext h₁ h₂
  have hcol := continuous_collarPointBelow (n := n) (l := a.len) k
  let V : Set (Point n a.len) := (U' ∩ βU ⁻¹' UL) ∩ Excision.collarPoint k ⁻¹' (Uω ∩ U₁)
  have hV : IsOpen V :=
    (hβU.isOpen_inter_preimage hU' hUL).inter ((hUω.inter hU₁).preimage hcol)
  let R : ℕ := max r₂' r₁'
  let c : Point n a.len → (Fin r₂ → ℝ) := fun q t ↦ (βU q).2 t
  let off : Point n a.len → (Fin R → ℝ) := fun q t ↦
    fold (k + 1 - ((i : ℕ) + 1)) (coordPart n q.1.1) t - (Excision.collarPoint k q).1.1 t
  let Φ : Point n a.len → (Fin rL → ℝ) → (Fin R → ℝ) := fun q y ↦
    changeDim r₂' R (Ψω (Excision.collarPoint k q) (c q + changeDim rL' r₂ (ΨL (βU q) y))) -
      off q
  have hconst : ∀ {r r' : ℕ} {b : Point n a.len → (Fin r' → ℝ)}, ContinuousOn b V →
      IsSmoothFamily V fun q (_ : Fin r → ℝ) ↦ b q := fun {r r' b} hb ↦
    isSmoothFamily_iff_subtype.2 (IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : (Fin r → ℝ) × (Fin r' → ℝ) ↦ x.2) contDiff_snd
        (continuousOn_iff_continuous_domRestrict.1 hb) univ)
  have hΦ : IsSmoothFamily V Φ := by
    have hin : IsSmoothFamily V fun q y ↦ c q + changeDim rL' r₂ (ΨL (βU q) y) :=
      (hconst (continuousOn_pi.2 fun t ↦ ((continuous_apply (t : ℕ)).comp
        continuous_snd).comp_continuousOn (hβU.mono fun q hq ↦ hq.1.1))).add
        ((hΨL.comp_param (hβU.mono fun q hq ↦ hq.1.1) fun q hq ↦ hq.1.2).comp_left _)
    have hout := (((hΨω.comp_param hcol.continuousOn fun q (hq : q ∈ V) ↦ hq.2.1).comp hin
      ).comp_left (changeDim r₂' R)).add (hconst (b := fun q ↦ -off q) (by
        refine (continuous_pi fun t ↦ ?_).neg.continuousOn
        refine Continuous.sub ?_ ((continuous_apply (t : ℕ)).comp
          (continuous_fst.comp (continuous_fst.comp hcol)))
        simp only [fold, coordPart]
        split_ifs <;> fun_prop))
    simpa only [Φ, sub_eq_add_neg] using hout
  refine ⟨V, hV, ⟨⟨hq₀U, ?_⟩, hUωmem, hU₁mem⟩, rL, R, Φ, hΦ, ?_⟩
  · show βU q₀ ∈ UL
    rw [hval₀]
    exact hULmem
  rintro ⟨⟨⟨q, f⟩, e', U⟩, o⟩ hx hqV hU0
  obtain ⟨⟨hqU, hqUL⟩, hqω, hq1⟩ := hqV
  obtain ⟨hq, r', hr', hfr', hm''⟩ := id hx
  set q₁ : D := ⟨π q, hπD ⟨q, hqU⟩⟩
  have hq₁ : q₁.1 = q := hπfix q hqU.1 hq
  have hβq : βU q = (Quotient.mk _ (wD q₁).frame, eD q₁) := by simp only [βU, dif_pos hqU]; rfl
  obtain ⟨w', hw', eq, r₀', hr₀', pt', hover', hpos''⟩ :=
    exists_over_of_value hk hσ hω hX hL (j := i.succ)
      (p := ⟨q, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq⟩) hq hr'
  have hpt' : pt' = ptD q₁ := by
    rw [hptD q₁, hq₁]
    funext t
    have h := congrFun (congrArg (fun z : Point n a.len ↦ z.1.1) hpos'') t
    rw [show (value (identifiedFamily hk hσ hω hX hL)
      ⟨q, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hq⟩).1 = _ from hr'] at h
    exact eq_sub_of_add_eq h.symm
  obtain ⟨hcls, heq⟩ := linkData_unique hk hσ hω (hwD q₁) (hq₁.symm ▸ hw') (hoverD q₁)
    (hpt' ▸ hover')
  rw [hcls, heq] at hβq
  rw [hover'.walls] at hm''
  obtain ⟨p', u', pt₀', V₀', pt₁', V₁', hpu', h₀', h₁', ho⟩ := hm''
  change U.2 = 0 at hU0
  have hB0 : ∀ v : Fin n → Ambient n, boxComb ((i.succ : Fin (k + 1)) : ℕ) v U.2 = 0 := fun v ↦ by
    show (Structured.Excision.boxCombₗ _ v) U.2 = 0
    rw [hU0, map_zero]
  dsimp only at h₀' h₁'
  rw [hB0] at h₀' h₁'
  rw [add_zero] at h₁'
  obtain ⟨y, v, hy, hv, hpy⟩ := hΨLrep ((((βU q), f), (e', U)), (p', u'))
    ⟨w'.frame, eq, r₀', hβq, hr₀', hover'.frame.symm.trans hfr', hpu'⟩ hqUL hU0
  obtain ⟨x₁, _, hx₁, -, ho₁⟩ := hΨ₁rep
    (((Excision.collarPoint k q, w'.frame), (eq, 0)), (pt₀', V₀'))
    ⟨β, k, _, hw', rfl, rfl, h₀'⟩ hq1 rfl
  obtain ⟨x₂, v₂, hx₂, hv₂, ho₂⟩ := hΨωrep
    (((Excision.collarPoint k q, w'.frame), (eq + p', (u', 0))), (pt₁', V₁'))
    ⟨β, k, _, hw', rfl, rfl, h₁'⟩ hqω rfl
  dsimp only at hy hv hpy hx₁ ho₁ hx₂ hv₂ ho₂
  obtain ⟨hp'y, hu'y⟩ := Prod.ext_iff.1 hpy
  obtain ⟨hpt₁, hV₁⟩ := Prod.ext_iff.1 ho₂
  obtain ⟨hpt₀, -⟩ := Prod.ext_iff.1 ho₁
  dsimp only at hp'y hu'y hpt₁ hV₁ hpt₀
  obtain rfl : V₀' = 0 := (hω.walls β k _ hw').snd_eq_zero h₀'
  have hoff0 : pt₀' = pt' := (hω.walls β k _ hw').point_eq _ eq _ _ _ _ _ _ h₀' hover'.offset
  -- the argument of the outer family
  have harg : c q + changeDim rL' r₂ (ΨL (βU q) y) = x₂ := by
    funext t
    have h := congrFun hx₂ (t : ℕ)
    rw [Pi.add_apply, hp'y] at h
    simp only [Pi.add_apply, c, hβq, changeDim_apply] at h ⊢
    rw [h]
    simp [extendZero]
  refine ⟨y, v, hy, hv, ho.trans (Prod.ext ?_ ?_)⟩
  · show pt₁' - pt₀' = extendZero R (Φ q y)
    funext t
    by_cases ht : t < R
    · simp only [extendZero, dif_pos ht, Φ, Pi.sub_apply, changeDim_apply, harg, off]
      rw [hpt₁, hoff0, hpt', hptD q₁, hq₁]
      rfl
    · have h₁ : pt₁' t = 0 := by
        rw [hpt₁, extendZero, dif_neg fun h ↦ ht (lt_of_lt_of_le h (le_max_left _ _))]
      have h₀ : pt₀' t = 0 := by
        rw [hpt₀, extendZero, dif_neg fun h ↦ ht (lt_of_lt_of_le h (le_max_right _ _))]
      simp [extendZero, ht, h₁, h₀]
  · show V₁' - 0 = extendZero R (fderiv ℝ (Φ q) y v)
    have hdL := (((hΨL.1 _ hqUL).differentiable (by simp)) y).hasFDerivAt
    have hdω := (((hΨω.1 _ hqω).differentiable (by simp)) x₂).hasFDerivAt
    rw [← harg] at hdω
    have hd : HasFDerivAt (Φ q) ((changeDim r₂' R).comp
        ((fderiv ℝ (Ψω (Excision.collarPoint k q)) (c q + changeDim rL' r₂ (ΨL (βU q) y))).comp
          ((changeDim rL' r₂).comp (fderiv ℝ (ΨL (βU q)) y)))) y :=
      ((changeDim r₂' R).hasFDerivAt.comp y
        (hdω.comp y (((changeDim rL' r₂).hasFDerivAt.comp y hdL).const_add (c q)))).sub_const _
    have hv' : changeDim rL' r₂ (fderiv ℝ (ΨL (βU q)) y v) = v₂ :=
      Structured.Excision.changeDim_eq (hu'y.symm.trans hv₂)
    rw [sub_zero, hd.fderiv, hV₁]
    simp only [ContinuousLinearMap.comp_apply, harg, hv']
    exact (extendZero_changeDim (le_max_left _ _) _).symm

/-- **The walls over the points of the family are regular.** -/
theorem isRegularWalls_identifiedFamily (i : Fin (k + 1)) (j : ℕ) :
    IsRegularWalls (wallGraph (forgetCollar (identifiedFamily hk hσ hω hX hL)) β i j) := by
  induction i using Fin.lastCases with
  | last =>
    refine IsRegularWalls.comap (hω.regular j) (continuous_collarPointBelow k)
      fun x ⟨hp, r, hr, hf, hx⟩ ↦ ?_
    exact ⟨β, k + 1, _, (exists_top_of_value hk hσ hω hX hL
      (p := ⟨_, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hp⟩) hp hr).1,
      rfl, hf, hx⟩
  | cast i =>
    exact ⟨exists_continuousOn_wallGraph hk hσ hω hX hL i j,
      exists_smooth_wallGraph hk hσ hω hX hL i j⟩

end CobordismSingularities.Collar
