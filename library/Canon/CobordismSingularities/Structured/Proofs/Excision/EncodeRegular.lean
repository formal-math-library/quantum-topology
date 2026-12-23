import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRep
import Canon.Lemmas.CobordismSingularities.Structured.ProductWalls

/-!
# The walls of a tuple are regular

The identifications of a wall are continuous and along the link, near every point of the stratum, a
continuous family of smooth maps with derivative the vector.  Read through representatives, which
move continuously with the point and the frame, and less the point and the vector of the stratum,
they are regular walls.

## Main results

* `CobordismSingularities.Structured.Excision.isRegularWalls_tuple`: the walls over a stratum.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismSingularities.Excision (foldPoint)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k}

/-- Where a point of the double has non-negative wall coordinates it is its own fold. -/
theorem foldPoint_eq_self {r c : ℕ} {x : Total r n l}
    (hx : ∀ t : Fin r, (t : ℕ) < c → 0 ≤ x.1 t) : foldPoint c x = x :=
  Prod.ext (funext fun t ↦ by
    simp only [foldPoint]
    split_ifs with ht
    exacts [abs_of_nonneg (hx t ht), rfl]) rfl

/-- **The walls over a stratum of a tuple are regular.** -/
theorem isRegularWalls_tuple (p : X.Tuple m K l) (β : Fin m) (i : Fin k) (j : ℕ) :
    IsRegularWalls (Set.ofPred fun w : ((TotalInf n l × (ofShape X).Frame i.succ) ×
        ((ℕ → ℝ) × Canon.Bordism.Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦
      ∃ r, IsRepAt p β i.succ w.1.1.1 r ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j) := by
  classical
  set S : Set (((TotalInf n l × (ofShape X).Frame i.succ) ×
      ((ℕ → ℝ) × Canon.Bordism.Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) := Set.ofPred fun w ↦
    ∃ r, IsRepAt p β i.succ w.1.1.1 r ∧ r.frame = w.1.1.2 ∧ (w.1.2, w.2) ∈ r.walls j with hS
  by_cases hj : j < (i : ℕ) + 1
  swap
  · have hempty : ∀ w, w ∉ S := fun w ⟨r, hr, _, hw⟩ ↦ by
      obtain ⟨jj, rfl, -⟩ := hr.mem_walls_iff.1 hw
      exact hj jj.isLt
    refine ⟨⟨fun _ ↦ 0, continuousOn_const, fun w hw ↦ absurd hw (hempty w)⟩,
      fun w hw ↦ absurd hw (hempty w)⟩
  obtain ⟨ι, hι, hc, -, hproj, -, -, hsm⟩ := p.2.2.2.1 i ⟨j, hj⟩ β
  -- the preimages of a frame at a point
  let v : TotalInf n l × (ofShape X).Frame i.succ → Fin n → Canon.Bordism.Ambient n := fun x ↦
    if h : ∃ r : StratumRep (ofShape X) i.succ, IsRepAt p β i.succ x.1 r ∧ r.frame = x.2 then
      h.choose.vec
    else 0
  obtain ⟨R, σ, -, hσ⟩ := p.2.1 i.succ
  obtain ⟨-, hsym, hG⟩ := hσ β
  let hh : (TotalInf n l × (ofShape X).Frame i.succ) × ((ℕ → ℝ) × Canon.Bordism.Ambient n) →
      Canon.Bordism.Ambient n := fun x ↦
    frameComb (i.succ : ℕ) (v x.1) (highPart (i.succ : ℕ) x.2.2.2)
  let src : (TotalInf n l × (ofShape X).Frame i.succ) × ((ℕ → ℝ) × Canon.Bordism.Ambient n) →
      FamilyVector n l × PointVector := fun x ↦ ((x.1.1, hh x), (x.2.1, x.2.2.1))
  -- the walls are the identifications read through the preimages
  have hval : ∀ w ∈ S, src w.1 ∈ X.wallDomain i ⟨j, hj⟩ (p.strata i.succ β) ∧
      ι (src w.1) = (w.1.1.1.1 + w.2.1, (hh w.1).1 + w.2.2) := by
    rintro ⟨⟨⟨q, α⟩, ⟨e, U⟩⟩, ⟨pt, V⟩⟩ ⟨r, hr, hα, hw⟩
    have hv : v (q, α) = r.vec := by
      have h : ∃ r : StratumRep (ofShape X) i.succ, IsRepAt p β i.succ q r ∧ r.frame = α :=
        ⟨r, hr, hα⟩
      simp only [v, dif_pos h]
      refine IsVecAt.unique hG h.choose_spec.1.1 ?_
      exact (h.choose_spec.2.trans hα.symm) ▸ hr.1
    obtain ⟨jj, hjj, -, hW⟩ := hr.mem_walls_iff.1 hw
    obtain rfl : jj = ⟨j, hj⟩ := Fin.ext hjj
    change _ ∈ p.1.2.2 i ⟨j, hj⟩ β at hW
    rw [hι] at hW
    obtain ⟨x, hx, he⟩ := hW
    obtain rfl := (congrArg Prod.fst he :)
    simp only [src, hh, hv]
    exact ⟨hx, congrArg Prod.snd he⟩
  refine ⟨⟨fun x ↦ ((ι (src x)).1 - x.1.1.1, (ι (src x)).2 - (hh x).1), ?_, fun w hw ↦ ?_⟩,
    fun w₀ hw₀ ↦ ?_⟩
  · -- they are continuous
    have hv : ContinuousOn (fun x : (TotalInf n l × (ofShape X).Frame i.succ) ×
        ((ℕ → ℝ) × Canon.Bordism.Ambient n) ↦ v x.1) (Prod.fst '' S) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hex : ∀ y : Prod.fst '' S, ∃ r : StratumRep (ofShape X) i.succ,
          IsRepAt p β i.succ y.1.1.1 r ∧ r.frame = y.1.1.2 := by
        rintro ⟨_, w, ⟨r, hr, hα, -⟩, rfl⟩
        exact ⟨r, hr, hα⟩
      have hmem : ∀ y : Prod.fst '' S, ∃ x ∈ (σ β).M, x.toInf = y.1.1.1 ∧
          foldPoint (k - (i.succ : ℕ)) x = x := fun y ↦ by
        obtain ⟨r, hr, -⟩ := hex y
        obtain ⟨z, hz, hzq, -⟩ := hr.exists_mem
        obtain ⟨x, ⟨hx, hpos⟩, hxe⟩ :=
          (graphPoints_eq_orthant hG).subset ⟨z, hz, hzq⟩
        exact ⟨x, hx, hxe, foldPoint_eq_self hpos⟩
      have hback : ∀ y : Prod.fst '' S,
          ((fun t : Fin R ↦ y.1.1.1.1 t, y.1.1.1.2) : Total R n l) ∈ (σ β).M ∧
            (foldPoint (k - (i.succ : ℕ)) ((fun t : Fin R ↦ y.1.1.1.1 t, y.1.1.1.2) :
              Total R n l)).toInf = y.1.1.1 := fun y ↦ by
        obtain ⟨x, hx, hxe, hfold⟩ := hmem y
        have e : ((fun t : Fin R ↦ y.1.1.1.1 t, y.1.1.1.2) : Total R n l) = x := by
          rw [← hxe]
          exact Prod.ext (funext fun t ↦ (dif_pos t.2).trans rfl) rfl
        exact ⟨e ▸ hx, by rw [e, hfold, hxe]⟩
      have hpt : Continuous fun y : Prod.fst '' S ↦
          (⟨(fun t : Fin R ↦ y.1.1.1.1 t, y.1.1.1.2), (hback y).1⟩ : (σ β).M) := by
        refine Continuous.subtype_mk ?_ _
        exact (Continuous.prodMk (continuous_pi fun t : Fin R ↦ (continuous_apply (t : ℕ)).comp
          (continuous_fst.comp (continuous_fst.comp continuous_fst)))
            (continuous_snd.comp (continuous_fst.comp continuous_fst))).comp continuous_subtype_val
      refine continuous_vec hsym hG hpt
        ((continuous_snd.comp continuous_fst).comp continuous_subtype_val) fun y ↦ ?_
      rw [(hback y).2]
      simp only [domRestrict_apply, v, dif_pos (hex y)]
      exact Eq.subst (motive := fun a ↦ IsVecAt _ _ a _) (hex y).choose_spec.2
        (hex y).choose_spec.1.1
    have hhc : ContinuousOn hh (Prod.fst '' S) := by
      show ContinuousOn (fun x ↦ ∑ d : Fin (n - (i.succ : ℕ)),
        highPart (i.succ : ℕ) x.2.2.2 d • v x.1 (d.castLE (Nat.sub_le n _))) (Prod.fst '' S)
      refine continuousOn_finsetSum _ fun d _ ↦ ?_
      exact (((continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn).fun_smul
          ((continuous_apply _).comp_continuousOn hv)
    have hsrc : ContinuousOn src (Prod.fst '' S) :=
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk hhc).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn
    have hιc : ContinuousOn (fun x ↦ ι (src x)) (Prod.fst '' S) :=
      hc.comp hsrc (forall_mem_image.2 fun w hw ↦ (hval w hw).1)
    exact ((continuous_fst.comp_continuousOn hιc).sub
      (continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousOn).prodMk
        ((continuous_snd.comp_continuousOn hιc).sub (continuous_fst.comp_continuousOn hhc))
  · obtain ⟨-, he⟩ := hval w hw
    simp only [he]
    exact Prod.ext (add_sub_cancel_left _ _).symm (add_sub_cancel_left _ _).symm
  -- along the link they are smooth
  obtain ⟨hd₀, -⟩ := hval w₀ hw₀
  obtain ⟨U, hU, hw₀U, r, r', Ψ, hΨ, hrep⟩ := hsm _ hd₀
  let P : (Fin r' → ℝ) →L[ℝ] (Fin r' → ℝ) := ContinuousLinearMap.pi fun t : Fin r' ↦
    if (t : ℕ) ∈ stratumCoords k ((i : ℕ) + 1) then 0 else ContinuousLinearMap.proj t
  have hP : ∀ y : Fin r' → ℝ, extendZero r' (P y) =
      (stratumCoords k ((i : ℕ) + 1))ᶜ.indicator (extendZero r' y) := fun y ↦ funext fun t ↦ by
    by_cases ht : t < r'
    · by_cases hts : t ∈ stratumCoords k ((i : ℕ) + 1) <;> simp [extendZero, ht, P, hts]
    · simp [extendZero, ht, Set.indicator_apply]
  refine ⟨U, hU, hw₀U, r, r', fun q e ↦ (fun _ ↦ (0 : Fin r' → ℝ)) q + P (Ψ q e),
    hΨ.const_add_comp continuousOn_const P, fun w hw hwU h0 ↦ ?_⟩
  obtain ⟨hd, he⟩ := hval w hw
  have hh0 : hh w.1 = 0 := by
    show frameComb (i.succ : ℕ) (v w.1.1) (highPart (i.succ : ℕ) w.1.2.2.2) = 0
    rw [h0]
    exact map_zero _
  obtain ⟨e, u, heu, hιeq⟩ := hrep _ hd hwU hh0
  refine ⟨e, u, congrArg Prod.fst heu, congrArg Prod.snd heu, ?_⟩
  obtain ⟨hind₁, hind₂, -, -⟩ := hproj _ hd
  have hfd : fderiv ℝ (fun e ↦ (0 : Fin r' → ℝ) + P (Ψ w.1.1.1 e)) e =
      P.comp (fderiv ℝ (Ψ w.1.1.1) e) := by
    rw [fderiv_const_add]
    exact (P.hasFDerivAt.comp e ((hΨ.1 _ hwU).differentiable (by simp) e).hasFDerivAt).fderiv
  have h1 : extendZero r' (Ψ w.1.1.1 e) = w.1.1.1.1 + w.2.1 :=
    (congrArg Prod.fst hιeq).symm.trans (congrArg Prod.fst he)
  have h2 : extendZero r' (fderiv ℝ (Ψ w.1.1.1) e u) = (hh w.1).1 + w.2.2 :=
    (congrArg Prod.snd hιeq).symm.trans (congrArg Prod.snd he)
  rw [he] at hind₁ hind₂
  refine Prod.ext ?_ ?_
  · show w.2.1 = extendZero r' (0 + P (Ψ w.1.1.1 e))
    rw [zero_add, hP, h1, Set.indicator_compl, hind₁]
    exact (add_sub_cancel_left _ _).symm
  · show w.2.2 = extendZero r' (fderiv ℝ (fun e ↦ 0 + P (Ψ w.1.1.1 e)) e u)
    rw [hfd, ContinuousLinearMap.comp_apply, hP, h2, Set.indicator_compl, hind₂]
    exact (add_sub_cancel_left _ _).symm

end CobordismSingularities.Structured.Excision
