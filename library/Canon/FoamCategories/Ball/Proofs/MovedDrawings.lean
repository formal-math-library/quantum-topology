/-
Drawings moved by dilations, with the comparisons to them.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.Lemmas.FloerLinks.Moved.MovedMap
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MovedModels
import Canon.Lemmas.FoamCategories.Lasagna.PlaneBends

/-!
# Moved drawings

A drawing of a link is carried by a dilation of the plane to a drawing of the same link, with the
chart read back through the dilation.  The two are compared by maps of isotopies through which
every chain map between two drawings passes to the carried chain map.

## Main definitions

* `FloerLinks.LocalMaps.Drawn.moved`: the moved drawing.

## Main results

* `FloerLinks.LocalMaps.exists_comparisons_dilated`: **chain maps pass to dilated drawings.**
* `FloerLinks.LocalMaps.IsAdapted.dilated`: dilations keep adapted pairs.
-/

noncomputable section

open CategoryTheory FoamCat Set

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L L' : Canon.Link} (A : Drawn L) (A' : Drawn L') (Φ Ψ : OrientedAffine)

/-- A drawing moved by an affine map whose inverse ends an isotopy: the chart reads the moved
diagram back. -/
def Drawn.moved (hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x) : Drawn L where
  diagram := Φ.diagram A.diagram
  uncoloured := A.uncoloured
  apart := MovePlacement.crossingsApart_diagram Φ A.apart
  chart := Φ.planeHomeo.symm.trans A.chart
  draws := by
    obtain ⟨⟨ψ', hψ'⟩, hP, comp, u, hu, hnext, hcov, hover⟩ := A.draws
    obtain ⟨ψ, hψ⟩ := hΦ
    have hline : ∀ e s, Φ.map (AffineMap.lineMap (A.diagram.tail e) (A.diagram.head e) s) =
        AffineMap.lineMap (Φ.map (A.diagram.tail e)) (Φ.map (A.diagram.head e)) s :=
      fun e s => Φ.map.toAffineMap.apply_lineMap _ _ _
    refine ⟨⟨PlaneBends.transIsotopy ψ ψ', fun x => ?_⟩, hP, comp, u,
      fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩,
      fun e e' h => hnext e e' (Φ.map.injective h), hcov, fun c s hs s' hs' h => ?_⟩
    · rw [PlaneBends.transIsotopy_one, hψ, hψ']
      rfl
    · rw [(hu e).2.2 s hs]
      show A.chart _ = A.chart (Φ.map.symm (AffineMap.lineMap (Φ.map _) (Φ.map _) s))
      rw [← hline, AffineEquiv.symm_apply_apply]
    · exact hover c s hs s' hs' (Φ.map.injective (by rw [hline, hline]; exact h))

variable {A A' Φ Ψ}

/-- The drawings moved by two maps near a third are compared by the map between the images. -/
theorem isComparison_stepMap (hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x)
    (hΨ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Ψ.symm.map x) {ψ : PlaneIsotopy}
    (hF : IsTracingMap (D := Φ.diagram A.diagram) (D' := Ψ.diagram A.diagram) ψ (Equiv.refl _)
      (Ψ.stepMap Φ N A.diagram))
    (hψ : EqOn (ψ.toFun 1) (Ψ.between Φ).map (markedSupport (Φ.diagram A.diagram))) :
    IsComparison (A.moved Φ hΦ) (A.moved Ψ hΨ)
      (FoamKom.homMk (Ψ.stepMap Φ N A.diagram)) := by
  refine IsComparison.step (A := A.moved Φ hΦ) (B := A.moved Ψ hΨ)
    (fun _ => (A.moved Φ hΦ).chart) hF ((A.moved Φ hΦ).chart.continuous.comp continuous_snd)
    (fun _ _ => (A.moved Φ hΦ).draws) (fun x _ => rfl) fun x hx => ?_
  show A.chart (Φ.map.symm x) = A.chart (Ψ.map.symm (ψ.toFun 1 x))
  rw [hψ hx]
  exact congrArg A.chart (Ψ.map.symm_apply_apply _).symm

/-- A drawing is compared with its image under a map that moves nothing by the map to the
image. -/
theorem isComparison_movedMap (hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x)
    (h : ∀ x, Φ.map x = x) :
    IsComparison A (A.moved Φ hΦ) (FoamKom.homMk (Φ.movedMap N A.diagram)) := by
  refine IsComparison.step (A := A) (B := A.moved Φ hΦ) (fun _ => A.chart)
    (Φ.isTracingMap_movedMap N A.uncoloured h) (A.chart.continuous.comp continuous_snd)
    (fun _ _ => A.draws) (fun x _ => rfl) fun x _ => ?_
  show A.chart x = A.chart (Φ.map.symm x)
  rw [← (Φ.map.eq_symm_apply).2 (h x)]

/-- The classes of the carried maps commute with the classes of the maps between two images. -/
theorem homMk_stepMap_comm {d : ℤ} (f : GradedChainMap N A.diagram A'.diagram d)
    (hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x)
    (hΨ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Ψ.symm.map x) :
    FoamKom.homMk (X := (A.moved Φ hΦ).kom N) (Y := (A'.moved Φ hΦ).kom N) (Φ.chainMap f) ≫
        FoamKom.homMk (X := (A'.moved Φ hΦ).kom N) (Y := (A'.moved Ψ hΨ).kom N)
          (Ψ.stepMap Φ N A'.diagram) =
      FoamKom.homMk (X := (A.moved Φ hΦ).kom N) (Y := (A.moved Ψ hΨ).kom N)
          (Ψ.stepMap Φ N A.diagram) ≫
        FoamKom.homMk (X := (A.moved Ψ hΨ).kom N) (Y := (A'.moved Ψ hΨ).kom N) (Ψ.chainMap f) := by
  exact (FoamKom.homMk_compose _ _).symm.trans ((FoamKom.homMk_eq_iff.2
    (FoamKom.isHomotopic_of_eq (by omega)
      fun i => (Ψ.toFun_stepMap_comp Φ N A.diagram f i).symm)).trans
      (FoamKom.homMk_compose _ _))

/-- The classes of the carried maps commute with the classes of the maps to the images. -/
theorem homMk_movedMap_comm {d : ℤ} (f : GradedChainMap N A.diagram A'.diagram d)
    (hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x) :
    FoamKom.homMk (X := A.kom N) (Y := A'.kom N) f ≫
        FoamKom.homMk (X := A'.kom N) (Y := (A'.moved Φ hΦ).kom N) (Φ.movedMap N A'.diagram) =
      FoamKom.homMk (X := A.kom N) (Y := (A.moved Φ hΦ).kom N) (Φ.movedMap N A.diagram) ≫
        FoamKom.homMk (X := (A.moved Φ hΦ).kom N) (Y := (A'.moved Φ hΦ).kom N) (Φ.chainMap f) := by
  exact (FoamKom.homMk_compose _ _).symm.trans ((FoamKom.homMk_eq_iff.2
    (FoamKom.isHomotopic_of_eq (by omega)
      fun i => (Φ.toFun_movedMap_comp N A.diagram f i).symm)).trans
      (FoamKom.homMk_compose _ _))

variable (A A')

/-- Two moved pairs of drawings are compared by maps through which every carried map passes. -/
def AreCompared (N : ℕ) (Φ Ψ : OrientedAffine)
    (hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x)
    (hΨ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Ψ.symm.map x) : Prop :=
  ∃ (α : (A.moved Φ hΦ).kom N ⟶ (A.moved Ψ hΨ).kom N)
    (β : (A'.moved Φ hΦ).kom N ⟶ (A'.moved Ψ hΨ).kom N),
    IsComparison (A.moved Φ hΦ) (A.moved Ψ hΨ) α ∧
      IsComparison (A'.moved Φ hΦ) (A'.moved Ψ hΨ) β ∧
      ∀ (d : ℤ) (f : GradedChainMap N A.diagram A'.diagram d),
        FoamKom.homMk (X := (A.moved Φ hΦ).kom N) (Y := (A'.moved Φ hΦ).kom N) (Φ.chainMap f) ≫
            β =
          α ≫ FoamKom.homMk (X := (A.moved Ψ hΨ).kom N) (Y := (A'.moved Ψ hΨ).kom N)
            (Ψ.chainMap f)

variable {A A'}

/-- Being compared is transitive. -/
theorem AreCompared.trans {Θ : OrientedAffine}
    {hΦ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Φ.symm.map x}
    {hΨ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Ψ.symm.map x}
    {hΘ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Θ.symm.map x}
    (h : AreCompared A A' N Φ Ψ hΦ hΨ) (h' : AreCompared A A' N Ψ Θ hΨ hΘ) :
    AreCompared A A' N Φ Θ hΦ hΘ := by
  obtain ⟨α, β, hα, hβ, e⟩ := h
  obtain ⟨α', β', hα', hβ', e'⟩ := h'
  refine ⟨α ≫ α', β ≫ β', hα.trans hα', hβ.trans hβ', fun d f => ?_⟩
  rw [← Category.assoc, e d f, Category.assoc, e' d f, Category.assoc]

variable (A A')

/-- **Chain maps pass to dilated drawings.**  A dilation onto another round disc gives drawings
compared with the given ones by maps through which every chain map passes to the carried one. -/
theorem exists_comparisons_dilated (o o' : ℝ × ℝ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    ∃ (hΦ : ∃ ψ : PlaneIsotopy,
        ∀ x, ψ.toFun 1 x = (MovePlacement.dilation o o' hρ hρ').symm.map x)
      (α : A.kom N ⟶ (A.moved _ hΦ).kom N) (β : A'.kom N ⟶ (A'.moved _ hΦ).kom N),
      IsComparison A (A.moved _ hΦ) α ∧ IsComparison A' (A'.moved _ hΦ) β ∧
      ∀ (d : ℤ) (f : GradedChainMap N A.diagram A'.diagram d),
        FoamKom.homMk (X := A.kom N) (Y := A'.kom N) f ≫ β =
          α ≫ FoamKom.homMk (X := (A.moved _ hΦ).kom N) (Y := (A'.moved _ hΦ).kom N)
            ((MovePlacement.dilation o o' hρ hρ').chainMap f) := by
  set κ : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hκ
  have hκc : Continuous κ := continuous_subtype_val.comp continuous_projIcc
  have hκm : ∀ t, κ t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  set cen : ℝ → ℝ × ℝ := fun t => o + κ t • (o' - o) with hcen
  set rad : ℝ → ℝ := fun t => ρ + κ t * (ρ' - ρ) with hrad
  have hradpos : ∀ t, 0 < rad t := fun t => by
    obtain ⟨h0, h1⟩ := hκm t
    simp only [hrad]
    rcases le_total ρ ρ' with h | h <;> nlinarith
  set Φ : ℝ → OrientedAffine := fun t =>
    MovePlacement.dilation o (cen t) hρ (hradpos t) with hΦdef
  have happly : ∀ t x, (Φ t).map x = cen t + (rad t / ρ) • (x - o) := fun t x =>
    MovePlacement.dilation_apply hρ (hradpos t) x
  have hsymm : ∀ t x, (Φ t).symm.map x = o + (ρ / rad t) • (x - cen t) := fun t x => by
    apply (Φ t).map.injective
    show (Φ t).map ((Φ t).map.symm x) = _
    rw [AffineEquiv.apply_symm_apply, happly, add_sub_cancel_left, smul_smul,
      div_mul_div_cancel₀ hρ.ne', div_self (hradpos t).ne', one_smul, add_sub_cancel]
  have hκ0 : κ 0 = 0 := by simp [hκ]
  have hκ1 : κ 1 = 1 := by simp [hκ]
  have hiso : ∀ t, ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = (Φ t).symm.map x := fun t => by
    refine ⟨⟨fun u => (Φ (u * κ t)).symm.planeHomeo, ?_, fun x => ?_⟩, fun x => ?_⟩
    · show Continuous fun p : ℝ × (ℝ × ℝ) => (Φ (p.1 * κ t)).symm.map p.2
      simp only [hsymm, hcen, hrad]
      have hne : ∀ p : ℝ × (ℝ × ℝ), ρ + κ (p.1 * κ t) * (ρ' - ρ) ≠ 0 := fun p =>
        (hradpos (p.1 * κ t)).ne'
      fun_prop (disch := exact hne)
    · show (Φ (0 * κ t)).symm.map x = x
      rw [hsymm, zero_mul]
      simp only [hcen, hrad, hκ0]
      simp [hρ.ne']
    · show (Φ (1 * κ t)).symm.map x = _
      have hκκ : κ (κ t) = κ t := by
        simp only [hκ]
        rw [projIcc_of_mem zero_le_one (hκm t)]
      rw [hsymm, hsymm, one_mul]
      simp only [hcen, hrad, hκκ]
  have hcont : ∀ p, Continuous fun t => (Φ t).map p := fun p => by
    simp only [happly, hcen, hrad]
    fun_prop
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in nhdsWithin t (Icc 0 1),
      AreCompared A A' N (Φ t) (Φ s) (hiso t) (hiso s) ∧
        AreCompared A A' N (Φ s) (Φ t) (hiso s) (hiso t) := by
    intro t _
    obtain ⟨η, hη, hA⟩ := OrientedAffine.exists_isTracingMap_stepMap N A.uncoloured (Φ t)
    obtain ⟨η', hη', hA'⟩ := OrientedAffine.exists_isTracingMap_stepMap N A'.uncoloured (Φ t)
    have hnear : ∀ (p : ℝ × ℝ) (ε : ℝ), 0 < ε →
        ∀ᶠ s in nhdsWithin t (Icc 0 1), ‖(Φ s).map p - (Φ t).map p‖ < ε := fun p ε hε =>
      nhdsWithin_le_nhds (Metric.continuousAt_iff'.1 (hcont p).continuousAt ε hε |>.mono
        fun s hs => by rwa [dist_eq_norm] at hs)
    have hfin : ∀ (D : GlFoam.DrawnDiagram) (ε : ℝ), 0 < ε →
        ∀ᶠ s in nhdsWithin t (Icc 0 1), ∀ e : Fin D.numEdges,
          ‖(Φ s).map (D.tail e) - (Φ t).map (D.tail e)‖ < ε ∧
            ‖(Φ s).map (D.head e) - (Φ t).map (D.head e)‖ < ε := fun D ε hε =>
      Filter.eventually_all.2 fun e => (hnear _ ε hε).and (hnear _ ε hε)
    filter_upwards [hfin A.diagram η hη, hfin A'.diagram η' hη'] with s hs hs'
    have hrest : ∀ (D : GlFoam.DrawnDiagram) (ε : ℝ), 0 < ε → ∀ e : Fin D.numEdges,
        ‖(Φ t).map (D.tail e) - (Φ t).map (D.tail e)‖ < ε ∧
          ‖(Φ t).map (D.head e) - (Φ t).map (D.head e)‖ < ε := fun D ε hε e => by simp [hε]
    obtain ⟨ψ₁, h₁, k₁⟩ := hA (Φ s) (Φ t) hs (hrest _ η hη)
    obtain ⟨ψ₂, h₂, k₂⟩ := hA' (Φ s) (Φ t) hs' (hrest _ η' hη')
    obtain ⟨ψ₃, h₃, k₃⟩ := hA (Φ t) (Φ s) (hrest _ η hη) hs
    obtain ⟨ψ₄, h₄, k₄⟩ := hA' (Φ t) (Φ s) (hrest _ η' hη') hs'
    exact ⟨⟨_, _, isComparison_stepMap (hiso t) (hiso s) h₁ k₁,
        isComparison_stepMap (hiso t) (hiso s) h₂ k₂,
        fun d f => homMk_stepMap_comm f (hiso t) (hiso s)⟩,
      ⟨_, _, isComparison_stepMap (hiso s) (hiso t) h₃ k₃,
        isComparison_stepMap (hiso s) (hiso t) h₄ k₄,
        fun d f => homMk_stepMap_comm f (hiso s) (hiso t)⟩⟩
  obtain ⟨α, β, hα, hβ, e⟩ := isPreconnected_Icc.induction₂'
    (fun s t => AreCompared A A' N (Φ s) (Φ t) (hiso s) (hiso t)) hstep
    (fun _ _ _ _ _ _ h h' => h.trans h') (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  have h0 : ∀ x, (Φ 0).map x = x := fun x => by
    rw [happly]
    simp only [hcen, hrad, hκ0]
    simp [hρ.ne']
  have hend : Φ 1 = MovePlacement.dilation o o' hρ hρ' := by
    have hc : cen 1 = o' := by simp [hcen, hκ1]
    have hr : rad 1 = ρ' := by simp [hrad, hκ1]
    simp only [hΦdef]
    congr 1
  have key : ∀ Θ (hΘ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = Θ.symm.map x), Φ 1 = Θ →
      AreCompared A A' N (Φ 0) Θ (hiso 0) hΘ := by
    rintro _ hΘ rfl
    exact ⟨α, β, hα, hβ, e⟩
  have hΦ1 : ∃ ψ : PlaneIsotopy,
      ∀ x, ψ.toFun 1 x = (MovePlacement.dilation o o' hρ hρ').symm.map x := hend ▸ hiso 1
  obtain ⟨α, β, hα, hβ, e⟩ := key _ hΦ1 hend
  refine ⟨hΦ1, _, _, (isComparison_movedMap (A := A) (hiso 0) h0).trans hα,
    (isComparison_movedMap (A := A') (hiso 0) h0).trans hβ, fun d f => ?_⟩
  rw [← Category.assoc, homMk_movedMap_comm f (hiso 0), Category.assoc, e d f, Category.assoc]

/-- **Dilations keep adapted pairs.** -/
theorem IsAdapted.dilated {ι κ : Type} {c : ℝ × ℝ} {r : ℝ}
    {p p' : ι → EuclideanSpace ℝ (Fin 3)} {q q' : κ → Set (EuclideanSpace ℝ (Fin 3))}
    {o o' : ℝ × ℝ} {ρ ρ' : ℝ} {m : ℕ} (h : IsAdapted c r p p' q q' A A' o ρ m) (hρ' : 0 < ρ')
    (hΦ : ∃ ψ : PlaneIsotopy,
      ∀ x, ψ.toFun 1 x = (MovePlacement.dilation o o' h.radius_pos hρ').symm.map x) :
    IsAdapted c r p p' q q' (A.moved _ hΦ) (A'.moved _ hΦ) o' ρ' m := by
  set Θ := MovePlacement.dilation o o' h.radius_pos hρ'
  have himage : Θ.map '' Canon.roundDisc o ρ = Canon.roundDisc o' ρ' :=
    MovePlacement.image_dilation h.radius_pos hρ'
  have hchart : ∀ {L₁ : Canon.Link} (X : Drawn L₁),
      (Θ.planeHomeo.symm.trans X.chart) '' Canon.roundDisc o' ρ' =
      X.chart '' Canon.roundDisc o ρ := fun X => by
    rw [← himage, image_image]
    exact image_congr fun x _ => congrArg X.chart (Θ.planeHomeo.symm_apply_apply x)
  have hcomp : ∀ x, (A'.moved Θ hΦ).chart ((A.moved Θ hΦ).chart.symm x) =
      A'.chart (A.chart.symm x) := fun x =>
    congrArg A'.chart (Θ.planeHomeo.symm_apply_apply _)
  refine ⟨hρ', himage ▸ Θ.agreeOutside_diagram h.agree,
    himage ▸ MovePlacement.touchesRimAtEnds_diagram Θ h.rim,
    himage ▸ MovePlacement.touchesRimAtEnds_diagram Θ h.rim', (hchart A).trans h.chart_disc,
    (hchart A').trans h.chart_disc', fun i => (hcomp _).trans (h.end_eq i), fun i => ?_⟩
  rw [← h.circle_eq i, image_image, image_image (g := A'.chart)]
  exact image_congr fun x _ => hcomp x

end FloerLinks.LocalMaps

end
