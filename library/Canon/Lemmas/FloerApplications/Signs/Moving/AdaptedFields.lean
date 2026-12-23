/-
Fields that change a representative of a disc to frames for a moving complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.MovingFrame
import Canon.Lemmas.FloerApplications.Signs.Moving.StructureFill

/-!
# Adapted fields

Diffeomorphisms `Φ a` carry two tori to others, whose frames fit to frames of the first two.  A
framed representative of a class of discs, carried by `Φ a`, is changed to one whose frame is
complex linear and has the frames of the image tori on the edges and at the ends.  The field of the
change depends continuously on `a`, and near the first parameter it is invertible.

## Main definitions

* `FarFloer.Signs.AreMovingFrames`: frames of the image tori that fit.
* `FarFloer.Signs.IsAdaptedField`: the fields of the change.

## Main results

* `FarFloer.Signs.AreMovingFrames.exists_fields`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {Y : ℝ → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace (Fin d → ℂ) (Y a)]
  [∀ a, IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Y a)] {Tα' Tβ' : ∀ a, Set (Y a)}

/-- The frames `F' a` along the images of two subsets under the diffeomorphisms `Φ a` move with them
by the matrices `A a` and `B a`; the angles are continuous in `a`, and those of `F` for `a = t₀`. -/
structure AreMovingFrames
    (Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a) (F : FramedTori (d := d) Tα Tβ)
    (F' : ∀ a, FramedTori (d := d) (Tα' a) (Tβ' a)) (A B : ℝ → X → Matrix (Fin d) (Fin d) ℝ)
    (t₀ : ℝ) : Prop where
  image_α : ∀ a, Φ a '' Tα = Tα' a
  image_β : ∀ a, Φ a '' Tβ = Tβ' a
  extendsLocally : F.ExtendsLocally
  extendsLocally' : ∀ a, (F' a).ExtendsLocally
  frameα : IsMovingFrame Φ Tα F.frameα (fun a => (F' a).frameα) A t₀
  frameβ : IsMovingFrame Φ Tβ F.frameβ (fun a => (F' a).frameβ) B t₀
  continuous_angle : ∀ q ∈ Tα ∩ Tβ, Continuous fun a => (F' a).angle (Φ a q)
  angle_eq : ∀ q ∈ Tα ∩ Tβ, (F' t₀).angle (Φ t₀ q) = F.angle q

variable {Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a} {F : FramedTori (d := d) Tα Tβ}
  {F' : ∀ a, FramedTori (d := d) (Tα' a) (Tβ' a)} {A B : ℝ → X → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {r : StripRep d X} {k : ℤ} {R : ℝ}
  {φ : WhitneyClass Tα Tβ x y}

/-- The frames of the edges, read in the frame of a framed representative. -/
theorem AreMovingFrames.edgeFrame_apply (hM : AreMovingFrames Φ F F' A B t₀) (hr : r.IsOver φ)
    (hrF : IsFramedRep F r x y k R) {a : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : Intertwines (Φ a) J (complexPath d (Y a))) (t : ℝ) (w : Fin d → ℂ) :
    edgeFrame (pushRep (Φ a) r) (F' a).frameβ 0 (0, t) w =
        realChange (B a (r.map (0, t))) (lead r J (0, t)) w ∧
      edgeFrame (pushRep (Φ a) r) (F' a).frameα 1 (0, t) w =
        realChange (A a (r.map (1, t))) (lead r J (1, t)) w := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hρ := isOver_pushRep (hM.image_α a) (hM.image_β a) rfl rfl hr
  have hmem := map_edge_mem hr
  have hmem' := map_edge_mem hρ
  have hκ := frameStructure_pushRep hJ r
  exact ⟨hM.frameβ.edge_apply (hr.2.1 (0, t) ⟨h0, mem_univ _⟩).2 (hmem t).2 (hrF.edge_zero t) a
      (hκ ▸ (edgeFrame_spec hρ (F' a).bijective_β h0 (fun t => (hmem' t).2) (0, t)).2) w,
    hM.frameα.edge_apply (hr.2.1 (1, t) ⟨h1, mem_univ _⟩).2 (hmem t).1 (hrF.edge_one t) a
      (hκ ▸ (edgeFrame_spec hρ (F' a).bijective_α h1 (fun t => (hmem' t).1) (0, t)).2) w⟩

section Edges

variable (hM : AreMovingFrames Φ F F' A B t₀) (hr : r.IsOver φ) (hrF : IsFramedRep F r x y k R)
  (hK : ∀ a, Intertwines (Φ a) (K a) (complexPath d (Y a)))
include hM hr hrF hK

/-- For `a = t₀` the frames of the edges are those of the representative. -/
theorem AreMovingFrames.edgeFrame_eq_one (hK₀ : K t₀ = complexPath d X) (t : ℝ) :
    edgeFrame (pushRep (Φ t₀) r) (F' t₀).frameβ 0 (0, t) = 1 ∧
      edgeFrame (pushRep (Φ t₀) r) (F' t₀).frameα 1 (0, t) = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hedge := hM.edgeFrame_apply hr hrF (hK t₀) t
  obtain ⟨hα, hβ⟩ := map_edge_mem hr t
  refine ⟨ContinuousLinearMap.ext fun w => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · rw [(hedge w).1, hK₀, lead_complexPath_eq (hr.2.1 _ ⟨h0, mem_univ _⟩).2
      (hrF.map_smul_I (0, t) ⟨h0, mem_univ _⟩), hM.frameβ.eq_one _ hβ]
    exact realChange_one w
  · rw [(hedge w).2, hK₀, lead_complexPath_eq (hr.2.1 _ ⟨h1, mem_univ _⟩).2
      (hrF.map_smul_I (1, t) ⟨h1, mem_univ _⟩), hM.frameα.eq_one _ hα]
    exact realChange_one w

/-- The frames of the edges are continuous in `a` and the time. -/
theorem AreMovingFrames.continuous_edgeFrame
    (hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => lead r (K q.1) q.2) (univ ×ˢ strip)) :
    (Continuous fun q : ℝ × ℝ => edgeFrame (pushRep (Φ q.1) r) (F' q.1).frameβ 0 (0, q.2)) ∧
      Continuous fun q : ℝ × ℝ => edgeFrame (pushRep (Φ q.1) r) (F' q.1).frameα 1 (0, q.2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hedge := fun a => hM.edgeFrame_apply hr hrF (hK a)
  have hm := fun t => map_edge_mem hr t
  have key : ∀ {c : ℝ} {T : Set X} {M : ℝ → X → Matrix (Fin d) (Fin d) ℝ}, c ∈ Icc (0 : ℝ) 1 →
      (∀ t, r.map (c, t) ∈ T) → ContinuousOn (fun p : ℝ × X => M p.1 p.2) (univ ×ˢ T) →
      ∀ w, Continuous fun q : ℝ × ℝ =>
        realChange (M q.1 (r.map (c, q.2))) (lead r (K q.1) (c, q.2)) w := fun {c T M} hc hT hM w =>
    continuousOn_univ.1 (ContinuousOn.realChange
      (hM.comp_continuous (f := fun q : ℝ × ℝ => (q.1, r.map (c, q.2)))
        (continuous_fst.prodMk ((continuousOn_map hr).comp_continuous
          (f := fun q : ℝ × ℝ => (c, q.2)) (by fun_prop) fun q => ⟨hc, mem_univ _⟩))
        fun q => ⟨mem_univ _, hT q.2⟩).continuousOn
      (hcont.comp_continuous (f := fun q : ℝ × ℝ => (q.1, (c, q.2))) (by fun_prop)
        fun q => ⟨mem_univ _, hc, mem_univ _⟩).continuousOn w)
  exact ⟨continuous_clm_apply.2 fun w => by
      simpa only [(hedge _ _ _).1] using key h0 (fun t => (hm t).2) hM.frameβ.continuousOn w,
    continuous_clm_apply.2 fun w => by
      simpa only [(hedge _ _ _).2] using key h1 (fun t => (hm t).1) hM.frameα.continuousOn w⟩

end Edges

variable [∀ a, IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Y a)]

/-- The field `N` changes the frame of the framed representative `r`, carried by `Ψ`, to a complex
linear one, with the frames `F'` on the edges and at the ends. -/
structure IsAdaptedField {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {Sα Sβ : Set Z}
    (Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Z) (F : FramedTori (d := d) Tα Tβ)
    (F' : FramedTori (d := d) Sα Sβ) (r : StripRep d X) (x y : X) (k : ℤ) (R : ℝ)
    (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ N strip
  map_mulI : ∀ p ∈ strip, frameStructure (pushRep Ψ r) p * N p = N p * Gauge.mulI d
  edge : ∀ t, N (0, t) = edgeFrame (pushRep Ψ r) F'.frameβ 0 (0, t) ∧
    N (1, t) = edgeFrame (pushRep Ψ r) F'.frameα 1 (0, t)
  late : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
    (t ≤ -R → N (s, t) = endField (pushRep Ψ r) F'.frameβ (-R) (F.angle x) (F'.angle (Ψ x)) s) ∧
    (R ≤ t → N (s, t) = endField (pushRep Ψ r) F'.frameβ R (shiftEnd k (F.angle y))
      (shiftEnd k (F'.angle (Ψ y))) s)

/-- **Fields that change a framed representative** to frames that are complex linear for the
structures `K a`, with the frames `F' a` on the edges and at the ends. -/
theorem AreMovingFrames.exists_fields (hM : AreMovingFrames Φ F F' A B t₀) (hr : r.IsOver φ)
    (hrF : IsFramedRep F r x y k R) (hK : ∀ a, Intertwines (Φ a) (K a) (complexPath d (Y a)))
    (hK₀ : K t₀ = complexPath d X)
    (hKc : ∀ z : X, ContinuousOn (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) z b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target))) :
    ∃ N : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => N q.1 q.2) (univ ×ˢ strip) ∧
      (∀ a, IsAdaptedField (Φ a) F (F' a) r x y k R (N a)) ∧ (∀ p ∈ strip, N t₀ p = 1) ∧
      ∀ᶠ a in 𝓝 t₀, ∀ p ∈ strip, IsUnit (N a p) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  have hρ : ∀ a, (pushRep (Φ a) r).IsOver (classImage (hM.image_α a) (hM.image_β a) rfl rfl φ) :=
    fun a => isOver_pushRep (hM.image_α a) (hM.image_β a) rfl rfl hr
  have hκ : ∀ a, frameStructure (pushRep (Φ a) r) = lead r (K a) := fun a =>
    frameStructure_pushRep (hK a) r
  have hxy' := fun a => mem_inter_of_isOver (hρ a)
  have hmem' := fun a => map_edge_mem (hρ a)
  have hlate := fun a => hrF.frame_pushRep (Φ a)
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => lead r (K q.1) q.2) (univ ×ˢ strip) :=
    continuousOn_lead_family (r := fun _ => r) (g := fun _ : ℝ => (0 : ℝ)) (K := univ)
      continuousOn_const (fun _ _ => h0) (fun _ _ => hr) (isContinuousFamily_const hr) hKc
  obtain ⟨huc, hvc⟩ := hM.continuous_edgeFrame hr hrF hK hcont
  have hum : ∀ t, Continuous fun a => edgeFrame (pushRep (Φ a) r) (F' a).frameβ 0 (0, t) :=
    fun t => huc.comp (f := fun a : ℝ => (a, t)) (by fun_prop)
  have hone := hM.edgeFrame_eq_one hr hrF hK hK₀
  -- the two ends
  have hinv := fun a t s (hs : s ∈ Icc (0 : ℝ) 1) => (hρ a).2.1 (s, t) ⟨hs, mem_univ _⟩
  have hL := fun a => endField_spec (hinv a (-R)) (θ' := (F' a).angle (Φ a x))
    (fun s hs => ((hlate a s hs (-R)).1 le_rfl).1) (fun s hs => ((hlate a s hs (-R)).1 le_rfl).2)
    ((F' a).rotation _ (hxy' a).1)
  have hRt := fun a => endField_spec (hinv a R) (θ' := shiftEnd k ((F' a).angle (Φ a y)))
    (fun s hs => ((hlate a s hs R).2 le_rfl).1) (fun s hs => ((hlate a s hs R).2 le_rfl).2)
    (fun v => by rw [endRotation_shiftEnd_one]; exact (F' a).rotation _ (hxy' a).2 v)
  have hneg := fun a s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : t ≤ -R) =>
    frameStructure_eq_of_frame_eq (hinv a _ s hs).2 (hinv a _ s hs).1
      (((hlate a s hs t).1 ht).1.trans ((hlate a s hs (-R)).1 le_rfl).1.symm)
      (((hlate a s hs t).1 ht).2.trans ((hlate a s hs (-R)).1 le_rfl).2.symm)
  have hpos := fun a s (hs : s ∈ Icc (0 : ℝ) 1) t (ht : R ≤ t) =>
    frameStructure_eq_of_frame_eq (hinv a _ s hs).2 (hinv a _ s hs).1
      (((hlate a s hs t).2 ht).1.trans ((hlate a s hs R).2 le_rfl).1.symm)
      (((hlate a s hs t).2 ht).2.trans ((hlate a s hs R).2 le_rfl).2.symm)
  refine (exists_structureFill (a₀ := t₀) (κ := fun a => lead r (K a))
    (u := fun a t => edgeFrame (pushRep (Φ a) r) (F' a).frameβ 0 (0, t))
    (v := fun a t => edgeFrame (pushRep (Φ a) r) (F' a).frameα 1 (0, t))
    (m := fun a => endField (pushRep (Φ a) r) (F' a).frameβ (-R) (F.angle x)
      ((F' a).angle (Φ a x)))
    (n := fun a => endField (pushRep (Φ a) r) (F' a).frameβ R (shiftEnd k (F.angle y))
      (shiftEnd k ((F' a).angle (Φ a y)))) (zero_lt_one.trans_le hrF.one_le) hcont ?_ ?_ ?_ ?_ huc
      ?_ ?_ (fun t => (hone t).1) ?_ hvc ?_ ?_ (fun t => (hone t).2) ?_ ?_
      (fun a => contDiff_endField _ _ _ _) ?_ ?_ ?_
      (fun a => contDiff_endField _ _ _ _) ?_ ?_).imp fun N h => ⟨h.1, fun a => ⟨h.2.1 a,
        fun p hp => hκ a ▸ h.2.2.1 a p hp, h.2.2.2.2.1 a, h.2.2.2.2.2.1 a⟩, h.2.2.2.1,
        h.2.2.2.2.2.2⟩
  · exact fun a => hκ a ▸ contDiffOn_frameStructure (hρ a)
  · exact fun a p hp => hκ a ▸ frameStructure_mul_self (hρ a) hp
  · exact fun p hp => hK₀ ▸ lead_complexPath_eq (hr.2.1 p hp).2 (hrF.map_smul_I p hp)
  · exact fun a s hs t => hκ a ▸ ⟨fun ht => (hneg a s hs t ht).1, fun ht => (hpos a s hs t ht).1⟩
  · exact fun a => (contDiff_edgeFrame (hM.extendsLocally' a).2 (hρ a) h0 fun t =>
      (hmem' a t).2).comp (contDiff_const.prodMk contDiff_id)
  · exact fun a t => hκ a ▸ (edgeFrame_spec (hρ a) (F' a).bijective_β h0
      (fun t => (hmem' a t).2) (0, t)).2
  · exact fun a t => ⟨fun ht => ((hneg a 0 h0 t ht).2 _).trans (hL a).1.symm,
      fun ht => ((hpos a 0 h0 t ht).2 _).trans (hRt a).1.symm⟩
  · exact fun a => (contDiff_edgeFrame (hM.extendsLocally' a).1 (hρ a) h1 fun t =>
      (hmem' a t).1).comp (contDiff_const.prodMk contDiff_id)
  · exact fun a t => hκ a ▸ (edgeFrame_spec (hρ a) (F' a).bijective_α h1
      (fun t => (hmem' a t).1) (0, t)).2
  · exact fun a t => ⟨fun ht => ((hneg a 1 h1 t ht).2 _).trans (hL a).2.1.symm,
      fun ht => ((hpos a 1 h1 t ht).2 _).trans (hRt a).2.1.symm⟩
  · exact continuous_endField (ρ := fun a => pushRep (Φ a) r) (f := fun a => (F' a).frameβ)
      (θ' := fun a => (F' a).angle (Φ a x)) (hum (-R)) (hM.continuous_angle x hx)
  · exact fun a s hs => hκ a ▸ ((hL a).2.2 s hs).2
  · exact fun s => by rw [hM.angle_eq x hx]; exact endField_eq_one _ s (hone _).1
  · exact continuous_endField (ρ := fun a => pushRep (Φ a) r) (f := fun a => (F' a).frameβ)
      (θ' := fun a => shiftEnd k ((F' a).angle (Φ a y))) (hum R)
      ((continuous_shiftEnd k).comp (hM.continuous_angle y hy))
  · exact fun a s hs => hκ a ▸ ((hRt a).2.2 s hs).2
  · exact fun s => by rw [hM.angle_eq y hy]; exact endField_eq_one _ s (hone _).1

end FarFloer.Signs
