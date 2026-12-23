/-
Bicollars of tame hypersurfaces with a chosen side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.SubtypeHalfSpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Flat hypersurfaces with chosen sides

A closed subset of a manifold which in charts is a hyperplane, a given set being the upper side,
is a manifold, has near each compact part a bicollar whose positive half lies in the given set,
and in a compact surface consists of circles in the middle of disjoint annuli.

## Main results

* `FieldTheoryResults.RTDefect.IsSideChart.exists_chart`: the hypersurface is a manifold.
* `FieldTheoryResults.RTDefect.exists_bicollar`: bicollars over compact parts.
* `FieldTheoryResults.RTDefect.exists_annuli`: a compact flat curve with a side is the middle of annuli.
-/

open Set Filter Function Topology

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {m : ℕ} {X : Type*} [TopologicalSpace X] {S F : Set X}

/-- A chart in which the set `S` is the hyperplane of height zero and the set `F` the side of
positive height. -/
def IsSideChart (S F : Set X)
    (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1)))) : Prop :=
  ∀ y ∈ φ.source, (y ∈ S ↔ φ y 0 = 0) ∧ (0 < φ y 0 → y ∈ F) ∧ (φ y 0 < 0 → y ∉ F)

/-- The reflected chart shows the complement as the side of positive height. -/
theorem IsSideChart.neg {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1)))}
    (h : IsSideChart S F φ) :
    IsSideChart S Fᶜ (φ.trans (Homeomorph.neg _).toOpenPartialHomeomorph) := by
  intro y hy
  have hy' : y ∈ φ.source := hy.1
  obtain ⟨hS, hp, hn⟩ := h y hy'
  refine ⟨hS.trans ?_, fun h0 => ?_, fun h0 => ?_⟩
  · simp
  · exact hn (by simpa using h0)
  · exact fun hc => hc (hp (by simpa using h0))

/-- The points of the hypersurface in a side chart are read by the other coordinates. -/
theorem IsSideChart.exists_chart {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1)))}
    (h : IsSideChart S F φ) {x : S} (hx : (x : X) ∈ φ.source) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin m)), x ∈ e.source := by
  classical
  let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun v =>
    WithLp.toLp 2 (Fin.cons 0 fun i => v i)
  have hι : Continuous ι :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_const.finCons (PiLp.continuous_ofLp 2 _))
  let f : S → EuclideanSpace ℝ (Fin m) := fun y => WithLp.toLp 2 fun i => φ y i.succ
  let g : EuclideanSpace ℝ (Fin m) → S := fun v =>
    if hv : φ.symm (ι v) ∈ S then ⟨φ.symm (ι v), hv⟩ else x
  have hιf : ∀ y : S, (y : X) ∈ φ.source → ι (f y) = φ y := fun y hy => by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ι] using ((h y hy).1.1 y.2).symm
    · simp [ι, f]
  have hg : ∀ v, ι v ∈ φ.target → (g v : X) = φ.symm (ι v) := fun v hv => by
    have : φ.symm (ι v) ∈ S :=
      (h _ (φ.map_target hv)).1.2 (by rw [φ.right_inv hv]; simp [ι])
    simp [g, this]
  refine ⟨
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' φ.source
      target := ι ⁻¹' φ.target
      map_source' := fun y hy => by
        show ι (f y) ∈ φ.target
        rw [hιf y hy]
        exact φ.map_source hy
      map_target' := fun v hv => by
        show (g v : X) ∈ φ.source
        rw [hg v hv]
        exact φ.map_target hv
      left_inv' := fun y hy => Subtype.ext <| by
        rw [hg _ (by rw [hιf y hy]; exact φ.map_source hy), hιf y hy, φ.left_inv hy]
      right_inv' := fun v hv => by
        ext i
        show φ (g v : X) i.succ = v i
        rw [hg v hv, φ.right_inv hv]
        simp [ι]
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage hι
      continuousOn_toFun := (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun i => (PiLp.continuous_apply 2 _ _).comp_continuousOn
          (φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy))
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
        (φ.continuousOn_symm.comp hι.continuousOn fun _ hv => hv).congr hg }, hx⟩

variable [T2Space X] [SecondCountableTopology X]

/-- The part of the side near the hypersurface makes with it a manifold with that boundary. -/
theorem exists_sideManifold (hX : Canon.manifoldInterior (m + 1) X = univ)
    (h : ∀ x ∈ S, ∃ φ, x ∈ φ.source ∧ IsSideChart (m := m) S F φ) :
    ∃ A : Set X, A ⊆ F \ S ∧ Canon.IsTopologicalManifoldWithBoundary (m + 1) ↥(A ∪ S) ∧
      ∀ z : ↥(A ∪ S), z ∈ Canon.manifoldBoundary (m + 1) ↥(A ∪ S) ↔ (z : X) ∈ S := by
  choose φ hmem hφ using fun x : S => h x x.2
  set O : Set X := ⋃ x : S, (φ x).source
  set A : Set X := (O \ S) ∩ F
  have hside : ∀ x : S, ∀ y ∈ (φ x).source, y ∈ A ∪ S ↔ 0 ≤ φ x y 0 := fun x y hy => by
    obtain ⟨h0, hp, hn⟩ := hφ x y hy
    rcases lt_trichotomy (φ x y 0) 0 with hl | he | hg
    · exact iff_of_false (fun hc => hc.elim (fun hA => hn hl hA.2) fun hS' => hl.ne (h0.1 hS'))
        (not_le.2 hl)
    · exact iff_of_true (Or.inr (h0.2 he)) he.ge
    · exact iff_of_true (Or.inl ⟨⟨mem_iUnion.2 ⟨x, hy⟩, fun hS' => hg.ne' (h0.1 hS')⟩, hp hg⟩) hg.le
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro y ⟨⟨hyO, hyS⟩, hyF⟩
    obtain ⟨x, hy⟩ := mem_iUnion.1 hyO
    obtain ⟨h0, hp, hn⟩ := hφ x y hy
    have hpos : 0 < φ x y 0 :=
      lt_of_le_of_ne (le_of_not_gt fun hl => hn hl hyF) fun he => hyS (h0.2 he.symm)
    refine mem_of_superset (((φ x).isOpen_inter_preimage
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) 0))).mem_nhds
        (show y ∈ (φ x).source ∩ φ x ⁻¹' {z | (0 : ℝ) < z 0} from ⟨hy, hpos⟩)) ?_
    rintro z ⟨hz, hzp⟩
    obtain ⟨h0z, hpz, -⟩ := hφ x z hz
    exact ⟨⟨mem_iUnion.2 ⟨x, hz⟩, fun hS' => (ne_of_gt hzp) (h0z.1 hS')⟩, hpz hzp⟩
  have hedge : ∀ z : ↥(A ∪ S), (z : X) ∈ S → ∃ e : OpenPartialHomeomorph ↥(A ∪ S)
      (EuclideanHalfSpace (m + 1)), z ∈ e.source ∧ (e z).val 0 = 0 := fun z hz => by
    obtain ⟨e, he, hev⟩ :=
      Canon.exists_subtype_halfSpace_chart (φ ⟨z, hz⟩) (hside ⟨z, hz⟩) (hmem ⟨z, hz⟩)
    exact ⟨e, he, by rw [hev]; exact ((hφ ⟨z, hz⟩ z (hmem ⟨z, hz⟩)).1).1 hz⟩
  have hin : ∀ z : ↥(A ∪ S), (z : X) ∉ S →
      z ∈ Canon.manifoldInterior (m + 1) ↥(A ∪ S) := by
    intro z hz
    obtain ⟨d, hd⟩ := (hX ▸ mem_univ (z : X) : (z : X) ∈ Canon.manifoldInterior (m + 1) X)
    set v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 - d z 0)
    set ψ := ((d.restrOpen A hA).trans (Homeomorph.addRight v).toOpenPartialHomeomorph).trans
      (OpenPartialHomeomorph.ofSet {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0}
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) 0)))
    obtain ⟨e, he, hev⟩ := Canon.exists_subtype_halfSpace_chart ψ (S := A ∪ S) (fun y hy => by
      simp only [ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.ofSet_source] at hy
      exact iff_of_true (Or.inl hy.1.1.2) (le_of_lt hy.2))
      (show (z : X) ∈ ψ.source by simp [ψ, v, hd, z.2.resolve_right hz])
    rw [Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff e he]
    refine Canon.mem_manifoldInterior_of_pos ?_
    rw [hev]
    simp [ψ, v]
  have hB : Canon.IsTopologicalManifoldWithBoundary (m + 1) ↥(A ∪ S) := by
    refine ⟨inferInstance, inferInstance, fun z => ?_⟩
    by_cases hz : (z : X) ∈ S
    · exact (hedge z hz).imp fun e he => he.1
    · exact Canon.exists_halfSpace_chart_of_mem_manifoldInterior (hin z hz)
  exact ⟨A, fun y hy => ⟨hy.2, hy.1.2⟩, hB, fun z => ⟨fun hb => by_contra fun hz => hb (hin z hz),
    fun hz => hB.mem_manifoldBoundary_iff.2 (hedge z hz)⟩⟩

/-- A flat curve with a side has arcs at its points. -/
theorem hasArcs_of_isSideChart {S F : Set X} (hX : Canon.manifoldInterior 2 X = univ)
    (h : ∀ x ∈ S, ∃ φ, x ∈ φ.source ∧ IsSideChart (m := 1) S F φ) : Canon.HasArcs S := by
  obtain ⟨A, -, hB, hbd⟩ := exists_sideManifold hX h
  exact hB.hasArcs_manifoldBoundary.of_homeomorph
    { toFun := fun z => ⟨z.1.1, (hbd z.1).1 z.2⟩
      invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, (hbd _).2 x.2⟩
      left_inv := fun z => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- **A collar in the side**: a closed hypersurface with side charts has, over a neighbourhood of
a compact part, a collar which meets it only at its foot and otherwise lies in the side. -/
theorem exists_sideCollar (hX : Canon.manifoldInterior (m + 1) X = univ) {C : Set X}
    (hC : IsCompact C) (hCS : C ⊆ S) (h : ∀ x ∈ S, ∃ φ, x ∈ φ.source ∧ IsSideChart (m := m) S F φ) :
    ∃ (U : Set S) (c : U × Ico (0 : ℝ) 1 → X), IsOpen U ∧ (∀ x : S, (x : X) ∈ C → x ∈ U) ∧
      Continuous c ∧ Injective c ∧ (∀ x : U, c (x, ⟨0, by simp⟩) = x.1) ∧
      ∀ q, (c q ∈ S → (q.2 : ℝ) = 0) ∧ (0 < (q.2 : ℝ) → c q ∈ F) := by
  obtain ⟨A, hAF, hB, hbd⟩ := exists_sideManifold hX h
  have hC' : IsCompact (Subtype.val ⁻¹' C : Set ↥(A ∪ S)) :=
    IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset
        (by rw [Subtype.range_coe]; exact hCS.trans subset_union_right)])
  obtain ⟨U₀, c, hU₀, hCU, hc, hc₀, hcb, -⟩ := hB.exists_collar hC'
  let ι₀ : S → Canon.manifoldBoundary (m + 1) ↥(A ∪ S) := fun x =>
    ⟨⟨x.1, Or.inr x.2⟩, (hbd _).2 x.2⟩
  have hι₀ : Continuous ι₀ := by fun_prop
  let ι : ι₀ ⁻¹' U₀ → U₀ := fun x => ⟨ι₀ x.1, x.2⟩
  have hι : Continuous ι := by fun_prop
  have hιi : Injective ι := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun z : U₀ => (z.1.1 : X)) hxy))
  refine ⟨ι₀ ⁻¹' U₀, fun q => (c (ι q.1, q.2) : X), hU₀.preimage hι₀,
    fun x hx => hCU (ι₀ x) hx, continuous_subtype_val.comp
      (hc.continuous.comp (by fun_prop)), fun p q hpq => ?_, fun x => ?_, fun q => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (Subtype.ext hpq))
    exact Prod.ext (hιi h1) h2
  · show (c (ι x, ⟨0, _⟩) : X) = x.1
    rw [hc₀]
  · have hfoot : (c (ι q.1, q.2) : X) ∈ S → (q.2 : ℝ) = 0 := fun hq =>
      hcb _ ((hbd _).2 hq)
    exact ⟨hfoot, fun hq =>
      (hAF ((c (ι q.1, q.2)).2.resolve_right fun h' => hq.ne' (hfoot h'))).1⟩

/-- **Bicollars over compact parts**: over a neighbourhood of a compact part, a closed
hypersurface with side charts is the middle of an open band whose positive half lies in the side
and whose negative half lies off it. -/
theorem exists_bicollar (hX : Canon.manifoldInterior (m + 1) X = univ) {C : Set X}
    (hC : IsCompact C) (hCS : C ⊆ S)
    (h : ∀ x ∈ S, ∃ φ, x ∈ φ.source ∧ IsSideChart (m := m) S F φ) :
    ∃ (U : Set S) (c : U × ℝ → X), IsOpen U ∧ (∀ x : S, (x : X) ∈ C → x ∈ U) ∧
      IsOpenEmbedding c ∧ (∀ x : U, c (x, 0) = x.1) ∧
      ∀ x r, (0 < r → c (x, r) ∈ F \ S) ∧ (r < 0 → c (x, r) ∈ Fᶜ \ S) := by
  obtain ⟨U₁, a, hU₁, hCU₁, ha, hai, ha₀, haS⟩ := exists_sideCollar hX hC hCS h
  obtain ⟨U₂, b, hU₂, hCU₂, hb, hbi, hb₀, hbS⟩ := exists_sideCollar (F := Fᶜ) hX hC hCS
    fun x hx => (h x hx).elim fun φ hφ =>
      ⟨_, (show x ∈ (φ.trans (Homeomorph.neg _).toOpenPartialHomeomorph).source from
        ⟨hφ.1, mem_univ _⟩), hφ.2.neg⟩
  let top : ↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1 → U₁ × Ico (0 : ℝ) 1 := fun q =>
    (⟨q.1, q.1.2.1⟩, ⟨max (q.2 : ℝ) 0, le_max_right _ _, max_lt q.2.2.2 one_pos⟩)
  let bot : ↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1 → U₂ × Ico (0 : ℝ) 1 := fun q =>
    (⟨q.1, q.1.2.2⟩, ⟨max (-(q.2 : ℝ)) 0, le_max_right _ _, max_lt (by linarith [q.2.2.1]) one_pos⟩)
  let d : ↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1 → X := fun q =>
    if 0 ≤ (q.2 : ℝ) then a (top q) else b (bot q)
  have hd : Continuous d := by
    refine continuous_if_le continuous_const (by fun_prop)
      (ha.comp (by fun_prop)).continuousOn (hb.comp (by fun_prop)).continuousOn fun q hq => ?_
    simp [top, bot, ← hq]
    exact (ha₀ ⟨q.1, q.1.2.1⟩).trans (hb₀ ⟨q.1, q.1.2.2⟩).symm
  have hd₀ : ∀ q : ↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = 0 → d q = q.1.1 := fun q hq => by
    simp [d, top, hq]
    exact ha₀ ⟨q.1, q.1.2.1⟩
  have hF : ∀ q, (0 < (q.2 : ℝ) → d q ∈ F \ S) ∧ ((q.2 : ℝ) < 0 → d q ∈ Fᶜ \ S) := fun q => by
    constructor <;> intro hq
    · simp only [d, if_pos hq.le]
      exact ⟨(haS _).2 (by simpa [top] using hq), fun hc => by
        have := (haS _).1 hc
        simp [top, hq.le] at this
        linarith⟩
    · simp only [d, if_neg hq.not_ge]
      exact ⟨(hbS _).2 (by simpa [bot] using hq), fun hc => by
        have := (hbS _).1 hc
        simp [bot, hq.le] at this
        linarith⟩
  have hS' : ∀ q : ↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = 0 → d q ∈ S := fun q hq => by
    rw [hd₀ q hq]
    exact q.1.1.2
  have hinj : Injective d := fun p q hpq => by
    rcases lt_trichotomy (p.2 : ℝ) 0 with hp | hp | hp <;>
      rcases lt_trichotomy (q.2 : ℝ) 0 with hq | hq | hq
    · simp only [d, if_neg hp.not_ge, if_neg hq.not_ge] at hpq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbi hpq)
      simp [bot, hp.le, hq.le] at h2
      exact Prod.ext (Subtype.ext (congrArg (fun z : U₂ => z.1) h1)) (Subtype.ext h2)
    · exact absurd (hS' q hq) (hpq ▸ ((hF p).2 hp).2)
    · exact absurd ((hF q).1 hq).1 (hpq ▸ ((hF p).2 hp).1)
    · exact absurd (hS' p hp) (hpq.symm ▸ ((hF q).2 hq).2)
    · exact Prod.ext (Subtype.ext (Subtype.ext ((hd₀ p hp).symm.trans (hpq.trans (hd₀ q hq)))))
        (Subtype.ext (hp.trans hq.symm))
    · exact absurd (hS' p hp) (hpq.symm ▸ ((hF q).1 hq).2)
    · exact absurd ((hF p).1 hp).1 (hpq.symm ▸ ((hF q).2 hq).1)
    · exact absurd (hS' q hq) (hpq ▸ ((hF p).1 hp).2)
    · simp only [d, if_pos hp.le, if_pos hq.le] at hpq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hai hpq)
      simp [top, hp.le, hq.le] at h2
      exact Prod.ext (Subtype.ext (congrArg (fun z : U₁ => z.1) h1)) (Subtype.ext h2)
  have hint : ∀ q : ↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1,
      q ∈ Canon.manifoldInterior (m + 1) (↥(U₁ ∩ U₂) × Ioo (-1 : ℝ) 1) := by
    intro q
    obtain ⟨φ, hφm, hφ⟩ := h q.1.1.1 q.1.1.2
    obtain ⟨e, he⟩ := hφ.exists_chart (x := q.1.1) hφm
    have : Nonempty ↥(U₁ ∩ U₂) := ⟨q.1⟩
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨q.2⟩
    let L : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    refine ⟨((((hU₁.inter hU₂).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e).prod
      ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        _)).trans L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
    simpa using he
  have hd' : IsOpenEmbedding d := .of_continuous_injective_isOpenMap hd hinj
    (Canon.isOpenMap_of_injective_interior hint (fun y => hX ▸ mem_univ y) hd hinj)
  let squeeze : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.unitBall (E := ℝ)).trans
    (Homeomorph.setCongr (by rw [Real.ball_eq_Ioo]; norm_num))
  have hsq : ∀ r, (squeeze r : ℝ) = (√(1 + ‖r‖ ^ 2))⁻¹ * r := fun r => by
    simp [squeeze, Homeomorph.setCongr, Homeomorph.unitBall_apply_coe,
      OpenPartialHomeomorph.univUnitBall]
  refine ⟨U₁ ∩ U₂, fun q => d (q.1, squeeze q.2), hU₁.inter hU₂,
    fun x hx => ⟨hCU₁ x hx, hCU₂ x hx⟩,
    hd'.comp ((Homeomorph.refl _).prodCongr squeeze).isOpenEmbedding,
    fun x => hd₀ _ (by simp [hsq]), fun x r => ?_⟩
  have : 0 < (√(1 + ‖r‖ ^ 2))⁻¹ := by positivity
  exact ⟨fun hr => (hF _).1 (hsq r ▸ mul_pos this hr),
    fun hr => (hF _).2 (hsq r ▸ mul_neg_of_pos_of_neg this hr)⟩

/-- **Annuli around a flat curve**: a compact subset with side charts at its points consists of
circles, which are the middles of disjoint annuli with their positive halves in the side and
their negative halves off it. -/
theorem exists_annuli [CompactSpace X] (hX : Canon.manifoldInterior 2 X = univ)
    (hS : IsClosed S) (h : ∀ x ∈ S, ∃ φ, x ∈ φ.source ∧ IsSideChart (m := 1) S F φ) :
    ∃ (n : ℕ) (c : (Fin n × Circle) × ℝ → X), IsOpenEmbedding c ∧
      (range fun p => c (p, 0)) = S ∧
      ∀ p r, (0 < r → c (p, r) ∈ F) ∧ (r < 0 → c (p, r) ∉ F) := by
  classical
  obtain ⟨U, c, hU, hCU, hc, hc₀, hcF⟩ := exists_bicollar hX hS.isCompact Subset.rfl h
  have hUu : U = univ := eq_univ_of_forall fun x => hCU x x.2
  have hArcs := hasArcs_of_isSideChart hX h
  -- the curve consists of circles
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have := hArcs.locallyConnectedSpace
  let K := ConnectedComponents S
  have : Finite K := inferInstance
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin K
  let pt : Fin n → S := fun i => (ConnectedComponents.surjective_coe (num.symm i)).choose
  have hpt : ∀ i, ((pt i : S) : K) = num.symm i := fun i =>
    (ConnectedComponents.surjective_coe (num.symm i)).choose_spec
  let circ := fun i => Classical.choice (hArcs.connectedComponent_circle (pt i)).2
  let Ψ : Fin n × Circle → U := fun p => ⟨((circ p.1).symm p.2 : S), hUu ▸ mem_univ _⟩
  have hΨ : Continuous Ψ := (continuous_prod_of_discrete_left.2 fun i =>
    continuous_subtype_val.comp (circ i).symm.continuous).subtype_mk _
  have hclass : ∀ p : Fin n × Circle, (((Ψ p).1 : S) : K) = num.symm p.1 := fun p =>
    (ConnectedComponents.coe_eq_coe'.2 ((circ p.1).symm p.2).2).trans (hpt p.1)
  have hΨb : Bijective Ψ := by
    refine ⟨fun p q hpq => ?_, fun s => ?_⟩
    · obtain ⟨i, z⟩ := p
      obtain ⟨j, w⟩ := q
      obtain rfl : i = j :=
        num.symm.injective ((hclass (i, z)).symm.trans
          ((congrArg (fun u : U => ((u.1 : S) : K)) hpq).trans (hclass (j, w))))
      exact congrArg (Prod.mk i)
        ((circ i).symm.injective (Subtype.ext (congrArg (fun u : U => u.1) hpq)))
    · set i := num ((s.1 : S) : K)
      have hs : (s.1 : S) ∈ connectedComponent (pt i) := ConnectedComponents.coe_eq_coe'.1
        (((hpt i).trans (num.symm_apply_apply _)).symm)
      exact ⟨(i, circ i ⟨s.1, hs⟩), by simp [Ψ]⟩
  let Φ : Fin n × Circle ≃ₜ U :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hΨb) hΨ
  refine ⟨n, fun q => c (Φ q.1, q.2), hc.comp (Φ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    ?_, fun p r => ⟨fun hr => ((hcF (Φ p) r).1 hr).1, fun hr => ((hcF (Φ p) r).2 hr).1⟩⟩
  ext y
  exact ⟨by rintro ⟨p, rfl⟩; show c (Φ p, 0) ∈ S; rw [hc₀]; exact (Φ p).1.2, fun hy =>
    ⟨Φ.symm ⟨⟨y, hy⟩, hUu ▸ mem_univ _⟩, by show c (_, 0) = y; rw [hc₀, Φ.apply_symm_apply]⟩⟩

end FieldTheoryResults.RTDefect

end
