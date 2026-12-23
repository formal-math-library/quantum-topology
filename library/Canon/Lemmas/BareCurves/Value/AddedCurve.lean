/-
The values of curves with a fixed curve added.
-/
import Canon.Lemmas.BareCurves.LiftLimits
import Canon.Lemmas.BareCurves.MapExtension
import Canon.Lemmas.BareCurves.Value.Local
import Canon.Lemmas.BareCurves.Value.RestrictValue
import Canon.Lemmas.BareCurves.Value.SumSign
import Canon.Lemmas.BordismPresentation.Markings.TwoPants
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# Values of curves with a fixed curve added

A value of curves satisfies the relations at the nodes for the curves in an open set, too, and also
after a fixed curve outside of this set has been added to all curves.

## Main definitions

* `BareCurves.sumBand`, `BareCurves.sumHole`: smoothings of nodes with a fixed curve added.

## Main results

* `BareCurves.IsCurveValue.isCurveValueIn`: a value of curves is one for the curves in an open set.
* `BareCurves.IsCurveValue.isCurveValueIn_sum`: a fixed curve may be added.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-! ### Maps of disjoint unions -/

section Maps

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' G : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ F G} {S T X P : Type*}
  [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace T] [ChartedSpace H T]
  [TopologicalSpace X] [ChartedSpace H' X] [TopologicalSpace P] [ChartedSpace G P]

/-- A map of a disjoint union is smooth within a set if it is smooth on the first part. -/
theorem contMDiffWithinAt_inl {f : S ⊕ T → X} {A : Set (S ⊕ T)} {p : S}
    (h : ContMDiffWithinAt I I' ∞ (f ∘ Sum.inl) (Sum.inl ⁻¹' A) p) :
    ContMDiffWithinAt I I' ∞ f A (Sum.inl p) := by
  have hr : ContMDiff I I ∞ (Sum.elim id fun _ => p : S ⊕ T → S) :=
    contMDiff_id.sumElim contMDiff_const
  have hU : range (Sum.inl : S → S ⊕ T) ∈ 𝓝 (Sum.inl p) := isOpen_range_inl.mem_nhds ⟨p, rfl⟩
  rw [← contMDiffWithinAt_inter hU]
  refine (ContMDiffWithinAt.comp (Sum.inl p) h hr.contMDiffAt.contMDiffWithinAt ?_).congr ?_ rfl
  · rintro _ ⟨hx, x, rfl⟩
    exact hx
  · rintro _ ⟨hx, x, rfl⟩
    rfl

/-- A map of a disjoint union is smooth where it is smooth on the second part. -/
theorem contMDiffAt_inr {f : S ⊕ T → X} {p : T} (h : ContMDiffAt I I' ∞ (f ∘ Sum.inr) p) :
    ContMDiffAt I I' ∞ f (Sum.inr p) := by
  have hr : ContMDiff I I ∞ (Sum.elim (fun _ => p) id : S ⊕ T → T) :=
    contMDiff_const.sumElim contMDiff_id
  refine (ContMDiffAt.comp (Sum.inr p) h hr.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inr.mem_nhds (x := (Sum.inr p : S ⊕ T)) ⟨p, rfl⟩]
  rintro _ ⟨x, rfl⟩
  rfl

/-- A family of maps of a disjoint union is smooth at the points of the first part where the family
of maps of this part is smooth. -/
theorem contMDiffAt_prod_inl {f : P × (S ⊕ T) → X} {q : P × S}
    (h : ContMDiffAt (K.prod I) I' ∞ (fun q : P × S => f (q.1, Sum.inl q.2)) q) :
    ContMDiffAt (K.prod I) I' ∞ f (q.1, Sum.inl q.2) := by
  have hr : ContMDiff I I ∞ (Sum.elim id fun _ => q.2 : S ⊕ T → S) :=
    contMDiff_id.sumElim contMDiff_const
  refine (ContMDiffAt.comp (q.1, (Sum.inl q.2 : S ⊕ T))
    (f := fun x : P × (S ⊕ T) => (x.1, (Sum.elim id fun _ => q.2 : S ⊕ T → S) x.2)) h
    (contMDiff_fst.prodMk (hr.comp contMDiff_snd)).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_inl.preimage continuous_snd).mem_nhds
    (x := (q.1, (Sum.inl q.2 : S ⊕ T))) ⟨q.2, rfl⟩]
  rintro ⟨x, _⟩ ⟨y, rfl⟩
  rfl

/-- A family of maps of a disjoint union is smooth at the points of the second part where the family
of maps of this part is smooth. -/
theorem contMDiffAt_prod_inr {f : P × (S ⊕ T) → X} {q : P × T}
    (h : ContMDiffAt (K.prod I) I' ∞ (fun q : P × T => f (q.1, Sum.inr q.2)) q) :
    ContMDiffAt (K.prod I) I' ∞ f (q.1, Sum.inr q.2) := by
  have hr : ContMDiff I I ∞ (Sum.elim (fun _ => q.2) id : S ⊕ T → T) :=
    contMDiff_const.sumElim contMDiff_id
  refine (ContMDiffAt.comp (q.1, (Sum.inr q.2 : S ⊕ T))
    (f := fun x : P × (S ⊕ T) => (x.1, (Sum.elim (fun _ => q.2) id : S ⊕ T → T) x.2)) h
    (contMDiff_fst.prodMk (hr.comp contMDiff_snd)).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_inr.preimage continuous_snd).mem_nhds
    (x := (q.1, (Sum.inr q.2 : S ⊕ T))) ⟨q.2, rfl⟩]
  rintro ⟨x, _⟩ ⟨y, rfl⟩
  rfl

/-- Convergence with derivatives is kept if a fixed map of a second surface is added. -/
theorem TendsC1.sumElim [IsManifold I 1 S] [IsManifold I 1 T] [IsManifold I' 1 X] {κ : Type*}
    {l : Filter κ} {f' : κ → S → X} {f : S → X} (h : TendsC1 I I' l f' f univ)
    (hf' : ∀ᶠ k in l, MDifferentiable I I' (f' k)) (hf : MDifferentiable I I' f) {g : T → X}
    (hg : ContMDiff I I' 1 g) :
    TendsC1 I I' l (fun k => Sum.elim (f' k) g) (Sum.elim f g) univ := by
  rintro ⟨p | p, a⟩ -
  · have hr : ContMDiff I I 1 (Sum.elim id fun _ => p : S ⊕ T → S) :=
      contMDiff_id.sumElim contMDiff_const
    have h1 : TendsC1 I I' l (fun k => f' k ∘ (Sum.elim id fun _ => p : S ⊕ T → S))
      (f ∘ Sum.elim id fun _ => p) (range Sum.inl) := fun ξ _ => h.comp_right hf' hf hr ξ trivial
    refine h1.congr_eqOn isOpen_range_inl (g' := fun k => Sum.elim (f' k) g) (g := Sum.elim f g)
      (.of_forall fun k => ?_) ?_ ⟨.inl p, a⟩ ⟨p, rfl⟩
    all_goals
      rintro _ ⟨x, rfl⟩
      rfl
  · have hr : ContMDiff I I 1 (Sum.elim (fun _ => p) id : S ⊕ T → T) :=
      contMDiff_const.sumElim contMDiff_id
    have h1 : TendsC1 I I' l (fun _ => g ∘ (Sum.elim (fun _ => p) id : S ⊕ T → T))
      (g ∘ Sum.elim (fun _ => p) id) (range Sum.inr) := fun ξ _ =>
        (((hg.comp hr).continuous_tangentMap le_rfl).tendsto ξ).comp tendsto_snd
    refine h1.congr_eqOn isOpen_range_inr (g' := fun k => Sum.elim (f' k) g) (g := Sum.elim f g)
      (.of_forall fun k => ?_) ?_ ⟨.inr p, a⟩ ⟨p, rfl⟩
    all_goals
      rintro _ ⟨x, rfl⟩
      rfl

end Maps

/-! ### Disjoint unions of curves -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

section Curves

variable {L : Set X} {u v : BareMap L}

theorem mfderiv_sum_inl (p : u.carrier) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u.sum v).toFun (.inl p) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p :=
  (mfderiv_comp_inl (Sum.elim u.toFun v.toFun) p).symm

theorem mfderiv_sum_inr (p : v.carrier) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u.sum v).toFun (.inr p) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun p :=
  (mfderiv_comp_inr (Sum.elim u.toFun v.toFun) p).symm

theorem eventually_contMDiffAt_sumElim {f : ℝ → u.carrier → X} (hv : IsClean E v) {t : ℝ}
    {x : u.carrier ⊕ v.carrier} (h : ∀ y, x = .inl y → ∀ᶠ q in 𝓝 (t, y),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × u.carrier => f q.1 q.2) q) :
    ∀ᶠ q in 𝓝 (t, x), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × (u.carrier ⊕ v.carrier) => Sum.elim (f q.1) v.toFun q.2) q := by
  obtain x | x := x
  · have h1 := (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inl (X := u.carrier)
      (Y := v.carrier))).map_nhds_eq (t, x)
    change ∀ᶠ q in 𝓝 (Prod.map id Sum.inl (t, x)), _
    rw [← h1, eventually_map]
    exact (h x rfl).mono fun q hq => contMDiffAt_prod_inl hq
  · filter_upwards [(isOpen_range_inr.preimage continuous_snd).mem_nhds
      (x := (t, (Sum.inr x : u.carrier ⊕ v.carrier))) ⟨x, rfl⟩]
    rintro ⟨s, _⟩ ⟨y, rfl⟩
    exact contMDiffAt_prod_inr (q := (s, y)) ((hv.1.comp contMDiff_snd) _)

theorem inl_mem_interior_sum {p : u.carrier} :
    (.inl p : (u.sum v).carrier) ∈ (𝓡∂ 2).interior (u.sum v).carrier ↔
      p ∈ (𝓡∂ 2).interior u.carrier := by
  change (.inl p : u.carrier ⊕ v.carrier) ∈ (𝓡∂ 2).interior (u.carrier ⊕ v.carrier) ↔ _
  simp [ModelWithCorners.interior_disjointUnion]

theorem inr_mem_interior_sum {p : v.carrier} :
    (.inr p : (u.sum v).carrier) ∈ (𝓡∂ 2).interior (u.sum v).carrier ↔
      p ∈ (𝓡∂ 2).interior v.carrier := by
  change (.inr p : u.carrier ⊕ v.carrier) ∈ (𝓡∂ 2).interior (u.carrier ⊕ v.carrier) ↔ _
  simp [ModelWithCorners.interior_disjointUnion]

theorem isClean_sum (hu : IsClean E u) (hv : IsClean E v) (h : ∀ p q, u.toFun p ≠ v.toFun q) :
    IsClean E (u.sum v) := by
  refine ⟨hu.1.sumElim hv.1, hu.2.1.sumElim hv.2.1 h, ?_, ?_⟩
  · rintro (p | p)
    · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Injective A)
        (mfderiv_sum_inl p)).mpr (hu.2.2.1 p)
    · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Injective A)
        (mfderiv_sum_inr p)).mpr (hv.2.2.1 p)
  · rintro (p | p) hp
    exacts [hu.2.2.2 p (inl_mem_interior_sum.1 hp), hv.2.2.2 p (inr_mem_interior_sum.1 hp)]

theorem isEdgeHolomorphic_sum {J : EndoField E X} (hu : IsEdgeHolomorphic J u.toFun)
    (hv : IsEdgeHolomorphic J v.toFun) : IsEdgeHolomorphic J (u.sum v).toFun := by
  refine ⟨hu.1.sumElim hv.1, ?_⟩
  rintro (p | p) hp
  · have h1 := hu.2 p (inl_mem_boundary_iff.1 hp)
    rw [← mfderiv_sum_inl (v := v)] at h1
    exact h1
  · have h1 := hv.2 p (inr_mem_boundary_iff.1 hp)
    rw [← mfderiv_sum_inr (u := u)] at h1
    exact h1

theorem isOrientedDiffeo_sumMap {u' : BareMap L} {e : u.carrier → u'.carrier}
    (he : IsOrientedDiffeo e) :
    IsOrientedDiffeo (S := (u.sum v).carrier) (S' := (u'.sum v).carrier) (Sum.map e id) := by
  obtain ⟨⟨Φ, rfl⟩, h⟩ := he
  refine ⟨⟨Diffeomorph.sumCongr Φ (.refl _ _ _), rfl⟩, ?_⟩
  have h1 := h.sumMap fun p =>
    Orientation.preservesAt_id (BorderedRiemannSurface.orientation v.carrier) p
  rw [← orientation_sum, ← orientation_sum] at h1
  exact h1

end Curves

section Nodes

variable {M : Type} {i : M → X} {J : ℝ → EndoField E X} {t₀ : ℝ} {u v : BareMap (range i)}
  {w : ℝ → u.carrier → X}

theorem isHyperbolic_sum (h : IsHyperbolic E t₀ u w) (hv : IsClean E v)
    (hd : ∀ p q, u.toFun p ≠ v.toFun q) :
    IsHyperbolic E t₀ (u.sum v) fun t => Sum.elim (w t) v.toFun := by
  obtain ⟨h1, p, hp, q, hq, hpq, h2, h3⟩ := h
  have h4 (x y : u.carrier ⊕ v.carrier) : Sum.elim u.toFun v.toFun x = Sum.elim u.toFun v.toFun y ↔
      x = y ∨ s(x, y) = s(.inl p, .inl q) := by
    rcases x with x | x <;> rcases y with y | y
    · exact (h2 x y).trans (or_congr Sum.inl_injective.eq_iff.symm
        (Sym2.map.injective Sum.inl_injective).eq_iff.symm)
    · exact iff_of_false (hd x y) (by simp)
    · exact iff_of_false (hd y x).symm (by simp)
    · exact hv.2.1.eq_iff.trans (by simp)
  refine ⟨?_, .inl p, inl_mem_boundary_iff.2 hp, .inl q, inl_mem_boundary_iff.2 hq,
    fun h => hpq (Sum.inl_injective h), h4, ?_⟩
  · rintro (p | p) hp
    exacts [h1 p (inl_mem_interior_sum.1 hp), hv.2.2.2 p (inr_mem_interior_sum.1 hp)]
  · rw [← mfderiv_sum_inl (v := v), ← mfderiv_sum_inl (v := v)] at h3
    exact h3

theorem isEdgeMotion_sum (hw : IsEdgeMotion J t₀ u w) (hv : IsClean E v)
    (hv' : ∀ t, IsEdgeHolomorphic (J t) v.toFun) :
    IsEdgeMotion J t₀ (u.sum v) fun t => Sum.elim (w t) v.toFun := by
  refine ⟨?_, congrArg (Sum.elim · v.toFun) hw.2.1, ?_, ?_⟩
  · rintro ⟨t, p | p⟩
    · exact contMDiffAt_prod_inl (q := (t, p)) (hw.1 _)
    · exact contMDiffAt_prod_inr (q := (t, p)) ((hv.1.comp contMDiff_snd) _)
  · rintro (p | p)
    · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Injective A)
        (mfderiv_sum_inl p)).mpr (hw.2.2.1 p)
    · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Injective A)
        (mfderiv_sum_inr p)).mpr (hv.2.2.1 p)
  · filter_upwards [hw.2.2.2] with t ⟨u', e, h1, h2, h3⟩
    refine ⟨u'.sum v, Sum.map e id, isEdgeHolomorphic_sum h1 (hv' t), isOrientedDiffeo_sumMap h2,
      ?_⟩
    rw [← h3]
    exact Sum.elim_comp_map

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem isElliptic_sum (h : IsElliptic E t₀ u w) (hv : IsClean E v)
    (hd : ∀ p q, u.toFun p ≠ v.toFun q) :
    IsElliptic E t₀ (u.sum v) fun t => Sum.elim (w t) v.toFun := by
  obtain ⟨h1, p, hp, h2, h3⟩ := h
  refine ⟨h1.sumElim hv.2.1 hd, .inl p, inl_mem_interior_sum.2 hp, ?_, ?_⟩
  · rintro (q | q) hq
    · exact (h2 q (inl_mem_interior_sum.1 hq)).trans Sum.inl_injective.eq_iff.symm
    · exact ⟨fun h => absurd h (hv.2.2.2 q (inr_mem_interior_sum.1 hq)), fun h => by cases h⟩
  · rw [← mfderiv_sum_inl (v := v)] at h3
    exact h3

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

theorem hasBandSign_sum {c : ℤˣ} (h : HasBandSign E i o t₀ u w c) :
    HasBandSign E i o t₀ (u.sum v) (fun t => Sum.elim (w t) v.toFun) c := by
  obtain ⟨p, hp, q, hq, hpq, m, x, y, z, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨.inl p, inl_mem_boundary_iff.2 hp, .inl q, inl_mem_boundary_iff.2 hq,
    fun h => hpq (Sum.inl_injective h), m, x, y, z, h1, h2, ?_, ?_, h5, h6⟩
  · rw [← mfderiv_sum_inl (v := v)] at h3
    exact h3
  · rw [← mfderiv_sum_inl (v := v)] at h4
    exact h4

theorem closedSign_inl {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] (p : S) :
    closedSign (Sum.inl p : S ⊕ T) = closedSign p := by
  have h1 : connectedComponent (Sum.inl p : S ⊕ T) = Sum.inl '' connectedComponent p := by
    rw [← connectedComponentIn_univ, BordismPresentation.TwoPants.connectedComponentIn_inl
      (mem_univ _), preimage_univ, connectedComponentIn_univ]
  have h2 : (connectedComponent (Sum.inl p : S ⊕ T) ∩ (𝓡∂ 2).boundary (S ⊕ T)).Nonempty ↔
      (connectedComponent p ∩ (𝓡∂ 2).boundary S).Nonempty := by
    simp [h1, Set.Nonempty, inl_mem_boundary_iff]
  have h3 : eulerCharacteristic (connectedComponent (Sum.inl p : S ⊕ T)) =
      eulerCharacteristic (connectedComponent p) := by
    rw [h1]
    exact (eulerCharacteristic_congr (IsEmbedding.inl.homeomorphImage _)).symm
  rw [closedSign, closedSign, h3]
  classical exact if_congr h2 rfl rfl

theorem hasHoleSign_sum {c : ℤˣ} (h : HasHoleSign (J t₀) i o t₀ u w c) :
    HasHoleSign (J t₀) i o t₀ (u.sum v) (fun t => Sum.elim (w t) v.toFun) c := by
  obtain ⟨p, hp, m, x, y, x', z, h1, h2, h3, h4⟩ := h
  refine ⟨.inl p, inl_mem_interior_sum.2 hp, m, x, y, x', z, h1, ?_, h3, ?_⟩
  · rw [← mfderiv_sum_inl (v := v)] at h2
    exact h2
  · rwa [← closedSign_inl (T := v.carrier)] at h4

theorem isEdgeDisc_inl {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {ρ : ℝ} {α : ℂ → S}
    (h : IsEdgeDisc ρ α) : IsEdgeDisc ρ (Sum.inl ∘ α : ℂ → S ⊕ T) :=
  ⟨IsOpenEmbedding.inl.comp h.isOpenEmbedding, ContMDiff.inl.comp_contMDiffOn h.contMDiffOn,
    fun a ha => inl_mem_boundary_iff.trans (h.mem_boundary_iff a ha)⟩

theorem inl_mem_offDiscs_iff {S T : Type} {ρ r : ℝ} {α β : ℂ → S} {x : S} :
    (Sum.inl x : S ⊕ T) ∈ offDiscs ρ r (Sum.inl ∘ α) (Sum.inl ∘ β) ↔ x ∈ offDiscs ρ r α β := by
  simp [offDiscs]

theorem inr_mem_offDiscs {S T : Type} {ρ r : ℝ} {α β : ℂ → S} {x : T} :
    (Sum.inr x : S ⊕ T) ∈ offDiscs ρ r (Sum.inl ∘ α) (Sum.inl ∘ β) := by
  simp [offDiscs]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A band of a curve, with a fixed curve added. -/
def sumBand (B : Band J i t₀ u) (hv : IsClean E v) (hv' : ∀ t, IsEdgeHolomorphic (J t) v.toFun)
    (hd : ∀ r p q, (B.curve r).toFun p ≠ v.toFun q) : Band J i t₀ (u.sum v) where
  time := B.time
  curve r := (B.curve r).sum v
  chart := B.chart
  region := B.region
  radius := B.radius
  left := Sum.inl ∘ B.left
  right := Sum.inl ∘ B.right
  path r := Sum.elim (B.path r) v.toFun
  map r := Sum.map (B.map r) id
  radius_pos := B.radius_pos
  time_zero := B.time_zero
  contDiffOn_time := B.contDiffOn_time
  isFlatChart := B.isFlatChart
  isEdgeDisc_left := isEdgeDisc_inl B.isEdgeDisc_left
  isEdgeDisc_right := isEdgeDisc_inl B.isEdgeDisc_right
  disjoint := by
    have h1 := (disjoint_image_iff (Sum.inl_injective (α := u.carrier) (β := v.carrier))).2
      B.disjoint
    rwa [← image_comp, ← image_comp] at h1
  path_zero := congrArg (Sum.elim · v.toFun) B.path_zero
  eventually_contMDiffAt_path x hx hx' := eventually_contMDiffAt_sumElim hv fun y hy =>
    B.eventually_contMDiffAt_path y (fun h => hx (hy.trans (congrArg Sum.inl h)))
      fun h => hx' (hy.trans (congrArg Sum.inl h))
  path_left := B.path_left
  path_right := B.path_right
  isClean r hr := isClean_sum (B.isClean r hr) hv (hd r)
  isEdgeHolomorphic r hr := isEdgeHolomorphic_sum (B.isEdgeHolomorphic r hr) (hv' _)
  contMDiffOn_map r hr := by
    rintro (x | x) hx
    · exact contMDiffWithinAt_inl ((ContMDiff.inl.comp_contMDiffOn (B.contMDiffOn_map r hr) x
        (inl_mem_offDiscs_iff.1 hx)).mono fun y hy => inl_mem_offDiscs_iff.1 hy)
    · exact (contMDiffAt_inr (ContMDiff.inr _)).contMDiffWithinAt
  preservesAt_map r hr := by
    have h1 := orientation_sum (S := u.carrier) (T := v.carrier)
    have h2 := orientation_sum (S := (B.curve r).carrier) (T := v.carrier)
    rintro (x | x) hx
    · have h3 := (Orientation.preservesAt_sumMap_inl_iff _ (BorderedRiemannSurface.orientation
        v.carrier) _ (BorderedRiemannSurface.orientation v.carrier) (B.map r) id x).2
          (B.preservesAt_map r hr x (inl_mem_offDiscs_iff.1 hx))
      rwa [← h1, ← h2] at h3
    · have h3 := (Orientation.preservesAt_sumMap_inr_iff (BorderedRiemannSurface.orientation
        u.carrier) _ (BorderedRiemannSurface.orientation (B.curve r).carrier) _ (B.map r) id x).2
          (Orientation.preservesAt_id (BorderedRiemannSurface.orientation v.carrier) x)
      rwa [← h1, ← h2] at h3
  map_mem_boundary_iff r hr := by
    rintro (x | x) hx
    · exact inl_mem_boundary_iff.trans ((B.map_mem_boundary_iff r hr x
        (inl_mem_offDiscs_iff.1 hx)).trans inl_mem_boundary_iff.symm)
    · exact inr_mem_boundary_iff.trans inr_mem_boundary_iff.symm
  curve_map r hr := by
    rintro (x | x) hx
    · exact B.curve_map r hr x (inl_mem_offDiscs_iff.1 hx)
    · rfl
  surjOn_map r hr := by
    rintro (x | x) -
    · obtain ⟨y, hy, rfl⟩ := B.surjOn_map r hr (mem_univ x)
      exact ⟨.inl y, inl_mem_offDiscs_iff.2 hy, rfl⟩
    · exact ⟨.inr x, inr_mem_offDiscs, rfl⟩
  map_eq_map_iff r hr := by
    have h1 (x : u.carrier ⊕ v.carrier) (hx : x ∈ offDiscs B.radius r (Sum.inl ∘ B.left)
      (Sum.inl ∘ B.right)) (y : u.carrier ⊕ v.carrier) (hy : y ∈ offDiscs B.radius r
        (Sum.inl ∘ B.left) (Sum.inl ∘ B.right)) : Sum.map (B.map r) id x = Sum.map (B.map r) id y ↔
          x = y ∨ ∃ a ∈ halfDisc B.radius, ∃ b ∈ halfDisc B.radius, a * b = -r ∧
            s(x, y) = s(Sum.inl (B.left a), Sum.inl (B.right b)) := by
      rcases x with x | x <;> rcases y with y | y
      · have h2 := B.map_eq_map_iff r hr x (inl_mem_offDiscs_iff.1 hx) y
          (inl_mem_offDiscs_iff.1 hy)
        simpa using h2
      all_goals simp
    exact h1

theorem inl_mem_image_iff {S T : Type} {α : ℂ → S} {A : Set ℂ} {x : S} :
    (Sum.inl x : S ⊕ T) ∈ (Sum.inl ∘ α) '' A ↔ x ∈ α '' A := by
  simp

theorem inr_notMem_image {S T : Type} {α : ℂ → S} {A : Set ℂ} {x : T} :
    (Sum.inr x : S ⊕ T) ∉ (Sum.inl ∘ α) '' A := by
  simp

/-- A hole in a curve, with a fixed curve added. -/
def sumHole (B : Hole J i t₀ u) (hv : IsClean E v) (hv' : ∀ t, IsEdgeHolomorphic (J t) v.toFun)
    (hd : ∀ r p q, (B.curve r).toFun p ≠ v.toFun q) : Hole J i t₀ (u.sum v) where
  time := B.time
  curve r := (B.curve r).sum v
  chart := B.chart
  region := B.region
  radius := B.radius
  disc := Sum.inl ∘ B.disc
  path r := Sum.elim (B.path r) v.toFun
  map r := Sum.map (B.map r) id
  radius_pos := B.radius_pos
  time_zero := B.time_zero
  contDiffOn_time := B.contDiffOn_time
  isFlatChart := B.isFlatChart
  isOpenEmbedding_disc := IsOpenEmbedding.inl.comp B.isOpenEmbedding_disc
  contMDiffOn_disc := ContMDiff.inl.comp_contMDiffOn B.contMDiffOn_disc
  disc_mem_interior a ha := inl_mem_interior_sum.2 (B.disc_mem_interior a ha)
  path_zero := congrArg (Sum.elim · v.toFun) B.path_zero
  eventually_contMDiffAt_path x hx := eventually_contMDiffAt_sumElim hv fun y hy =>
    B.eventually_contMDiffAt_path y fun h => hx (hy.trans (congrArg Sum.inl h))
  path_disc := B.path_disc
  isClean r hr := isClean_sum (B.isClean r hr) hv (hd r)
  isEdgeHolomorphic r hr := isEdgeHolomorphic_sum (B.isEdgeHolomorphic r hr) (hv' _)
  contMDiffOn_map r hr := by
    rintro (x | x) hx
    · exact contMDiffWithinAt_inl ((ContMDiff.inl.comp_contMDiffOn (B.contMDiffOn_map r hr) x
        fun h => hx (inl_mem_image_iff.2 h)).mono fun y hy h => hy (inl_mem_image_iff.2 h))
    · exact (contMDiffAt_inr (ContMDiff.inr _)).contMDiffWithinAt
  preservesAt_map r hr := by
    have h1 := orientation_sum (S := u.carrier) (T := v.carrier)
    have h2 := orientation_sum (S := (B.curve r).carrier) (T := v.carrier)
    rintro (x | x) hx
    · have h3 := (Orientation.preservesAt_sumMap_inl_iff _ (BorderedRiemannSurface.orientation
        v.carrier) _ (BorderedRiemannSurface.orientation v.carrier) (B.map r) id x).2
          (B.preservesAt_map r hr x fun h => hx (inl_mem_image_iff.2 h))
      rwa [← h1, ← h2] at h3
    · have h3 := (Orientation.preservesAt_sumMap_inr_iff (BorderedRiemannSurface.orientation
        u.carrier) _ (BorderedRiemannSurface.orientation (B.curve r).carrier) _ (B.map r) id x).2
          (Orientation.preservesAt_id (BorderedRiemannSurface.orientation v.carrier) x)
      rwa [← h1, ← h2] at h3
  map_mem_boundary_iff r hr := by
    rintro (x | x) hx
    · exact inl_mem_boundary_iff.trans ((B.map_mem_boundary_iff r hr x fun h =>
        hx (inl_mem_image_iff.2 h)).trans (or_congr inl_mem_boundary_iff.symm
          inl_mem_image_iff.symm))
    · exact inr_mem_boundary_iff.trans ⟨fun h => .inl (inr_mem_boundary_iff.2 h), fun h =>
        inr_mem_boundary_iff.1 (h.resolve_right inr_notMem_image)⟩
  curve_map r hr := by
    rintro (x | x) hx
    · exact B.curve_map r hr x fun h => hx (inl_mem_image_iff.2 h)
    · rfl
  bijOn_map r hr := by
    obtain ⟨-, h1, h2⟩ := B.bijOn_map r hr
    refine ⟨mapsTo_univ _ _, ?_, ?_⟩
    · rintro (x | x) hx (y | y) hy hxy
      · exact congrArg Sum.inl (h1 (fun h => hx (inl_mem_image_iff.2 h))
          (fun h => hy (inl_mem_image_iff.2 h)) (Sum.inl_injective hxy))
      · cases hxy
      · cases hxy
      · exact congrArg Sum.inr (Sum.inr_injective hxy)
    · rintro (x | x) -
      · obtain ⟨y, hy, rfl⟩ := h2 (mem_univ x)
        exact ⟨.inl y, fun h => hy (inl_mem_image_iff.1 h), rfl⟩
      · exact ⟨.inr x, inr_notMem_image, rfl⟩

end Nodes

variable [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X}
  {V : Type*} [AddCommGroup V] {J : ℝ → EndoField E X} {T : ℝ × BareMap (range i) → V}

/-- A value of curves is one for the curves in an open set. -/
theorem IsCurveValue.isCurveValueIn (hT : IsCurveValue J i o T) (U : Set X) :
    IsCurveValueIn closes σ J i U T :=
  fun h _ => hT.comp_push h

/-- A fixed clean curve `v` outside of the open set `U` may be added to all curves. -/
theorem IsCurveValue.isCurveValueIn_sum (hT : IsCurveValue J i o T) {U : Set X}
    {v : BareMap (range i)} (hv : IsClean E v) (hv' : ∀ t, IsEdgeHolomorphic (J t) v.toFun)
    (hvU : ∀ p, v.toFun p ∉ U) : IsCurveValueIn closes σ J i U fun q => T (q.1, q.2.sum v) := by
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h hφ
  have hd (x : X') (p : v.carrier) : φ x ≠ v.toFun p := fun hx => hvU p (hφ ▸ ⟨x, hx⟩)
  refine ⟨fun t u hu hu' l hl hl' hc => ?_, fun t₀ u w c hw hh hc => ?_,
    fun t₀ u w c hw hh hc => ?_⟩
  · have h1 : ∀ᶠ q in l, MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E') (q.2.1.toFun ∘ q.2.2) :=
      hl'.mono fun q ⟨hq, ⟨Φ, hΦ⟩, _⟩ => (hq.1.comp (hΦ ▸ Φ.contMDiff)).mdifferentiable (by simp)
    have h2 := (h 0).isLocalDiffeomorph.contMDiff
    have h3 := hu.1.mdifferentiable (by simp)
    have h4 := (hc.comp_left isOpen_univ (h1.mono fun _ => MDifferentiable.mdifferentiableOn)
      h3.mdifferentiableOn (h2.of_le (by simp))).sumElim
        (h1.mono fun _ => (h2.mdifferentiable (by simp)).comp)
        ((h2.mdifferentiable (by simp)).comp h3) (hv.1.of_le (by simp))
    have h5 := h4.congr' (f'' := fun q => Sum.elim (φ ∘ q.2.1.toFun) v.toFun ∘ Sum.map q.2.2 id)
      (.of_forall fun q => funext fun p => by rcases p with p | p <;> rfl)
    let G (q : ℝ × Σ u' : BareMap (range i'), u.carrier → u'.carrier) :
        ℝ × Σ u' : BareMap (range i), (((h t).push u).sum v).carrier → u'.carrier :=
      (q.1, ⟨((h q.1).push q.2.1).sum v, Sum.map q.2.2 id⟩)
    refine hT.clean t (((h t).push u).sum v) (isClean_sum ((h t).isClean_push hu) hv fun _ => hd _)
      (isEdgeHolomorphic_sum ((h t).isEdgeHolomorphic_comp hu') (hv' t)) (l.map G) hl
      (hl'.mono fun q hq => ⟨isEdgeHolomorphic_sum ((h q.1).isEdgeHolomorphic_comp hq.1) (hv' _),
        isOrientedDiffeo_sumMap hq.2⟩) fun ξ hξ => ?_
    exact (tendsto_map'_iff.2 (h5 ξ hξ)).mono_left (prod_map_left G l _).le
  · obtain ⟨y, hy⟩ := hT.band t₀ (((h t₀).push u).sum v) (fun t => Sum.elim (φ ∘ w t) v.toFun) c
      (isEdgeMotion_sum (IsOpenPart.isEdgeMotion_push h hw) hv hv')
      (isHyperbolic_sum ((h t₀).isHyperbolic_push hw.1 hw.2.1 hh) hv fun _ => hd _)
      (hasBandSign_sum ((h t₀).hasBandSign_push hw.1 hw.2.1 hc))
    refine ⟨y, fun J₁ hJ₁ B => ?_⟩
    obtain ⟨J₂, hJ₂, h'⟩ := IsOpenPart.exists_structure h hJ₁
    obtain ⟨x, h1, h2⟩ := hy J₂ hJ₂ (sumBand (IsOpenPart.pushBand h' B) hv
      (fun t => (isEdgeHolomorphic_congr hJ₂ t v).2 (hv' t)) fun _ _ => hd _)
    exact ⟨x, h1, h2.mono fun t ht u' e hu' he hue => ht (((h t).push u').sum v) (Sum.map e id)
      (isEdgeHolomorphic_sum ((h t).isEdgeHolomorphic_comp hu') (hv' t))
      (isOrientedDiffeo_sumMap he)
      (Sum.elim_comp_map.trans (congrArg (fun f => Sum.elim (φ ∘ f) v.toFun) hue))⟩
  · obtain ⟨y, hy⟩ := hT.hole t₀ (((h t₀).push u).sum v) (fun t => Sum.elim (φ ∘ w t) v.toFun) c
      (isEdgeMotion_sum (IsOpenPart.isEdgeMotion_push h hw) hv hv')
      (isElliptic_sum ((h t₀).isElliptic_push hw.1 hw.2.1 hh) hv fun _ => hd _)
      (hasHoleSign_sum ((h t₀).hasHoleSign_push hw.1 hw.2.1 hc))
    refine ⟨y, fun J₁ hJ₁ B => ?_⟩
    obtain ⟨J₂, hJ₂, h'⟩ := IsOpenPart.exists_structure h hJ₁
    obtain ⟨x, h1, h2⟩ := hy J₂ hJ₂ (sumHole (IsOpenPart.pushHole h' B) hv
      (fun t => (isEdgeHolomorphic_congr hJ₂ t v).2 (hv' t)) fun _ _ => hd _)
    exact ⟨x, h1, h2.mono fun t ht u' e hu' he hue => ht (((h t).push u').sum v) (Sum.map e id)
      (isEdgeHolomorphic_sum ((h t).isEdgeHolomorphic_comp hu') (hv' t))
      (isOrientedDiffeo_sumMap he)
      (Sum.elim_comp_map.trans (congrArg (fun f => Sum.elim (φ ∘ f) v.toFun) hue))⟩

end BareCurves
