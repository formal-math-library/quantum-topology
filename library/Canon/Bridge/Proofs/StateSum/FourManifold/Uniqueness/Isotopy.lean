import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Displace

/-!
# Isotopies of class `C¹` of a complex

The maps of a path of maps of a complex are of class `C¹` uniformly in the time when on each face
and in each chart their differentials depend continuously on the time as well. A displacement in a
chart is the end of such a path.

## Main definitions

* `Canon.UniformStrictWithin`: strict differentiability uniform in a parameter.
* `Canon.IsC1Isotopy`: a path of maps of class `C¹` of a complex.
* `Canon.IsC1Isotopic`: two maps joined by finitely many such paths.

## Main results

* `Canon.IsC1Complex.isC1Isotopic_displace`: displacements in a chart.
-/

open Set Filter Geometry Metric
open scoped Topology NNReal unitInterval

namespace Canon

variable {E F G T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace T]

/-- Uniformly for `t` near `t₀` the maps `u t` have the strict differential `A` at `x` within
`S`. -/
def UniformStrictWithin (u : T → E → F) (A : E →L[ℝ] F) (S : Set E) (t₀ : T) (x : E) : Prop :=
  (fun q : T × E × E => u q.1 q.2.1 - u q.1 q.2.2 - A (q.2.1 - q.2.2))
    =o[𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x)] fun q => q.2.1 - q.2.2

namespace UniformStrictWithin

variable {u v : T → E → F} {A B : E →L[ℝ] F} {S S' : Set E} {t₀ : T} {x : E}

/-- Each map of the family is strictly differentiable. -/
theorem strictWithin (h : UniformStrictWithin u A S t₀ x) : StrictWithin (u t₀) A S x :=
  HasFDerivAtFilter.of_isLittleO
    (h.comp_tendsto ((tendsto_const_nhds (x := t₀)).prodMk tendsto_id))

/-- Uniform strict differentiability passes to smaller sets. -/
theorem mono (h : UniformStrictWithin u A S t₀ x) (hS : S' ⊆ S) :
    UniformStrictWithin u A S' t₀ x :=
  Asymptotics.IsLittleO.mono h
    (prod_mono le_rfl (prod_mono (nhdsWithin_mono x hS) (nhdsWithin_mono x hS)))

/-- Families which agree near the point share strict differentials. -/
theorem congr (h : UniformStrictWithin u A S t₀ x)
    (he : ∀ᶠ q : T × E in 𝓝 t₀ ×ˢ 𝓝[S] x, v q.1 q.2 = u q.1 q.2) :
    UniformStrictWithin v A S t₀ x := by
  refine Asymptotics.IsLittleO.congr' h ?_ .rfl
  have h1 : Tendsto (fun q : T × E × E => (q.1, q.2.1)) (𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x))
      (𝓝 t₀ ×ˢ 𝓝[S] x) := tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have h2 : Tendsto (fun q : T × E × E => (q.1, q.2.2)) (𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x))
      (𝓝 t₀ ×ˢ 𝓝[S] x) := tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
  filter_upwards [h1.eventually he, h2.eventually he] with q hq hq'
  rw [hq, hq']

/-- A strictly differentiable map as a constant family. -/
theorem of_strictWithin {w : E → F} (h : StrictWithin w A S x) :
    UniformStrictWithin (fun _ : T => w) A S t₀ x :=
  h.isLittleO.comp_tendsto tendsto_snd

/-- The family of the sums of a map and the multiples of another one. -/
theorem add_smul {u w : E → F} (hu : StrictWithin u A S x) (hw : StrictWithin w B S x) (t₀ : I) :
    UniformStrictWithin (fun (t : I) y => u y + (t : ℝ) • w y) (A + (t₀ : ℝ) • B) S t₀ x := by
  have h1 : (fun q : I × E × E => (q.1 : ℝ) • (w q.2.1 - w q.2.2 - B (q.2.1 - q.2.2)))
      =o[𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x)] fun q => q.2.1 - q.2.2 := by
    refine ((Asymptotics.isBigO_of_le _ fun q => ?_).trans_isLittleO
      (hw.isLittleO.comp_tendsto tendsto_snd))
    rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) q.1.2.2
  have h2 : (fun q : I × E × E => ((q.1 : ℝ) - t₀) • B (q.2.1 - q.2.2))
      =o[𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x)] fun q => q.2.1 - q.2.2 := by
    have h3 : Tendsto (fun q : I × E × E => (q.1 : ℝ) - t₀) (𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x)) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 ((continuous_subtype_val.tendsto t₀).comp tendsto_fst)
    exact (((Asymptotics.isLittleO_one_iff ℝ).2 h3).smul_isBigO (B.isBigO_comp _ _)).congr_right
      fun q => one_smul ℝ _
  refine (((hu.isLittleO.comp_tendsto tendsto_snd).add h1).add h2).congr_left fun q => ?_
  simp only [Function.comp_apply, add_apply, smul_apply]
  module

/-- The chain rule with a map strictly differentiable at the image point. -/
theorem comp_strict {g : F → G} {B : F →L[ℝ] G} (h : UniformStrictWithin u A S t₀ x)
    (hc : Tendsto (fun q : T × E => u q.1 q.2) (𝓝 t₀ ×ˢ 𝓝[S] x) (𝓝 (u t₀ x)))
    (hg : HasStrictFDerivAt g B (u t₀ x)) :
    UniformStrictWithin (fun t y => g (u t y)) (B.comp A) S t₀ x := by
  have h1 : Tendsto (fun q : T × E × E => (u q.1 q.2.1, u q.1 q.2.2))
      (𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x)) (𝓝 (u t₀ x, u t₀ x)) := by
    rw [nhds_prod_eq]
    exact (hc.comp (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))).prodMk
      (hc.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))
  have h2 : (fun q : T × E × E => u q.1 q.2.1 - u q.1 q.2.2)
      =O[𝓝 t₀ ×ˢ (𝓝[S] x ×ˢ 𝓝[S] x)] fun q => q.2.1 - q.2.2 :=
    (h.isBigO.add (A.isBigO_comp _ _)).congr_left fun q => sub_add_cancel _ _
  refine (((hg.isLittleO.comp_tendsto h1).trans_isBigO h2).add
    ((B.isBigO_comp _ _).trans_isLittleO h)).congr_left fun q => ?_
  simp only [Function.comp_apply, map_sub, ContinuousLinearMap.comp_apply]
  abel

/-- The chain rule with a linear map of the argument. -/
theorem comp_clm {u : T → F → G} {A : F →L[ℝ] G} {S : Set F} {S' : Set E} (ℓ : E →L[ℝ] F)
    (h : UniformStrictWithin u A S t₀ (ℓ x)) (hS : MapsTo ℓ S' S) :
    UniformStrictWithin (fun t y => u t (ℓ y)) (A.comp ℓ) S' t₀ x := by
  have h1 : Tendsto ℓ (𝓝[S'] x) (𝓝[S] (ℓ x)) :=
    ℓ.continuous.continuousWithinAt.tendsto_nhdsWithin hS
  have h2 := h.comp_tendsto (tendsto_id.prodMap (h1.prodMap h1))
  refine (h2.trans_isBigO ((ℓ.isBigO_comp (fun q : T × E × E => q.2.1 - q.2.2) _).congr_left
    fun q => map_sub ℓ _ _)).congr_left fun q => ?_
  simp [map_sub]

end UniformStrictWithin

variable {M : Type*} [TopologicalSpace M] {𝔄 : Set (OpenPartialHomeomorph M F)}
  {K K' : SimplicialComplex ℝ E} {O O' : Set M} {h h' : E → M}

/-- An isotopy `P` of the space which moves only points of `O` carries the map `h` of the complex
`K` through maps of class `C¹` whose differentials on the faces depend continuously on the time,
too. -/
structure IsC1Isotopy (𝔄 : Set (OpenPartialHomeomorph M F)) (K : SimplicialComplex ℝ E)
    (O : Set M) (h : E → M) (P : I → M ≃ₜ M) : Prop where
  /-- The isotopy is continuous. -/
  continuous : Continuous fun z : I × M => P z.1 z.2
  /-- It begins with the identity. -/
  zero_apply : ∀ p, P 0 p = p
  /-- It moves only points of `O`. -/
  apply_of_notMem : ∀ t, ∀ p ∉ O, P t p = p
  /-- Its maps are of class `C¹`. -/
  isC1Complex : ∀ t, IsC1Complex 𝔄 K (P t ∘ h)
  /-- They are so uniformly in the time. -/
  strict : ∀ φ ∈ 𝔄, ∀ s ∈ K.faces, ∀ t, ∀ x ∈ convexHull ℝ (s : Set E), P t (h x) ∈ φ.source →
    ∃ A : E →L[ℝ] F,
      UniformStrictWithin (fun t y => φ (P t (h y))) A (convexHull ℝ (s : Set E)) t x

/-- Two maps of a complex joined by finitely many isotopies of class `C¹` which move only points of
`O`. -/
def IsC1Isotopic (𝔄 : Set (OpenPartialHomeomorph M F)) (K : SimplicialComplex ℝ E) (O : Set M) :
    (E → M) → (E → M) → Prop :=
  Relation.ReflTransGen fun h h' => ∃ P, IsC1Isotopy 𝔄 K O h P ∧ h' = P 1 ∘ h

/-- An isotopy of class `C¹` of a complex is one of each finite subdivision. -/
theorem IsC1Isotopy.of_isSubdivision {P : I → M ≃ₜ M} (hP : IsC1Isotopy 𝔄 K O h P)
    (hfin : K'.faces.Finite) (hsub : IsSubdivision K' K) : IsC1Isotopy 𝔄 K' O h P where
  continuous := hP.continuous
  zero_apply := hP.zero_apply
  apply_of_notMem := hP.apply_of_notMem
  isC1Complex t := (hP.isC1Complex t).of_isSubdivision hfin hsub
  strict φ hφ s hs t x hx hxφ := by
    obtain ⟨u, hu, hsu⟩ := hsub.exists_face s hs
    have hsu' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (u : Set E) :=
      convexHull_min hsu (convex_convexHull ℝ _)
    obtain ⟨A, hA⟩ := hP.strict φ hφ u hu t x (hsu' hx) hxφ
    exact ⟨A, hA.mono hsu'⟩

/-- An isotopy moves the points of the set in which it moves within this set. -/
theorem IsC1Isotopy.apply_mem_iff {P : I → M ≃ₜ M} (hP : IsC1Isotopy 𝔄 K O h P) (t : I) (p : M) :
    P t p ∈ O ↔ p ∈ O := by
  refine ⟨fun hp => by_contra fun hpO => hpO (hP.apply_of_notMem t p hpO ▸ hp), fun hp =>
    by_contra fun hpO => hpO ?_⟩
  rwa [(P t).injective (hP.apply_of_notMem t _ hpO)]

/-- An isotopy of one complex in some charts is one of another complex in other charts if, where
points move, the faces lie in faces and the charts are among the given ones. -/
theorem IsC1Isotopy.transfer {𝔅 : Set (OpenPartialHomeomorph M F)} {P : I → M ≃ₜ M}
    (hP : IsC1Isotopy 𝔅 K' O h P) (hO : IsClosed O) (hh : IsC1Complex 𝔄 K h)
    (hface : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ O →
      ∃ r ∈ K'.faces, (s : Set E) ⊆ convexHull ℝ (r : Set E))
    (hchart : ∀ φ ∈ 𝔄, ∀ p ∈ φ.source ∩ O, ∃ ψ ∈ 𝔅, p ∈ ψ.source ∧ (ψ : M → F) = φ) :
    IsC1Isotopy 𝔄 K O h P := by
  have hoff : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∉ O →
      h ⁻¹' Oᶜ ∈ 𝓝[convexHull ℝ (s : Set E)] x := fun s hs x hx hxO =>
    (hh.continuousOn.mono (K.convexHull_subset_space hs) x hx) (hO.isOpen_compl.mem_nhds hxO)
  refine ⟨hP.continuous, hP.zero_apply, hP.apply_of_notMem, fun t => ⟨hh.finite,
    (P t).injective.comp_injOn hh.injOn, (P t).continuous.comp_continuousOn hh.continuousOn,
    fun φ hφ s hs x hx hxφ => ?_⟩, fun φ hφ s hs t x hx hxφ => ?_⟩
  · by_cases hxO : h x ∈ O
    · obtain ⟨r, hr, hsr⟩ := hface s hs x hx hxO
      obtain ⟨ψ, hψ, hxψ, he⟩ := hchart φ hφ _ ⟨hxφ, (hP.apply_mem_iff t _).2 hxO⟩
      have hsr' := convexHull_min hsr (convex_convexHull ℝ _)
      obtain ⟨A, hA, hinj⟩ := (hP.isC1Complex t).strict ψ hψ r hr x (hsr' hx) hxψ
      exact ⟨A, he ▸ hA.mono hsr', fun w hw => hinj w
        (vectorSpan_convexHull (r : Set E) ▸ vectorSpan_mono ℝ hsr hw)⟩
    · rw [Function.comp_apply, hP.apply_of_notMem t _ hxO] at hxφ
      obtain ⟨A, hA, hinj⟩ := hh.strict φ hφ s hs x hx hxφ
      exact ⟨A, hA.congr_of_eqOn (hoff s hs x hx hxO) fun y hy =>
        congrArg φ (hP.apply_of_notMem t _ hy), hinj⟩
  · by_cases hxO : h x ∈ O
    · obtain ⟨r, hr, hsr⟩ := hface s hs x hx hxO
      obtain ⟨ψ, hψ, hxψ, he⟩ := hchart φ hφ _ ⟨hxφ, (hP.apply_mem_iff t _).2 hxO⟩
      have hsr' := convexHull_min hsr (convex_convexHull ℝ _)
      obtain ⟨A, hA⟩ := hP.strict ψ hψ r hr t x (hsr' hx) hxψ
      exact ⟨A, he ▸ hA.mono hsr'⟩
    · rw [hP.apply_of_notMem t _ hxO] at hxφ
      obtain ⟨A, hA, -⟩ := hh.strict φ hφ s hs x hx hxφ
      exact ⟨A, (UniformStrictWithin.of_strictWithin hA).congr
        ((tendsto_snd.eventually (hoff s hs x hx hxO)).mono fun q hq =>
          congrArg φ (hP.apply_of_notMem q.1 _ hq))⟩

/-- Isotopic maps of a complex are isotopic on each finite subdivision. -/
theorem IsC1Isotopic.of_isSubdivision (hh : IsC1Isotopic 𝔄 K O h h') (hfin : K'.faces.Finite)
    (hsub : IsSubdivision K' K) : IsC1Isotopic 𝔄 K' O h h' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨P, hP, he⟩ => ⟨P, hP.of_isSubdivision hfin hsub, he⟩) _ _ hh

/-- Isotopies which move only points of a set move only points of each larger one. -/
theorem IsC1Isotopic.mono (hh : IsC1Isotopic 𝔄 K O h h') (hO : O ⊆ O') :
    IsC1Isotopic 𝔄 K O' h h' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨P, hP, he⟩ =>
    ⟨P, { hP with apply_of_notMem := fun t p hp => hP.apply_of_notMem t p fun h => hp (hO h) },
      he⟩) _ _ hh

/-- A map isotopic to one of class `C¹` is of class `C¹`. -/
theorem IsC1Isotopic.isC1Complex (hh : IsC1Isotopic 𝔄 K O h h') (h₀ : IsC1Complex 𝔄 K h) :
    IsC1Complex 𝔄 K h' := by
  rcases hh.cases_tail with rfl | ⟨_, -, P, hP, rfl⟩
  exacts [h₀, hP.isC1Complex 1]

/-- Isotopic maps of one complex in some charts are isotopic on another complex in other charts if,
where points move, the faces lie in faces and the charts are among the given ones. -/
theorem IsC1Isotopic.transfer {𝔅 : Set (OpenPartialHomeomorph M F)}
    (hP : IsC1Isotopic 𝔅 K' O h h') (hO : IsClosed O) (hh : IsC1Complex 𝔄 K h)
    (hface : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ O →
      ∃ r ∈ K'.faces, (s : Set E) ⊆ convexHull ℝ (r : Set E))
    (hchart : ∀ φ ∈ 𝔄, ∀ p ∈ φ.source ∩ O, ∃ ψ ∈ 𝔅, p ∈ ψ.source ∧ (ψ : M → F) = φ) :
    IsC1Isotopic 𝔄 K O h h' := by
  suffices key : IsC1Isotopic 𝔄 K O h h' ∧ ∀ x, h' x ∈ O ↔ h x ∈ O from key.1
  induction hP with
  | refl => exact ⟨.refl, fun x => .rfl⟩
  | tail _ hP ih =>
    obtain ⟨P, hP, rfl⟩ := hP
    exact ⟨ih.1.tail ⟨P, hP.transfer hO (ih.1.isC1Complex hh)
      (fun s hs x hx hxO => hface s hs x hx ((ih.2 x).1 hxO)) hchart, rfl⟩,
      fun x => (hP.apply_mem_iff 1 _).trans (ih.2 x)⟩

/-- A small displacement in a chart which is strictly differentiable along the faces is the end of
an isotopy of class `C¹`. -/
theorem IsC1Complex.isC1Isotopic_displace [T2Space M] [CompleteSpace F] (hat : IsC1Atlas 𝔄)
    (hh : IsC1Complex 𝔄 K h) {φ : OpenPartialHomeomorph M F} (hφ : φ ∈ 𝔄)
    {A : Set F} (hA : IsCompact A) (hAt : A ⊆ φ.target) (hAO : φ.symm '' A ⊆ O) {D : F → F}
    {δ : ℝ≥0} (hD : LipschitzWith δ D) (hδ : δ < 1) (hzero : ∀ q ∉ A, D q = 0) {Ψ : M ≃ₜ M}
    (hΨid : ∀ p ∉ φ.symm '' A, Ψ p = p)
    (hΨ : ∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = φ p + D (φ p))
    (hreg : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ φ.source → φ (h x) ∈ A →
      ∃ B : E →L[ℝ] F, StrictWithin (fun y => D (φ (h y))) B (convexHull ℝ (s : Set E)) x) :
    IsC1Isotopic 𝔄 K O h (Ψ ∘ h) := by
  obtain ⟨P, hPc, hPid, hP⟩ := exists_isotopy_of_displacement φ hA hAt hD hδ hzero
  have hcl : IsClosed (φ.symm '' A) :=
    (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
  have hfix : ∀ p ∉ φ.source, p ∉ φ.symm '' A := fun p hp ⟨a, ha, hap⟩ =>
    hp (hap ▸ φ.map_target (hAt ha))
  have hle : ∀ t : I, LipschitzWith δ fun q => (t : ℝ) • D q := fun t =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hD.norm_sub_le a b)
  refine .single ⟨P, ⟨hPc, fun p => ?_, fun t p hp => hPid t p fun h => hp (hAO h), fun t => ?_,
    fun ψ hψ s hs t x hx hxψ => ?_⟩, funext fun x => ?_⟩
  · by_cases hp : p ∈ φ.source
    · refine φ.injOn (hP 0 p hp).1 hp ?_
      rw [(hP 0 p hp).2]
      simp
    · exact hPid 0 p (hfix p hp)
  · refine hh.displace hat hφ hA hAt (hle t) hδ (fun q hq => by rw [hzero q hq, smul_zero]) (hPid t)
      (hP t) fun s hs x hx hxs hxA => ?_
    obtain ⟨B, hB⟩ := hreg s hs x hx hxs hxA
    exact ⟨(t : ℝ) • B, HasFDerivAtFilter.const_smul hB (t : ℝ)⟩
  · have hhc : ContinuousWithinAt h (convexHull ℝ (s : Set E)) x :=
      (hh.continuousOn.mono (K.convexHull_subset_space hs)) x hx
    by_cases hxs : h x ∈ φ.source
    · obtain ⟨A', hA', -⟩ := hh.strict φ hφ s hs x hx hxs
      have hsrc : ∀ᶠ q : I × E in 𝓝 t ×ˢ 𝓝[convexHull ℝ (s : Set E)] x, h q.2 ∈ φ.source :=
        tendsto_snd.eventually (hhc.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hxs))
      obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] F,
          StrictWithin (fun y => D (φ (h y))) B (convexHull ℝ (s : Set E)) x := by
        by_cases hxA : φ (h x) ∈ A
        · exact hreg s hs x hx hxs hxA
        · exact ⟨0, (StrictWithin.const 0 _ x).congr_of_eqOn
            ((hA'.continuousWithinAt hx).preimage_mem_nhdsWithin
              (hA.isClosed.isOpen_compl.mem_nhds hxA)) fun y hy => hzero _ hy⟩
      have h1 : UniformStrictWithin (fun (t : I) y => φ (P t (h y))) (A' + (t : ℝ) • B)
          (convexHull ℝ (s : Set E)) t x :=
        (UniformStrictWithin.add_smul hA' hB t).congr (hsrc.mono fun q hq => (hP q.1 _ hq).2)
      have h2 : Tendsto (fun q : I × E => P q.1 (h q.2)) (𝓝 t ×ˢ 𝓝[convexHull ℝ (s : Set E)] x)
          (𝓝 (P t (h x))) := by
        have := (hPc.tendsto (t, h x)).comp
          ((tendsto_fst (f := 𝓝 t) (g := 𝓝[convexHull ℝ (s : Set E)] x)).prodMk_nhds
            (hhc.tendsto.comp tendsto_snd))
        exact this
      obtain ⟨C, hC, -⟩ := hat.strict_change φ hφ ψ hψ _ (hP t _ hxs).1 hxψ
      refine ⟨C.comp (A' + (t : ℝ) • B), (h1.comp_strict
        ((φ.continuousAt (hP t _ hxs).1).tendsto.comp h2) hC).congr (hsrc.mono fun q hq => ?_)⟩
      simp only [Function.comp_apply, φ.left_inv (hP q.1 _ hq).1]
    · obtain ⟨A', hA', -⟩ := hh.strict ψ hψ s hs x hx (by rwa [hPid t _ (hfix _ hxs)] at hxψ)
      refine ⟨A', (UniformStrictWithin.of_strictWithin hA').congr ?_⟩
      filter_upwards [tendsto_snd.eventually
        (hhc.preimage_mem_nhdsWithin (hcl.isOpen_compl.mem_nhds (hfix _ hxs)))] with q hq
      rw [hPid q.1 _ hq]
  · by_cases hx : h x ∈ φ.source
    · refine φ.injOn (hΨ _ hx).1 (hP 1 _ hx).1 ?_
      simp only [Function.comp_apply, (hΨ _ hx).2, (hP 1 _ hx).2, Set.Icc.coe_one, one_smul]
    · exact (hΨid _ (hfix _ hx)).trans (hPid 1 _ (hfix _ hx)).symm

end Canon
