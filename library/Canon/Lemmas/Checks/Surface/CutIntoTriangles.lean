import Canon.Lemmas.Checks.Surface.PositiveTriangle
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.Surface.IdealRealization.FaceStep
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Teichmuller.Penner.IsotopyEdge
import Canon.Teichmuller.IdealArc

/-!
# Cutting a surface into triangles along arcs

An ideal triangulation of a punctured surface is given by ideal triangles that are glued along their
sides.  It can also be given by its edges alone: a finite family of disjoint simple arcs between
punctures such that each component of the complement is a triangle.  This file proves that the two
forms agree.

* `Checks.CutIntoTriangles.CutsIntoTriangles`: the families of arcs.
* `Checks.CutIntoTriangles.exists_range_edgeSet_iff`: they are the families of the edges of ideal
  triangulations.
* `Checks.CutIntoTriangles.isIdealTriangulation_iff_cutIntoTriangles`: ideal triangulations up to
  isotopy are the sets of the classes of such arcs.
-/

open Filter Set Topology Surface Checks.MapSign Checks.PositiveTriangle
open scoped Manifold ContDiff

noncomputable section

namespace Checks.CutIntoTriangles

section Arc

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

variable (I) in
include I in
/-- An arc in a surface has no interior. -/
theorem dense_compl_range [T2Space M] {γ : C(unitInterval, M)} (hγ : InjOn γ (Ioo 0 1)) :
    Dense (range γ)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  set Ψ := Manifold.planarChart I p
  have hpΨ : p ∈ Ψ.source := mem_source p
  -- a point of the interior that is no end of the arc
  obtain ⟨z₀, ⟨hz₀, hz₀W⟩⟩ :
      ∃ z₀, z₀ ∈ Ψ.target ∩ Ψ.symm ⁻¹' (interior (range γ) \ {γ 0, γ 1}) := by
    have hT : Ψ.target ∩ Ψ.symm ⁻¹' interior (range γ) ∈ 𝓝 (Ψ p) :=
      (Ψ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
        ⟨Ψ.map_source hpΨ, by rw [mem_preimage, Ψ.left_inv hpΨ]; exact hp⟩
    have hinf := (infinite_of_mem_nhds _ hT).image (Ψ.symm.injOn.mono inter_subset_left)
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hinf.exists_notMem_finite (toFinite {γ 0, γ 1})
    exact ⟨z, hz.1, hz.2, hz'⟩
  have hopen : IsOpen (Ψ.target ∩ Ψ.symm ⁻¹' (interior (range γ) \ {γ 0, γ 1})) :=
    Ψ.isOpen_inter_preimage_symm (isOpen_interior.sdiff (toFinite {γ 0, γ 1}).isClosed)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z₀ ⟨hz₀, hz₀W⟩
  -- a small circle
  have hmem : ∀ z : Metric.sphere (0 : ℂ) 1, z₀ + (r / 2 : ℝ) * (z : ℂ) ∈
      Ψ.target ∩ Ψ.symm ⁻¹' (interior (range γ) \ {γ 0, γ 1}) := fun z => by
    refine hball ?_
    have hz : ‖(z : ℂ)‖ = 1 := by simp
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  let c : Metric.sphere (0 : ℂ) 1 → M := fun z => Ψ.symm (z₀ + (r / 2 : ℝ) * (z : ℂ))
  have hc : Continuous c := by
    refine Ψ.symm.continuousOn.comp_continuous ?_ fun z => (hmem z).1
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hci : Function.Injective c := fun z w h => by
    have := Ψ.symm.injOn (hmem z).1 (hmem w).1 h
    have h2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hr).ne'
    exact Subtype.ext (mul_left_cancel₀ h2 (add_left_cancel this))
  have hex : ∀ z, ∃ t, γ t = c z := fun z => (interior_subset (hmem z).2.1 : c z ∈ range γ)
  choose f hf using hex
  have hend : ∀ z t, γ t = c z → t ∈ Ioo (0 : unitInterval) 1 := fun z t h => by
    refine ⟨unitInterval.pos_iff_ne_zero.2 fun e => ?_,
      unitInterval.lt_one_iff_ne_one.2 fun e => ?_⟩
    · exact (hmem z).2.2 (Or.inl (by rw [← e]; exact h.symm))
    · exact (hmem z).2.2 (Or.inr (by rw [← e]; exact h.symm))
  have hfc : Continuous f := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have : f ⁻¹' C = c ⁻¹' (γ '' C) := by
      ext z
      constructor
      · exact fun h => ⟨f z, h, hf z⟩
      · rintro ⟨t, ht, h⟩
        have : f z = t := hγ (hend z _ (hf z)) (hend z t h) ((hf z).trans h.symm)
        rw [mem_preimage, this]
        exact ht
    rw [this]
    exact (hC.isCompact.image γ.continuous).isClosed.preimage hc
  refine Complex.not_injective_of_sphere_to_real (continuous_subtype_val.comp hfc)
    fun z w h => hci ?_
  rw [← hf z, ← hf w, Subtype.ext h]

end Arc

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The path `γ` runs once along the subset `A` of the surface, from puncture to puncture. -/
def RunsAlong (ι : S → Sbar) (γ : C(unitInterval, Sbar)) (A : Set S) : Prop :=
  γ 0 ∉ range ι ∧ γ 1 ∉ range ι ∧ InjOn γ (Ioo 0 1) ∧ γ '' Ioo 0 1 = ι '' A

/-- The subset `U` of the surface is an open triangle whose three sides belong to the family `X`:
a closed triangle can be mapped onto its closure so that its interior goes injectively onto `U` and
its sides run along members of `X`. -/
def IsTriangle (ι : S → Sbar) (X : Set (Set S)) (U : Set S) : Prop :=
  ∃ φ : C(stdSimplex ℝ (Fin 3), Sbar), InjOn φ {x | ∀ i, 0 < x i} ∧
    φ '' {x | ∀ i, 0 < x i} = ι '' U ∧ ∀ k, ∃ A ∈ X, RunsAlong ι (φ.comp (closedSide k)) A

/-- A finite family `X` of disjoint simple arcs between punctures such that each component of the
complement is a triangle. -/
structure CutsIntoTriangles (ι : S → Sbar) (X : Set (Set S)) : Prop where
  finite : X.Finite
  arc : ∀ A ∈ X, ∃ γ, RunsAlong ι γ A
  disjoint : X.PairwiseDisjoint id
  triangle : ∀ s ∈ (⋃₀ X)ᶜ, IsTriangle ι X (connectedComponentIn (⋃₀ X)ᶜ s)

section Core

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {ι : S → M} {X : Set (Set S)}

/-- The triangles cover the surface, the arcs included. -/
theorem CutsIntoTriangles.mem_closure (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
    [IsManifold I 1 M] [BoundarylessManifold I M] (hι : IsOpenEmbedding ι)
    (h : CutsIntoTriangles ι X) (s : S) : ι s ∈ closure (ι '' (⋃₀ X)ᶜ) := by
  have : Finite X := h.finite
  choose γ hγ using fun A : X => h.arc A A.2
  have hd : Dense (⋂ A : X, (range (γ A))ᶜ) :=
    dense_iInter_of_isOpen (fun A => (isCompact_range (γ A).continuous).isClosed.isOpen_compl)
      fun A => dense_compl_range I (hγ A).2.2.1
  rw [mem_closure_iff]
  intro W hW hs
  obtain ⟨_, ⟨hyW, t, rfl⟩, hy⟩ :=
    hd.inter_open_nonempty _ (hW.inter hι.isOpen_range) ⟨ι s, hs, mem_range_self s⟩
  refine ⟨ι t, hyW, t, fun ⟨A, hA, ht⟩ => ?_, rfl⟩
  have : ι t ∈ γ ⟨A, hA⟩ '' Ioo 0 1 := by
    rw [(hγ ⟨A, hA⟩).2.2.2]
    exact mem_image_of_mem ι ht
  exact mem_iInter.1 hy ⟨A, hA⟩ (image_subset_range _ _ this)

omit [CompactSpace M] in
/-- A triangle of the cut surface gets its positive parametrisation. -/
theorem IsTriangle.exists_isPositive (o : Manifold.Orientation I M) (hι : IsOpenEmbedding ι)
    {γ : X → C(unitInterval, M)} (hγ : ∀ A : X, RunsAlong ι (γ A) A) {U : Set S}
    (hU : U ⊆ (⋃₀ X)ᶜ) (hT : IsTriangle ι X U) :
    ∃ (φ : C(stdSimplex ℝ (Fin 3), M)) (θ : idealTriangle ≃ₜ idealTriangle) (side : Fin 3 → X)
      (b : Fin 3 → Bool), (∀ k, φ (closedSide k 0) ∉ range ι) ∧
      (fun x => φ (toSimplex (θ x))) '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i} = ι '' U ∧
      IsPositive o γ (fun x => φ (toSimplex (θ x))) side b := by
  obtain ⟨φ, hφi, hφU, hφs⟩ := hT
  choose A hAX hA using hφs
  have hsub : ∀ B : X, γ B '' Ioo 0 1 ⊆ range ι := fun B => by
    rw [(hγ B).2.2.2]
    exact image_subset_range _ _
  obtain ⟨θ, side, b, hpos, hP⟩ := Checks.PositiveTriangle.exists_isPositive o
    (fun B => (hγ B).2.2.1) hφi
    (fun x hx B hxB => by
      have h1 : φ x ∈ ι '' U := hφU ▸ mem_image_of_mem φ hx
      rw [(hγ B).2.2.2] at hxB
      obtain ⟨u, hu, hux⟩ := h1
      obtain ⟨a, ha, hax⟩ := hxB
      rw [← hι.injective (hux.trans hax.symm)] at ha
      exact hU hu ⟨B, B.2, ha⟩)
    (side := fun k => ⟨A k, hAX k⟩) (fun k => (hA k).2.2.1)
    (fun k => (hA k).2.2.2.trans (hγ ⟨A k, hAX k⟩).2.2.2.symm)
    (fun k hk => (hA k).1 (hsub _ hk)) (fun k hk => (hA k).2.1 (hsub _ hk))
  refine ⟨φ, θ, side, b, fun k => (hA k).1, ?_, hP⟩
  rw [← hφU]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toSimplex (θ x), (hpos x).2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x : Fin 3 → ℝ) ∈ idealTriangle := by
      refine mem_idealTriangle_iff.2 ⟨fun i => (hx i).le, (stdSimplex_coords x).2.2.2, fun i => ?_⟩
      obtain ⟨-, -, -, hs⟩ := stdSimplex_coords x
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      fin_cases i
      · exact ne_of_lt (by simp only [Fin.zero_eta]; linarith)
      · exact ne_of_lt (by simp only [Fin.mk_one]; linarith)
      · exact ne_of_lt (by simp only [Fin.reduceFinMk]; linarith)
    refine ⟨θ.symm ⟨x, hx'⟩, (hpos _).1 ?_, ?_⟩
    · rw [θ.apply_symm_apply]
      exact hx
    · simp only [θ.apply_symm_apply]
      rfl

/-- Two signs that differ from a third one agree. -/
theorem bool_eq : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide

omit [CompactSpace M] in
/-- **Gluing positive triangles.**  Positive triangles with disjoint interiors, whose sides run
along disjoint arcs and which cover the surface but for a thin set, are the faces of an ideal
triangulation with these arcs as edges. -/
theorem exists_triangulation {F E : Type*} [Finite E] {o : Manifold.Orientation I M}
    (hι : IsOpenEmbedding ι) {γ : E → C(unitInterval, M)} {A : E → Set S}
    (hγ : ∀ e, RunsAlong ι (γ e) (A e)) (hA : Pairwise (Function.onFun Disjoint A))
    {U : F → Set S} (hU : Pairwise (Function.onFun Disjoint U))
    {φ : F → C(stdSimplex ℝ (Fin 3), M)} {θ : F → idealTriangle ≃ₜ idealTriangle}
    {side : F → Fin 3 → E} {b : F → Fin 3 → Bool}
    (hcorner : ∀ f k, φ f (closedSide k 0) ∉ range ι)
    (himg : ∀ f, (fun x => φ f (toSimplex (θ f x))) '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i} = ι '' U f)
    (hpos : ∀ f, IsPositive o γ (fun x => φ f (toSimplex (θ f x))) (side f) (b f))
    (hcover : ∀ s, ι s ∈ closure (ι '' ⋃ f, U f)) :
    ∃ T : IdealTriangulation S F E, ∀ e, T.edgeSet e = A e := by
  set χ : F → idealTriangle → M := fun f x => φ f (toSimplex (θ f x)) with hχ
  have hγi := fun e => (hγ e).2.2.1
  have harc : ∀ e e' y, y ∈ γ e '' Ioo 0 1 → y ∈ γ e' '' Ioo 0 1 → e = e' := by
    intro e e' y h h'
    rw [(hγ e).2.2.2] at h
    rw [(hγ e').2.2.2] at h'
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨s', hs', hss⟩ := h'
    by_contra hne
    exact disjoint_left.1 (hA hne) hs (hι.injective hss ▸ hs')
  have hside : ∀ (x : idealTriangle) k, (x : Fin 3 → ℝ) (k + 2) = 0 →
      ∃ t ∈ Ioo (0 : unitInterval) 1, (t : ℝ) = (x : Fin 3 → ℝ) (k + 1) ∧
        (x : Fin 3 → ℝ) = sideAt k t := fun x k h =>
    ⟨⟨_, idealTriangle_nonneg x.2 (k + 1), (idealTriangle_lt_one x.2 (k + 1)).le⟩,
      ⟨(idealTriangle_pos_of_side x.2 h).2, idealTriangle_lt_one x.2 (k + 1)⟩, rfl, eq_sideAt x.2 h⟩
  have hcases : ∀ x : idealTriangle,
      (∀ i, 0 < (x : Fin 3 → ℝ) i) ∨ ∃ k, (x : Fin 3 → ℝ) (k + 2) = 0 := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, hi⟩, hk⟩ := hcon
    refine hk (i + 1) ?_
    rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
    exact le_antisymm hi (idealTriangle_nonneg x.2 i)
  have hopen : ∀ f g (x y : idealTriangle), (∀ i, 0 < (x : Fin 3 → ℝ) i) →
      (∀ i, 0 < (y : Fin 3 → ℝ) i) → χ f x = χ g y → f = g ∧ x = y := by
    intro f g x y hx hy hxy
    have h1 : χ f x ∈ ι '' U f := himg f ▸ mem_image_of_mem _ hx
    have h2 : χ g y ∈ ι '' U g := himg g ▸ mem_image_of_mem _ hy
    obtain ⟨s, hs, hsx⟩ := h1
    obtain ⟨s', hs', hsy⟩ := h2
    have hfg : f = g := by
      by_contra hne
      exact disjoint_left.1 (hU hne) hs (hι.injective (hsx.trans (hxy.trans hsy.symm)) ▸ hs')
    subst hfg
    exact ⟨rfl, (hpos f).injOn hx hy hxy⟩
  have hbits : Function.Injective fun p : F × Fin 3 => (side p.1 p.2, b p.1 p.2) := by
    rintro ⟨f, k⟩ ⟨g, l⟩ h
    by_contra hne
    refine (hpos f).false_of_same (hpos g) hγi (k := k) (l := l) (congrArg Prod.fst h)
      (congrArg Prod.snd h) fun x y hx hy hxy => ?_
    obtain ⟨rfl, rfl⟩ := hopen f g x y hx hy hxy
    exact ⟨rfl, fun e => hne (by rw [e])⟩
  have hfin : Finite F := Finite.of_injective (fun f => (side f 0, b f 0)) fun f g h =>
    congrArg Prod.fst (hbits (a₁ := (f, 0)) (a₂ := (g, 0)) h)
  have hmem : ∀ f x, χ f x ∈ range ι := by
    intro f x
    rcases hcases x with hx | ⟨k, hk⟩
    · have : χ f x ∈ ι '' U f := himg f ▸ mem_image_of_mem _ hx
      exact image_subset_range _ _ this
    · obtain ⟨t, ht, -, hx⟩ := hside x k hk
      have : χ f x ∈ ι '' A (side f k) := by
        rw [← (hγ _).2.2.2]
        exact ⟨_, turn_mem ht, ((hpos f).side k t x hx).symm⟩
      exact image_subset_range _ _ this
  have hlabel : ∀ f x e, χ f x ∈ γ e '' Ioo 0 1 →
      ∃ k, side f k = e ∧ (x : Fin 3 → ℝ) (k + 2) = 0 := by
    intro f x e h
    rcases hcases x with hx | ⟨k, hk⟩
    · exact absurd h ((hpos f).off x hx e)
    · obtain ⟨t, ht, -, hx⟩ := hside x k hk
      exact ⟨k, harc _ _ _ ⟨_, turn_mem ht, ((hpos f).side k t x hx).symm⟩ h, hk⟩
  -- the triangles cover the surface
  have hcov : ∀ s, ∃ f x, χ f x = ι s := by
    intro s
    have hcl : IsClosed (⋃ f, range (φ f)) :=
      isClosed_iUnion_of_finite fun f => (isCompact_range (φ f).continuous).isClosed
    have hs : ι s ∈ ⋃ f, range (φ f) := by
      refine closure_minimal ?_ hcl (hcover s)
      rintro _ ⟨s', hs', rfl⟩
      obtain ⟨f, hf⟩ := mem_iUnion.1 hs'
      have : ι s' ∈ ι '' U f := mem_image_of_mem ι hf
      rw [← himg f] at this
      obtain ⟨x, -, hx⟩ := this
      exact mem_iUnion.2 ⟨f, _, hx⟩
    obtain ⟨f, x, hx⟩ := mem_iUnion.1 hs
    have hn : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
      rintro ⟨i, hi⟩
      refine hcorner f i ⟨s, ?_⟩
      rw [← hx, eq_triangleCorner hi]
      refine congrArg (φ f) (eq_triangleCorner ?_).symm
      show sideAt i ((0 : unitInterval) : ℝ) i = 1
      rw [sideAt_self]
      simp
    refine ⟨f, (θ f).symm (ofSimplex x hn), ?_⟩
    simp only [hχ, (θ f).apply_symm_apply, toSimplex_ofSimplex, hx]
  -- the gluing
  have hker : ∀ p q : (_ : F) × idealTriangle,
      χ p.1 p.2 = χ q.1 q.2 ↔ p = q ∨ SideGlued side p q := by
    rintro ⟨f, x⟩ ⟨g, y⟩
    constructor
    · intro h
      rcases hcases x with hx | ⟨k, hk⟩
      · rcases hcases y with hy | ⟨l, hl⟩
        · obtain ⟨rfl, rfl⟩ := hopen f g x y hx hy h
          exact Or.inl rfl
        · obtain ⟨t, ht, -, hy⟩ := hside y l hl
          exact absurd ⟨_, turn_mem ht, (h.trans ((hpos g).side l t y hy)).symm⟩
            ((hpos f).off x hx _)
      · obtain ⟨t, ht, htx, hx⟩ := hside x k hk
        have hxa := (hpos f).side k t x hx
        obtain ⟨l, hl, hly⟩ := hlabel g y (side f k) ⟨_, turn_mem ht, (h.symm.trans hxa).symm⟩
        obtain ⟨s, hs, hsy, hy⟩ := hside y l hly
        have hya := (hpos g).side l s y hy
        rw [hl] at hya
        have hts : turn (b f k) t = turn (b g l) s :=
          hγi _ (turn_mem ht) (turn_mem hs) (hxa.symm.trans (h.trans hya))
        by_cases hfk : (f, k) = (g, l)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfk
          rw [turn_injective _ hts] at hx
          exact Or.inl (congrArg (Sigma.mk f) (Subtype.ext (hx.trans hy.symm)))
        · have hb : b f k ≠ b g l := fun e => hfk (hbits (Prod.ext hl.symm e))
          have hst : (s : ℝ) = 1 - t := by
            revert hts hb
            cases b f k <;> cases b g l <;> intro hts hb
            · exact absurd rfl hb
            · exact (congrArg Subtype.val hts).symm
            · have : (t : ℝ) = 1 - s := congrArg Subtype.val hts
              linarith
            · exact absurd rfl hb
          refine Or.inr ⟨k, l, hfk, hl.symm, hk, hly, ?_, ?_⟩
          · show (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1)
            rw [hy, hx, sideAt_self, sideAt_add_one, hst]
            ring
          · show (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k
            rw [hy, hx, sideAt_self, sideAt_add_one, hst]
    · rintro (h | ⟨k, l, hne, hs, hk, hl, h1, h2⟩)
      · cases h
        rfl
      · obtain ⟨t, ht, htx, hx⟩ := hside x k hk
        obtain ⟨s, hs', hsy, hy⟩ := hside y l hl
        have hb : b f k ≠ b g l := fun e => hne (hbits (Prod.ext hs e))
        have hst : (s : ℝ) = 1 - t := by
          have h2' : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k := h2
          rw [hy, hx, sideAt_self, sideAt_add_one] at h2'
          exact h2'
        have hs2 : side f k = side g l := hs
        refine ((hpos f).side k t x hx).trans (Eq.trans ?_ ((hpos g).side l s y hy).symm)
        rw [hs2]
        congr 1
        revert hb
        cases b f k <;> cases b g l <;> intro hb
        · exact absurd rfl hb
        · exact Subtype.ext hst.symm
        · refine Subtype.ext ?_
          show (t : ℝ) = 1 - s
          linarith
        · exact absurd rfl hb
  -- the quotient map
  have hV : ∀ f (x : stdSimplex ℝ (Fin 3)), φ f x ∈ (range ι)ᶜ ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
    intro f x
    constructor
    · intro hx
      by_contra hn
      refine hx ?_
      have := hmem f ((θ f).symm (ofSimplex x hn))
      simpa only [hχ, (θ f).apply_symm_apply, toSimplex_ofSimplex] using this
    · rintro ⟨i, hi⟩ hx
      refine hcorner f i ?_
      rw [eq_triangleCorner hi] at hx
      convert hx
      refine eq_triangleCorner ?_
      show sideAt i ((0 : unitInterval) : ℝ) i = 1
      rw [sideAt_self]
      simp
  let g₀ : (_ : F) × idealTriangle → ((range ι)ᶜᶜ : Set M) := fun p =>
    ⟨φ p.1 (toSimplex p.2), fun h => not_exists_toSimplex_eq_one p.2 ((hV _ _).1 h)⟩
  have hg₀ : IsQuotientMap g₀ := isQuotientMap_of_closed (range ι)ᶜ (fun f => φ f)
    (fun f => (φ f).continuous) (fun y hy => by
      obtain ⟨s, rfl⟩ := not_not.1 hy
      obtain ⟨f, x, hx⟩ := hcov s
      exact ⟨f, _, hx⟩) hV g₀ fun _ => rfl
  let Θ : (_ : F) × idealTriangle ≃ₜ (_ : F) × idealTriangle :=
    { Equiv.sigmaCongrRight fun f => (θ f).toEquiv with
      continuous_toFun := continuous_sigma fun f => continuous_sigmaMk.comp (θ f).continuous
      continuous_invFun := continuous_sigma fun f => continuous_sigmaMk.comp (θ f).symm.continuous }
  let e : ((range ι)ᶜᶜ : Set M) ≃ₜ S :=
    (Homeomorph.setCongr (compl_compl _)).trans hι.isEmbedding.toHomeomorph.symm
  have he : ∀ y, ι (e y) = y := fun y =>
    congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hg : IsQuotientMap fun p => e (g₀ (Θ p)) :=
    (e.isQuotientMap.comp hg₀).comp Θ.isQuotientMap
  have hgι : ∀ p, ι (e (g₀ (Θ p))) = χ p.1 p.2 := fun p => he _
  let T : IdealTriangulation S F E :=
    { side := side
      finite_faces := hfin
      side_surjective := fun a => by
        obtain ⟨s, -, hs⟩ : γ a ⟨1 / 2, by norm_num, by norm_num⟩ ∈ ι '' A a := by
          rw [← (hγ a).2.2.2]
          refine mem_image_of_mem _ ⟨?_, ?_⟩
          · show (0 : ℝ) < 1 / 2
            norm_num
          · show (1 / 2 : ℝ) < 1
            norm_num
        obtain ⟨f, x, hx⟩ := hcov s
        obtain ⟨k, hk, -⟩ := hlabel f x a ⟨_, ⟨show (0 : ℝ) < 1 / 2 by norm_num,
          show (1 / 2 : ℝ) < 1 by norm_num⟩, (hx.trans hs).symm⟩
        exact ⟨f, k, hk⟩
      side_le_two := fun p q r hpq hqr => by
        by_cases h1 : b p.1 p.2 = b q.1 q.2
        · exact Or.inl (hbits (Prod.ext hpq h1))
        · by_cases h2 : b q.1 q.2 = b r.1 r.2
          · exact Or.inr (Or.inl (hbits (Prod.ext hqr h2)))
          · exact Or.inr (Or.inr (hbits (Prod.ext (hpq.trans hqr)
              (bool_eq _ _ _ h1 h2))))
      toHomeomorph := IdealRealization.homeomorphOfIsQuotientMap _ hg fun p q => by
        rw [← hker, ← hgι, ← hgι, hι.injective.eq_iff] }
  have hT : ∀ f x, ι (T.faceMap f x) = χ f x := fun f x => hgι ⟨f, x⟩
  refine ⟨T, fun a => ?_⟩
  ext s
  constructor
  · rintro ⟨f, k, x, rfl, hk, rfl⟩
    obtain ⟨t, ht, -, hx⟩ := hside x k hk
    have h1 : ι (T.faceMap f x) ∈ ι '' A (side f k) := by
      rw [← (hγ _).2.2.2, hT]
      exact ⟨_, turn_mem ht, ((hpos f).side k t x hx).symm⟩
    exact (hι.injective.mem_set_image).1 h1
  · intro hs
    obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
    have h1 : ι (T.faceMap f x) ∈ γ a '' Ioo 0 1 := by
      rw [(hγ a).2.2.2]
      exact mem_image_of_mem ι hs
    rw [hT] at h1
    obtain ⟨k, hk, hx⟩ := hlabel f x a h1
    exact ⟨f, k, x, hk, hx, rfl⟩

/-- Arcs that cut an oriented surface into triangles are the edges of an ideal triangulation. -/
theorem CutsIntoTriangles.exists_range_edgeSet (o : Manifold.Orientation I M)
    (hι : IsOpenEmbedding ι) (h : CutsIntoTriangles ι X) :
    ∃ (F E : Type) (T : IdealTriangulation S F E), range T.edgeSet = X := by
  have : Finite X := h.finite
  choose γ hγ using fun A : X => h.arc A A.2
  let F := {U : Set S // ∃ s ∈ (⋃₀ X)ᶜ, connectedComponentIn (⋃₀ X)ᶜ s = U}
  have hF : ∀ U : F, U.1 ⊆ (⋃₀ X)ᶜ ∧ IsTriangle ι X U.1 := by
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨connectedComponentIn_subset _ _, h.triangle s hs⟩
  choose φ θ side b hcorner himg hpos using fun U : F =>
    (hF U).2.exists_isPositive o hι hγ (hF U).1
  have hdis : Pairwise (Function.onFun Disjoint fun U : F => U.1) := by
    rintro ⟨_, s, hs, rfl⟩ ⟨_, t, ht, rfl⟩ hne
    refine disjoint_left.2 fun x hx hx' => hne (Subtype.ext ?_)
    exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  obtain ⟨T, hT⟩ := exists_triangulation hι hγ
    (fun A B hAB => h.disjoint A.2 B.2 fun e => hAB (Subtype.ext e)) hdis hcorner himg hpos
    fun s => by
      refine closure_mono (image_mono fun t ht => ?_) (h.mem_closure I hι s)
      exact mem_iUnion.2 ⟨⟨_, t, ht, rfl⟩, mem_connectedComponentIn ht⟩
  have := T.finite_faces
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨n, ⟨η⟩⟩ := Finite.exists_equiv_fin X
  refine ⟨Fin m, Fin n, T.reindexBoth ε.symm η.symm, ?_⟩
  ext A
  constructor
  · rintro ⟨i, rfl⟩
    rw [IdealTriangulation.reindexBoth_edgeSet, hT]
    exact (η.symm i).2
  · intro hA
    refine ⟨η ⟨A, hA⟩, ?_⟩
    rw [IdealTriangulation.reindexBoth_edgeSet, hT, η.symm_apply_apply]

end Core

/-! ### The edges of an ideal triangulation -/

section Edges

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {ι : S → K} {F E : Type*}

/-- The ideal triangle is dense in the closed triangle. -/
theorem isDenseInducing_toSimplex :
    IsDenseInducing (toSimplex : idealTriangle → stdSimplex ℝ (Fin 3)) := by
  refine ⟨isOpenEmbedding_toSimplex.isInducing, fun y => ?_⟩
  by_cases hy : ∃ i, (y : Fin 3 → ℝ) i = 1
  · obtain ⟨i, hi⟩ := hy
    have h0 : (0 : unitInterval) ∈ closure (Ioo (0 : unitInterval) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have := map_mem_closure (t := range toSimplex) (closedSide i).continuous h0 fun t ht =>
      ⟨⟨sideAt i t, sideAt_mem i ht.1 ht.2⟩, rfl⟩
    convert this
    rw [eq_triangleCorner hi]
    refine (eq_triangleCorner ?_).symm
    show sideAt i ((0 : unitInterval) : ℝ) i = 1
    rw [sideAt_self]
    simp
  · exact subset_closure ⟨ofSimplex y hy, rfl⟩

/-- The map of a face extends to the closed triangle, with the corners at punctures. -/
theorem exists_closedFace (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (T : IdealTriangulation S F E) (f : F) :
    ∃ φ : C(stdSimplex ℝ (Fin 3), K), (∀ x, φ (toSimplex x) = ι (T.faceMap f x)) ∧
      ∀ x : stdSimplex ℝ (Fin 3), (∃ i, (x : Fin 3 → ℝ) i = 1) → φ x ∉ range ι := by
  have hj : IsOpenEmbedding fun z => ι (T.toHomeomorph z) := hι.comp T.toHomeomorph.isOpenEmbedding
  have hr : range (fun z => ι (T.toHomeomorph z)) = (range ι)ᶜᶜ := by
    rw [compl_compl]
    exact T.toHomeomorph.surjective.range_comp ι
  have hlim := IdealRealization.exists_tendsto_mk_of_isOpenEmbedding hfin hj hr f
  have hc : Continuous fun x => ι (T.faceMap f x) := hι.continuous.comp (T.continuous_faceMap f)
  have hcorner : ∀ x : stdSimplex ℝ (Fin 3), (∃ i, (x : Fin 3 → ℝ) i = 1) →
      ∃ p ∈ (range ι)ᶜ, Tendsto (fun x => ι (T.faceMap f x)) (comap toSimplex (𝓝 x)) (𝓝 p) := by
    rintro x ⟨i, hi⟩
    obtain ⟨p, hp, h⟩ := hlim i
    refine ⟨p, hp, h.mono_left ?_⟩
    rw [← map_le_iff_le_comap]
    have h1 : Tendsto (fun y : stdSimplex ℝ (Fin 3) => (y : Fin 3 → ℝ) i) (𝓝 x) (𝓝 1) := by
      rw [← hi]
      exact ((continuous_apply i).comp continuous_subtype_val).tendsto x
    exact h1.comp tendsto_comap
  have hex : Continuous (isDenseInducing_toSimplex.extend fun x => ι (T.faceMap f x)) := by
    refine isDenseInducing_toSimplex.continuous_extend fun x => ?_
    by_cases hx : ∃ i, (x : Fin 3 → ℝ) i = 1
    · obtain ⟨p, -, hp⟩ := hcorner x hx
      exact ⟨p, hp⟩
    · refine ⟨ι (T.faceMap f (ofSimplex x hx)), ?_⟩
      have : comap toSimplex (𝓝 x) = 𝓝 (ofSimplex x hx) :=
        (isOpenEmbedding_toSimplex.isInducing.nhds_eq_comap (ofSimplex x hx)).symm
      rw [this]
      exact hc.tendsto _
  refine ⟨⟨_, hex⟩, fun x => isDenseInducing_toSimplex.extend_eq hc x, fun x hx => ?_⟩
  obtain ⟨p, hp, h⟩ := hcorner x hx
  show isDenseInducing_toSimplex.extend _ x ∉ range ι
  rw [isDenseInducing_toSimplex.extend_eq_of_tendsto h]
  exact hp

omit [CompactSpace K] [T2Space K] in
/-- The sides of the closed faces run along the edges. -/
theorem runsAlong_edgeSet (T : IdealTriangulation S F E) {f : F} {φ : C(stdSimplex ℝ (Fin 3), K)}
    (hι : Function.Injective ι) (hφ : ∀ x, φ (toSimplex x) = ι (T.faceMap f x))
    (hcorner : ∀ x : stdSimplex ℝ (Fin 3), (∃ i, (x : Fin 3 → ℝ) i = 1) → φ x ∉ range ι)
    (k : Fin 3) : RunsAlong ι (φ.comp (closedSide k)) (T.edgeSet (T.side f k)) := by
  have hpt : ∀ t (ht : t ∈ Ioo (0 : unitInterval) 1), φ (closedSide k t) =
      ι (T.faceMap f ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩) := fun t ht =>
    hφ ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩
  refine ⟨hcorner _ ⟨k, ?_⟩, hcorner _ ⟨k + 1, ?_⟩, fun s hs t ht hst => ?_, ?_⟩
  · show sideAt k ((0 : unitInterval) : ℝ) k = 1
    rw [sideAt_self]
    simp
  · show sideAt k ((1 : unitInterval) : ℝ) (k + 1) = 1
    rw [sideAt_add_one]
    simp
  · have h := hι ((hpt s hs).symm.trans (hst.trans (hpt t ht)))
    have h1 := T.isSidePoint_faceMap_sideAt f k hs.1 hs.2
    rw [h] at h1
    exact Subtype.ext (h1.param_eq (T.isSidePoint_faceMap_sideAt f k ht.1 ht.2))
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, T.faceMap_mem_edgeSet (sideAt_add_two k t), (hpt t ht).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨g, l, t, hgl, hst⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hs
      obtain ⟨t, hst⟩ : ∃ t, T.IsSidePoint f k t s := by
        by_cases h : (g, l) = (f, k)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨t, hst⟩
        · exact ⟨_, hst.opposite h hgl⟩
      have ht := hst.pos_lt_one
      refine ⟨⟨t, ht.1.le, ht.2.le⟩, ht, (hpt _ ht).trans (congrArg ι ?_)⟩
      exact (T.isSidePoint_faceMap_sideAt f k ht.1 ht.2).eq hst

omit [CompactSpace K] [T2Space K] in
/-- The components of the complement of the edges are the open faces. -/
theorem connectedComponentIn_compl_edges (T : IdealTriangulation S F E) {f : F} {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    connectedComponentIn (⋃₀ range T.edgeSet)ᶜ (T.faceMap f x) =
      T.faceMap f '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  set U : F → Set S := fun f => T.faceMap f '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i} with hU
  have hopen : IsOpen {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have hUo : ∀ f, IsOpen (U f) := by
    refine fun f => T.isOpen_iff_faceMap.2 fun g => ?_
    by_cases hg : g = f
    · subst hg
      convert hopen using 1
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨-, rfl⟩ := T.eq_of_faceMap_eq_of_pos hz hzy
        exact hz
      · exact fun hy => ⟨y, hy, rfl⟩
    · convert isOpen_empty
      refine eq_empty_of_forall_notMem ?_
      rintro y ⟨z, hz, hzy⟩
      exact hg (T.eq_of_faceMap_eq_of_pos hz hzy).1.symm
  have hsub : ∀ f, U f ⊆ (⋃₀ range T.edgeSet)ᶜ := by
    rintro f _ ⟨y, hy, rfl⟩ ⟨_, ⟨e, rfl⟩, he⟩
    exact T.faceMap_notMem_edgeSet_of_pos hy e he
  have hcov : (⋃₀ range T.edgeSet)ᶜ ⊆ U f ∪ ⋃ g ∈ {g | g ≠ f}, U g := by
    intro s hs
    obtain ⟨g, y, rfl⟩ := T.exists_faceMap_eq s
    have hy : ∀ i, 0 < (y : Fin 3 → ℝ) i := by
      intro i
      refine lt_of_le_of_ne (idealTriangle_nonneg y.2 i) fun h0 => hs ?_
      refine ⟨_, ⟨T.side g (i + 1), rfl⟩, T.faceMap_mem_edgeSet ?_⟩
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
      exact h0.symm
    by_cases hg : g = f
    · exact Or.inl (hg ▸ mem_image_of_mem _ hy)
    · exact Or.inr (mem_iUnion₂.2 ⟨g, hg, mem_image_of_mem _ hy⟩)
  have hdis : Disjoint (U f) (⋃ g ∈ {g | g ≠ f}, U g) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ h
    obtain ⟨g, hg, z, hz, hzy⟩ := mem_iUnion₂.1 h
    exact hg (T.eq_of_faceMap_eq_of_pos hz hzy).1
  have hmem : T.faceMap f x ∈ U f := mem_image_of_mem _ hx
  refine Subset.antisymm ?_ ?_
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (hUo f)
      (isOpen_biUnion fun g _ => hUo g) hdis ((connectedComponentIn_subset _ _).trans hcov)
      ⟨_, mem_connectedComponentIn (hsub f hmem), hmem⟩
  · exact (isPreconnected_setOf_forall_pos.image _
      (T.continuous_faceMap f).continuousOn).subset_connectedComponentIn hmem (hsub f)

/-- **The edges of an ideal triangulation cut the surface into triangles.** -/
theorem cutsIntoTriangles_range_edgeSet (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (T : IdealTriangulation S F E) : CutsIntoTriangles ι (range T.edgeSet) := by
  have := T.finite_edges
  choose φ hφ hcorner using exists_closedFace hι hfin T
  refine ⟨finite_range _, ?_, ?_, fun s hs => ?_⟩
  · rintro _ ⟨e, rfl⟩
    obtain ⟨f, k, rfl⟩ := T.side_surjective e
    exact ⟨_, runsAlong_edgeSet T hι.injective (hφ f) (hcorner f) k⟩
  · rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ hne
    exact T.edgeSet_disjoint fun h => hne (by rw [h])
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
    have hx : ∀ i, 0 < (x : Fin 3 → ℝ) i := by
      intro i
      refine lt_of_le_of_ne (idealTriangle_nonneg x.2 i) fun h0 => hs ?_
      refine ⟨_, ⟨T.side f (i + 1), rfl⟩, T.faceMap_mem_edgeSet ?_⟩
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
      exact h0.symm
    rw [connectedComponentIn_compl_edges T hx]
    have hid : ∀ y : stdSimplex ℝ (Fin 3), (∀ i, 0 < y i) →
        ∃ z : idealTriangle, toSimplex z = y := by
      intro y hy
      refine ⟨ofSimplex y ?_, rfl⟩
      rintro ⟨i, hi⟩
      have h1 := hy (i + 1)
      rw [eq_triangleCorner hi] at h1
      have h2 := triangleCorner_apply_of_ne (i := i) (j := i + 1) (by fin_cases i <;> decide)
      exact h1.ne' h2
    refine ⟨φ f, ?_, ?_, fun k => ⟨_, ⟨T.side f k, rfl⟩,
      runsAlong_edgeSet T hι.injective (hφ f) (hcorner f) k⟩⟩
    · intro y hy z hz hyz
      obtain ⟨y, rfl⟩ := hid y hy
      obtain ⟨z, rfl⟩ := hid z hz
      rw [hφ, hφ] at hyz
      rw [(T.eq_of_faceMap_eq_of_pos hy (hι.injective hyz)).2]
    · rw [image_image]
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨y, rfl⟩ := hid y hy
        exact ⟨y, hy, (hφ f y).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨toSimplex y, hy, hφ f y⟩

end Edges

/-! ### The triangulations of the page -/

section Punctured

variable {M : Type*} [TopologicalSpace M] {ι : S → Sbar} {X : Set (Set S)}

omit [TopologicalSpace S] in
/-- A homeomorphism of the closed surface carries paths along an arc to such paths. -/
theorem RunsAlong.comp {γ : C(unitInterval, Sbar)} {A : Set S} (h : RunsAlong ι γ A)
    (e : Sbar ≃ₜ M) : RunsAlong (e ∘ ι) ((e : C(Sbar, M)).comp γ) A := by
  have hr : ∀ y, e y ∈ range (e ∘ ι) ↔ y ∈ range ι := fun y => by
    rw [range_comp, e.injective.mem_set_image]
  refine ⟨fun h0 => h.1 ((hr _).1 h0), fun h1 => h.2.1 ((hr _).1 h1),
    e.injective.comp_injOn h.2.2.1, ?_⟩
  rw [image_comp, ← h.2.2.2, image_image]
  rfl

/-- A homeomorphism of the closed surface carries arcs that cut the surface into triangles to such
arcs. -/
theorem CutsIntoTriangles.comp (h : CutsIntoTriangles ι X) (e : Sbar ≃ₜ M) :
    CutsIntoTriangles (e ∘ ι) X := by
  refine ⟨h.finite, fun A hA => ?_, h.disjoint, fun s hs => ?_⟩
  · obtain ⟨γ, hγ⟩ := h.arc A hA
    exact ⟨_, hγ.comp e⟩
  · obtain ⟨φ, hi, hU, hside⟩ := h.triangle s hs
    refine ⟨(e : C(Sbar, M)).comp φ, e.injective.comp_injOn hi, ?_, fun k => ?_⟩
    · rw [image_comp, ← hU, image_image]
      rfl
    · obtain ⟨A, hA, hk⟩ := hside k
      exact ⟨A, hA, hk.comp e⟩

variable {g n : ℕ}

/-- **The families of the page are the families of edges.**  On a punctured surface a family of
disjoint simple arcs between punctures cuts the surface into triangles exactly when it is the family
of the edges of an ideal triangulation. -/
theorem exists_range_edgeSet_iff (hS : IsPuncturedSurface ι g n) :
    (∃ (F E : Type) (T : IdealTriangulation S F E), range T.edgeSet = X) ↔
      CutsIntoTriangles ι X := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  constructor
  · rintro ⟨F, E, T, rfl⟩
    exact cutsIntoTriangles_range_edgeSet hS.2.1 hS.2.2.1 T
  · intro h
    obtain ⟨e⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hS.1
    have : CompactSpace (standard g) := e.compactSpace
    have : IsManifold (𝓡 2) 1 (standard g) := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    exact (h.comp e).exists_range_edgeSet (standardOrientation g) (e.isOpenEmbedding.comp hS.2.1)

/-- The open side from the vertex `k` to the vertex `k + 1`. -/
private theorem image_closedSide (k : Fin 3) :
    closedSide k '' Ioo 0 1 = {x : stdSimplex ℝ (Fin 3) | ∀ i, 0 < x i ↔ i ≠ k + 2} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    have h0 : (0 : ℝ) < t := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    change 0 < sideAt k t i ↔ _
    unfold sideAt
    split_ifs with h h'
    · simp [h]
    · simp [h, h0]
    · simp [h, h1]
  · intro hx
    have hs := x.2.2
    have h2 : x.1 (k + 2) = 0 := le_antisymm (not_lt.1 fun h => (hx _).1 h rfl) (x.2.1 _)
    have hk1 : 0 < x.1 (k + 1) := (hx _).2 (by fin_cases k <;> decide)
    have hk0 : 0 < x.1 k := (hx _).2 (by fin_cases k <;> decide)
    have hsum : x.1 k + x.1 (k + 1) = 1 := by
      rw [Fin.sum_univ_three] at hs
      fin_cases k <;> simp at h2 hs ⊢ <;> linarith
    refine ⟨⟨x.1 (k + 1), hk1.le, by linarith⟩, ⟨hk1, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · change x.1 (k + 1) < 1
      linarith
    · change sideAt k (x.1 (k + 1)) i = x.1 i
      unfold sideAt
      split_ifs with h h'
      · rw [h, h2]
      · rw [h']
      · have : i = k := by fin_cases k <;> fin_cases i <;> simp_all
        rw [this]
        linarith

private theorem closedSide_injective (k : Fin 3) : Function.Injective (closedSide k) := fun s t h =>
  Subtype.ext ((sideAt_add_one k s).symm.trans
    ((congrFun (congrArg Subtype.val h) (k + 1)).trans (sideAt_add_one k t)))

private theorem closedSide_zero (k : Fin 3) : closedSide k 0 = stdSimplex.vertex k := by
  refine Subtype.ext (funext fun i => ?_)
  change sideAt k 0 i = (stdSimplex.vertex (S := ℝ) k) i
  rw [stdSimplex.vertex_coe]
  fin_cases k <;> fin_cases i <;> simp [sideAt]

private theorem closedSide_one (k : Fin 3) : closedSide k 1 = stdSimplex.vertex (k + 1) := by
  refine Subtype.ext (funext fun i => ?_)
  change sideAt k 1 i = (stdSimplex.vertex (S := ℝ) (k + 1)) i
  rw [stdSimplex.vertex_coe]
  fin_cases k <;> fin_cases i <;> simp [sideAt]

omit [TopologicalSpace S] in
/-- Open triangles, written out: the vertices go to punctures, and each open side goes injectively
onto a member of the family. -/
private theorem isTriangle_iff {X : Set (Set S)} {U : Set S} : IsTriangle ι X U ↔ ∃ φ : C(stdSimplex ℝ (Fin 3), Sbar),
    InjOn φ {x | ∀ i, 0 < x i} ∧ φ '' {x | ∀ i, 0 < x i} = ι '' U ∧
      ∀ k, φ (stdSimplex.vertex k) ∉ range ι ∧ InjOn φ {x | ∀ i, 0 < x i ↔ i ≠ k} ∧
        ∃ A ∈ X, φ '' {x | ∀ i, 0 < x i ↔ i ≠ k} = ι '' A := by
  refine exists_congr fun φ => and_congr_right' (and_congr_right' ?_)
  have hrun (k : Fin 3) (A : Set S) : RunsAlong ι (φ.comp (closedSide k)) A ↔
      φ (stdSimplex.vertex k) ∉ range ι ∧ φ (stdSimplex.vertex (k + 1)) ∉ range ι ∧
        InjOn φ {x | ∀ i, 0 < x i ↔ i ≠ k + 2} ∧ φ '' {x | ∀ i, 0 < x i ↔ i ≠ k + 2} = ι '' A := by
    change φ (closedSide k 0) ∉ range ι ∧ φ (closedSide k 1) ∉ range ι ∧
      InjOn (φ ∘ closedSide k) (Ioo 0 1) ∧ (φ ∘ closedSide k) '' Ioo 0 1 = ι '' A ↔ _
    rw [← image_closedSide, image_comp, closedSide_zero, closedSide_one]
    exact and_congr_right' (and_congr_right' (and_congr_left' ⟨fun h => h.image_of_comp,
      fun h => h.comp (closedSide_injective k).injOn (mapsTo_image _ _)⟩))
  have hk (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl
  constructor
  · intro h k
    obtain ⟨B, -, hB⟩ := h k
    obtain ⟨A, hA, hA'⟩ := h (k + 1)
    have := ((hrun _ A).1 hA').2.2
    rw [hk] at this
    exact ⟨((hrun k B).1 hB).1, this.1, A, hA, this.2⟩
  · intro h k
    obtain ⟨-, hi, A, hA, hA'⟩ := h (k + 2)
    exact ⟨A, hA, (hrun k A).2 ⟨(h k).1, (h (k + 1)).1, hi, hA'⟩⟩

/-- **Ideal triangulations as on the page.**  A set of isotopy classes is an ideal triangulation
exactly when it consists of the classes of a finite family `X` of disjoint simple arcs between
punctures such that each component of the complement is a triangle: a closed triangle can be mapped
to the closed surface so that its interior goes injectively onto the component, its vertices go to
punctures and its open sides go injectively onto arcs of `X`. -/
theorem isIdealTriangulation_iff_cutIntoTriangles (hS : IsPuncturedSurface ι g n)
    {τ : Set (Teichmuller.IsotopyClass S)} :
    Teichmuller.IsotopyClass.IsIdealTriangulation τ ↔ ∃ X : Set (Set S),
      X.Finite ∧ X.PairwiseDisjoint id ∧ τ = Teichmuller.IsotopyClass.mk '' X ∧
      (∀ A ∈ X, ∃ γ : C(unitInterval, Sbar), γ 0 ∉ range ι ∧ γ 1 ∉ range ι ∧
        InjOn γ (Ioo 0 1) ∧ γ '' Ioo 0 1 = ι '' A) ∧
      ∀ s ∈ (⋃₀ X)ᶜ, ∃ φ : C(stdSimplex ℝ (Fin 3), Sbar), InjOn φ {x | ∀ i, 0 < x i} ∧
        φ '' {x | ∀ i, 0 < x i} = ι '' connectedComponentIn (⋃₀ X)ᶜ s ∧
        ∀ k, φ (stdSimplex.vertex k) ∉ range ι ∧ InjOn φ {x | ∀ i, 0 < x i ↔ i ≠ k} ∧
          ∃ A ∈ X, φ '' {x | ∀ i, 0 < x i ↔ i ≠ k} = ι '' A := by
  simp only [← isTriangle_iff]
  constructor
  · rintro ⟨F, E, T, rfl⟩
    have h := (exists_range_edgeSet_iff hS).1 ⟨F, E, T, rfl⟩
    exact ⟨_, h.finite, h.disjoint, range_comp _ _, h.arc, h.triangle⟩
  · rintro ⟨X, h1, h2, rfl, h3, h4⟩
    obtain ⟨F, E, T, rfl⟩ := (exists_range_edgeSet_iff hS).2 ⟨h1, h3, h2, h4⟩
    exact ⟨F, E, T, (range_comp _ _).symm⟩

end Punctured

end Checks.CutIntoTriangles

end
