/-
Diffeomorphisms that respect the caps and the gluing maps of two gluing cobordisms.
-/
import Canon.DefectTQFT.Proofs.FRS.Covariance
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingMarks

/-!
# Lifts that respect caps and gluing maps

For two surfaces glued to the same one, a diffeomorphism that carries caps to caps and commutes
with the gluing maps carries the rays at the marked points.  For doubles, points are told apart by
their point of the world sheet and their sheet, and a lift that carries rays has an operator,
which carries correlators to correlators.

## Main results

* `DefectTQFT.FRS.exists_pos_smul_of_glue`, `DefectTQFT.FRS.exists_pos_smul_of_pole`: the rays.
* `DefectTQFT.FRS.Double.mem_closure_of_path`: points of a double as limits.
* `DefectTQFT.FRS.exists_operator_eq`: the operator.
-/

open CategoryTheory MonoidalCategory Set Filter Topology DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Surfaces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' T : DecoratedSurface C} {P : ArcPairs S} {P' : ArcPairs S'}
  {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (hn : P.num = P'.num)
  (hcap : ∀ i b, ∀ p ∈ hemisphere b, g (P.cap i b p) = P'.cap (Fin.cast hn i) b p)

include hcap

/-- A map of caps to caps respects the open caps. -/
theorem apply_mem_openCaps_iff (s : S.surface.carrier) :
    g s ∈ P'.openCaps ↔ s ∈ P.openCaps := by
  simp only [ArcPairs.openCaps, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨i, b, p, hp, e⟩
    exact ⟨Fin.cast hn.symm i, b, p, hp, g.injective ((hcap _ b p hp.1).trans e)⟩
  · rintro ⟨i, b, p, hp, rfl⟩
    exact ⟨Fin.cast hn i, b, p, hp, (hcap i b p hp.1).symm⟩

/-- A map of caps to caps respects the closed caps. -/
theorem apply_mem_closedCaps_iff (s : S.surface.carrier) :
    g s ∈ P'.closedCaps ↔ s ∈ P.closedCaps := by
  simp only [ArcPairs.closedCaps, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, b, p, hp, e⟩
    exact ⟨Fin.cast hn.symm i, b, p, hp, g.injective ((hcap _ b p hp).trans e)⟩
  · rintro ⟨i, b, p, hp, rfl⟩
    exact ⟨Fin.cast hn i, b, p, hp, (hcap i b p hp).symm⟩

/-- **The rays off the caps.** -/
theorem exists_pos_smul_of_glue {glue : S.surface.carrier → T.surface.carrier}
    {glue' : S'.surface.carrier → T.surface.carrier} {N : DecoratedCobordism S T}
    {N' : DecoratedCobordism S' T} (hN : IsFoldedCobordism P glue N)
    (hN' : IsFoldedCobordism P' glue' N') (hglue : EqOn (glue' ∘ g) glue P.openCapsᶜ)
    {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) (hs : m.pt ∉ P.closedCaps)
    {q : MarkedPoint C S'.surface} (hq : q ∈ S'.marks) (hqm : q.pt = g m.pt)
    {p : MarkedPoint C T.surface} (hp : p ∈ T.marks) (hpm : p.pt = glue m.pt) :
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      c • (q.vec : EuclideanSpace ℝ (Fin 2)) := by
  have hs' : g m.pt ∉ P'.closedCaps := fun h => hs ((apply_mem_closedCaps_iff hn hcap _).1 h)
  obtain ⟨a, ha, hav⟩ := hN.exists_pos_vec hm hs hp hpm
  obtain ⟨a', ha', hav'⟩ := hN'.exists_pos_vec hq (hqm ▸ hs') hp (by
    rw [hpm, hqm]
    exact (hglue fun h => hs (P.openCaps_subset_closedCaps h)).symm)
  obtain ⟨hd, hinj⟩ := hN'.glue_germ hs'
  refine ⟨a' / a, div_pos ha' ha, hinj ?_⟩
  have hev : glue' ∘ g =ᶠ[𝓝 m.pt] glue :=
    eventually_of_mem (P.isClosed_closedCaps.isOpen_compl.mem_nhds hs) fun y hy =>
      hglue fun h => hy (P.openCaps_subset_closedCaps h)
  have hchain : (mfderiv (𝓡 2) (𝓡 2) glue' (g m.pt) (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) glue m.pt m.vec := by
    refine (mfderiv_comp_apply m.pt (hd.mdifferentiableAt (by simp))
      (g.mdifferentiable (by simp) _) _).symm.trans ?_
    rw [hev.mfderiv_eq]
    rfl
  refine hchain.trans (Eq.trans ?_ ((mfderiv (𝓡 2) (𝓡 2) glue' (g m.pt)).map_smul
    (a' / a) (q.vec : EuclideanSpace ℝ (Fin 2))).symm)
  obtain ⟨qpt, qpos, qvec, qne, qc⟩ := q
  dsimp only at hqm hav'
  subst hqm
  have e : a • (mfderiv (𝓡 2) (𝓡 2) glue m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      a' • (mfderiv (𝓡 2) (𝓡 2) glue' (g m.pt) qvec : EuclideanSpace ℝ (Fin 2)) :=
    hav.symm.trans hav'
  refine ((inv_smul_smul₀ ha.ne' _).symm.trans (congrArg (a⁻¹ • ·) e)).trans ?_
  rw [div_eq_inv_mul]
  exact smul_smul _ _ _

/-- **The rays at the centres of the caps.** -/
theorem exists_pos_smul_of_pole {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {i : Fin P.num}
    {b : Bool} (hmi : m.pt = P.cap i b (pole b)) {q : MarkedPoint C S'.surface} (hq : q ∈ S'.marks)
    (hqm : q.pt = g m.pt) :
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      c • (q.vec : EuclideanSpace ℝ (Fin 2)) := by
  have hpole : pole b ∈ hemisphere b := by
    refine ⟨?_, ?_⟩ <;> cases b <;> simp [pole, roundSphere]
  have key : ∀ {F : BordismB.ClosedOrientedManifold 2} (m : MarkedPoint C F) {x : F.carrier}
      (h : m.pt = x), ((h ▸ m.vec : TangentSpace (𝓡 2) x) : EuclideanSpace ℝ (Fin 2)) =
        (m.vec : EuclideanSpace ℝ (Fin 2)) := by
    rintro F m _ rfl
    rfl
  obtain ⟨m₀, h₀, hm₀, -, -, a, ha, hav⟩ := P.mark i b
  obtain ⟨q₀, k₀, hq₀, -, -, a', ha', hav'⟩ := P'.mark (Fin.cast hn i) b
  obtain rfl : m₀ = m := S.injOn_pt hm₀ hm (h₀.trans hmi.symm)
  obtain rfl : q₀ = q := S'.injOn_pt hq₀ hq (k₀.trans (by rw [hqm, hmi, hcap i b _ hpole]))
  have e₁ := (key m₀ h₀).symm.trans hav
  have e₂ := (key q₀ k₀).symm.trans hav'
  -- the meridian through the centre
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => (0, Real.sin t, side b * Real.cos t)
  have hγ0 : γ 0 = pole b := by cases b <;> simp [γ, pole, side]
  have hγd : HasDerivAt γ (0, 1, 0) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((Real.hasDerivAt_sin 0).prodMk ((Real.hasDerivAt_cos 0).const_mul (side b)))
    simpa [γ] using h
  have hγh : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ hemisphere b := by
    filter_upwards [(Real.continuous_cos.tendsto' 0 1 Real.cos_zero).eventually
      (lt_mem_nhds one_pos)] with t ht
    refine ⟨show (0 : ℝ) ^ 2 + Real.sin t ^ 2 + (side b * Real.cos t) ^ 2 = 1 by
      cases b <;> simp [side], ?_⟩
    cases b <;> simp [γ, side, ht.le]
  have hcd : ∀ {F : DecoratedSurface C} (Q : ArcPairs F) (j : Fin Q.num),
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (Q.cap j b) (γ 0) := fun Q j => by
    obtain ⟨O, hO, hsub, hs⟩ := Q.contMDiffOn_cap j b
    rw [hγ0]
    exact (hs.contMDiffAt (hO.mem_nhds (hsub hpole))).mdifferentiableAt (by simp)
  have hcurve : ∀ {F : DecoratedSurface C} (Q : ArcPairs F) (j : Fin Q.num),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Q.cap j b ∘ γ) 0 1 : EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (Q.cap j b) (pole b) (0, 1, 0) := fun Q j => by
    refine (mfderiv_comp_apply 0 (hcd Q j) hγd.differentiableAt.mdifferentiableAt 1).trans ?_
    rw [mfderiv_eq_fderiv, hγd.hasFDerivAt.fderiv, hγ0]
    exact congrArg _ (one_smul ℝ _)
  have hmain : (mfderiv (𝓡 2) (𝓡 2) g (P.cap i b (pole b))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (pole b) (0, 1, 0)) :
        EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P'.cap (Fin.cast hn i) b) (pole b) (0, 1, 0) := by
    rw [← hcurve P i, ← hcurve P' (Fin.cast hn i)]
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (P.cap i b ∘ γ) 0 :=
      (hcd P i).comp 0 hγd.differentiableAt.mdifferentiableAt
    have h := mfderiv_comp_apply (g := g) (0 : ℝ) (g.mdifferentiable (by simp) _) hd 1
    have hev : g ∘ P.cap i b ∘ γ =ᶠ[𝓝 0] P'.cap (Fin.cast hn i) b ∘ γ :=
      hγh.mono fun t ht => hcap i b _ ht
    rw [hev.mfderiv_eq] at h
    refine Eq.trans ?_ h.symm
    rw [show (P.cap i b ∘ γ) 0 = P.cap i b (pole b) from congrArg _ hγ0]
  refine ⟨a / a', div_pos ha ha', ?_⟩
  rw [e₁, e₂, h₀]
  refine ((mfderiv (𝓡 2) (𝓡 2) g (P.cap i b (pole b))).map_smul a _).trans
    ((congrArg (a • ·) hmain).trans ?_)
  exact ((smul_smul (a / a') a' _).trans (congrArg (· • _) (div_mul_cancel₀ a ha'.ne'))).symm

end Surfaces

namespace Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

/-- A point of a double is determined by its point of the sheet and its side. -/
theorem eq_of_fst_of_sign {s s' : D.surface.surface.carrier} (h : (D.incl s).1 = (D.incl s').1)
    (hsign : SignType.sign (D.incl s).2 = SignType.sign (D.incl s').2) : s = s' := by
  refine D.injective_incl (Prod.ext h ?_)
  have hsq : (D.incl s).2 ^ 2 = (D.incl s').2 ^ 2 := by rw [D.incl_level, D.incl_level, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · exact e
  · rcases lt_trichotomy (D.incl s').2 0 with h' | h' | h'
    · rw [e, sign_neg h', sign_pos (neg_pos.2 h')] at hsign
      exact absurd hsign (by decide)
    · rw [e, h', neg_zero]
    · rw [e, sign_pos h', sign_neg (neg_neg_of_pos h')] at hsign
      exact absurd hsign (by decide)

/-- **A point of a double is the limit of the points over a path on its side.** -/
theorem mem_closure_of_path {γ : ℝ → X.carrier} {σ : ℝ} (hσ : σ ^ 2 = 1)
    {s : D.surface.surface.carrier} (hs : D.incl s = (γ 0, σ * Real.sqrt (D.height (γ 0))))
    (hγ : ContinuousAt γ 0) {R : Set D.surface.surface.carrier}
    (hR : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s', (D.incl s').1 = γ t → s' ∈ R) : s ∈ closure R := by
  have hex : ∀ t, ∃ s', D.incl s' = (γ t, σ * Real.sqrt (D.height (γ t))) := fun t => by
    have h : ((γ t, σ * Real.sqrt (D.height (γ t))) : X.carrier × ℝ) ∈ range D.incl := by
      rw [D.range_incl]
      show (σ * Real.sqrt (D.height (γ t))) ^ 2 = D.height (γ t)
      rw [mul_pow, hσ, one_mul, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
    exact h
  choose c hc using hex
  refine mem_closure_of_tendsto (f := c) (b := 𝓝[>] (0 : ℝ)) ?_
    (hR.mono fun t h => h _ (congrArg Prod.fst (hc t)))
  refine ((D.incl.continuous.isClosedEmbedding D.injective_incl).isInducing.tendsto_nhds_iff).2 ?_
  rw [hs]
  have hcont : ContinuousAt (fun t => (γ t, σ * Real.sqrt (D.height (γ t)))) 0 :=
    hγ.prodMk ((Real.continuous_sqrt.continuousAt.comp
      (D.isBoundaryDefining.contMDiff.continuous.continuousAt.comp hγ)).const_mul σ)
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr fun t => (hc t).symm

end Double

/-- A lift carries all rays as soon as its differential carries the framings above the bulk
insertions to positive multiples. -/
theorem Double.sameRays_of_rays {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
    {D : Double X} {D' : Double Y} {f : WorldSheet.Iso X Y}
    {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g)
    (hray : ∀ b, ∀ m ∈ D.surface.marks, ∀ q ∈ D'.surface.marks, (D.incl m.pt).1 = X.bulkPt b →
      0 < (D.incl m.pt).2 → q.pt = g m.pt → ∃ c > (0 : ℝ),
        (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
          c • (q.vec : EuclideanSpace ℝ (Fin 2))) :
    MappingCylinder.SameRays (MarkedPoint.map g '' D.surface.marks) D'.surface.marks := by
  refine Double.sameRays_of_upper hg fun b m hm q hq hb hpos hqm => ?_
  obtain ⟨c, hc, e⟩ := hray b m hm q hq hb hpos hqm
  refine ⟨c, hc, ?_⟩
  obtain ⟨qpt, qpos, qvec, qne, qc⟩ := q
  dsimp only at hqm e ⊢
  subst hqm
  exact (hg.mfderiv_fst_apply m.pt m.vec).symm.trans ((congrArg _ e).trans
    ((mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt)).map_smul c qvec))

section Operator

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {ν : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **A lift that carries rays has an operator, and it carries correlator to correlator.** -/
theorem exists_operator_eq (hZ : IsGraphFunctor obj map ν unit) {f : WorldSheet.Iso X Y}
    {D : Double X} {D' : Double Y}
    {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g)
    (hr : MappingCylinder.SameRays (MarkedPoint.map g '' D.surface.marks) D'.surface.marks)
    (huniq : ∃! y, IsCorrelatorVector map unit D' y) {x : obj D.surface} {y : obj D'.surface}
    (hx : IsCorrelatorVector map unit D x) (hy : IsCorrelatorVector map unit D' y) :
    ∃ B : DecoratedCobordism D.surface D'.surface, B.IsMappingCylinder g ∧ map B x = y := by
  obtain ⟨B, hB⟩ :=
    MappingCylinder.exists_cylinder_of_sameRays hg.preserves (Double.comap_lagrangian hg) hr
  exact ⟨B, hB, apply_correlator_eq hZ hg huniq ⟨B, hB, rfl⟩ hx hy⟩

end Operator

end DefectTQFT.FRS

end
