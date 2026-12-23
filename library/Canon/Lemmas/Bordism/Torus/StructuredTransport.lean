import Canon.Lemmas.Bordism.Torus.StructuredFamily

/-!
# Transport of cells along diffeomorphisms of manifolds

Two manifolds with structures that correspond under smooth maps of the ambient vector spaces,
inverse to each other on the manifolds, give cells in one path component when the functions
correspond: both manifolds are moved to the graph of the correspondence.

## Main definitions

* `HigherBord.StructuredSubset.total`: the map from the tangent vectors to the total space.

## Main results

* `HigherBord.fderiv_mem_tangentSpace_of_mapsTo`,
  `HigherBord.fderiv_apply_eq_of_eqOn`: derivatives along a submanifold.
* `HigherBord.StructuredSubset.Fits.transport`,
  `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_transport`.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

section Derivatives

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] {n : ℕ} {M : Set V} {v u : V}

/-- The derivative of a map that sends a submanifold into a set sends tangent vectors to tangent
vectors. -/
theorem fderiv_mem_tangentSpace_of_mapsTo (hM : IsSubmanifold n M) (hv : v ∈ M) {g : V → V'}
    (hg : DifferentiableAt ℝ g v) {M' : Set V'} (hgM : MapsTo g M M') (hu : u ∈ tangentSpace M v) :
    fderiv ℝ g v u ∈ tangentSpace M' (g v) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, G, -, hG⟩ := hM v hv
  rw [tangentSpace_eq_ker hG hv] at hu
  obtain ⟨γ, hγ, h0, hγM⟩ := hG.exists_curve hv (by simpa using hu)
  exact mem_tangentSpace_of_hasDerivAt (γ := g ∘ γ)
    (((h0 ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g v) (γ 0))).comp_hasDerivAt 0 hγ)
    (congrArg g h0) (hγM.mono fun t ht => hgM ht)

/-- Maps that agree on a submanifold have derivatives that agree on its tangent vectors. -/
theorem fderiv_apply_eq_of_eqOn (hM : IsSubmanifold n M) (hv : v ∈ M) {g g' : V → V'}
    (hg : DifferentiableAt ℝ g v) (hg' : DifferentiableAt ℝ g' v) (h : EqOn g g' M)
    (hu : u ∈ tangentSpace M v) : fderiv ℝ g v u = fderiv ℝ g' v u := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, G, -, hG⟩ := hM v hv
  rw [tangentSpace_eq_ker hG hv] at hu
  obtain ⟨γ, hγ, h0, hγM⟩ := hG.exists_curve hv (by simpa using hu)
  have h1 := ((h0 ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g v) (γ 0))).comp_hasDerivAt 0 hγ
  have h2 := ((h0 ▸ hg'.hasFDerivAt : HasFDerivAt g' (fderiv ℝ g' v) (γ 0))).comp_hasDerivAt 0 hγ
  exact h1.unique (h2.congr_of_eventuallyEq (hγM.mono fun t ht => h ht))

/-- A map that is the identity on a submanifold has a derivative that fixes its tangent
vectors. -/
theorem fderiv_fderiv_eq_self (hM : IsSubmanifold n M) (hv : v ∈ M) {g : V → V'} {h : V' → V}
    (hg : DifferentiableAt ℝ g v) (hh : DifferentiableAt ℝ h (g v)) (hhg : LeftInvOn h g M)
    (hu : u ∈ tangentSpace M v) : fderiv ℝ h (g v) (fderiv ℝ g v u) = u := by
  have := fderiv_apply_eq_of_eqOn hM hv (hh.comp v hg) differentiableAt_id (fun w hw => hhg hw) hu
  rwa [fderiv_comp v hh hg, fderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] at this

end Derivatives

section Placement

variable {r R r' : ℕ}

/-- The placement of `ℝ^r` as the coordinates of `ℝ^R` with indices `o, …, o + r - 1`. -/
def placeCLM (r R o : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin R =>
    if h : o ≤ (i : ℕ) ∧ (i : ℕ) - o < r then ContinuousLinearMap.proj (⟨i - o, h.2⟩ : Fin r)
    else 0

/-- A combination of two vectors placed in disjoint groups of coordinates vanishes only when both
multiples vanish. -/
theorem smul_padCLM_add_smul_placeCLM_eq_zero {o : ℕ} (ho : r ≤ o) (hoR : o + r' ≤ R) {a b : ℝ}
    {x : Fin r → ℝ} {y : Fin r' → ℝ} (h : a • padCLM r R x + b • placeCLM r' R o y = 0) :
    a • x = 0 ∧ b • y = 0 := by
  constructor
  · funext i
    have := congrFun h ⟨i, by omega⟩
    simpa [padCLM, placeCLM, i.2, show ¬ o ≤ (i : ℕ) by omega] using this
  · funext i
    have := congrFun h ⟨o + i, by omega⟩
    simpa [padCLM, placeCLM, i.2, show ¬ o + (i : ℕ) < r by omega] using this

end Placement

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']

namespace StructuredSubset

/-- The map from the tangent vectors of a structured manifold to the total space of the bundle. -/
noncomputable def total (N : StructuredSubset F E n V) (v : N.carrier)
    (u : tangentSpace N.carrier (v : V)) : TotalSpace F E :=
  TotalSpace.mk' F (N.base v) (N.triv v u)

theorem total_congr (N : StructuredSubset F E n V) {v v' : N.carrier}
    {u : tangentSpace N.carrier (v : V)} {u' : tangentSpace N.carrier (v' : V)}
    (hv : (v : V) = v') (hu : (u : V) = u') : N.total v u = N.total v' u' := by
  obtain ⟨v, hv₁⟩ := v
  obtain ⟨v', hv₂⟩ := v'
  obtain ⟨u, hu₁⟩ := u
  obtain ⟨u', hu₂⟩ := u'
  subst hv hu
  rfl

/-- Fitting cuts give a constant homotopy that fits. -/
theorem Fits.toHomotopy {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ} {I : Cuts a b}
    (h : N.Fits f I) : N.FitsHomotopy (fun z => f z.1) I I := by
  obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := h
  refine ⟨⟨C, hCM, hC, fun p v hv hv' => hbox v hv ?_⟩, fun p => ?_⟩
  · rwa [Cuts.lerp_self] at hv'
  · rw [Cuts.lerp_self]
    exact ht

variable [FiniteDimensional ℝ V]

/-- Fitting passes along a correspondence of manifolds and functions. -/
theorem Fits.transport {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ} {I : Cuts a b}
    (hN : N.Fits f I) {N' : StructuredSubset F E n V'} {g : V → V'} {h : V' → V}
    (hg : ContDiff ℝ ∞ g) (hgM : MapsTo g N.carrier N'.carrier)
    (hhM : MapsTo h N'.carrier N.carrier) (hgh : LeftInvOn g h N'.carrier)
    (hf : ContDiff ℝ ∞ f) {f' : V' → Fin (1 + 1) → ℝ} (hf' : ContDiff ℝ ∞ f')
    (hff' : EqOn (f' ∘ g) f N.carrier) : N'.Fits f' I := by
  obtain ⟨⟨C, hCM, hC, hbox⟩, ht⟩ := hN
  have hfv : ∀ v' ∈ N'.carrier, f (h v') = f' v' := fun v' hv' =>
    (hff' (hhM hv')).symm.trans (congrArg f' (hgh hv'))
  refine ⟨⟨g '' C, (image_mono hCM).trans hgM.image_subset, hC.image hg.continuous,
    fun v' hv' hv'' => ⟨h v', hbox _ (hhM hv') (by rwa [hfv v' hv']), hgh hv'⟩⟩, ?_⟩
  intro i j v' hv' hbox' ha hb w
  rw [← hfv v' hv'] at hbox' ha hb
  obtain ⟨u, hu, hui⟩ := ht i j (h v') (hhM hv') hbox' ha hb w
  refine ⟨fderiv ℝ g (h v') u, ?_, fun i' hi' => ?_⟩
  · have := fderiv_mem_tangentSpace_of_mapsTo N.isSubmanifold (hhM hv')
      (hg.differentiable (by simp) _) hgM hu
    rwa [hgh hv'] at this
  · have hf'g := fderiv_apply_eq_of_eqOn N.isSubmanifold (hhM hv')
      ((hf'.differentiable (by simp) _).comp _ (hg.differentiable (by simp) (h v')))
      (hf.differentiable (by simp) _) hff' hu
    rw [fderiv_comp _ (hf'.differentiable (by simp) _) (hg.differentiable (by simp) _),
      hgh hv', ContinuousLinearMap.comp_apply] at hf'g
    rw [hf'g]
    exact hui i' hi'

variable [FiniteDimensional ℝ V'] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- **Transport**: manifolds with structures and functions that correspond give cells in one path
component. -/
theorem piZero_mk_cell_eq_of_transport (N : StructuredSubset F E n V)
    (N' : StructuredSubset F E n V') {g : V → V'} {h : V' → V} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hgM : MapsTo g N.carrier N'.carrier)
    (hhM : MapsTo h N'.carrier N.carrier) (hhg : LeftInvOn h g N.carrier)
    (hgh : LeftInvOn g h N'.carrier)
    (hstr : ∀ (v : N.carrier) (u : tangentSpace N.carrier (v : V))
      (u' : tangentSpace N'.carrier ((⟨g v, hgM v.2⟩ : N'.carrier) : V')),
      (u' : V') = fderiv ℝ g v u → N'.total ⟨g v, hgM v.2⟩ u' = N.total v u)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {f' : V' → Fin (1 + 1) → ℝ}
    (hf' : ContDiff ℝ ∞ f') (hff' : EqOn (f' ∘ g) f N.carrier) {I : Cuts a b} (hN : N.Fits f I) :
    SSet.π₀.mk (N.cell f hf I hN) =
      SSet.π₀.mk (N'.cell f' hf' I (hN.transport hg hgM hhM hgh hf hf' hff')) := by
  have hN' : N'.Fits f' I := hN.transport hg hgM hhM hgh hf hf' hff'
  let R := Module.finrank ℝ V
  let R' := Module.finrank ℝ V'
  let r := R + R' + R'
  let cV : V →L[ℝ] Fin R → ℝ := (coords V : V →L[ℝ] Fin R → ℝ)
  let cV' : V' →L[ℝ] Fin R' → ℝ := (coords V' : V' →L[ℝ] Fin R' → ℝ)
  let P : V →L[ℝ] Fin r → ℝ := (padCLM R r).comp cV
  let P' : V' →L[ℝ] Fin r → ℝ := (padCLM R' r).comp cV'
  let Q : V' →L[ℝ] Fin r → ℝ := (placeCLM R' r (R + R')).comp cV'
  have hPQ : ∀ (c d : ℝ) (x : V) (y : V'), c • P x + d • Q y = 0 → c • x = 0 ∧ d • y = 0 :=
    fun c d x y hxy => by
      obtain ⟨h1, h2⟩ := smul_padCLM_add_smul_placeCLM_eq_zero (by omega) (by omega) hxy
      exact ⟨(coords V).injective (by rw [map_smul, map_zero]; exact h1),
        (coords V').injective (by rw [map_smul, map_zero]; exact h2)⟩
  have hP'Q : ∀ (c d : ℝ) (x y : V'), c • P' x + d • Q y = 0 → c • x = 0 ∧ d • y = 0 :=
    fun c d x y hxy => by
      obtain ⟨h1, h2⟩ := smul_padCLM_add_smul_placeCLM_eq_zero (by omega) (by omega) hxy
      exact ⟨(coords V').injective (by rw [map_smul, map_zero]; exact h1),
        (coords V').injective (by rw [map_smul, map_zero]; exact h2)⟩
  -- from the linear coordinates of `V` to the graph
  have heA : ∀ (p : ℝ) (v : V), HasFDerivAt (fun w => P w + p • Q (g w))
      (P + p • Q.comp (fderiv ℝ g v)) v := fun p v =>
    P.hasFDerivAt.add
        ((Q.hasFDerivAt.comp v (hg.differentiable (by simp) v).hasFDerivAt).const_smul p)
  let A := N.toFamily.modelWith (fun z : V × ℝ => P z.1 + z.2 • Q (g z.1))
    ((P.contDiff.comp contDiff_fst).add
        (contDiff_snd.smul (Q.contDiff.comp (hg.comp contDiff_fst))))
    (fun p _ x _ y _ hxy => by
      have h1 : (1 : ℝ) • P (x - y) + (1 : ℝ) • Q (p • (g x - g y)) = 0 := by
        rw [map_sub, map_smul, map_sub, smul_sub]
        linear_combination (norm := module) hxy
      simpa [sub_eq_zero] using (hPQ _ _ _ _ h1).1)
    (fun v _ p _ => by
      rw [(heA p v).fderiv, injective_iff_map_eq_zero]
      intro x hx
      have h1 : (1 : ℝ) • P x + p • Q (fderiv ℝ g v x) = 0 := by simpa using hx
      simpa using (hPQ _ _ _ _ h1).1)
    (fun z => f z.1) (hf.comp contDiff_fst)
  -- from the graph to the coordinates of `V'` far to the right
  have heB : ∀ (p : ℝ) (v : V'), HasFDerivAt (fun w => p • P (h w) + Q w)
      (p • P.comp (fderiv ℝ h v) + Q) v := fun p v =>
    (((P.hasFDerivAt.comp v (hh.differentiable (by simp) v).hasFDerivAt).const_smul p)).add
      Q.hasFDerivAt
  let B := N'.toFamily.modelWith (fun z : V' × ℝ => z.2 • P (h z.1) + Q z.1)
    ((contDiff_snd.smul (P.contDiff.comp (hh.comp contDiff_fst))).add
        (Q.contDiff.comp contDiff_fst))
    (fun p _ x _ y _ hxy => by
      have h1 : (1 : ℝ) • P (p • (h x - h y)) + (1 : ℝ) • Q (x - y) = 0 := by
        rw [map_sub, map_smul, map_sub, smul_sub]
        linear_combination (norm := module) hxy
      simpa [sub_eq_zero] using (hPQ _ _ _ _ h1).2)
    (fun v _ p _ => by
      rw [(heB p v).fderiv, injective_iff_map_eq_zero]
      intro x hx
      have h1 : p • P (fderiv ℝ h v x) + (1 : ℝ) • Q x = 0 := by simpa using hx
      simpa using (hPQ _ _ _ _ h1).2)
    (fun z => f' z.1) (hf'.comp contDiff_fst)
  -- back to the linear coordinates of `V'`
  have hC : ∀ (p : ℝ) (x : V'), (1 - p) • P' x + p • Q x = 0 → x = 0 := fun p x hx => by
    obtain ⟨h1, h2⟩ := hP'Q _ _ _ _ hx
    simpa [← add_smul] using congrArg₂ (· + ·) h1 h2
  have heC : ∀ (p : ℝ) (v : V'), HasFDerivAt (fun w => (1 - p) • P' w + p • Q w)
      ((1 - p) • P' + p • Q) v := fun p v =>
    (P'.hasFDerivAt.const_smul (1 - p)).add (Q.hasFDerivAt.const_smul p)
  let C := N'.toFamily.modelWith (fun z : V' × ℝ => (1 - z.2) • P' z.1 + z.2 • Q z.1)
    (((contDiff_const.sub contDiff_snd).smul (P'.contDiff.comp contDiff_fst)).add
      (contDiff_snd.smul (Q.contDiff.comp contDiff_fst)))
    (fun p _ x _ y _ hxy => sub_eq_zero.1 (hC p _ (by
      rw [map_sub, map_sub, smul_sub, smul_sub]
      linear_combination (norm := module) hxy)))
    (fun v _ p _ => by
      rw [(heC p v).fderiv, injective_iff_map_eq_zero]
      exact fun x hx => hC p x (by simpa using hx))
    (fun z => f' z.1) (hf'.comp contDiff_fst)
  have hA : ∀ p : Icc (0 : ℝ) 1, A.Fits I fun _ => p.1 := fun p =>
    N.toFamily.fits_modelWith (p := p) hN
  have hB : ∀ p : Icc (0 : ℝ) 1, B.Fits I fun _ => p.1 := fun p =>
    N'.toFamily.fits_modelWith (p := p) hN'
  have hC' : ∀ p : Icc (0 : ℝ) 1, C.Fits I fun _ => p.1 := fun p =>
    N'.toFamily.fits_modelWith (p := p) hN'
  have eA : SSet.π₀.mk (A.cell I 0 (hA 0)) = SSet.π₀.mk (A.cell I 1 (hA 1)) :=
    A.piZero_mk_cell_zero_eq (N.toFamily.fits_modelWith_edgeParam hN.toHomotopy) _ _
  have eB : SSet.π₀.mk (B.cell I 0 (hB 0)) = SSet.π₀.mk (B.cell I 1 (hB 1)) :=
    B.piZero_mk_cell_zero_eq (N'.toFamily.fits_modelWith_edgeParam hN'.toHomotopy) _ _
  have eC : SSet.π₀.mk (C.cell I 0 (hC' 0)) = SSet.π₀.mk (C.cell I 1 (hC' 1)) :=
    C.piZero_mk_cell_zero_eq (N'.toFamily.fits_modelWith_edgeParam hN'.toHomotopy) _ _
  have eA₀ : A.cell I 0 (hA 0) = N.cell f hf I hN :=
    N.toFamily.cell_modelWith_eq (p := 0) (by omega) (fun w => by simp [P, cV, R]) (hA 0) hN
  have eC₀ : C.cell I 0 (hC' 0) = N'.cell f' hf' I hN' :=
    N'.toFamily.cell_modelWith_eq (p := 0) (by omega) (fun w => by simp [P', cV', R']) (hC' 0) hN'
  have eBC : B.cell I 0 (hB 0) = C.cell I 1 (hC' 1) := by
    refine Model.single_eq_of_graph_eq _ _ rfl ?_
    have hd : ∀ (v u : V'), fderiv ℝ (fun w => B.map (w, (0 : Icc (0 : ℝ) 1).1)) v u =
        fderiv ℝ (fun w => C.map (w, (1 : Icc (0 : ℝ) 1).1)) v u := fun v u => by
      congr 2
      funext w
      simp [B, C, StructuredFamily.modelWith]
    have hm : ∀ v : V', B.map (v, (0 : Icc (0 : ℝ) 1).1) = C.map (v, (1 : Icc (0 : ℝ) 1).1) :=
      fun v => by simp [B, C, StructuredFamily.modelWith]
    ext z
    constructor <;> rintro ⟨v, s, u, hbox, rfl⟩
    · exact ⟨v, s, u, hbox, by rw [hm, hd]; rfl⟩
    · exact ⟨v, s, u, hbox, by rw [hm, hd]; rfl⟩
  have eAB : A.cell I 1 (hA 1) = B.cell I 1 (hB 1) := by
    refine Model.single_eq_of_graph_eq _ _ rfl ?_
    have hdA : ∀ v u : V, fderiv ℝ (fun w => A.map (w, (1 : Icc (0 : ℝ) 1).1)) v u =
        (P u + Q (fderiv ℝ g v u), fderiv ℝ f v u) := fun v u => by
      rw [show fderiv ℝ (fun w => A.map (w, (1 : Icc (0 : ℝ) 1).1)) v = _ from
        N.toFamily.fderiv_modelWith_map v _, ContinuousLinearMap.prod_apply, (heA _ v).fderiv]
      simp
    have hdB : ∀ v u : V', fderiv ℝ (fun w => B.map (w, (1 : Icc (0 : ℝ) 1).1)) v u =
        (P (fderiv ℝ h v u) + Q u, fderiv ℝ f' v u) := fun v u => by
      rw [show fderiv ℝ (fun w => B.map (w, (1 : Icc (0 : ℝ) 1).1)) v = _ from
        N'.toFamily.fderiv_modelWith_map v _, ContinuousLinearMap.prod_apply, (heB _ v).fderiv]
      simp
    have hmA : ∀ v, A.map (v, (1 : Icc (0 : ℝ) 1).1) = (P v + Q (g v), f v) := fun v => by
      simp [A, StructuredFamily.modelWith]
    have hmB : ∀ v, B.map (v, (1 : Icc (0 : ℝ) 1).1) = (P (h v) + Q v, f' v) := fun v => by
      simp [B, StructuredFamily.modelWith]
    -- a point of the first manifold and its image
    have key : ∀ (v : N.carrier) (u : tangentSpace N.carrier (v : V)),
        ∃ u' : tangentSpace N'.carrier ((⟨g v, hgM v.2⟩ : N'.carrier) : V'),
          (u' : V') = fderiv ℝ g v u ∧
          A.map (v, (1 : Icc (0 : ℝ) 1).1) = B.map (g v, (1 : Icc (0 : ℝ) 1).1) ∧
          fderiv ℝ (fun w => A.map (w, (1 : Icc (0 : ℝ) 1).1)) v u =
            fderiv ℝ (fun w => B.map (w, (1 : Icc (0 : ℝ) 1).1)) (g v) u' := by
      intro v u
      refine ⟨⟨fderiv ℝ g v u, fderiv_mem_tangentSpace_of_mapsTo N.isSubmanifold v.2
        (hg.differentiable (by simp) _) hgM u.2⟩, rfl, ?_, ?_⟩
      · rw [hmA, hmB, hhg v.2, ← hff' v.2]
        rfl
      · rw [hdA, hdB, fderiv_fderiv_eq_self N.isSubmanifold v.2 (hg.differentiable (by simp) _)
          (hh.differentiable (by simp) _) hhg u.2]
        refine Prod.ext rfl ?_
        have := fderiv_apply_eq_of_eqOn N.isSubmanifold v.2
          ((hf'.differentiable (by simp) _).comp _ (hg.differentiable (by simp) (v : V)))
          (hf.differentiable (by simp) _) hff' u.2
        rwa [fderiv_comp _ (hf'.differentiable (by simp) _) (hg.differentiable (by simp) _),
          ContinuousLinearMap.comp_apply, eq_comm] at this
    ext z
    constructor
    · rintro ⟨v, s, u, hbox, rfl⟩
      obtain ⟨u', hu', hm, hd⟩ := key v u
      refine ⟨⟨g v, hgM v.2⟩, s, u', by rw [← hm]; exact hbox, ?_⟩
      rw [hm, hd]
      exact Prod.ext rfl (hstr v u u' hu').symm
    · rintro ⟨v', s, u', hbox, rfl⟩
      let v : N.carrier := ⟨h v', hhM v'.2⟩
      let u : tangentSpace N.carrier (v : V) := ⟨fderiv ℝ h v' u',
        fderiv_mem_tangentSpace_of_mapsTo N'.isSubmanifold v'.2 (hh.differentiable (by simp) _) hhM
          u'.2⟩
      obtain ⟨w', hw', hm, hd⟩ := key v u
      have hv : g v = (v' : V') := hgh v'.2
      have hu : (w' : V') = (u' : V') := hw'.trans
        (fderiv_fderiv_eq_self N'.isSubmanifold v'.2 (hh.differentiable (by simp) _)
          (hg.differentiable (by simp) _) hgh u'.2)
      rw [hv] at hm
      replace hd := hd.trans (congrArg₂
        (fun x y => fderiv ℝ (fun w => B.map (w, (1 : Icc (0 : ℝ) 1).1)) x y) hv hu)
      refine ⟨v, s, u, by rw [hm]; exact hbox, ?_⟩
      rw [hm, hd]
      exact Prod.ext rfl ((N'.total_congr (v := v') (v' := ⟨g v, hgM v.2⟩) hv.symm hu.symm).trans
        (hstr v u w' hw'))
  rw [← eA₀, eA, eAB, ← eB, eBC, ← eC, eC₀]

end StructuredSubset

end HigherBord
