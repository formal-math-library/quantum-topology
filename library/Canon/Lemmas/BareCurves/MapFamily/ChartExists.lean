/-
The curves near a holomorphic curve with an onto equation are one smooth family.
-/
import Canon.Lemmas.Analysis.ZeroFamily
import Canon.Lemmas.BareCurves.MapFamily.MarkedExists
import Canon.Lemmas.BareCurves.MapFamily.MarkedNear
import Canon.Lemmas.BareCurves.MapFamily.Tangent

/-!
# Charts of curves exist

Of the holomorphic maps near a curve those are kept that have given marks.

## Main results

* `BareCurves.IsMarkedFamily.isOntoFor`: the equation is onto at all maps of a family.
* `BareCurves.IsMarkedFamily.exists_forall_eq`: maps with the same marks are isomorphic in one way.
* `BareCurves.IsMarkedFamily.exists_family`: the maps with given marks are a smooth family.
* `BareCurves.exists_isChart_of_isTotallyReal`, `BareCurves.exists_isChart`: **charts exist** if the
  linearised equation is onto.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Points near a third one are near each other. -/
theorem exists_forall_mem_of_mem {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {D : Set (S × S)} (hD : D ∈ 𝓝ˢ (diagonal S)) :
    ∃ U ∈ 𝓝ˢ (diagonal S), ∀ a b c, (a, c) ∈ U → (b, c) ∈ U → (a, b) ∈ D := by
  let := uniformSpaceOfCompactR1 (γ := S)
  rw [nhdsSet_diagonal_eq_uniformity] at hD ⊢
  obtain ⟨U, hU, h1, h2⟩ := comp_symm_mem_uniformity_sets hD
  exact ⟨U, hU, fun a b c ha hb => h2 ⟨c, ha, h1.symm _ _ hb⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Family

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {K F : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {J' : P → S → EndoField E X} {Q : Set S} {r : ℝ}
  {j : K → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {y : K × F → P}
  {w : K × F → S → X} {H : S → X → EuclideanSpace ℝ (Fin 2)}
  (h : IsMarkedFamily i J' Q r j y w H)
include h

/-- The linearised equation is onto at all maps of the family. -/
theorem IsMarkedFamily.isOntoFor {x : K × F} (hx : x ∈ ball 0 r) {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
    {v : T → X} (hθ : Straightens (j x.1) θ) (hv : v ∘ θ = w x) :
    IsOntoFor i (fun e q => J' e (θ.symm q)) (y x) v := by
  intro f hf hfJ
  have hw := h.isSolutionFamily.isMapSolution x hx
  let f' (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := (f (θ p)).comp (surfaceDeriv θ p)
  have hf' : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨w x b.1, f' b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    have h1 := hf.comp (θ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp))
    rw [← hv]
    exact h1
  have hvx (q : T) : w x (θ.symm q) = v q := by rw [← hv, comp_apply, θ.apply_symm_apply]
  obtain ⟨c, ξ, hξ, h1⟩ := h.isSolutionFamily.isOntoAt x hx f' hf' fun p b => by
    have h1 := hfJ (θ p) (surfaceDeriv θ p b)
    simp only [θ.symm_apply_apply] at h1
    rw [← hvx, θ.symm_apply_apply] at h1
    exact (congrArg (f (θ p)) (hθ p b)).trans h1
  have hξ' : IsSmoothAlong v (ξ ∘ θ.symm) := (hξ.1.comp θ.symm.contMDiff).congr fun q =>
    congrArg (fun z : X => (⟨z, ξ (θ.symm q)⟩ : TangentBundle 𝓘(ℝ, E) X)) (hvx q).symm
  refine ⟨c, ξ ∘ θ.symm, ⟨hξ', fun _ => rfl, fun q hq => ?_⟩, fun q b => ?_⟩
  · obtain ⟨m, hm, a, ha⟩ := hξ.2 _ ((BorderedRiemannSurface.apply_mem_boundary_iff θ.symm q).2 hq)
    exact ⟨m, hm.trans (hvx q), a, ha.symm⟩
  · obtain ⟨p, rfl⟩ : ∃ p, θ p = q := θ.surjective q
    obtain ⟨b, rfl⟩ : ∃ b', surfaceDeriv θ p b' = b :=
      (θ.mfderivToContinuousLinearEquiv (by simp) p).surjective b
    have h2 := mapVariation_comp (h.isSheetFamily x hx).1 (fun p b => (h.isSlice.contDiffAt
      ((ball_prod_same _ _ _).ge hx).1 p b).differentiableAt (by simp)) hθ
        ((hv ▸ hw).curveDeriv_turn hθ) hξ' 0 c p b
    have h3 : (ξ ∘ θ.symm) ∘ θ = ξ := funext fun p => congrArg ξ (θ.symm_apply_apply p)
    rw [map_zero, map_zero, map_zero, map_zero, add_zero, hv, h3] at h2
    exact h2.symm.trans (h1 p b)

/-- Maps of the family with the same marks are isomorphic near the identity in one way at most. -/
theorem IsMarkedFamily.exists_forall_eq :
    ∃ D ∈ 𝓝ˢ (diagonal S), ∀ x ∈ ball (0 : K × F) r, ∀ x' ∈ ball (0 : K × F) r,
      (∀ q ∈ Q, H q (w x q) = H q (w x' q)) → ∀ (v v' : BareMap (range i))
        (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) (θ' : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v'.carrier),
        Straightens (j x.1) θ → v.toFun ∘ θ = w x → Straightens (j x'.1) θ' →
          v'.toFun ∘ θ' = w x' → ∀ e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v'.carrier,
            IsBiholomorphism e → v'.toFun ∘ e = v.toFun → (∀ p, (p, θ'.symm (e (θ p))) ∈ D) →
              x.1 = x'.1 ∧ ∀ p, e (θ p) = θ' p := by
  obtain ⟨D, hD, h1⟩ := h.isSlice.eq_of_map
  choose! N hN hNi using h.isMarking.exists_injOn
  have h2 : ⋂ q ∈ Q, {p : S × S | p.1 = q → p.2 ∈ N q} ∈ 𝓝ˢ (diagonal S) := by
    refine (biInter_mem h.finite).2 fun q hq => mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨p, _⟩ (rfl : p = _)
    by_cases hp : p = q
    · subst hp
      exact mem_of_superset (prod_mem_nhds univ_mem (hN p hq)) fun x hx _ => hx.2
    · exact mem_of_superset (prod_mem_nhds (isOpen_compl_singleton.mem_nhds hp) univ_mem)
        fun x hx hxq => (hx.1 hxq).elim
  refine ⟨_, inter_mem hD h2, fun x hx x' hx' hH v v' θ θ' hθ hv hθ' hv' e he hev heD => ?_⟩
  let g := (θ.trans e).trans θ'.symm
  have hg (p) : θ' (g p) = e (θ p) := θ'.apply_symm_apply _
  have hw (p) : w x' (g p) = w x p := by
    rw [← hv, ← hv', comp_apply, hg]
    exact congrFun hev (θ p)
  have hd (p b) : surfaceDeriv θ' (g p) (surfaceDeriv g p b) =
      surfaceDeriv e (θ p) (surfaceDeriv θ p b) := by
    have h3 := mfderiv_comp p (θ'.mdifferentiable (by simp) (g p)) (g.mdifferentiable (by simp) p)
    have h4 := mfderiv_comp p (e.mdifferentiable (by simp) (θ p)) (θ.mdifferentiable (by simp) p)
    rw [show θ' ∘ g = e ∘ θ from funext hg, h4] at h3
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L b) h3.symm
  have hx₁ := ((ball_prod_same _ _ _).ge hx).1
  have h3 := h1 _ hx₁ _ ((ball_prod_same _ _ _).ge hx').1 g (fun p b => by
    refine (θ'.mfderivToContinuousLinearEquiv (by simp) (g p)).injective ?_
    refine (hd p _).trans (Eq.trans ?_ (hθ' (g p) _).symm)
    refine (congrArg (surfaceDeriv e (θ p)) (hθ p b)).trans ((surfaceDeriv_turn he _ _).trans ?_)
    exact congrArg turn (hd p b).symm) (fun q hq => hNi q hq x' hx'
      (mem_iInter₂.1 (heD q).2 q hq rfl) (mem_of_mem_nhds (hN q hq))
        ((congrArg (H q) (hw q)).trans (hH q hq))) fun p => (heD p).1
  exact ⟨h3.1, fun p => by rw [← hg, h3.2, id]⟩

/-- The maps of a marked family with the marks of the map at zero are a smooth family. -/
theorem IsMarkedFamily.exists_family [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ F] (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) :
    ∃ (d : ℕ) (ρ : ℝ) (φ : (Fin d → ℝ) → K × F), 0 < ρ ∧ ContDiffOn ℝ ∞ φ (ball 0 ρ) ∧ φ 0 = 0 ∧
      MapsTo φ (ball 0 ρ) (ball 0 r) ∧ InjOn φ (ball 0 ρ) ∧
      (∀ z ∈ ball 0 ρ, (∀ q ∈ Q, H q (w (φ z) q) = H q (w 0 q)) ∧ Injective (fderiv ℝ φ z) ∧
        ∀ a, (∀ q ∈ Q, fderiv ℝ (fun x => H q (w x q)) (φ z) a = 0) ↔ ∃ c, fderiv ℝ φ z c = a) ∧
      ∀ z ∈ ball 0 ρ, ∀ O ∈ 𝓝 z, ∀ᶠ x in 𝓝 (φ z), (∀ q ∈ Q, H q (w x q) = H q (w 0 q)) →
        ∃ c ∈ O, φ c = x := by
  have := h.finite.fintype
  have hd {x} (hx : x ∈ ball (0 : K × F) r) (q) (hq : q ∈ Q) :
      ContDiffAt ℝ ∞ (fun x => H q (w x q)) x := by
    have h1 := h.isSolutionFamily.contMDiffOn.contMDiffAt (x := (x, q))
      (prod_mem_nhds (isOpen_ball.mem_nhds hx) univ_mem)
    exact ((h.isMarking.contMDiffAt q hq x hx).comp x (f := fun x => w x q) (h1.comp x
      (f := fun x : K × F => (x, q)) (contMDiffAt_id.prodMk contMDiffAt_const))).contDiffAt
  let G (x : K × F) (q : Q) : EuclideanSpace ℝ (Fin 2) := H q (w x q) - H q (w 0 q)
  have hG : ContDiffOn ℝ ∞ G (ball 0 r) :=
    contDiffOn_pi.2 fun q x hx => ((hd hx q q.2).sub contDiffAt_const).contDiffWithinAt
  have hG' {x : K × F} (hx : x ∈ ball 0 r) (a : K × F) (q : Q) :
      fderiv ℝ G x a q = fderiv ℝ (fun x => H q (w x q)) x a := by
    rw [fderiv_pi fun q : Q => ((hd hx q q.2).sub contDiffAt_const).differentiableAt (by simp)]
    exact congrArg (fun L : K × F →L[ℝ] _ => L a) (fderiv_sub_const _)
  have h0 : (0 : K × F) ∈ ball 0 r := mem_ball_self h.isSlice.pos
  have hGs : Surjective (fderiv ℝ G 0) := fun a => by
    classical
    obtain ⟨x', -, h1, -⟩ := h.exists_tilt hi h0 (θ := .refl (𝓡∂ 2) S ∞) (v := w 0)
      (straightens_refl h.isSlice.apply_zero) rfl fun q => if hq : q ∈ Q then a ⟨q, hq⟩ else 0
    exact ⟨x', funext fun q => (hG' h0 x' q).trans ((h1 q q.2).trans (dif_pos q.2))⟩
  obtain ⟨d, ρ, φ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_contDiffOn_zeros h.isSlice.pos hG (funext fun q => sub_self _) hGs
  refine ⟨d, ρ, φ, h1, h2, h3, h4, h5, fun z hz => ⟨fun q hq => ?_, (h6 z hz).2.1,
    fun a => ⟨fun ha => ?_, ?_⟩⟩, fun z hz O hO => ?_⟩
  · exact sub_eq_zero.1 (congrFun (h6 z hz).1 ⟨q, hq⟩)
  · exact (h6 z hz).2.2 a (funext fun q => (hG' (h4 hz) a q).trans (ha q q.2))
  · rintro ⟨c, rfl⟩ q hq
    have h8 := ((hG.contDiffAt (isOpen_ball.mem_nhds (h4 hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z ((h2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have h9 := h8.unique ((hasFDerivAt_const 0 z).congr_of_eventuallyEq
      (mem_of_superset (isOpen_ball.mem_nhds hz) fun z hz => (h6 z hz).1))
    exact (hG' (h4 hz) _ ⟨q, hq⟩).symm.trans (congrFun
      (congrArg (fun L : (Fin d → ℝ) →L[ℝ] Q → EuclideanSpace ℝ (Fin 2) => L c) h9) ⟨q, hq⟩)
  · filter_upwards [h7 z hz O hO] with x hx hxq
    exact hx (funext fun q => sub_eq_zero.2 (hxq q q.2))

end Family

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X}

/-- **Charts exist.**  If the threefold is totally real and the linearised equation of a curve is
onto, then the curves near it form one smooth family, up to reparametrisation. -/
theorem exists_isChart_of_isTotallyReal [FiniteDimensional ℝ P]
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : ∀ᶠ e in 𝓝 0, ∀ p, IsSmoothFamily (fun e => J' e p) e) (hJ' : IsSheetFamily J' 0 u.toFun)
    (hr : ∀ p m v v', threefoldDeriv (E := E) i m v =
      structureAt (J' 0 p) (i m) (threefoldDeriv i m v') → v = 0)
    (hu : u.IsHolomorphic (J' 0)) (hs : IsOntoFor i J' 0 u.toFun) :
    ∃ (d : ℕ) (r : ℝ) (y : (Fin d → ℝ) → P) (v : (Fin d → ℝ) → BareMap (range i))
      (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier), IsChart i u J' r y v θ := by
  obtain ⟨k, l, Q, r, j, y, w, H, h, hw0, hv⟩ := exists_isMarkedFamily hi hJ hJ' hr hu hs
  have hi' := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
  have hv' (x : (Fin k → ℝ) × (Fin l → ℝ)) : ∃ (v : BareMap (range i))
      (θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), x ∈ ball 0 r →
        Straightens (j x.1) θ ∧ v.toFun ∘ θ = w x := by
    by_cases hx : x ∈ ball 0 r
    · obtain ⟨v, θ, h⟩ := hv x hx
      exact ⟨v, θ, fun _ => h⟩
    · exact ⟨u, .refl _ _ _, fun h => (hx h).elim⟩
  choose v θ hθ using hv'
  obtain ⟨d, ρ, φ, hρ, hφ, hφ0, hφb, hφi, hφH, hφn⟩ := h.exists_family hi'
  have hd (z) (hz : z ∈ ball 0 ρ) := ((hφ.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hy (z) (hz : z ∈ ball 0 ρ) := ((h.isSolutionFamily.contDiffOn.contDiffAt
    (isOpen_ball.mem_nhds (hφb hz))).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨D, hD, hDe⟩ := h.exists_forall_eq
  have hww (z) (hz : z ∈ ball 0 ρ) (z') (hz' : z' ∈ ball 0 ρ) (q) (hq : q ∈ Q) :
      H q (w (φ z) q) = H q (w (φ z') q) := ((hφH z hz).1 q hq).trans ((hφH z' hz').1 q hq).symm
  refine ⟨d, ρ, fun z => y (φ z), fun z => v (φ z), fun z => θ (φ z), {
    pos := hρ
    apply_zero := ?_
    contDiffOn := h.isSolutionFamily.contDiffOn.comp hφ hφb
    contMDiffOn := ?_
    exists_surface := ⟨fun z => j (φ z).1, ?_, fun z hz => (hθ _ (hφb hz)).1⟩
    isSheetFamily := fun z hz => (hθ _ (hφb hz)).2 ▸ h.isSheetFamily _ (hφb hz)
    isHolomorphic := fun z hz => IsMapSolution.bareMap_isHolomorphic
      ((hθ _ (hφb hz)).2.symm ▸ h.isSolutionFamily.isMapSolution _ (hφb hz)) (hθ _ (hφb hz)).1
    isOntoFor := fun z hz => h.isOntoFor (hφb hz) (hθ _ (hφb hz)).1 (hθ _ (hφb hz)).2
    existsUnique_tangent := fun z hz c ξ hξ β hβ hβξ => ?_
    exists_unique := ?_
    comp_eq := ⟨D, hD, fun z hz z' hz' e he hev heD => funext (hDe _ (hφb hz) _ (hφb hz')
      (hww z hz z' hz') _ _ _ _ (hθ _ (hφb hz)).1 (hθ _ (hφb hz)).2 (hθ _ (hφb hz')).1
        (hθ _ (hφb hz')).2 e he hev heD).2⟩ }⟩
  · have h1 := hθ _ (hφb (mem_ball_self hρ))
    exact ⟨by rw [hφ0, h.isSolutionFamily.apply_zero.1], (straightens_refl fun p => by
      rw [hφ0]
      exact h.isSlice.apply_zero p).isBiholomorphism_trans h1.1, h1.2.trans (hφ0 ▸ hw0)⟩
  · have h1 : ContMDiffOn (𝓘(ℝ, Fin d → ℝ).prod (𝓡∂ 2))
        (𝓘(ℝ, (Fin k → ℝ) × (Fin l → ℝ)).prod (𝓡∂ 2)) ∞
        (fun x : (Fin d → ℝ) × u.carrier => (φ x.1, x.2)) (ball 0 ρ ×ˢ univ) :=
      (hφ.contMDiffOn.comp contMDiffOn_fst fun x hx => hx.1).prodMk contMDiffOn_snd
    exact (h.isSolutionFamily.contMDiffOn.comp h1 fun x hx => ⟨hφb hx.1, mem_univ _⟩).congr
      fun x hx => congrFun (hθ _ (hφb hx.1)).2 x.2
  · have h1 : ContMDiffOn (𝓘(ℝ, Fin d → ℝ).prod (𝓡∂ 2).tangent)
        (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 2).tangent) ∞
        (fun x : (Fin d → ℝ) × TangentBundle (𝓡∂ 2) u.carrier => ((φ x.1).1, x.2))
        (ball 0 ρ ×ˢ univ) :=
      ((contDiff_fst.comp_contDiffOn hφ).contMDiffOn.comp contMDiffOn_fst fun x hx => hx.1).prodMk
        contMDiffOn_snd
    have h2 (z) (hz : z ∈ ball 0 ρ) : (φ z).1 ∈ ball (0 : Fin k → ℝ) r :=
      ((ball_prod_same _ _ _).ge (hφb hz)).1
    exact h.isSlice.contMDiffOn.comp h1 fun x hx => ⟨h2 _ hx.1, mem_univ _⟩
  · obtain ⟨x', ⟨h1, h2, η, h3, h4, h5⟩, h6⟩ := h.existsUnique_tangent hi' (hφb hz)
      (hθ _ (hφb hz)).1 (hθ _ (hφb hz)).2 hξ hβ hβξ
    obtain ⟨a, rfl⟩ := ((hφH z hz).2.2 x').1 h1
    have hyd (a) : fderiv ℝ (fun z => y (φ z)) z a = fderiv ℝ y (φ z) (fderiv ℝ φ z a) :=
      congrArg (fun L : (Fin d → ℝ) →L[ℝ] P => L a) ((hy z hz).comp z (hd z hz)).fderiv
    have hwd (p a) : (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun z => (v (φ z)).toFun (θ (φ z) p)) z :
        (Fin d → ℝ) →L[ℝ] E) a = (mfderiv 𝓘(ℝ, (Fin k → ℝ) × (Fin l → ℝ)) 𝓘(ℝ, E)
          (fun x => w x p) (φ z) : (Fin k → ℝ) × (Fin l → ℝ) →L[ℝ] E) (fderiv ℝ φ z a) := by
      have h7 : ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (Fin l → ℝ)) 𝓘(ℝ, E) ∞ (fun x => w x p) (φ z) :=
        (h.isSolutionFamily.contMDiffOn.contMDiffAt (x := (φ z, p)) (prod_mem_nhds
          (isOpen_ball.mem_nhds (hφb hz)) univ_mem)).comp (φ z) (f := fun x => (x, p))
            (contMDiffAt_id.prodMk contMDiffAt_const)
      have h8 := ((h7.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        (hd z hz).hasMFDerivAt).congr_of_eventuallyEq (f₁ := fun z => (v (φ z)).toFun (θ (φ z) p))
          (mem_of_superset (isOpen_ball.mem_nhds hz) fun z hz => congrFun (hθ _ (hφb hz)).2 p)
      exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] E => L a) h8.mfderiv
    refine ⟨a, ⟨(hyd a).trans h2, η, h3, h4, fun p => ?_⟩, fun a' ⟨h7, η', h8, h9, h10⟩ =>
      (hφH z hz).2.1 (h6 _ ⟨((hφH z hz).2.2 _).2 ⟨a', rfl⟩, (hyd a').symm.trans h7, η', h8, h9,
        fun p => ?_⟩)⟩
    · exact (h5 p).trans (congrArg (· + _) (hwd p a).symm)
    · exact (h10 p).trans (congrArg (· + _) (hwd p a'))
  · obtain ⟨U, hU, hUD⟩ := exists_forall_mem_of_mem hD
    refine ⟨U, hU, fun D' hD' z₀ hz₀ O hO A => ?_⟩
    have h1 := hφn z₀ hz₀ _ (inter_mem hO (isOpen_ball.mem_nhds hz₀))
    have h2 := h.eventually_exists_mem (hφb hz₀) _ _ (hθ _ (hφb hz₀)).1 (hθ _ (hφb hz₀)).2 h1
      (inter_mem hU hD') A
    filter_upwards [h2] with q hq θ' hθ' hh
    obtain ⟨x, hx, hyx, hHx, e, he, hex, heU⟩ := hq θ' hθ' hh
    obtain ⟨z, ⟨hzO, hz⟩, rfl⟩ := hx fun p hp => (hHx p hp).trans ((hφH z₀ hz₀).1 p hp)
    have h3 := (hθ _ (hφb hz)).1
    have h4 := (hθ _ (hφb hz)).2
    let g := (θ (φ z)).symm.trans e
    have hg (p) : g (θ (φ z) p) = e p := congrArg e ((θ (φ z)).symm_apply_apply p)
    have hgv : q.2.1.toFun ∘ g = (v (φ z)).toFun := funext fun p => by
      obtain ⟨p, rfl⟩ : ∃ p', θ (φ z) p' = p := (θ (φ z)).surjective p
      rw [comp_apply, hg]
      exact (congrFun hex p).trans (congrFun h4 p).symm
    have hgh := h3.isBiholomorphism_trans he
    refine ⟨z, hzO, ⟨hyx, g, hgh, hgv, fun p => by rw [hg]; exact (heU p).2⟩, ?_⟩
    rintro z' hz' ⟨hyz', e', he', hev', heU'⟩
    have h5 (p) : g (g.symm p) = p := g.apply_symm_apply p
    have h6 : (v (φ z)).toFun ∘ (e'.trans g.symm) = (v (φ z')).toFun := by
      rw [← hgv, ← hev']
      exact funext fun p => congrArg q.2.1.toFun (h5 (e' p))
    have h7 (p) : (p, (θ (φ z)).symm (e'.trans g.symm (θ (φ z') p))) ∈ D := by
      refine hUD _ _ _ (heU' p) ?_
      have h8 := (heU ((θ (φ z)).symm (e'.trans g.symm (θ (φ z') p)))).1
      rwa [← hg, (θ (φ z)).apply_symm_apply, show g (e'.trans g.symm (θ (φ z') p)) =
        e' (θ (φ z') p) from h5 _] at h8
    obtain ⟨h8, h9⟩ := hDe _ (hφb hz') _ (hφb hz) (hww z' hz' z hz) _ _ _ _ (hθ _ (hφb hz')).1
      (hθ _ (hφb hz')).2 h3 h4 (e'.trans g.symm) (he'.trans hgh.symm) h6 h7
    have h10 : w (φ z') = w (φ z) := by
      rw [← (hθ _ (hφb hz')).2, ← hev', ← hex]
      exact funext fun p =>
        congrArg q.2.1.toFun ((h5 _).symm.trans ((congrArg g (h9 p)).trans (hg p)))
    exact hφi hz' hz (h.isSolutionFamily.injOn (hφb hz') (hφb hz)
      (Prod.ext h8 (Prod.ext (hyz'.trans hyx.symm) h10)))

/-- **Charts exist** for tamed structures. -/
theorem exists_isChart [FiniteDimensional ℝ P] (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : ∀ᶠ e in 𝓝 0, ∀ p, IsSmoothFamily (fun e => J' e p) e) (hJ' : IsSheetFamily J' 0 u.toFun)
    (hσ : ∀ p, σ.IsTamed (J' 0 p)) (hu : u.IsHolomorphic (J' 0)) (hs : IsOntoFor i J' 0 u.toFun) :
    ∃ (d : ℕ) (r : ℝ) (y : (Fin d → ℝ) → P) (v : (Fin d → ℝ) → BareMap (range i))
      (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier), IsChart i u J' r y v θ :=
  exists_isChart_of_isTotallyReal hi hJ hJ'
    (fun p _ _ _ h => eq_zero_of_threefoldDeriv_eq hi (hσ p) h) hu hs

end BareCurves
