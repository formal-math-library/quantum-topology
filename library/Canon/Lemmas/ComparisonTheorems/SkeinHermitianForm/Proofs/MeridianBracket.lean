/-
The invariant of a surgery on meridians as a bracket in the 3-sphere.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.PairSurgery
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.SurfaceTube
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.LevelThreads
import Canon.Lemmas.WRT.SkeinOperator
import Canon.WRT.SkeinHermitianForm

/-!
# Surgery on meridians as a bracket in the 3-sphere

Let `S³ = H ∪ H'` be a Heegaard splitting.  Surgery on a link of the Heegaard surface, framed by the
surface, with a link of `H` beside it has an invariant.  If the linking matrix is zero, it is a
power of the constant `η` times the bracket of the link of `H` and, above it, the curves of the
surgery coloured by the Kirby colour.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.map_collarAction_thread`: the action of a coloured link of the
  collar, seen in the 3-sphere.
* `ComparisonTheorems.SkeinHermitianForm.smul_mk_empty_eq_map_collarAction`: the invariant.
-/

open Set Metric Clasper Polynomial Function Skein WRT
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {R : Type*} [CommRing R]

/-- A framed link of the thickened Heegaard surface is isotopic to one below the level zero, and the
collar of the first handlebody carries the one to the image of the other at the heights `exp t - 1`
of the bicollar. -/
theorem exists_mk_eq_and_image_collar (A : Rˣ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      SkeinModule.mk (thickenedOrientation oF) R A L =
        SkeinModule.mk (thickenedOrientation oF) R A L' ∧ (∀ q ∈ (L' : Set (F × ℝ)), q.2 < 0) ∧
      Subtype.val '' (s.collar '' (L : Set (F × ℝ))) =
        (fun q => s.bicollar (q.1, Real.exp q.2 - 1)) '' (L' : Set (F × ℝ)) := by
  let θ : ℝ → ℝ := fun t => Real.log (1 + lowerCollar t)
  have hl : ∀ t, 0 < 1 + lowerCollar t := fun t => by linarith [neg_one_lt_lowerCollar t]
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.add isReparam_lowerCollar.1).log fun t => (hl t).ne'
  have hθd : ∀ t, 0 < deriv θ t := fun t => by
    rw [(((isReparam_lowerCollar.1.differentiable (by simp) t).hasDerivAt.const_add 1).log
      (hl t).ne').deriv]
    exact div_pos (isReparam_lowerCollar.2 t) (hl t)
  have h1 := FramedLink.coe_map (Height.contMDiff_prodMap_id (IF := J) hθ)
    (injective_id.prodMap (Height.injective_of_deriv_pos hθd))
    (thickenedOrientation_preserves_prodMap_id oF (hθ.differentiable (by simp)) hθd) L
  refine ⟨_, SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_heightChange (L := L)
    contDiff_id Height.deriv_id_pos hθ hθd (by simp) h1).isotopic, fun q hq => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := h1.le hq
    exact Real.log_neg (hl p.2) (by linarith [lowerCollar_neg p.2])
  · rw [h1, image_image, image_image]
    exact image_congr fun q _ => (s.coe_collar q).trans
      (congrArg (fun t => s.bicollar (q.1, t)) (by simp [θ, Real.exp_log (hl q.2)]))

variable {s}

/-- **The action of a coloured link of the collar** on a link of the first handlebody off the
collar, seen in the 3-sphere. -/
theorem map_collarAction_thread {A : Rˣ} {L : FramedLink (𝓡 3) s.lower}
    (hd : Disjoint (range s.collar) (L : Set s.lower)) {n : ℕ}
    {b : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hb : IsBandFamily (𝓡 3) b)
    (hLb : Subtype.val '' (L : Set s.lower) = bandSet b) {k : ℕ} {a : Fin k → ℝ × ℝ → F × ℝ}
    (ha : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) a) (P : Fin k → R[X]) :
    IsBandFamily (𝓡 3)
        (Fin.append (fun i q => s.bicollar ((a i q).1, Real.exp (a i q).2 - 1)) b) ∧
      bandSet (Fin.append (fun i q => s.bicollar ((a i q).1, Real.exp (a i q).2 - 1)) b) =
        (fun q => s.bicollar (q.1, Real.exp q.2 - 1)) '' bandSet a ∪ bandSet b ∧
      SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val
        (BHMVSpace.collarAction s R A (threadFamily (thickenedOrientation oF) A P a)
          (SkeinModule.mk s.lowerOrientation R A L)) =
      threadFamily s.orientation A (Fin.append P fun _ => X)
        (Fin.append (fun i q => s.bicollar ((a i q).1, Real.exp (a i q).2 - 1)) b) := by
  let e : ℝ → ℝ := fun t => Real.exp t - 1
  let B : F × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := s.bicollar ∘ Prod.map id e
  have he : ContDiff ℝ ∞ e := Real.contDiff_exp.sub contDiff_const
  have hed : ∀ t, 0 < deriv e t := fun t => by
    rw [((Real.hasDerivAt_exp t).sub_const 1).deriv]
    exact Real.exp_pos t
  have he' : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (id : F → F) e) :=
    Height.contMDiff_prodMap_id he
  have hB : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ B := s.isLocalDiffeomorph.contMDiff.comp he'
  have hBi : Injective B :=
    s.injective.comp (injective_id.prodMap (Height.injective_of_deriv_pos hed))
  have hBo : (thickenedOrientation oF).Preserves s.orientation B := fun q => (s.preserves _).comp
    (thickenedOrientation_preserves_prodMap_id oF (he.differentiable (by simp)) hed q)
    (s.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)) (he'.mdifferentiableAt (by simp))
  have hdisj : Disjoint (range B) (bandSet b) := by
    rw [← hLb, disjoint_left]
    rintro _ ⟨⟨x, t⟩, rfl⟩ ⟨p, hp, hpB⟩
    have h0 : e t < 0 := (s.isSplittingCollar.mem_left_iff x (e t)).1
      (hpB ▸ p.2 : B (x, t) ∈ s.lower)
    obtain ⟨u, hu⟩ := exists_lowerCollar_eq (t := e t) (by linarith [Real.exp_pos t]) h0
    exact disjoint_left.1 hd ⟨(x, u), Subtype.ext ((s.coe_collar _).trans
      ((congrArg (fun t => s.bicollar (x, t)) hu).trans hpB.symm))⟩ hp
  obtain ⟨Λ, hΛ⟩ := KCF.exists_linearMap_thread_append (R := R) (A := A) hB hBi hBo hb hdisj
    fun _ => (X : R[X])
  have hab := ha.comp_append hB hBi hBo hb hdisj
  refine ⟨hab.1, hab.2, Eq.trans ?_ (hΛ _ _ P ha)⟩
  refine (LinearMap.congr_fun (SkeinModule.hom_ext _ R A (g := Λ)
    (g' := (SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val).comp
      ((BHMVSpace.collarAction s R A).flip (SkeinModule.mk s.lowerOrientation R A L)))
    fun K => ?_) _).symm
  obtain ⟨K', hK', -, hKK'⟩ := exists_mk_eq_and_image_collar s A K
  obtain ⟨m, c, hc, hc'⟩ := K'.exists_bands
  obtain ⟨K₁, hK₁⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
    s.coe_collar K hd
  have hcb := hc.comp_append hB hBi hBo hb hdisj
  have hK₂ := FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective s.preserves_lower K₁
  rw [LinearMap.comp_apply, LinearMap.flip_apply, s.isCollarAction_collarAction R A K L K₁ hd hK₁,
    SkeinModule.map_mk contMDiff_subtype_val Subtype.val_injective s.preserves_lower, hK',
    ← thread_X _ A hc K' hc', hΛ _ _ _ hc, ← thread_X _ A hcb.1 (K₁.map Subtype.val) ?_]
  · congr 1
    funext i
    induction i using Fin.addCases <;> simp
  · rw [hcb.2, hK₂, hK₁, image_union, ← hLb, ← show (K' : Set (F × ℝ)) = _ from hc', hKK']
    rfl

/-- **The invariant by surgery on curves of the Heegaard surface** with linking matrix zero, framed
by the surface: a link of the first handlebody off the collar and one in the collar, with the curves
coloured by the Kirby colour above them. -/
theorem smul_mk_empty_eq_map_collarAction {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (hL : L.toLink.linkingMatrix L.framing = 0) {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T)
    (hTs : ∀ i (t r : ℝ), T i (t, (r : ℂ)) ∈ range fun x => s.bicollar (x, 0)) {γ : Fin g → Set F}
    (hγ : ∀ i, range (L.toLink i) = (fun x => s.bicollar (x, 0)) '' γ i) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {ν : Fin g → ℝ × ℂ → M} (h : IsFramedSurgery s.orientation (fun i => T i) oM φ ν)
    {L₁ : FramedLink (𝓡 3) s.lower} (hd : Disjoint (range s.collar) (L₁ : Set s.lower))
    {L₂ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hTd : Disjoint T.closedTube
      (Subtype.val '' ((L₁ : Set s.lower) ∪ s.collar '' (L₂ : Set (F × ℝ)))))
    {K : FramedLink (𝓡 3) M}
    (hK : (K : Set M) = φ '' (Subtype.val '' ((L₁ : Set s.lower) ∪ s.collar '' (L₂ : Set (F × ℝ)))))
    {z : ℂ} (hz : IsPairValue p A M oM K z) :
    z • SkeinModule.mk s.orientation ℂ A ∅ = eta p A ^ (1 + g) •
      SkeinModule.map s.lowerOrientation s.orientation ℂ A Subtype.val
        (BHMVSpace.collarAction s ℂ A
          (kirbyColouredSystem oF p A γ * SkeinModule.mk (thickenedOrientation oF) ℂ A L₂)
          (SkeinModule.mk s.lowerOrientation ℂ A L₁)) := by
  -- the bands of the two links
  obtain ⟨n₁, b₁, hb₁, hb₁'⟩ := FramedLink.exists_bands_image_of_preserves contMDiff_subtype_val
    Subtype.val_injective s.preserves_lower L₁
  obtain ⟨K₂, hK₂, hK₂', hK₂s⟩ := exists_mk_eq_and_image_collar s A L₂
  obtain ⟨n₂, b₂, hb₂, hb₂'⟩ := K₂.exists_bands
  have hb₂0 : ∀ i s t, |t| ≤ 1 → (b₂ i (s, t)).2 < 0 := fun i s t ht =>
    hK₂' _ ((Set.ext_iff.1 hb₂' _).2 ⟨i, s, t, ht, rfl⟩)
  obtain ⟨hab, hset, -⟩ := map_collarAction_thread (A := A) hd hb₁ hb₁' hb₂ fun _ => X
  rw [← hb₁', ← show (K₂ : Set (F × ℝ)) = _ from hb₂', ← hK₂s, ← image_union, union_comm] at hset
  -- the bands of the surgery on the surface
  obtain ⟨τ, hτ, hτT⟩ := exists_isBandFamily_of_range_subset s (T.isBandFamily injective_id)
    fun i q => hTs i _ q.2
  have hcore : ∀ i, (range fun t : ℝ => τ i (t, 0)) = γ i := fun i => by
    refine (s.injective.comp (Prod.mk_left_injective 0)).image_injective
      ((range_comp _ _).symm.trans (Eq.trans ?_ (hγ i)))
    rw [← (mul_left_surjective₀ Real.two_pi_pos.ne').range_comp (L.toLink i)]
    exact congrArg range (funext fun t => (hτT i (t, 0)).trans (by simp [T.core]))
  have hτ₀ : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) fun i q => (τ i q, (0 : ℝ)) :=
    KCF.isBandFamily_graphRibbon (g := fun _ _ => 0) hτ (fun _ => contDiff_const) fun _ _ _ => rfl
  have habove : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 →
      ((τ i (s, t), (0 : ℝ)) : F × ℝ).1 = (b₂ j (s', t')).1 →
        (b₂ j (s', t')).2 < ((τ i (s, t), (0 : ℝ)) : F × ℝ).2 :=
    fun _ j _ _ s' t' _ ht' _ => hb₂0 j s' t' ht'
  have hω := thread_level_eq_prod oF A hτ 0 fun _ => twistedColor (R := ℂ) A (levelColours p) 0
  simp only [hcore] at hω
  rw [smul_mk_empty_eq_of_isPairValue hp hA hL hT h hab
    (fun j q hq hm => disjoint_left.1 hTd hm (hset ▸ ⟨j, q.1, q.2, hq, rfl⟩)) (K := K)
    (by rw [hK, hset]) hz, show kirbyColouredSystem oF p A γ = _ from hω.symm, hK₂,
    ← thread_X _ A hb₂ K₂ hb₂', ← thread_append_of_above oF A hτ₀ hb₂ habove,
    (map_collarAction_thread hd hb₁ hb₁' (hτ₀.append_of_above hb₂ habove) _).2.2]
  congr 1
  -- the order of the bands
  let ε : Fin (g + n₂ + n₁) ≃ Fin (n₂ + n₁ + g) := (finCongr (add_assoc g n₂ n₁)).trans finAddFlip
  have h1 : ∀ i, ε (Fin.castAdd n₁ (Fin.castAdd n₂ i)) = Fin.natAdd (n₂ + n₁) i := fun i =>
    finAddFlip_apply_castAdd i _
  have h2 : ∀ i, ε (Fin.castAdd n₁ (Fin.natAdd g i)) = Fin.castAdd g (Fin.castAdd n₁ i) := fun i =>
    (congrArg finAddFlip (Fin.ext rfl)).trans (finAddFlip_apply_natAdd (Fin.castAdd n₁ i) g)
  have h3 : ∀ i, ε (Fin.natAdd (g + n₂) i) = Fin.castAdd g (Fin.natAdd n₂ i) := fun i =>
    (congrArg finAddFlip (Fin.ext (Nat.add_assoc ..))).trans
      (finAddFlip_apply_natAdd (Fin.natAdd n₂ i) g)
  have h4 : ∀ i, (fun q : ℝ × ℝ => s.bicollar (τ i q, Real.exp 0 - 1)) =
      fun q => T i (2 * Real.pi * q.1, (q.2 : ℂ)) := fun i => funext fun q =>
    (congrArg (fun t => s.bicollar (τ i q, t)) (by simp)).trans (hτT i q)
  rw [← KCF.thread_comp_equiv ε]
  congr 1 <;> funext i <;> induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases <;> simp only [h1, h2, h4, Fin.append_left, Fin.append_right]
  | right i => simp only [h3, Fin.append_left, Fin.append_right]

end ComparisonTheorems.SkeinHermitianForm
