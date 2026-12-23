/-
Tubes about spheres in the product of a closed 3-manifold with the line.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Drawn
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SpherePants
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereTube
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Tubes in the product with the line

A band of spheres `β : ℝ × S² → K` in a closed 3-manifold gives the tube `S² × ℝ² → K × ℝ`.  The
part of `K × ℝ` over an interval without a ball of this tube is a bordism from `S² × S¹` to `K` and
its reverse.

## Main definitions

* `RefinedNotions.bandTube β`: the tube.
* `RefinedNotions.IsTubeStrip`: the part over an interval without the tube over a disc.

## Main results

* `RefinedNotions.isDrawn_down`, `isDrawn_up`: the parts over intervals are cylinders.
* `RefinedNotions.exists_isTubeStrip`: the tube can be removed.
-/

open Set Function BordismB Module HandleCalculus.RoundAlgebra Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions


/-- The plane as a product of lines. -/
def planeSplit : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv p := by simp
  contMDiff_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff
  contMDiff_invFun := (contMDiff_fst.smul contMDiff_const).add (contMDiff_snd.smul contMDiff_const)

/-- The splitting of the plane preserves orientation. -/
theorem preserves_planeSplit :
    (Manifold.Orientation.euclidean 2).Preserves
      (Manifold.lineOrientation.prod Manifold.lineOrientation) planeSplit := fun x => by
  have hd : ∀ v : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      planeSplit x v = (v 0, v 1) := fun v => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasMFDerivAt (x := x)
      |>.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasMFDerivAt (x := x))
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ => A v) h.mfderiv
  have he : (fun i => (mfderiv (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) planeSplit x
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) : ℝ × ℝ)) = Basis.finTwoProd ℝ := by
    funext i
    refine (hd _).trans ?_
    fin_cases i <;> simp <;> rfl
  exact Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    (show finrank ℝ (ℝ × ℝ) = 2 by simp) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (Basis.finTwoProd ℝ) (Basis.orientation_reindex _ _).symm
    (_root_.Orientation.prod_singleton_orientation (R := ℝ)) (lt_of_lt_of_eq one_pos
      ((congrArg (fun v : Fin 2 → ℝ × ℝ => (Basis.finTwoProd ℝ).det v) he).trans
        (Basis.finTwoProd ℝ).det_self).symm)

/-- The sphere times the plane as a band times the line. -/
def bandSplit : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
    ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓘(ℝ, ℝ).prod (𝓡 2)).prod 𝓘(ℝ, ℝ)⟯
      (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ where
  toFun q := ((q.2 0, q.1), q.2 1)
  invFun p := (p.1.2, planeSplit.symm (p.1.1, p.2))
  left_inv q := Prod.ext rfl (planeSplit.symm_apply_apply q.2)
  right_inv p := by
    have h := planeSplit.apply_symm_apply (p.1.1, p.2)
    exact Prod.ext (Prod.ext (congrArg Prod.fst h :) rfl) (congrArg Prod.snd h :)
  contMDiff_toFun := ((contMDiff_fst.comp (planeSplit.contMDiff.comp contMDiff_snd)).prodMk
    contMDiff_fst).prodMk (contMDiff_snd.comp (planeSplit.contMDiff.comp contMDiff_snd))
  contMDiff_invFun := (contMDiff_snd.comp contMDiff_fst).prodMk (planeSplit.symm.contMDiff.comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))

/-- This preserves orientation. -/
theorem preserves_bandSplit :
    ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      ((Manifold.lineOrientation.prod (Manifold.sphereOrientation 2)).prod Manifold.lineOrientation)
      bandSplit := by
  intro q
  let A := Diffeomorph.prodAssoc (𝓡 2) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ ℝ ∞
  have hp : MDifferentiable (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) planeSplit :=
    planeSplit.mdifferentiable (by simp)
  have h1 := Manifold.Orientation.PreservesAt.prodMap
    ((Manifold.sphereOrientation 2).preservesAt_id q.1) (preserves_planeSplit q.2)
    mdifferentiableAt_id (hp _)
  have h2 := Manifold.Orientation.Preserves.diffeomorph_symm (f := A)
    (Manifold.Orientation.preserves_prodAssoc (Manifold.sphereOrientation 2)
      Manifold.lineOrientation Manifold.lineOrientation)
  have hs : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (Prod.swap : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → _) (q.1, q.2 0) :=
    (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) _ ℝ ∞).mdifferentiable (by simp) _
  have h3 := Manifold.Orientation.PreservesAt.prodMap (p := ((q.1, q.2 0), q.2 1))
    (Manifold.Orientation.preserves_prod_swap_of_even (Manifold.sphereOrientation 2)
      Manifold.lineOrientation (by simp) (q.1, q.2 0))
    (Manifold.lineOrientation.preservesAt_id (q.2 1)) hs mdifferentiableAt_id
  have hd : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (A.symm ∘ Prod.map id planeSplit) q :=
    (A.symm.mdifferentiable (by simp) _).comp q (mdifferentiableAt_id.prodMap (hp _))
  exact Manifold.Orientation.PreservesAt.comp (g := Prod.map Prod.swap id) (x := q)
    (f := A.symm ∘ Prod.map id planeSplit) h3
    (Manifold.Orientation.PreservesAt.comp (h2 _) h1 (A.symm.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap (hp _)))
    (hs.prodMap mdifferentiableAt_id) hd

variable {K : ClosedOrientedManifold 3}

/-- The product orientation of `K × ℝ`. -/
abbrev lineProd (K : ClosedOrientedManifold 3) :
    Manifold.Orientation ((𝓡 3).prod 𝓘(ℝ, ℝ)) (K.carrier × ℝ) :=
  K.orientation.prod Manifold.lineOrientation

/-- The tube `S² × ℝ² → K × ℝ` of a band of spheres. -/
def bandTube (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    K.carrier × ℝ :=
  (β (q.2 0, q.1), q.2 1)

/-- The tube is an open embedding which preserves orientation. -/
theorem bandTube_spec {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}
    (hβ : IsSphereBand K β) :
    IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (bandTube β) ∧
      Injective (bandTube β) ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
        (lineProd K) (bandTube β) := by
  have hl : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod (𝓡 2)).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map β (id : ℝ → ℝ)) := fun p => IsLocalDiffeomorphAt.prodMap (hβ.1 p.1)
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  refine ⟨fun q => (bandSplit.isLocalDiffeomorph q).comp _ _ (hl _),
    (hβ.2.1.prodMap injective_id).comp bandSplit.injective, fun q => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := Prod.map β id) (f := bandSplit)
    (Manifold.Orientation.PreservesAt.prodMap (hβ.2.2 _) (Manifold.lineOrientation.preservesAt_id _)
      ((hβ.1 _).mdifferentiableAt (by simp)) mdifferentiableAt_id) (preserves_bandSplit q)
    ((hl _).mdifferentiableAt (by simp)) (bandSplit.mdifferentiable (by simp) q)

/-- A decreasing height gives a band of `K` in `K × ℝ`. -/
theorem isBand_down {τ τ' : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ t, HasDerivAt τ (τ' t) t)
    (hneg : ∀ t, τ' t < 0) (hi : Injective τ) :
    IsBand (lineProd K) (N := K)
      fun p => (p.2, τ p.1) := by
  have hl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map τ (id : K.carrier → K.carrier)) := fun p => IsLocalDiffeomorphAt.prodMap
    (RoundModel.lineMap_spec hτ (hd p.1) (hneg p.1).ne)
    ((Diffeomorph.refl (𝓡 3) K.carrier ∞).isLocalDiffeomorph p.2)
  have hs := (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 3) ℝ K.carrier ∞).isLocalDiffeomorph
  refine ⟨fun p => (hl p).comp _ _ (hs _), fun p q e => Prod.ext (hi (Prod.ext_iff.1 e).2)
    (Prod.ext_iff.1 e).1, fun p => ?_⟩
  have h1 := Manifold.Orientation.PreservesAt.prodMap (o₁ := Manifold.lineOrientation)
    (o₁' := -Manifold.lineOrientation) (p := p)
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hd p.1) (hneg p.1) _)
    (K.orientation.preservesAt_id p.2) (hd p.1).differentiableAt.mdifferentiableAt
    mdifferentiableAt_id
  have h2 := (Manifold.Orientation.reverses_prod_swap_of_odd Manifold.lineOrientation
    K.orientation (by simp; decide) (τ p.1, p.2)).neg
  rw [Manifold.Orientation.neg_neg, ← Manifold.Orientation.neg_prod] at h2
  exact Manifold.Orientation.PreservesAt.comp (g := Prod.swap) (f := Prod.map τ id) (x := p) h2 h1
    ((hs _).mdifferentiableAt (by simp)) ((hl p).mdifferentiableAt (by simp))

/-- An increasing height gives a band of the reverse of `K` in `K × ℝ`. -/
theorem isBand_up {τ τ' : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ t, HasDerivAt τ (τ' t) t)
    (hpos : ∀ t, 0 < τ' t) (hi : Injective τ) :
    IsBand (lineProd K)
      (N := K.reverse) fun p => (p.2, τ p.1) := by
  have hl : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map τ (id : K.carrier → K.carrier)) := fun p => IsLocalDiffeomorphAt.prodMap
    (RoundModel.lineMap_spec hτ (hd p.1) (hpos p.1).ne')
    ((Diffeomorph.refl (𝓡 3) K.carrier ∞).isLocalDiffeomorph p.2)
  have hs := (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 3) ℝ K.carrier ∞).isLocalDiffeomorph
  refine ⟨fun p => (hl p).comp _ _ (hs _), fun p q e => Prod.ext (hi (Prod.ext_iff.1 e).2)
    (Prod.ext_iff.1 e).1, fun (p : ℝ × K.carrier) => ?_⟩
  have h1 := Manifold.Orientation.PreservesAt.prodMap (o₁ := Manifold.lineOrientation)
    (o₁' := Manifold.lineOrientation) (p := p)
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd p.1) (hpos p.1) _)
    ((-K.orientation).preservesAt_id p.2) (hd p.1).differentiableAt.mdifferentiableAt
    mdifferentiableAt_id
  have h2 := (Manifold.Orientation.reverses_prod_swap_of_odd Manifold.lineOrientation
    K.orientation (by simp; decide) (τ p.1, p.2)).neg
  rw [Manifold.Orientation.neg_neg, ← Manifold.Orientation.prod_neg] at h2
  have key : (Manifold.lineOrientation.prod (-K.orientation)).PreservesAt
      (K.orientation.prod Manifold.lineOrientation)
      (Prod.swap ∘ Prod.map τ (id : K.carrier → K.carrier)) p :=
    Manifold.Orientation.PreservesAt.comp (g := Prod.swap)
      (f := Prod.map τ (id : K.carrier → K.carrier)) (x := p) h2 h1
      ((hs _).mdifferentiableAt (by simp)) ((hl p).mdifferentiableAt (by simp))
  exact key

/-- A band contains a cylinder. -/
theorem isDrawn_cylinder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
    {N : ClosedOrientedManifold 3} {β : ℝ × N.carrier → X} (h : IsBand o β) :
    IsDrawn o (cylinder N) (β '' (Icc 0 1 ×ˢ univ)) (fun y => β (0, y)) fun y => β (1, y) := by
  obtain ⟨ι, hι, hr, h0, h1⟩ := exists_isDomain_cylinder (a := -1) (b := 2) (by norm_num)
    (by norm_num) (fun p _ => h.1 p) h.2.1.injOn fun p _ => h.2.2 p
  exact ⟨ι, hι, hr, h0, h1⟩

/-- The cylinder of `K` over an interval, downwards. -/
theorem isDrawn_down {a b : ℝ} (hab : a < b) :
    IsDrawn (lineProd K) (cylinder K) (univ ×ˢ Icc a b) (fun x => (x, b)) fun x => (x, a) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => b + t * (a - b)) (a - b) t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const (a - b)).const_add b
  refine (isBand_down (K := K) (by fun_prop) hd (fun _ => by linarith) fun s t e =>
    mul_right_cancel₀ (sub_ne_zero.2 hab.ne) (add_left_cancel e))|> isDrawn_cylinder |>.congr ?_
    (by simp) (by simp)
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨s, y⟩, ⟨hs, -⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨mem_univ _, by constructor <;> dsimp only <;> nlinarith [hs.1, hs.2]⟩
  · rintro ⟨-, h1, h2⟩
    dsimp only at h1 h2
    refine ⟨((b - t) / (b - a), x), ⟨⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, mem_univ _⟩, Prod.ext rfl ?_⟩
    have : b - a ≠ 0 := (sub_pos.2 hab).ne'
    dsimp only
    field_simp
    ring

/-- The cylinder of the reverse of `K` over an interval, upwards. -/
theorem isDrawn_up {a b : ℝ} (hab : a < b) :
    IsDrawn (lineProd K) (cylinder K.reverse) (univ ×ˢ Icc a b) (fun x => (x, a))
      fun x => (x, b) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => a + t * (b - a)) (b - a) t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  refine (isBand_up (K := K) (by fun_prop) hd (fun _ => by linarith) fun s t e =>
    mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel e))|> isDrawn_cylinder |>.congr ?_
    (by simp) (by simp)
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨s, y⟩, ⟨hs, -⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨mem_univ _, by constructor <;> dsimp only <;> nlinarith [hs.1, hs.2]⟩
  · rintro ⟨-, h1, h2⟩
    dsimp only at h1 h2
    refine ⟨((t - a) / (b - a), x), ⟨⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, mem_univ _⟩, Prod.ext rfl ?_⟩
    have : b - a ≠ 0 := (sub_pos.2 hab).ne'
    dsimp only
    field_simp
    ring

variable {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- The bordism `T` is the part of `K × ℝ` over the interval from `a` to `b` without the tube over
the image of the unit ball under `f`. -/
def IsTubeStrip (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) (a b : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : BordismB Y (K.sum K.reverse)) : Prop :=
  IsDrawn (lineProd K) T (univ ×ˢ Icc a b \ bandTube β '' {q | q.2 ∈ f '' Metric.ball 0 1})
    (fun y => bandTube β ((tubeModel he).boundary f y))
    (Sum.elim (fun x => (x, a)) (fun x => (x, b)) : (K.sum K.reverse).carrier → K.carrier × ℝ)

/-- The tube over the unit ball can be removed from the part between `-2` and `2`. -/
theorem exists_isTubeStrip (hβ : IsSphereBand K β)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    ∃ T, IsTubeStrip β he (-2) 2 id T := by
  obtain ⟨hF, hFi, hFo⟩ := bandTube_spec hβ
  obtain ⟨ι, hι, hr, -, ho⟩ := (isDrawn_down (K := K) (show (-2 : ℝ) < 2 by norm_num)).bendIn
  have hco : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      |q.2 1| ≤ ‖q.2‖ := fun q => PiLp.norm_apply_le q.2 1
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨-, T, -, κ, -, -, hκ, -, hκr, -, hκi, -, hκo⟩ := hι.exists_cut_tube
    (tubeModel he).isRadialCollar hF hFi hFo
    (fun q _ h2 => by
      rw [hr]
      have h3 := abs_lt.1 ((hco q).trans_lt h2)
      exact mem_nhds_prod_iff.2 ⟨univ, univ_mem, Icc (-2) 2,
        Icc_mem_nhds (show -2 < q.2 1 by linarith [h3.1]) (show q.2 1 < 2 by linarith [h3.2]),
        Subset.rfl⟩)
    (fun x => isEmptyElim x)
    (fun y q h1 e' => by
      have h3 := abs_le.1 ((hco q).trans h1)
      have h4 : (bandTube β q).2 = q.2 1 := rfl
      rw [e', ho] at h4
      rcases y with y | y
      · linarith [show (-2 : ℝ) = q.2 1 from h4, h3.1]
      · linarith [show (2 : ℝ) = q.2 1 from h4, h3.2])
  refine ⟨T, κ, hκ, ?_, fun y => ?_, fun y => (hκo y).trans (ho y)⟩
  · rw [hκr, hr, image_id]
    congr 2
    ext q
    exact mem_ball_zero_iff.symm
  · rw [hκi]
    exact congrArg (bandTube β) ((tubeModel he).lift_id _).symm

end RefinedNotions
