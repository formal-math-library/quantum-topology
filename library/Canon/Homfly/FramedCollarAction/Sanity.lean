/-
Tests for gluing into a collar in framed HOMFLYPT skeins.
-/
import Canon.Homfly.FramedCollarAction
import Canon.Lemmas.Homfly.FramedSkein.ReverseMap
import Canon.Lemmas.Homfly.FramedSkein.ShellDegree
import Canon.Homfly.FramedSkeinAlgebra.Sanity
import Canon.Lemmas.Homfly.FramedSkein.AnnulusInSpace
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.LensSpace.ShellCollar
import Canon.Homfly.FramedAnnulus.Sanity
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Homfly.FramedSkein.Cables.Action
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.Homfly.FramedSkein.Cables.Independence
import Canon.Lemmas.Homfly.FramedSkein.CollarModule
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Canon.Lemmas.FurtherNotions.AnnulusBasis.Basis
import Canon.Lemmas.FurtherNotions.SolidTorus.Action
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction
import Canon.Lemmas.Homfly.FramedSkein.ShellDecorateDegree
import Canon.Models.FurtherTheory.Homfly.HomologyGrading

/-!
# Tests for `Homfly.FramedSkein.collarAction`

* A link in the outer part of the collar acts on a link that misses this part by their union, with
  nothing moved, and gluing is the only bilinear map that does so.
* Along the collar of its own upper end a thickened surface acts on itself by multiplication on
  the left.
* The empty link acts by the identity, and an element acts on the empty link by its image in the
  outer part of the collar.
* It is an action: a stack acts as the composite, the upper link last.
* The solid torus has a collar of its boundary torus, along which the unit acts as a non-zero
  map; along the standard one the decorated longitude multiplies, so the core acts as the core,
  and the meridian takes the empty link to `δ`.
* A curve glued in keeps its direction, and so does the link inside, as the degrees around the
  core show; run both backwards and the union runs backwards.  In general the classes in first
  homology add.
* The action depends on the collar: a diffeomorphism of the surface which changes the collar moves
  the element first, and after a quarter turn of the boundary torus the longitude acts as a
  meridian.
* Along that collar the elements `P_x` act with the bracket of the torus, every `P_(0,n)` takes
  the empty link to a scalar, `(v^(-n) - v^n) / (s^n - s^(-n))`, the closed idempotents are
  eigenvectors of `P_(0,1)` and `P_(0,-1)`, and `P_(1,0)` adds one cell to them.
* These values determine the action: `P_(±1,0)` and `P_(0,±1)` generate the algebra.
* With the boundary parametrised so that the core runs along `(0, 1)` and `(1, 0)` is a meridian,
  the closed idempotents are, over `ℚ(s, v)`, part of a basis, indexed by pairs of diagrams, of
  eigenvectors of both meridians, on which the core, run either way, adds and takes away cells.
-/

noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Skein Set Function FirstHomology FurtherTheory.SkeinHomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}
  {R : Type*} [CommRing R] (a z δ : R)

omit [T2Space M] [T2Space F] in
/-- The shrinking along a collar moves every link by an isotopy. -/
theorem mk_shrink (h : IsCollarOfEnd oF o e) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I' b) (hb' : IsBandFamily I' fun i p => Collar.shrink e (b i p)) :
    mk o a z δ (fun i p => Collar.shrink e (b i p)) hb' = mk o a z δ b hb := by
  have hsq : Differentiable ℝ Collar.squeeze := Collar.contDiff_squeeze.differentiable (by simp)
  have hid : ∀ u t : ℝ, t ≤ 0 → Height.mix Collar.squeeze id u t = t := fun u t ht => by
    rw [Height.mix, Collar.squeeze_of_nonpos ht]
    simp only [id]
    ring
  refine mk_congr _ _ _ _ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => Collar.push e (Height.mix Collar.squeeze id u) (b i p), Equiv.refl _, fun _ => 1,
      fun i => (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
        (Φ := fun q => Height.mix Collar.squeeze id q.1 q.2)
        (Height.contDiff_mix Collar.contDiff_squeeze contDiff_id) hid).comp
          ((contDiff_fst.contMDiff).prodMk ((hb.1 i).comp contDiff_snd.contMDiff)),
      fun u _ => hb.comp_of_preserves
        (Collar.contMDiff_push h.1 h.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u) (hid u))
        (Collar.injective_push h.2.1
          (Height.injective_mix hsq differentiable_id Collar.deriv_squeeze_pos
            Height.deriv_id_pos u))
        (Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u)
          (Height.deriv_mix_pos hsq differentiable_id Collar.deriv_squeeze_pos
            Height.deriv_id_pos u) (hid u)),
      fun _ => abs_one, ?_, fun i s t => ?_⟩))
  · funext i p
    simp only [show Height.mix Collar.squeeze id 0 = Collar.squeeze from
      funext fun t => Height.mix_zero _ _ t]
    rfl
  · simp only [Equiv.refl_apply, one_mul, show Height.mix Collar.squeeze id 1 = id from
      funext fun t => Height.mix_one _ _ t, Collar.push_id h.2.1, id]

omit [T2Space F] in
/-- The value on the classes of two links: the union of the outer copy and the shrunk link. -/
theorem collarAction_mk_mk (h : IsCollarOfEnd oF o e) {n m : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (b' : Fin m → ℝ × ℝ → M) (hb' : IsBandFamily I' b') :
    ∃ hc, collarAction a z δ h (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ b' hb') =
      mk o a z δ
        (Fin.append (fun i p => Collar.outer e (b i p)) fun i p => Collar.shrink e (b' i p)) hc :=
  ⟨_, pushUnion_mk (j := Collar.outer e) (j' := Collar.shrink e) a z δ _ _ _ _ _ _ _ b hb b' hb'⟩

/-- The empty link acts by the identity. -/
theorem collarAction_one (h : IsCollarOfEnd oF o e) :
    collarAction a z δ h 1 = LinearMap.id := by
  refine hom_ext fun n b hb => ?_
  rw [FramedSkeinAlgebra.one_def, LinearMap.id_apply,
    (collarAction_mk_mk a z δ h Fin.elim0 (IsBandFamily.of_fin_zero _) b hb).choose_spec]
  have hb' : IsBandFamily I' fun i p => Collar.shrink e (b i p) :=
    hb.comp_of_preserves (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2)
      (Collar.injective_shrink h.2.1) (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
  refine (mk_congr _ _ _ _ ?_).trans (mk_shrink a z δ h hb hb')
  exact OrientedLinkClass.mk_eq_of_reindex _ hb' (finCongr (Nat.zero_add n)) fun i => by
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      rw [Fin.append_right]
      exact congrArg (fun k p => Collar.shrink e (b k p)) (Fin.ext (by simp))

omit [T2Space F] in
/-- On the empty link an element acts as its image in the part of the collar above the height
`1`. -/
theorem collarAction_mk_empty (h : IsCollarOfEnd oF o e) {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    ∃ hb', collarAction a z δ h (mk (thickenedOrientation oF) a z δ b hb)
        (mk o a z δ Fin.elim0 (IsBandFamily.of_fin_zero _)) =
      mk o a z δ (fun i p => e ((b i p).1, 1 + Real.exp (b i p).2)) hb' := by
  refine ⟨hb.comp_of_preserves (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos), ?_⟩
  rw [(collarAction_mk_mk a z δ h b hb Fin.elim0 (IsBandFamily.of_fin_zero _)).choose_spec]
  refine mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.add_zero n))
    fun i => ?_)
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => exact i.elim0

/-- A thickened surface acts on itself along the collar of its upper end by multiplication on
the left. -/
theorem collarAction_id (x c : FramedSkeinAlgebra oF a z δ) :
    collarAction a z δ (isCollarOfEnd_id oF) x c = x * c := by
  have key : (collarAction a z δ (isCollarOfEnd_id oF) : FramedSkeinAlgebra oF a z δ →ₗ[R] _) =
      FramedSkeinAlgebra.mul oF a z δ := by
    refine hom_ext fun n b hb => hom_ext fun m b' hb' => ?_
    rw [FramedSkeinAlgebra.mul_mk]
    refine (collarAction_mk_mk a z δ (isCollarOfEnd_id oF) b hb b' hb').choose_spec.trans ?_
    have htop : ∀ u : ℝ, ∀ t, 1 - Real.smoothTransition u < Height.mix Collar.lift Height.up u t :=
      fun u t => by
        have h0 := Real.smoothTransition.nonneg u
        have h1 := Real.smoothTransition.le_one u
        rw [Height.mix]
        rcases h1.eq_or_lt with h2 | h2
        · rw [h2]
          linarith [Height.up_pos t]
        · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (Collar.one_lt_lift t)),
            mul_nonneg h0 (Height.up_pos t).le]
    have hbot : ∀ u : ℝ, ∀ t,
        Height.mix Collar.squeeze Height.down u t < 1 - Real.smoothTransition u := fun u t => by
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      rw [Height.mix]
      rcases h1.eq_or_lt with h2 | h2
      · rw [h2]
        linarith [Height.down_neg t]
      · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (Collar.squeeze_lt_one t)),
          mul_nonpos_of_nonneg_of_nonpos h0 (Height.down_neg t).le]
    have hq : ∀ (φ : ℝ → ℝ) (q : F × ℝ), Collar.push (id : F × ℝ → F × ℝ) φ q = (q.1, φ q.2) :=
      fun φ q => Collar.push_apply injective_id φ q
    refine mk_congr _ _ _ _ (Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u => Fin.append
          (fun i p => ((b i p).1, Height.mix Collar.lift Height.up u (b i p).2))
          (fun i p => ((b' i p).1, Height.mix Collar.squeeze Height.down u (b' i p).2)),
        Equiv.refl _, fun _ => 1,
        contMDiff_append_family
          (G := fun u i p => ((b i p).1, Height.mix Collar.lift Height.up u (b i p).2))
          (G' := fun u i p => ((b' i p).1, Height.mix Collar.squeeze Height.down u (b' i p).2))
          (fun i => Height.contMDiff_family_vector
            (Height.contDiff_mix Collar.contDiff_lift Height.contDiff_up)
            (Skein.contMDiff_const_family (hb.1 i)))
          (fun i => Height.contMDiff_family_vector
            (Height.contDiff_mix Collar.contDiff_squeeze Height.contDiff_down)
            (Skein.contMDiff_const_family (hb'.1 i))),
        fun u _ => hb.append_prodMap_id hb'
          (Height.contDiff_mix_apply Collar.contDiff_lift Height.contDiff_up u)
          (Height.deriv_mix_pos (Collar.contDiff_lift.differentiable (by simp))
            Height.differentiable_up Collar.deriv_lift_pos Height.deriv_up_pos u)
          (Height.contDiff_mix_apply Collar.contDiff_squeeze Height.contDiff_down u)
          (Height.deriv_mix_pos (Collar.contDiff_squeeze.differentiable (by simp))
            Height.differentiable_down Collar.deriv_squeeze_pos Height.deriv_down_pos u)
          (fun s t => ((hbot u t).trans (htop u s)).ne'),
        fun _ => abs_one, ?_, fun i s t => ?_⟩))
    · funext i p
      induction i using Fin.addCases with
      | left i => simp [Height.mix_zero, Collar.outer]
      | right i => simp [Height.mix_zero, Collar.shrink, hq]
    · induction i using Fin.addCases <;> simp [Height.mix_one]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) c

/-- The solid torus has a collar of its boundary torus, along which gluing is not zero. -/
theorem exists_collarAction_ne_zero :
    ∃ (e : (Circle × Circle) × ℝ → (Circle × ℝ) × ℝ)
      (h : IsCollarOfEnd (I := (𝓡 1).prod (𝓡 1)) (I' := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        Surface.torusOrientation (thickenedOrientation Skein.annulusOrientation) e),
      collarAction Complex.I (2 * Complex.I) 1 h 1 ≠ 0 := by
  refine ⟨Lens.shell, Lens.isCollarOfEnd_shell, fun h0 => ?_⟩
  rw [collarAction_one] at h0
  exact FramedAnnulus.closure_ne_zero (n := 1) [] (a := Complex.I) (z := 2 * Complex.I) (δ := 1)
    rfl rfl rfl (LinearMap.congr_fun h0 _)

/-- A stack acts as the composite: gluing is an action of the algebra. -/
theorem collarAction_stack (h : IsCollarOfEnd oF o e) (x y : FramedSkeinAlgebra oF a z δ)
    (c : FramedSkein o a z δ) :
    collarAction a z δ h (x * y) c = collarAction a z δ h x (collarAction a z δ h y c) :=
  LinearMap.congr_fun (collarAction_map_mul a z δ h x y) c

/-- Along the standard collar of the solid torus a decorated longitude multiplies. -/
theorem collarAction_shell_longitude (y c : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    collarAction a z δ Lens.isCollarOfEnd_shell (TorusAlgebra.decorate a z δ 1 y) c = y * c :=
  Cables.collarAction_decorate_one a z δ y c

/-- Along it the meridian takes the empty link to the value of the circle. -/
theorem collarAction_shell_meridian (u : Rˣ) :
    collarAction (u : R) z δ Lens.isCollarOfEnd_shell
        (TorusAlgebra.decorate (u : R) z δ Cables.meridianMatrix
          (FramedAnnulus.closure (u : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)))) 1 =
      δ • (1 : FramedSkeinAlgebra Skein.annulusOrientation (u : R) z δ) :=
  (Cables.collarAction_shell_one _ _ _ _).trans (Cables.shellMap_decorate_meridian u z δ)

/-- At `(a, z, δ) = (1, 0, 0)` too gluing is not zero: it adds no circle. -/
theorem exists_collarAction_ne_zero_rat :
    ∃ (e : (Circle × Circle) × ℝ → (Circle × ℝ) × ℝ)
      (h : IsCollarOfEnd (I := (𝓡 1).prod (𝓡 1)) (I' := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        Surface.torusOrientation (thickenedOrientation Skein.annulusOrientation) e),
      collarAction (1 : ℚ) 0 0 h 1 ≠ 0 := by
  refine ⟨Lens.shell, Lens.isCollarOfEnd_shell, fun h0 => ?_⟩
  obtain ⟨Φ, hΦ⟩ := FramedAnnulus.exists_degree_algHom (1 : ℚ) 0 0
    (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) rfl rfl rfl
  rw [collarAction_one] at h0
  have h1 : Φ 1 = 0 := by
    rw [show (1 : FramedSkeinAlgebra Skein.annulusOrientation (1 : ℚ) 0 0) = 0 from
      LinearMap.congr_fun h0 1, map_zero]
  exact one_ne_zero ((map_one Φ).symm.trans h1)

/-- The degrees around the core add up: the curve of class `γ (1, 0)` glued outside the core
gives a component of degree `γ 0 0` and one of degree `1`. -/
theorem degree_collarAction_shell_core (g : ℤ → ℚ)
    (Φ : FramedSkeinAlgebra Skein.annulusOrientation (1 : ℚ) 0 (g 0) →ₐ[ℚ] ℚ)
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (mk _ 1 0 (g 0) b hb) = ∏ i, g (d i))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Φ (collarAction 1 0 (g 0) Lens.isCollarOfEnd_shell
        (TorusAlgebra.decorate 1 0 (g 0) γ
          (FramedAnnulus.closure 1 0 (g 0) ([] : List (Fin (1 - 1) × Bool))))
        (FramedAnnulus.closure 1 0 (g 0) ([] : List (Fin (1 - 1) × Bool)))) =
      g (γ 0 0) * g 1 := by
  rw [TorusAlgebra.decorate, FramedAnnulus.closure, map_mk]
  obtain ⟨hc, e⟩ := collarAction_mk_mk (1 : ℚ) 0 (g 0) Lens.isCollarOfEnd_shell _
    ((FramedAnnulus.isBandFamily_braidBands _).comp_of_preserves
      (TorusPlacement.contMDiff_slopeEmbedding γ) (TorusPlacement.injective_slopeEmbedding γ)
      (TorusPlacement.preserves_slopeEmbedding γ)) _ (FramedAnnulus.isBandFamily_braidBands _)
  rw [e, hΦ _ _ hc (Fin.append (fun _ => γ 0 0) fun _ => 1) fun i => ?_, Fin.prod_univ_add]
  · simp only [Fin.append_left, Fin.append_right]
    have hn := numCycles_core
    simp [hn]
  · induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact hasDegree_outer_shell γ i
    | right i =>
      simp only [Fin.append_right]
      exact hasDegree_shrink_shell i

omit [T2Space F] in
/-- The union of two links run backwards is the union of the links run backwards. -/
theorem reverse_collarAction (h : IsCollarOfEnd oF o e) (x : FramedSkeinAlgebra oF a z δ)
    (c : FramedSkein o a z δ) :
    reverse o a z δ (collarAction a z δ h x c) =
      collarAction a z δ h (reverse (thickenedOrientation oF) a z δ x) (reverse o a z δ c) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (collarAction a z δ h).compr₂ (reverse o a z δ))
    (g := (collarAction a z δ h).compl₁₂ (reverse (thickenedOrientation oF) a z δ)
      (reverse o a z δ)) (hom_ext fun n b hb => hom_ext fun m c hc => ?_) x) c
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, reverse_mk, reverse_mk,
    (collarAction_mk_mk a z δ h b hb c hc).choose_spec, reverse_mk,
    (collarAction_mk_mk a z δ h _ hb.comp_reverse _ hc.comp_reverse).choose_spec]
  refine mk_congr o a z δ ?_
  congr 1
  funext i p
  induction i using Fin.addCases <;> simp

/-- The grading by first homology: the class of `x` in the surface, carried into the manifold by
the inclusion of a level of the collar, adds to that of `c`. -/
theorem collarAction_mem_homologyPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M : Type} [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] [T2Space M] {oF : Manifold.Orientation I F}
    {o : Manifold.Orientation I' M} {e : F × ℝ → M} {R : Type*} [CommRing R] {a z δ : R}
    (h : IsCollarOfEnd oF o e) {ι : C(F, M)} (hι : ∀ p, ι p = e (p, 0)) {k : H1 ℤ F} {l : H1 ℤ M}
    {x : FramedSkeinAlgebra oF a z δ} (hx : x ∈ homologyPiece _ a z δ ContinuousMap.fst k)
    {c : FramedSkein o a z δ} (hc : c ∈ homologyPiece o a z δ (ContinuousMap.id M) l) :
    collarAction a z δ h x c ∈ homologyPiece o a z δ (ContinuousMap.id M) (H1map ℤ ι k + l) := by
  have he : Continuous e := h.1.contMDiff.continuous
  have hl : Continuous Collar.lift := Collar.contDiff_lift.continuous
  let out : C(F × ℝ, M) := ⟨Collar.outer e, he.comp (by fun_prop)⟩
  let shr : C(M, M) := ⟨Collar.shrink e, (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2).continuous⟩
  have hout : out.Homotopic (ι.comp ContinuousMap.fst) :=
    ⟨{ toFun := fun q => e (q.2.1, (1 - (q.1 : ℝ)) * Collar.lift q.2.2)
       continuous_toFun := he.comp (by fun_prop)
       map_zero_left := fun p => by
         rw [Set.Icc.coe_zero, sub_zero, one_mul]
         rfl
       map_one_left := fun p => by simp [hι] }⟩
  have hshr : shr.Homotopic (ContinuousMap.id M) :=
    ⟨{ toFun := fun q => Collar.push e (Height.mix Collar.squeeze id q.1) q.2
       continuous_toFun := (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
          (Φ := fun q => Height.mix Collar.squeeze id q.1 q.2)
          (Height.contDiff_mix Collar.contDiff_squeeze contDiff_id) fun u t ht => by
            simp only [Height.mix, Collar.squeeze_of_nonpos ht, id]
            ring).continuous.comp (f := fun q : unitInterval × M => ((q.1 : ℝ), q.2)) (by fun_prop)
       map_zero_left := fun p => by
         simp only [Set.Icc.coe_zero, show Height.mix Collar.squeeze id 0 = Collar.squeeze from
           funext fun t => Height.mix_zero _ _ t]
         rfl
       map_one_left := fun p => by
         simp only [Set.Icc.coe_one, show Height.mix Collar.squeeze id 1 = id from
           funext fun t => Height.mix_one _ _ t, Collar.push_id h.2.1, id,
           ContinuousMap.coe_id] }⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, b, hb, rfl, rfl⟩ := hx
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨m, b', hb', rfl, rfl⟩ := hc
      obtain ⟨hbb, hv⟩ := collarAction_mk_mk a z δ h b hb b' hb'
      refine hv ▸ Submodule.subset_span ⟨_, _, hbb, ?_, rfl⟩
      rw [Fin.sum_univ_add, map_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
        (Finset.sum_congr rfl fun i _ => ?_)
      · rw [H1map_clsMap, ← ContinuousMap.comp_assoc,
          ← H1map_clsMap ℤ (ι.comp ContinuousMap.fst), ← H1map_eq_of_homotopic ℤ hout, H1map_clsMap]
        refine congrArg _ (ContinuousMap.ext fun w => ?_)
        obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
        simp [IsBandFamily.coreLoop_exp, show ∀ p, out p = Collar.outer e p from fun _ => rfl]
      · rw [← H1map_clsMap ℤ (ContinuousMap.id M) (hb'.coreLoop i), ← H1map_eq_of_homotopic ℤ hshr,
          H1map_clsMap]
        refine congrArg _ (ContinuousMap.ext fun w => ?_)
        obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul w
        simp [IsBandFamily.coreLoop_exp, show ∀ p, shr p = Collar.shrink e p from fun _ => rfl]
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact add_mem hx hx'
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

/-- The action depends on the parametrisation of the boundary: along a collar composed with an
orientation-preserving diffeomorphism `Φ` of the surfaces an element acts as its image under `Φ`
acts along the given collar. -/
theorem collarAction_comp_prodMap (h : IsCollarOfEnd oF o e)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {F₂ : Type*}
    [TopologicalSpace F₂] [ChartedSpace H₂ F₂] [IsManifold I₂ ∞ F₂]
    {oF₂ : Manifold.Orientation I₂ F₂} (Φ : F₂ ≃ₘ^∞⟮I₂, I⟯ F) (hΦ : oF₂.Preserves oF Φ)
    (x : FramedSkeinAlgebra oF₂ a z δ) :
    collarAction a z δ (h.comp_prodMap Φ hΦ) x =
      collarAction a z δ h (map (o := thickenedOrientation oF₂) (o' := thickenedOrientation oF)
        (j := Prod.map Φ (id : ℝ → ℝ)) a z δ (contMDiff_prodMap_id Φ.contMDiff)
        (Φ.injective.prodMap injective_id)
        (preserves_prodMap_id_of_contMDiff Φ.contMDiff hΦ) x) := by
  refine LinearMap.congr_fun (g := (collarAction a z δ h).comp _) (hom_ext fun n b hb => ?_) x
  refine hom_ext fun m c hc => ?_
  rw [LinearMap.comp_apply, map_mk]
  rw [(collarAction_mk_mk a z δ (h.comp_prodMap Φ hΦ) b hb c hc).choose_spec,
    (collarAction_mk_mk a z δ h _ _ c hc).choose_spec]
  have hs : Collar.shrink (e ∘ Prod.map Φ (id : ℝ → ℝ)) = Collar.shrink e :=
    Collar.push_comp_prodMap (f := (Φ : F₂ → F)) h.2.1 Φ.bijective _
  simp only [hs]
  rfl

/-- The action depends on the collar, and not only on the manifold and the surface: the solid
torus has a second collar, the standard one after a quarter turn of the boundary torus, and the
longitude of the first is a meridian of the second. -/
theorem exists_collarAction_shell_ne :
    ∃ (e : (Circle × Circle) × ℝ → (Circle × ℝ) × ℝ)
      (h : IsCollarOfEnd (I := (𝓡 1).prod (𝓡 1)) (I' := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        Surface.torusOrientation (thickenedOrientation Skein.annulusOrientation) e)
      (x : FramedSkeinAlgebra Surface.torusOrientation (1 : ℚ) 0 0),
      collarAction (1 : ℚ) 0 0 h x 1 ≠ collarAction (1 : ℚ) 0 0 Lens.isCollarOfEnd_shell x 1 := by
  have hdet : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  have hΦ : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph hdet) := Surface.preserves_torusOrientation_linMap (by norm_num)
  refine ⟨_, Lens.isCollarOfEnd_shell.comp_prodMap (Torus.linDiffeomorph hdet) hΦ,
    TorusAlgebra.decorate 1 0 0 1 (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool))),
    fun h0 => ?_⟩
  obtain ⟨Φ, hdeg⟩ := FramedAnnulus.exists_degree_algHom (1 : ℚ) 0 0
    (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) rfl rfl rfl
  have key := FramedAnnulus.degree_collarAction_decorate_core (1 : ℚ) 0 0
    (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) hdeg
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hturn : map (o := thickenedOrientation Surface.torusOrientation)
      (o' := thickenedOrientation Surface.torusOrientation)
      (j := Prod.map (Torus.linDiffeomorph hdet) (id : ℝ → ℝ)) (1 : ℚ) 0 0
      (contMDiff_prodMap_id (Torus.linDiffeomorph hdet).contMDiff)
      ((Torus.linDiffeomorph hdet).injective.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff (Torus.linDiffeomorph hdet).contMDiff hΦ)
      (TorusAlgebra.decorate 1 0 0 1
        (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool)))) =
      TorusAlgebra.decorate 1 0 0 γ
        (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool))) := by
    rw [FramedAnnulus.closure, TorusAlgebra.decorate, TorusAlgebra.decorate, map_mk, map_mk, map_mk]
    have hfun : ∀ w, Prod.map (Torus.linDiffeomorph hdet) (id : ℝ → ℝ)
        (TorusPlacement.slopeEmbedding 1 w) = TorusPlacement.slopeEmbedding γ w := fun w => by
      show ((_ ^ (0 : ℤ) * _ ^ (-1 : ℤ), _ ^ (1 : ℤ) * _ ^ (0 : ℤ)), _) = _
      simp [TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix, γ]
    simp only [hfun]
  have h1 := congrArg Φ h0
  rw [collarAction_comp_prodMap _ _ _ Lens.isCollarOfEnd_shell _ hΦ, hturn, key, key] at h1
  simp [γ] at h1

section SolidTorus

open TorusAlgebra FramedAnnulus

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The elements `P_x` act with the bracket of the torus: for instance `P_(m,0)` and `P_(0,n)`
fail to commute by `(s^(mn) - s^(-mn)) P_(m,n)`. -/
theorem collarAction_shell_commutator (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {x y : ℤ × ℤ}
    {A B S : TorusAlgebra v s} (hA : IsSlopePowerSum v s x A) (hB : IsSlopePowerSum v s y B)
    (hS : IsSlopePowerSum v s (x + y) S) :
    collarAction _ _ _ Lens.isCollarOfEnd_shell A ∘ₗ
          collarAction _ _ _ Lens.isCollarOfEnd_shell B -
        collarAction _ _ _ Lens.isCollarOfEnd_shell B ∘ₗ
          collarAction _ _ _ Lens.isCollarOfEnd_shell A =
      (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
          ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) •
        collarAction _ _ _ Lens.isCollarOfEnd_shell S := by
  rw [← map_smul, ← (hA.commutator hs hB).2 S hS, map_sub, collarAction_map_mul,
    collarAction_map_mul]
  rfl

/-- Every decoration `P_(0,n)` of the meridian takes the empty link to
`(v^(-n) - v^n) / (s^n - s^(-n))`. -/
theorem collarAction_shell_meridian_powerSum (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {n : ℤ}
    (hn : n ≠ 0) {A : TorusAlgebra v s} (hA : IsSlopePowerSum v s (0, n) A) :
    collarAction _ _ _ Lens.isCollarOfEnd_shell A (1 : AnnulusAlgebra v s) =
      ((((v ^ (-n) : Kˣ) : K) - ((v ^ n : Kˣ) : K)) /
        (((s ^ n : Kˣ) : K) - ((s ^ (-n) : Kˣ) : K))) • (1 : AnnulusAlgebra v s) := by
  obtain ⟨P, h0, hP⟩ := exists_slopeFamily (v := v) hs
  obtain ⟨ρ, hρ⟩ := exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell
  rw [eq_slopeFamily hP hA, ← hρ]
  refine (Cables.apply_vertical hP hs hρ (satisfiesBracket_slopeFamily hs h0 hP) hn).trans ?_
  simp [EllipticHall.Difference.vacuumEigen, EllipticHall.qDiff]

end SolidTorus

/-- Over `ℚ(s, v)` the closed idempotent of a diagram is an eigenvector of `P_(0,1)`, of value
`δ - (s - s⁻¹) v ∑ s^(-2c)`, and of `P_(0,-1)`, of value `δ + (s - s⁻¹) v⁻¹ ∑ s^(2c)`, the sums
over the cells, `c` the content. -/
theorem collarAction_shell_meridian_idempotent {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    {s v : Kˣ} (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    {A B : TorusAlgebra v s} (hA : TorusAlgebra.IsSlopePowerSum v s (0, 1) A)
    (hB : TorusAlgebra.IsSlopePowerSum v s (0, -1) B) {μ : YoungDiagram}
    {Q : FramedAnnulus.AnnulusAlgebra v s} (hQ : FramedAnnulus.IsIdempotentClosure v s μ Q) :
    collarAction _ _ _ Lens.isCollarOfEnd_shell A Q =
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) + -(((s : K) - ↑s⁻¹) * (v : K)) *
          ∑ c ∈ μ.cells, (((s ^ (-2 : ℤ)) ^ ((c.2 : ℤ) - c.1) : Kˣ) : K)) • Q ∧
      collarAction _ _ _ Lens.isCollarOfEnd_shell B Q =
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) + ((s : K) - ↑s⁻¹) * (↑v⁻¹ : K) *
          ∑ c ∈ μ.cells, (((s ^ (2 : ℤ)) ^ ((c.2 : ℤ) - c.1) : Kˣ) : K)) • Q := by
  rw [← FramedAnnulus.boundaryAction_eq_collarAction]
  exact ⟨FurtherNotions.SolidTorusAction.boundaryAction_meridian_idempotent hs hv hA hQ,
    FurtherNotions.SolidTorusAction.boundaryAction_reversed_meridian_idempotent hs hv hB hQ⟩

/-- Over `ℚ(s, v)` the element `P_(1,0)` adds one cell to the closed idempotents in all ways. -/
theorem collarAction_shell_longitude_idempotent {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    {s v : Kˣ} (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    {A : TorusAlgebra v s} (hA : TorusAlgebra.IsSlopePowerSum v s (1, 0) A)
    {Q : YoungDiagram → FramedAnnulus.AnnulusAlgebra v s}
    (hQ : ∀ μ, FramedAnnulus.IsIdempotentClosure v s μ (Q μ)) (μ : YoungDiagram) :
    collarAction _ _ _ Lens.isCollarOfEnd_shell A (Q μ) = ∑ ν ∈ μ.upperCovers, Q ν := by
  rw [← FramedAnnulus.boundaryAction_eq_collarAction]
  exact FurtherNotions.SolidTorusAction.boundaryAction_core_idempotent hs hv hA hQ μ

/-- The number `s_(μ,ν)` of Morton and Samuelson, the value of a meridian on `Q_(μ,ν)`. -/
def meridianValue {K : Type*} [Field K] (v s : Kˣ) (μ ν : YoungDiagram) : K :=
  ((s : K) - ↑s⁻¹) * (↑v⁻¹ * ∑ a ∈ μ.cells, ((s ^ (2 * ((a.2 : ℤ) - a.1)) : Kˣ) : K) -
      v * ∑ a ∈ ν.cells, ((s ^ (-(2 * ((a.2 : ℤ) - a.1))) : Kˣ) : K)) +
    ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)

/-- The formulas of Morton and Samuelson for an action `ρ` of the skein algebra of the torus, where
`(0, 1)` runs along the core, and elements `Q_(μ,ν)`: `P_(1,0)` and `P_(-1,0)` multiply `Q_(μ,ν)` by
`s_(μ,ν)` and `s_(ν,μ)`, `P_(0,1)` adds a cell to `μ` or takes one from `ν`, and `P_(0,-1)` takes one
from `μ` or adds one to `ν`. -/
def ActsOnPairs {K : Type*} [Field K] {v s : Kˣ} (P : ℤ × ℤ → TorusAlgebra v s)
    (ρ : TorusAlgebra v s →ₗ[K] Module.End K (FramedAnnulus.AnnulusAlgebra v s))
    (Q : YoungDiagram × YoungDiagram → FramedAnnulus.AnnulusAlgebra v s) : Prop :=
  ∀ μ ν, ρ (P (1, 0)) (Q (μ, ν)) = meridianValue v s μ ν • Q (μ, ν) ∧
    ρ (P (-1, 0)) (Q (μ, ν)) = meridianValue v s ν μ • Q (μ, ν) ∧
    ρ (P (0, 1)) (Q (μ, ν)) = ∑ α ∈ μ.upperCovers, Q (α, ν) + ∑ β ∈ ν.lowerCovers, Q (μ, β) ∧
    ρ (P (0, -1)) (Q (μ, ν)) = ∑ β ∈ μ.lowerCovers, Q (β, ν) + ∑ α ∈ ν.upperCovers, Q (μ, α)

/-- Over `ℚ(s, v)` the skein of the solid torus has a basis `Q_(μ,ν)` that contains the closed
idempotents, on which the skein algebra of the torus acts by these formulas along the collar whose
torus has the core in the direction `(0, 1)`. -/
theorem exists_basis_collarAction {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    {s v : Kˣ} (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    {P : ℤ × ℤ → TorusAlgebra v s} (hP : ∀ x ≠ 0, TorusAlgebra.IsSlopePowerSum v s x (P x)) :
    ∃ Q : Module.Basis (YoungDiagram × YoungDiagram) K (FramedAnnulus.AnnulusAlgebra v s),
      ActsOnPairs P (collarAction _ _ _ FramedAnnulus.isCollarOfEnd_coreCollar) Q ∧
        ∀ μ, FramedAnnulus.IsIdempotentClosure v s μ (Q (μ, ⊥)) := by
  obtain ⟨Q, h1, h2⟩ := FurtherNotions.AnnulusBasis.exists_basis_coreAction hs hv
  exact ⟨Q, h2 (hP (1, 0) (by simp)) (hP (-1, 0) (by simp)) (hP (0, 1) (by simp))
    (hP (0, -1) (by simp)), h1⟩

/-- The four elements `P_(±1,0)` and `P_(0,±1)` determine the action. -/
theorem collarAction_shell_unique {K : Type*} [Field K] [CharZero K] {v s : Kˣ}
    (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {P : ℤ × ℤ → TorusAlgebra v s}
    (hP : ∀ x ≠ 0, TorusAlgebra.IsSlopePowerSum v s x (P x))
    (ρ : TorusAlgebra v s →ₐ[K] Module.End K (FramedAnnulus.AnnulusAlgebra v s))
    (hρ : ∀ x ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℤ × ℤ)),
      ρ (P x) = collarAction _ _ _ Lens.isCollarOfEnd_shell (P x)) (y : TorusAlgebra v s) :
    ρ y = collarAction _ _ _ Lens.isCollarOfEnd_shell y := by
  obtain ⟨σ, hσ⟩ := exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell
  have hσ' := LinearMap.congr_fun hσ
  refine (DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top
    (FurtherNotions.SolidTorusAction.adjoin_four_eq_top hs (hP (1, 0) (by simp)) (hP (-1, 0) (by simp))
      (hP (0, 1) (by simp)) (hP (0, -1) (by simp))) ?_) y).trans (hσ' y)
  rintro _ (rfl | rfl | rfl | rfl) <;> exact (hρ _ (by simp)).trans (hσ' _).symm

end Homfly.FramedSkein

namespace Supplements.CollarAction

open Homfly Homfly.FramedSkein Skein Set Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}
  {R : Type*} [CommRing R] (a z δ : R)

/-- **Gluing is union**: a link `b` of the surface above the height `t₀` acts on a link `c` of the
manifold that misses the collar from this height on by the class of `e (b) ∪ c`. -/
theorem collarAction_mk_outside (h : IsCollarOfEnd oF o e) {t₀ : ℝ} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I' c) (h₁ : ∀ q ∈ bandSet b, t₀ < q.2)
    (h₂ : Disjoint (bandSet c) (e '' {q | t₀ ≤ q.2})) :
    ∃ hu, collarAction a z δ h (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ c hc) =
      mk o a z δ (Fin.append (fun i p => e (b i p)) c) hu := by
  have hl : Differentiable ℝ Collar.lift := Collar.contDiff_lift.differentiable (by simp)
  have hs : Differentiable ℝ Collar.squeeze := Collar.contDiff_squeeze.differentiable (by simp)
  have hid : ∀ u t : ℝ, t ≤ 0 → Height.mix Collar.squeeze id u t = t := fun u t ht => by
    rw [Height.mix, Collar.squeeze_of_nonpos ht]
    simp only [id]
    ring
  have hdl := Height.deriv_mix_pos hl differentiable_id Collar.deriv_lift_pos Height.deriv_id_pos
  have hds := Height.deriv_mix_pos hs differentiable_id Collar.deriv_squeeze_pos
    Height.deriv_id_pos
  have key : ∀ u, IsBandFamily I' (Fin.append
      (fun i p => e ((b i p).1, Height.mix Collar.lift id u (b i p).2))
      fun i p => Collar.push e (Height.mix Collar.squeeze id u) (c i p)) := fun u => by
    refine (hb.comp_of_preserves
      (Collar.contMDiff_level h.1.contMDiff (Height.contDiff_mix_apply Collar.contDiff_lift
        contDiff_id u)) (Collar.injective_level h.2.1 (hdl u))
      (Collar.preserves_level h.1.contMDiff h.2.2.1
        (Height.contDiff_mix_apply Collar.contDiff_lift contDiff_id u) (hdl u))).append
      (hc.comp_of_preserves (Collar.contMDiff_push h.1 h.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u) (hid u))
        (Collar.injective_push h.2.1 (Height.injective_of_deriv_pos (hds u)))
        (Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2
          (Height.contDiff_mix_apply Collar.contDiff_squeeze contDiff_id u) (hds u) (hid u))) ?_
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    refine Set.disjoint_left.2 fun x ⟨i, s, t, ht, hx⟩ ⟨j, s', t', ht', hy⟩ => ?_
    subst hx
    beta_reduce at hy
    by_cases hr : c j (s', t') ∈ range e
    · obtain ⟨q, hq⟩ := hr
      have hq1 : q.2 < t₀ := not_le.1 fun hq1 =>
        Set.disjoint_left.1 h₂ ⟨j, s', t', ht', rfl⟩ ⟨q, hq1, hq⟩
      rw [← hq, Collar.push_apply h.2.1] at hy
      have h2 := congrArg Prod.snd (h.2.1 hy)
      have h3 := h₁ _ ⟨i, s, t, ht, rfl⟩
      have h4 := Collar.one_lt_lift (b i (s, t)).2
      have h5 := Collar.squeeze_lt_one q.2
      simp only [Height.mix, id] at h2
      rcases h1.eq_or_lt with h6 | h6
      · rw [h6] at h2
        linarith
      · nlinarith [mul_pos (sub_pos.2 h6) (sub_pos.2 (h5.trans h4)),
          mul_nonneg h0 (sub_pos.2 (hq1.trans h3)).le]
    · rw [Collar.push_of_notMem_range hr] at hy
      exact hr ⟨_, hy.symm⟩
  have k0 : Height.mix Collar.lift id 1 = id := funext fun t => Height.mix_one _ _ t
  have k1 : Height.mix Collar.squeeze id 1 = id := funext fun t => Height.mix_one _ _ t
  have hu : IsBandFamily I' (Fin.append (fun i p => e (b i p)) c) := by
    have h1 := key 1
    simp only [k0, k1, Collar.push_id h.2.1, id] at h1
    exact h1
  refine ⟨hu, (collarAction_mk_mk a z δ h b hb c hc).choose_spec.trans (mk_congr _ _ _ _
    (Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun u => Fin.append
      (fun i p => e ((b i p).1, Height.mix Collar.lift id u (b i p).2))
      fun i p => Collar.push e (Height.mix Collar.squeeze id u) (c i p), Equiv.refl _, fun _ => 1,
      contMDiff_append_family
        (G := fun u i p => e ((b i p).1, Height.mix Collar.lift id u (b i p).2))
        (G' := fun u i p => Collar.push e (Height.mix Collar.squeeze id u) (c i p))
        (fun i => h.1.contMDiff.comp (Height.contMDiff_family_vector
          (Height.contDiff_mix Collar.contDiff_lift contDiff_id)
          (Skein.contMDiff_const_family (hb.1 i))))
        (fun i => (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
          (Φ := fun q => Height.mix Collar.squeeze id q.1 q.2)
          (Height.contDiff_mix Collar.contDiff_squeeze contDiff_id) hid).comp
            ((contDiff_fst.contMDiff).prodMk ((hc.1 i).comp contDiff_snd.contMDiff))),
      fun u _ => key u, fun _ => abs_one, ?_, fun i s t => ?_⟩)))⟩
  · simp only [show Height.mix Collar.lift id 0 = Collar.lift from
      funext fun t => Height.mix_zero _ _ t, show Height.mix Collar.squeeze id 0 = Collar.squeeze
        from funext fun t => Height.mix_zero _ _ t]
    rfl
  · simp only [Equiv.refl_apply, one_mul, k0, k1, Collar.push_id h.2.1, id]

/-- **Uniqueness**: gluing is the only bilinear map with this value where `b` lies above the height
`1` and `c` misses the collar from there on. -/
theorem eq_collarAction_of_outside (h : IsCollarOfEnd oF o e)
    (φ : FramedSkein (thickenedOrientation oF) a z δ →ₗ[R] Module.End R (FramedSkein o a z δ))
    (hφ : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
      (c : Fin m → ℝ × ℝ → M) (hc : IsBandFamily I' c)
      (hu : IsBandFamily I' (Fin.append (fun i p => e (b i p)) c)), (∀ q ∈ bandSet b, 1 < q.2) →
      Disjoint (bandSet c) (e '' {q | 1 ≤ q.2}) →
      φ (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ c hc) =
        mk o a z δ (Fin.append (fun i p => e (b i p)) c) hu) :
    φ = collarAction a z δ h := by
  refine hom_ext fun n b hb => hom_ext fun m c hc => ?_
  have hb' := hb.prodMap_id Collar.contDiff_lift Collar.deriv_lift_pos
  have hc' : IsBandFamily I' fun i p => Collar.shrink e (c i p) :=
    hc.comp_of_preserves (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2)
      (Collar.injective_shrink h.2.1) (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨hu, hv⟩ := collarAction_mk_mk a z δ h b hb c hc
  rw [hv, ← mk_shrink a z δ h hc hc', ← mk_congr _ a z δ
    (FramedSkeinAlgebra.mk_heightChange hb Collar.contDiff_lift Collar.deriv_lift_pos)]
  refine hφ _ _ _ hb' _ hc' hu ?_ ?_
  · rintro _ ⟨i, s, t, -, rfl⟩
    exact Collar.one_lt_lift _
  · refine (Collar.disjoint_range_push h.2.1 Collar.squeeze_lt_one).mono_left ?_
    rintro _ ⟨i, s, t, -, rfl⟩
    exact ⟨_, rfl⟩

end Supplements.CollarAction

end
