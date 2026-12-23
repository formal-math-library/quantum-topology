/-
Frames of the tori of a diagram and of its images under diffeomorphisms.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality

/-!
# Frames of moving tori

Diffeomorphisms of the surface of a diagram carry its circles, hence the two tori, to those of the
image diagrams, and they change the complex structure at the common points.  Coordinate frames of
the tori can be chosen such that the differentials carry the frames of the diagram to those of its
images, up to positive factors along one torus, and such that the angles at the common points move
continuously.

## Main results

* `FarFloer.Signs.continuous_velocityRatio`: the ratios of the velocities move continuously.
* `FarFloer.Signs.exists_movingFrames`: the frames.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily
open HeegaardFloer.ClassMaslov
open HeegaardFloer.Conjugation FloerAnalysis.IndexBridge
open FloerAnalysis FloerAnalysis.SymFamily FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S}

/-- Fields of matrices along the tori of two families that fit at the common points. -/
private theorem exists_framedTori_of_matrices (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {A B : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => A p.1 (fun k => Circle.exp (p.2 k)) i j)
    (hAd : ∀ t σ, (A t σ).det ≠ 0) (hA0 : ∀ σ σ', A 0 σ = A 0 σ')
    (hB : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => B p.1 (fun k => Circle.exp (p.2 k)) i j)
    (hBd : ∀ t σ, (B t σ).det ≠ 0) (hB0 : ∀ σ σ', B 0 σ = B 0 σ')
    {θ : SymmetricProductSpace S d → Fin d → ℝ}
    (hθ : ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), IsGeneric (θ x) ∧
      ∀ v, torusFrame a (torusParam a x) (A 1 (torusParam a x)) v =
        torusFrame b (torusParam b x) (B 1 (torusParam b x)) (TR.endRotation (θ x) 1 v)) :
    ∃ F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)), F.ExtendsLocally ∧
      IsCoordinateFrame (torus (range ∘ a)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) F.frameβ ∧ F.angle = θ ∧
      (F.frameα = fun x => torusFrame a (torusParam a x) (A 1 (torusParam a x))) ∧
      F.frameβ = fun x => torusFrame b (torusParam b x) (B 1 (torusParam b x)) := by
  have hA1 (i j) : ContDiff ℝ ∞ fun φ : Fin d → ℝ => A 1 (fun k => Circle.exp (φ k)) i j :=
    (hA i j).comp (contDiff_const.prodMk contDiff_id)
  have hB1 (i j) : ContDiff ℝ ∞ fun φ : Fin d → ℝ => B 1 (fun k => Circle.exp (φ k)) i j :=
    (hB i j).comp (contDiff_const.prodMk contDiff_id)
  exact ⟨{
    frameα := fun x => torusFrame a (torusParam a x) (A 1 (torusParam a x))
    frameβ := fun x => torusFrame b (torusParam b x) (B 1 (torusParam b x))
    angle := θ
    bijective_α := fun _ _ => bijective_torusFrame ha _ (hAd 1 _)
    bijective_β := fun _ _ => bijective_torusFrame hb _ (hBd 1 _)
    image_α := fun _ hx => image_torusFrame ha has (hAd 1) hx
    image_β := fun _ hx => image_torusFrame hb hbs (hBd 1) hx
    smooth_α := fun _ _ hγ hm v => contMDiffOn_torusFrame ha has hA1 hγ hm v
    smooth_β := fun _ _ hγ hm v => contMDiffOn_torusFrame hb hbs hB1 hγ hm v
    isGeneric := fun x hx => (hθ x hx).1
    rotation := fun x hx => (hθ x hx).2 },
    ⟨extendsLocallyAlong_torusFrame ha has hA1, extendsLocallyAlong_torusFrame hb hbs hB1⟩,
    isCoordinateFrame_torusFrame ha has hA hAd hA0, isCoordinateFrame_torusFrame hb hbs hB hBd hB0,
    rfl, rfl, rfl⟩

variable {σ τ : Fin d → Circle} {π : Equiv.Perm (Fin d)}

/-- The velocities at a common point of the tori: the images of the velocities of `a` are multiples
of those of `b`. -/
theorem torusVector_single (hπ : (fun k => b k (τ k)) = (fun k => a k (σ k)) ∘ π)
    {w : ℂ} {k : Fin d} (hw : velocity (a (π k)) (σ (π k)) = w * velocity (b k) (τ k)) :
    torusVector SymmetricProductSpace.mk a σ (Pi.single (π k) 1) =
      w • torusVector SymmetricProductSpace.mk b τ (Pi.single k 1) := by
  classical
  rw [torusVector, torusVector, hπ, ← map_smul,
    ← quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
      SymmetricProductSpace.mk_eq_mk_iff _ π]
  congr 1
  funext j
  by_cases h : j = k
  · subst h
    simp [hw]
  · simp [Pi.single_apply, h]

/-- **The frames at a common point** of the tori. -/
private theorem torusFrame_eq (hπ : (fun k => b k (τ k)) = (fun k => a k (σ k)) ∘ π) {w : Fin d → ℂ}
    (hw : ∀ k, velocity (a (π k)) (σ (π k)) = w (π k) * velocity (b k) (τ k)) (hw0 : ∀ k, w k ≠ 0)
    {ε : Fin d → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) (v : Fin d → ℂ) :
    torusFrame a σ (Matrix.diagonal fun k => ‖w k‖⁻¹) v =
      torusFrame b τ ((Matrix.diagonal ε).submatrix π id)
        (TR.endRotation (fun k => Complex.arg (ε k * w k)) 1 v) := by
  classical
  rw [torusFrame_apply, torusFrame_apply, torusVector, torusVector, hπ,
    ← quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
      SymmetricProductSpace.mk_eq_mk_iff _ π]
  congr 1
  funext j
  simp only [Function.comp_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
    TR.endRotation_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (π j) (fun k _ hk => by simp [Ne.symm hk]) (by simp),
    Finset.sum_eq_single (π j) (fun k _ hk => by simp [Ne.symm hk]) (by simp), hw]
  simp only [if_true, Complex.ofReal_one, mul_one]
  have h1 := Complex.norm_mul_exp_arg_mul_I (ε (π j) * w (π j))
  have h2 : ‖(ε (π j) : ℂ) * w (π j)‖ = ‖w (π j)‖ := by
    rcases hε (π j) with h | h <;> simp [h]
  have h3 : (ε (π j) : ℂ) * ε (π j) = 1 := by
    rcases hε (π j) with h | h <;> simp [h]
  have h4 : (‖w (π j)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hw0 _)
  rw [h2] at h1
  generalize Complex.exp (Complex.arg (ε (π j) * w (π j)) * Complex.I) = e at h1 ⊢
  push_cast
  field_simp
  linear_combination (-(v (π j)) * velocity (b j) (τ j) * ε (π j)) * h1 +
    (-(v (π j)) * velocity (b j) (τ j) * w (π j)) * h3

/-- The parameters of a point of the torus. -/
private theorem mk_torusParam (ha : IsCurveFamily a) {q : SymmetricProductSpace S d}
    (hq : q ∈ torus (range ∘ a)) :
    SymmetricProductSpace.mk (fun k => a k (torusParam a q k)) = q := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hq
  rw [torusParam_apply ha]

section Image

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}

/-- The parameters of the image of a point of the torus. -/
theorem torusParam_image (ha : IsCurveFamily a) (ha' : IsCurveFamily fun k => h ∘ a k)
    {q : SymmetricProductSpace S d} (hq : q ∈ torus (range ∘ a)) :
    torusParam (fun k => h ∘ a k) (symmetricHomeomorph h q) = torusParam a q := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hq
  exact (congrArg _ (symmetricMap_mk h _)).trans
    ((torusParam_apply ha' σ).trans (torusParam_apply ha σ).symm)

/-- **The tangent vectors of tori** which correspond under a diffeomorphism. -/
theorem diffeoDeriv_torusVector (ha : IsCurveFamily a)
    (ha' : IsCurveFamily fun k => h ∘ a k)
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d}
    (hΦ : ∀ x ∈ torus (range ∘ a), Φ x = symmetricHomeomorph h x) {q : SymmetricProductSpace S d}
    (hq : q ∈ torus (range ∘ a)) (r : Fin d → ℝ) :
    diffeoDeriv Φ q (torusVector SymmetricProductSpace.mk a (torusParam a q) fun k => (r k : ℂ)) =
      torusVector SymmetricProductSpace.mk (fun k => h ∘ a k) (torusParam a q)
        fun k => (r k : ℂ) := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hq
  rw [torusParam_apply ha]
  choose φ hφ using fun k => Circle.exp_surjective (σ k)
  obtain rfl : (fun k => Circle.exp (φ k)) = σ := funext hφ
  obtain ⟨A, hA, hAr⟩ := exists_hasFDerivAt_torusPoint ha φ
  obtain ⟨A', hA', hAr'⟩ := exists_hasFDerivAt_torusPoint ha' φ
  have hp (ψ : Fin d → ℝ) : Φ (torusPoint a ψ) = torusPoint (fun k => h ∘ a k) ψ :=
    (hΦ _ ⟨_, fun k => mem_range_self _, rfl⟩).trans (symmetricMap_mk h _)
  have h1 : HasFDerivWithinAt (fun z => chartAt (Fin d → ℂ) (Φ (torusPoint a φ))
      (Φ ((chartAt (Fin d → ℂ) (torusPoint a φ)).symm z))) (diffeoDeriv Φ (torusPoint a φ))
      (range 𝓘(ℝ, Fin d → ℂ)) (chartAt (Fin d → ℂ) (torusPoint a φ) (torusPoint a φ)) :=
    ((Φ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, hp] at h1
  have h2 : A' = (diffeoDeriv Φ (torusPoint a φ)).comp A := by
    refine hA'.unique ((h1.comp φ hA).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_torusPoint ha).continuousAt.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) (torusPoint a φ)).open_source.mem_nhds
        (mem_chart_source _ _))] with ψ hψ
    rw [← hp ψ]
    exact congrArg _ (congrArg Φ ((chartAt (Fin d → ℂ) (torusPoint a φ)).left_inv hψ).symm)
  rw [← hAr, ← hAr', h2]
  rfl

end Image

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A permutation of finitely many points and signs with an even product. -/
private theorem exists_signs (hd : 0 < d) (π : Equiv.Perm (Fin d)) : ∃ ε : Fin d → ℝ,
    (∀ k, ε k = 1 ∨ ε k = -1) ∧ 0 < ((Matrix.diagonal ε).submatrix π id).det := by
  have hs : (Equiv.Perm.sign π : ℝ) = 1 ∨ (Equiv.Perm.sign π : ℝ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  refine ⟨fun k => if k = ⟨0, hd⟩ then Equiv.Perm.sign π else 1, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hs, .inl rfl]
  · rw [Matrix.det_permute, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ]
    rcases hs with h | h <;> simp [h]

/-- The ratios of two directions for complex structures which depend continuously on a
parameter. -/
theorem continuous_ratio {P : Type*} [TopologicalSpace P] {U V : Fin d → ℂ} (hU : U ≠ 0)
    {K : P → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : Continuous K) {w : P → ℂ} {w₀ : ℂ}
    (hw₀ : w₀.im ≠ 0) (hV : V = w₀ • U) (h : ∀ s, V = (w s).re • U + (w s).im • K s U) :
    Continuous w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hU
  rw [Pi.zero_apply] at hj
  set κ : P → ℂ := fun s => K s U j / U j
  have hκ : Continuous κ :=
    ((continuous_apply j).comp (hK.clm_apply continuous_const)).div_const _
  have hw (s) : w₀ = (w s).re + (w s).im * κ s := by
    have h1 := congrFun ((hV.symm.trans (h s))) j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul] at h1
    simp only [κ]
    field_simp
    linear_combination h1
  have him (s) : w₀.im = (w s).im * (κ s).im := by simpa using congrArg Complex.im (hw s)
  have hre (s) : w₀.re = (w s).re + (w s).im * (κ s).re := by simpa using congrArg Complex.re (hw s)
  have hne (s) : (κ s).im ≠ 0 := fun h0 => hw₀ (by rw [him s, h0, mul_zero])
  have h1 (s) : w s = ((w₀.re - w₀.im / (κ s).im * (κ s).re : ℝ) : ℂ) +
      ((w₀.im / (κ s).im : ℝ) : ℂ) * Complex.I := by
    have h2 : w₀.im / (κ s).im = (w s).im := by rw [him s, mul_div_cancel_right₀ _ (hne s)]
    rw [h2, hre s, add_sub_cancel_right, Complex.re_add_im]
  have h3 : Continuous fun s => w₀.im / (κ s).im :=
    continuous_const.div (Complex.continuous_im.comp hκ) hne
  rw [funext h1]
  exact (Complex.continuous_ofReal.comp (continuous_const.sub
    (h3.mul (Complex.continuous_re.comp hκ)))).add
    ((Complex.continuous_ofReal.comp h3).mul continuous_const)

section Ratios

/-- A direction of a torus is the same for real tuples and complex ones. -/
private theorem ofReal_single (k : Fin d) :
    (fun j => ((Pi.single k 1 : Fin d → ℝ) j : ℂ)) = (Pi.single k 1 : Fin d → ℂ) := by
  funext j
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The directions of the circles at a common point, for the complex structure of the image. -/
private theorem torusVector_image {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (ha' : IsCurveFamily fun k => h ∘ a k) (hb' : IsCurveFamily fun k => h ∘ b k)
    (hΦ : ∀ x ∈ torus (range ∘ a) ∪ torus (range ∘ b), Φ x = symmetricHomeomorph h x)
    {q : SymmetricProductSpace S d} (hq : q ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hπ : (fun k => b k (torusParam b q k)) = (fun k => a k (torusParam a q k)) ∘ π) {k : Fin d}
    {w : ℂ} (hw : velocity (h ∘ a (π k)) (torusParam a q (π k)) =
      w * velocity (h ∘ b k) (torusParam b q k)) :
    torusVector SymmetricProductSpace.mk a (torusParam a q) (Pi.single (π k) 1) =
      w.re • torusVector SymmetricProductSpace.mk b (torusParam b q) (Pi.single k 1) +
        w.im • (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
          pullbackPath Φ (complexPath _ _) 0 q)
            (torusVector SymmetricProductSpace.mk b (torusParam b q) (Pi.single k 1)) := by
  have hinj : Injective (diffeoDeriv Φ q) := fun a b hab => by
    rw [← diffeoDeriv_symm_diffeoDeriv Φ q a, hab, diffeoDeriv_symm_diffeoDeriv]
  have hK' (U : Fin d → ℂ) : diffeoDeriv Φ q ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      pullbackPath Φ (complexPath _ _) 0 q) U) = Complex.I • diffeoDeriv Φ q U :=
    intertwines_pullbackPath Φ (complexPath _ _) 0 q U
  refine hinj ?_
  rw [map_add, map_smul, map_smul, hK', ← ofReal_single, ← ofReal_single,
    diffeoDeriv_torusVector ha ha' (fun x hx => hΦ x (.inl hx)) hq.1,
    diffeoDeriv_torusVector hb hb' (fun x hx => hΦ x (.inr hx)) hq.2, ofReal_single, ofReal_single,
    torusVector_single (a := fun k => h ∘ a k) (b := fun k => h ∘ b k)
      (funext fun k => congrArg h (congrFun hπ k)) hw]
  conv_lhs => rw [← Complex.re_add_im w, add_smul, mul_smul]
  rfl

variable {P : Type*} [TopologicalSpace P] {T : P → Type*} [∀ s, TopologicalSpace (T s)]
  [∀ s, ChartedSpace ℂ (T s)] [∀ s, RiemannSurface (T s)] [∀ s, Nonempty (T s)]
  {h : ∀ s, S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T s}
  {Φ : ∀ s, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T s) d}

/-- **The ratios of the velocities** at a common point of two tori are continuous in a parameter
that moves the families, and at a parameter with the complex structure itself nothing changes. -/
theorem continuous_velocityRatio (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (ha' : ∀ s, IsCurveFamily fun k => h s ∘ a k) (hb' : ∀ s, IsCurveFamily fun k => h s ∘ b k)
    (hΦ : ∀ s, ∀ x ∈ torus (range ∘ a) ∪ torus (range ∘ b), Φ s x = symmetricHomeomorph (h s) x)
    {t₀ : P} (h₀ : pullbackPath (Φ t₀) (complexPath _ _) = complexPath _ _)
    {q : SymmetricProductSpace S d} (hq : q ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hK : Continuous fun s =>
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from pullbackPath (Φ s) (complexPath _ _) 0 q))
    (hπ : (fun k => b k (torusParam b q k)) = (fun k => a k (torusParam a q k)) ∘ π) {k : Fin d}
    (him : (velocity (a (π k)) (torusParam a q (π k)) / velocity (b k) (torusParam b q k)).im ≠ 0) :
    (Continuous fun s => velocity (h s ∘ a (π k)) (torusParam a q (π k)) /
        velocity (h s ∘ b k) (torusParam b q k)) ∧
      velocity (h t₀ ∘ a (π k)) (torusParam a q (π k)) /
          velocity (h t₀ ∘ b k) (torusParam b q k) =
        velocity (a (π k)) (torusParam a q (π k)) / velocity (b k) (torusParam b q k) := by
  have hne : torusVector SymmetricProductSpace.mk b (torusParam b q) (Pi.single k 1) ≠ 0 := by
    intro h1
    have h2 : torusVector SymmetricProductSpace.mk b (torusParam b q) 0 = 0 := by
      simp only [torusVector, Pi.zero_apply, zero_mul]
      exact map_zero _
    have h3 := congrFun (torusVector_injective
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hb _ (h1.trans h2.symm)) k
    simp at h3
  have hV (s) := torusVector_image ha hb (ha' s) (hb' s) (hΦ s) hq hπ
    (div_mul_cancel₀ (velocity (h s ∘ a (π k)) (torusParam a q (π k)))
      ((hb' s).velocity_ne_zero k _)).symm
  have hS := torusVector_single hπ
    (div_mul_cancel₀ (velocity (a (π k)) (torusParam a q (π k))) (hb.velocity_ne_zero k _)).symm
  refine ⟨continuous_ratio hne hK him hS hV, smul_left_injective ℂ hne (Eq.trans ?_ hS)⟩
  rw [hV t₀, h₀]
  generalize velocity (h t₀ ∘ a (π k)) (torusParam a q (π k)) /
    velocity (h t₀ ∘ b k) (torusParam b q k) = w
  conv_lhs => rw [← Complex.re_add_im w]
  exact (add_smul _ _ _).trans (congrArg _ (mul_smul _ _ _))

end Ratios

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A function on the torus, smooth in the angles, which is one at a point and zero at finitely many
others. -/
private theorem exists_weight {P : Set (Fin d → Circle)} (hP : P.Finite) (σ : Fin d → Circle) :
    ∃ β : (Fin d → Circle) → ℝ, (ContDiff ℝ ∞ fun φ : Fin d → ℝ => β fun k => Circle.exp (φ k)) ∧
      Continuous β ∧ (σ ∈ P → β σ = 1) ∧ ∀ σ' ∈ P, σ' ≠ σ → β σ' = 0 := by
  classical
  obtain ⟨M, hMs, -, hM⟩ := exists_matrixField (n := Unit) hP
    (fun σ' => Matrix.of fun _ _ => if σ' = σ then 2 else 1) fun σ' _ => by
      rw [Matrix.det_unique, Matrix.of_apply]
      split_ifs <;> norm_num
  have hs : ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) () () - 1 :=
    (hMs () ()).sub contDiff_const
  refine ⟨fun σ' => M σ' () () - 1, hs, ?_, fun hσ => ?_, fun σ' hσ' hne => ?_⟩
  · exact (IsOpenQuotientMap.piMap fun _ : Fin d => ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap.continuous_iff.2
      hs.continuous
  · simp only [hM σ hσ, Matrix.of_apply, if_true]
    norm_num
  · simp only [hM σ' hσ', Matrix.of_apply, if_neg hne, sub_self]

/-- An argument of a number that is not real is no multiple of `π`. -/
private theorem isGeneric_arg {w : Fin d → ℂ} (hw : ∀ k, (w k).im ≠ 0) :
    IsGeneric fun k => Complex.arg (w k) := fun k n h => by
  have h1 := Complex.sin_arg (w k)
  rw [show Complex.arg (w k) = n * Real.pi from h, Real.sin_int_mul_pi] at h1
  exact (div_ne_zero (hw k) (norm_ne_zero_iff.2 fun h0 => hw k (by simp [h0]))) h1.symm

/-- **Frames from the ratios of the velocities.** -/
private theorem exists_framedTori_of_ratios (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {l : (Fin d → Circle) → Fin d → ℝ}
    (hl : ∀ k, ContDiff ℝ ∞ fun φ : Fin d → ℝ => l (fun k => Circle.exp (φ k)) k)
    {B : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => B p.1 (fun k => Circle.exp (p.2 k)) i j)
    (hBd : ∀ t σ, (B t σ).det ≠ 0) (hB0 : ∀ σ σ', B 0 σ = B 0 σ')
    {π : SymmetricProductSpace S d → Equiv.Perm (Fin d)}
    {ε : SymmetricProductSpace S d → Fin d → ℝ} (hε : ∀ x k, ε x k = 1 ∨ ε x k = -1)
    {w : SymmetricProductSpace S d → Fin d → ℂ}
    (h : ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      (fun k => b k (torusParam b x k)) = (fun k => a k (torusParam a x k)) ∘ π x ∧
      (∀ k, velocity (a (π x k)) (torusParam a x (π x k)) =
        w x (π x k) * velocity (b k) (torusParam b x k)) ∧ (∀ k, (w x k).im ≠ 0) ∧
      (∀ k, l (torusParam a x) k = Real.log ‖w x k‖) ∧
      B 1 (torusParam b x) = (Matrix.diagonal (ε x)).submatrix (π x) id) :
    ∃ F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)), F.ExtendsLocally ∧
      IsCoordinateFrame (torus (range ∘ a)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) F.frameβ ∧
      (F.angle = fun x k => Complex.arg (ε x k * w x k)) ∧
      (F.frameα = fun x => torusFrame a (torusParam a x)
        (Matrix.diagonal fun k => Real.exp (-l (torusParam a x) k))) ∧
      F.frameβ = fun x => torusFrame b (torusParam b x) (B 1 (torusParam b x)) := by
  have hA (i j) : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => (Matrix.diagonal fun k =>
      Real.exp (-(p.1 * l (fun k => Circle.exp (p.2 k)) k)) : Matrix (Fin d) (Fin d) ℝ) i j := by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact (contDiff_fst.mul ((hl i).comp contDiff_snd)).neg.exp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact contDiff_const
  obtain ⟨F, hF, hα, hβ, h1, h2, h3⟩ := exists_framedTori_of_matrices ha hb has hbs
    (A := fun t σ => Matrix.diagonal fun k => Real.exp (-(t * l σ k))) (B := B)
    (θ := fun x k => Complex.arg (ε x k * w x k)) hA
    (fun t σ => by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (Real.exp_pos _).ne')
    (fun σ σ' => by simp) hB hBd hB0 fun x hx => by
      obtain ⟨hπ, hw, him, hlw, hBx⟩ := h x hx
      have hw0 (k) : w x k ≠ 0 := fun h0 => him k (by simp [h0])
      refine ⟨isGeneric_arg fun k => ?_, fun v => ?_⟩
      · rcases hε x k with h | h <;> simp [h, him k]
      · rw [hBx, ← torusFrame_eq hπ hw hw0 (hε x) v]
        simp only [one_mul, hlw, Real.exp_neg, Real.exp_log (norm_pos_iff.2 (hw0 _))]
  exact ⟨F, hF, hα, hβ, h1, by simpa using h2, h3⟩

end Families

variable {D : PointedDiagram} {T : ℝ → Type} [∀ a, TopologicalSpace (T a)]
  [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a} {hh : ∀ a, IsOrientationPreservingOn (h a) univ}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}

/-- **Frames of moving tori**: coordinate frames of the tori of a diagram and of its images under
diffeomorphisms, whose angles at the common points are continuous in the parameter. -/
theorem exists_movingFrames {t₀ : ℝ}
    (hΦ : ∀ a, ∀ s ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper),
      Φ a s = symmetricHomeomorph (h a) s)
    (h₀ : pullbackPath (Φ t₀) (complexPath _ _) = complexPath _ _)
    (hK : ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper), Continuous fun a =>
      (show (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) from pullbackPath (Φ a) (complexPath _ _) 0 q)) :
    ∃ (F : FramedTori (d := D.d) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
      (θ c : ℝ → SymmetricProductSpace D.Surface D.d → Fin D.d → ℝ),
      F.ExtendsLocally ∧ IsCoordinateFrame (torus (range ∘ D.lower)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ D.upper)) F.frameβ ∧
      (∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
        (Continuous fun a => θ a q) ∧ θ t₀ q = F.angle q) ∧
      ContinuousOn (fun p : ℝ × SymmetricProductSpace D.Surface D.d => c p.1 p.2)
        (univ ×ˢ torus (range ∘ D.lower)) ∧
      (∀ q ∈ torus (range ∘ D.lower), c t₀ q = 1) ∧
      ∀ a, ∃ F' : FramedTori (d := D.d) (torus (range ∘ (D.pushforward (h a) (hh a)).lower))
          (torus (range ∘ (D.pushforward (h a) (hh a)).upper)),
        F'.ExtendsLocally ∧
        IsCoordinateFrame (torus (range ∘ (D.pushforward (h a) (hh a)).lower)) F'.frameα ∧
        IsCoordinateFrame (torus (range ∘ (D.pushforward (h a) (hh a)).upper)) F'.frameβ ∧
        (∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper), F'.angle (Φ a q) = θ a q) ∧
        (∀ q ∈ torus (range ∘ D.lower), ∀ v : Fin D.d → ℝ,
          F'.frameα (Φ a q) (fun k => (v k : ℂ)) =
            diffeoDeriv (Φ a) q (F.frameα q fun k => ((c a q k * v k : ℝ) : ℂ))) ∧
        ∀ q ∈ torus (range ∘ D.upper), ∀ v : Fin D.d → ℝ,
          F'.frameβ (Φ a q) (fun k => (v k : ℂ)) =
            diffeoDeriv (Φ a) q (F.frameβ q fun k => (v k : ℂ)) := by
  classical
  set I := torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)
  have hfin : I.Finite :=
    finite_generators D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  set σ := torusParam D.lower
  set τ := torusParam D.upper
  have hσ {q} (hq : q ∈ torus (range ∘ D.lower)) :
      SymmetricProductSpace.mk (fun k => D.lower k (σ q k)) = q :=
    mk_torusParam D.isCurveFamily_lower hq
  have hτ {q} (hq : q ∈ torus (range ∘ D.upper)) :
      SymmetricProductSpace.mk (fun k => D.upper k (τ q k)) = q :=
    mk_torusParam D.isCurveFamily_upper hq
  have hπ (q : SymmetricProductSpace D.Surface D.d) : ∃ π : Equiv.Perm (Fin D.d), q ∈ I →
      (fun k => D.upper k (τ q k)) = (fun k => D.lower k (σ q k)) ∘ π := by
    by_cases hq : q ∈ I
    · exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).1 ((hσ hq.1).trans (hτ hq.2).symm)).imp
        fun _ h _ => h
    · exact ⟨1, fun h => absurd h hq⟩
  choose π hπ using hπ
  choose ε hε hεπ using fun q => exists_signs D.d_pos (π q)
  have hcs {c : Fin D.d → Circle → D.Surface} (hc : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) (k) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) :=
    (hc k).comp contMDiff_circleExp
  have ha (s) : IsCurveFamily fun k => h s ∘ D.lower k :=
    (D.pushforward (h s) (hh s)).isCurveFamily_lower
  have hb (s) : IsCurveFamily fun k => h s ∘ D.upper k :=
    (D.pushforward (h s) (hh s)).isCurveFamily_upper
  -- the ratios of the velocities at the common points
  set w : ℝ → SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ := fun s q k =>
    velocity (h s ∘ D.lower k) (σ q k) /
      velocity (h s ∘ D.upper ((π q).symm k)) (τ q ((π q).symm k)) with hw
  have him (s) {q} (hq : q ∈ I) (k) : (w s q k).im ≠ 0 := by
    refine (Index.im_div_ne_zero ((D.pushforward (h s) (hh s)).crosses _ _ _ _ ?_)).1
    have h1 := congrFun (hπ q hq) ((π q).symm k)
    simp only [comp_apply, Equiv.apply_symm_apply] at h1
    exact congrArg (h s) h1.symm
  have hπs (s) {q} (hq : q ∈ I) : (fun k => (h s ∘ D.upper k) (τ q k)) =
      (fun k => (h s ∘ D.lower k) (σ q k)) ∘ π q :=
    funext fun k => congrArg (h s) (congrFun (hπ q hq) k)
  have hwπ (s q k) : w s q (π q k) = velocity (h s ∘ D.lower (π q k)) (σ q (π q k)) /
      velocity (h s ∘ D.upper k) (τ q k) := by
    simp only [hw, Equiv.symm_apply_apply]
  have hwv (s q k) : velocity (h s ∘ D.lower (π q k)) (σ q (π q k)) =
      w s q (π q k) * velocity (h s ∘ D.upper k) (τ q k) :=
    hwπ s q k ▸ (div_mul_cancel₀ _ ((hb s).velocity_ne_zero k _)).symm
  have hdl (s) {q} (hq : q ∈ torus (range ∘ D.lower)) (r) :=
    diffeoDeriv_torusVector D.isCurveFamily_lower (ha s) (fun x hx => hΦ s x (.inl hx)) hq r
  have hdu (s) {q} (hq : q ∈ torus (range ∘ D.upper)) (r) :=
    diffeoDeriv_torusVector D.isCurveFamily_upper (hb s) (fun x hx => hΦ s x (.inr hx)) hq r
  have hratio {q} (hq : q ∈ I) (k) := continuous_velocityRatio D.isCurveFamily_lower
    D.isCurveFamily_upper ha hb hΦ h₀ hq (hK q hq) (hπ q hq) (k := k)
    (Index.im_div_ne_zero (D.crosses _ _ _ _ (congrFun (hπ q hq) k).symm)).1
  have hwD {q} (hq : q ∈ I) (k) : velocity (D.lower (π q k)) (σ q (π q k)) =
      w t₀ q (π q k) * velocity (D.upper k) (τ q k) := by
    rw [hwπ, (hratio hq k).2]
    exact (div_mul_cancel₀ _ (D.isCurveFamily_upper.velocity_ne_zero k _)).symm
  have hwc {q} (hq : q ∈ I) (k) : Continuous fun s => w s q k := by
    rw [← (π q).apply_symm_apply k]
    simpa only [hwπ] using (hratio hq ((π q).symm k)).1
  -- the logarithms of the ratios along the torus
  choose β hβs hβc hβ1 hβ0 using fun q => exists_weight (hfin.image σ) (σ q)
  set l : ℝ → (Fin D.d → Circle) → Fin D.d → ℝ := fun s σ' k =>
    ∑ q ∈ hfin.toFinset, β q σ' * Real.log ‖w s q k‖ with hl
  have hls (s k) : ContDiff ℝ ∞ fun φ : Fin D.d → ℝ => l s (fun k => Circle.exp (φ k)) k :=
    ContDiff.sum fun q _ => (hβs q).mul contDiff_const
  have hlw (s) {q} (hq : q ∈ I) (k) : l s (σ q) k = Real.log ‖w s q k‖ := by
    simp only [hl]
    rw [Finset.sum_eq_single q, hβ1 q (mem_image_of_mem σ hq), one_mul]
    · intro q' hq' hne'
      rw [hβ0 q' _ (mem_image_of_mem σ hq), zero_mul]
      intro h1
      exact hne' ((hσ (hfin.mem_toFinset.1 hq').1).symm.trans (h1 ▸ hσ hq.1))
    · exact fun h1 => absurd (hfin.mem_toFinset.2 hq) h1
  have hσc : ContinuousOn σ (torus (range ∘ D.lower)) :=
    (isClosedEmbedding_torusParam D.isCurveFamily_lower).isInducing.continuousOn_iff.2
      (continuousOn_id.congr fun q hq => hσ hq)
  have hlc (k) : ContinuousOn (fun p : ℝ × SymmetricProductSpace D.Surface D.d => l p.1 (σ p.2) k)
      (univ ×ˢ torus (range ∘ D.lower)) := by
    refine continuousOn_finsetSum _ fun q hq => ((hβc q).comp_continuousOn
      (hσc.comp continuousOn_snd fun p hp => hp.2)).mul (Continuous.continuousOn ?_)
    have hq' := hfin.mem_toFinset.1 hq
    exact ((hwc hq' k).norm.log fun s => norm_ne_zero_iff.2 fun h0 =>
      him s hq' k (by simp [h0])).comp continuous_fst
  obtain ⟨M, hMs, hMd, hM0, hM⟩ := FloerTheory.RectangleSigns.exists_matrixHomotopy_family
    (ι := Unit) D.isCurveFamily_upper (I := fun _ => I) (fun _ => hfin)
    (fun _ => inter_subset_right) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ q _ => (Matrix.diagonal (ε q)).submatrix (π q) id) fun _ q _ => hεπ q
  have hM0' (σ₁ σ₂) : M 0 σ₁ = M 0 σ₂ := by rw [hM0, hM0]
  obtain ⟨F, hF, hFα, hFβ, h1, h2, h3⟩ := exists_framedTori_of_ratios D.isCurveFamily_lower
    D.isCurveFamily_upper (hcs fun k => (D.lower_isSmoothEmbedding k).contMDiff)
    (hcs fun k => (D.upper_isSmoothEmbedding k).contMDiff) (hls t₀) hMs hMd hM0' (π := π) hε
    (w := w t₀) fun q hq => ⟨hπ q hq, hwD hq, him t₀ hq, hlw t₀ hq, hM () q hq⟩
  have hF' (s) := exists_framedTori_of_ratios (ha s) (hb s)
    (fun k => (h s).contMDiff.comp (hcs (fun k => (D.lower_isSmoothEmbedding k).contMDiff) k))
    (fun k => (h s).contMDiff.comp (hcs (fun k => (D.upper_isSmoothEmbedding k).contMDiff) k))
    (hls s) hMs hMd hM0' (π := fun x => π ((symmetricHomeomorph (h s)).symm x))
    (ε := fun x => ε ((symmetricHomeomorph (h s)).symm x)) (fun x => hε _)
    (w := fun x => w s ((symmetricHomeomorph (h s)).symm x)) fun x hx => by
      have hl' := D.mapsTo_push_symm (h s) D.lower hx.1
      have hu' := D.mapsTo_push_symm (h s) D.upper hx.2
      obtain ⟨q, rfl⟩ := (symmetricHomeomorph (h s)).surjective x
      rw [Homeomorph.symm_apply_apply] at hl' hu' ⊢
      rw [torusParam_image D.isCurveFamily_lower (ha s) hl',
        torusParam_image D.isCurveFamily_upper (hb s) hu']
      exact ⟨hπs s ⟨hl', hu'⟩, hwv s q, him s ⟨hl', hu'⟩, hlw s ⟨hl', hu'⟩, hM () q ⟨hl', hu'⟩⟩
  refine ⟨F, fun s q k => Complex.arg (ε q k * w s q k),
    fun s q k => Real.exp (l t₀ (σ q) k - l s (σ q) k), hF, hFα, hFβ, fun q hq => ⟨?_, ?_⟩, ?_,
    fun q _ => ?_, fun s => ?_⟩
  · refine continuous_pi fun k => continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (.inr ?_)).comp (continuous_const.mul (hwc hq k)).continuousAt
    rcases hε q k with h | h <;> simp [h, him s hq k]
  · rw [h1]
  · exact continuousOn_pi.2 fun k => Real.continuous_exp.comp_continuousOn
      (((hlc k).comp (continuous_const.prodMk continuous_snd).continuousOn
        fun p hp => ⟨mem_univ _, hp.2⟩).sub (hlc k))
  · funext k
    simp
  · obtain ⟨F', hF', hα, hβ, h1', h2', h3'⟩ := hF' s
    refine ⟨F', hF', hα, hβ, fun q hq => ?_, fun q hq v => ?_, fun q hq v => ?_⟩
    · simp only [h1', hΦ s q (.inl hq.1), Homeomorph.symm_apply_apply]
    · rw [h2', hΦ s q (.inl hq), h2]
      beta_reduce
      rw [torusParam_image D.isCurveFamily_lower (ha s) hq, torusFrame_apply, mulVec_ofReal,
        torusFrame_apply, mulVec_ofReal, hdl s hq]
      congr 1
      funext k
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    · rw [h3', hΦ s q (.inr hq), h3]
      beta_reduce
      rw [torusParam_image D.isCurveFamily_upper (hb s) hq, torusFrame_apply, mulVec_ofReal,
        torusFrame_apply, mulVec_ofReal, hdu s hq]

end FarFloer.Signs

end
