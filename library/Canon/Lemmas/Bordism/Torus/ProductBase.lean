import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.Lemmas.Bordism.Higher.ClosedFibreBetween
import Canon.Lemmas.Bordism.Torus.ProductClosed
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Products of circles are tori as closed 1-morphisms

A product of circles times a line, with cuts that leave all of it between the two intervals, is
the torus as a closed 1-morphism.  A theory with invertible values at the tori therefore has
invertible values at these cells, whatever the structure.

## Main definitions

* `HigherBord.Torus.torusPoint`: the torus `ℝᵏ / ℤᵏ` as a product of unit circles in planes.

## Main results

* `HigherBord.Torus.isClosedOneMorphism_cell_circles`: the cell of a product of circles is the
  torus as a closed 1-morphism.
* `HigherBord.Torus.closedInvertible_of_forall_eq_one`: the base of the induction over products
  of spheres.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped Manifold ContDiff Real

namespace HigherBord.Torus

open Manifold (FlatTorus)

variable {κ : Type} {k : ℕ} (e : κ ≃ Fin k)

/-- The points of the circles in their planes under a point of the torus. -/
def torusPoint (q : FlatTorus k) (i : κ) : Fin 2 → ℝ :=
  ![(FlatTorus.piCircle q (e i) : ℂ).re, (FlatTorus.piCircle q (e i) : ℂ).im]

/-- The points in the planes under the class of a point of `ℝᵏ`. -/
theorem torusPoint_proj (x : EuclideanSpace ℝ (Fin k)) :
    torusPoint e (FlatTorus.proj x) =
      fun i => ![Real.cos (2 * π * x (e i)), Real.sin (2 * π * x (e i))] := by
  funext i
  rw [torusPoint, FlatTorus.piCircle_proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The points lie on the product of the circles. -/
theorem torusPoint_mem [Fintype κ] (q : FlatTorus k) :
    torusPoint e q ∈ sphereProd (fun _ : κ => 1) := fun i => by
  have h := Circle.normSq_coe (FlatTorus.piCircle q (e i))
  rw [Complex.normSq_apply] at h
  rw [Fin.sum_univ_two]
  simpa [torusPoint, sq] using h

/-- Different points of the torus give different points. -/
theorem injective_torusPoint : Function.Injective (torusPoint e) := fun q q' h =>
  FlatTorus.piCircle.injective <| funext fun i => by
    have h' := congrFun h (e.symm i)
    simp only [torusPoint, Equiv.apply_symm_apply] at h'
    exact Circle.ext (Complex.ext (congrFun h' 0) (congrFun h' 1))

/-- Every point of the product of the circles occurs. -/
theorem exists_torusPoint_eq [Fintype κ] {x : κ → Fin 2 → ℝ}
    (hx : x ∈ sphereProd (fun _ : κ => 1)) : ∃ q, torusPoint e q = x := by
  have hz : ∀ j : Fin k,
      (⟨x (e.symm j) 0, x (e.symm j) 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun j => by
    refine mem_sphere_zero_iff_norm.2 ?_
    have h : ∑ l : Fin 2, x (e.symm j) l ^ 2 = 1 := hx (e.symm j)
    rw [Fin.sum_univ_two] at h
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  let z : Fin k → Circle := fun j => ⟨_, hz j⟩
  refine ⟨FlatTorus.piCircle.symm z, funext fun i => ?_⟩
  rw [torusPoint, Diffeomorph.apply_symm_apply]
  funext l
  fin_cases l
  exacts [congrArg (x · 0) (e.symm_apply_apply i), congrArg (x · 1) (e.symm_apply_apply i)]

variable [Fintype κ]

/-- The points are smooth in the coordinates of `ℝᵏ`. -/
theorem contDiff_torusPoint_proj :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin k) => torusPoint e (FlatTorus.proj x) := by
  simp only [torusPoint_proj]
  refine contDiff_pi.2 fun i => contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  exacts [Real.contDiff_cos.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (e i)).contDiff),
    Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (e i)).contDiff)]

/-- The derivative of the points is injective. -/
theorem injective_fderiv_torusPoint_proj (x : EuclideanSpace ℝ (Fin k)) :
    Function.Injective (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin k) =>
      torusPoint e (FlatTorus.proj x)) x) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => PiLp.ext fun j => ?_
  obtain ⟨i, rfl⟩ := e.surjective j
  have hG := ((contDiff_torusPoint_proj e).differentiable (by simp) x).hasFDerivAt
  have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => 2 * π * y (e i))
      ((2 * π) • EuclideanSpace.proj (𝕜 := ℝ) (e i)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (e i)).hasFDerivAt.const_mul (2 * π)
  have hp := fun (l : Fin 2) => hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hG i) l
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => Real.cos (2 * π * y (e i))) _ x :=
    (hp 0).congr_of_eventuallyEq
      (.of_forall fun y => (congrFun (congrFun (torusPoint_proj e y) i) 0).symm)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => Real.sin (2 * π * y (e i))) _ x :=
    (hp 1).congr_of_eventuallyEq
      (.of_forall fun y => (congrFun (congrFun (torusPoint_proj e y) i) 1).symm)
  have e0 := DFunLike.congr_fun (h0.unique hl.cos) u
  have e1 := DFunLike.congr_fun (h1.unique hl.sin) u
  simp [hu] at e0 e1
  rcases e0 with h | h
  · rcases e1 with h' | h'
    · have := Real.sin_sq_add_cos_sq (2 * π * x (e i))
      rw [h, h'] at this
      norm_num at this
    · exact h'
  · exact h

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The torus `ℝᵏ / ℤᵏ` as a closed manifold. -/
def flatTorusManifold (k : ℕ) : Unoriented.BordismB.ClosedManifold k where
  carrier := FlatTorus k

include e in
/-- **A product of circles is the torus as a closed 1-morphism.** -/
theorem isClosedOneMorphism_cell_circles
    (N : StructuredSubset F E (1 + k) (LineSpace fun _ : κ => 1))
    (hN : N.carrier = sphereProd (fun _ : κ => 1) ×ˢ univ)
    (s : (LineSpace fun _ : κ => 1) → ℝ) (hs : ContDiff ℝ ∞ s) (I : Cuts 1 0)
    (hI : Between s I) :
    PBordStrGamma.IsClosedOneMorphism
      (N.cell (lineFun s) (contDiff_lineFun hs) I (hI.fits N hN hs)) (flatTorusManifold k) := by
  set p := N.cell (lineFun s) (contDiff_lineFun hs) I (hI.fits N hN hs)
  let c : ℝ := (I.left 1 0 + I.right 1 0) / 2
  let Φ : (κ → Fin 2 → ℝ) →
      (Fin (Module.finrank ℝ (LineSpace fun _ : κ => 1)) → ℝ) × (Fin (1 + 1) → ℝ) := fun x =>
    (StructuredSubset.coords (LineSpace fun _ : κ => 1) (x, c), lineFun s (x, c))
  have hΦ : ContDiff ℝ ∞ Φ :=
    ((StructuredSubset.coords _).contDiff.comp (contDiff_id.prodMk contDiff_const)).prodMk
      ((contDiff_lineFun hs).comp (contDiff_id.prodMk contDiff_const))
  have hΦi : ∀ x, Function.Injective (fderiv ℝ Φ x) := fun x => by
    have hx : HasFDerivAt (fun y : κ → Fin 2 → ℝ => ((y, c) : LineSpace fun _ : κ => 1))
        (ContinuousLinearMap.inl ℝ _ ℝ) x := hasFDerivAt_prodMk_left x c
    have h : HasFDerivAt Φ ((((StructuredSubset.coords (LineSpace fun _ : κ => 1)) :
        (LineSpace fun _ : κ => 1) →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ _ ℝ)).prod
          ((fderiv ℝ (lineFun s) (x, c)).comp (ContinuousLinearMap.inl ℝ _ ℝ))) x :=
      ((StructuredSubset.coords _).hasFDerivAt.comp x hx).prodMk
        (HasFDerivAt.comp (g := lineFun s) x
          (((contDiff_lineFun hs).differentiable (by simp)) (x, c)).hasFDerivAt hx)
    rw [h.fderiv]
    intro u w huw
    exact congrArg Prod.fst
      ((StructuredSubset.coords (LineSpace fun _ : κ => 1)).injective (congrArg Prod.fst huw))
  let j' : FlatTorus k → _ := fun q => Φ (torusPoint e q)
  have hj' : ContMDiff (𝓡 k) 𝓘(ℝ,
      (Fin (Module.finrank ℝ (LineSpace fun _ : κ => 1)) → ℝ) × (Fin (1 + 1) → ℝ)) ∞ j' :=
    FlatTorus.contMDiff_of_comp_proj (hΦ.comp (contDiff_torusPoint_proj e)).contMDiff
  let j : FlatTorus k → TotalInf (1 + 1) 0 := fun q =>
    Total.toInf ((j' q).1, (j' q).2, ExtSimplex.vertex 0)
  have hj : PBordGamma.IsEmbeddedClosedManifold
      ((((PBordStrGamma.forget (F := F) (E := E) (1 + k) (1 + 1)).app (1 : ℕ)).app _).app
        (op ⦋0⦌) p) (flatTorusManifold k) j := by
    refine ⟨_, j', hj', fun q q' h => injective_torusPoint e ?_, fun q => ?_, fun q => rfl, ?_⟩
    · exact congrArg Prod.fst ((StructuredSubset.coords
        (LineSpace fun _ : κ => 1)).injective (congrArg Prod.fst h))
    · obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective (d := k) q
      have h := mfderiv_comp x (hj'.mdifferentiableAt (by simp) (x := FlatTorus.proj x))
        ((FlatTorus.contMDiff_proj (d := k) 1 x).mdifferentiableAt one_ne_zero)
      rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv,
        show j' ∘ FlatTorus.proj = Φ ∘ fun x => torusPoint e (FlatTorus.proj x) from rfl,
        fderiv_comp x (hΦ.differentiable (by simp) _)
          ((contDiff_torusPoint_proj e).differentiable (by simp) x)] at h
      intro u w huw
      refine injective_fderiv_torusPoint_proj e x (hΦi (torusPoint e (FlatTorus.proj x)) ?_)
      exact ((DFunLike.congr_fun h u).trans huw).trans (DFunLike.congr_fun h w).symm
    · ext y
      change _ ↔ y ∈ GraphInf.support F E (p.1.2 0) ∧ y.2.1 1 = c
      constructor
      · rintro ⟨(q : FlatTorus k), rfl⟩
        have hv : ((torusPoint e q, c) : LineSpace fun _ : κ => 1) ∈ N.carrier :=
          hN ▸ ⟨torusPoint_mem e q, mem_univ c⟩
        have hbox : I.InBox (lineFun s (torusPoint e q, c)) := by
          refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
          · obtain ⟨h0, h1⟩ := hI (torusPoint e q, c) ⟨torusPoint_mem e q, mem_univ c⟩
            exact ⟨((I 0).lt 0 _).trans h0, h1.trans ((I 0).lt _ _)⟩
          · have := (I 1).lt 0 (ExtSimplex.vertex 0)
            change I.left 1 0 < c ∧ c < I.right 1 0
            change I.left 1 0 < I.right 1 0 at this
            constructor <;> simp only [c] <;> linarith
        exact ⟨⟨_, ⟨⟨_, hv⟩, ExtSimplex.vertex 0, 0, (I.mem_boxFamily_iff _ _).2 hbox, rfl⟩, rfl⟩,
          rfl⟩
      · rintro ⟨⟨z, ⟨⟨v, hv⟩, t, u, hbox, rfl⟩, rfl⟩, hc⟩
        have hv' : v ∈ sphereProd (fun _ : κ => 1) ×ˢ (univ : Set ℝ) := hN ▸ hv
        obtain ⟨q, hq⟩ := exists_torusPoint_eq e hv'.1
        have hvq : ((torusPoint e q, c) : LineSpace fun _ : κ => 1) = v :=
          Prod.ext hq hc.symm
        refine ⟨q, ?_⟩
        rw [ExtSimplex.eq_vertex_zero t]
        change Total.toInf ((StructuredSubset.coords _ (torusPoint e q, c)),
          lineFun s (torusPoint e q, c), ExtSimplex.vertex 0) = _
        rw [hvq]
        rfl
  exact ⟨⟨j, hj⟩, fun y hy => between_of_isEmbeddedClosedManifold p hj y hy⟩

/-- **Products of circles**: with invertible values at the tori, they have invertible values as
closed 1-morphisms with every structure. -/
theorem closedInvertible_of_forall_eq_one {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj}
    (hZ : PBordStrGamma.HasInvertibleTorusValues Z) (b : κ → ℕ) (hb : ∀ i, b i = 1)
    (hn : 1 + k = ∑ i, b i + 1) : ClosedInvertible Z b := by
  obtain rfl : b = fun _ => 1 := funext hb
  have hk : Fintype.card κ = k := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hn
    omega
  intro N hN s hs I hI
  exact hZ _ (flatTorusManifold k) ⟨FlatTorus.piCircle⟩
    (isClosedOneMorphism_cell_circles (Fintype.equivFinOfCardEq hk) N hN s hs I hI)

end HigherBord.Torus
