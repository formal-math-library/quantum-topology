/-
Links of a thickened Heegaard surface given by bands, as links of the thickening.
-/
import Canon.Bridge.Proofs.Export.TQFT.CurveVectors
import Canon.Export.TQFT.CollarFlatness

/-!
# Band families of a thickened Heegaard surface as links of the thickening

The cores of a family of bands of `F × ℝ`, framed along the bands and carried to the thickening
`F × (0, 1)`, form a link whose class is that of the bands.  Its winding signs, read through the
collar of a splitting, are the signs of the pushed cores.

## Main results

* `Export.exists_thickeningClass_of_bands`
* `Export.linkCollarSign_eq_windingSign`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Skein Skein.OtherBridge

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- A family of bands of `F × ℝ` is the class of a link of the thickening whose curves are the
cores of the bands carried over by the change of height. -/
theorem exists_thickeningClass_of_bands {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b)
    (U : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hU : (U : Set (F × ℝ)) = Skein.bandSet b) :
    ∃ L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      thickeningClass L =
          Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U ∧
      ∃ η : Fin L.numComponents ≃ Fin n, ∀ i t, L.curve i t = toThickening (b (η i) (t, 0)) := by
  obtain ⟨hband, hgerm⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
  set K : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ) := ⟨n, _, hband⟩
  have himm : ∀ p : F × ℝ, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (toThickening : F × ℝ → F × Canon.openUnitInterval) p) :=
    fun p => injective_mfderiv_of_leftInverse (g := fromThickening)
      (contMDiff_toThickening.mdifferentiableAt (x := p) (by simp))
      (contMDiff_fromThickening.mdifferentiableAt (by simp)) fromThickening_toThickening
  refine ⟨K.map contMDiff_toThickening toThickening_injective himm, ?_, Equiv.refl _,
    fun i t => rfl⟩
  have hg := (hgerm.map contMDiff_toThickening toThickening_injective himm).map
    contMDiff_fromThickening fromThickening_injective (injective_mfderiv_fromThickening (I := 𝓡 2))
  rw [thickeningClass, linkClass_eq_germClass hg]
  have he : (fun i => fromThickening ∘ toThickening ∘ b i) = b :=
    funext fun i => funext fun p => fromThickening_toThickening _
  exact (congrArg germClass he).trans (germClass_eq_of_isBandFamily hb U hU)

variable {g : ℕ} {oF : Manifold.Orientation (𝓡 2) F} (s : WRT.HeegaardSplitting oF g)

omit [T2Space F] in
/-- The sign of a family of bands at a map to the circle is the winding sign, in the collar of the
standard handlebody, of a link of the thickening over its cores. -/
theorem linkCollarSign_eq_windingSign (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]} (hcc : Continuous c)
    (hec : ∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))))
    {U : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} (hU : IsBandParametrisation U b)
    {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (η : Fin L.numComponents ≃ Fin n) (hη : ∀ i t, L.curve i t = toThickening (b (η i) (t, 0)))
    (f : C(s.lower, Circle)) :
    linkCollarSign s hU f = L.windingSign fun p => f (e (c p)) := by
  have hb := hU.1
  have hz : ∀ d : Fin n → ℤ, (-1 : ℤˣ) ^ (∑ i, d i) = ∏ i, (-1 : ℤˣ) ^ d i := fun d =>
    by induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons i t hi h => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, h]
  rw [linkCollarSign, hz, Canon.FramedLink.windingSign]
  refine (Fintype.prod_equiv η _ _ fun i => ?_).symm
  refine Eq.trans ?_ (loopSign_eq_degree (f.comp (collarCoreLoop s hb (η i))))
  -- the height at which the collar of the splitting puts a point of the line
  let T : ℝ → openUnitInterval := fun h =>
    ⟨1 - 1 / (2 * (1 + Real.exp h)), by
      have h1 := Real.exp_pos h
      have h2 : (0 : ℝ) < 1 / (2 * (1 + Real.exp h)) := by positivity
      have h3 : 1 / (2 * (1 + Real.exp h)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact ⟨by show (0 : ℝ) < _; linarith, by show _ < (1 : ℝ); linarith⟩⟩
  have hT : Continuous T := by
    refine Continuous.subtype_mk (continuous_const.sub (continuous_const.div
      (continuous_const.mul (continuous_const.add Real.continuous_exp)) fun h => ?_)) _
    exact (mul_pos two_pos (add_pos one_pos (Real.exp_pos h))).ne'
  have hhalf : ∀ h, 1 / 2 < (T h : ℝ) := fun h => by
    show 1 / 2 < 1 - 1 / (2 * (1 + Real.exp h))
    have : 1 / (2 * (1 + Real.exp h)) < 1 / 2 :=
      one_div_lt_one_div_of_lt two_pos (by linarith [Real.exp_pos h])
    linarith
  let h : ℝ → ℝ := fun t => (b (η i) (t, 0)).2
  have hh : Continuous h :=
    continuous_snd.comp ((hb.1 _).continuous.comp (Continuous.prodMk_left 0))
  have hmem : ∀ (a : Icc (0 : ℝ) 1) (t : ℝ),
      (1 - (a : ℝ)) * (unitHeight (h t) : ℝ) + (a : ℝ) * (T (h t) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    fun a t => (convex_Ioo (0 : ℝ) 1) (unitHeight (h t)).2 (T (h t)).2
      (by linarith [a.2.2]) a.2.1 (by ring)
  let u : ℝ × ℝ → openUnitInterval := fun p => ⟨_, hmem (projIcc 0 1 zero_le_one p.1) p.2⟩
  have hu : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    have h2 : Continuous fun p : ℝ × ℝ => ((unitHeight (h p.2) : openUnitInterval) : ℝ) :=
      continuous_subtype_val.comp (contMDiff_unitHeight.continuous.comp (hh.comp continuous_snd))
    have h3 : Continuous fun p : ℝ × ℝ => ((T (h p.2) : openUnitInterval) : ℝ) :=
      continuous_subtype_val.comp (hT.comp (hh.comp continuous_snd))
    exact ((continuous_const.sub h1).mul h2).add (h1.mul h3)
  let G : ℝ × ℝ → Circle := fun p => f (e (c ((b (η i) (p.2, 0)).1, u p)))
  have hG : Continuous G := f.continuous.comp (e.continuous.comp (hcc.comp
    ((continuous_fst.comp ((hb.1 _).continuous.comp
      (continuous_snd.prodMk continuous_const))).prodMk hu)))
  have hGp : ∀ a, Periodic (fun t => G (a, t)) 1 := fun a t => by
    simp only [G, u, h, hb.2.1]
  refine Eq.trans ?_ ((Canon.loopSign_eq_of_homotopy hG hGp 0 1).trans ?_)
  · refine congrArg Canon.loopSign (funext fun t => ?_)
    show f (e (c (L.curve i t))) = G (0, t)
    refine congrArg (fun q => f (e (c q))) ((hη i t).trans (Prod.ext rfl (Subtype.ext ?_)))
    simp [u, h, toThickening]
  · refine congrArg Canon.loopSign (funext fun t => ?_)
    show G (1, t) = f (collarCoreLoop s hb (η i) (Circle.exp (2 * Real.pi * t)))
    refine congrArg f (Subtype.ext ?_)
    rw [show u (1, t) = T (h t) from Subtype.ext (by simp [u]), hec _ _ (hhalf _)]
    refine Eq.trans ?_ (congrArg Subtype.val (Knot.curveLoop_exp _ _ _ _)).symm
    show s.bicollar (_, -2 * (1 - (1 - 1 / (2 * (1 + Real.exp (h t)))))) =
      (s.collar (b (η i) (2 * Real.pi * t / (2 * Real.pi), 0)) : SphereThree)
    rw [mul_div_cancel_left₀ t Real.two_pi_pos.ne']
    refine congrArg (fun z => s.bicollar ((b (η i) (t, 0)).1, z)) ?_
    have : 1 + Real.exp (h t) ≠ 0 := by positivity
    show -2 * (1 - (1 - 1 / (2 * (1 + Real.exp (h t))))) = -1 / (1 + Real.exp (h t))
    field_simp
    ring

end Export

end
