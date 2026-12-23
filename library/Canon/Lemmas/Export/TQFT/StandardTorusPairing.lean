/-
The symmetric pairing on the state space of the standard handlebody of genus one.
-/
import Canon.Lemmas.Export.TQFT.StandardTorusLongitude
import Canon.Lemmas.WRT.CliffordSwap
import Canon.Lemmas.WRT.CliffordVectors

/-!
# The Hopf pairing of the standard handlebody of genus one

A second copy of the handlebody of genus one lies outside the first, through its hole.  Pairing the
links of the handlebody with those of the second copy gives a bilinear form on the state space.  It
is not degenerate, and on the Chebyshev polynomials of the longitude it has the matrix
`(-1)^(i+j) [(i+1)(j+1)]`.

## Main results

* `Export.StandardTorus.exists_hopfPairing`: the second copy, the form and its matrix.
-/

open Set Metric Polynomial Skein
open Function hiding swap
open scoped Manifold ContDiff

noncomputable section

namespace Export.StandardTorus

open WRT WRT.Clifford

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {e : ℝ} (he : e ^ 2 = 1)

/-- The second copy of the handlebody: the shrunk handlebody with the two solid tori exchanged. -/
def secondCopy (e : ℝ) (p : standardHandlebodies [1]) : EuclideanSpace ℝ (Fin 3) :=
  toSpace e (swap (toSphere e (shrinkHandlebody 1 p)) : EuclideanSpace ℝ (Fin 4))

include he

/-- The points of the sphere over the second copy are off the half plane that is left out. -/
theorem lt_root_swap (p : standardHandlebodies [1]) :
    (swap (toSphere e (shrinkHandlebody 1 p)) : EuclideanSpace ℝ (Fin 4)) 3 <
      root (swap (toSphere e (shrinkHandlebody 1 p)) : EuclideanSpace ℝ (Fin 4)) :=
  lt_root (normSq₂_toSphere_shrinkHandlebody he p).1

/-- The second copy in the sphere. -/
theorem toSphere_secondCopy (p : standardHandlebodies [1]) :
    toSphere e (secondCopy e p) = swap (toSphere e (shrinkHandlebody 1 p)) :=
  toSphere_toSpace he (lt_root_swap he p)

/-- The second copy is outside the handlebody. -/
theorem disjoint_range_secondCopy :
    Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3)))
      (range (secondCopy e)) := by
  rw [Set.disjoint_right]
  rintro _ ⟨p, rfl⟩ hq
  have h := normSq₂_toSphere_lt he hq
  rw [toSphere_secondCopy he] at h
  exact h.not_ge (normSq₂_toSphere_shrinkHandlebody he p).2

/-- The second copy is embedded. -/
theorem injective_secondCopy : Injective (secondCopy e) := fun p q h =>
  injective_shrinkHandlebody 1 (Subtype.ext (injective_toSphere he
    (LeftInverse.injective swap_swap (by
      rw [← toSphere_secondCopy he, h, toSphere_secondCopy he]))))

/-- The shrunk handlebody in the sphere moves smoothly to the second solid torus. -/
theorem contMDiff_swap_toSphere : ContMDiff (𝓡 3) (𝓡 3) ∞
    fun p : standardHandlebodies [1] => swap (toSphere e (shrinkHandlebody 1 p)) :=
  contMDiff_swap.comp ((contMDiff_toSphere he).comp (contMDiff_subtype_val.comp
    (contMDiff_shrinkHandlebody_apply 1)))

/-- The map of the second copy is smooth. -/
theorem contMDiff_secondCopy : ContMDiff (𝓡 3) (𝓡 3) ∞ (secondCopy e) := fun p =>
  ContMDiffAt.comp p (g := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toSpace e y)
    ((contDiffAt_toSpace e (lt_root_swap he p)).contMDiffAt.comp _ (contMDiff_coe_sphere _))
    (contMDiff_swap_toSphere he).contMDiffAt

variable {s : HeegaardSplitting Surface.torusOrientation 1} (hl : s.lower = lower)
  (hb : s.bicollar = bicollar)
  (ho : (Manifold.Orientation.euclidean 3).Preserves s.orientation (toSphere e))

include hb ho

/-- The map of the second copy preserves orientation. -/
theorem preserves_secondCopy : (standardHandlebodiesOrientation [1]).Preserves
    (Manifold.Orientation.euclidean 3) (secondCopy e) := fun p => by
  have hv := (contMDiff_toSphere he).comp (contMDiff_subtype_val (n := ∞)
    (U := standardHandlebodies [1]))
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSphere e) (ho _) ?_
    ((contMDiff_toSphere he).mdifferentiable (by simp) _)
    ((contMDiff_secondCopy he).mdifferentiable (by simp) _)
  rw [show toSphere e ∘ secondCopy e = swap ∘ (toSphere e ∘ Subtype.val) ∘ shrinkHandlebody 1 from
    funext (toSphere_secondCopy he)]
  exact (preserves_swap (hb ▸ s.preserves) _).comp ((preserves_toSphere_val he ho _).comp
    (preserves_shrinkHandlebody 1 p) (hv.mdifferentiable (by simp) _)
      ((contMDiff_shrinkHandlebody_apply 1).mdifferentiable (by simp) _))
    (contMDiff_swap.mdifferentiable (by simp) _)
    ((hv.comp (contMDiff_shrinkHandlebody_apply 1)).mdifferentiable (by simp) _)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The form of the splitting on two links of the handlebody is the class of the first with the
second in the second copy. -/
theorem spaceForm_symm_ofLink (L L' : FramedLink (𝓡 3) (standardHandlebodies [1])) :
    spaceForm hl hb R A ((stateSpaceEquiv he hl hb ho R A).symm (StandardStateSpace.ofLink R A L))
        ((stateSpaceEquiv he hl hb ho R A).symm (StandardStateSpace.ofLink R A L')) =
      SkeinModule.map (Manifold.Orientation.euclidean 3) s.orientation R A (toSphere e)
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
          ((L.map Subtype.val).union (L'.map (secondCopy e)))) := by
  have hΘ : ∀ K : FramedLink (𝓡 3) (standardHandlebodies [1]),
      (stateSpaceEquiv he hl hb ho R A).symm (StandardStateSpace.ofLink R A K) =
        BHMVSpace.mk s R A (SkeinModule.map (standardHandlebodiesOrientation [1])
          s.lowerOrientation R A (coreMap he hl)
            (SkeinModule.mk (standardHandlebodiesOrientation [1]) R A K)) := fun K =>
    (LinearEquiv.symm_apply_eq _).2 (congrArg (Submodule.mkQ _)
      (map_toHandlebody_map_coreMap he hl ho R A
        (SkeinModule.mk (standardHandlebodiesOrientation [1]) R A K))).symm
  have hκ := fun K => SkeinModule.map_mk (R := R) (A := A) (contMDiff_coreMap he hl)
    (injective_coreMap he hl) (preserves_coreMap he hl ho) K
  have hV := FramedLink.coe_map (contMDiff_secondCopy he) (injective_secondCopy he)
    (preserves_secondCopy he hb ho) L'
  have hd : Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3)))
      ((L'.map (secondCopy e) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hV]
    exact (disjoint_range_secondCopy he).mono_right (image_subset_range _ _)
  have hW : Subtype.val '' (((L'.map (coreMap he hl) : FramedLink (𝓡 3) s.lower).map
      (swapDiffeomorph hl hb) : FramedLink (𝓡 3) s.upper) : Set s.upper) =
        toSphere e '' ((L'.map (secondCopy e) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [image_val_map_swapDiffeomorph, hV, FramedLink.coe_map (contMDiff_coreMap he hl)
      (injective_coreMap he hl) (preserves_coreMap he hl ho), image_image, image_image, image_image]
    exact image_congr fun p _ => (toSphere_secondCopy he p).symm
  have hu : StandardStateSpace.linkWith [1] (L'.map (secondCopy e)) hd L =
      (L.map Subtype.val).union (L'.map (secondCopy e)) :=
    FramedLink.ext (FramedLink.coe_map_union contMDiff_subtype_val Subtype.val_injective
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) L
        (by rwa [Subtype.range_coe])).symm
  have h := map_pairing he hl ho R A hd hW (SkeinModule.map (standardHandlebodiesOrientation [1])
    s.lowerOrientation R A (coreMap he hl)
      (SkeinModule.mk (standardHandlebodiesOrientation [1]) R A L))
  rw [map_toHandlebody_map_coreMap he hl ho, StandardStateSpace.pairing_mk, hu] at h
  rw [hΘ, hΘ, h, ← swapForm_mk, hκ L']
  rfl

/-- The coloured cores become the polynomials of the operator that puts a longitude on top. -/
theorem stateSpaceEquiv_colour {k : Fin [1].length} {j : Fin ([1].get k)}
    {T : Module.End R (StandardStateSpace [1] R A)}
    (hT : ∀ L W : FramedLink (𝓡 3) (standardHandlebodies [1]), IsLongitudeAddition k j L W →
      T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W) (n : ℤ) :
    stateSpaceEquiv he hl hb ho R A (CliffordTorus.colour s A n) =
      aeval T (Chebyshev.S R n) (StandardStateSpace.ofLink R A ∅) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  have h0 := stateSpaceEquiv_ofLink he hl hb ho R A ∅
  rw [FramedLink.map_empty] at h0
  have hc : T ∘ₗ (stateSpaceEquiv he hl hb ho R A).toLinearMap =
      (stateSpaceEquiv he hl hb ho R A).toLinearMap ∘ₗ
        ρ (curveClass Surface.torusOrientation R A (torusCurve 1 0)) :=
    LinearMap.ext fun v => by
      rw [hρ]
      exact (stateSpaceEquiv_longitude he hl hb ho R A hT v).symm
  rw [CliffordTorus.colour, ← hρ, ← aeval_algHom_apply, ← h0]
  generalize Chebyshev.S R n = P
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial m a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (a • ·) (LinearMap.congr_fun
      (Module.End.commute_pow_left_of_commute hc m) _).symm

omit he hb ho in
/-- A second copy of the handlebody of genus one outside it gives a bilinear form on its state
space: the bracket of a link of the handlebody with one of the second copy.  The form is not
degenerate.  On the polynomials `S_m`, `S_n` of the operator that puts a longitude on top it is
`(-1)^(m+n) [(m+1)(n+1)]`, the bracket of the Hopf link with these colours. -/
theorem exists_hopfPairing :
    ∃ (θ : standardHandlebodies [1] → EuclideanSpace ℝ (Fin 3))
      (B : StandardStateSpace [1] R A →ₗ[R] StandardStateSpace [1] R A →ₗ[R] R),
      (ContMDiff (𝓡 3) (𝓡 3) ∞ θ ∧ Injective θ ∧
        (standardHandlebodiesOrientation [1]).Preserves (Manifold.Orientation.euclidean 3) θ ∧
          Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3))) (range θ)) ∧
      (∀ L L' : FramedLink (𝓡 3) (standardHandlebodies [1]),
        B (StandardStateSpace.ofLink R A L) (StandardStateSpace.ofLink R A L') •
            SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ =
          SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
            ((L.map Subtype.val).union (L'.map θ))) ∧
      LinearMap.ker B = ⊥ ∧
      ∀ (k : Fin [1].length) (j : Fin ([1].get k)) (T : Module.End R (StandardStateSpace [1] R A)),
        (∀ L W : FramedLink (𝓡 3) (standardHandlebodies [1]), IsLongitudeAddition k j L W →
          T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W) →
        ∀ m n : ℕ, ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
          B (aeval T (Chebyshev.S R m) (StandardStateSpace.ofLink R A ∅))
            (aeval T (Chebyshev.S R n) (StandardStateSpace.ofLink R A ∅)) =
              (-1) ^ (m + n) * ((A : R) ^ (2 * ((m + 1) * (n + 1))) -
                ((A⁻¹ : Rˣ) : R) ^ (2 * ((m + 1) * (n + 1)))) := by
  obtain ⟨s, hl, -, hb⟩ := exists_heegaardSplitting
  obtain ⟨e, he, ho⟩ := exists_preserves_toSphere s.orientation
  obtain ⟨f, -, -, hf, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  set Θ := stateSpaceEquiv he hl hb ho R A
  have hx : ∀ x, f x • SkeinModule.mk s.orientation R A ∅ = x := fun x => f.injective (by
    rw [map_smul, hf, smul_eq_mul, mul_one])
  refine ⟨secondCopy e, ((spaceForm hl hb R A).compl₁₂ Θ.symm.toLinearMap
    Θ.symm.toLinearMap).compr₂ f.toLinearMap, ⟨contMDiff_secondCopy he, injective_secondCopy he,
      preserves_secondCopy he hb ho, disjoint_range_secondCopy he⟩, fun L L' => ?_, ?_,
    fun k j T hT m n => ?_⟩
  · refine injective_map_toSphere he ho R A ?_
    rw [← spaceForm_symm_ofLink he hl hb ho, map_smul, SkeinModule.map_mk (contMDiff_toSphere he)
      (injective_toSphere he) ho, FramedLink.map_empty]
    exact hx _
  · refine (Submodule.eq_bot_iff _).2 fun v hv => Θ.symm.map_eq_zero_iff.1 ?_
    rw [← Submodule.mem_bot R, ← ker_spaceForm hl hb]
    refine LinearMap.mem_ker.2 (LinearMap.ext fun w => f.map_eq_zero_iff.1 ?_)
    have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hv) (Θ w)
    simpa using h
  · have h := congrArg f (smul_spaceForm_colour hl hb (A := A) m n)
    rw [map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_one] at h
    rw [← stateSpaceEquiv_colour he hl hb ho R A hT, ← stateSpaceEquiv_colour he hl hb ho R A hT]
    rw [← h]
    simp [Θ]

end Export.StandardTorus

end
