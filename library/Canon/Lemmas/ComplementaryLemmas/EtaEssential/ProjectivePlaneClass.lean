import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.Kirby.ProjectivePlaneOddSquare
import Canon.Lemmas.RelativeCohomology.LineDegrees
import Canon.Lemmas.RelativeCohomology.SphereLineBundle

/-!
# Classes modulo 2 of the complex projective plane

The second Steenrod square of a class of degree two of the projective plane is not zero.  A class of
degree two is determined by its restriction to the line at infinity.
-/

open AlgebraicTopology Kirby Kirby.ProjectivePlane Topology

noncomputable section

namespace ComplementaryLemmas.EtaEssential

/-- An open embedding identifies the cohomology relative to the complement of a point with that
relative to the complement of its image. -/
theorem bijective_map_compl_singleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {f : C(X, Y)} (hf : IsOpenEmbedding f) (x : X)
    (hm : Set.MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y)) (n : ℕ) :
    Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) n f hm) := by
  have e : f ⁻¹' ({f x}ᶜ : Set Y) = ({x}ᶜ : Set X) := by
    ext y
    exact not_congr hf.injective.eq_iff
  have hU : interior (Set.range f) ∪ interior ({f x}ᶜ : Set Y) = Set.univ := by
    rw [hf.isOpen_range.interior_eq, isOpen_compl_singleton.interior_eq]
    exact Set.eq_univ_of_forall fun y => or_iff_not_imp_right.2 fun h =>
      ⟨x, (not_not.1 h).symm⟩
  have key := relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) f hf.isEmbedding
    ({f x}ᶜ : Set Y) hU n fun _ h => h
  revert hm
  rw [← e]
  exact fun _ => key

/-- The cohomology of the plane relative to the complement of a point vanishes in the degrees two
and three. -/
theorem subsingleton_compl_origin {k : ℕ} (hk : k = 2 ∨ k = 3) : Subsingleton
    (relativeCohomology (ZMod 2) ProjectivePlane (ZMod 2) ({origin}ᶜ : Set ProjectivePlane) k) := by
  let f : C(ℂ × ℂ, ProjectivePlane) :=
    ⟨fun q => chartInv 2 (toR4 q), (continuous_chartInv 2).comp toR4.continuous⟩
  have hf : IsOpenEmbedding f :=
    (isOpenEmbedding_chartInv 2).comp toR4.toHomeomorph.isOpenEmbedding
  have h0 : f 0 = origin := congrArg (chartInv 2) (map_zero toR4)
  have := relativeCohomology.subsingleton_complex_prod (ZMod 2) hk
  rw [← h0]
  exact (bijective_map_compl_singleton hf 0 (fun _ h => hf.injective.ne h) k).1.subsingleton

/-- A class of degree two of the plane that vanishes on the line at infinity is zero. -/
theorem eq_zero_of_map_line_eq_zero
    (c : relativeCohomology (ZMod 2) ProjectivePlane (ZMod 2) (∅ : Set ProjectivePlane) 2)
    (h : relativeCohomology.map (ZMod 2) (ZMod 2) 2 (line isLinePair_infinity)
      (Set.mapsTo_empty _ _) c = 0) : c = 0 := by
  let ι : C(↥({origin}ᶜ : Set ProjectivePlane), ProjectivePlane) :=
    (ContinuousMap.id _).restrict {origin}ᶜ
  have hι : Set.MapsTo ι (Subtype.val ⁻¹' (∅ : Set ProjectivePlane)) ∅ := fun _ h => h
  have hs : Set.MapsTo sphereProj (Subtype.val ⁻¹' (∅ : Set ProjectivePlane)) ∅ := fun _ h => h
  have hl : Set.MapsTo ((line isLinePair_infinity).comp sphereProj)
    (Subtype.val ⁻¹' (∅ : Set ProjectivePlane)) ∅ := fun _ h => h
  obtain ⟨H⟩ := homotopic_infinityLine_sphereProj
  have key := relativeCohomology.map_eq_of_homotopy (ZMod 2) (ZMod 2) 2
    hl hι (ι.comp H.toContinuousMap) (fun x => congrArg ι (H.apply_zero x))
    (fun x => congrArg ι (H.apply_one x)) fun _ _ h => h
  obtain ⟨c', rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (ZMod 2) (ZMod 2)
    2 (Set.mapsTo_empty _ _) hι c (by
      refine (LinearMap.congr_fun key c).symm.trans ?_
      rw [← relativeCohomology.map_map _ _ _ _ _ (Set.mapsTo_empty _ _) hs, h, map_zero])
  have := subsingleton_compl_origin (k := 2) (Or.inl rfl)
  rw [Subsingleton.elim c' 0, map_zero]

/-- The second Steenrod square is not zero on the classes of degree two of the plane. -/
theorem exists_steenrodSq_two_ne_zero :
    ∃ c : relativeCohomology (ZMod 2) ProjectivePlane (ZMod 2) (∅ : Set ProjectivePlane) 2,
      steenrodSq 2 ∅ (rfl : 2 + 2 = 4) c ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := exists_mod_two_cocycle_cup_self_notMem
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, fun h0 => h ?_⟩
  rw [steenrodSq_self, Submodule.Quotient.mk_eq_zero] at h0
  exact h0

/-- The cohomology of degree four of the Riemann sphere relative to the complement of `0`
vanishes. -/
theorem subsingleton_onePoint_compl_zero : Subsingleton (relativeCohomology (ZMod 2) (OnePoint ℂ)
    (ZMod 2) ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) 4) := by
  let e : ℂ ≃ₜ (Fin 1 → ℝ) × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.funUnique (Fin 1) ℝ).symm.prodCongr (Homeomorph.refl ℝ))
  have h0 : (e : C(ℂ, (Fin 1 → ℝ) × ℝ)) 0 = 0 := rfl
  have h3 : Subsingleton (relativeCohomology (ZMod 2) ((Fin 1 → ℝ) × ℝ) (ZMod 2)
      ({(e : C(ℂ, (Fin 1 → ℝ) × ℝ)) 0}ᶜ : Set ((Fin 1 → ℝ) × ℝ)) 4) := by
    rw [h0]
    exact relativeCohomology.subsingleton_prod_real_compl_zero (ZMod 2) 3
      (relativeCohomology.subsingleton_euclidean_one_of_ne (ZMod 2) (by norm_num))
  have h4 := (bijective_map_compl_singleton (f := (e : C(ℂ, (Fin 1 → ℝ) × ℝ))) e.isOpenEmbedding 0
    (fun _ h => e.injective.ne h) 4).2.subsingleton
  exact (bijective_map_compl_singleton (f := ⟨_, OnePoint.continuous_coe⟩)
    OnePoint.isOpenEmbedding_coe 0 (fun _ h => OnePoint.coe_injective.ne h) 4).1.subsingleton

/-- Every class of degree two of the Riemann sphere comes from a class relative to the complement of
`0`. -/
theorem exists_map_id_eq_onePoint
    (c : relativeCohomology (ZMod 2) (OnePoint ℂ) (ZMod 2) (∅ : Set (OnePoint ℂ)) 2) :
    ∃ c' : relativeCohomology (ZMod 2) (OnePoint ℂ) (ZMod 2)
      ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) 2,
        relativeCohomology.map (ZMod 2) (ZMod 2) 2 (.id _) (Set.mapsTo_empty _ _) c' = c := by
  let ι : C(↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)), OnePoint ℂ) :=
    (ContinuousMap.id _).restrict _
  have hι : Set.MapsTo ι (Subtype.val ⁻¹' (∅ : Set (OnePoint ℂ))) ∅ := fun _ h => h
  let χ : C(↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)), ℂ) :=
    ⟨fun x => Bundle.sphereInvCoord x.1, Bundle.continuousOn_sphereInvCoord.domRestrict⟩
  let ψ : C(ℂ, OnePoint ℂ) := ⟨_, Bundle.continuous_sphereSecondPoint⟩
  have e : ψ.comp χ = ι := ContinuousMap.ext fun x => Bundle.sphereSecondPoint_invCoord x.2
  have := relativeCohomology.subsingleton_of_continuousSMul (ZMod 2) (ZMod 2) ℂ (n := 2) two_ne_zero
  refine relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (ZMod 2) (ZMod 2) 2
    (Set.mapsTo_empty _ _) hι c ?_
  have h1 : Set.MapsTo χ (Subtype.val ⁻¹' (∅ : Set (OnePoint ℂ))) ∅ := fun _ h => h
  have h2 : Set.MapsTo (ψ.comp χ) (Subtype.val ⁻¹' (∅ : Set (OnePoint ℂ))) ∅ := fun _ h => h
  refine (LinearMap.congr_fun (relativeCohomology.map_congr _ _ 2 hι h2 e.symm) c).trans ?_
  rw [← relativeCohomology.map_map _ _ _ _ _ (Set.mapsTo_empty _ _) h1,
    Subsingleton.elim (relativeCohomology.map (ZMod 2) (ZMod 2) 2 ψ _ c) 0, map_zero]

end ComplementaryLemmas.EtaEssential
