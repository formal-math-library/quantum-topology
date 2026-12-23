/-
Tests for `Canon.Export.TQFT.CylinderGluing`.
-/
import Canon.Export.TQFT.CylinderGluing
import Canon.Export.TQFT.SurfaceStateSpace.Sanity
import Canon.Lemmas.Checks.WRT.TorusSpace
import Canon.Lemmas.Export.TQFT.TorusPiece
import Canon.Lemmas.LinearAlgebra.ConjPolynomial
import Canon.Lemmas.WRT.CliffordNoncommutative

/-!
# Tests for the operator given by gluing a cylinder

* The tensor product of the operators of the parts has the values prescribed by gluing, and no
  other endomorphism has them; so every cylinder over a partitioned surface has exactly one map.
* The map of a link on top of another is the composite of their maps, and the order matters.
* Without a partition there is no such map.
* On the torus at a fourth root of `-1` a cylinder with a link is not the identity.  Where `A²` has
  an odd order `N`, the Chebyshev polynomial `T_N` of the map of a longitude or of a meridian is
  `-2`, and `S_(N-1)` of that of a longitude kills the vector of the empty link.
-/

noncomputable section

namespace Export

namespace CylinderGluingSanity

open scoped Manifold ContDiff TensorProduct
open Skein WRT Polynomial

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {ι : Type*}
  {U : ι → TopologicalSpace.Opens F} {oU : ∀ i, Manifold.Orientation J (U i)} {g : ι → ℕ}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The operator made of the parts has the values prescribed by gluing. -/
theorem isCylinderGluingOperator_of_isCylinderOperator
    {s : ∀ i, HeegaardSplitting (oU i) (g i)} {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {T : Module.End R (surfaceStateSpace s R A)} (h : IsCylinderOperator oF s L T) :
    IsCylinderGluingOperator oF s L T := by
  obtain ⟨hU, hoU, Li, hLi, rfl⟩ := h
  refine ⟨hU, hoU, Li, hLi, fun K W hK hW => ?_⟩
  rw [PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun i => ((s i).skeinOperator_mk R A _ _).trans (congrArg _ ?_))
  exact (s i).isCollarAction_collarAction R A (Li i) (K i) (W i) (hK i) (hW i)

/-- Gluing determines the map, so it is the operator made of the parts. -/
theorem eq_of_isCylinderGluingOperator [J.Boundaryless] [Finite ι]
    {s : ∀ i, HeegaardSplitting (oU i) (g i)} {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {T T' : Module.End R (surfaceStateSpace s R A)} (h : IsCylinderGluingOperator oF s L T)
    (h' : IsCylinderGluingOperator oF s L T') : T = T' := by
  classical
  obtain ⟨-, -, Li, hLi, hT⟩ := h
  obtain ⟨-, -, Li', hLi', hT'⟩ := h'
  obtain rfl : Li' = Li := funext fun i => FramedLink.ext ((hLi' i).trans (hLi i).symm)
  let S : ∀ i, Set (BHMVSpace (s i) R A) := fun i => BHMVSpace.ofLink (s i) R A ''
    {K | Disjoint (Set.range (s i).collar) (K : Set (s i).lower)}
  have hS : ∀ i, Submodule.span R (S i) = ⊤ := fun i => by
    have := (s i).compactSpace
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel (s i) R A) w
    have hu : u ∈ (Submodule.span R (S i)).comap (BHMVSpace.mk (s i) R A) := by
      refine (eq_top_iff.1 (SkeinModule.span_range_mk (s i).lowerOrientation R A)).trans
        (Submodule.span_le.2 ?_) Submodule.mem_top
      rintro _ ⟨K, rfl⟩
      obtain ⟨K', hiso, hoff⟩ := (s i).isSplittingCollar.exists_isotopic_disjoint_collar
        (s i).preserves_lower (s i).coe_collar K
      rw [SkeinModule.mk_eq_of_isotopic _ R A hiso]
      exact Submodule.subset_span ⟨K', hoff, rfl⟩
    exact hu
  have key : ∀ v, (∀ i, v i ∈ S i) →
      T (PiTensorProduct.tprod R v) = T' (PiTensorProduct.tprod R v) := by
    intro v hv
    choose K hoff hK using hv
    obtain rfl : (fun i => BHMVSpace.ofLink (s i) R A (K i)) = v := funext hK
    choose W hW using fun i => by
      have := (s i).compactSpace
      exact (s i).isSplittingCollar.exists_coe_eq_collar_union (s i).preserves_lower
        (s i).coe_collar (Li' i) (hoff i)
    rw [hT K W hoff hW, hT' K W hoff hW]
  have := Fintype.ofFinite ι
  suffices hall : ∀ (t : Finset ι) (v : ∀ i, BHMVSpace (s i) R A), (∀ i ∉ t, v i ∈ S i) →
      T (PiTensorProduct.tprod R v) = T' (PiTensorProduct.tprod R v) from
    PiTensorProduct.ext (MultilinearMap.ext fun v =>
      hall Finset.univ v fun i hi => absurd (Finset.mem_univ i) hi)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun v hv => key v fun i => hv i (Finset.notMem_empty i)
  | insert j t _ ih =>
    intro v hv
    suffices heq : T.comp ((PiTensorProduct.tprod R).toLinearMap v j) =
        T'.comp ((PiTensorProduct.tprod R).toLinearMap v j) by
      simpa using LinearMap.congr_fun heq (v j)
    refine LinearMap.ext_on (hS j) fun x hx => ?_
    refine ih _ fun i hi => ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa using hx
    · simpa [hij] using hv i (by simp [hij, hi])

/-- Every cylinder over a partitioned surface has such a map. -/
theorem exists_isCylinderGluingOperator [J.Boundaryless] [T2Space F] (hU : ∀ x : F, ∃! i, x ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val) (s : ∀ i, HeegaardSplitting (oU i) (g i))
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ T : Module.End R (surfaceStateSpace s R A), IsCylinderGluingOperator oF s L T := by
  obtain ⟨ρ, hρ⟩ := (SurfaceStateSpaceSanity.exists_algHom_isCylinderOperator
    (R := R) (A := A) hU hoU s).1
  exact ⟨_, isCylinderGluingOperator_of_isCylinderOperator (hρ L)⟩

/-- **Stacking is composition**: the operator of a link on top of another is the composite of the
two operators, the lower link, which is farther from the surface, acting first. -/
theorem isCylinderGluingOperator_stack [J.Boundaryless] [T2Space F] [Finite ι]
    {s : ∀ i, HeegaardSplitting (oU i) (g i)} {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {T T' : Module.End R (surfaceStateSpace s R A)} (h : IsCylinderGluingOperator oF s L T)
    (h' : IsCylinderGluingOperator oF s L' T') :
    IsCylinderGluingOperator oF s (L.stack L') (T * T') := by
  obtain ⟨ρ, hρ⟩ := (SurfaceStateSpaceSanity.exists_algHom_isCylinderOperator
    (R := R) (A := A) h.1 h.2.1 s).1
  rw [eq_of_isCylinderGluingOperator h (isCylinderGluingOperator_of_isCylinderOperator (hρ L)),
    eq_of_isCylinderGluingOperator h' (isCylinderGluingOperator_of_isCylinderOperator (hρ L')),
    ← map_mul, SkeinAlgebra.mk_mul_mk]
  exact isCylinderGluingOperator_of_isCylinderOperator (hρ _)

/-- Without a partition there is no such map. -/
theorem not_isCylinderGluingOperator_of_not_mem {s : ∀ i, HeegaardSplitting (oU i) (g i)} {x : F}
    (hx : ∀ i, x ∉ U i) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (T : Module.End R (surfaceStateSpace s R A)) : ¬ IsCylinderGluingOperator oF s L T :=
      fun h => by
  obtain ⟨i, hi, -⟩ := h.1 x
  exact hx i hi

/-- On the torus, at `A = 2` in the integers modulo `17`, where `A ^ 4 = -1`, some cylinder with
a link has a gluing operator, and it is not the identity. -/
theorem exists_torus_ne_one :
    ∃ (U : Fin 1 → TopologicalSpace.Opens (Circle × Circle))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, HeegaardSplitting (oU i) 1)
      (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)),
      (∃ T : Module.End (ZMod 17) (surfaceStateSpace s (ZMod 17)
          (ZMod.unitOfCoprime 2 (by decide))),
        IsCylinderGluingOperator Surface.torusOrientation s L T) ∧
      ¬ IsCylinderGluingOperator Surface.torusOrientation s L
        (1 : Module.End (ZMod 17) (surfaceStateSpace s (ZMod 17)
          (ZMod.unitOfCoprime 2 (by decide)))) := by
  obtain ⟨U, oU, s, ⟨hU, hoU, -⟩, -⟩ := SurfaceStateSpaceSanity.exists_torus
  have : Fact (1 < 17) := ⟨by decide⟩
  set A : (ZMod 17)ˣ := ZMod.unitOfCoprime 2 (by decide) with hA'
  have hA : (A : ZMod 17) ^ 4 = -1 := by rw [hA', ZMod.coe_unitOfCoprime]; decide
  let L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
    FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve 1 0 ×ˢ Set.Icc (0 : ℝ) 1)
  have hL : (L : Set ((Circle × Circle) × ℝ)) = torusCurve 1 0 ×ˢ Set.Icc (0 : ℝ) 1 :=
    coe_ofSet_torusCurve_prod_Icc isCoprime_one_left (zero_lt_one' ℝ)
  obtain ⟨ρ, hρ⟩ := (SurfaceStateSpaceSanity.exists_algHom_isCylinderOperator
    (R := ZMod 17) (A := A) hU hoU s).1
  refine ⟨U, oU, s, L, ⟨_, isCylinderGluingOperator_of_isCylinderOperator (hρ L)⟩, fun h => ?_⟩
  obtain ⟨-, -, Li, hLi, h⟩ := h
  choose W hW using fun i => by
    have := (s i).compactSpace
    exact (s i).isSplittingCollar.exists_coe_eq_collar_union (s i).preserves_lower
      (s i).coe_collar (Li i) (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_bot_right)
  have hval := h (fun _ => ∅) W
    (fun i => by rw [FramedLink.coe_empty]; exact disjoint_bot_right) hW
  obtain ⟨i, hi, -⟩ := hU (1, 1)
  have hne : (W i : Set (s i).lower).Nonempty := by
    refine ⟨(s i).collar (⟨(1, 1), hi⟩, 0), ?_⟩
    rw [hW i]
    refine Or.inl ⟨(⟨(1, 1), hi⟩, 0), ?_, rfl⟩
    rw [hLi i]
    show ((1, 1), (0 : ℝ)) ∈ (L : Set ((Circle × Circle) × ℝ))
    rw [hL]
    exact ⟨⟨1, by simp⟩, Set.left_mem_Icc.2 zero_le_one⟩
  refine BHMVSpaceSanity.mk_mk_empty_ne_zero_sphere (s i) A ?_
  have h2 := congrArg (PiTensorProduct.subsingletonEquiv (R := ZMod 17)
    (s := fun i => BHMVSpace (s i) (ZMod 17) A) i) hval
  simp only [Module.End.one_apply, PiTensorProduct.subsingletonEquiv_apply_tprod] at h2
  exact h2.trans (BHMVSpaceSanity.mk_mk_eq_zero_of_pow_four (s i) hA hne)

/-- **The values of the source.**  On the torus, where `A²` has the odd order `N ≥ 3`, the map `T`
given by gluing a cylinder with a longitude of the first solid torus has `T_N(T) = -2`, and
`S_(N-1)(T)` kills the vector of the empty link.  The map of a meridian has `T_N(T) = -2` too. -/
theorem exists_torus_chebyshev :
    ∃ (U : Fin 1 → TopologicalSpace.Opens (Circle × Circle))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, HeegaardSplitting (oU i) 1), ∀ (K : Type) [Field K] (A : Kˣ) (N : ℕ),
      Odd N → 3 ≤ N → IsPrimitiveRoot ((A : K) ^ 2) N →
      ∀ (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
        (T : Module.End K (surfaceStateSpace s K A)),
        IsCylinderGluingOperator Surface.torusOrientation s L T →
        ((L : Set ((Circle × Circle) × ℝ)) = torusCurve 1 0 ×ˢ Set.Icc (0 : ℝ) 1 →
          aeval T (Chebyshev.C K N) = -2 ∧ aeval T (Chebyshev.S K ((N : ℤ) - 1))
            (PiTensorProduct.tprod K fun i => BHMVSpace.ofLink (s i) K A ∅) = 0) ∧
        ((L : Set ((Circle × Circle) × ℝ)) = torusCurve 0 1 ×ˢ Set.Icc (0 : ℝ) 1 →
          aeval T (Chebyshev.C K N) = -2) := by
  obtain ⟨U, oU, s, s₀, hl, hb, H⟩ := CliffordTorus.exists_linearEquiv_surfaceStateSpace
  refine ⟨U, oU, s, fun K _ A N hN h3 hA L T hT => ?_⟩
  obtain ⟨e, he, hL⟩ := H K A
  obtain ⟨T', hT', hv⟩ := hL L
  obtain rfl := eq_of_isCylinderGluingOperator hT
    (isCylinderGluingOperator_of_isCylinderOperator hT')
  have h2 := (e.aeval_eq_neg_ofNat_iff hv (Chebyshev.C K N) 2).2
  refine ⟨fun h => ?_, fun h => h2 ?_⟩
  · have hc := curveClass_torusCurve_eq_mk K A isCoprime_one_left zero_lt_one h
    refine ⟨h2 ?_, e.map_eq_zero_iff.1 ?_⟩
    · rw [← hc]
      exact Checks.TorusSpace.aeval_C_longitude s₀ hN h3 hA hl hb
    · obtain ⟨ρ, hρ⟩ := s₀.exists_algHom_skeinOperator K A
      have h1 := Checks.TorusSpace.colour_sub_one s₀ hN h3 hA hl hb
      rw [CliffordTorus.colour, ← hρ, ← aeval_algHom_apply, hρ, hc, ← he] at h1
      exact (e.map_aeval_apply hv _ _).trans h1
  · rw [← curveClass_torusCurve_eq_mk K A (isCoprime_zero_left.2 isUnit_one) zero_lt_one h]
    exact Checks.TorusSpace.aeval_C_meridian s₀ hN h3 hA hl hb

/-- **The order of the stack matters.**  On the torus at `A = 2` over the rationals, gluing a
cylinder with a meridian on top of a longitude is the composite of the two maps with the longitude
first, and not with the meridian first. -/
theorem exists_torus_stack_ne :
    ∃ (U : Fin 1 → TopologicalSpace.Opens (Circle × Circle))
      (oU : ∀ i, Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (U i))
      (s : ∀ i, HeegaardSplitting (oU i) 1)
      (L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (T T' : Module.End ℚ (surfaceStateSpace s ℚ (Units.mk0 2 two_ne_zero))),
      IsCylinderGluingOperator Surface.torusOrientation s L T ∧
        IsCylinderGluingOperator Surface.torusOrientation s L' T' ∧
        IsCylinderGluingOperator Surface.torusOrientation s (L.stack L') (T * T') ∧
          ¬ IsCylinderGluingOperator Surface.torusOrientation s (L.stack L') (T' * T) := by
  obtain ⟨U, oU, s, s₀, hl, hb, H⟩ := CliffordTorus.exists_linearEquiv_surfaceStateSpace
  set A : ℚˣ := Units.mk0 2 two_ne_zero with hA
  obtain ⟨e, he, hL⟩ := H ℚ A
  let L := fun p q : ℤ => FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (torusCurve p q ×ˢ Set.Icc (0 : ℝ) 1)
  obtain ⟨T, hT, hv⟩ := hL (L 0 1)
  obtain ⟨T', hT', hv'⟩ := hL (L 1 0)
  replace hT := isCylinderGluingOperator_of_isCylinderOperator hT
  replace hT' := isCylinderGluingOperator_of_isCylinderOperator hT'
  have hs := isCylinderGluingOperator_stack hT hT'
  refine ⟨U, oU, s, L 0 1, L 1 0, T, T', hT, hT', hs, fun h => ?_⟩
  have h1 := congrArg (fun S : Module.End ℚ _ => e (S (PiTensorProduct.tprod ℚ fun i =>
    BHMVSpace.ofLink (s i) ℚ A ∅)))
      (eq_of_isCylinderGluingOperator h hs)
  simp only [Module.End.mul_apply, hv, hv', he] at h1
  rw [← curveClass_torusCurve_eq_mk ℚ A (isCoprime_zero_left.2 isUnit_one) zero_lt_one
      (coe_ofSet_torusCurve_prod_Icc (isCoprime_zero_left.2 isUnit_one) zero_lt_one),
    ← curveClass_torusCurve_eq_mk ℚ A isCoprime_one_left zero_lt_one
      (coe_ofSet_torusCurve_prod_Icc isCoprime_one_left zero_lt_one)] at h1
  have hinv : ((A⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by rw [hA]; norm_num
  exact Clifford.skeinOperator_meridian_longitude_ne s₀ hl hb A (by rw [hinv, hA]; norm_num)
    (by rw [hinv, hA]; norm_num) h1.symm

end CylinderGluingSanity

end Export

end
