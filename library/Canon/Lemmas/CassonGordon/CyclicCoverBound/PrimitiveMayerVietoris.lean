/-
The Mayer–Vietoris sequence on primitive parts.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.SignatureBound
import Canon.Lemmas.SingularCohomology.Connecting

/-!
# Mayer–Vietoris on primitive parts

Let `Z = U ∪ V` be an open cover, kept by a map `f` of order `N`.  Taking primitive parts is
exact, so Mayer–Vietoris relates the primitive parts of `Z` and `U` when those of `V` and
`U ∩ V` are known: this is how the cohomology of a cyclic cover compares with that of the
complement of its branch set.

## Main results

* `CassonGordon.exists_map_subsetInclusion_eq`: restriction to `U` is onto in a degree in which
  `U ∩ V` has no cohomology.
* `CassonGordon.finrank_primitive_one_add_le`: the ranks of degrees one and two.
* `CassonGordon.finrank_primitive_three_eq`: restriction is bijective in degree three.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Module Submodule

noncomputable section

namespace CassonGordon

variable {Z : Type} [TopologicalSpace Z] {U V : Set Z} {f : C(Z, Z)} {fU : C(↥U, ↥U)}
  {fV : C(↥V, ↥V)} {fI : C(↥(U ∩ V), ↥(U ∩ V))} {N : ℕ} (hN : 0 < N)
  (hf : ∀ z, (f : Z → Z)^[N] z = z) (hfI : ∀ z, (fI : ↥(U ∩ V) → ↥(U ∩ V))^[N] z = z)
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
  (eU : ∀ y, (fU y : Z) = f y) (eV : ∀ y, (fV y : Z) = f y) (eI : ∀ y, (fI y : Z) = f y)

include hN hf hU hV hUV eU in
/-- In a degree in which `U ∩ V` has no cohomology the restriction to `U` is onto on primitive
parts. -/
theorem exists_map_subsetInclusion_eq {k : ℕ}
    [Subsingleton (singularCohomologyB ℚ ↥(U ∩ V) ℚ k)] :
    primitivePart N (singularCohomologyB.map ℚ ℚ k fU) ≤
      (primitivePart N (singularCohomologyB.map ℚ ℚ k f)).map
        (singularCohomologyB.map ℚ ℚ k (subsetInclusion U)) := by
  intro y hy
  rw [← primitivePart_inf_range hN (map_pow_eq_one hf k)
    (singularCohomologyB.map ℚ ℚ k (subsetInclusion U))
    (T' := singularCohomologyB.map ℚ ℚ k fU) (map_map_comm eU k)]
  obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hV hUV y
    (0 : singularCohomologyB ℚ ↥V ℚ k) (Subsingleton.elim _ _)
  exact ⟨hy, γ, hγ⟩

include hU hV hUV in
/-- In a degree in which `U ∩ V` has no cohomology, and `V` none in the next one, the restriction
to `U` is injective one degree up. -/
theorem eq_zero_of_map_subsetInclusion_eq_zero {k : ℕ}
    [Subsingleton (singularCohomologyB ℚ ↥(U ∩ V) ℚ k)]
    [Subsingleton (singularCohomologyB ℚ ↥V ℚ (k + 1))]
    {γ : singularCohomologyB ℚ Z ℚ (k + 1)}
    (h : singularCohomologyB.map ℚ ℚ (k + 1) (subsetInclusion U) γ = 0) : γ = 0 :=
  singularCohomologyB.eq_zero_of_openCover hU hV hUV
    (fun g => ⟨0, 0, by rw [map_zero, map_zero, add_zero]; exact Subsingleton.elim _ _⟩) γ h
    (Subsingleton.elim _ _)

include hU hV hUV in
/-- The connecting map of Mayer–Vietoris as a linear map. -/
theorem exists_mayerVietorisConnecting (k : ℕ) :
    ∃ δ : singularCohomologyB ℚ ↥(U ∩ V) ℚ k →ₗ[ℚ] singularCohomologyB ℚ Z ℚ (k + 1),
      ∀ g γ, IsMayerVietorisLift U V γ g ↔ δ g = γ := by
  have huniq : ∀ (g : singularCohomologyB ℚ ↥(U ∩ V) ℚ k)
      (γ γ' : singularCohomologyB ℚ Z ℚ (k + 1)), IsMayerVietorisLift U V γ g → IsMayerVietorisLift U V γ' g →
      γ = γ' := fun g γ γ' h h' => by
    have h0 := h.add (h'.smul (-1 : ℚ))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h0
    have h1 := IsMayerVietorisLift.eq_zero hU hV hUV 0 0 (γ := γ + -γ') (by
      rwa [map_zero, map_zero, add_zero])
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h1)
  choose δ hδ using fun g => IsMayerVietorisLift.exists_left (R := ℚ) (A := ℚ) hU hV hUV
    (k := k) g
  refine ⟨{ toFun := δ
            map_add' := fun a b => huniq _ _ _ (hδ (a + b)) ((hδ a).add (hδ b))
            map_smul' := fun c a => huniq _ _ _ (hδ (c • a)) ((hδ a).smul c) }, fun g γ =>
    ⟨fun h => huniq _ _ _ (hδ g) h, fun h => h ▸ hδ g⟩⟩

include hN hf hfI hU hV hUV eU eV eI in
/-- **The ranks of degrees one and two.**  If `V` has no cohomology in degrees one and two, the
primitive part of degree one of `U` and the primitive classes of degree two of `Z` that die on
`U` exceed the primitive part of degree one of `Z` at most by that of `U ∩ V`. -/
theorem finrank_primitive_one_add_le [Subsingleton (singularCohomologyB ℚ ↥V ℚ 1)]
    [Subsingleton (singularCohomologyB ℚ ↥V ℚ 2)]
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 f))]
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 fI))] :
    finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 fU)) +
        finrank ℚ ↥(primitivePart N (singularCohomologyB.map ℚ ℚ 2 f) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U))) ≤
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 f)) +
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 fI)) := by
  obtain ⟨δ, hδ⟩ := exists_mayerVietorisConnecting hU hV hUV 1
  let P := primitivePart N (singularCohomologyB.map ℚ ℚ 1 fU)
  let J := primitivePart N (singularCohomologyB.map ℚ ℚ 1 fI)
  let r : singularCohomologyB ℚ ↥U ℚ 1 →ₗ[ℚ] singularCohomologyB ℚ ↥(U ∩ V) ℚ 1 :=
    singularCohomologyB.map ℚ ℚ 1 (inclusionMap Set.inter_subset_left)
  have hrJ : P.map r ≤ J := Submodule.map_le_iff_le_comap.2 fun y hy =>
    apply_mem_primitivePart r
      (map_map_comm (fun z => (Subtype.ext ((eI z).trans (eU (Set.inclusion Set.inter_subset_left z)).symm) :
        Set.inclusion Set.inter_subset_left (fI z) = fU (Set.inclusion Set.inter_subset_left z))) 1)
      hy
  have hPker : P ⊓ LinearMap.ker r ≤ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 f)).map
      (singularCohomologyB.map ℚ ℚ 1 (subsetInclusion U)) := fun y hy => by
    rw [← primitivePart_inf_range hN (map_pow_eq_one hf 1)
      (singularCohomologyB.map ℚ ℚ 1 (subsetInclusion U))
      (T' := singularCohomologyB.map ℚ ℚ 1 fU) (map_map_comm eU 1)]
    obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hV hUV y
      (0 : singularCohomologyB ℚ ↥V ℚ 1) ((show r y = 0 from hy.2).trans (map_zero _).symm)
    exact ⟨hy.1, γ, hγ⟩
  have : FiniteDimensional ℚ ↥(P ⊓ LinearMap.ker r) := Submodule.finiteDimensional_of_le hPker
  have : FiniteDimensional ℚ ↥(P.map r) := Submodule.finiteDimensional_of_le hrJ
  have : FiniteDimensional ℚ P := Module.Finite.iff_fg.2 <|
    Submodule.fg_of_fg_map_of_fg_inf_ker r (Module.Finite.iff_fg.1 inferInstance)
      (Module.Finite.iff_fg.1 inferInstance)
  -- the connecting map commutes with `f` and kills the restrictions from `U`
  have hδf : ∀ g, δ (singularCohomologyB.map ℚ ℚ 1 fI g) =
      singularCohomologyB.map ℚ ℚ 2 f (δ g) := fun g =>
    (hδ _ _).1 (((hδ g _).2 rfl).map f fU fV fI (ContinuousMap.ext eU) (ContinuousMap.ext eV)
      (ContinuousMap.ext fun z => Subtype.ext ((eU _).trans (eI z).symm))
      (ContinuousMap.ext fun z => Subtype.ext ((eV _).trans (eI z).symm)))
  have hker : P.map r ≤ J ⊓ LinearMap.ker δ := by
    refine le_inf hrJ ?_
    rintro _ ⟨y, -, rfl⟩
    refine IsMayerVietorisLift.eq_zero hU hV hUV y 0 ?_
    rw [map_zero, add_zero]
    exact (hδ _ _).2 rfl
  have hrange : primitivePart N (singularCohomologyB.map ℚ ℚ 2 f) ⊓
      LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) ≤ J.map δ := fun γ hγ => by
    obtain ⟨g, hg⟩ := IsMayerVietorisLift.exists_right (U := U) (V := V) γ hγ.2
      (Subsingleton.elim _ _)
    rw [← primitivePart_inf_range hN (map_pow_eq_one hfI 1) δ hδf]
    exact ⟨hγ.1, g, (hδ _ _).1 hg⟩
  have h1 := finrank_map_add_finrank_inf_ker δ J
  have h2 := finrank_map_add_finrank_inf_ker r P
  have h3 := Submodule.finrank_mono hker
  have h4 := Submodule.finrank_mono hrange
  have h5 := (Submodule.finrank_mono hPker).trans (Submodule.finrank_map_le _ _)
  have h6 := (Nat.add_le_add_right h4 _).trans h1.le
  change finrank ℚ P + _ ≤ _ + finrank ℚ J
  omega

include hN hf hU hV hUV eU in
/-- **Degree three.**  If `U ∩ V` has no cohomology in degrees two and three and `V` none in
degree three, the primitive parts of degree three of `Z` and `U` have the same dimension. -/
theorem finrank_primitive_three_eq [Subsingleton (singularCohomologyB ℚ ↥(U ∩ V) ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ ↥(U ∩ V) ℚ 3)]
    [Subsingleton (singularCohomologyB ℚ ↥V ℚ 3)] :
    finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 f)) =
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 fU)) := by
  let r := singularCohomologyB.map ℚ ℚ 3 (subsetInclusion U)
  refine (LinearEquiv.ofBijective (r.restrict fun y hy => apply_mem_primitivePart r
    (map_map_comm eU 3) hy) ⟨(injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext
      (eq_zero_of_map_subsetInclusion_eq_zero hU hV hUV (congrArg Subtype.val hy)),
    fun z => ?_⟩).finrank_eq
  obtain ⟨y, hy, he⟩ := exists_map_subsetInclusion_eq hN hf hU hV hUV eU z.2
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

end CassonGordon
