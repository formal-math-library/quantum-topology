import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.Lemmas.MicrolocalSheaf.Strata.InverseImages
import Canon.Lemmas.MicrolocalSheaf.Strata.Stalks

/-!
# The constant sheaf of a closed subspace along a subset

Let `Z` be a closed subspace of `X`. The direct image to `X` of a nonzero constant sheaf on `Z` is a
local system along a subset `S` exactly if `Z ∩ S` is open in `S` (and the fibre is finite
dimensional, if `S` meets `Z`).

## Main results

* `ComplementaryLemmas.isOpen_of_isLocallyConstant_closedConstant`
* `ComplementaryLemmas.isLocalSystemOn_closedConstant`
-/

universe u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal MicrolocalSheaf
  Topology

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X : TopCat.{u}}

/-- The direct image to `X` of a sheaf on the subspace `Z`. -/
abbrev subspaceImage (Z : Set X) (G : (TopCat.of Z).Sheaf (ModuleCat.{u} k)) :
    X.Sheaf (ModuleCat.{u} k) :=
  (pushforward (ModuleCat.{u} k) (subspaceInclusion Z)).obj G

/-- The direct image to `X` of the constant sheaf `M` on the subspace `Z`. -/
abbrev closedConstant (Z : Set X) (M : ModuleCat.{u} k) : X.Sheaf (ModuleCat.{u} k) :=
  subspaceImage Z (constantSheafObj k (TopCat.of Z) M)

variable {Z : Set X}

/-- The direct image of a sheaf on a closed subspace has zero stalks off the subspace. -/
theorem isZero_stalk_subspaceImage (hZ : IsClosed Z) (G : (TopCat.of Z).Sheaf (ModuleCat.{u} k))
    {x : X} (hx : x ∉ Z) : IsZero ((subspaceImage Z G).presheaf.stalk x) :=
  isZero_pushforward_stalk (i := subspaceInclusion Z) hZ.isClosedEmbedding_subtypeVal
    (by simpa using hx) G

/-- The direct image of a sheaf on a subspace has its stalks on the subspace. -/
def stalkSubspaceImageIso (G : (TopCat.of Z).Sheaf (ModuleCat.{u} k)) {x : X} (hx : x ∈ Z) :
    (subspaceImage Z G).presheaf.stalk x ≅ G.presheaf.stalk (⟨x, hx⟩ : Z) :=
  (pushforwardStalkIso (i := subspaceInclusion Z) IsEmbedding.subtypeVal ⟨x, hx⟩).app G

/-- The stalks of the restriction of a sheaf to a subspace. -/
def stalkRestrictSubsetIso (F : X.Sheaf (ModuleCat.{u} k)) {S : Set X} (x : S) :
    (F.restrictSubset S).presheaf.stalk x ≅ F.presheaf.stalk (x : X) :=
  (pullbackStalkIso (subspaceInclusion S) x).app F

/-- The direct image of a sheaf on a subspace `Z` restricts to the given sheaf on the subsets of
`Z`. -/
def restrictSubspaceImageIso (G : (TopCat.of Z).Sheaf (ModuleCat.{u} k)) {S : Set X} (h : S ⊆ Z) :
    (subspaceImage Z G).restrictSubset S ≅
      (pullback (ModuleCat.{u} k) (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ :
        TopCat.of S ⟶ TopCat.of Z)).obj G :=
  let j : TopCat.of S ⟶ TopCat.of Z := TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  have := isIso_inducingCounit (R := k) (i := subspaceInclusion Z) IsInducing.subtypeVal
  (pullbackCompIso k j (subspaceInclusion Z)).symm.app _ ≪≫
    (pullback (ModuleCat.{u} k) j).mapIso
      ((asIso (pullbackPushforwardAdjunction (ModuleCat.{u} k) (subspaceInclusion Z)).counit).app G)

/-- The direct image of a sheaf on a closed subspace `Z` is zero along the subsets off `Z`. -/
theorem isZero_restrictSubset_subspaceImage (hZ : IsClosed Z)
    (G : (TopCat.of Z).Sheaf (ModuleCat.{u} k)) {S : Set X} (h : Disjoint S Z) :
    IsZero ((subspaceImage Z G).restrictSubset S) :=
  isZero_of_isSupportedIn_empty fun x _ ↦
    (isZero_stalk_subspaceImage hZ G (Set.disjoint_left.1 h x.2)).of_iso
      (stalkRestrictSubsetIso _ x)

/-- The stalks of a locally constant sheaf near a point are isomorphic to the stalk there. -/
theorem eventually_nonempty_stalk_equiv {F : X.Sheaf (ModuleCat.{u} k)} (hF : F.IsLocallyConstant)
    (x : X) : ∀ᶠ y in 𝓝 x, Nonempty (F.presheaf.stalk x ≃ₗ[k] F.presheaf.stalk y) := by
  obtain ⟨U, hx, hU⟩ := hF x
  obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact ⟨(φ.equiv x hx).symm.trans (φ.equiv y hy)⟩

/-- The stalks of the direct image of a constant sheaf. -/
def stalkClosedConstantIso (M : ModuleCat.{u} k) {x : X} (hx : x ∈ Z) :
    (closedConstant Z M).presheaf.stalk x ≅ M :=
  (stalkSubspaceImageIso _ hx).trans (TopCat.constantSheafStalkIso (TopCat.of Z) M ⟨x, hx⟩)

/-- If the direct image of a nonzero constant sheaf on a closed subspace `Z` is locally constant
along `S`, then `Z ∩ S` is open in `S`. -/
theorem isOpen_of_isLocallyConstant_closedConstant (hZ : IsClosed Z) {M : ModuleCat.{u} k}
    [Nontrivial M] {S : Set X}
    (h : ((closedConstant Z M).restrictSubset S).IsLocallyConstant) :
    IsOpen ((↑) ⁻¹' Z : Set S) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  filter_upwards [eventually_nonempty_stalk_equiv h x] with y ⟨e⟩
  by_contra hyZ
  have hz := isZero_stalk_subspaceImage hZ (constantSheafObj k (TopCat.of Z) M) hyZ
  have hxM : IsZero M := hz.of_iso ((stalkClosedConstantIso M hx).symm ≪≫
    (stalkRestrictSubsetIso _ x).symm ≪≫ e.toModuleIso ≪≫ stalkRestrictSubsetIso _ y)
  exact not_subsingleton M (ModuleCat.subsingleton_of_isZero hxM)

/-- A sheaf is locally constant along `S` if each point of `S` lies in a subset `T` of `S`, open in
`S`, along which the sheaf is locally constant. -/
theorem isLocallyConstant_restrictSubset {F : X.Sheaf (ModuleCat.{u} k)} {S : Set X}
    (h : ∀ x ∈ S, ∃ T ⊆ S, x ∈ T ∧ IsOpen ((↑) ⁻¹' T : Set S) ∧
      (F.restrictSubset T).IsLocallyConstant) : (F.restrictSubset S).IsLocallyConstant := by
  refine isLocallyConstant_of_forall_exists fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨T, hTS, hxT, hT, hF⟩ := h x hx
  let g : TopCat.of T ⟶ TopCat.of S :=
    TopCat.ofHom ⟨Set.inclusion hTS, continuous_inclusion hTS⟩
  refine ⟨_, g, ⟨IsEmbedding.inclusion hTS, ?_⟩, ⟨⟨x, hxT⟩, rfl⟩, ?_⟩
  · change IsOpen (Set.range (Set.inclusion hTS))
    rwa [Set.range_inclusion]
  · exact (TopCat.Sheaf.locallyConstant _ k).prop_of_iso
      ((pullbackCompIso k g (subspaceInclusion S)).symm.app F) hF

/-- If `Z ∩ S` is open in `S`, then the direct image of a finite-dimensional constant sheaf on the
closed subspace `Z` is a local system along `S`. -/
theorem isLocalSystemOn_closedConstant (hZ : IsClosed Z) (M : ModuleCat.{u} k)
    [FiniteDimensional k M] {S : Set X} (h : IsOpen ((↑) ⁻¹' Z : Set S)) :
    (closedConstant Z M).IsLocalSystemOn S := by
  refine ⟨isLocallyConstant_restrictSubset fun x hx ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxZ : x ∈ Z
    · refine ⟨S ∩ Z, Set.inter_subset_left, ⟨hx, hxZ⟩, ?_, ?_⟩
      · rwa [Subtype.preimage_coe_self_inter]
      · exact (TopCat.Sheaf.locallyConstant _ k).prop_of_iso
          (restrictSubspaceImageIso _ Set.inter_subset_right).symm
            (isLocallyConstant_pullback _ fun _ ↦
              ⟨⊤, trivial, TopCat.isConstant_sheafRestrict_constantSheaf _ M⟩)
    · refine ⟨S \ Z, Set.sdiff_subset, ⟨hx, hxZ⟩, ?_, ?_⟩
      · convert (hZ.preimage continuous_subtype_val).isOpen_compl using 1
        ext y
        simp
      · exact TopCat.Sheaf.isLocallyConstant_of_isZero
          (isZero_restrictSubset_subspaceImage hZ _ Set.disjoint_sdiff_left)
  · by_cases hx : (x : X) ∈ Z
    · exact Module.Finite.equiv
        ((stalkRestrictSubsetIso _ x).trans (stalkClosedConstantIso M hx)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        ((isZero_stalk_subspaceImage hZ (constantSheafObj k (TopCat.of Z) M) hx).of_iso
          (stalkRestrictSubsetIso _ x))
      infer_instance

/-- The direct image of a finite-dimensional constant sheaf on the closed subspace `Z` is a local
system along the subsets of `Z` and along those off `Z`. -/
theorem isLocalSystemOn_closedConstant_of_subset_or_disjoint (hZ : IsClosed Z) (M : ModuleCat.{u} k)
    [FiniteDimensional k M] {S : Set X} (h : S ⊆ Z ∨ Disjoint S Z) :
    (closedConstant Z M).IsLocalSystemOn S := by
  refine isLocalSystemOn_closedConstant hZ M ?_
  obtain h | h := h
  · simp [Set.preimage_eq_univ_iff.2, h]
  · simp [Set.preimage_eq_empty_iff.2, h.symm]

end ComplementaryLemmas
