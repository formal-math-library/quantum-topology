import Canon.LanglandsStatement.ExtensionByZero
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Properties
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv
import Canon.Lemmas.SatakeTheory.ExtensionByZero.ClosedPoint
import Canon.Lemmas.SatakeTheory.ExtensionByZero.Intersection
import Canon.Lemmas.SatakeTheory.ExtensionByZero.InverseImage

/-!
# Tests of extension by zero

For an open `U` the sections supported in `U` are the value at `M|_U` of the left adjoint of
restriction to `U`; for a closed `Z` the sheaf `M_Z` is the direct image of the inverse image. The
stalks are computed, and so are the sections on the affine line.
-/

namespace LanglandsStatement

universe u
open CategoryTheory Limits TopologicalSpace Opposite

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (M : SheafOfModules.{u} R)

/-- Every section over an open inside `U` is supported in `U`. -/
theorem mem_supportedIn_of_le {U W : Opens X} (h : W ≤ U) (s : M.val.obj (op W)) :
    s ∈ (supportedInSubmodule M U).obj (op W) :=
  fun _ hx hxU => absurd (h hx) hxU

/-- A section supported in `U` vanishes on each open disjoint from `U`. -/
theorem restrict_eq_zero_of_disjoint {U V W : Opens X} (h : V ≤ W) (hd : Disjoint (V : Set X) U)
    {s : M.val.obj (op W)} (hs : s ∈ (supportedInSubmodule M U).obj (op W)) :
    restrictSection M h s = 0 := by
  refine section_eq_zero_of_locally M V _ fun x hx => ?_
  obtain ⟨V', hV', hxV', hsV'⟩ := hs x (h hx) (Set.disjoint_left.1 hd hx)
  refine ⟨V' ⊓ V, inf_le_right, ⟨hxV', hx⟩, ?_⟩
  rw [restrictSection_restrictSection,
    ← restrictSection_restrictSection M (inf_le_left : V' ⊓ V ≤ V') hV', hsV', map_zero]

/-- All sections are supported in the whole space. -/
theorem isIso_sectionsSupportedInι_top : IsIso (sectionsSupportedInι M ⊤) := by
  have : IsIso (sectionsSupportedInι M ⊤).val := by
    have : ∀ W, IsIso ((sectionsSupportedInι M ⊤).val.app W) := fun W => by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨Subtype.val_injective, fun s => ⟨⟨s, mem_supportedIn_of_le M le_top s⟩, rfl⟩⟩
    exact (PresheafOfModules.isoMk (fun W => asIso ((sectionsSupportedInι M ⊤).val.app W))
      (fun _ _ g => (sectionsSupportedInι M ⊤).val.naturality g)).isIso_hom
  have : IsIso ((SheafOfModules.forget R).map (sectionsSupportedInι M ⊤)) := this
  exact isIso_of_reflects_iso _ (SheafOfModules.forget R)

/-- For a closed `Z`, a map kills the sections supported off `Z` exactly when its image is
supported on `Z`: the universal property of `M_Z` as the restriction to `Z`. -/
theorem kills_exterior_iff {N : SheafOfModules.{u} R} (f : M ⟶ N) {Z : Set X} (hZ : IsClosed Z) :
    sectionsSupportedInι M (exteriorOpens Z) ≫ f = 0 ↔
      ∀ (W : Opens X) (s : M.val.obj (op W)), ∀ x ∈ W, x ∉ Z →
        ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧ restrictSection N hV (f.val.app _ s) = 0 := by
  constructor
  · intro h W s x hx hxZ
    refine ⟨W ⊓ exteriorOpens Z, inf_le_left, ⟨hx, by simpa [exteriorOpens, hZ.closure_eq]⟩, ?_⟩
    have e := ConcreteCategory.congr_hom (congrArg (fun g => g.val.app (op (W ⊓ exteriorOpens Z))) h)
      ⟨restrictSection M inf_le_left s, mem_supportedIn_of_le M inf_le_right _⟩
    exact (PresheafOfModules.naturality_apply f.val (homOfLE inf_le_left).op s).symm.trans e
  · intro h
    apply SheafOfModules.hom_ext
    ext W s
    obtain ⟨W⟩ := W
    refine section_eq_zero_of_locally N W _ fun x hx => ?_
    by_cases hxZ : x ∈ Z
    · obtain ⟨V, hV, hxV, hs⟩ := s.2 x hx
        (by simpa [exteriorOpens] using subset_closure hxZ)
      refine ⟨V, hV, hxV, ?_⟩
      refine (PresheafOfModules.naturality_apply f.val (homOfLE hV).op s.1).symm.trans ?_
      exact (congrArg _ hs).trans (map_zero _)
    · exact h W s.1 x hx hxZ

/-- The exterior and the coborder of the empty set agree, so `M_∅` is zero. -/
theorem isZero_extendByZero_empty :
    IsZero ((extendByZero (R := R) (IsClosed.isLocallyClosed (isClosed_empty (X := X)))).obj M) := by
  have hc : coborderOpens (IsClosed.isLocallyClosed (isClosed_empty (X := X))) =
      exteriorOpens (∅ : Set X) := by
    ext x
    simp [coborderOpens, exteriorOpens, coborder]
  have hle := exteriorOpens_le (IsClosed.isLocallyClosed (isClosed_empty (X := X)))
  have : Epi (sectionsSupportedInOfLE M hle) := by
    have : ∀ {U U' : Opens X} (h : U ≤ U'), U' = U → Epi (sectionsSupportedInOfLE M h) := by
      rintro U U' h rfl
      change Epi (𝟙 (sectionsSupportedIn M U'))
      infer_instance
    exact this hle hc
  exact isZero_cokernel_of_epi _

/-- A closed subset is exterior to nothing but its complement. -/
theorem exteriorOpens_of_isClosed {Z : Set X} (hZ : IsClosed Z) :
    (exteriorOpens Z : Set X) = Zᶜ := by
  simp [exteriorOpens]

/-- The coborder of a closed subset is everything. -/
theorem coborderOpens_of_isClosed {Z : Set X} (hZ : IsClosed Z) :
    coborderOpens hZ.isLocallyClosed = ⊤ := by
  ext x
  simp [coborderOpens, coborder_eq_univ_iff.2 hZ]

/-- Extension by zero on the whole space changes nothing. -/
theorem restrictToClosed_univ_isIso : IsIso (restrictToClosed M (isClosed_univ (X := X))) :=
  isIso_restrictToClosed_univ M

section Open

open SheafOfModules

variable (U W : Opens X)

/-- A section over `W` supported in `U` is a section over `W ⊓ U` that vanishes near the other
points of `W`. -/
theorem bijOn_restrict_sectionsSupportedIn :
    Set.BijOn (fun s : (sectionsSupportedIn M U).val.obj (op W) =>
        restrictSection M (inf_le_left : W ⊓ U ≤ W) ((sectionsSupportedInι M U).val.app (op W) s))
      Set.univ {t | ∀ x ∈ W, x ∉ U → ∃ (V : Opens X) (h : V ≤ W), x ∈ V ∧
        restrictSection M (inf_le_inf_right U h) t = 0} :=
  ⟨fun s _ => range_restrictSection_supportedIn M U W ▸ Set.mem_range_self s,
    fun s _ t _ h => Subtype.ext (eq_of_restrictSection_eq s.2 t.2 h),
    fun t ht => by
      obtain ⟨s, hs⟩ := (range_restrictSection_supportedIn M U W).symm ▸ ht
      exact ⟨s, trivial, hs⟩⟩

/-- The stalk of the sections supported in `U` is that of the sheaf at the points of `U`. -/
theorem isIso_stalk_sectionsSupportedIn {x : X} (hx : x ∈ U) :
    IsIso ((stalkAb R x).map (sectionsSupportedInι M U)) :=
  isIso_stalkAb_sectionsSupportedInι M hx

/-- The stalk of the sections supported in `U` is zero outside `U`. -/
theorem isZero_stalk_sectionsSupportedIn {x : X} (hx : x ∉ U) :
    IsZero ((stalkAb R x).obj (sectionsSupportedIn M U)) :=
  isZero_stalkAb_sectionsSupportedIn M hx

variable {U}

/-- A map of restrictions to `U` extends uniquely to the sections supported in `U`. -/
theorem existsUnique_of_sectionsSupportedIn {N : SheafOfModules.{u} R}
    (g : M.over U ⟶ N.over U) :
    ∃! f : sectionsSupportedIn M U ⟶ N,
      (overFunctor R U).map f = (overFunctor R U).map (sectionsSupportedInι M U) ≫ g :=
  existsUnique_over_eq g

/-- The sections supported in `U` are `j_! j^* M`, for any left adjoint `j_!` of restriction to
`U`, and their inclusion is the counit. -/
theorem sectionsSupportedIn_iso_leftAdjoint {L : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R}
    (adj : L ⊣ overFunctor R U) :
    ∃ e : L.obj (M.over U) ≅ sectionsSupportedIn M U,
      e.hom ≫ sectionsSupportedInι M U = adj.counit.app M :=
  exists_leftAdjoint_obj_iso adj M

/-- The left adjoint `j_!` exists. -/
example : ∃ L : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R,
    Nonempty (L ⊣ overFunctor R U) :=
  (isRightAdjoint_overFunctor R U).exists_leftAdjoint

/-- The extension by zero from an open is `j_! j^*`. -/
theorem extendByZero_iso_leftAdjoint {L : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R}
    (adj : L ⊣ overFunctor R U) :
    Nonempty (extendByZero (R := R) U.isOpen.isLocallyClosed ≅ overFunctor R U ⋙ L) :=
  ⟨(exists_comp_leftAdjoint_iso_extendByZero adj).choose.symm⟩

end Open

section Closed

open SheafOfModules

/-- The extension by zero from the image of a closed embedding `i` is `i_* i⁻¹ M`, and restriction
to it is the unit. -/
theorem extendByZero_iso_pushforward_pullback {Y : TopCat.{u}} {i : Y ⟶ X}
    (hi : Topology.IsClosedEmbedding i) :
    ∃ e : (toSheaf R).obj ((extendByZero hi.isClosed_range.isLocallyClosed).obj M) ≅
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).obj
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} i).obj ((toSheaf R).obj M)),
      (toSheaf R).map (restrictToClosed M hi.isClosed_range) ≫ e.hom =
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app
          ((toSheaf R).obj M) :=
  exists_iso_pushforward_pullback hi M

/-- The extension by zero from `U ∩ C` is that from the closed `C` of the one from the open `U`. -/
theorem extendByZero_inter {C : Set X} (U : Opens X) (hC : IsClosed C)
    (h : IsLocallyClosed ((U : Set X) ∩ C)) :
    Nonempty (extendByZero (R := R) h ≅
      extendByZero U.isOpen.isLocallyClosed ⋙ extendByZero hC.isLocallyClosed) :=
  (nonempty_extendByZero_inter_iso U hC h).map fun e =>
    e ≪≫ Functor.isoWhiskerRight (sectionsSupportedInFunctorIso U) _

/-- The sections supported off a closed subset are the kernel of the restriction to it, which is
surjective. -/
theorem shortExact_sectionsSupportedIn_extendByZero {Z : Set X} (hZ : IsClosed Z) :
    ∃ h : sectionsSupportedInι M ⟨Zᶜ, hZ.isOpen_compl⟩ ≫ restrictToClosed M hZ = 0,
      (ShortComplex.mk (sectionsSupportedInι M ⟨Zᶜ, hZ.isOpen_compl⟩)
        (restrictToClosed M hZ) h).ShortExact := by
  have e : exteriorOpens Z = ⟨Zᶜ, hZ.isOpen_compl⟩ :=
    Opens.ext (exteriorOpens_of_isClosed hZ)
  exact e ▸ ⟨_, shortExact_restrictToClosed hZ M⟩

end Closed

section Stalks

open SheafOfModules

variable {Z : Set X} (hZ : IsLocallyClosed Z) {x : X}

include hZ

/-- At a point of `Z` the extension by zero from `Z` has the stalk of the sheaf, naturally. -/
theorem stalk_extendByZero_iso (hx : x ∈ Z) :
    Nonempty (extendByZero (R := R) hZ ⋙ stalkAb R x ≅ stalkAb R x) :=
  ⟨NatIso.ofComponents (fun M => stalkExtendByZeroIso hZ M hx)
    fun f => stalkExtendByZeroIso_naturality hZ f hx⟩

/-- Outside `Z` the extension by zero from `Z` has stalk zero. -/
theorem isZero_stalk_extendByZero (hx : x ∉ Z) :
    IsZero ((stalkAb R x).obj ((extendByZero hZ).obj M)) :=
  isZero_stalkAb_extendByZero hZ M hx

/-- Extension by zero is exact. -/
theorem extendByZero_shortExact {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact) :
    (S.map (extendByZero hZ)).ShortExact :=
  shortExact_map_extendByZero hZ hS

end Stalks

/-- The extension by zero from a closed point `p` is the skyscraper sheaf of the stalk there: its
sections over an open are the stalk if the open contains `p`, and zero otherwise. -/
theorem extendByZero_singleton {p : X} (hp : IsClosed {p}) (W : Opens X) :
    (∀ hW : p ∈ W, ∃ e : ((extendByZero hp.isLocallyClosed).obj M).val.obj (op W) ≃+
        (SheafOfModules.stalkAb R p).obj M, ∀ s : M.val.obj (op W),
          e ((restrictToClosed M hp).val.app (op W) s) = SheafOfModules.stalkGerm M W p hW s) ∧
      (p ∉ W → Subsingleton (((extendByZero hp.isLocallyClosed).obj M).val.obj (op W))) :=
  ⟨fun hW => exists_sections_equiv_stalk hp hW M, fun hW =>
    subsingleton_extendByZero_of_disjoint _ (Set.disjoint_singleton_right.2 hW) M⟩

section Line

open AlgebraicGeometry Polynomial

/-- On the affine line the unit is not supported in the open where the coordinate is invertible,
although that open is dense. -/
theorem exists_notMem_of_dense :
    ∃ (X : TopCat.{0}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{0})
      (M : SheafOfModules.{0} R) (U : Opens X) (s : M.val.obj (op ⊤)),
      Dense (U : Set X) ∧ s ∉ (supportedInSubmodule M U).obj (op ⊤) := by
  let S : Scheme.{0} := Spec (CommRingCat.of ℚ[X])
  let U : S.Opens := PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])
  let one : Γ(S, ⊤) := 1
  refine ⟨S.toTopCat, S.ringCatSheaf, SheafOfModules.unit _, U, one, ?_, fun h => ?_⟩
  · refine U.2.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    exact fun hX => Polynomial.X_ne_zero (R := ℚ) (Ideal.mem_bot.1 hX)
  let p : S := (⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).2
    Polynomial.prime_X⟩ : PrimeSpectrum ℚ[X])
  obtain ⟨V, hV, hpV, hs⟩ := h p trivial fun hp => hp (Ideal.mem_span_singleton_self _)
  let V : S.Opens := V
  have hne : Nonempty V := ⟨⟨p, hpV⟩⟩
  have : Nontrivial Γ(S, V) := @Scheme.component_nontrivial S V hne
  exact one_ne_zero (α := Γ(S, V)) ((map_one (S.presheaf.map (homOfLE hV).op).hom).symm.trans hs)

/-- No function on the affine line but zero vanishes near the origin, so the structure sheaf
supported in the punctured line has no global sections. -/
theorem subsingleton_sectionsSupportedIn_line :
    Subsingleton ((sectionsSupportedIn coordinateLineUnit coordinatePuncturedLine).val.obj
      (op ⊤)) := by
  refine subsingleton_of_forall_eq 0 fun s => Subtype.ext ?_
  obtain ⟨V, hV, h0V, hs⟩ := s.2 coordinateOrigin trivial fun h => h rfl
  let V : coordinateLine.Opens := V
  have : Nonempty V := ⟨⟨_, h0V⟩⟩
  exact map_injective_of_isIntegral coordinateLine (homOfLE hV) (hs.trans (map_zero
    (coordinateLine.presheaf.map (homOfLE hV).op).hom).symm)

/-- Over the punctured line every function is supported in it. -/
theorem bijective_sectionsSupportedIn_line :
    Function.Bijective ((sectionsSupportedInι coordinateLineUnit coordinatePuncturedLine).val.app
      (op coordinatePuncturedLine)) :=
  bijective_sectionsSupportedInι_app _ le_rfl

/-- The structure sheaf extended by zero from the punctured line has no global sections. -/
theorem subsingleton_extendByZero_line :
    Subsingleton (((extendByZero coordinatePuncturedLine.isOpen.isLocallyClosed).obj
      coordinateLineUnit).val.obj (op ⊤)) := by
  let e := (sectionsSupportedInFunctorIso coordinatePuncturedLine).app coordinateLineUnit
  have he (a) : e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) a) = a :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.val.app (op ⊤)) e.inv_hom_id) a
  exact ⟨fun a b => (he a).symm.trans ((congrArg (e.hom.val.app (op ⊤))
    (subsingleton_sectionsSupportedIn_line.elim _ _)).trans (he b))⟩

/-- The coordinate does not vanish in the extension by zero from the origin, which is not the
structure sheaf of the reduced point. -/
theorem restrictToClosed_coordinate_ne_zero :
    (restrictToClosed coordinateLineUnit isClosed_coordinateOrigin).val.app (op ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).inv Polynomial.X) ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := exists_sections_equiv_stalk isClosed_coordinateOrigin (W := ⊤) trivial
    coordinateLineUnit
  have h0 := injective_stalkGerm_coordinateLineUnit coordinateOrigin
    (((he _).symm.trans ((congrArg e h).trans (map_zero e))).trans (map_zero _).symm)
  have h1 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).hom h0
  exact Polynomial.X_ne_zero (R := ℚ) ((ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).inv_hom_id Polynomial.X).symm.trans
      (h1.trans (map_zero (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).hom.hom)))

/-- The extension by zero from the origin has more global sections than the affine line. -/
theorem not_surjective_restrictToClosed_line :
    ¬ Function.Surjective ((restrictToClosed coordinateLineUnit isClosed_coordinateOrigin).val.app
      (op ⊤)) := by
  intro h
  obtain ⟨e, he⟩ := exists_sections_equiv_stalk isClosed_coordinateOrigin (W := ⊤) trivial
    coordinateLineUnit
  obtain ⟨t, ht⟩ := exists_forall_stalkGerm_ne
  obtain ⟨s, hs⟩ := h (e.symm t)
  exact ht s ((he s).symm.trans ((congrArg e hs).trans (e.apply_symm_apply t)))

end Line

end LanglandsStatement
