import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.LanglandsStatement.ExtendByZeroOpen.Sanity
import Canon.LanglandsStatement.ExtensionByZero.Sanity
import Canon.LanglandsStatement.SupportedExt.Sanity
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.SatakeTheory.CohomologyNotions.PointCohomology
import Canon.Lemmas.SatakeTheory.CompactDeRham.LongExact
import Canon.Lemmas.SatakeTheory.CompactDeRham.Point
import Canon.Lemmas.SatakeTheory.CompactDeRham.ProjectiveLine
import Canon.Lemmas.SatakeTheory.CompactDeRham.SixOperations
import Canon.Lemmas.SatakeTheory.CompactDeRham.Subspace

/-! # Tests of compactly supported de Rham cohomology -/

namespace LanglandsStatement

universe w u
open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite
  DerivedCategory
noncomputable section

attribute [local instance] SheafOfModules.hasExt

/-- Extensions from or to a zero object vanish. -/
theorem intExt_eq_zero_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt.{u} C] {X Y : C}
    (h : Limits.IsZero X ∨ Limits.IsZero Y) {i : ℤ} (a : IntExt X Y i) : a = 0 :=
  funext fun m => by
    rcases h with h | h
    · rw [← Ext.mk₀_id_comp (a m), h.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.zero_comp]
      rfl
    · rw [← Ext.comp_mk₀_id (a m), h.eq_of_src (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]
      rfl

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [Smooth X.hom] [IsProper X.hom] {Z Z' Z'' : Set X.left}

section Pushforward

omit [IsProper X.hom] in
/-- In pure dimension the cohomology of the pushforward to the point is de Rham cohomology with
degrees shifted by the dimension, naturally in the module. -/
theorem nonempty_pointPushforward_iso (d : ℕ) [SmoothOfRelativeDimension d X.hom] {e : ℤ} {m : ℕ}
    (hm : (m : ℤ) = d + e) : Nonempty (pointPushforward X e ≅ deRhamCohomology X m) :=
  ⟨NatIso.ofComponents (fun M => (SatakeTheory.pointPushforwardEquiv X d M hm).toModuleIso) fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ =>
      (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add m)).symm)⟩

omit [IsProper X.hom] in
/-- The pushforward to the point starts in degree minus the dimension. -/
theorem pointPushforward_subsingleton {e : ℤ}
    (h : ∀ n : ℕ, dimensionLocus X n = ⊥ ∨ (n : ℤ) + e < 0)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Subsingleton ((pointPushforward X e).obj M) := by
  refine ⟨fun a b => funext fun n => ?_⟩
  rcases h n with h | h
  · have hz := isZero_sectionsSupportedIn (structureModule X) h
    exact (intExt_eq_zero_of_isZero (.inl hz) (a n)).trans
      (intExt_eq_zero_of_isZero (.inl hz) (b n)).symm
  · exact funext fun m => absurd m.2 (by omega)

/-- The functions of the affine line have cohomology in degree `-1` only, one-dimensional. -/
theorem finrank_pointPushforward_affineLine (k : Type u) [Field k] [CharZero k] (e : ℤ) :
    Module.finrank k ((pointPushforward (affineLineOver k) e).obj
      (structureModule (affineLineOver k))) = if e = -1 then 1 else 0 := by
  split_ifs with h
  · exact h ▸ SatakeTheory.finrank_pointPushforward_affineLine k
  · have := SatakeTheory.subsingleton_pointPushforward_affineLine k h
    exact Module.finrank_zero_of_subsingleton

end Pushforward

section Point

instance : SmoothOfRelativeDimension 0 (Point.point k).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
instance : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))
instance : IsProper (Point.point k).hom := inferInstanceAs (IsProper (𝟙 _))

variable (k)

/-- The functions of the point have cohomology in degree `0` only, one-dimensional. -/
theorem finrank_pointPushforward_point (e : ℤ) :
    Module.finrank k ((pointPushforward (Point.point k) e).obj (structureModule (Point.point k))) =
      if e = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    obtain ⟨d⟩ := SatakeTheory.nonempty_linearEquiv_pointPushforward_point (k := k)
    exact d.finrank_eq.trans (Module.finrank_self k)
  · have := SatakeTheory.subsingleton_pointPushforward_point (structureModule (Point.point k)) h
    exact Module.finrank_zero_of_subsingleton

/-- So has their compactly supported cohomology. -/
theorem finrank_compactDeRham_point {Z : Set (Point.point k).left} (hZ : IsLocallyClosed Z)
    (h : Z = Set.univ) (j : ℤ) :
    Module.finrank k ((compactDeRham (Point.point k) hZ j).obj (structureModule (Point.point k))) =
      if j = 0 then 1 else 0 :=
  (LinearEquiv.ofBijective _ (SatakeTheory.bijective_deRhamRestriction_point
    (h ▸ isClosed_univ : IsClosed Z) h j)).finrank_eq.symm.trans (finrank_pointPushforward_point k j)

end Point

section CompactSupport

variable {X}

/-- Nothing lives in degrees above all the dimensions. -/
theorem compactDeRham_subsingleton_of_gt (hZ : IsLocallyClosed Z) {j : ℤ}
    (hj : ∀ n : ℕ, dimensionLocus X n = ⊥ ∨ (n : ℤ) < j)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Subsingleton ((compactDeRham X hZ j).obj M) := by
  refine ⟨fun φ ψ => funext fun n => Subtype.ext (LinearMap.ext fun a => ?_)⟩
  obtain rfl : a = 0 := by
    rcases hj n with h | h
    · exact intExt_eq_zero_of_isZero
        (.inr (isZero_sectionsSupportedIn (structureModule X) h)) a
    · exact funext fun m => absurd m.2 (by omega)
  exact (map_zero _).trans (map_zero _).symm

/-- The empty subset has no cohomology. -/
theorem compactDeRham_subsingleton_empty (hZ : IsLocallyClosed Z) (h : Z = ∅) (j : ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Subsingleton ((compactDeRham X hZ j).obj M) := by
  subst h
  refine ⟨fun φ ψ => funext fun n => Subtype.ext (LinearMap.ext fun a => ?_)⟩
  obtain rfl : a = 0 := intExt_eq_zero_of_isZero (.inl (isZero_extendByZero_empty M)) a
  exact (map_zero _).trans (map_zero _).symm

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- In pure dimension one part counts. -/
theorem bijective_part (d : ℕ) [SmoothOfRelativeDimension d X.hom] (hZ : IsLocallyClosed Z) (j : ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective (LinearMap.proj (R := k) (φ := fun n => SupportDual.equivariant (k := k)
      (structureModuleOfDim X n) M hZ n j) d) := by
  refine ⟨fun a b h => funext fun n => ?_, Function.surjective_eval
    (β := fun n => SupportDual.equivariant (k := k) (structureModuleOfDim X n) M hZ n j) d⟩
  by_cases hn : n = d
  · exact hn ▸ h
  · refine Subtype.ext (LinearMap.ext fun x => ?_)
    rw [intExt_eq_zero_of_isZero (.inr (isZero_sectionsSupportedIn (structureModule X)
      (dimensionLocus_eq_bot X d hn))) x, map_zero, map_zero]

variable [IsAlgClosed k]

/-- **Verdier duality.** In pure dimension `d` the cohomology `H_c^j(Z, M)` is dual to the
extensions of degree `d - j` of the extension by zero of `M` by the functions. -/
theorem nonempty_compactDeRham_dual (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (hZ : IsLocallyClosed Z) {j : ℤ} {m : ℕ} (hm : (m : ℤ) = d - j)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((compactDeRham X hZ j).obj M ≃ₗ[k]
      Module.Dual k (Ext ((extendByZero hZ).obj M) (structureModule X) m)) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  obtain ⟨τ, hτ⟩ := LanglandsSatake.exists_perfect_trace_self (holonomicComplexes X)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X)
    (LanglandsSatake.hasNatDuality_structureModuleOfDim X) d
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
  let ι := asIso (sectionsSupportedInι (structureModule X) (dimensionLocus X d))
  let e : Ext ((extendByZero hZ).obj M) (structureModuleOfDim X d) m ≃ₗ[k]
      Ext ((extendByZero hZ).obj M) (structureModule X) m := .ofLinearMap
    ((Ext.mk₀ ι.hom).postcompOfLinear k ((extendByZero hZ).obj M) (add_zero m))
    ((Ext.mk₀ ι.inv).postcompOfLinear k ((extendByZero hZ).obj M) (add_zero m))
    (LinearMap.ext fun x => by simp) (LinearMap.ext fun x => by simp)
  exact ⟨(LinearEquiv.ofBijective _ (bijective_part d hZ j M)).trans
    ((LinearEquiv.ofBijective _ (SupportDual.bijective_functional (M := M) τ hτ hZ j)).trans
      ((intExtEquiv _ _ hm).trans e).symm.dualMap)⟩

variable [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The cohomology of `p_! i^* M` in degree `j`, for a holonomic module `M` on `X`, a map `i` from
`S` to `X` and the map `p` from `S` to the point. -/
abbrev shriekCohomology {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom] [QuasiCompact S.hom]
    (i : S ⟶ X) (p : S ⟶ Point.point k) (j : ℤ) :
    (IsHolonomicDModule (X := X)).FullSubcategory ⥤ ModuleCat.{u} k :=
  IsHolonomicDModule.ι ⋙ singleFunctor _ 0 ⋙ starPullback i ⋙ exceptionalDirectImage p ⋙
    homologyFunctor _ j ⋙ (linearCoyoneda k _).obj (op (structureModule (Point.point k)))

/-- **The definition by the operations on D-modules.** For the inclusion `i` of a smooth locally
closed `Z` compactly supported cohomology is that of `p_! i^*`, on holonomic modules. -/
theorem nonempty_compactDeRham_iso {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
    [QuasiCompact S.hom] (i : S ⟶ X) [IsImmersion i.left] (hZ : IsLocallyClosed Z)
    (hi : Set.range i.left = Z) (p : S ⟶ Point.point k) (j : ℤ) :
    Nonempty (IsHolonomicDModule.ι ⋙ compactDeRham X hZ j ≅ shriekCohomology i p j) :=
  SatakeTheory.nonempty_compactDeRham_iso i hZ hi p j

end CompactSupport

section Subspace

variable {X} [IsAlgClosed k] {n m : ℕ}

/-- **Affine subspaces.** In an affine space of dimension `n` that is open in `X`, the functions
have compactly supported cohomology on the subspace where `m` coordinates vanish in degree `n - 2 m`
only, one-dimensional. -/
theorem rank_compactDeRham_subspace (i : Spec (.of (MvPolynomial (Fin n) k)) ⟶ X.left)
    [IsOpenImmersion i]
    (hi : i ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
    (e : Fin m ↪ Fin n) (hZ : IsLocallyClosed Z)
    (h : Z = i '' {z | ∀ a, MvPolynomial.X (e a) ∈ z.asIdeal}) (j : ℤ) :
    Module.rank k ((compactDeRham X hZ j).obj (structureModule X)) =
      if j = n - 2 * m then 1 else 0 :=
  SatakeTheory.rank_compactDeRham_subspace i hi e h hZ j

end Subspace

section Maps

/-- The map of a closed subset to itself is the identity. -/
theorem compactDeRhamMap_self (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z) (h : IsClosed (Z \ Z))
    (j : ℤ) : compactDeRhamMap X hZ hZ' h j = 𝟙 (compactDeRham X hZ j) :=
  SatakeTheory.compactDeRhamMap_self X j hZ' h

/-- The maps of open pieces compose. -/
theorem compactDeRhamMap_comp (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hZ'' : IsClosed Z'')
    (h₁ : IsClosed (Z' \ Z)) (h₂ : IsClosed (Z'' \ Z')) (h : IsClosed (Z'' \ Z)) (hsub : Z ⊆ Z')
    (j : ℤ) :
    compactDeRhamMap X hZ hZ' h₁ j ≫ compactDeRhamMap X hZ'.isLocallyClosed hZ'' h₂ j =
      compactDeRhamMap X hZ hZ'' h j :=
  SatakeTheory.compactDeRhamMap_comp X j hZ hZ' hZ'' h₁ h₂ h fun _ hx => hsub hx.1

variable [IsAlgClosed k]

/-- On a proper variety all cohomology is compactly supported, for holonomic modules. -/
theorem bijective_deRhamRestriction_of_isHolonomic
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hZ : IsClosed Z) (h : Z = Set.univ) (e : ℤ) :
    Function.Bijective ((deRhamRestriction X hZ e).app M) :=
  SatakeTheory.bijective_deRhamRestriction_univ X hM hZ h e

/-- **The long exact sequence** of an open piece `Z` of a closed subset `Z'` and the rest. The map
`r` restricts from `Z'` to the rest. -/
theorem exists_longExactSequence (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
    (hB : IsClosed (Z' \ Z)) (hsub : Z ⊆ Z') :
    ∃ (r : ∀ j, compactDeRham X hZ'.isLocallyClosed j ⟶ compactDeRham X hB.isLocallyClosed j)
      (δ : ∀ j, compactDeRham X hB.isLocallyClosed j ⟶ compactDeRham X hZ (j + 1)), ∀ j,
      deRhamRestriction X hZ' j ≫ r j = deRhamRestriction X hB j ∧ ∀ M,
        Function.Exact ((compactDeRhamMap X hZ hZ' hB j).app M) ((r j).app M) ∧
        Function.Exact ((r j).app M) ((δ j).app M) ∧
        Function.Exact ((δ j).app M) ((compactDeRhamMap X hZ hZ' hB (j + 1)).app M) := by
  obtain ⟨δ, hδ⟩ := SatakeTheory.exists_longExactSequence X hZ hZ' hB hsub
  exact ⟨LanglandsSatake.restrictionToRest X hZ' hB, δ, fun j =>
    ⟨SatakeTheory.deRhamRestriction_comp_restrictionToRest X j hZ' hB, hδ j⟩⟩

end Maps

section ProjectiveLine

variable (k) [IsAlgClosed k] (i : Fin 2)

/-- An affine line in the projective line. -/
abbrev affineChart : Set (projectiveLine k).left := (projectiveLine.chart k i).opensRange

/-- The functions of the projective line have cohomology in the degrees `1` and `-1` only, each
time one-dimensional. -/
theorem finrank_pointPushforward_projectiveLine (e : ℤ) :
    Module.finrank k ((pointPushforward (projectiveLine k) e).obj
      (structureModule (projectiveLine k))) = if e = 1 ∨ e = -1 then 1 else 0 :=
  (LinearEquiv.ofBijective _ (bijective_deRhamRestriction_of_isHolonomic (projectiveLine k)
    isHolonomicDModule_structureModule isClosed_univ rfl e)).finrank_eq.trans
      (SatakeTheory.ProjectiveLine.finrank_compactDeRham_univ k e).2

variable {k i} {Z : Set (projectiveLine k).left}

/-- On the affine line they have compactly supported cohomology in degree `1` only,
one-dimensional. -/
theorem finrank_compactDeRham_affineLine (hZ : IsLocallyClosed Z) (h : Z = affineChart k i)
    (j : ℤ) : Module.finrank k ((compactDeRham (projectiveLine k) hZ j).obj
      (structureModule (projectiveLine k))) = if j = 1 then 1 else 0 := by
  subst h
  exact (SatakeTheory.ProjectiveLine.finrank_compactDeRham_affineLine k i j).2

/-- On the point outside it they have cohomology in degree `-1` only, one-dimensional. -/
theorem finrank_compactDeRham_infinity (hZ : IsLocallyClosed Z) (h : Z = (affineChart k i)ᶜ)
    (j : ℤ) : Module.finrank k ((compactDeRham (projectiveLine k) hZ j).obj
      (structureModule (projectiveLine k))) = if j = -1 then 1 else 0 := by
  subst h
  exact (SatakeTheory.ProjectiveLine.finrank_compactDeRham_point k i j).2

/-- The top class of the projective line is extended by zero from the affine line. -/
theorem bijective_compactDeRhamMap_affineLine (hZ : IsLocallyClosed Z) (h : Z = affineChart k i)
    {Z' : Set (projectiveLine k).left} (hZ' : IsClosed Z') (h' : Z' = Set.univ)
    (hB : IsClosed (Z' \ Z)) : Function.Bijective
      ((compactDeRhamMap (projectiveLine k) hZ hZ' hB 1).app (structureModule _)) := by
  obtain ⟨r, δ, hex⟩ := exists_longExactSequence _ hZ hZ' hB (h' ▸ Set.subset_univ Z)
  have h0 : ∀ {B : Set (projectiveLine k).left} (hB : IsLocallyClosed B), B = (affineChart k i)ᶜ →
      ∀ j ≠ -1, Subsingleton ((compactDeRham (projectiveLine k) hB j).obj (structureModule _)) := by
    rintro _ hB rfl j hj
    obtain ⟨h₁, h₂⟩ := SatakeTheory.ProjectiveLine.finrank_compactDeRham_point k i j
    exact Module.finrank_zero_iff.1 (h₂.trans (if_neg hj))
  replace h0 := h0 hB.isLocallyClosed (by rw [h, h', Set.compl_eq_univ_sdiff])
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (((hex 0).2 _).2.2 x).1 hx
    rw [(h0 0 (by norm_num)).elim z 0, map_zero]
  · exact (((hex 1).2 _).1 y).1 ((h0 1 (by norm_num)).elim _ _)

/-- The lowest class of the projective line restricts to that of the point. -/
theorem bijective_deRhamRestriction_infinity (hZ : IsClosed Z) (h : Z = (affineChart k i)ᶜ) :
    Function.Bijective
      ((deRhamRestriction (projectiveLine k) hZ (-1)).app (structureModule _)) := by
  obtain rfl := h.trans (Set.compl_eq_univ_sdiff _)
  obtain ⟨r, δ, hex⟩ := exists_longExactSequence (projectiveLine k)
    (projectiveLine.chart k i).opensRange.isOpen.isLocallyClosed isClosed_univ hZ
      (Set.subset_univ _)
  have h0 : ∀ j ≠ 1, Subsingleton ((compactDeRham (projectiveLine k)
      (projectiveLine.chart k i).opensRange.isOpen.isLocallyClosed j).obj
        (structureModule _)) := fun j hj => by
    obtain ⟨h₁, h₂⟩ := SatakeTheory.ProjectiveLine.finrank_compactDeRham_affineLine k i j
    exact Module.finrank_zero_iff.1 (h₂.trans (if_neg hj))
  rw [← (hex (-1)).1]
  refine Function.Bijective.comp (g := (r (-1)).app _)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    (bijective_deRhamRestriction_of_isHolonomic _ isHolonomicDModule_structureModule isClosed_univ
      rfl (-1))
  · obtain ⟨z, rfl⟩ := (((hex (-1)).2 _).1 x).1 hx
    rw [(h0 _ (by norm_num)).elim z 0, map_zero]
  · exact (((hex (-1)).2 _).2.1 y).1 ((h0 _ (by norm_num)).elim _ _)

end ProjectiveLine

end

end LanglandsStatement
