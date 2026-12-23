import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# The triangle of a section and its complement

Let `s` be a section of a map `p : X ⟶ Y` and `U` an open containing exactly the points outside
`s`. If zero is detected by the extraordinary inverse images at points, then
`s_* s^! M ⟶ M ⟶ j_* j^* M` completes to a distinguished triangle.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.exists_section_triangle`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {X Y : SmoothVariety k}

/-- A point in an open is a point of that open. -/
theorem exists_lift_openInclusion {U : X.obj.left.Opens} (x : point ⟶ X) (hx : pointImage x ∈ U) :
    ∃ x' : point ⟶ restrictOpen X U, x' ≫ openInclusion X U = x := by
  have hsub : Set.range (toSchemeHom x) ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    exact U.range_ι.ge (Subsingleton.elim default p ▸ hx)
  let l : point.obj.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (toSchemeHom x) hsub
  refine ⟨ObjectProperty.homMk (Over.homMk l
    ((IsOpenImmersion.lift_fac_assoc U.ι (toSchemeHom x) hsub X.obj.hom).trans (Over.w x.hom))), ?_⟩
  exact ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (toSchemeHom x) hsub))

/-- The image of a point of an open lies in it. -/
theorem pointImage_comp_openInclusion {U : X.obj.left.Opens} (x : point ⟶ restrictOpen X U) :
    pointImage (x ≫ openInclusion X U) ∈ U :=
  (toSchemeHom x (default : (point (k := k)).obj.left)).2

/-- `s` is a section of `p` and `U` holds exactly the points outside it. -/
structure IsSectionComplement (p : X ⟶ Y) (s : Y ⟶ X) (U : X.obj.left.Opens) : Prop where
  comp : s ≫ p = 𝟙 Y
  notMem (y : point ⟶ Y) : pointImage (y ≫ s) ∉ U
  mem_or (x : point ⟶ X) : pointImage x ∈ U ∨ (x ≫ p) ≫ s = x

theorem IsSectionComplement.isClosedImmersion {p : X ⟶ Y} {s : Y ⟶ X} {U : X.obj.left.Opens}
    (h : IsSectionComplement p s U) : IsClosedImmersion (toSchemeHom s) :=
  isClosedImmersion_of_comp_eq_id h.comp

namespace Operations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

include O in
/-- A variety without points carries only zero objects. -/
theorem isZero_of_isEmpty_point (h : IsEmpty (point ⟶ X)) (M : H X) : IsZero M :=
  O.isZero_of_point M fun x => h.elim x

/-- An extension from an open has no fibre outside it. -/
theorem isZero_pull_push_openInclusion {U : X.obj.left.Opens} (x : point ⟶ X)
    (hx : pointImage x ∉ U) (M : H (restrictOpen X U)) :
    IsZero ((O.pull x).obj ((O.push (openInclusion X U)).obj M)) := by
  refine ((O.push _).map_isZero (O.isZero_of_isEmpty_point ⟨fun z => hx ?_⟩ _)).of_iso
    ((O.baseChange _ _ _ _ (isPullback_restrictHom x U).flip).some.app M)
  have hz : toSchemeHom x ((z ≫ openInclusion point _).hom.left default) ∈ U :=
    pointImage_comp_openInclusion z
  rwa [Subsingleton.elim ((z ≫ openInclusion point _).hom.left default) default] at hz

variable (hpull : ∀ {Z : SmoothVariety k} (M : H Z),
    (∀ x : point ⟶ Z, IsZero ((O.pull x).obj M)) → IsZero M)
  {p : X ⟶ Y} {s : Y ⟶ X} {U : X.obj.left.Opens} (h : IsSectionComplement p s U)

/-- The adjunction of a section. -/
def sectionAdj : O.push s ⊣ O.pull s :=
  haveI := h.isClosedImmersion
  (O.bangAdj s).ofNatIsoLeft (O.bangIsoPush_of_isClosedImmersion s).some

include hpull h in
/-- Zero is detected on the section and on its complement. -/
theorem isZero_of_section_complement {M : H X} (hs : IsZero ((O.pull s).obj M))
    (hU : O.vanishesOn X U M) : IsZero M := by
  refine hpull M fun x => (h.mem_or x).elim (fun hx => ?_) fun hx => ?_
  · obtain ⟨x', rfl⟩ := exists_lift_openInclusion x hx
    exact ((O.pull x').map_isZero hU).of_iso ((O.pullComp x' (openInclusion X U)).some.app M).symm
  · exact ((O.pull (x ≫ p)).map_isZero hs).of_iso
      ((O.nonempty_pullComp_eq _ _ hx).some.app M).symm

include h in
/-- Direct images from the section vanish on its complement. -/
theorem vanishesOn_push_section (Z : H Y) : O.vanishesOn X U ((O.push s).obj Z) :=
  O.vanishesOn_push s <| O.isZero_of_isEmpty_point
    ⟨fun z => h.notMem (z ≫ openInclusion Y _) (pointImage_comp_openInclusion z)⟩ _

include hpull h in
/-- Extensions from the complement have no fibre on the section. -/
theorem isZero_pull_section_push (M : H (restrictOpen X U)) :
    IsZero ((O.pull s).obj ((O.push (openInclusion X U)).obj M)) :=
  hpull _ fun y => (O.isZero_pull_push_openInclusion (y ≫ s) (h.notMem y) M).of_iso
    ((O.pullComp y s).some.app _)

include hpull in
/-- **The triangle of a section and its complement.** -/
theorem exists_section_triangle (M : H X) :
    ∃ d, Triangle.mk ((O.sectionAdj h).counit.app M)
      ((O.openAdj (openInclusion X U)).unit.app M) d ∈ distTriang (H X) := by
  have := h.isClosedImmersion
  have := O.isIso_openAdj_counit (openInclusion X U)
  have : (O.push s).Full := (O.pushFullyFaithful_of_isClosedImmersion s).full
  have : (O.push s).Faithful := (O.pushFullyFaithful_of_isClosedImmersion s).faithful
  obtain ⟨F, f, d, hT⟩ :=
    distinguished_cocone_triangle₁ ((O.openAdj (openInclusion X U)).unit.app M)
  have h₀ : (O.sectionAdj h).counit.app M ≫ (O.openAdj (openInclusion X U)).unit.app M = 0 :=
    ((O.openAdj (openInclusion X U)).homEquiv _ _).symm.injective
      ((O.vanishesOn_push_section h _).eq_of_src _ _)
  obtain ⟨c, hc⟩ : ∃ c : (O.push s).obj ((O.pull s).obj M) ⟶ F,
      (O.sectionAdj h).counit.app M = c ≫ f := Triangle.coyoneda_exact₂ _ hT _ h₀
  have hsf : @IsIso (H Y) _ ((O.pull s).obj F) ((O.pull s).obj M) ((O.pull s).map f) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((O.pull s).map_distinguished _ hT)).1
      (O.isZero_pull_section_push hpull h _)
  have hUF : O.vanishesOn X U F := by
    have : IsIso ((O.pull (openInclusion X U)).map ((O.openAdj (openInclusion X U)).unit.app M) ≫
        (O.openAdj (openInclusion X U)).counit.app ((O.pull (openInclusion X U)).obj M)) := by
      rw [(O.openAdj (openInclusion X U)).left_triangle_components M]
      exact IsIso.id _
    have : IsIso ((O.pull (openInclusion X U)).map
        ((O.openAdj (openInclusion X U)).unit.app M)) :=
      IsIso.of_isIso_comp_right _
        ((O.openAdj (openInclusion X U)).counit.app ((O.pull (openInclusion X U)).obj M))
    exact Triangle.isZero₁_of_isIso₂ _ ((O.pull _).map_distinguished _ hT) this
  have hsc : IsIso ((O.pull s).map c) := by
    have : IsIso ((O.sectionAdj h).unit.app ((O.pull s).obj M) ≫
        (O.pull s).map ((O.sectionAdj h).counit.app M)) := by
      rw [(O.sectionAdj h).right_triangle_components M]
      exact IsIso.id _
    have h₁ : IsIso ((O.pull s).map ((O.sectionAdj h).counit.app M)) :=
      IsIso.of_isIso_comp_left ((O.sectionAdj h).unit.app ((O.pull s).obj M)) _
    have h₂ : IsIso ((O.pull s).map c ≫ (O.pull s).map f) := by
      have e := congrArg (fun t => (O.pull s).map t) hc
      exact ((O.pull s).map_comp c f).symm.trans e.symm ▸ h₁
    exact IsIso.of_isIso_comp_right _ ((O.pull s).map f)
  obtain ⟨C, g, e, hC⟩ := distinguished_cocone_triangle c
  have hc' : @IsIso (H X) _ ((O.push s).obj ((O.pull s).obj M)) F c :=
    (Triangle.isZero₃_iff_isIso₁ _ hC).1
    (O.isZero_of_section_complement hpull h
      (Triangle.isZero₃_of_isIso₁ _ ((O.pull s).map_distinguished _ hC) hsc)
      (Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hC)
        ⟨0, (O.vanishesOn_push_section h _).eq_of_src _ _, hUF.eq_of_src _ _⟩))
  refine ⟨d ≫ (@inv _ _ _ _ c hc')⟦(1 : ℤ)⟧' , isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (@asIso _ _ _ _ c hc') (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · change (O.sectionAdj h).counit.app M ≫ 𝟙 _ = c ≫ f
    rw [← hc]
    exact Category.comp_id _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp d).symm)
    refine (congrArg (d ≫ ·) (((shiftFunctor (H X) (1 : ℤ)).map_comp _ _).symm.trans
      ((congrArg (fun t => t⟦(1 : ℤ)⟧' ) (@IsIso.inv_hom_id _ _ _ _ c hc')).trans
        ((shiftFunctor (H X) (1 : ℤ)).map_id _)))).trans (Category.comp_id d)

end Operations

end ClassicalLanglands.ProperComparison
