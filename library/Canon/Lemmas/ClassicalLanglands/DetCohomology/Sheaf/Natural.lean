import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.BaseChangeMap

/-!
# Naturality and transitivity of base change of determinants of cohomology

Base change maps commute with isomorphisms of modules and compose along composable maps of bases.

## Main statements

* `AlgebraicGeometry.DetCohomology.isDetBaseChange_natural`.
* `AlgebraicGeometry.DetCohomology.isDetBaseChange_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {Y Z : Scheme.{u}}

/-- The unit of the pullback adjunction gives the pulled back sections. -/
theorem unit_app_eq_pullbackSection (g : Y ⟶ Z) (M : Z.Modules) (U : Z.Opens) (x : Γ(M, U)) :
    ((pullbackPushforwardAdjunction g).unit.app M).app U x =
      pullbackSectionHom g M (le_refl (g ⁻¹ᵁ U)) x :=
  (res_self _).symm

/-- Two inverse images in turn and the inverse image along the composite. -/
def pullbackCompCongrIso {W : Scheme.{u}} {g₁ : W ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : W ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) (M : Z.Modules) :
    (pullback g₁).obj ((pullback g₂).obj M) ≅ (pullback g₃).obj M :=
  (pullbackComp g₁ g₂).app M ≪≫ (pullbackCongr e).app M

/-- The identification along a composite, written with the two comparison maps. -/
theorem pullbackCompCongrIso_hom {W Y Z : Scheme.{u}} {g₁ : W ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : W ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) (M : Z.Modules) :
    (pullbackCompCongrIso e M).hom =
      (pullbackComp g₁ g₂).hom.app M ≫ (pullbackCongr e).hom.app M := by
  subst e
  rfl

/-- The inverse image along a map equal to the identity. -/
def pullbackIdCongrIso {g : Y ⟶ Y} (e : g = 𝟙 Y) (M : Y.Modules) : (pullback g).obj M ≅ M :=
  (pullbackCongr e).app M ≪≫ (pullbackId Y).app M

/-- The identification along an identity, written with the two comparison maps. -/
theorem pullbackIdCongrIso_hom {g : Y ⟶ Y} (e : g = 𝟙 Y) (M : Y.Modules) :
    (pullbackIdCongrIso e M).hom = (pullbackCongr e).hom.app M ≫ (pullbackId Y).hom.app M := by
  rw [pullbackIdCongrIso, Iso.trans_hom, Iso.app_hom, Iso.app_hom]

/-- The value of an isomorphism on a section, from the values of two factors. -/
theorem hom_app_eq_of_eq_comp {X : Scheme.{u}} {A B C : X.Modules} (t : A ≅ C) {f : A ⟶ B}
    {g : B ⟶ C} (h : t.hom = f ≫ g) {V : X.Opens} {x : Γ(A, V)} {y : Γ(B, V)} {z : Γ(C, V)}
    (hf : f.app V x = y) (hg : g.app V y = z) : t.hom.app V x = z := by
  subst hf hg
  rw [h]
  rfl

/-- Pulled back sections under the identification of two inverse images in turn with the inverse
image along the composite. -/
theorem pullbackCompCongr_app_pullbackSection {W : Scheme.{u}} {g₁ : W ⟶ Y} {g₂ : Y ⟶ Z}
    {g₃ : W ⟶ Z} (e : g₁ ≫ g₂ = g₃) (M : Z.Modules) {U : Z.Opens} {V : Y.Opens} {V' : W.Opens}
    (h₂ : V ≤ g₂ ⁻¹ᵁ U) (h₁ : V' ≤ g₁ ⁻¹ᵁ V) (h₃ : V' ≤ g₃ ⁻¹ᵁ U) (x : Γ(M, U)) :
    (pullbackCompCongrIso e M).hom.app V'
        (pullbackSectionHom g₁ ((Modules.pullback g₂).obj M) h₁ (pullbackSectionHom g₂ M h₂ x)) =
      pullbackSectionHom g₃ M h₃ x :=
  hom_app_eq_of_eq_comp (pullbackCompCongrIso e M)
    (by simp -implicitDefEqProofs only [pullbackCompCongrIso, Iso.trans_hom, Iso.app_hom])
    (pullbackComp_hom_pullbackSection g₁ g₂ M h₂ h₁ x)
    (pullbackCongr_hom_pullbackSection (g₁ ≫ g₂) e M _ x)

end Scheme.Modules

namespace DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' S'' : Over (Spec (.of k))} {E E' : (Total f S).Modules}

/-- The image of a frame pulled back is the pullback of the image. -/
theorem Frame.map_pullback (φ : S' ⟶ S) (χ : E ⟶ E') {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (a : Frame E V) :
    (a.map χ).pullback φ h =
      (a.pullback φ h).map ((Scheme.Modules.pullback (totalMap f φ)).map χ) :=
  Frame.ext rfl rfl HEq.rfl
    (heq_of_eq (funext fun _ => funext fun _ =>
      (Scheme.Modules.pullbackSection_naturality χ _ _).symm))
    (heq_of_eq (funext fun _ => funext₂ fun _ _ =>
      (Scheme.Modules.pullbackSection_naturality χ _ _).symm))

/-- Base change maps commute with isomorphisms of modules. -/
theorem isDetBaseChange_natural (φ : S' ⟶ S) (e : E ≅ E')
    (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))
    (hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
    (hE' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E' V))
    (hp' : ∀ (V : S.left.affineOpens) (a : Resolution E' V) (V' : S'.left.affineOpens)
      (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    {β' : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E') ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E')}
    (hβ : IsDetBaseChange φ E β) (hβ' : IsDetBaseChange φ E' β') :
    (Scheme.Modules.pullback φ.left).map (detCohomologyMap e) ≫ β' =
      β ≫ detCohomologyMap ((Scheme.Modules.pullback (totalMap f φ)).mapIso e) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction φ.left
  apply (adj.homEquiv _ _).injective
  refine ((adj.homEquiv_naturality_left _ _).trans ?_).trans
    (adj.homEquiv_naturality_right _ _).symm
  rw [(isDetBaseChange_iff hE' φ hp' β').1 hβ', (isDetBaseChange_iff hE φ hp β).1 hβ]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext ω
  refine (IsPullbackSection.eq_pullbackSections hE' φ hp'
    (η := mapSections ((Scheme.Modules.pullback (totalMap f φ)).mapIso e) (φ.left ⁻¹ᵁ U)
      (pullbackSections hE φ hp (show sections E U from ω)))
    fun V hV V' h a b δ hd => ?_).symm
  refine isPullbackSection_pullbackSections hE φ hp (show sections E U from ω) V hV V' h
    (a.map e.symm) (b.map ((Scheme.Modules.pullback (totalMap f φ)).mapIso e).symm) δ ?_
  show IsTransition ((a.toFrame.map e.inv).pullback φ h)
    (b.toFrame.map ((Scheme.Modules.pullback (totalMap f φ)).map e.inv)) δ
  rw [Frame.map_pullback]
  exact hd.map _

/-- The map `X × S'' → X × S` of a composite is the composite of the maps. -/
theorem totalMap_comp_totalMap (ψ : S'' ⟶ S') (φ : S' ⟶ S) :
    totalMap f ψ ≫ totalMap f φ = totalMap f (ψ ≫ φ) := by
  refine pullback.hom_ext ?_ ?_ <;> simp only [totalMap, Category.assoc]
  · erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
  · erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]

variable (ψ : S'' ⟶ S') (φ : S' ⟶ S)

variable (E) in
/-- Two pullbacks in turn and the pullback along the composite. -/
abbrev pullbackTotalIso :
    (Scheme.Modules.pullback (totalMap f ψ)).obj
        ((Scheme.Modules.pullback (totalMap f φ)).obj E) ≅
      (Scheme.Modules.pullback (totalMap f (ψ ≫ φ))).obj E :=
  Scheme.Modules.pullbackCompCongrIso (totalMap_comp_totalMap ψ φ) E

/-- Two pullbacks of a frame in turn, under a map that matches the pulled back sections, are
the pullback along the composite. -/
theorem Frame.pullback_pullback_map
    (χ : (Scheme.Modules.pullback (totalMap f ψ)).obj
        ((Scheme.Modules.pullback (totalMap f φ)).obj E) ⟶
      (Scheme.Modules.pullback (totalMap f (ψ ≫ φ))).obj E)
    {V : S.left.Opens} {V' : S'.left.Opens} {V'' : S''.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (h' : V'' ≤ ψ.left ⁻¹ᵁ V')
    (hχ : ∀ (U : X.Opens) (m : Γ(E, box f S U V)),
      χ.app (box f S'' U V'') (pullbackSection ψ h' (pullbackSection φ h m)) =
        pullbackSection (ψ ≫ φ) (h'.trans (ψ.left.preimage_mono h)) m)
    (a : Frame E V) : ((a.pullback φ h).pullback ψ h').map χ =
      a.pullback (ψ ≫ φ) (h'.trans (ψ.left.preimage_mono h)) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun i j => ?_))
    (heq_of_eq (funext fun i => funext fun U => hχ _ _))
    (heq_of_eq (funext fun j => funext₂ fun U U' => hχ _ _))
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE ψ.left φ.left V V' V'' h h')
    (a.d i j)

/-- Pulling a frame back twice is pulling it back along the composite. -/
theorem Frame.pullback_pullback {V : S.left.Opens} {V' : S'.left.Opens} {V'' : S''.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) (h' : V'' ≤ ψ.left ⁻¹ᵁ V') (a : Frame E V) :
    ((a.pullback φ h).pullback ψ h').map (pullbackTotalIso E ψ φ).hom =
      a.pullback (ψ ≫ φ) (h'.trans (ψ.left.preimage_mono h)) := by
  refine Frame.pullback_pullback_map ψ φ _ h h' (fun U m => ?_) a
  rw [← pullbackSectionHom_apply, ← pullbackSectionHom_apply,
    ← pullbackSectionHom_apply, pullbackSectionHom, pullbackSectionHom, pullbackSectionHom]
  exact Scheme.Modules.pullbackCompCongr_app_pullbackSection (g₁ := totalMap f ψ)
    (g₂ := totalMap f φ) (g₃ := totalMap f (ψ ≫ φ)) (U := box f S U V) (V := box f S' U V')
    (V' := box f S'' U V'') (totalMap_comp_totalMap ψ φ) E (box_le_preimage_totalMap φ U h)
    (box_le_preimage_totalMap ψ U h')
    (box_le_preimage_totalMap (ψ ≫ φ) U (h'.trans (ψ.left.preimage_mono h))) m

variable (hE : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V))
  (hp : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (a.toFrame.pullback φ h).IsQuasiIso)
  (hp₂ : ∀ (V : S.left.affineOpens) (a : Resolution E V) (V' : S''.left.affineOpens)
    (h : V'.1 ≤ (ψ ≫ φ).left ⁻¹ᵁ V.1), (a.toFrame.pullback (ψ ≫ φ) h).IsQuasiIso)

include hp in
/-- The pullback of a pullback is the pullback along the composite. -/
theorem isPullbackSection_comp {U : S.left.Opens} {ω : sections E U}
    {η : sections ((Scheme.Modules.pullback (totalMap f φ)).obj E) (φ.left ⁻¹ᵁ U)}
    {θ : sections ((Scheme.Modules.pullback (totalMap f ψ)).obj
      ((Scheme.Modules.pullback (totalMap f φ)).obj E)) (ψ.left ⁻¹ᵁ (φ.left ⁻¹ᵁ U))}
    (hη : IsPullbackSection φ ω η) (hθ : IsPullbackSection ψ η θ) :
    IsPullbackSection (ψ ≫ φ) ω
      (mapSections (pullbackTotalIso E ψ φ) ((ψ ≫ φ).left ⁻¹ᵁ U) θ) := by
  intro V hV V'' h a b δ hd
  let e := pullbackTotalIso E ψ φ
  show θ.1 ⟨V'', h.trans fun _ hx => hV hx⟩ (b.map e.symm) =
    δ * (ψ ≫ φ).left.appLE V.1 V''.1 h (ω.1 ⟨V, hV⟩ a)
  -- it is enough to compare near each point, over an affine open of the middle base
  choose W' hW' W'' hxW'' hle'' hW'V hW''W' using fun x : V''.1 =>
    show ∃ (W' : S'.left.Opens) (_ : IsAffineOpen W') (W'' : S''.left.affineOpens),
        x.1 ∈ W''.1 ∧ W''.1 ≤ V''.1 ∧ W' ≤ φ.left ⁻¹ᵁ V.1 ∧ W''.1 ≤ ψ.left ⁻¹ᵁ W' by
      obtain ⟨W', hW', hxW', hle'⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
        (show ψ.left x.1 ∈ φ.left ⁻¹ᵁ V.1 from h x.2)
      obtain ⟨W'', hW'', hxW'', hle''⟩ := Opens.isBasis_iff_nbhd.1 S''.left.isBasis_affineOpens
        (show x.1 ∈ V''.1 ⊓ ψ.left ⁻¹ᵁ W' from ⟨x.2, hxW'⟩)
      exact ⟨W', hW', ⟨W'', hW''⟩, hxW'', hle''.trans inf_le_left, hle',
        hle''.trans inf_le_right⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨S''.left.presheaf, S''.left.IsSheaf⟩
    (fun x => (W'' x).1) V''.1 (fun x => homOfLE (hle'' x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW'' ⟨x, hx⟩⟩) _ _ fun x => ?_
  show resFun (hle'' x) _ = resFun (hle'' x) _
  let a₁ : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) ⟨W' x, hW' x⟩ :=
    a.pullback φ (hp V a) ⟨W' x, hW' x⟩ (hW'V x)
  have hd' : IsTransition (a₁.toFrame.pullback ψ (hW''W' x))
      ((b.map e.symm).restrict (hle'' x)).toFrame (resFun (hle'' x) δ) := by
    have t := ((hd.restrict (hle'' x)).map e.inv)
    rw [Frame.pullback_restrict] at t
    have e' := Frame.pullback_pullback ψ φ (hW'V x) (hW''W' x) a.toFrame
    rw [← e'] at t
    have hid : ∀ c : Frame ((Scheme.Modules.pullback (totalMap f ψ)).obj
        ((Scheme.Modules.pullback (totalMap f φ)).obj E)) (W'' x).1,
        (c.map e.hom).map e.inv = c := fun c =>
      Frame.ext rfl rfl HEq.rfl (heq_of_eq (funext fun i => mapCochain₀_hom_inv e.symm _))
        (heq_of_eq (funext fun j => mapCochain₁_hom_inv e.symm _))
    rw [hid] at t
    show IsTransition _ ((b.toFrame.map e.inv).restrict (hle'' x)) _
    rw [Frame.map_restrict]
    exact t
  have hW'U : W' x ≤ φ.left ⁻¹ᵁ U := (hW'V x).trans (φ.left.preimage_mono hV)
  rw [θ.2.1 V'' (W'' x) _ (hle'' x), map_mul,
    hθ ⟨W' x, hW' x⟩ hW'U (W'' x) (hW''W' x) a₁ _ _ hd',
    IsPullbackSection.apply φ hη hV (hW'V x) a a₁ rfl]
  refine congrArg (_ * ·) ?_
  refine (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE ψ.left φ.left V.1 (W' x) (W'' x).1 (hW'V x) (hW''W' x)) _).trans ?_
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (ψ ≫ φ).left h (homOfLE (hle'' x)).op) _).symm

include hE hp hp₂ in
/-- Base change maps compose along composable maps of bases. -/
theorem isDetBaseChange_comp
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    {β₁ : (Scheme.Modules.pullback ψ.left).obj
        (detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)) ⟶
      detCohomology f S'' ((Scheme.Modules.pullback (totalMap f ψ)).obj
        ((Scheme.Modules.pullback (totalMap f φ)).obj E))}
    {β₂ : (Scheme.Modules.pullback (ψ ≫ φ).left).obj (detCohomology f S E) ⟶
      detCohomology f S'' ((Scheme.Modules.pullback (totalMap f (ψ ≫ φ))).obj E)}
    (hβ : IsDetBaseChange φ E β)
    (hβ₁ : IsDetBaseChange ψ ((Scheme.Modules.pullback (totalMap f φ)).obj E) β₁)
    (hβ₂ : IsDetBaseChange (ψ ≫ φ) E β₂) :
    (Scheme.Modules.pullbackComp ψ.left φ.left).hom.app (detCohomology f S E) ≫ β₂ =
      (Scheme.Modules.pullback ψ.left).map β ≫ β₁ ≫
        detCohomologyMap (pullbackTotalIso E ψ φ) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction ψ.left).homEquiv _ _).injective
  apply ((Scheme.Modules.pullbackPushforwardAdjunction φ.left).homEquiv _ _).injective
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext ω
  let sec := ((Scheme.Modules.pullbackPushforwardAdjunction φ.left).unit.app
    (detCohomology f S E)).app U ω
  let secψ := ((Scheme.Modules.pullbackPushforwardAdjunction ψ.left).unit.app
    ((Scheme.Modules.pullback φ.left).obj (detCohomology f S E))).app _ sec
  have nat := ConcreteCategory.congr_hom (congrArg (fun θ => θ.app (φ.left ⁻¹ᵁ U))
    ((Scheme.Modules.pullbackPushforwardAdjunction ψ.left).unit.naturality β)) sec
  show β₂.app _ (((Scheme.Modules.pullbackComp ψ.left φ.left).hom.app _).app _ secψ) =
    (detCohomologyMap (pullbackTotalIso E ψ φ)).app _ (β₁.app _
      (((Scheme.Modules.pullback ψ.left).map β).app _ secψ))
  have hθ := isPullbackSection_comp ψ φ hp (hβ U ω)
    (hβ₁ (φ.left ⁻¹ᵁ U) (β.app (φ.left ⁻¹ᵁ U) sec))
  have e := ((hθ.eq_pullbackSections hE (ψ ≫ φ) hp₂).trans
    (IsPullbackSection.eq_pullbackSections hE (ψ ≫ φ) hp₂ (hβ₂ U ω)).symm).symm
  refine Eq.trans ?_ (e.trans ?_)
  · refine congrArg (β₂.app _) ?_
    refine (congrArg (((Scheme.Modules.pullbackComp ψ.left φ.left).hom.app _).app _) ?_).trans
      ((Scheme.Modules.pullbackComp_hom_pullbackSection ψ.left φ.left (detCohomology f S E)
        (le_refl (φ.left ⁻¹ᵁ U)) (le_refl (ψ.left ⁻¹ᵁ (φ.left ⁻¹ᵁ U))) ω).trans
        (Scheme.Modules.unit_app_eq_pullbackSection (ψ.left ≫ φ.left) _ U ω).symm)
    exact (congrArg (((Scheme.Modules.pullbackPushforwardAdjunction ψ.left).unit.app _).app _)
      (Scheme.Modules.unit_app_eq_pullbackSection φ.left _ U ω)).trans
      (Scheme.Modules.unit_app_eq_pullbackSection ψ.left _ _ _)
  · exact congrArg (fun z => (detCohomologyMap (pullbackTotalIso E ψ φ)).app _ (β₁.app _ z)) nat

end DetCohomology

end AlgebraicGeometry
