import Canon.Lemmas.ComplementaryLemmas.DolbeaultPoint.TrivialBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame

/-!
# The Dolbeault moduli space of a point

Let `X` be the spectrum of an algebraically closed field `k ⊆ ℂ` and let `n` be positive. A family
of Higgs bundles of rank `n` on `X` over `T` is a vector bundle of rank `n` on `T`. It is locally
trivial, so `M_Dol` is a point.

## Main results

* `ComplementaryLemmas.DolbeaultPoint.space`: the Dolbeault moduli space of a point.
-/

open CategoryTheory Limits AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge

noncomputable section

namespace ComplementaryLemmas.DolbeaultPoint

open HilbertDataPoint (data sections)

variable {k : Type} [Field k] {n : ℕ}

/-- A locally free sheaf on a point has a frame. -/
theorem exists_isFrame {E : (Spec (.of k)).Modules} (hE : E.IsLocallyFreeOfRank n) :
    ∃ e : Fin n → Γ(E, ⊤), IsFrame E e := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hE default
  obtain rfl : U = ⊤ := U.eq_bot_or_top.resolve_left fun h => (h ▸ hx : default ∈ (⊥ : Opens _))
  exact ⟨e, he⟩

/-- A sheaf with a frame of global sections is locally free. -/
theorem isLocallyFreeOfRank {Y : Scheme.{0}} {F : Y.Modules}
    (hF : ∃ e : Fin n → Γ(F, ⊤), IsFrame F e) : F.IsLocallyFreeOfRank n :=
  have ⟨e, he⟩ := hF
  Modules.isLocallyFreeOfRank_of_frames fun _ => ⟨⊤, e, trivial, fun W hW => he W hW⟩

/-- If a map lands in an open set over which a vector bundle has a frame, then the inverse image of
the bundle has a frame. -/
theorem exists_isFrame_pullback {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) {F : Y.Modules}
    (hF : F.IsLocallyFreeOfRank n) {U : Y.Opens} {e : Fin n → Γ(F, U)} (he : IsFrame F e)
    (hg : g ⁻¹ᵁ U = ⊤) : ∃ e : Fin n → Γ((Modules.pullback g).obj F, ⊤), IsFrame _ e := by
  have := hF.isVectorBundle.isQuasicoherent
  have h : ∃ e : Fin n → Γ((Modules.pullback g).obj F, g ⁻¹ᵁ U), IsFrame _ e :=
    ⟨_, he.pullback g⟩
  rwa [hg] at h

/-- The product of a scheme with the point is the scheme. -/
instance (T : Over (Spec (.of (data k).baseField))) :
    IsIso (pullback.fst T.hom (data k).structureMorphism) :=
  have : IsIso (data k).structureMorphism := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  inferInstance

/-- Families on a point are pulled back if their sheaves are. -/
theorem isPullback_iff {T T' : Over (Spec (.of (data k).baseField))}
    (E' : HiggsFamily (data k) n T') (h : T' ⟶ T) (E : HiggsFamily (data k) n T) :
    E'.IsPullback h E ↔
      Nonempty ((Modules.pullback ((Over.pullback (data k).structureMorphism).map h).left).obj
        E.sheaf ≅ E'.sheaf) :=
  isInverseImage_iff (surjective_inverseImageAdjunct _) _ _ _

variable [Algebra k ℂ]

/-- The trivial Higgs bundle of rank `n`, as a bundle that `M_Dol` parametrises. -/
def object (hn : 0 < n) : (Spec (.of k)).DolbeaultObject (data k) n :=
  ⟨trivialBundle k n, isLocallyFreeOfRank (exists_isFrame_freeSheaf n),
    isSemiharmonic_trivialBundle hn⟩

/-- The family of Higgs bundles with Higgs field zero that a trivial bundle gives. -/
def family (hn : 0 < n) (T : Over (Spec (.of (data k).baseField))) (hT : LocallyOfFiniteType T.hom)
    (F : ((Over.pullback (data k).structureMorphism).obj T).left.Modules)
    (hF : ∃ e : Fin n → Γ(F, ⊤), IsFrame F e) : (Spec (.of k)).DolbeaultFamily (data k) n where
  base := T
  locallyOfFiniteType := hT
  family :=
    { sheaf := F
      isLocallyFreeOfRank := isLocallyFreeOfRank hF
      field := 0
      integrable _ _ _ _ := zero_comp.trans zero_comp.symm }
  exists_member t := by
    obtain ⟨e, he⟩ := hF
    obtain ⟨_, h⟩ := exists_isFrame_pullback (pullback.lift (f := T.hom)
      (g := (data k).structureMorphism) ((data k).structureMorphism ≫ t.left) (𝟙 _) (by
        rw [Category.assoc, Over.w t]
        exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (isLocallyFreeOfRank ⟨e, he⟩) he rfl
    obtain ⟨_, h'⟩ := exists_isFrame_freeSheaf (k := k) n
    exact ⟨object hn, (isInverseImage_iff surjective_baseFieldToPresheaf _ _ _).2
      (nonempty_iso_of_isFrame h h')⟩

/-- The maps given by families agree with those to the point, followed by the point of the trivial
bundle: a vector bundle is locally trivial. -/
theorem eq_comp_of_compatible (hn : 0 < n) {N : Over (Spec (.of (data k).baseField))}
    (r : ∀ E : (Spec (.of k)).DolbeaultFamily (data k) n, E.base ⟶ N)
    (hr : ∀ {E' E : (Spec (.of k)).DolbeaultFamily (data k) n} (h : E'.base ⟶ E.base),
      E'.family.IsPullback h E.family → r E' = h ≫ r E)
    (E₀ E : (Spec (.of k)).DolbeaultFamily (data k) n) (q : E.base ⟶ E₀.base)
    (hE₀ : ∃ e : Fin n → Γ(E₀.family.sheaf, ⊤), IsFrame _ e) : r E = q ≫ r E₀ := by
  have key (x : E.base.left) : ∃ U : E.base.left.Opens, x ∈ U ∧
      U.ι ≫ (r E).left = U.ι ≫ (q ≫ r E₀).left := by
    let p := pullback.fst E.base.hom (data k).structureMorphism
    obtain ⟨W, hx, e, he⟩ := exists_frame_fin E.family.isLocallyFreeOfRank (inv p x)
    let U := inv p ⁻¹ᵁ W
    let h : Over.mk (U.ι ≫ E.base.hom) ⟶ E.base := Over.homMk U.ι
    let g := ((Over.pullback (data k).structureMorphism).map h).left
    have hg : g ⁻¹ᵁ W = ⊤ := by
      have hW : W = p ⁻¹ᵁ U := by
        rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id, Scheme.Hom.id_preimage]
      have hp : g ≫ p = pullback.fst (U.ι ≫ E.base.hom) (data k).structureMorphism ≫ U.ι :=
        pullback.lift_fst _ _ _
      rw [hW, ← Scheme.Hom.comp_preimage, hp, Scheme.Hom.comp_preimage,
        Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    have := E.locallyOfFiniteType
    have hF := exists_isFrame_pullback g E.family.isLocallyFreeOfRank he hg
    let E' := family hn (Over.mk (U.ι ≫ E.base.hom))
      (inferInstanceAs (LocallyOfFiniteType (U.ι ≫ E.base.hom))) _ hF
    have h1 : r E' = h ≫ r E :=
      hr (E' := E') (E := E) h ((isPullback_iff E'.family h E.family).2 ⟨Iso.refl _⟩)
    have h2 : r E' = (h ≫ q) ≫ r E₀ := hr (E' := E') (h ≫ q) ((isPullback_iff _ _ _).2 (by
      obtain ⟨e₀, he₀⟩ := hE₀
      obtain ⟨_, h₀⟩ := exists_isFrame_pullback
        ((Over.pullback (data k).structureMorphism).map (h ≫ q)).left
        E₀.family.isLocallyFreeOfRank he₀ rfl
      obtain ⟨_, hF⟩ := hF
      exact nonempty_iso_of_isFrame h₀ hF))
    exact ⟨U, hx, congrArg CommaMorphism.left (h1.symm.trans (h2.trans (Category.assoc _ _ _)))⟩
  exact Over.OverMorphism.ext (hom_ext_of_forall _ _ key)

/-- The base field of the point is `k`. -/
instance [IsAlgClosed k] : IsAlgClosed (data k).baseField := ‹IsAlgClosed k›

/-- **The Dolbeault moduli space of a point** is a point. -/
def space [IsAlgClosed k] (hn : 0 < n) : (Spec (.of k)).DolbeaultModuliSpace (data k) n where
  space := Over.mk (𝟙 _)
  classify E := Over.mkIdTerminal.from E.base
  classify_pullback _ _ := Over.mkIdTerminal.hom_ext _ _
  universal N r hr := by
    obtain ⟨e, he⟩ := ChernCharacter.exists_isFrame_of_iso (Iso.refl (SheafOfModules.free
      (R := ((Over.pullback (data k).structureMorphism).obj
        (Over.mk (𝟙 (Spec (.of (data k).baseField))))).left.ringCatSheaf) (Fin n)))
    let E₀ := family hn (Over.mk (𝟙 (Spec (.of (data k).baseField))))
      (inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))) _ ⟨e, he⟩
    refine ⟨r E₀, fun E => (eq_comp_of_compatible hn r hr E₀ E _ ⟨e, he⟩).symm, fun v hv => ?_⟩
    rw [← hv E₀]
    exact ((congrArg (· ≫ v) (Over.mkIdTerminal.hom_ext _ (𝟙 _))).trans (Category.id_comp v)).symm
  point _ := 𝟙 _
  classify_member _ _ _ _ := Over.mkIdTerminal.hom_ext _ _
  exists_polystable x :=
    ⟨object hn, isPolystable_trivialBundle hn, Over.mkIdTerminal.hom_ext _ _⟩
  point_eq_iff E F _ _ := by
    obtain ⟨_, hE⟩ := exists_isFrame E.2.1
    obtain ⟨_, hF⟩ := exists_isFrame F.2.1
    obtain ⟨i⟩ := nonempty_iso_of_isFrame hE hF
    exact ⟨fun _ => ⟨i, hom_kaehlerTwist_eq _ _⟩, fun _ => rfl⟩
  point_eq_of_shortExact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl

end ComplementaryLemmas.DolbeaultPoint
