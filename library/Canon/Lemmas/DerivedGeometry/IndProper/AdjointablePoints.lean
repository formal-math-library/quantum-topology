import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.IndProper.PointChange
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences

/-!
# Invariance of universal left adjointability

Universal arrows at a point, kept by all changes by affine prestacks, pass through squares of
equivalences of sheaves.  So they do not see a pointwise equivalence of sources, they descend
from a base change to a composite point, and they pass along paths of points.

## Main results

* `DerivedGeometry.Prestack.HasKeptUniversalArrows f t`: universal arrows at one point.
* `DerivedGeometry.Prestack.hasKeptUniversalArrows_comp_iff`: pointwise equivalences of sources.
* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_comp_iff_of_isEquivalence`: maps of
  sources which give equivalences of sheaves.
* `DerivedGeometry.Prestack.HasKeptUniversalArrows.of_snd`: composite points.
* `DerivedGeometry.Prestack.HasKeptUniversalArrows.of_path`: paths of points.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Transfer

variable {S T S₁ T₁ : Prestack k} {a : S ⟶ T} {a₁ : S₁ ⟶ T₁} {κ : S₁ ⟶ S} {ι : T₁ ⟶ T}
  [(sheafPullback κ).IsEquivalence] [(sheafPullback ι).IsEquivalence]

/-- An arrow that a square keeps when the square over equivalences keeps another one. -/
def KeptAlong {M : qcohHo.obj (op S)} {N : qcohHo.obj (op T)} (η : M ⟶ (sheafPullback a).obj N)
    {M₁ : qcohHo.obj (op S₁)} {N₁ : qcohHo.obj (op T₁)}
    (η₁ : M₁ ⟶ (sheafPullback a₁).obj N₁) : Prop :=
  ∀ (S' T' S₁' T₁' : Prestack k) (v : S' ⟶ S) (a' : S' ⟶ T') (w : T' ⟶ T) (v₁ : S₁' ⟶ S₁)
    (a₁' : S₁' ⟶ T₁') (w₁ : T₁' ⟶ T₁) (κ' : S₁' ⟶ S') (ι' : T₁' ⟶ T')
    (_ : (sheafPullback κ').IsEquivalence) (_ : (sheafPullback ι').IsEquivalence)
    (h : v ≫ a = a' ≫ w) (h₁ : v₁ ≫ a₁ = a₁' ≫ w₁), κ' ≫ a' = a₁' ≫ ι' →
      κ' ≫ v = v₁ ≫ κ → ι' ≫ w = w₁ ≫ ι → (IsKeptUniversal h η ↔ IsKeptUniversal h₁ η₁)

/-- Universal arrows upstairs give universal arrows downstairs, kept by the same squares. -/
theorem exists_universalArrow_of_equivalence_left (hκ : κ ≫ a = a₁ ≫ ι)
    (M₁ : qcohHo.obj (op S₁)) {N : qcohHo.obj (op T)}
    {η : (sheafPullback κ).objPreimage M₁ ⟶ (sheafPullback a).obj N}
    (hη : (sheafPullback a).IsUniversalArrowTo η) :
    ∃ η₁ : M₁ ⟶ (sheafPullback a₁).obj ((sheafPullback ι).obj N),
      (sheafPullback a₁).IsUniversalArrowTo η₁ ∧ KeptAlong (κ := κ) (ι := ι) η η₁ := by
  let e := (sheafPullback κ).objObjPreimageIso M₁
  refine ⟨e.inv ≫ (sheafPullback κ).map η ≫
      eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square hκ) N),
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_congr_iff (sheafPullback_square hκ) η).2 hη),
    fun S' T' S₁' T₁' v a' w v₁ a₁' w₁ κ' ι' _ _ h h₁ hκ' hv hw => ?_⟩
  exact (isKeptUniversal_cube_iff h h₁ hκ hκ' hv hw η).symm.trans
    (Functor.IsUniversalArrowTo.map_precomp_iff (sheafPullback_square h₁) _ _).symm

/-- Universal arrows downstairs give universal arrows upstairs, kept by the same squares. -/
theorem exists_universalArrow_of_equivalence_right (hκ : κ ≫ a = a₁ ≫ ι)
    (M : qcohHo.obj (op S)) {N₁ : qcohHo.obj (op T₁)}
    {η₁ : (sheafPullback κ).obj M ⟶ (sheafPullback a₁).obj N₁}
    (hη₁ : (sheafPullback a₁).IsUniversalArrowTo η₁) :
    ∃ (N : qcohHo.obj (op T)) (η : M ⟶ (sheafPullback a).obj N),
      (sheafPullback a).IsUniversalArrowTo η ∧ KeptAlong (κ := κ) (ι := ι) η η₁ := by
  obtain ⟨N, η, i, hη, e⟩ :=
    Functor.IsUniversalArrowTo.exists_of_map (sheafPullback_square hκ) hη₁
  refine ⟨N, η, hη, fun S' T' S₁' T₁' v a' w v₁ a₁' w₁ κ' ι' _ _ h h₁ hκ' hv hw => ?_⟩
  rw [← isKeptUniversal_cube_iff h h₁ hκ hκ' hv hw η, e]
  exact Functor.IsUniversalArrowTo.map_postcomp_iff (sheafPullback_square h₁) i.hom η₁

end Transfer

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  {X U V W : Prestack k}

/-- Every sheaf over the point `t` has a universal arrow which all changes of `t` by affine
prestacks keep universal. -/
def HasKeptUniversalArrows (f : X ⟶ V) (t : U ⟶ V) : Prop :=
  ∀ M : qcohHo.obj (op (fibreProduct f t)), ∃ (N : qcohHo.obj (op (pathReplacement t)))
    (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement f t)).obj N),
    (sheafPullback (fibreProduct.toPathReplacement f t)).IsUniversalArrowTo η ∧
      ∀ (A' : (animatedAlgebras k) _⦋0⦌) (r : Spec A' ⟶ U) (t' : Spec A' ⟶ V) (h : r ≫ t = t'),
        IsKeptUniversal (toPathReplacement_mapRight f r h).symm η

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Universal left adjointability, point by point. -/
theorem isUniversallyLeftAdjointable_iff_forall {f : X ⟶ V} :
    IsUniversallyLeftAdjointable f ↔
      ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V), HasKeptUniversalArrows f t :=
  isUniversallyLeftAdjointable_iff

/-- Pullback along an identity is an equivalence. -/
instance isEquivalence_sheafPullback_id (T : Prestack k) :
    (sheafPullback (𝟙 T)).IsEquivalence := by
  rw [sheafPullback, op_id, qcohHo.map_id]
  exact inferInstanceAs (𝟭 _).IsEquivalence

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **A map of sources whose pullback is an equivalence of sheaves over every point does not
change universal arrows.** -/
theorem hasKeptUniversalArrows_comp_iff_of_isEquivalence {a : X ⟶ W} {g : W ⟶ V}
    (ha : ∀ {T : Prestack k} (t : T ⟶ V),
      (sheafPullback (fibreProduct.mapLeft (g := t) (f := a ≫ g) a rfl)).IsEquivalence)
    (t : U ⟶ V) : HasKeptUniversalArrows (a ≫ g) t ↔ HasKeptUniversalArrows g t := by
  have := ha t
  have sq : ∀ {U : Prestack k} (t : U ⟶ V),
      fibreProduct.mapLeft a rfl ≫ fibreProduct.toPathReplacement g t =
        fibreProduct.toPathReplacement (a ≫ g) t ≫ 𝟙 _ := fun t => by
    rw [fibreProduct.mapLeft_toPathReplacement, Category.comp_id]
  have hw : ∀ {A' : (animatedAlgebras k) _⦋0⦌} (r : Spec A' ⟶ U) {t'} (h : r ≫ t = t'),
      𝟙 _ ≫ fibreProduct.mapRight (𝟙 V) r h = fibreProduct.mapRight (𝟙 V) r h ≫ 𝟙 _ :=
    by intro A' r t' h; rw [Category.id_comp, Category.comp_id]
  refine ⟨fun H M => ?_, fun H M₁ => ?_⟩
  · obtain ⟨N₁, η₁, hη₁, hk⟩ := H ((sheafPullback (fibreProduct.mapLeft a rfl)).obj M)
    obtain ⟨N, η, hη, hc⟩ := exists_universalArrow_of_equivalence_right (sq t) M hη₁
    refine ⟨N, η, hη, fun A' r t' h => (hc _ _ _ _ _ _ _ _ _ _ _ _
      (ha t') (isEquivalence_sheafPullback_id _) _
      (toPathReplacement_mapRight (a ≫ g) r h).symm (sq t')
      (fibreProduct.mapLeft_mapRight a g r h) (hw r h)).2 (hk A' r t' h)⟩
  · obtain ⟨N, η, hη, hk⟩ := H ((sheafPullback (fibreProduct.mapLeft (g := t) (f := a ≫ g) a
      rfl)).objPreimage M₁)
    obtain ⟨η₁, hη₁, hc⟩ := exists_universalArrow_of_equivalence_left (sq t) M₁ hη
    refine ⟨_, η₁, hη₁, fun A' r t' h => (hc _ _ _ _ _ _ _ _ _ _ _ _
      (ha t') (isEquivalence_sheafPullback_id _)
      (toPathReplacement_mapRight g r h).symm _ (sq t')
      (fibreProduct.mapLeft_mapRight a g r h) (hw r h)).1 (hk A' r t' h)⟩

/-- **A pointwise equivalence of sources does not change universal arrows.** -/
theorem hasKeptUniversalArrows_comp_iff {a : X ⟶ W} (ha : IsPointwiseEquivalence a)
    (g : W ⟶ V) (t : U ⟶ V) :
    HasKeptUniversalArrows (a ≫ g) t ↔ HasKeptUniversalArrows g t :=
  hasKeptUniversalArrows_comp_iff_of_isEquivalence
    (fun t => ha.isEquivalence_qcohHo_map_mapLeft g t) t

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **A map of sources whose pullback is an equivalence of sheaves over every point does not
change universal left adjointability.** -/
theorem isUniversallyLeftAdjointable_comp_iff_of_isEquivalence {a : X ⟶ W} {g : W ⟶ V}
    {f : X ⟶ V} (hf : a ≫ g = f)
    (ha : ∀ {T : Prestack k} (t : T ⟶ V),
      (sheafPullback (fibreProduct.mapLeft (g := t) a hf)).IsEquivalence) :
    IsUniversallyLeftAdjointable f ↔ IsUniversallyLeftAdjointable g := by
  subst hf
  simp only [isUniversallyLeftAdjointable_iff_forall,
    hasKeptUniversalArrows_comp_iff_of_isEquivalence ha]

/-- **Universal arrows of a base change are those at the composite point.** -/
theorem HasKeptUniversalArrows.of_snd {f : X ⟶ V} {g : W ⟶ V} {t : U ⟶ W}
    (H : HasKeptUniversalArrows (fibreProduct.snd f g) t) :
    HasKeptUniversalArrows f (t ≫ g) := by
  intro M₁
  have := isEquivalence_qcohHo_map_pasteSnd f g t
  have := isEquivalence_qcohHo_map_snd_incl g t
  obtain ⟨N, η, hη, hk⟩ := H ((sheafPullback (fibreProduct.pasteSnd f g t)).objPreimage M₁)
  obtain ⟨η₁, hη₁, hc⟩ := exists_universalArrow_of_equivalence_left
    (fibreProduct.pasteSnd_toPathReplacement f g t) M₁ hη
  refine ⟨_, η₁, hη₁, fun A' r t' h => ?_⟩
  have h' : r ≫ t ≫ g = t' := h
  subst h'
  have hr : r ≫ t ≫ g = (r ≫ t) ≫ g := (Category.assoc _ _ _).symm
  have key : ∀ (t' : Spec A' ⟶ V) (e : t' = (r ≫ t) ≫ g) (h : r ≫ t ≫ g = t'),
      IsKeptUniversal (toPathReplacement_mapRight f r h).symm η₁ := by
    rintro t' rfl h
    exact (hc _ _ _ _ _ _ _ _ _ _ _ _ (isEquivalence_qcohHo_map_pasteSnd f g (r ≫ t))
      (isEquivalence_qcohHo_map_snd_incl g (r ≫ t))
      (toPathReplacement_mapRight (fibreProduct.snd f g) r rfl).symm _
      (fibreProduct.pasteSnd_toPathReplacement f g (r ≫ t))
      (fibreProduct.pasteSnd_mapRight f g r rfl h)
      (fibreProduct.snd_incl_mapRight g r rfl h)).1 (hk A' r _ rfl)
  exact key _ hr rfl

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Changes of the second factor in a commutative square commute. -/
theorem mapRight_square {U₁ U₂ U₃ U₄ : Prestack k} (f : X ⟶ V) {g₁ : U₁ ⟶ V} {g₂ : U₂ ⟶ V}
    {g₃ : U₃ ⟶ V} {g₄ : U₄ ⟶ V} {a : U₁ ⟶ U₂} {b : U₂ ⟶ U₄} {c : U₁ ⟶ U₃} {d : U₃ ⟶ U₄}
    (ha : a ≫ g₂ = g₁) (hb : b ≫ g₄ = g₂) (hc : c ≫ g₃ = g₁) (hd : d ≫ g₄ = g₃)
    (e : a ≫ b = c ≫ d) :
    fibreProduct.mapRight f a ha ≫ fibreProduct.mapRight f b hb =
      fibreProduct.mapRight f c hc ≫ fibreProduct.mapRight f d hd := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · simp [fibreProduct.mapRight_fst]
  · simp [fibreProduct.mapRight_snd, fibreProduct.mapRight_snd_assoc, e]
  · simp [fibreProduct.mapRight_path]

/-- A section of a trivial fibration of points gives equivalent sheaves on fibre products. -/
theorem isEquivalence_sheafPullback_mapRight_of_section {T S : Prestack k} (f : X ⟶ V)
    {g : S ⟶ V} {g' : T ⟶ V} (s : T ⟶ S) (h : s ≫ g = g') {p : S ⟶ T} (hs : s ≫ p = 𝟙 T)
    (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.hom.left) :
    (sheafPullback (fibreProduct.mapRight f s h)).IsEquivalence := by
  subst h
  exact isEquivalence_qcohHo_map_mapRight_of_section f g s p hs hp

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- A change of the point lifts a section of the end of paths. -/
theorem exists_section_mapRight {S : Prestack k} {t' : U ⟶ V} (ι : U ⟶ pathReplacement t')
    (hι : ι ≫ fibreProduct.snd (𝟙 V) t' = 𝟙 U) (r : S ⟶ U) :
    ∃ ι' : S ⟶ pathReplacement (r ≫ t'), ι' ≫ fibreProduct.snd (𝟙 V) (r ≫ t') = 𝟙 S ∧
      ι' ≫ fibreProduct.mapRight (𝟙 V) r rfl = r ≫ ι := by
  have sq := fibreProduct.isPullback_mapRight_snd (𝟙 V) t' r
  have w : (r ≫ ι).hom.left ≫ (fibreProduct.snd (𝟙 V) t').hom.left =
      (𝟙 S : S ⟶ S).hom.left ≫ r.hom.left :=
    fibreProduct.left_congr (show (r ≫ ι) ≫ fibreProduct.snd (𝟙 V) t' = 𝟙 S ≫ r by
      rw [Category.assoc, hι, Category.comp_id, Category.id_comp])
  refine ⟨ObjectProperty.homMk (Over.homMk (sq.lift _ _ w) ?_), ?_, ?_⟩
  · exact ((congrArg (sq.lift _ _ w ≫ ·) (Over.w (fibreProduct.snd (𝟙 V) (r ≫ t')).hom).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.obj.hom) (sq.lift_snd _ _ w)))).trans
      (Category.id_comp _)
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ w))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_fst _ _ w))

/-- **Universal arrows pass along paths of points.** -/
theorem HasKeptUniversalArrows.of_path {f : X ⟶ V} {t t' : U ⟶ V} (H : HasKeptUniversalArrows f t')
    (ι : U ⟶ pathReplacement t') (hι₀ : ι ≫ pathReplacement.proj t' = t)
    (hι₁ : ι ≫ fibreProduct.snd (𝟙 V) t' = 𝟙 U) : HasKeptUniversalArrows f t := by
  intro M
  let τ := pathReplacement.proj t'
  have hi : pathReplacement.incl t' ≫ τ = t' := pathReplacement.incl_proj t'
  have hp := InfinityCat.pathFibreProduct.trivialFibrations_snd_id t'.hom V.property
  have := isEquivalence_sheafPullback_mapRight_of_section f ι hι₀ hι₁ hp
  have := isEquivalence_sheafPullback_mapRight_of_section (𝟙 V) ι hι₀ hι₁ hp
  have := isEquivalence_sheafPullback_mapRight_of_section f _ hi (pathReplacement.incl_snd t') hp
  have := isEquivalence_sheafPullback_mapRight_of_section (𝟙 V) _ hi
    (pathReplacement.incl_snd t') hp
  obtain ⟨N₁, η₁, hη₁, hk⟩ := H ((sheafPullback (fibreProduct.mapRight f _ hi)).obj
    ((sheafPullback (fibreProduct.mapRight f ι hι₀)).objPreimage M))
  obtain ⟨N, η, hη, hc⟩ := exists_universalArrow_of_equivalence_right
    (toPathReplacement_mapRight f (pathReplacement.incl t') hi).symm _ hη₁
  obtain ⟨η₂, hη₂, hc₂⟩ := exists_universalArrow_of_equivalence_left
    (toPathReplacement_mapRight f ι hι₀).symm M hη
  refine ⟨_, η₂, hη₂, fun A' r t₁ h => ?_⟩
  obtain ⟨ι', hι₁', hι'⟩ := exists_section_mapRight ι hι₁ r
  let ρ : pathReplacement (r ≫ t') ⟶ pathReplacement t' := fibreProduct.mapRight (𝟙 V) r rfl
  have hρ : ρ ≫ τ = pathReplacement.proj (r ≫ t') := fibreProduct.mapRight_fst _ _
  have hi' : pathReplacement.incl (r ≫ t') ≫ pathReplacement.proj (r ≫ t') = r ≫ t' :=
    pathReplacement.incl_proj _
  have hι₀' : ι' ≫ pathReplacement.proj (r ≫ t') = t₁ := by
    rw [← hρ, reassoc_of% hι', hι₀, h]
  have hp' := InfinityCat.pathFibreProduct.trivialFibrations_snd_id (r ≫ t').hom V.property
  have e := fibreProduct.incl_mapRight (t := t') (r := r) rfl
  refine (hc₂ _ _ _ _ _ _ _ _ _ _ _ _
    (isEquivalence_sheafPullback_mapRight_of_section f ι' hι₀' hι₁' hp')
    (isEquivalence_sheafPullback_mapRight_of_section (𝟙 V) ι' hι₀' hι₁' hp')
    (toPathReplacement_mapRight f ρ hρ).symm _ (toPathReplacement_mapRight f ι' hι₀').symm
    (mapRight_square f hι₀' hρ h hι₀ hι') (mapRight_square (𝟙 V) hι₀' hρ h hι₀ hι')).1 ?_
  exact (hc _ _ _ _ _ _ _ _ _ _ _ _
    (isEquivalence_sheafPullback_mapRight_of_section f _ hi' (pathReplacement.incl_snd _) hp')
    (isEquivalence_sheafPullback_mapRight_of_section (𝟙 V) _ hi' (pathReplacement.incl_snd _) hp')
    _ _ (toPathReplacement_mapRight f _ hi').symm
    (mapRight_square f hi' hρ rfl hi e) (mapRight_square (𝟙 V) hi' hρ rfl hi e)).2
    (hk A' r _ rfl)

end DerivedGeometry.Prestack

end
