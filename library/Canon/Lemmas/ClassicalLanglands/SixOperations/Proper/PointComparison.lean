import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Operations
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointUnit

/-!
# The comparison `f_! ⟶ f_*` at points

For a smooth `f` the counit of the diagonal gives a natural map `M ⟶ f^! f_* M` by base change,
hence `f_! ⟶ f_*`. It is non-zero at the direct image of the point, so invertible there. For any
`f` one composes with the graph, a closed immersion. No compatibility between the isomorphisms
used is needed.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.exists_comparison`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {X Y Z : SmoothVariety k}

instance (X : SmoothVariety k) : Smooth X.obj.hom := X.property.1

instance (X : SmoothVariety k) : IsSeparated X.obj.hom := X.property.2.1

instance (X : SmoothVariety k) : QuasiCompact X.obj.hom := X.property.2.2

instance (f : X ⟶ Y) : IsSeparated (toSchemeHom f) := by
  have : IsSeparated (toSchemeHom f ≫ Y.obj.hom) := by rw [Over.w]; infer_instance
  exact IsSeparated.of_comp _ Y.obj.hom

instance (f : X ⟶ Y) : QuasiCompact (toSchemeHom f) := by
  have : QuasiCompact (toSchemeHom f ≫ Y.obj.hom) := by rw [Over.w]; infer_instance
  exact QuasiCompact.of_comp _ Y.obj.hom

instance (f : X ⟶ Y) : LocallyOfFiniteType (toSchemeHom f) := by
  have : LocallyOfFiniteType (toSchemeHom f ≫ Y.obj.hom) := by rw [Over.w]; infer_instance
  exact locallyOfFiniteType_of_comp _ Y.obj.hom

instance (x : point ⟶ X) : IsClosedImmersion (toSchemeHom x) := by
  have : IsClosedImmersion (toSchemeHom x ≫ X.obj.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact IsClosedImmersion.of_comp _ X.obj.hom

/-- The image of a point. -/
abbrev pointImage (x : point ⟶ X) : X.obj.left :=
  toSchemeHom x (default : (point (k := k)).obj.left)

/-- The map to the point. -/
def toPoint (X : SmoothVariety k) : X ⟶ point :=
  ObjectProperty.homMk (Over.homMk X.obj.hom (Category.comp_id _))

instance (X : SmoothVariety k) : Smooth (toSchemeHom (toPoint X)) := X.property.1

section Pullback

variable (f : X ⟶ Z) [Smooth (toSchemeHom f)] (g : Y ⟶ Z)

/-- The fibre product along a smooth map. -/
def pullbackVariety : SmoothVariety k :=
  ⟨Over.mk (pullback.snd (toSchemeHom f) (toSchemeHom g) ≫ Y.obj.hom),
    inferInstanceAs (Smooth (pullback.snd (toSchemeHom f) (toSchemeHom g) ≫ Y.obj.hom)),
    inferInstanceAs (IsSeparated (pullback.snd (toSchemeHom f) (toSchemeHom g) ≫ Y.obj.hom)),
    inferInstanceAs (QuasiCompact (pullback.snd (toSchemeHom f) (toSchemeHom g) ≫ Y.obj.hom))⟩

/-- Its first projection. -/
def pullbackFst : pullbackVariety f g ⟶ X :=
  ObjectProperty.homMk (Over.homMk (pullback.fst (toSchemeHom f) (toSchemeHom g)) (by
    show pullback.fst (toSchemeHom f) (toSchemeHom g) ≫ X.obj.hom =
      pullback.snd (toSchemeHom f) (toSchemeHom g) ≫ Y.obj.hom
    refine (congrArg (pullback.fst (toSchemeHom f) (toSchemeHom g) ≫ ·) (Over.w f.hom).symm).trans
      ((pullback.condition_assoc Z.obj.hom).trans ?_)
    exact congrArg (pullback.snd (toSchemeHom f) (toSchemeHom g) ≫ ·) (Over.w g.hom)))

/-- Its second projection. -/
def pullbackSnd : pullbackVariety f g ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (pullback.snd (toSchemeHom f) (toSchemeHom g)))

theorem isPullback_pullbackVariety :
    IsPullback (toSchemeHom (pullbackFst f g)) (toSchemeHom (pullbackSnd f g)) (toSchemeHom f)
      (toSchemeHom g) :=
  IsPullback.of_hasPullback _ _

theorem pullback_condition : pullbackFst f g ≫ f = pullbackSnd f g ≫ g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_pullbackVariety f g).w)

instance : Smooth (toSchemeHom (pullbackSnd f g)) :=
  inferInstanceAs (Smooth (pullback.snd (toSchemeHom f) (toSchemeHom g)))

instance [Smooth (toSchemeHom g)] : Smooth (toSchemeHom (pullbackFst f g)) :=
  inferInstanceAs (Smooth (pullback.fst (toSchemeHom f) (toSchemeHom g)))

instance [IsClosedImmersion (toSchemeHom g)] :
    IsClosedImmersion (toSchemeHom (pullbackFst f g)) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst (toSchemeHom f) (toSchemeHom g)))

theorem exists_lift {W : SmoothVariety k} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) :
    ∃ l : W ⟶ pullbackVariety f g, l ≫ pullbackFst f g = a ∧ l ≫ pullbackSnd f g = b := by
  have h' : toSchemeHom a ≫ toSchemeHom f = toSchemeHom b ≫ toSchemeHom g :=
    congrArg toSchemeHom h
  refine ⟨ObjectProperty.homMk (Over.homMk (pullback.lift (toSchemeHom a) (toSchemeHom b) h')
      ((pullback.lift_snd_assoc _ _ h' Y.obj.hom).trans (Over.w b.hom))), ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ h'))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ h'))

end Pullback

/-- A section of a map is a closed immersion. -/
theorem isClosedImmersion_of_comp_eq_id {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    IsClosedImmersion (toSchemeHom f) := by
  have : IsClosedImmersion (toSchemeHom f ≫ toSchemeHom g) := by
    rw [show toSchemeHom f ≫ toSchemeHom g = 𝟙 _ from congrArg toSchemeHom h]
    infer_instance
  exact IsClosedImmersion.of_comp _ (toSchemeHom g)

namespace Operations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

theorem pull_id (X : SmoothVariety k) : Nonempty (O.pull (𝟙 X) ≅ 𝟭 _) := by
  have : IsClosedImmersion (toSchemeHom (𝟙 X)) :=
    inferInstanceAs (IsClosedImmersion (𝟙 X.obj.left))
  exact ⟨((O.bangAdj (𝟙 X)).ofNatIsoLeft ((O.bangIsoPush_of_isClosedImmersion (𝟙 X)).some ≪≫
    (O.push_id X).some)).rightAdjointUniq Adjunction.id⟩

theorem nonempty_pullComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) :
    Nonempty (O.pull g ⋙ O.pull f ≅ O.pull h) :=
  e ▸ O.pullComp f g

theorem nonempty_pushComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) :
    Nonempty (O.push f ⋙ O.push g ≅ O.push h) :=
  e ▸ O.pushComp f g

theorem nonempty_bangComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h) :
    Nonempty (O.bang f ⋙ O.bang g ≅ O.bang h) :=
  e ▸ O.bangComp f g

/-- `f_!` and `f_*` agree on the direct image of a point. -/
theorem nonempty_bang_iso_push_point (f : X ⟶ Y) (x : point ⟶ X) :
    Nonempty (O.push x ⋙ O.bang f ≅ O.push x ⋙ O.push f) :=
  ⟨Functor.isoWhiskerRight (O.bangIsoPush_of_isClosedImmersion x).some.symm _ ≪≫
    (O.bangComp x f).some ≪≫ (O.bangIsoPush_of_isClosedImmersion (x ≫ f)).some ≪≫
    (O.pushComp x f).some.symm⟩

/-- A comparison invertible on the shifts of the constant object at a point is invertible on all
objects there. -/
theorem isIso_app_push_point {F G : H X ⥤ H Y} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated]
    [G.IsTriangulated] (θ : F ⟶ G) (x : point ⟶ X)
    (h : ∀ n : ℤ, IsIso (θ.app ((O.push x).obj (O.unitObject⟦n⟧)))) (N : H point) :
    IsIso (θ.app ((O.push x).obj N)) :=
  let τ : O.push x ⋙ F ⟶ O.push x ⋙ G := Functor.whiskerLeft (O.push x) θ
  (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero (H point) ℤ).app N)).1
    (O.prop_point τ.shiftInvertible h N 0)

/-- The comparison for a smooth map. -/
theorem exists_comparison_of_smooth (f : X ⟶ Y) [Smooth (toSchemeHom f)] :
    ∃ θ : O.bang f ⟶ O.push f, ∀ (x : point ⟶ X) (N : H point),
      IsIso (θ.app ((O.push x).obj N)) := by
  let p₁ := pullbackFst f f
  let p₂ := pullbackSnd f f
  obtain ⟨Δ, hΔ₁, hΔ₂⟩ := exists_lift f f (𝟙 X) (𝟙 X) rfl
  have := isClosedImmersion_of_comp_eq_id hΔ₁
  let adj : O.push Δ ⊣ O.pull Δ :=
    (O.bangAdj Δ).ofNatIsoLeft (O.bangIsoPush_of_isClosedImmersion Δ).some
  let e₁ : O.pull p₁ ⋙ O.pull Δ ≅ 𝟭 _ :=
    (O.nonempty_pullComp_eq Δ p₁ hΔ₁).some ≪≫ (O.pull_id X).some
  let e₂ : O.push Δ ⋙ O.push p₂ ≅ 𝟭 _ :=
    (O.nonempty_pushComp_eq Δ p₂ hΔ₂).some ≪≫ (O.push_id X).some
  let e : 𝟭 (H X) ≅ O.pull p₁ ⋙ O.pull Δ ⋙ O.push Δ ⋙ O.push p₂ :=
    e₁.symm ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (O.pull p₁ ⋙ O.pull Δ) e₂.symm
  let e' : O.pull p₁ ⋙ O.push p₂ ≅ O.push f ⋙ O.pull f :=
    (O.baseChange p₁ p₂ f f (isPullback_pullbackVariety f f)).some.symm
  let η := Adjunction.diagonalUnit adj e e'
  refine ⟨Adjunction.transposeUnit (O.bangAdj f) η, fun x N => O.isIso_app_push_point _ x
    (fun n => ?_) N⟩
  let K := O.unitObject⟦n⟧
  let M := (O.push x).obj K
  by_cases hM : IsZero M
  · exact ⟨0, ((O.bang f).map_isZero hM).eq_of_src _ _, ((O.push f).map_isZero hM).eq_of_src _ _⟩
  -- the fibre of the first projection over the point
  let a := pullbackSnd p₁ x
  let x' := pullbackFst p₁ x
  have hsq : IsPullback (toSchemeHom (x' ≫ p₂)) (toSchemeHom a) (toSchemeHom f)
      (toSchemeHom (x ≫ f)) :=
    (isPullback_pullbackVariety p₁ x).paste_horiz (isPullback_pullbackVariety f f).flip
  have : IsClosedImmersion (toSchemeHom (x' ≫ p₂)) :=
    MorphismProperty.of_isPullback hsq.flip (inferInstanceAs (IsClosedImmersion _))
  have : ((O.push x') ⋙ O.push p₂).Faithful :=
    have := (O.pushFullyFaithful_of_isClosedImmersion (x' ≫ p₂)).faithful
    Functor.Faithful.of_iso (O.pushComp x' p₂).some.symm
  have := (O.pushFullyFaithful_of_isClosedImmersion x').full
  obtain ⟨x'', hx''⟩ := exists_lift p₁ x (x ≫ Δ) (𝟙 point)
    (by rw [Category.assoc, hΔ₁, Category.comp_id, Category.id_comp])
  let eM : (O.pull Δ).obj ((O.pull p₁).obj M) ≅ M := e₁.app M
  have hne : η.app M ≠ 0 := Adjunction.diagonalUnit_app_ne_zero adj e e' (O.push x')
    (A₁ := (O.push x'').obj K) (A₂ := (O.pull a).obj K)
    ((O.nonempty_pushComp_eq x'' x' hx''.1).some.app K ≪≫ ((O.pushComp x Δ).some.app K).symm ≪≫
      (O.push Δ).mapIso eM.symm)
    ((O.baseChange a x' x p₁ (isPullback_pullbackVariety p₁ x).flip).some.app K).symm
    fun h => hM (h.of_iso eM.symm)
  have := (O.pushFullyFaithful_of_isClosedImmersion (x ≫ f)).full
  exact Adjunction.isIso_transposeUnit_app (O.bangAdj f) η hne (O.push (x ≫ f))
    (O.isIso_of_ne_zero n)
    ((((O.nonempty_bang_iso_push_point f x).some.app K) ≪≫ (O.pushComp x f).some.app K).symm)
    ((O.pushComp x f).some.app K).symm

/-- **The comparison at points.** Every map has a natural transformation `f_! ⟶ f_*` invertible
on direct images from points. -/
theorem exists_comparison (f : X ⟶ Y) :
    ∃ θ : O.bang f ⟶ O.push f, ∀ (x : point ⟶ X) (N : H point),
      IsIso (θ.app ((O.push x).obj N)) := by
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint X) (toPoint Y) (𝟙 X) f
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Category.id_comp _).trans (Over.w f.hom).symm)))
  have := isClosedImmersion_of_comp_eq_id hγ₁
  let p := pullbackSnd (toPoint X) (toPoint Y)
  obtain ⟨θ, hθ⟩ := O.exists_comparison_of_smooth p
  let e₁ : O.push γ ⋙ O.bang p ≅ O.bang f :=
    Functor.isoWhiskerRight (O.bangIsoPush_of_isClosedImmersion γ).some.symm _ ≪≫
      (O.nonempty_bangComp_eq γ p hγ₂).some
  let e₂ : O.push γ ⋙ O.push p ≅ O.push f := (O.nonempty_pushComp_eq γ p hγ₂).some
  refine ⟨e₁.inv ≫ Functor.whiskerLeft (O.push γ) θ ≫ e₂.hom, fun x N => ?_⟩
  have : IsIso (θ.app ((O.push γ).obj ((O.push x).obj N))) :=
    (NatTrans.isIso_app_iff_of_iso θ ((O.pushComp x γ).some.app N)).2 (hθ (x ≫ γ) N)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

end Operations

end ClassicalLanglands.ProperComparison
