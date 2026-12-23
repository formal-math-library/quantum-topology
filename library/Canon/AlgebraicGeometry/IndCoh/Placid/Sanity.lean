import Canon.AlgebraicGeometry.IndCoh.Placid
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.WithTerminal.Basic

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.IndCohPlacidSanity

attribute [local instance] PlacidPresentation.cat

/-- The one-term placid presentation of a scheme of finite type over `S`. -/
noncomputable def trivialPresentation {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [QuasiCompact f] : PlacidPresentation f :=
  haveI : IsConnected (Discrete PUnit.{u + 1}) := IsCofiltered.isConnected _
  { ι := Discrete PUnit.{u + 1}
    D := (Functor.const _).obj X
    toBase := (Functor.const _).map f
    isPlacidSystem := ⟨inferInstance, fun _ => ⟨‹LocallyOfFiniteType f›, ‹QuasiCompact f›⟩,
      fun _ _ _ => ⟨inferInstanceAs (Smooth (𝟙 X)), inferInstanceAs (IsAffineHom (𝟙 X))⟩⟩
    cone := constCone _ X
    isLimit := isLimitConstCone _ X
    iso := Iso.refl _
    comm := fun _ => (Category.id_comp _).trans (Category.id_comp _) }

/-- The identity of a scheme of finite type over `S` is a placid morphism.
Catalogue: rt-def-placid-morphism. -/
theorem isPlacidHom_id {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    IsPlacidHom f f (𝟙 X) :=
  ⟨trivialPresentation f, trivialPresentation f, ⟨
    { idx := id
      map := fun _ => 𝟙 X
      smooth := fun _ => inferInstanceAs (Smooth (𝟙 X))
      surjective := fun _ => inferInstanceAs (Surjective (𝟙 X))
      map_toBase := fun _ => Category.id_comp f
      comm := fun _ => rfl }⟩⟩

/-- A placid morphism of `S`-schemes is a morphism over `S`: `g ≫ f_Y = f_X`.
Catalogue: rt-def-placid-morphism. -/
theorem IsPlacidHom.w {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S} {g : X ⟶ Y}
    (h : IsPlacidHom fX fY g) : g ≫ fY = fX := by
  obtain ⟨P, Q, ⟨d⟩⟩ := h
  have : IsCofiltered Q.ι := Q.isPlacidSystem.1
  obtain ⟨j⟩ := IsCofiltered.nonempty (C := Q.ι)
  have e := d.comm j
  rw [← Q.comm j, ← P.comm (d.idx j), ← d.map_toBase j]
  simp only [← Category.assoc] at e ⊢
  rw [e]

/-- With the one-term presentations, `∅ → Y` for `Y` nonempty does not factor through smooth
coverings: the level map `∅ → Y` is not surjective. This is a statement about the one-term
presentations only, not a non-instance of `IsPlacidHom`: with the padded presentation of `∅`,
`∅ → Y` is placid (`isPlacidHom_emptyTo`).
Catalogue: rt-def-placid-morphism. -/
theorem isEmpty_smoothCoveringFactorization_emptyTo (Y : Scheme.{u}) [Nonempty Y] :
    IsEmpty ((trivialPresentation (Scheme.emptyTo Y)).SmoothCoveringFactorization
      (trivialPresentation (𝟙 Y)) (Scheme.emptyTo Y)) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := (d.surjective ⟨⟨⟩⟩).surj y
  exact PEmpty.elim x

section EmptyPlacid

variable (Y : Scheme.{u})

/-- The two-stage system `∅ → Y` over `WithInitial (Discrete PUnit)`: `star ↦ ∅`,
`of () ↦ Y`. -/
noncomputable def padD : WithInitial (Discrete PUnit.{u + 1}) ⥤ Scheme.{u} :=
  WithInitial.lift ((Functor.const _).obj Y) (fun _ => Scheme.emptyTo Y) (fun _ _ _ => by simp)

local instance : IsEmpty ((padD Y).obj WithInitial.star) := by
  change IsEmpty (∅ : Scheme.{u}); infer_instance

/-- Any morphism out of an empty scheme is an open immersion. -/
lemma isOpenImmersion_of_isEmpty {X Z : Scheme.{u}} [IsEmpty X] (f : X ⟶ Z) :
    IsOpenImmersion f := by
  have h : IsInitial X := (isInitial_iff_isEmpty.mpr inferInstance).some
  have : IsEmpty (⊥ : Z.Opens).toScheme := ⟨fun x => x.2⟩
  rw [h.hom_ext f (h.to _ ≫ (⊥ : Z.Opens).ι)]
  infer_instance

/-- The transitions of `padD` are smooth and affine. -/
lemma padD_map_props {i j : WithInitial (Discrete PUnit.{u + 1})} (f : i ⟶ j) :
    Smooth ((padD Y).map f) ∧ IsAffineHom ((padD Y).map f) := by
  cases i with
  | star =>
    have := isOpenImmersion_of_isEmpty ((padD Y).map f)
    exact ⟨inferInstance, inferInstance⟩
  | of a =>
    cases j with
    | star => exact (f : PEmpty).elim
    | of b =>
      have : (padD Y).map f = 𝟙 Y := rfl
      rw [this]
      exact ⟨inferInstanceAs (Smooth (𝟙 Y)), inferInstanceAs (IsAffineHom (𝟙 Y))⟩

local instance : IsConnected (WithInitial (Discrete PUnit.{u + 1})) :=
  IsCofiltered.isConnected _

/-- Two morphisms out of an empty scheme are equal. -/
lemma hom_ext_of_isEmpty {X Z : Scheme.{u}} [IsEmpty X] (f g : X ⟶ Z) : f = g :=
  (isInitial_iff_isEmpty.mpr inferInstance).some.hom_ext f g

/-- The structure maps `∅ → Y`, `𝟙 Y` of the padded system over `Y`. -/
noncomputable def padToBase : padD Y ⟶ (Functor.const _).obj Y where
  app i := match i with
    | .star => Scheme.emptyTo Y
    | .of _ => 𝟙 Y
  naturality i j f := by
    cases i with
    | star => exact hom_ext_of_isEmpty (X := (padD Y).obj .star) _ _
    | of a =>
      cases j with
      | star => exact (f : PEmpty).elim
      | of b => rfl

/-- The padded placid presentation `∅ = lim (∅ → Y)` of `∅` over `Y`, whose stage `Y`
is nonempty when `Y` is. -/
noncomputable def padPres [LocallyOfFiniteType (𝟙 Y)] [QuasiCompact (𝟙 Y)] :
    PlacidPresentation (Scheme.emptyTo Y) where
  ι := WithInitial (Discrete PUnit.{u + 1})
  D := padD Y
  toBase := padToBase Y
  isPlacidSystem := by
    refine ⟨IsCofiltered.of_isInitial _ WithInitial.starInitial, fun i => ?_,
      fun _ _ f => padD_map_props Y f⟩
    cases i with
    | star =>
      have := isOpenImmersion_of_isEmpty (Scheme.emptyTo Y)
      exact ⟨inferInstanceAs (LocallyOfFiniteType (Scheme.emptyTo Y)),
        inferInstanceAs (QuasiCompact (Scheme.emptyTo Y))⟩
    | of a => exact ⟨‹_›, ‹_›⟩
  cone := _
  isLimit := limitOfDiagramInitial WithInitial.starInitial (padD Y)
  iso := Iso.refl _
  comm _ := hom_ext_of_isEmpty (X := (∅ : Scheme.{u})) _ _

/-- `∅ → Y` is a placid morphism of `Y`-schemes, for every `Y` locally of finite type and
quasi-compact over itself: with the padded presentation `∅ = lim (∅ → Y)` the level map `Y → Y`
is the identity, smooth and surjective, although `∅ → Y` is not surjective. Levelwise
surjectivity excludes `∅ → Y` only at fixed presentations
(`isEmpty_smoothCoveringFactorization_emptyTo`).
Catalogue: rt-def-placid-morphism. -/
theorem isPlacidHom_emptyTo [LocallyOfFiniteType (𝟙 Y)] [QuasiCompact (𝟙 Y)] :
    IsPlacidHom (Scheme.emptyTo Y) (𝟙 Y) (Scheme.emptyTo Y) :=
  ⟨padPres Y, trivialPresentation (𝟙 Y), ⟨
    { idx := fun _ => WithInitial.of ⟨⟨⟩⟩
      map := fun _ => 𝟙 Y
      smooth := fun _ => inferInstanceAs (Smooth (𝟙 Y))
      surjective := fun _ => inferInstanceAs (Surjective (𝟙 Y))
      map_toBase := fun _ => rfl
      comm := fun _ => hom_ext_of_isEmpty (X := (∅ : Scheme.{u})) _ _ }⟩⟩

end EmptyPlacid

/-- An affine scheme of finite type over `S₀` is approximated by itself (one-term system).
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem nonempty_affineApproximation_of_finiteType {S₀ : Scheme.{u}} (T : Over S₀)
    (hT : affineFiniteType S₀ T) : Nonempty (AffineApproximation T) :=
  haveI : IsConnected (Discrete PUnit.{u + 1}) := IsCofiltered.isConnected _
  ⟨{ ι := Discrete PUnit.{u + 1}
     D := (Functor.const _).obj ⟨T, hT⟩
     cone := constCone _ T
     isLimit := isLimitConstCone _ T
     iso := Iso.refl _ }⟩

/-- If the index category has an initial index `i₀`, the approximated scheme is `S_{i₀}`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.nonempty_iso_of_isInitial {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) {i₀ : A.ι} (h : IsInitial i₀) : Nonempty (T ≅ (A.D.obj i₀).obj) :=
  ⟨A.iso.symm ≪≫ A.isLimit.conePointUniqueUpToIso (limitOfDiagramInitial h _)⟩

/-- `IndCoh^!` of a system with an initial index `i₀` is `IndCoh(S_{i₀})`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.nonempty_indCohShriek_iso {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) {i₀ : A.ι} (h : IsInitial i₀)
    (I : (AffineFiniteType S₀)ᵒᵖ ⥤ Type u) :
    Nonempty (A.indCohShriek I ≅ I.obj (op (A.D.obj i₀))) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal h.op _⟩⟩

/-- `IndCoh^!(T)` receives maps from the `IndCoh(S_α)` compatible with the `!`-pullbacks:
`ι_β ∘ f^! = ι_α` for every transition `f : S_β → S_α`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.exists_shriek_compatible_maps {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) (I : (AffineFiniteType S₀)ᵒᵖ ⥤ Type u) :
    ∃ c : ∀ α, I.obj (op (A.D.obj α)) ⟶ A.indCohShriek I,
      ∀ {β α : A.ι} (f : β ⟶ α), I.map (A.D.map f).op ≫ c β = c α :=
  ⟨fun α => colimit.ι (A.D.op ⋙ I) (op α), fun f => colimit.w (A.D.op ⋙ I) f.op⟩

/-- `IndCoh^*` of a system with an initial index `i₀` is `IndCoh(S_{i₀})`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.nonempty_indCohStar_iso {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) {i₀ : A.ι} (h : IsInitial i₀)
    (P : AffineFiniteType S₀ ⥤ Type u) : Nonempty (A.indCohStar P ≅ P.obj (A.D.obj i₀)) :=
  ⟨limit.isoLimitCone ⟨_, limitOfDiagramInitial h _⟩⟩

/-- `IndCoh^*(T)` maps to the `IndCoh(S_α)` compatibly with the pushforwards:
`f_* ∘ p_β = p_α` for every transition `f : S_β → S_α`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.exists_star_compatible_maps {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) (P : AffineFiniteType S₀ ⥤ Type u) :
    ∃ c : ∀ α, A.indCohStar P ⟶ P.obj (A.D.obj α),
      ∀ {β α : A.ι} (f : β ⟶ α), c β ≫ P.map (A.D.map f) = c α :=
  ⟨fun α => limit.π (A.D ⋙ P) α, fun f => limit.w (A.D ⋙ P) f⟩

/-- An approximation of `T` reindexed along an initial functor `F : J ⥤ A.ι` from a small
cofiltered `J` is again an approximation of `T` (the whiskered cone is still a limit cone). -/
noncomputable def AffineApproximation.reindex {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) {J : Type u} [SmallCategory J] [IsCofiltered J] (F : J ⥤ A.ι)
    [F.Initial] : AffineApproximation T where
  ι := J
  D := F ⋙ A.D
  cone := A.cone.whisker F
  isLimit := (Functor.Initial.isLimitWhiskerEquiv F A.cone).symm A.isLimit
  iso := A.iso

/-- `IndCoh^!(T)` does not change when the approximation is reindexed along an initial functor
`F : J ⥤ A.ι` (a cofinal subsystem): `colim_J IndCoh(S_{F j}) ≃ colim_α IndCoh(S_α)`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.nonempty_indCohShriek_reindex_iso {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) {J : Type u} [SmallCategory J] [IsCofiltered J] (F : J ⥤ A.ι)
    [F.Initial] {𝒟 : Type u₁} [Category.{v₁} 𝒟] (I : (AffineFiniteType S₀)ᵒᵖ ⥤ 𝒟)
    [HasColimit (A.D.op ⋙ I)] [HasColimit ((AffineApproximation.reindex A F).D.op ⋙ I)] :
    Nonempty ((AffineApproximation.reindex A F).indCohShriek I ≅ A.indCohShriek I) :=
  ⟨Functor.Final.colimitIso F.op (A.D.op ⋙ I)⟩

/-- `IndCoh^*(T)` does not change when the approximation is reindexed along an initial functor
`F : J ⥤ A.ι` (a cofinal subsystem): `lim_J IndCoh(S_{F j}) ≃ lim_α IndCoh(S_α)`.
Catalogue: rt-def-indcoh-indcoh-affine-schemes-not-finite-type. -/
theorem AffineApproximation.nonempty_indCohStar_reindex_iso {S₀ : Scheme.{u}} {T : Over S₀}
    (A : AffineApproximation T) {J : Type u} [SmallCategory J] [IsCofiltered J] (F : J ⥤ A.ι)
    [F.Initial] {𝒟 : Type u₁} [Category.{v₁} 𝒟] (P : AffineFiniteType S₀ ⥤ 𝒟)
    [HasLimit (A.D ⋙ P)] [HasLimit ((AffineApproximation.reindex A F).D ⋙ P)] :
    Nonempty ((AffineApproximation.reindex A F).indCohStar P ≅ A.indCohStar P) :=
  ⟨Functor.Initial.limitIso F (A.D ⋙ P)⟩

section Shriek

open Pseudofunctor

variable {C : Type u₁} [Category.{v₁} C] (Φ : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, u₂})

/-- `(𝟙 X)^! = 𝟙`.
Catalogue: rt-con-g-map-inf-schemes. -/
theorem PresheafLimit.comap_id (X : Cᵒᵖ ⥤ Type w) : PresheafLimit.comap Φ (𝟙 X) = 𝟭 _ := rfl

/-- `(g ∘ h)^! = h^! ∘ g^!` for `h : X'' → X'`, `g : X' → X`.
Catalogue: rt-con-g-map-inf-schemes. -/
theorem PresheafLimit.comap_comp {X'' X' X : Cᵒᵖ ⥤ Type w} (h : X'' ⟶ X') (g : X' ⟶ X) :
    PresheafLimit.comap Φ (h ≫ g) = PresheafLimit.comap Φ g ⋙ PresheafLimit.comap Φ h := rfl

/-- `(𝟙 T).op.toLoc` is the identity of `LocallyDiscrete Cᵒᵖ`. -/
lemma opToLoc_id (T : C) : (𝟙 T).op.toLoc = 𝟙 (LocallyDiscrete.mk (op T)) := rfl

variable {Φ} in
/-- For `f : T → S` and points `y ∈ X(S)`, `y' = f^* y ∈ X(T)`, the comparison maps of
`M ∈ IndCoh(X)` give `M(T, y') ≅ f^! M(S, y)`. -/
def pointIso {X : Cᵒᵖ ⥤ Type w} (M : Φ.PresheafLimit X) {T S : C} (f : T ⟶ S)
    {y : X.obj (op S)} {y' : X.obj (op T)} (h : X.map f.op y = y') :
    M.obj T y' ≅ (Φ.map f.op.toLoc).toFunctor.obj (M.obj S y) where
  hom := (Φ.mapId' (𝟙 T).op.toLoc (opToLoc_id T)).inv.toNatTrans.app _ ≫
    M.hom (𝟙 T) f (y₁ := y') (y₂ := y) (by simp [h])
  inv := M.hom f (𝟙 T) (y₁ := y) (y₂ := y') (by simp [h]) ≫
    (Φ.mapId' (𝟙 T).op.toLoc (opToLoc_id T)).hom.toNatTrans.app _
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (M.hom _ _ _), M.hom_comp, M.hom_self, Category.id_comp,
      ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
    rfl
  inv_hom_id := by
    rw [Category.assoc, ← Cat.Hom₂.comp_app_assoc, Iso.hom_inv_id, Cat.Hom₂.id_app,
      Category.id_comp, M.hom_comp, M.hom_self]

variable {Φ} in
/-- `pointIso` is natural in `M`. -/
lemma pointIso_hom_naturality {X : Cᵒᵖ ⥤ Type w} {M N : Φ.PresheafLimit X} (ψ : M ⟶ N)
    {T S : C} (f : T ⟶ S) {y : X.obj (op S)} {y' : X.obj (op T)} (h : X.map f.op y = y') :
    ψ.hom T y' ≫ (pointIso N f h).hom =
      (pointIso M f h).hom ≫ (Φ.map f.op.toLoc).toFunctor.map (ψ.hom S y) := by
  simp only [pointIso, Category.assoc]
  rw [← PresheafLimit.Hom.comm, ← Category.assoc, ← Φ.mapId'_inv_naturality, Category.assoc]

/-- Evaluation `IndCoh(X) → IndCoh(S)` at a point `y ∈ X(S)`. -/
def evalAt (X : Cᵒᵖ ⥤ Type w) (S : C) (y : X.obj (op S)) :
    Φ.PresheafLimit X ⥤ Φ.obj (.mk (op S)) where
  obj M := M.obj S y
  map ψ := ψ.hom S y

/-- For a point `x : Z → X` of a prestack (`x ∈ X(Z)`), `x^! : IndCoh(X) → IndCoh(Z)`, read at the
tautological point `𝟙 Z`, is the projection `F ↦ F_{Z,x}` of the limit (2.1).
Catalogue: rt-con-g-map-inf-schemes. -/
theorem PresheafLimit.nonempty_comap_yonedaEquiv_symm_iso {X : Cᵒᵖ ⥤ Type v₁} {Z : C}
    (x : X.obj (op Z)) :
    Nonempty (PresheafLimit.comap Φ (yonedaEquiv.symm x) ⋙ evalAt Φ (yoneda.obj Z) Z (𝟙 Z) ≅
      evalAt Φ X Z x) :=
  ⟨NatIso.ofComponents
    (fun M => pointIso M (𝟙 Z) (y := x) rfl ≪≫
      (Cat.Hom.toNatIso (Φ.mapId' (𝟙 Z).op.toLoc (opToLoc_id Z))).app _)
    (fun {M N} ψ => by
      change ψ.hom Z _ ≫ (pointIso N (𝟙 Z) (y := x) rfl).hom ≫ _ =
        ((pointIso M (𝟙 Z) (y := x) rfl).hom ≫ _) ≫ ψ.hom Z x
      rw [reassoc_of% (pointIso_hom_naturality ψ (𝟙 Z) (y := x) rfl), Category.assoc]
      exact congrArg (_ ≫ ·) (Φ.mapId'_hom_naturality _ (opToLoc_id Z) _))⟩

/-- For a map of schemes `φ : Z' → Z`, `g^!` along `φ` is the scheme `!`-pullback `Φ(φ)`, read
through the evaluations `IndCoh(X) → IndCoh(Z)` at the tautological points `𝟙 Z`, `𝟙 Z'`.
Catalogue: rt-con-g-map-inf-schemes. -/
theorem PresheafLimit.nonempty_comap_yoneda_map_iso {Z' Z : C} (φ : Z' ⟶ Z) :
    Nonempty (PresheafLimit.comap Φ (yoneda.map φ) ⋙ evalAt Φ (yoneda.obj Z') Z' (𝟙 Z') ≅
      evalAt Φ (yoneda.obj Z) Z (𝟙 Z) ⋙ (Φ.map φ.op.toLoc).toFunctor) :=
  ⟨NatIso.ofComponents (fun M => pointIso M φ (by simp))
    (fun ψ => pointIso_hom_naturality ψ φ _)⟩

end Shriek

section PullbackCompatibility

variable {𝒳 : Type u₁} {𝒴 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒴]

/-- For the trivial square (`g_X`, `g_Y` identities, base change the identity), (5.5) is the
identity of `f^!`.
Catalogue: rt-con-pullback-compatibility-natural-transformation-between-pullba. -/
theorem pullbackCompatibilityMap_id {L : 𝒳 ⥤ 𝒴} {R : 𝒴 ⥤ 𝒳} (adj : L ⊣ R) :
    pullbackCompatibilityMap adj adj (L.leftUnitor ≪≫ L.rightUnitor.symm) =
      R.rightUnitor.hom ≫ R.leftUnitor.inv := by
  ext F
  simp [pullbackCompatibilityMap]

/-- The transpose of (5.5) under `(f₁)_* ⊣ f₁^!` is `g_Y^*(ε₂) ∘ β`:
`(f₁)_*((5.5)_F) ≫ ε₁ = β_{f₂^! F} ≫ g_Y^*(ε₂,F)`.
Catalogue: rt-con-pullback-compatibility-natural-transformation-between-pullba. -/
theorem pullbackCompatibilityMap_transpose {𝒳₂ : Type u₁} {𝒴₂ : Type u₂} {𝒳₁ : Type u}
    {𝒴₁ : Type u} [Category.{v₁} 𝒳₂] [Category.{v₂} 𝒴₂] [Category.{u} 𝒳₁] [Category.{u} 𝒴₁]
    {push₂ : 𝒳₂ ⥤ 𝒴₂} {shriek₂ : 𝒴₂ ⥤ 𝒳₂} {push₁ : 𝒳₁ ⥤ 𝒴₁} {shriek₁ : 𝒴₁ ⥤ 𝒳₁}
    {starX : 𝒳₂ ⥤ 𝒳₁} {starY : 𝒴₂ ⥤ 𝒴₁} (adj₂ : push₂ ⊣ shriek₂) (adj₁ : push₁ ⊣ shriek₁)
    (β : starX ⋙ push₁ ≅ push₂ ⋙ starY) (F : 𝒴₂) :
    push₁.map ((pullbackCompatibilityMap adj₂ adj₁ β).app F) ≫ adj₁.counit.app (starY.obj F) =
      β.hom.app (shriek₂.obj F) ≫ starY.map (adj₂.counit.app F) :=
  mateEquiv_counit adj₂ adj₁ _ F

end PullbackCompatibility

end AlgebraicGeometry.IndCohPlacidSanity

