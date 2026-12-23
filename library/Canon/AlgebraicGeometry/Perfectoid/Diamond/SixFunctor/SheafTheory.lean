import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.StableLift
import Canon.CategoryTheory.Monoidal.Picard

universe w u v u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory ComplementaryLemmas

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C) (sm : CohomologicalSmoothness C)

/-- A theory of sheaves on the presheaves of categories `X` on `Perf` (in the source the small
v-stacks, with `D(X) = D_ét(X, Λ)`): categories `D(X)` with the pullbacks `f^*`, their right
adjoints `Rf_*`, the extensions by zero `j_!` from open sub-v-sheaves, left adjoint to `j^*`, and
`Rg^!` for every smooth chart `g` (separated and cohomologically smooth, from a locally spatial
diamond). `Rg^!` is the right adjoint of `Rg_! = Rp_* j_!`, for every way `g = p ∘ j` to write `g`
as an open immersion followed by a proper map (`nonempty_adj_shriek`).
Left out: that `D(X)` is the étale derived category, base change, the projection formula, and the
coherence of the comparison isomorphisms `pullbackId`, `pullbackComp` and `shriekComp`. A chart that
is nowhere an open part of a proper map is bound by `shriekComp` alone.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.1.
Catalogue: nt-def-dualizing-complex-for-a-cohomologically-smooth-map-of-artin. -/
structure SheafTheory (D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂) [∀ X, Category.{v₂} (D X)] where
  /-- The pullback `f^*`. -/
  pullback {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : D Y ⥤ D X
  /-- `𝟙^* ≅ 𝟙`. -/
  pullbackId (X : Cᵒᵖ ⥤ Cat.{v, v}) : pullback (𝟙 X) ≅ 𝟭 _
  /-- `(g ∘ f)^* ≅ f^* g^*`. -/
  pullbackComp {X Y Z : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f
  /-- The pushforward `Rf_*`. -/
  pushforward {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : D X ⥤ D Y
  /-- `Rf_*` is right adjoint to `f^*`. -/
  adj {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) : pullback f ⊣ pushforward f
  /-- The extension by zero `j_!` from an open `j : U ⊆ F`. -/
  extZero {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) (hU : P.IsOpenSubfunctor U) :
    D (U.toFunctor ⋙ typeToCat) ⥤ D (F ⋙ typeToCat)
  /-- `j_!` is left adjoint to `j^*`. -/
  extZeroAdj {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F) (hU : P.IsOpenSubfunctor U) :
    extZero U hU ⊣ pullback (Functor.whiskerRight U.ι typeToCat)
  /-- `A ↦ j_!(A|_U)`, functorial in the open `U ⊆ F`. -/
  supported (F : Cᵒᵖ ⥤ Type v) :
    ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)) ⥤
      (D (F ⋙ typeToCat) ⥤ D (F ⋙ typeToCat))
  /-- The value of `supported` at `U` is `j_! j^*`. -/
  supportedIso {F : Cᵒᵖ ⥤ Type v}
    (U : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))) :
    (supported F).obj U ≅
      pullback (Functor.whiskerRight U.obj.ι typeToCat) ⋙ extZero U.obj U.property
  /-- For `U ⊆ U'`, `j_! j^* → j'_! j'^*` is the map over the counits to the identity. -/
  supported_map {F : Cᵒᵖ ⥤ Type v}
    {U U' : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))} (h : U ⟶ U') :
    (supported F).map h ≫ (supportedIso U').hom ≫ (extZeroAdj U'.obj U'.property).counit =
      (supportedIso U).hom ≫ (extZeroAdj U.obj U.property).counit
  /-- The exceptional pullback `Rg^!` along a smooth chart `g : V → Y`. -/
  shriek {V : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (g : V ⋙ typeToCat ⟶ Y) :
    P.IsSmoothChart sm g → (D Y ⥤ D (V ⋙ typeToCat))
  /-- `R(g ∘ h)^! ≅ Rh^! Rg^!`. -/
  shriekComp {V'' V : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (h : V'' ⋙ typeToCat ⟶ V ⋙ typeToCat)
    (g : V ⋙ typeToCat ⟶ Y) (g'' : V'' ⋙ typeToCat ⟶ Y) (e : h ≫ g = g'')
    (hh : P.IsSmoothChart sm h) (hg : P.IsSmoothChart sm g) (hg'' : P.IsSmoothChart sm g'') :
    shriek g'' hg'' ≅ shriek g hg ⋙ shriek h hh
  /-- `Rg^!` is right adjoint to `Rg_! = Rp_* j_!`, for an open `j : O ⊆ W` and a proper `p : W → Y`
  with `g = p ∘ j`. The default proof is for the theories in which all these functors are
  identities. -/
  nonempty_adj_shriek {W : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : W ⋙ typeToCat ⟶ Y)
    (O : Subfunctor W) (hO : P.IsOpenSubfunctor O)
    (hg : P.IsSmoothChart sm (Functor.whiskerRight O.ι typeToCat ≫ p)) :
    (∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t)) →
      Nonempty (extZero O hO ⋙ pushforward p ⊣ shriek _ hg) := by
    exact fun _ _ _ _ _ => ⟨Adjunction.id⟩

variable {P sm} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

/-- `A ↦ Rβ_*(j_!(A|_U))` for a map `β : F → Y`, functorial in the open `j : U ⊆ F`. -/
def _root_.ComplementaryLemmas.pushforwardSupported (T : P.SheafTheory sm D) {F : Cᵒᵖ ⥤ Type v}
    {Y : Cᵒᵖ ⥤ Cat.{v, v}} (β : F ⋙ typeToCat ⟶ Y) :
    ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)) ⥤ D (F ⋙ typeToCat) ⥤ D Y :=
  T.supported F ⋙ (Functor.whiskeringRight _ _ _).obj (T.pushforward β)

section Monoidal

variable [∀ X, MonoidalCategory (D X)]

/-- The dualizing complex `Rf^!Λ` of a cohomologically smooth map `f : Y → X`: an invertible object
with isomorphisms `Rg^!(Rf^!Λ) ≅ R(f ∘ g)^!Λ`, for the smooth charts `g` of `Y` for which `f ∘ g` is
a smooth chart of `X`, compatible with the maps of charts.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.13.
Catalogue: nt-def-dualizing-complex-for-a-cohomologically-smooth-map-of-artin. -/
structure DualizingComplex [∀ X, SymmetricCategory (D X)] (T : P.SheafTheory sm D)
    {Y X : Cᵒᵖ ⥤ Cat.{v, v}} (f : Y ⟶ X) (hf : P.IsCohomologicallySmooth sm f) where
  /-- `Rf^!Λ`. -/
  obj : D Y
  isInvertible_obj : IsInvertible obj
  /-- `Rg^!(Rf^!Λ) ≅ R(f ∘ g)^!Λ`. -/
  iso {V : Cᵒᵖ ⥤ Type v} (g : V ⋙ typeToCat ⟶ Y) (hg : P.IsSmoothChart sm g)
    (hgf : P.IsSmoothChart sm (g ≫ f)) : (T.shriek g hg).obj obj ≅ (T.shriek (g ≫ f) hgf).obj (𝟙_ _)
  iso_comp {V'' V : Cᵒᵖ ⥤ Type v} (h : V'' ⋙ typeToCat ⟶ V ⋙ typeToCat) (g : V ⋙ typeToCat ⟶ Y)
    (g'' : V'' ⋙ typeToCat ⟶ Y) (e : h ≫ g = g'') (hh : P.IsSmoothChart sm h)
    (hg : P.IsSmoothChart sm g) (hgf : P.IsSmoothChart sm (g ≫ f))
    (hg'' : P.IsSmoothChart sm g'') (hg''f : P.IsSmoothChart sm (g'' ≫ f)) :
    iso g'' hg'' hg''f = (T.shriekComp h g g'' e hh hg hg'').app obj ≪≫ (T.shriek h hh).mapIso
      (iso g hg hgf) ≪≫ ((T.shriekComp h (g ≫ f) (g'' ≫ f) (by rw [← e, Category.assoc]) hh hgf
        hg''f).app (𝟙_ _)).symm

variable {T : P.SheafTheory sm D} {Y X : Cᵒᵖ ⥤ Cat.{v, v}} {f : Y ⟶ X}
  {hf : P.IsCohomologicallySmooth sm f}

/-- `Rf^! = Rf^!Λ ⊗ f^*` for a cohomologically smooth map `f`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, IV.1.15. -/
def DualizingComplex.exceptionalPullback [∀ X, SymmetricCategory (D X)]
    (K : DualizingComplex T f hf) : D X ⥤ D Y :=
  T.pullback f ⋙ tensorLeft K.obj

/-- `Rf_!` for a cohomologically smooth map `f`: the left adjoint of `Rf^!`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, IV.1.16. -/
noncomputable def DualizingComplex.exceptionalPushforward [∀ X, SymmetricCategory (D X)]
    (K : DualizingComplex T f hf) [K.exceptionalPullback.IsRightAdjoint] : D Y ⥤ D X :=
  K.exceptionalPullback.leftAdjoint

/-- `K ∈ D(Y)` is v-locally constant with perfect fibres: there are maps `U i → Y` that cover `Y`
v-locally, over each of which `K` is the pullback of a dualizable object of `D(∗)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.7, p. 165. -/
def SheafTheory.locallyConstantPerfect (T : P.SheafTheory sm D) (Y : Cᵒᵖ ⥤ Cat.{v, v}) :
    ObjectProperty (D Y) := fun K =>
  ∃ (ι : Type v) (U : ι → Cᵒᵖ ⥤ Cat.{v, v}) (u : ∀ i, U i ⟶ Y) (M : ι → D (⊤_ (Cᵒᵖ ⥤ Cat.{v, v}))),
    (∀ (S : C) (t : Y.obj (op S)), Presheaf.IsLocallySurjective P.vTopology
      (Y.fiberProj (Sigma.desc fun i => Functor.whiskerRight (u i) Cat.objects) t)) ∧
    ∀ i, Nonempty (HasRightDual (M i)) ∧
      Nonempty ((T.pullback (u i)).obj K ≅ (T.pullback (terminal.from (U i))).obj (M i))

end Monoidal

variable (P) in
/-- The quasicompact open `U_{a,b} ⊆ X × S` for rational `0 < a ≤ b`, increasing with `b` and
decreasing with `a`, that exhaust `X × S`. Their unions are open. For `b < a`, where the source has
no `U_{a,b}`, it is empty.
Left out: that they are the images of the annuli `|t|^b ≤ |u| ≤ |t|^a`, for pseudouniformizers `t`
and `u` on covers of `X` and `S`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.5, p. 153. -/
structure PartialSupportOpens (X S : Cᵒᵖ ⥤ Type v) where
  /-- `U_{a,b}`. -/
  opens : (Set.Ioi (0 : ℚ))ᵒᵈ × Set.Ioi (0 : ℚ) →o Subfunctor (X ⨯ S)
  isOpen (a b : Set.Ioi (0 : ℚ)) : (a : ℚ) ≤ b →
    P.IsOpenSubfunctor (opens (OrderDual.toDual a, b))
  isQuasiCompact (i) : P.IsQuasiCompact (opens i).toFunctor
  isQuasiSeparated (a b : Set.Ioi (0 : ℚ)) : (a : ℚ) ≤ b →
    P.IsQuasiSeparated (opens (OrderDual.toDual a, b)).toFunctor
  eq_bot (a b : Set.Ioi (0 : ℚ)) : (b : ℚ) < a → opens (OrderDual.toDual a, b) = ⊥
  exhaustive : (⨆ i, opens i).sheafify P.vTopology = ⊤
  isOpen_sheafify_iSup {ι : Type} (i : ι → (Set.Ioi (0 : ℚ))ᵒᵈ × Set.Ioi (0 : ℚ)) :
    P.IsOpenSubfunctor ((⨆ j, opens (i j)).sheafify P.vTopology)

namespace PartialSupportOpens

variable {X S : Cᵒᵖ ⥤ Type v} (U : P.PartialSupportOpens X S)

/-- `U_a = ⋃_b U_{a,b}`, the larger the smaller `a` is.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.5, p. 153. -/
noncomputable def uA :
    (Set.Ioi (0 : ℚ))ᵒᵈ ⥤
      ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := X ⨯ S)) :=
  ObjectProperty.lift _ (Monotone.functor
    (f := fun a => (⨆ b, U.opens (a, b)).sheafify P.vTopology) fun _ _ h _ _ hs =>
      P.vTopology.superset_covering (fun _ _ hg =>
        iSup_mono (fun _ => U.opens.monotone (Prod.mk_le_mk.2 ⟨h, le_rfl⟩)) _ hg) hs)
    fun a => U.isOpen_sheafify_iSup fun b => (a, b)

/-- `U_b = ⋃_a U_{a,b}`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §IV.5, p. 153. -/
noncomputable def uB :
    Set.Ioi (0 : ℚ) ⥤ ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := X ⨯ S)) :=
  ObjectProperty.lift _ (Monotone.functor
    (f := fun b => (⨆ a, U.opens (a, b)).sheafify P.vTopology) fun _ _ h _ _ hs =>
      P.vTopology.superset_covering (fun _ _ hg =>
        iSup_mono (fun _ => U.opens.monotone (Prod.mk_le_mk.2 ⟨le_rfl, h⟩)) _ hg) hs)
    fun b => U.isOpen_sheafify_iSup fun a => (a, b)

/-- `Rβ_{!+} C = colim_a Rβ_*(j_{a!}(C|_{U_a}))`, for the projection `β : X × S → S`. The colimit is
the one in stable ∞-categories, along a lift `L` of the functors `C ↦ Rβ_*(j_!(C|_U))` to these: in
`D(S)` itself it need not exist.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, IV.5.2. -/
noncomputable def pushforwardPlus.{w'} {T : P.SheafTheory sm D} (L : StableLift.{w'}
      (pushforwardSupported T (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat))) :
    D ((X ⨯ S) ⋙ typeToCat) ⥤ D (S ⋙ typeToCat) :=
  L.colimit U.uA

/-- `Rβ_{!-} C = colim_b Rβ_*(j_{b!}(C|_{U_b}))`, for the projection `β : X × S → S`. The colimit is
the one in stable ∞-categories, as for `pushforwardPlus`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, IV.5.2. -/
noncomputable def pushforwardMinus.{w'} {T : P.SheafTheory sm D} (L : StableLift.{w'}
      (pushforwardSupported T (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat))) :
    D ((X ⨯ S) ⋙ typeToCat) ⥤ D (S ⋙ typeToCat) :=
  L.colimit U.uB

end PartialSupportOpens

end AlgebraicGeometry.Perfectoid.PerfdData
