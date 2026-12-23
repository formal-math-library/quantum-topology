import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.FreePart
import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.ShiftedSpectrum
import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Basic

/-!
# Geometric fixed points over a universe

For an orthogonal `G`-spectrum `X`, a universe `U` of `G` and a normal subgroup `H` of `G`, the
geometric fixed points of `X` are the orthogonal `G/H`-spectrum whose `n`-th space is the homotopy
colimit of the spaces `X(ℝⁿ ⊕ V)^H` over the finite-dimensional subrepresentations `V` of `U` with
`V^H = 0`.

## Main definitions

* `ComplementaryLemmas.actionHocolim`: the homotopy colimit of orthogonal spectra with an action.
* `ComplementaryLemmas.geometricFixedPoints`: the geometric fixed points over a universe.
* `ComplementaryLemmas.hocolimShift`: the homotopy colimit of the spectra `F (X(- ⊕ V))` over a diagram of
  representations `V`, for a functor `F` from orthogonal `G`-spectra to orthogonal spectra.
-/

namespace ComplementaryLemmas

universe u v w

open CategoryTheory OrthogonalSpectrum CoordinateFree

noncomputable section

section Action

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B ⥤ C)
  {G : Type v} [Group G] {K : Type w} [Group K]

/-- A functor of two variables takes an object with an action of `K` and an object with an action of
`G` to an object with an action of `G × K`. -/
def actionBifunctor : Action A K ⥤ Action B G ⥤ Action C (G × K) where
  obj V :=
    { obj X :=
        { V := (F.obj V.V).obj X.V
          ρ :=
            { toFun g := (F.obj V.V).map (X.ρ g.1) ≫ (F.map (V.ρ g.2)).app X.V
              map_one' := by simp [End.one_def]
              map_mul' g h := by simp [End.mul_def] } }
      map f :=
        { hom := (F.obj V.V).map f.hom
          comm g := by
            change ((F.obj V.V).map (_ : _ ⟶ _) ≫ _) ≫ _ = _ ≫ (F.obj V.V).map (_ : _ ⟶ _) ≫ _
            rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, ← Category.assoc,
              ← Functor.map_comp, ← Functor.map_comp, f.comm] }
      map_id _ := Action.hom_ext _ _ ((F.obj V.V).map_id _)
      map_comp _ _ := Action.hom_ext _ _ ((F.obj V.V).map_comp _ _) }
  map {V W} φ :=
    { app X :=
        { hom := (F.map φ.hom).app X.V
          comm g := by
            change ((F.obj V.V).map _ ≫ (F.map (_ : _ ⟶ _)).app _) ≫ _ =
              _ ≫ (F.obj W.V).map _ ≫ (F.map (_ : _ ⟶ _)).app _
            rw [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, φ.comm, Functor.map_comp,
              NatTrans.comp_app, ← Category.assoc, NatTrans.naturality, Category.assoc] }
      naturality _ _ f := Action.hom_ext _ _ ((F.map φ.hom).naturality f.hom) }
  map_id V := by
    ext X
    exact congrArg (fun τ => τ.app X.V) (F.map_id V.V)
  map_comp φ ψ := by
    ext X
    exact congrArg (fun τ => τ.app X.V) (F.map_comp φ.hom ψ.hom)

/-- An object with an action of `G × K`, for `K` commutative and a homomorphism `ι : G → K`, as an
object on which `G` acts through the elements `(g, ι g)` and `K` acts by `G`-equivariant maps,
through the elements `(1, k)`. -/
def diagonalAction {K : Type w} [CommGroup K] (ι : G →* K) :
    Action C (G × K) ⥤ Action (Action C G) K where
  obj X :=
    { V :=
        { V := X.V
          ρ := X.ρ.comp ((MonoidHom.id G).prod ι) }
      ρ :=
        { toFun k :=
            { hom := X.ρ (1, k)
              comm g := (map_mul X.ρ _ _).symm.trans <| (congrArg X.ρ (Prod.ext
                ((one_mul g).trans (mul_one g).symm) (mul_comm k (ι g)))).trans (map_mul X.ρ _ _) }
          map_one' := Action.hom_ext _ _ (map_one X.ρ)
          map_mul' k l := Action.hom_ext _ _ <| show X.ρ (1, k * l) = X.ρ (1, l) ≫ X.ρ (1, k) from
            (congrArg X.ρ (show ((1 : G), k * l) = (1, k) * (1, l) from
              Prod.ext (one_mul 1).symm rfl)).trans (map_mul X.ρ _ _) } }
  map f :=
    { hom :=
        { hom := f.hom
          comm g := f.comm _ }
      comm k := Action.hom_ext _ _ (f.comm _) }

end Action

section FixedPoints

variable {G : Type v} [Group G] (N : Subgroup G) [N.Normal]

/-- The action of `g` on the fixed points of a normal subgroup. -/
def fixedPointsAct (X : GSpectrum.{u} G) (g : G) :
    (fixedPoints N).obj X ⟶ (fixedPoints N).obj X where
  f n x := ⟨(X.ρ g).f n x.1, fun h hh => by
    have e (a b : G) (y : X.V.X n) : (X.ρ a).f n ((X.ρ b).f n y) = (X.ρ (a * b)).f n y :=
      congrArg (fun ψ : X.V ⟶ X.V => ψ.f n y) (map_mul X.ρ a b).symm
    have h' := congrArg ((X.ρ g).f n) (x.2 _ (Subgroup.Normal.conj_mem ‹N.Normal› h hh g⁻¹))
    rw [e, show g * (g⁻¹ * h * g⁻¹⁻¹) = h * g by group] at h'
    exact (e h g x.1).trans h'⟩
  continuous_f n := (((X.ρ g).continuous_f n).comp continuous_subtype_val).subtype_mk _
  f_base n := Subtype.ext ((X.ρ g).f_base n)
  f_act n A x := Subtype.ext ((X.ρ g).f_act n A x.1)
  f_σ n m k h x v := Subtype.ext ((X.ρ g).f_σ n m k h x.1 v)

/-- The fixed points `X^N` of a normal subgroup `N ⊆ G`, with the residual action of `G/N`. -/
def residualFixedPoints : GSpectrum.{u} G ⥤ GSpectrum.{u} (G ⧸ N) where
  obj X :=
    { V := (fixedPoints N).obj X
      ρ := QuotientGroup.lift N
        { toFun := fixedPointsAct N X
          map_one' := spectrumHom_ext fun n x => Subtype.ext
            (congrArg (fun ψ : X.V ⟶ X.V => ψ.f n x.1) (map_one X.ρ))
          map_mul' g h := spectrumHom_ext fun n x => Subtype.ext
            (congrArg (fun ψ : X.V ⟶ X.V => ψ.f n x.1) (map_mul X.ρ g h)) }
        fun n hn => spectrumHom_ext fun _ x => Subtype.ext (x.2 n hn) }
  map f :=
    { hom := (fixedPoints N).map f
      comm g := by
        induction g using QuotientGroup.induction_on with
        | H g =>
          exact spectrumHom_ext fun n x => Subtype.ext
            (congrArg (fun ψ => MatrixGroupSpectrum.Hom.f ψ n x.1) (f.comm g)) }
  map_id _ := Action.hom_ext _ _ ((fixedPoints N).map_id _)
  map_comp _ _ := Action.hom_ext _ _ ((fixedPoints N).map_comp _ _)

end FixedPoints

section Hocolim

variable {J I : Type u} [SmallCategory J] [SmallCategory I] {K : Type w} [Group K]

/-- The homotopy colimit of a diagram of orthogonal `K`-spectra: that of the underlying spectra, on
which `K` acts through the terms. -/
def actionHocolim (D : J ⥤ GSpectrum.{u} K) : GSpectrum.{u} K where
  V := spectrumHocolim (D ⋙ Action.forget _ K)
  ρ :=
    { toFun k := spectrumHocolim.map (𝟭 J) (E := D ⋙ Action.forget _ K)
        { app j := (D.obj j).ρ k
          naturality _ _ a := ((D.map a).comm k).symm }
      map_one' := spectrumHocolim.hom_ext fun n _ c t x =>
        congrArg (spectrumHocolim.mk (D := D ⋙ Action.forget _ K) c t)
          (congrArg (fun ψ : (D.obj (c.obj 0)).V ⟶ _ => ψ.f n x) (map_one (D.obj (c.obj 0)).ρ))
      map_mul' k l := spectrumHocolim.hom_ext fun n _ c t x =>
        congrArg (spectrumHocolim.mk (D := D ⋙ Action.forget _ K) c t)
          (congrArg (fun ψ : (D.obj (c.obj 0)).V ⟶ _ => ψ.f n x)
            (map_mul (D.obj (c.obj 0)).ρ k l)) }

/-- The map of homotopy colimits of a functor of the index categories and a natural
transformation. -/
def actionHocolim.map (α : I ⥤ J) {D : I ⥤ GSpectrum.{u} K} {E : J ⥤ GSpectrum.{u} K}
    (τ : D ⟶ α ⋙ E) : actionHocolim D ⟶ actionHocolim E where
  hom := spectrumHocolim.map α (Functor.whiskerRight τ (Action.forget _ K))
  comm k := spectrumHocolim.hom_ext fun n _ c t x =>
    congrArg (spectrumHocolim.mk (D := E ⋙ Action.forget _ K) (c ⋙ α) t)
      (congrArg (fun ψ => MatrixGroupSpectrum.Hom.f ψ n x) ((τ.app (c.obj 0)).comm k))

/-- The homotopy colimit as a functor of the diagram. -/
def actionHocolimFunctor : (J ⥤ GSpectrum.{u} K) ⥤ GSpectrum.{u} K where
  obj := actionHocolim
  map {_ E} τ := actionHocolim.map (𝟭 J) (τ ≫ E.leftUnitor.inv)
  map_id _ := Action.hom_ext _ _ (spectrumHocolim.hom_ext fun _ _ _ _ _ => rfl)
  map_comp _ _ := Action.hom_ext _ _ (spectrumHocolim.hom_ext fun _ _ _ _ _ => rfl)

end Hocolim

section Universe

/-- The geometric fixed points `Φ^H_U X` of an orthogonal `G`-spectrum `X`, for a universe `U` of
`G` and a normal subgroup `H`: level `n` is the homotopy colimit of the spaces `X(ℝⁿ ⊕ V)^H` over
the poset of the finite-dimensional subrepresentations `V` of `U` with `V^H = 0`. The group `G` acts
on `X(ℝⁿ ⊕ V)` through `X` and `V`, and `G/H` on the fixed points; `O(n)` acts through `ℝⁿ`.

The source takes `G` finite and `U` complete, and forms the homotopy colimit in compactly generated
weak Hausdorff spaces; here it is formed in all topological spaces.

See more: nikolaus-scholze-tc p.41 -/
def geometricFixedPoints {G : Type w} [Group G] [TopologicalSpace G] {U : Type u}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U) (H : Subgroup G)
    [H.Normal] : GSpectrum.{u} G ⥤ GSpectrum.{u} (G ⧸ H) :=
  (freePartRep 𝒰 H ⋙ actionBifunctor spectrumShift ⋙ (Functor.whiskeringRight _ _ _).obj
    (Action.res _ ((MonoidHom.id G).prod (MonoidHom.id G)) ⋙ residualFixedPoints H)).flip ⋙
    actionHocolimFunctor

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {G : Type v} [Group G] {K : Type w}
  [CommGroup K] (ι : G →* K)

/-- The spectrum `F (X(- ⊕ V))`, for a functor `F` from orthogonal `G`-spectra to orthogonal
spectra, as a functor of the representation `V` of `K` and the orthogonal `G`-spectrum `X`. The
group `G` acts on `X(- ⊕ V)` through `X` and, by `ι : G → K`, through `V`; the group `K` acts
through `V`. -/
def shiftedValue (F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}) :
    Action EuclideanSpaceCat.{u} K ⥤ GSpectrum.{u} G ⥤ GSpectrum.{u} K :=
  actionBifunctor spectrumShift ⋙
    (Functor.whiskeringRight _ _ _).obj (diagonalAction ι ⋙ F.mapAction K)

variable (F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u})

/-- The homotopy colimit of the spectra `F (X(- ⊕ Vⱼ))` over a diagram `V` of representations. -/
def hocolimShift (V : J ⥤ Action EuclideanSpaceCat.{u} K) : GSpectrum.{u} G ⥤ GSpectrum.{u} K :=
  (V ⋙ shiftedValue ι F).flip ⋙ actionHocolimFunctor

/-- The map of homotopy colimits of a functor of the index categories and a map of diagrams. -/
def hocolimShiftMap (α : I ⥤ J) {V : I ⥤ Action EuclideanSpaceCat.{u} K}
    {W : J ⥤ Action EuclideanSpaceCat.{u} K} (τ : V ⟶ α ⋙ W) :
    hocolimShift ι F V ⟶ hocolimShift ι F W where
  app X := actionHocolim.map α
    { app i := ((shiftedValue ι F).map (τ.app i)).app X
      naturality _ _ a := congrArg (fun σ => NatTrans.app σ X)
        ((Functor.whiskerRight τ (shiftedValue ι F)).naturality a) }
  naturality _ Y f := Action.hom_ext _ _ (spectrumHocolim.hom_ext fun n _ c t x =>
    congrArg (spectrumHocolim.mk (D := (W ⋙ shiftedValue ι F).flip.obj Y ⋙ Action.forget _ K)
      (c ⋙ α) t) (congrArg (fun ψ => MatrixGroupSpectrum.Hom.f (Action.Hom.hom ψ) n x)
        (((shiftedValue ι F).map (τ.app (c.obj 0))).naturality f)))

variable {F} in
/-- The map of homotopy colimits of a natural map `F (X(- ⊕ V)) → F' (X(- ⊕ V))`. -/
def hocolimShiftChange {F' : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}}
    (η : shiftedValue ι F ⟶ shiftedValue ι F') (V : J ⥤ Action EuclideanSpaceCat.{u} K) :
    hocolimShift ι F V ⟶ hocolimShift ι F' V :=
  Functor.whiskerRight ((flipFunctor _ _ _).map (Functor.whiskerLeft V η)) actionHocolimFunctor

end Universe

end

end ComplementaryLemmas
