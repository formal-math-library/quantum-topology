import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Circle
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Regular
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Zero

/-!
# Two forms of geometric fixed points in one homotopy colimit

For an orthogonal `G`-spectrum `X`, `G` finite, and a representation `V` the fixed points of the
spectrum `X(- ⊕ V)` map to its geometric fixed points, by the diagonal `ℝⁿ → ℝⁿ ⊗ ρ_G`. The
homotopy colimit of these geometric fixed points over representations `V` also receives the
geometric fixed points of `X`, as the term `V = 0`.

## Main definitions

* `ComplementaryLemmas.fixedToGeometric`: the map from the fixed points to the geometric fixed points.
* `ComplementaryLemmas.extendedGeometricFixedPoints`: the homotopy colimit.
* `ComplementaryLemmas.zeroTerm`: the inclusion of the term `V = 0`.
-/

namespace ComplementaryLemmas

universe u v w

open CategoryTheory OrthogonalSpectrum CoordinateFree

noncomputable section

variable {G : Type v} [Group G] [Finite G] {K : Type w} [CommGroup K] (ι : G →* K)

/-- The orthogonal `G`-spectrum `X(- ⊕ V)`. -/
abbrev shiftedAction (V : Action EuclideanSpaceCat.{u} K) (X : GSpectrum.{u} G) : GSpectrum.{u} G :=
  ((diagonalAction ι).obj (((actionBifunctor spectrumShift).obj V).obj X)).V

theorem shiftedAction_regularShift (V : Action EuclideanSpaceCat.{u} K) (X : GSpectrum.{u} G)
    (g : G) {n : ℕ} (x : (shiftedSpectrum V.V X.V).X n) :
    ((shiftedAction ι V X).ρ g).f _ (regularShift G V.V X.V n x) =
      regularShift G V.V X.V n (((shiftedAction ι V X).ρ g).f n x) :=
  (congrArg ((shiftedMap X.V (V.ρ (ι g))).f _) (shiftedHom_regularShift G X.V x (X.ρ g))).trans
    (shiftedMap_regularShift G X.V ((shiftedHom V.V (X.ρ g)).f n x) (V.ρ (ι g)))

/-- The map `X(ℝⁿ ⊕ V)^G → X((ℝⁿ ⊗ ρ_G) ⊕ V)^G` of the diagonal `ℝⁿ → ℝⁿ ⊗ ρ_G`. -/
def fixedToGeometricHom (V : Action EuclideanSpaceCat.{u} K) (X : GSpectrum.{u} G) :
    (fixedPoints ⊤).obj (shiftedAction ι V X) ⟶
      (fixedPointFunctor G).obj (shiftedAction ι V X) where
  f n x := ⟨regularShift G V.V X.V n x.1, fun g =>
    (congrArg _ ((shiftedAction_regularShift ι V X g x.1).trans
      (congrArg _ (x.2 g (Subgroup.mem_top g))))).trans (act_regularShift G X.V x.1 g)⟩
  continuous_f _ := ((continuous_regularShift G X.V).comp continuous_subtype_val).subtype_mk _
  f_base _ := Subtype.ext (regularShift_base G X.V)
  f_act _ A x := Subtype.ext (regularShift_act G X.V x.1 A)
  f_σ _ _ _ h x v := Subtype.ext (regularShift_σ G X.V x.1 h _ v)

/-- The map from the fixed points to the geometric fixed points of the spectra `X(- ⊕ V)`. -/
def fixedToGeometric :
    shiftedValue.{u} ι (fixedPoints ⊤) ⟶ shiftedValue ι (fixedPointFunctor G) where
  app V :=
    { app X :=
        { hom := fixedToGeometricHom ι V X
          comm k := spectrumHom_ext fun n x => Subtype.ext
            ((congrArg ((shiftedMap X.V (V.ρ k)).f _)
              (shiftedHom_regularShift G X.V x.1 (X.ρ 1))).trans
                (shiftedMap_regularShift G X.V ((shiftedHom V.V (X.ρ 1)).f n x.1) (V.ρ k))).symm }
      naturality X _ f := Action.hom_ext _ _ <| spectrumHom_ext fun _ x => Subtype.ext
        (shiftedHom_regularShift G X.V x.1 f.hom).symm }
  naturality _ _ φ := NatTrans.ext <| funext fun X => Action.hom_ext _ _ <|
    spectrumHom_ext fun _ x => Subtype.ext (shiftedMap_regularShift G X.V x.1 φ.hom).symm

theorem zeroShift_comp {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Subsingleton V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Subsingleton W] {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)
    (φ : V →ₗᵢ[ℝ] W) : zeroShift V X ≫ shiftedHom V f ≫ shiftedMap Y φ = f ≫ zeroShift W Y := by
  rw [← Category.assoc, ← zeroShift_hom, Category.assoc, zeroShift_map]

/-- For a representation `V = 0` the spectrum `X` as `X(- ⊕ V)`. -/
def zeroShiftAction (V : Action EuclideanSpaceCat.{u} K) [Subsingleton V.V] (X : GSpectrum.{u} G) :
    X ⟶ shiftedAction ι V X where
  hom := zeroShift V.V X.V
  comm g := (zeroShift_comp (X.ρ g) (V.ρ (ι g))).symm

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse Circle U)
  (p : ℕ) [Fact p.Prime]

/-- The functor `X ↦ Φ̃^{C_p}_{U,lax} X` that receives both the classical geometric fixed points and
their lax form over a universe `U` of the circle: level `n` is the homotopy colimit of the spaces
`X((ℝⁿ ⊗ ρ) ⊕ ⊕ᵢ Vᵢ)^{C_p}`, for the regular representation `ρ` of `C_p`, over the finite families
of finite-dimensional subrepresentations `Vᵢ` of `U` with `Vᵢ^{C_p} = 0`. -/
def extendedGeometricFixedPoints : GSpectrum.{u} (pruferLevel p 1) ⥤ CircleSpectrum.{u} :=
  circleHocolim (cyclicToCircle p) preservesFamilies_fixedPointFunctor
    (actsContinuously_familyRep 𝒰 (cyclicToCircle p).range)

variable {J : Type u} [SmallCategory J] (V : J ⥤ Action EuclideanSpaceCat.{u} K) (j : J)
  [Subsingleton (V.obj j).V]

/-- The inclusion of the term of a representation `V_j = 0`. -/
def zeroTerm (X : GSpectrum.{u} G) : (fixedPointFunctor G).obj X ⟶
    ((hocolimShift ι (fixedPointFunctor G) V).obj X).V :=
  (fixedPointFunctor G).map (zeroShiftAction ι (V.obj j) X) ≫ spectrumHocolim.inclusion
    ((V ⋙ shiftedValue ι (fixedPointFunctor G)).flip.obj X ⋙ Action.forget _ _) j

theorem zeroTerm_ρ (X : GSpectrum.{u} G) (k : K) :
    zeroTerm ι V j X ≫ ((hocolimShift ι (fixedPointFunctor G) V).obj X).ρ k = zeroTerm ι V j X :=
  spectrumHom_ext fun _ x => congrArg (spectrumHocolim.mk (D := (V ⋙ shiftedValue ι
    (fixedPointFunctor G)).flip.obj X ⋙ Action.forget _ _) (ComposableArrows.mk₀ j)
      (stdSimplex.vertex 0)) <| Subtype.ext <|
    (congrArg (fun ψ => MatrixGroupSpectrum.Hom.f ψ _ x.1)
      (zeroShift_comp (X.ρ 1) ((V.obj j).ρ k))).trans <|
        congrArg ((zeroShift (V.obj j).V X.V).f _)
          (congrArg (fun ψ : X.V ⟶ X.V => ψ.f _ x.1) (map_one X.ρ))

theorem zeroTerm_naturality {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    (fixedPointFunctor G).map f ≫ zeroTerm ι V j Y =
      zeroTerm ι V j X ≫ ((hocolimShift ι (fixedPointFunctor G) V).map f).hom :=
  spectrumHom_ext fun _ x => congrArg (spectrumHocolim.mk (D := (V ⋙ shiftedValue ι
    (fixedPointFunctor G)).flip.obj Y ⋙ Action.forget _ _) (ComposableArrows.mk₀ j)
      (stdSimplex.vertex 0)) <| Subtype.ext <|
    congrArg (fun ψ => MatrixGroupSpectrum.Hom.f ψ _ x.1) (zeroShift_hom (V := (V.obj j).V) f.hom)

end

end ComplementaryLemmas
