import Canon.DerivedGeometry.DeRham
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration

/-!
# The de Rham prestack of a prestack in groupoids

A point of `Y_dR` over an animated algebra `A` is a point of `Y` over the ordinary algebra
`(π₀ A)_red`, so `Y_dR` is defined by the points of `Y` on ordinary algebras alone.  For a
prestack in groupoids it is the pullback of the category of points along `A ↦ (π₀ A)_red`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.deRham X`: the de Rham prestack;
* `DerivedGeometry.ClassicalPrestack.deRhamMap F`: the map of a morphism;
* `DerivedGeometry.ClassicalPrestack.deRhamHomotopy α`: the homotopy of a natural
  transformation.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

noncomputable section

namespace DerivedGeometry

variable {P Q N A : SSet.{u}} {p : P ⟶ N} {q : Q ⟶ N} (r : A ⟶ N) {H : P ⊗ Δ[1] ⟶ Q}

/-- A homotopy over a base carries pairs over it to pairs over it. -/
theorem range_fibreProductHomotopy_le (hH : H ≫ q = fst _ _ ≫ p) :
    Subcomplex.range (lift (((fibreProduct p r).ι ≫ fst _ _) ▷ Δ[1] ≫ H)
      (fst _ _ ≫ (fibreProduct p r).ι ≫ snd _ _)) ≤ fibreProduct q r := by
  rintro d _ ⟨⟨⟨⟨x, a⟩, hx⟩, t⟩, rfl⟩
  have h := NatTrans.congr_app hH d
  exact Eq.trans (ConcreteCategory.congr_hom h ((x, t) : (P ⊗ Δ[1]).obj d))
    (show p.app d x = r.app d a from hx)

/-- An end of the homotopy of pairs is the map of that end. -/
theorem end_fibreProductHomotopy (hH : H ≫ q = fst _ _ ≫ p) {g : P ⟶ Q}
    (e : ∀ {Z : SSet.{u}}, Z ⟶ Z ⊗ Δ[1]) (he : ∀ {Z : SSet.{u}}, e ≫ fst Z Δ[1] = 𝟙 Z)
    (hg : e ≫ H = g)
    (hle : Subcomplex.range ((fibreProduct p r).ι ≫ g ▷ A) ≤ fibreProduct q r)
    (hnat : ∀ {Z Z' : SSet.{u}} (f : Z ⟶ Z'), e ≫ f ▷ Δ[1] = f ≫ e := by intros; rfl) :
    e ≫ Subcomplex.lift _ (range_fibreProductHomotopy_le r hH) =
      Subcomplex.lift _ hle := by
  rw [← cancel_mono (fibreProduct q r).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, reassoc_of% hnat, hg, Category.assoc, Category.assoc,
      whiskerRight_fst]
  · rw [Category.assoc, lift_snd, reassoc_of% he, Category.assoc, whiskerRight_snd]

end DerivedGeometry

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- The de Rham prestack of a prestack in groupoids `X` on ordinary algebras: over an animated
algebra `A` its points are the points of `X` over the reduced quotient of `π₀(A)`.

See more: gaitsgory-outline-gl2 p.28
Convention: X is given on ordinary algebras only; the left fibration of its category of points is pulled back along A ↦ (π₀ A)_red. -/
def deRham (X : ClassicalPrestack k) : Prestack k :=
  ⟨Over.mk ((fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ snd _ _),
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) X.leftFibrations_pointsProjection⟩

variable {X Y : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- A morphism of prestacks in groupoids preserves the algebras of chains of points. -/
theorem pointsMap_pointsProjection : pointsMap F ≫ Y.pointsProjection = X.pointsProjection := by
  change nerveMap (F.toFunctor ⋙ Y.p) = _
  rw [F.w]
  rfl

/-- A morphism carries points over reduced quotients to points over them. -/
theorem range_deRhamMap_le :
    Subcomplex.range ((fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
      pointsMap F ▷ animatedAlgebras k) ≤
      fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k) := by
  rintro d _ ⟨⟨⟨x, a⟩, hx⟩, rfl⟩
  change Y.pointsProjection.app d ((pointsMap F).app d x) = _
  rw [← NatTrans.comp_app_apply, pointsMap_pointsProjection]
  exact hx

/-- The map of de Rham prestacks of a morphism of prestacks in groupoids.

See more: gaitsgory-outline-gl2 p.28 -/
def deRhamMap : deRham X ⟶ deRham Y :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift _ (range_deRhamMap_le F))
    (by
      change Subcomplex.lift _ (range_deRhamMap_le F) ≫ Subfunctor.ι _ ≫ snd _ _ = _
      rw [Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]
      rfl))

variable {F} {G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- A natural transformation over algebras is constant on algebras. -/
theorem transformationFunctor_comp_p (α : F ⟶ G) :
    InfinityCat.transformationFunctor α.toNatTrans ⋙ Y.p = CategoryTheory.Prod.snd _ _ ⋙ X.p := by
  have h (a : X.obj) : Y.p.map (α.toNatTrans.app a) =
      eqToHom ((F.w_obj a).trans (G.w_obj a).symm) := by
    have := α.isHomLift' a
    simpa using IsHomLift.fac' Y.p (𝟙 (X.p.obj a)) (α.toNatTrans.app a)
  refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
  · fin_cases b
    exacts [F.w_obj a, G.w_obj a]
  · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    have hF := Functor.congr_hom F.w f
    have hG := Functor.congr_hom G.w f
    simp only [Functor.comp_map] at hF hG
    fin_cases b <;> fin_cases b'
    · exact (congrArg Y.p.map (Category.id_comp _)).trans hF
    · refine (Y.p.map_comp _ _).trans ?_
      change Y.p.map (α.toNatTrans.app a) ≫ Y.p.map (G.map f) = _
      rw [h, hG]
      simp
      rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact (congrArg Y.p.map (Category.id_comp _)).trans hG

/-- The map of a natural transformation keeps the chains of algebras. -/
theorem nerveHomotopy_pointsProjection (α : F ⟶ G) :
    InfinityCat.nerveHomotopy α.toNatTrans ≫ Y.pointsProjection =
      fst _ _ ≫ X.pointsProjection := by
  ext n ⟨σ, t⟩
  exact (Functor.assoc _ _ _).trans
    (congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·)
      (transformationFunctor_comp_p α))

/-- The homotopy of maps of de Rham prestacks given by a natural transformation of morphisms of
prestacks in groupoids, constant on algebras.

See more: gaitsgory-outline-gl2 p.28 -/
def deRhamHomotopy (α : F ⟶ G) : (deRham X).points ⊗ Δ[1] ⟶ (deRham Y).points :=
  Subcomplex.lift _ (range_fibreProductHomotopy_le (animatedAlgebras.reducedPiZero k)
    (nerveHomotopy_pointsProjection α))

/-- The homotopy lies over animated algebras. -/
theorem deRhamHomotopy_proj (α : F ⟶ G) :
    deRhamHomotopy α ≫ (deRham Y).proj = fst _ _ ≫ (deRham X).proj :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- Over the first end the homotopy is the map of the source of the transformation. -/
theorem ι₀_deRhamHomotopy (α : F ⟶ G) :
    ι₀ ≫ deRhamHomotopy α  = Prestack.Hom.points (deRhamMap F) :=
  end_fibreProductHomotopy (animatedAlgebras.reducedPiZero k)
    (nerveHomotopy_pointsProjection α) ι₀ (by intros; simp) (InfinityCat.ι₀_nerveHomotopy _)
    (range_deRhamMap_le _)

/-- Over the second end the homotopy is the map of the target of the transformation. -/
theorem ι₁_deRhamHomotopy (α : F ⟶ G) :
    ι₁ ≫ deRhamHomotopy α  = Prestack.Hom.points (deRhamMap G) :=
  end_fibreProductHomotopy (animatedAlgebras.reducedPiZero k)
    (nerveHomotopy_pointsProjection α) ι₁ (by intros; simp) (InfinityCat.ι₁_nerveHomotopy _)
    (range_deRhamMap_le _)

/-- The pullback of D-modules along a morphism of prestacks in groupoids, on the underlying
infinity-categories. -/
def dmodPullback [Algebra ℚ k] (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    (Prestack.QCoh (deRham Y) : SSet.{u + 1}) ⟶ Prestack.QCoh (deRham X) :=
  InfinityCat.underlyingMap (Prestack.pullback (deRhamMap F)) (Prestack.pullback_proj _)

end DerivedGeometry.ClassicalPrestack

end
