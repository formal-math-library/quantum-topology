import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PullbackHomotopy.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.InfinityCat.FibrewisePaths.Sanity
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath

/-!
# Tests of fibre products of prestacks

The paths join the two images, so the transformation runs between the two composite pullbacks.
A point gives a point of the diagonal fibre product, and two disjoint sections of a prestack
with two points have an empty fibre product, while two distinct sections joined by a path have
a point in theirs.

The transformation is invertible.  Along the map of a square that commutes up to a path it is the
transformation of the path, so along a strict cone it is constant, while along the automorphism
`-1` of the identity of the classifying prestack of the signs it is negation of the twisted
structure sheaf.

The square of the two projections is Cartesian: a map to the fibre product is a pair of maps with
a path between their images, the fibre product over the point is the product, the fibre product
with the identity of the base is equivalent to the other factor by its projection, and over each
algebra the points form the homotopy fibre product, with the same projections.
-/

namespace DerivedGeometry.Prestack.PrestackFibreProductSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet Opposite

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- The homotopy starts at the image of the first projection. -/
theorem ι₀_homotopy :
    ι₀ ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom =
      Hom.points (fibreProduct.fst f g ≫ f) := by
  change ι₀ ≫ Limits.pullback.snd (InfinityCat.imagesOfPair f.hom g.hom)
      (VerticalPath.ends V.obj.hom) ▷ Δ[1] ≫ _ =
    (Limits.pullback.fst _ _ ≫ Limits.pullback.fst X.obj.hom U.obj.hom) ≫ f.hom.left
  rw [← VerticalPath.comp_source, ← VerticalPath.ends_fst,
    ← Limits.pullback.condition_assoc]
  erw [Limits.pullback.lift_fst]
  rfl

/-- The homotopy ends at the image of the second projection. -/
theorem ι₁_homotopy :
    ι₁ ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom =
      Hom.points (fibreProduct.snd f g ≫ g) := by
  change ι₁ ≫ Limits.pullback.snd (InfinityCat.imagesOfPair f.hom g.hom)
      (VerticalPath.ends V.obj.hom) ▷ Δ[1] ≫ _ =
    (Limits.pullback.fst _ _ ≫ Limits.pullback.snd X.obj.hom U.obj.hom) ≫ g.hom.left
  rw [← VerticalPath.comp_target, ← VerticalPath.ends_snd,
    ← Limits.pullback.condition_assoc]
  erw [Limits.pullback.lift_snd]
  rfl

/-- A point of `X` gives a point of `X ×_X X` with both projections the point. -/
theorem exists_point_diagonal (x : X.points _⦋0⦌) :
    ∃ z : (fibreProduct (𝟙 X) (𝟙 X)).points _⦋0⦌,
      (Hom.points (fibreProduct.fst (𝟙 X) (𝟙 X))).app _ z = x ∧
        (Hom.points (fibreProduct.snd (𝟙 X) (𝟙 X))).app _ z = x := by
  let d := InfinityCat.pathFibreProduct.lift (f := (𝟙 X : X ⟶ X).hom) (g := (𝟙 X : X ⟶ X).hom)
    (𝟙 X.obj) (𝟙 X.obj) rfl
  refine ⟨d.left.app _ x, ?_, ?_⟩
  · have h : d.left ≫ Hom.points (fibreProduct.fst (𝟙 X) (𝟙 X)) = 𝟙 X.points := by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ _ = _
      erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_fst]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) x
  · have h : d.left ≫ Hom.points (fibreProduct.snd (𝟙 X) (𝟙 X)) = 𝟙 X.points := by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ _ = _
      erw [Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) x

variable (k) in
/-- The constant prestack with two points. -/
noncomputable def twoPoints : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u + 1} Bool))))),
    MorphismProperty.pullback_fst
      (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (letI : Groupoid.{u + 1} (Discrete (ULift.{u + 1} Bool)) := Groupoid.ofIsGroupoid
       have := HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} Bool))
       InfinityFoundations.leftFibrations_toPoint _)⟩

variable (k) in
/-- One of the two points. -/
noncomputable def sect (b : Bool) : point k ⟶ twoPoints k :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.lift (𝟙 _)
    (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b))))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)) (Limits.pullback.lift_fst _ _ _))

variable (k) in
/-- Which of the two points a point is. -/
noncomputable abbrev value : (twoPoints k).points ⟶ nerve (Discrete (ULift.{u + 1} Bool)) :=
  Limits.pullback.snd _ _

/-- A map through one of the two points has that value. -/
theorem value_comp_sect (p : X ⟶ point k) (b : Bool) (x : X.points _⦋0⦌) :
    (Hom.points (p ≫ sect k b) ≫ value k).app _ x =
      nerveEquiv.symm (Discrete.mk (ULift.up b)) := by
  have h : Hom.points (p ≫ sect k b) ≫ value k =
      SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b))) := by
    refine (Category.assoc (Hom.points p) _ _).trans ?_
    erw [Limits.pullback.lift_snd]
    exact SSet.comp_const _ _
  exact (congrArg (fun t : _ ⟶ nerve (Discrete (ULift.{u + 1} Bool)) =>
    t.app (op ⦋0⦌) x) h).trans (InfinityCat.const_app_zero _ _)

/-- The two images of a point of a fibre product over the two points are the same one of them. -/
theorem value_fst_eq_value_snd (f : X ⟶ twoPoints k) (g : U ⟶ twoPoints k)
    (z : (fibreProduct f g).points _⦋0⦌) :
    (Hom.points (fibreProduct.fst f g ≫ f) ≫ value k).app _ z =
      (Hom.points (fibreProduct.snd f g ≫ g) ≫ value k).app _ z := by
  let H := InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ value k
  let e := yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H)
  have a : (nerve (Discrete (ULift.{u + 1} Bool))).δ 1 e = (ι₀ ≫ H).app (op ⦋0⦌) z := by
    rw [InfinityCat.δ_one_yonedaEquiv]
    refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ ?_)
    · exact InfinityCat.const_app_zero z
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    · simp; rfl
  have b : (nerve (Discrete (ULift.{u + 1} Bool))).δ 0 e = (ι₁ ≫ H).app (op ⦋0⦌) z := by
    rw [InfinityCat.δ_zero_yonedaEquiv]
    refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ ?_)
    · exact InfinityCat.const_app_zero z
        (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    · simp; rfl
  rw [← ι₀_homotopy, ← ι₁_homotopy]
  refine a.symm.trans (Eq.trans (ComposableArrows.ext₀ ?_) b)
  exact Discrete.ext (Discrete.eq_of_hom (e.map' 0 1))

/-- Two disjoint points have an empty fibre product. -/
theorem isEmpty_fibreProduct_sections :
    IsEmpty ((fibreProduct (sect k false) (sect k true)).points _⦋0⦌) := by
  refine ⟨fun z => ?_⟩
  have h := value_fst_eq_value_snd (sect k false) (sect k true) z
  rw [value_comp_sect, value_comp_sect] at h
  have := congrArg nerveEquiv h
  simp at this

/-- Counterexample: the first projection of a fibre product with the identity can miss a point,
here the second of two points when the other map sends both to the first.  The second
projection never does, by `rlp_monomorphisms_snd_id`. -/
theorem exists_not_surjective_fst_id :
    ∃ (V : Prestack ℚ) (g : V ⟶ V),
      ¬ Function.Surjective ((Hom.points (fibreProduct.fst (𝟙 V) g)).app (op ⦋0⦌)) := by
  refine ⟨twoPoints ℚ, toPoint _ ≫ sect ℚ false, fun h => ?_⟩
  let x : (animatedAlgebras ℚ) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := ℚ) ℚ
  obtain ⟨z, hz⟩ := h ((Hom.points (sect ℚ true)).app _ x)
  have h := value_fst_eq_value_snd (𝟙 (twoPoints ℚ)) (toPoint _ ≫ sect ℚ false) z
  rw [← Category.assoc, value_comp_sect, Category.comp_id] at h
  have h' := (value_comp_sect (𝟙 (point ℚ)) true x).symm.trans
    ((congrArg ((value ℚ).app _) hz).symm.trans h)
  have := congrArg nerveEquiv h'
  simp at this

variable (k) in
/-- The constant prestack with two points joined by a path. -/
noncomputable def joinedPoints : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (Codiscrete (ULift.{u + 1} Bool))))),
    MorphismProperty.pullback_fst
      (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (letI : Groupoid (Codiscrete (ULift.{u + 1} Bool)) :=
        { inv := fun _ => ⟨⟩ }
       have := HigherCat.kanComplex_nerve_of_groupoid (Codiscrete (ULift.{u + 1} Bool))
       InfinityFoundations.leftFibrations_toPoint _)⟩

variable (k) in
/-- One of the two joined points. -/
noncomputable def joinedSect (b : Bool) : point k ⟶ joinedPoints k :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.lift (𝟙 _)
    (SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up b))))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)) (Limits.pullback.lift_fst _ _ _))

/-- The two sections differ, yet their fibre product has a section: paths count. -/
theorem joinedSect_ne_and_exists_section :
    joinedSect k false ≠ joinedSect k true ∧
      Nonempty ((animatedAlgebras k) ⟶ (fibreProduct (joinedSect k false)
        (joinedSect k true)).points) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := congrArg (fun m => Hom.points m ≫ Limits.pullback.snd _ _) h
    erw [Limits.pullback.lift_snd, Limits.pullback.lift_snd] at h'
    let x : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
    have := congrArg nerveEquiv ((InfinityCat.const_app_zero _ x).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) x).trans
        (InfinityCat.const_app_zero _ x)))
    simp at this
  · let edge : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Codiscrete (ULift.{u + 1} Bool)) :=
      yonedaEquiv.symm (ComposableArrows.mk₁
        (X₀ := Codiscrete.mk (ULift.up.{u + 1} false))
        (X₁ := Codiscrete.mk (ULift.up.{u + 1} true)) ⟨⟩)
    let P := Limits.pullback (point k).obj.hom (point k).obj.hom
    let E : P ⊗ Δ[1] ⟶ (joinedPoints k).points :=
      Limits.pullback.lift (CartesianMonoidalCategory.fst _ _ ≫ Limits.pullback.fst _ _)
        (CartesianMonoidalCategory.snd _ _ ≫ edge) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hE : E ≫ (joinedPoints k).obj.hom =
        CartesianMonoidalCategory.fst _ _ ≫ Limits.pullback.fst _ _ :=
      Limits.pullback.lift_fst _ _ _
    let z : animatedAlgebras k ⟶ P := Limits.pullback.lift (𝟙 _) (𝟙 _) rfl
    refine ⟨Limits.pullback.lift z (z ≫ VerticalPath.curry _ E hE) ?_⟩
    apply Limits.pullback.hom_ext
    · simp only [InfinityCat.imagesOfPair, Category.assoc]
      erw [Limits.pullback.lift_fst, VerticalPath.ends_fst, VerticalPath.comp_source,
        VerticalPath.whiskerRight_curry_ev]
      apply Limits.pullback.hom_ext
      · erw [← Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
        refine (Limits.pullback.lift_fst _ _ _).trans ?_
        erw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, ι₀_fst_assoc]
        exact (Limits.pullback.lift_fst _ _ _).symm
      · erw [← Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
        refine (Limits.pullback.lift_snd _ _ _).trans ?_
        erw [Category.assoc, Category.assoc, Limits.pullback.lift_snd, ι₀_snd_assoc]
        erw [SSet.const_comp, SSet.comp_const]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · simp only [InfinityCat.imagesOfPair, Category.assoc]
      erw [Limits.pullback.lift_snd, VerticalPath.ends_snd, VerticalPath.comp_target,
        VerticalPath.whiskerRight_curry_ev]
      apply Limits.pullback.hom_ext
      · erw [← Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
        refine (Limits.pullback.lift_fst _ _ _).trans ?_
        erw [Category.assoc, Category.assoc, Limits.pullback.lift_fst, ι₁_fst_assoc]
        exact (Limits.pullback.lift_fst _ _ _).symm
      · erw [← Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
        refine (Limits.pullback.lift_snd _ _ _).trans ?_
        erw [Category.assoc, Category.assoc, Limits.pullback.lift_snd, ι₁_snd_assoc]
        erw [SSet.const_comp, SSet.comp_const]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The two projections are kept apart: the square of a prestack with two points has a point
whose first projection is one of them and whose second is the other. -/
theorem exists_point_fst_ne_snd :
    ∃ (X V : Prestack ℚ) (f : X ⟶ V) (z : (fibreProduct f f).points _⦋0⦌),
      (Hom.points (fibreProduct.fst f f)).app _ z ≠
        (Hom.points (fibreProduct.snd f f)).app _ z := by
  let f := toPoint (twoPoints ℚ)
  have h : (sect ℚ false).hom ≫ f.hom = (sect ℚ true).hom ≫ f.hom := by
    refine Over.OverMorphism.ext ?_
    exact (Over.w (sect ℚ false).hom).trans (Over.w (sect ℚ true).hom).symm
  let l := InfinityCat.pathFibreProduct.lift (sect ℚ false).hom (sect ℚ true).hom h
  let x : (animatedAlgebras ℚ) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := ℚ) ℚ
  refine ⟨_, _, f, l.left.app _ x, fun e => ?_⟩
  obtain ⟨h₁, h₂⟩ := InfinityCat.FibrewisePathsSanity.lift_fst_snd
    (sect ℚ false).hom (sect ℚ true).hom h
  let π : (twoPoints ℚ).points ⟶ nerve (Discrete (ULift.{1} Bool)) := Limits.pullback.snd _ _
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun m => m.left ≫ π) h₁) (op ⦋0⦌)) x
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun m => m.left ≫ π) h₂) (op ⦋0⦌)) x
  have e' : ((sect ℚ false).hom.left ≫ π).app (op ⦋0⦌) x =
      ((sect ℚ true).hom.left ≫ π).app (op ⦋0⦌) x :=
    (e₁.symm.trans (congrArg (π.app (op ⦋0⦌)) e)).trans e₂
  erw [Limits.pullback.lift_snd, Limits.pullback.lift_snd] at e'
  have := congrArg nerveEquiv ((InfinityCat.const_app_zero _ x).symm.trans
    (e'.trans (InfinityCat.const_app_zero _ x)))
  simp at this

/-- The square is Cartesian: two maps and a path between their images over constant paths of
algebras come from exactly one map to the fibre product. -/
theorem existsUnique_hom {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U)
    (G : T.points ⊗ Δ[1] ⟶ V.points)
    (hG : G ≫ V.proj = CartesianMonoidalCategory.fst _ _ ≫ T.proj)
    (h₀ : ι₀ ≫ G = Hom.points (a ≫ f)) (h₁ : ι₁ ≫ G = Hom.points (b ≫ g)) :
    ∃! φ : T ⟶ fibreProduct f g, φ ≫ fibreProduct.fst f g = a ∧ φ ≫ fibreProduct.snd f g = b ∧
      Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom g.hom = G := by
  refine ⟨ObjectProperty.homMk (InfinityCat.pathFibreProduct.ofPath a.hom b.hom G hG h₀ h₁),
    ⟨ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst a.hom b.hom G hG h₀ h₁),
      ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd a.hom b.hom G hG h₀ h₁),
      InfinityCat.pathFibreProduct.ofPath_homotopy a.hom b.hom G hG h₀ h₁⟩, ?_⟩
  rintro φ ⟨ha, hb, hh⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (InfinityCat.pathFibreProduct.hom_ext ?_ ?_ ?_))
  · exact (congrArg Hom.points ha).trans (congrArg Over.Hom.left
      (InfinityCat.pathFibreProduct.ofPath_fst a.hom b.hom G hG h₀ h₁)).symm
  · exact (congrArg Hom.points hb).trans (congrArg Over.Hom.left
      (InfinityCat.pathFibreProduct.ofPath_snd a.hom b.hom G hG h₀ h₁)).symm
  · exact hh.trans (InfinityCat.pathFibreProduct.ofPath_homotopy a.hom b.hom G hG h₀ h₁).symm

/-- The fibre product over the point is the product, with the two projections. -/
theorem existsUnique_hom_toPoint {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U) :
    ∃! φ : T ⟶ fibreProduct (toPoint X) (toPoint U),
      φ ≫ fibreProduct.fst (toPoint X) (toPoint U) = a ∧
        φ ≫ fibreProduct.snd (toPoint X) (toPoint U) = b := by
  obtain ⟨φ, ⟨ha, hb, _⟩, huniq⟩ := existsUnique_hom (toPoint X) (toPoint U) a b
    (CartesianMonoidalCategory.fst _ _ ≫ T.proj) (Category.comp_id _)
    ((ι₀_fst_assoc _ _).trans (Over.w a.hom).symm)
    ((ι₁_fst_assoc _ _).trans (Over.w b.hom).symm)
  refine ⟨φ, ⟨ha, hb⟩, fun ψ hψ => huniq ψ ⟨hψ.1, hψ.2, ?_⟩⟩
  have h := InfinityCat.pathFibreProduct.homotopy_hom (toPoint X).hom (toPoint U).hom
  change _ ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  rw [h]
  exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w ψ.hom))

/-- With the identity of the base the first projection is a trivial fibration. -/
theorem rlp_monomorphisms_fst_id :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (fibreProduct.fst f (𝟙 V))) := by
  rintro M N i hi
  refine ⟨fun {top bot} sq => ?_⟩
  let p := V.obj.hom
  let σ : M ⟶ VerticalPath p := top ≫ Limits.pullback.snd _ _
  have hσ : (σ ▷ Δ[1]) ≫ VerticalPath.ev p =
      top ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f.hom (𝟙 V : V ⟶ V).hom := by
    exact comp_whiskerRight_assoc _ _ _ _
  have := leftFibrations.rlp_monomorphisms_source V.property i hi
  have sq' : CommSq σ i (VerticalPath.source p) (bot ≫ Hom.points f) := ⟨
    ((VerticalPath.comp_source p σ).trans (congrArg (ι₀ ≫ ·) hσ)).trans <|
      ((ι₀_comp_assoc top _).trans (congrArg (top ≫ ·)
        (InfinityCat.pathFibreProduct.ι₀_homotopy f.hom (𝟙 V : V ⟶ V).hom))).trans
        ((Category.assoc top _ _).symm.trans
          ((congrArg (· ≫ Hom.points f) sq.w).trans (Category.assoc i bot _)))⟩
  obtain ⟨⟨L, hL₁, hL₂⟩⟩ := (this.sq_hasLift sq').exists_lift
  let T : Over (animatedAlgebras k) := Over.mk (bot ≫ X.proj)
  have hproj : L ≫ VerticalPath.proj p = T.hom := by
    rw [← VerticalPath.source_comp, reassoc_of% hL₂]
    exact congrArg (_ ≫ ·) (Over.w f.hom)
  let z := InfinityCat.pathFibreProduct.ofPath (f := f.hom) (g := (𝟙 V : V ⟶ V).hom)
    (T := T) (Over.homMk bot rfl)
    (Over.homMk (L ≫ VerticalPath.target p)
      ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (VerticalPath.target_comp p)).trans hproj)))
    ((L ▷ Δ[1]) ≫ VerticalPath.ev p)
    (by rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc, hproj]; rfl)
    ((VerticalPath.comp_source p L).symm.trans hL₂)
    ((VerticalPath.comp_target p L).symm.trans (Category.comp_id _).symm)
  have e₁ := InfinityCat.pathFibreProduct.ofPath_fst (f := f.hom) (g := (𝟙 V : V ⟶ V).hom)
    (T := T)
  refine ⟨⟨⟨z.left, ?_, ?_⟩⟩⟩
  · apply InfinityCat.pathFibreProduct.hom_ext
    · refine (Category.assoc i z.left _).trans ?_
      exact (congrArg (i ≫ ·) (congrArg Over.Hom.left (e₁ _ _ _ _ _ _))).trans sq.w.symm
    · refine (Category.assoc i z.left _).trans ?_
      refine (congrArg (i ≫ ·) (congrArg Over.Hom.left
        (InfinityCat.pathFibreProduct.ofPath_snd ..))).trans ?_
      refine ((Category.assoc i L _).symm.trans (congrArg (· ≫ VerticalPath.target p) hL₁)).trans ?_
      refine (((VerticalPath.comp_target p σ).trans (congrArg (ι₁ ≫ ·) hσ)).trans
        (ι₁_comp_assoc top _)).trans ?_
      refine congrArg (top ≫ ·) ?_
      exact (InfinityCat.pathFibreProduct.ι₁_homotopy f.hom (𝟙 V : V ⟶ V).hom).trans
        (Category.comp_id _)
    · refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
      refine (congrArg (i ▷ Δ[1] ≫ ·) (InfinityCat.pathFibreProduct.ofPath_homotopy ..)).trans ?_
      exact ((comp_whiskerRight_assoc _ _ _ _).symm.trans
        (congrArg (· ▷ Δ[1] ≫ VerticalPath.ev p) hL₁)).trans hσ
  · exact congrArg Over.Hom.left (e₁ _ _ _ _ _ _)

/-- With the identity of the base the second projection is a trivial fibration. -/
theorem rlp_monomorphisms_snd_id :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (fibreProduct.snd (𝟙 V) g)) := by
  rintro M N i hi
  refine ⟨fun {top bot} sq => ?_⟩
  let p := V.obj.hom
  let σ : M ⟶ VerticalPath p := top ≫ Limits.pullback.snd _ _
  have hσ : (σ ▷ Δ[1]) ≫ VerticalPath.ev p =
      top ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom g.hom := by
    exact comp_whiskerRight_assoc _ _ _ _
  have := leftFibrations.rlp_monomorphisms_target V.property i hi
  have sq' : CommSq σ i (VerticalPath.target p) (bot ≫ Hom.points g) := ⟨
    ((VerticalPath.comp_target p σ).trans (congrArg (ι₁ ≫ ·) hσ)).trans <|
      ((ι₁_comp_assoc top _).trans (congrArg (top ≫ ·)
        (InfinityCat.pathFibreProduct.ι₁_homotopy (𝟙 V : V ⟶ V).hom g.hom))).trans
        ((Category.assoc top _ _).symm.trans
          ((congrArg (· ≫ Hom.points g) sq.w).trans (Category.assoc i bot _)))⟩
  obtain ⟨⟨L, hL₁, hL₂⟩⟩ := (this.sq_hasLift sq').exists_lift
  let T : Over (animatedAlgebras k) := Over.mk (bot ≫ U.proj)
  have hproj : L ≫ VerticalPath.proj p = T.hom := by
    rw [← VerticalPath.target_comp, reassoc_of% hL₂]
    exact congrArg (_ ≫ ·) (Over.w g.hom)
  let z := InfinityCat.pathFibreProduct.ofPath (f := (𝟙 V : V ⟶ V).hom) (g := g.hom)
    (T := T) (Over.homMk (L ≫ VerticalPath.source p)
      ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) (VerticalPath.source_comp p)).trans hproj)))
    (Over.homMk bot rfl)
    ((L ▷ Δ[1]) ≫ VerticalPath.ev p)
    (by rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc, hproj]; rfl)
    ((VerticalPath.comp_source p L).symm.trans (Category.comp_id _).symm)
    ((VerticalPath.comp_target p L).symm.trans hL₂)
  have e₂ := InfinityCat.pathFibreProduct.ofPath_snd (f := (𝟙 V : V ⟶ V).hom) (g := g.hom)
    (T := T)
  refine ⟨⟨⟨z.left, ?_, ?_⟩⟩⟩
  · apply InfinityCat.pathFibreProduct.hom_ext
    · refine (Category.assoc i z.left _).trans ?_
      refine (congrArg (i ≫ ·) (congrArg Over.Hom.left
        (InfinityCat.pathFibreProduct.ofPath_fst ..))).trans ?_
      refine ((Category.assoc i L _).symm.trans (congrArg (· ≫ VerticalPath.source p) hL₁)).trans ?_
      refine (((VerticalPath.comp_source p σ).trans (congrArg (ι₀ ≫ ·) hσ)).trans
        (ι₀_comp_assoc top _)).trans ?_
      refine congrArg (top ≫ ·) ?_
      exact (InfinityCat.pathFibreProduct.ι₀_homotopy (𝟙 V : V ⟶ V).hom g.hom).trans
        (Category.comp_id _)
    · refine (Category.assoc i z.left _).trans ?_
      exact (congrArg (i ≫ ·) (congrArg Over.Hom.left (e₂ _ _ _ _ _ _))).trans sq.w.symm
    · refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
      refine (congrArg (i ▷ Δ[1] ≫ ·) (InfinityCat.pathFibreProduct.ofPath_homotopy ..)).trans ?_
      exact ((comp_whiskerRight_assoc _ _ _ _).symm.trans
        (congrArg (· ▷ Δ[1] ≫ VerticalPath.ev p) hL₁)).trans hσ
  · exact congrArg Over.Hom.left (e₂ _ _ _ _ _ _)

/-- Over each algebra the fibre product is the homotopy fibre product of the spaces of points,
and its two projections are the projections of that. -/
theorem exists_fibre_iso_hoPullback (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : Limits.pullback (fibreProduct f g).proj (SSet.const (X := Δ[0]) A) ≅
        HigherCat.hoPullback (pullbackFibreMap (Hom.points f) (Over.w f.hom) (SSet.const A))
          (pullbackFibreMap (Hom.points g) (Over.w g.hom) (SSet.const A)),
      e.hom ≫ HigherCat.hoPullback.fst _ _ =
          pullbackFibreMap (Hom.points (fibreProduct.fst f g)) (Over.w _) (SSet.const A) ∧
        e.hom ≫ HigherCat.hoPullback.snd _ _ =
          pullbackFibreMap (Hom.points (fibreProduct.snd f g)) (Over.w _) (SSet.const A) :=
  have := InfinityCat.pathFibreProduct.isIso_toFibreHoPullback f.hom g.hom A
  ⟨@asIso _ _ _ _ (InfinityCat.pathFibreProduct.toFibreHoPullback f.hom g.hom A) this,
    by erw [asIso_hom, InfinityCat.pathFibreProduct.toFibreHoPullback, HigherCat.hoPullback.mk_fst]
       rfl,
    by erw [asIso_hom, InfinityCat.pathFibreProduct.toFibreHoPullback, HigherCat.hoPullback.mk_snd]
       rfl⟩

variable [Algebra ℚ k]

/-- The transformation starts at pullback along `f` and then along the first projection. -/
theorem ι₀_pullbackTransformation :
    ι₀ ≫ fibreProduct.pullbackTransformation f g =
      underlyingPullback f ≫ underlyingPullback (fibreProduct.fst f g) := by
  rw [(QCohSanity.underlyingPullback_comp (fibreProduct.fst f g) f).1,
    ← cancel_mono (QCoh (fibreProduct f g)).ι,
    (QCohSanity.underlyingPullback_comp (fibreProduct.fst f g ≫ f) (𝟙 V)).2,
    fibreProduct.pullbackTransformation]
  exact (congrArg (· ≫ (QCoh (fibreProduct f g)).ι)
    (PullbackHomotopySanity.ι₀_pullbackHomotopy (X := fibreProduct f g)
      (fibreProduct.fst f g ≫ f) _ _ (ι₀_homotopy f g))).trans
    (InfinityCat.underlyingMap_ι _ _)

/-- The transformation ends at pullback along `g` and then along the second projection. -/
theorem ι₁_pullbackTransformation :
    ι₁ ≫ fibreProduct.pullbackTransformation f g =
      underlyingPullback g ≫ underlyingPullback (fibreProduct.snd f g) := by
  rw [(QCohSanity.underlyingPullback_comp (fibreProduct.snd f g) g).1,
    ← cancel_mono (QCoh (fibreProduct f g)).ι,
    (QCohSanity.underlyingPullback_comp (fibreProduct.snd f g ≫ g) (𝟙 V)).2,
    fibreProduct.pullbackTransformation]
  exact (congrArg (· ≫ (QCoh (fibreProduct f g)).ι)
    (PullbackHomotopySanity.ι₁_pullbackHomotopy (X := fibreProduct f g)
      (fibreProduct.snd f g ≫ g) _ _ (ι₁_homotopy f g))).trans
    (InfinityCat.underlyingMap_ι _ _)

/-- Along a strict cone the transformation is constant. -/
theorem lift_pullbackTransformation {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U)
    (h : a ≫ f = b ≫ g) :
    fibreProduct.pullbackTransformation f g ≫
        underlyingPullback (ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift a.hom b.hom
          (congrArg (fun m => m.hom) h)) : T ⟶ fibreProduct f g) =
      CartesianMonoidalCategory.fst _ _ ≫ underlyingPullback (a ≫ f) := by
  have hc : CartesianMonoidalCategory.fst _ _ ≫ Hom.points (a ≫ f) =
      (Hom.points (ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift a.hom b.hom
          (congrArg (fun m => m.hom) h)) : T ⟶ fibreProduct f g) ▷ Δ[1]) ≫
        InfinityCat.pathFibreProduct.homotopy f.hom g.hom :=
    (InfinityCat.FibrewisePathsSanity.lift_homotopy a.hom b.hom
      (congrArg (fun m => m.hom) h)).symm
  have hh' : (CartesianMonoidalCategory.fst T.points Δ[1] ≫ Hom.points (a ≫ f)) ≫ V.proj =
      CartesianMonoidalCategory.fst _ _ ≫ T.proj := by
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) (Over.w (a ≫ f).hom)
  rw [← pullbackHomotopy_const (a ≫ f) hh' rfl]
  exact (pullbackHomotopy_precomp _ _ (fibreProduct.homotopy_proj f g) hh' hc).symm

/-- The transformation is invertible: the square of pullbacks commutes. -/
theorem isInvertibleTransformation_pullbackTransformation :
    InfinityCat.IsInvertibleTransformation (fibreProduct.pullbackTransformation f g) :=
  PullbackHomotopySanity.isInvertibleTransformation_pullbackHomotopy (X := fibreProduct f g) _ _

/-- A square that commutes up to a path comes from a map to the fibre product, along which the
transformation is that of the path. -/
theorem exists_hom_pullbackTransformation {T : Prestack k} (a : T ⟶ X) (b : T ⟶ U)
    (G : T.points ⊗ Δ[1] ⟶ V.points)
    (hG : G ≫ V.proj = CartesianMonoidalCategory.fst _ _ ≫ T.proj)
    (h₀ : ι₀ ≫ G = Hom.points (a ≫ f)) (h₁ : ι₁ ≫ G = Hom.points (b ≫ g)) :
    ∃ φ : T ⟶ fibreProduct f g, φ ≫ fibreProduct.fst f g = a ∧ φ ≫ fibreProduct.snd f g = b ∧
      fibreProduct.pullbackTransformation f g ≫ underlyingPullback φ = pullbackHomotopy G hG := by
  obtain ⟨φ, ⟨ha, hb, hφ⟩, -⟩ := existsUnique_hom f g a b G hG h₀ h₁
  exact ⟨φ, ha, hb,
    (pullbackHomotopy_precomp φ _ (fibreProduct.homotopy_proj f g) hG hφ.symm).symm⟩

open NegatedSheavesSanity PullbackHomotopySanity in
variable (k) in
/-- Example: the automorphism `-1` of the identity of the classifying prestack of the signs is a
map to the fibre product of two copies of it, with both projections the identity.  Along this map
the transformation negates a sheaf that is free of rank one, the twisted structure sheaf. -/
theorem exists_negatesFree_pullbackTransformation :
    ∃ φ : classifyingSigns k ⟶ fibreProduct (𝟙 _) (𝟙 _),
      φ ≫ fibreProduct.fst _ _ = 𝟙 _ ∧ φ ≫ fibreProduct.snd _ _ = 𝟙 _ ∧
        NegatesFree (fibreProduct.pullbackTransformation (𝟙 _) (𝟙 _) ≫
          underlyingPullback φ ≫ (QCoh _).ι) := by
  obtain ⟨h₀, h₁⟩ := ends_signAutomorphism k
  obtain ⟨φ, ha, hb, hφ⟩ := exists_hom_pullbackTransformation (𝟙 (classifyingSigns k)) (𝟙 _)
    (𝟙 _) (𝟙 _) _ (ClassicalPrestack.deRhamHomotopy_proj (signAutomorphism k)) h₀ h₁
  refine ⟨φ, ha, hb, ?_⟩
  rw [← Category.assoc, hφ]
  exact negatesFree_pullbackHomotopy k

end DerivedGeometry.Prestack.PrestackFibreProductSanity
