import Canon.InfinityCat.LeftBaseChange
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.LeftExchange
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Base change for left adjointable maps of prestacks

If `f : X ⟶ V` is left adjointable at the identity of `V`, then for every `g : U ⟶ V` an arrow
universal to pullback along `f` gives, pulled back to the fibre product and followed by the
transformation of its paths, one universal to pullback along the projection to `U`.  So left
adjoints of the two pullbacks satisfy base change.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `DerivedGeometry.Prestack.IsLeftAdjointableAt.isKeptUniversal_proj`,
  `DerivedGeometry.Prestack.IsLeftAdjointableAt.isUniversalArrowTo_fst`: universal arrows.
* `DerivedGeometry.Prestack.IsLeftAdjointableAt.satisfiesLeftBaseChange`: base change, and
  `IsLeftAdjointableAt.satisfiesLeftBaseChange_of_eq` for squares isomorphic to the fibre product.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V : Prestack k}

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback of sheaves along the identity. -/
theorem sheafPullback_id (S : Prestack k) : sheafPullback (𝟙 S) = 𝟭 _ := by
  rw [sheafPullback, op_id, qcohHo.map_id]
  rfl

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback along a map with a section giving an equivalence of sheaves is one. -/
theorem isEquivalence_sheafPullback_of_section {S T : Prestack k} (φ : S ⟶ T) (s : T ⟶ S)
    (hs : s ≫ φ = 𝟙 T) [(sheafPullback s).IsEquivalence] :
    (sheafPullback φ).IsEquivalence := by
  have : (sheafPullback φ ⋙ sheafPullback s).IsEquivalence := by
    rw [← sheafPullback_comp, hs, sheafPullback_id]
    infer_instance
  exact Functor.isEquivalence_of_comp_right (sheafPullback φ) (sheafPullback s)

/-- The fibre product with the identity has the sheaves of the first factor. -/
theorem isEquivalence_sheafPullback_fst_id (f : X ⟶ V) :
    (sheafPullback (fibreProduct.fst f (𝟙 V))).IsEquivalence := by
  have hV : SSet.leftFibrations (𝟙 V : V ⟶ V).hom.left :=
    leftHornInclusions.rlp.id_mem _
  have h : IsPullback (𝟙 X : X ⟶ X).hom.left f.hom.left f.hom.left (𝟙 V : V ⟶ V).hom.left :=
    show IsPullback (𝟙 X.obj.left) f.hom.left f.hom.left (𝟙 V.obj.left) from
      IsPullback.of_horiz_isIso ⟨by simp⟩
  have w : (𝟙 X : X ⟶ X) ≫ f = f ≫ 𝟙 V := by rw [Category.id_comp, Category.comp_id]
  have := isEquivalence_qcohHo_map_lift_right (𝟙 X) f hV h w
  exact isEquivalence_sheafPullback_of_section _ _ (fibreProduct.lift_fst (𝟙 X) f w)

/-- The path replacement of the identity has the sheaves of the target. -/
theorem isEquivalence_sheafPullback_proj_id (V : Prestack k) :
    (sheafPullback (pathReplacement.proj (𝟙 V))).IsEquivalence := by
  have := isEquivalence_qcohHo_map_incl (𝟙 V)
  exact isEquivalence_sheafPullback_of_section _ (pathReplacement.incl (𝟙 V))
    (fibreProduct.lift_fst (f := 𝟙 V) (g := 𝟙 V) (𝟙 V) (𝟙 V) rfl)

/-- **Universal arrows to pullback along `f` stay universal over the path replacement of every
point.** -/
theorem IsLeftAdjointableAt.isKeptUniversal_proj {f : X ⟶ V}
    (hf : IsLeftAdjointableAt f (𝟙 V)) (g : U ⟶ V) {M : qcohHo.obj (op X)}
    {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback f).obj N}
    (hη : (sheafPullback f).IsUniversalArrowTo η) :
    IsKeptUniversal (fibreProduct.toPathReplacement_proj f g).symm η := by
  have := isEquivalence_sheafPullback_fst_id f
  have := isEquivalence_sheafPullback_proj_id V
  have sq : sheafPullback f ⋙ sheafPullback (fibreProduct.fst f (𝟙 V)) =
      sheafPullback (pathReplacement.proj (𝟙 V)) ⋙
        sheafPullback (fibreProduct.toPathReplacement f (𝟙 V)) :=
    sheafPullback_square (fibreProduct.toPathReplacement_proj f (𝟙 V)).symm
  have h₁ := (Functor.IsUniversalArrowTo.map_equivalence_congr_iff sq η).2 hη
  obtain ⟨N₂, η₂, hη₂, hk⟩ := hf ((sheafPullback (fibreProduct.fst f (𝟙 V))).obj M)
  have hr : g ≫ 𝟙 V = g := Category.comp_id g
  have hpush := Functor.IsUniversalArrowTo.map_of_unique
    (sheafPullback_square (toPathReplacement_mapRight f g hr).symm) hη₂ h₁ (hk U g g hr)
  -- the pulled arrow is that of `η`, read at equal objects
  have em : fibreProduct.mapRight f g hr ≫ fibreProduct.fst f (𝟙 V) = fibreProduct.fst f g :=
    fibreProduct.mapRight_fst g hr
  have ew : fibreProduct.mapRight (𝟙 V) g hr ≫ pathReplacement.proj (𝟙 V) =
      pathReplacement.proj g :=
    fibreProduct.mapRight_fst g hr
  have hM : (sheafPullback (fibreProduct.fst f g)).obj M =
      (sheafPullback (fibreProduct.mapRight f g hr)).obj
        ((sheafPullback (fibreProduct.fst f (𝟙 V))).obj M) := by
    rw [← em, sheafPullback_comp]
    rfl
  have hN : (sheafPullback (fibreProduct.mapRight (𝟙 V) g hr)).obj
      ((sheafPullback (pathReplacement.proj (𝟙 V))).obj N) =
        (sheafPullback (pathReplacement.proj g)).obj N := by
    rw [← ew, sheafPullback_comp]
    rfl
  have hn := CategoryTheory.Functor.congr_hom
    ((congrArg sheafPullback em).symm.trans (sheafPullback_comp _ _)) η
  have h₂ := (Functor.IsUniversalArrowTo.postcomp_iff (eqToHom hN) _).2
    ((Functor.IsUniversalArrowTo.precomp_iff (eqToHom hM) _).2 hpush)
  rw [IsKeptUniversal]
  convert h₂ using 1
  simp [hn, eqToHom_map]

/-- **Universal arrows to pullback along `f` push to the fibre product.**  They become universal
to pullback along the projection to `U` after any isomorphism to a pullback from `U` of sheaves
on the path replacement. -/
theorem IsLeftAdjointableAt.isUniversalArrowTo_fst {f : X ⟶ V}
    (hf : IsLeftAdjointableAt f (𝟙 V)) (g : U ⟶ V) {M : qcohHo.obj (op X)}
    {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback f).obj N}
    (hη : (sheafPullback f).IsUniversalArrowTo η) {Z : qcohHo.obj (op U)}
    (τ : (sheafPullback (pathReplacement.proj g)).obj N ⟶
      (sheafPullback (fibreProduct.snd (𝟙 V) g)).obj Z) [IsIso τ] :
    (sheafPullback (fibreProduct.snd f g)).IsUniversalArrowTo
      ((sheafPullback (fibreProduct.fst f g)).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          (sheafPullback_square (fibreProduct.toPathReplacement_proj f g).symm) N) ≫
        (sheafPullback (fibreProduct.toPathReplacement f g)).map τ ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          ((sheafPullback_comp _ _).symm.trans
            (congrArg sheafPullback (fibreProduct.toPathReplacement_snd f g))) Z)) := by
  have key := hf.isKeptUniversal_proj g hη
  have hτ := (Functor.IsUniversalArrowTo.postcomp_iff τ _).2 key
  have : (sheafPullback (fibreProduct.snd (𝟙 V) g)).IsEquivalence :=
    isEquivalence_qcohHo_map_of_rlp _
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property)
  have hid : (sheafPullback (fibreProduct.snd (𝟙 V) g)).IsUniversalArrowTo
      (𝟙 ((sheafPullback (fibreProduct.snd (𝟙 V) g)).obj Z)) := fun W => by
    simp only [Category.id_comp]
    exact ⟨Functor.map_injective _, Functor.map_surjective _⟩
  have hc := Functor.IsUniversalArrowTo.of_comp
    (show sheafPullback (fibreProduct.snd f g) = sheafPullback (fibreProduct.snd (𝟙 V) g) ⋙
        sheafPullback (fibreProduct.toPathReplacement f g) by
      rw [← sheafPullback_comp, fibreProduct.toPathReplacement_snd]) hτ hid
  simpa using hc

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] in
/-- The classes of edges with one simplex agree up to the equalities of their ends. -/
theorem homMk_eq_of_edge_eq {S : SSet.{u + 1}} [Quasicategory S] {x y x' y' : S _⦋0⦌}
    (e : Edge x y) (e' : Edge x' y') (h : e.edge = e'.edge) :
    HomotopyCategory.homMk e'.toTruncated =
      eqToHom (congrArg HomotopyCategory.mk (e'.src_eq.symm.trans
        ((congrArg (S.δ 1) h.symm).trans e.src_eq))) ≫
      HomotopyCategory.homMk e.toTruncated ≫
      eqToHom (congrArg HomotopyCategory.mk (e.tgt_eq.symm.trans
        ((congrArg (S.δ 0) h).trans e'.tgt_eq))) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl := SSet.Edge.ext h
  simp

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The transformation of a fibre product starts at pullback along `f`, then the first
projection. -/
theorem ι₀_pullbackTransformation_eq (f : X ⟶ V) (g : U ⟶ V) :
    ι₀ ≫ fibreProduct.pullbackTransformation f g =
      underlyingPullback f ≫ underlyingPullback (fibreProduct.fst f g) :=
  (lift_const_pullbackHomotopy (fibreProduct.fst f g ≫ f) _ _ _
    (InfinityCat.pathFibreProduct.ι₀_homotopy f.hom g.hom)).trans (underlyingPullback_comp _ _)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The transformation of a fibre product ends at pullback along `g`, then the second
projection. -/
theorem ι₁_pullbackTransformation_eq (f : X ⟶ V) (g : U ⟶ V) :
    ι₁ ≫ fibreProduct.pullbackTransformation f g =
      underlyingPullback g ≫ underlyingPullback (fibreProduct.snd f g) :=
  (lift_const_pullbackHomotopy (fibreProduct.snd f g ≫ g) _ _ _
    (InfinityCat.pathFibreProduct.ι₁_homotopy f.hom g.hom)).trans (underlyingPullback_comp _ _)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The component of the transformation of a fibre product is that of the path replacement pulled
back to the fibre product. -/
theorem edge_pullbackTransformation_map (f : X ⟶ V) (g : U ⟶ V)
    (y : (QCoh V : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback (fibreProduct.toPathReplacement f g)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫
          fibreProduct.pullbackTransformation (𝟙 V) g)) =
      SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫
        fibreProduct.pullbackTransformation f g) := by
  rw [pullbackTransformation_eq_comp f g]
  rfl

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The class of the value of pullback along a composite is the value on the class. -/
theorem sheafPullback_obj_mk_eq {S T W : Prestack k} (b : T ⟶ W) (a : S ⟶ T) {c : S ⟶ W}
    (h : a ≫ b = c) (y : (QCoh W : SSet.{u + 1}) _⦋0⦌) :
    (sheafPullback c).obj (HomotopyCategory.mk y) =
      HomotopyCategory.mk (V := (truncation 2).obj (QCoh S : SSet.{u + 1}))
        ((underlyingPullback b ≫ underlyingPullback a).app _ y) := by
  subst h
  rw [← underlyingPullback_comp]
  rfl

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- An equality before the class of an edge passes through pullback into the equalities around
the class of its image. -/
theorem eqToHom_comp_sheafPullback_map_homMk {S T : Prestack k} (φ : S ⟶ T)
    [Quasicategory (QCoh S : SSet.{u + 1})] {a : qcohHo.obj (op T)}
    {x x' : (QCoh T : SSet.{u + 1}) _⦋0⦌} {z z' : (QCoh S : SSet.{u + 1}) _⦋0⦌}
    (p : a = HomotopyCategory.mk x) (e : Edge x x') (e' : Edge z z')
    (h : (e.map (underlyingPullback φ)).edge = e'.edge)
    (q : (HomotopyCategory.mk z : qcohHo.obj (op S)) = (sheafPullback φ).obj a)
    (r : (sheafPullback φ).obj (HomotopyCategory.mk x') = HomotopyCategory.mk z') :
    eqToHom q ≫ (sheafPullback φ).map (eqToHom p ≫ HomotopyCategory.homMk e.toTruncated) ≫
        eqToHom r =
      HomotopyCategory.homMk e'.toTruncated := by
  subst p
  refine (congrArg (fun m => eqToHom q ≫ (sheafPullback φ).map m ≫ eqToHom r)
    (Category.id_comp _)).trans ?_
  exact (homMk_eq_of_edge_eq (e.map (underlyingPullback φ)) e' h).symm

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The transformation of a path replacement has isomorphisms as components, read from pullback
along the projection. -/
theorem exists_component_pullbackTransformation [Quasicategory (DGAlgebra k)]
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k))
    (hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1})) (f : X ⟶ V) (g : U ⟶ V)
    (y : (QCoh V : SSet.{u + 1}) _⦋0⦌) :
    ∃ τ : (sheafPullback (pathReplacement.proj g)).obj (HomotopyCategory.mk y) ⟶
        (sheafPullback (fibreProduct.snd (𝟙 V) g)).obj
          (HomotopyCategory.mk ((underlyingPullback g).app _ y)),
      IsIso τ ∧
        (eqToHom (CategoryTheory.Functor.congr_obj
          (sheafPullback_square (fibreProduct.toPathReplacement_proj f g).symm)
            (HomotopyCategory.mk y)) ≫
        (sheafPullback (fibreProduct.toPathReplacement f g)).map τ ≫
        eqToHom (CategoryTheory.Functor.congr_obj
          ((sheafPullback_comp _ _).symm.trans
            (congrArg sheafPullback (fibreProduct.toPathReplacement_snd f g)))
          (HomotopyCategory.mk ((underlyingPullback g).app _ y))) :
          (sheafPullback (fibreProduct.fst f g)).obj
            (HomotopyCategory.mk ((underlyingPullback f).app _ y)) ⟶ _) =
        InfinityCat.HoCat.component (C := ⟨_, hQ V⟩) (D := ⟨_, hQ (fibreProduct f g)⟩)
          (f := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ X⟩) (underlyingPullback f) ≫
            ObjectProperty.homMk (underlyingPullback (fibreProduct.fst f g)))
          (g := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ U⟩) (underlyingPullback g) ≫
            ObjectProperty.homMk (underlyingPullback (fibreProduct.snd f g)))
          (fibreProduct.pullbackTransformation f g)
          (ι₀_pullbackTransformation_eq f g) (ι₁_pullbackTransformation_eq f g) y := by
  have := hQ (fibreProduct f g)
  let P : QCat.{u + 1} := ⟨_, hQ (pathReplacement g)⟩
  let f₀ : (⟨_, hQ V⟩ : QCat.{u + 1}) ⟶ P := ObjectProperty.homMk
    (underlyingPullback (𝟙 V) ≫ underlyingPullback (pathReplacement.proj g))
  let g₀ : (⟨_, hQ V⟩ : QCat.{u + 1}) ⟶ P := ObjectProperty.homMk
    (underlyingPullback g ≫ underlyingPullback (fibreProduct.snd (𝟙 V) g))
  let ε := InfinityCat.TwoCells.componentEdge (f := f₀) (g := g₀)
    (fibreProduct.pullbackTransformation (𝟙 V) g) (ι₀_pullbackTransformation_eq (𝟙 V) g)
    (ι₁_pullbackTransformation_eq (𝟙 V) g) y
  have hε : IsIso (HomotopyCategory.homMk ε.toTruncated) :=
    (InfinityCat.TwoCells.isInvertibleTransformation_iff_isIso (f := f₀) (g := g₀) _ _ _).1
      (isInvertibleTransformation_pullbackHomotopy hm _ _) y
  have ep : (sheafPullback (pathReplacement.proj g)).obj (HomotopyCategory.mk y) =
      HomotopyCategory.mk (V := (truncation 2).obj (QCoh (pathReplacement g) : SSet.{u + 1}))
        (f₀.hom.app _ y) :=
    sheafPullback_obj_mk_eq (𝟙 V) (pathReplacement.proj g) (Category.comp_id _) y
  refine ⟨eqToHom ep ≫ HomotopyCategory.homMk ε.toTruncated, @IsIso.comp_isIso _ _ _ _ _ _ _
    ⟨⟨eqToHom ep.symm, eqToHom_trans _ _, eqToHom_trans _ _⟩⟩ hε, ?_⟩
  exact eqToHom_comp_sheafPullback_map_homMk (fibreProduct.toPathReplacement f g) ep ε
    (InfinityCat.TwoCells.componentEdge (C := ⟨_, hQ V⟩) (D := ⟨_, hQ (fibreProduct f g)⟩)
      (f := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ X⟩) (underlyingPullback f) ≫
        ObjectProperty.homMk (underlyingPullback (fibreProduct.fst f g)))
      (g := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ U⟩) (underlyingPullback g) ≫
        ObjectProperty.homMk (underlyingPullback (fibreProduct.snd f g)))
      (fibreProduct.pullbackTransformation f g) (ι₀_pullbackTransformation_eq f g)
      (ι₁_pullbackTransformation_eq f g) y)
    (edge_pullbackTransformation_map f g y) _ _

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] in
/-- Equalities around two composed arrows fuse. -/
theorem eqToHom_glue {D : Type*} [Category* D] {P P' Q Q' R R' E : D} {mη : P ⟶ Q}
    {mη' : P' ⟶ Q'} {me : Q ⟶ R} {me' : Q' ⟶ R'} (hP : P' = P) (hQ : Q = Q') (hQ' : Q' = Q)
    (hR : R = R') (hη : mη' = eqToHom hP ≫ mη ≫ eqToHom hQ)
    (he : me' = eqToHom hQ' ≫ me ≫ eqToHom hR) (q : R = E) (q' : R' = E) :
    mη' ≫ me' ≫ eqToHom q' = eqToHom hP ≫ (mη ≫ me) ≫ eqToHom q := by
  subst hP hQ hR q
  simp [hη, he]

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- An arrow followed by the class of an edge that is universal for pullback along `b` stays so
when pulled back along an equivalence `c`, read on the composites. -/
theorem isUniversalArrowTo_comp_of_map {S T W Z : Prestack k} (c : S ⟶ T) (a : T ⟶ W) (b : T ⟶ Z)
    [Quasicategory (QCoh S : SSet.{u + 1})] [(sheafPullback c).IsEquivalence]
    {M : qcohHo.obj (op W)} {w : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    {v : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (η : M ⟶ HomotopyCategory.mk w)
    (e : Edge ((underlyingPullback a).app _ w) ((underlyingPullback b).app _ v))
    (e' : Edge ((underlyingPullback (c ≫ a)).app _ w) ((underlyingPullback (c ≫ b)).app _ v))
    (h : (e.map (underlyingPullback c)).edge = e'.edge)
    (hu : Functor.IsUniversalArrowTo (sheafPullback b) (N := HomotopyCategory.mk v)
      ((sheafPullback a).map η ≫ HomotopyCategory.homMk e.toTruncated)) :
    Functor.IsUniversalArrowTo (sheafPullback (c ≫ b)) (N := HomotopyCategory.mk v)
      ((sheafPullback (c ≫ a)).map η ≫ HomotopyCategory.homMk e'.toTruncated) := by
  have sq : sheafPullback b ⋙ sheafPullback c = 𝟭 _ ⋙ sheafPullback (c ≫ b) := by
    rw [← sheafPullback_comp]
    rfl
  have h' := (Functor.IsUniversalArrowTo.map_equivalence_congr_iff sq _).2 hu
  have e₁ := Functor.map_comp (sheafPullback c) ((sheafPullback a).map η)
    (HomotopyCategory.homMk e.toTruncated)
  have h'' := (congrArg (fun m => (sheafPullback (c ≫ b)).IsUniversalArrowTo
    (m ≫ eqToHom (CategoryTheory.Functor.congr_obj sq (HomotopyCategory.mk v)))) e₁).mp h'
  have key := eqToHom_glue _ _ _ _
    (CategoryTheory.Functor.congr_hom (sheafPullback_comp c a) η)
    (homMk_eq_of_edge_eq (e.map (underlyingPullback c)) e' h)
    (CategoryTheory.Functor.congr_obj sq (HomotopyCategory.mk v)) rfl
  refine (congrArg (fun m => Functor.IsUniversalArrowTo (sheafPullback (c ≫ b))
    (N := HomotopyCategory.mk v) ((sheafPullback (c ≫ a)).map η ≫ m)) (Category.comp_id _)).mp ?_
  exact (congrArg (sheafPullback (c ≫ b)).IsUniversalArrowTo key).mpr
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 h'')

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback along an isomorphism is an equivalence of sheaves. -/
theorem isEquivalence_sheafPullback_of_isIso {S T : Prestack k} (c : S ⟶ T) [IsIso c] :
    (sheafPullback c).IsEquivalence :=
  (Cat.equivOfIso (asIso (qcohHo.map c.op))).isEquivalence_functor

/-- Base change for a square isomorphic to that of the fibre product, with the transformation
that corresponds to the paths. -/
theorem IsLeftAdjointableAt.satisfiesLeftBaseChange_of_eq [Quasicategory (DGAlgebra k)]
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k))
    (hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1})) {f : X ⟶ V}
    (hf : IsLeftAdjointableAt f (𝟙 V)) (g : U ⟶ V) {T : Prestack k}
    (c : T ⟶ fibreProduct f g) [IsIso c] {p : T ⟶ X} {q : T ⟶ U}
    (hp : p = c ≫ fibreProduct.fst f g) (hq : q = c ≫ fibreProduct.snd f g)
    {β : (QCoh V : SSet.{u + 1}) ⊗ Δ[1] ⟶ QCoh T}
    (hβ : β = fibreProduct.pullbackTransformation f g ≫ underlyingPullback c)
    {L : (⟨_, hQ X⟩ : QCat.{u + 1}) ⟶ ⟨_, hQ V⟩}
    (adj : InfinityCat.Adjunction L (ObjectProperty.homMk (underlyingPullback f)))
    {L' : (⟨_, hQ T⟩ : QCat.{u + 1}) ⟶ ⟨_, hQ U⟩}
    (adj' : InfinityCat.Adjunction L' (ObjectProperty.homMk (underlyingPullback q))) :
    InfinityCat.SatisfiesLeftBaseChange adj adj'
      (ObjectProperty.homMk (underlyingPullback p))
      (ObjectProperty.homMk (underlyingPullback g)) β := by
  subst hp hq hβ
  have := hQ T
  have := hQ (fibreProduct f g)
  have := isEquivalence_sheafPullback_of_isIso c
  have β₀ : ι₀ ≫ fibreProduct.pullbackTransformation f g ≫ underlyingPullback c =
      underlyingPullback f ≫ underlyingPullback (c ≫ fibreProduct.fst f g) := by
    rw [reassoc_of% (ι₀_pullbackTransformation_eq f g), ← underlyingPullback_comp c]
  have β₁ : ι₁ ≫ fibreProduct.pullbackTransformation f g ≫ underlyingPullback c =
      underlyingPullback g ≫ underlyingPullback (c ≫ fibreProduct.snd f g) := by
    rw [reassoc_of% (ι₁_pullbackTransformation_eq f g), ← underlyingPullback_comp c]
  refine InfinityCat.Adjunction.satisfiesLeftBaseChange_of_isUniversalArrowTo adj adj' β₀ β₁
    fun M y η hη => ?_
  obtain ⟨τ, hτ, e⟩ := exists_component_pullbackTransformation hm hQ f g y
  have h := (congrArg (fun m => (sheafPullback (fibreProduct.snd f g)).IsUniversalArrowTo
    ((sheafPullback (fibreProduct.fst f g)).map η ≫ m)) e).mp (hf.isUniversalArrowTo_fst g hη τ)
  let ε : Edge ((underlyingPullback (fibreProduct.fst f g)).app _ ((underlyingPullback f).app _ y))
      ((underlyingPullback (fibreProduct.snd f g)).app _ ((underlyingPullback g).app _ y)) :=
    (InfinityCat.TwoCells.componentEdge (C := ⟨_, hQ V⟩) (D := ⟨_, hQ (fibreProduct f g)⟩)
      (f := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ X⟩) (underlyingPullback f) ≫
        ObjectProperty.homMk (underlyingPullback (fibreProduct.fst f g)))
      (g := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ U⟩) (underlyingPullback g) ≫
        ObjectProperty.homMk (underlyingPullback (fibreProduct.snd f g)))
      (fibreProduct.pullbackTransformation f g) (ι₀_pullbackTransformation_eq f g)
      (ι₁_pullbackTransformation_eq f g) y)
  let ε' : Edge ((underlyingPullback (c ≫ fibreProduct.fst f g)).app _
        ((underlyingPullback f).app _ y))
      ((underlyingPullback (c ≫ fibreProduct.snd f g)).app _ ((underlyingPullback g).app _ y)) :=
    (InfinityCat.TwoCells.componentEdge (C := ⟨_, hQ V⟩) (D := ⟨_, hQ T⟩)
      (f := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ X⟩) (underlyingPullback f) ≫
        ObjectProperty.homMk (underlyingPullback (c ≫ fibreProduct.fst f g)))
      (g := ObjectProperty.homMk (X := ⟨_, hQ V⟩) (Y := ⟨_, hQ U⟩) (underlyingPullback g) ≫
        ObjectProperty.homMk (underlyingPullback (c ≫ fibreProduct.snd f g)))
      (fibreProduct.pullbackTransformation f g ≫ underlyingPullback c) β₀ β₁ y)
  have hεε : (ε.map (underlyingPullback c)).edge = ε'.edge :=
    (InfinityCat.HoCat.component_comp_map (fibreProduct.pullbackTransformation f g)
      (underlyingPullback c) y).symm
  exact isUniversalArrowTo_comp_of_map c (fibreProduct.fst f g) (fibreProduct.snd f g) η ε ε'
    hεε h

/-- **Base change for left adjointable maps**: left adjoints of pullback along `f` and along its
base change along `g` satisfy base change for the transformation of the paths. -/
theorem IsLeftAdjointableAt.satisfiesLeftBaseChange [Quasicategory (DGAlgebra k)]
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k))
    (hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1})) {f : X ⟶ V}
    (hf : IsLeftAdjointableAt f (𝟙 V)) (g : U ⟶ V)
    {L : (⟨_, hQ X⟩ : QCat.{u + 1}) ⟶ ⟨_, hQ V⟩}
    (adj : InfinityCat.Adjunction L (ObjectProperty.homMk (underlyingPullback f)))
    {L' : (⟨_, hQ (fibreProduct f g)⟩ : QCat.{u + 1}) ⟶ ⟨_, hQ U⟩}
    (adj' : InfinityCat.Adjunction L'
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.snd f g)))) :
    InfinityCat.SatisfiesLeftBaseChange adj adj'
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst f g)))
      (ObjectProperty.homMk (underlyingPullback g))
      (fibreProduct.pullbackTransformation f g) := by
  refine hf.satisfiesLeftBaseChange_of_eq hm hQ g (𝟙 _) (Category.id_comp _).symm
    (Category.id_comp _).symm ?_ adj adj'
  rw [underlyingPullback_id, Category.comp_id]

end DerivedGeometry.Prestack
