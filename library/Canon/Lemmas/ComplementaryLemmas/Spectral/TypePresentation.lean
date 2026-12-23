import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeSpectrum
import Canon.Lemmas.InfinityCat.CartesianSquareReplace

/-!
# Presentations of the opposite of the category of types

The finite families of types present the opposite of the category of types, with its coproduct,
over the finite pointed sets. A category over the finite pointed sets that is equivalent to the
finite families presents it too. So every commutative monoid is a coalgebra there, and its spectrum
takes values in commutative monoids of spaces.

## Main definitions

* `ComplementaryLemmas.TypePresentation`
* `ComplementaryLemmas.TypePresentation.coalgebra`
* `ComplementaryLemmas.TypePresentation.tensor`

## Main results

* `ComplementaryLemmas.TypePresentation.isCMonValued_mapsFrom`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

/-- An equivalence of categories over a base keeps Cartesian morphisms. -/
theorem isCartesianEdge_map_of_isEquivalence {𝒴 𝒳 B : Type u} [Category.{u} 𝒴] [Category.{u} 𝒳]
    [Category.{u} B] {Q : 𝒴 ⥤ B} {P : 𝒳 ⥤ B} (F : 𝒴 ⥤ 𝒳) [F.IsEquivalence] (hF : F ⋙ P = Q)
    {a b : 𝒴} (f : a ⟶ b) (h : IsCartesianEdge (nerveMap Q) (nerve.edgeMk f).edge) :
    IsCartesianEdge (nerveMap P) (nerve.edgeMk (F.map f)).edge := by
  subst hF
  refine (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff P _).2 fun x g w hw => ?_
  have h' := (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).1 h
  let e := F.objObjPreimageIso x
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := h' (F.preimage (e.hom ≫ g)) (P.map e.hom ≫ w) (by
    rw [Functor.comp_map, Functor.comp_map, F.map_preimage, P.map_comp, ← hw, Category.assoc])
  refine ⟨e.inv ≫ F.map k, ⟨?_, ?_⟩, fun l hl => ?_⟩
  · rw [P.map_comp, show P.map (F.map k) = _ from hk, ← P.map_comp_assoc, e.inv_hom_id,
      P.map_id, Category.id_comp]
  · rw [Category.assoc, ← F.map_comp, hk', F.map_preimage, e.inv_hom_id_assoc]
  · rw [← hu (F.preimage (e.hom ≫ l)) ⟨?_, F.map_injective ?_⟩, F.map_preimage,
      e.inv_hom_id_assoc]
    · rw [Functor.comp_map, F.map_preimage, P.map_comp, hl.1]
    · rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, hl.2]

section OfIso

variable {X Y : SSet.{u}} {q : X ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ}
  {p : Y ⟶ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ} (e : Y ≅ X) (h : e.hom ≫ q = p)

include h in
theorem isPullback_fiber_of_iso (v : (nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ) _⦋0⦌) :
    IsPullback (pullback.fst p (const (X := Δ[0]) v) ≫ e.hom) (pullback.snd _ _) q (const v) :=
  (IsPullback.of_hasPullback p (const v)).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans h.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- An isomorphism over the base gives an isomorphism of the fibres. -/
def fibreOfIso (v : (nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ) _⦋0⦌) : fiber p v ≅ fiber q v :=
  (isPullback_fiber_of_iso e h v).isoPullback

include h in
/-- An isomorphism over the base keeps Cartesian edges. -/
theorem isCartesianEdge_of_iso {a : Y _⦋1⦌} (ha : IsCartesianEdge p a) :
    IsCartesianEdge q (e.hom.app _ a) := by
  refine InfinityCat.IsCartesianEdge.of_isPullback (t := e.inv) (p := p) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨?_⟩) ?_
  · rw [Category.comp_id, ← h, e.inv_hom_id_assoc]
  · exact (congrArg (fun k : Y ⟶ Y => k.app _ a) e.hom_inv_id).symm ▸ ha

theorem fibreOfIso_hom_fst (v : (nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ) _⦋0⦌) :
    (fibreOfIso e h v).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom :=
  (isPullback_fiber_of_iso e h v).isoPullback_hom_fst

/-- A tensor product of tuples, carried along an isomorphism over the base. -/
def TensorOfTuples.ofIso (T : TensorOfTuples p) : TensorOfTuples q where
  toMap := e.inv ≫ T.toMap ≫ (fibreOfIso e h _).hom
  restrict := by
    rw [← cancel_epi (fibreOfIso e h _).hom, ← Category.assoc, fibreOfIso_hom_fst, Category.assoc,
      e.hom_inv_id_assoc, reassoc_of% T.restrict, Category.comp_id]
  isInvertible {x y} n a h1 h2 := by
    have h' : e.symm.hom ≫ p = q := (Iso.inv_comp_eq e).2 h.symm
    exact (T.isInvertible n (a.map e.inv) ((congrArg (fun k : X ⟶ _ => k.app _ a.edge) h').trans h1)
      (isCartesianEdge_of_iso e.symm h' h2)).map (fibreOfIso e h _).hom

/-- A commutative coalgebra, carried along an isomorphism over the base. -/
def commCoalgebraOfIso (A : CommCoalgebraObject p) : CommCoalgebraObject q where
  sec := A.sec ≫ e.hom
  sec_proj := by rw [Category.assoc, h, A.sec_proj]
  map_inert a ha := isCartesianEdge_of_iso e h (A.map_inert a ha)

theorem sec_comp_toMap_ofIso (A : CommCoalgebraObject p) (T : TensorOfTuples p) :
    (commCoalgebraOfIso e h A).sec ≫ (T.ofIso e h).toMap =
      (A.sec ≫ T.toMap) ≫ (fibreOfIso e h _).hom := by
  simp only [commCoalgebraOfIso, TensorOfTuples.ofIso, Category.assoc, e.hom_inv_id_assoc]

end OfIso

/-- An automorphism of the pointed set `⟨1⟩` is the identity. -/
theorem eq_id_of_isIso (f : (show FinBasedSet.Skel from (1 : ℕ)) ⟶
    (show FinBasedSet.Skel from (1 : ℕ))) [IsIso f] : f = 𝟙 _ := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  have h0 : (inv f).hom.hom.toFun none = none := (inv f).hom.hom.map_point
  have h (x : Option (Fin 1)) : (inv f).hom.hom.toFun (f.hom.hom.toFun x) = x :=
    congrArg (fun g : (show FinBasedSet.Skel from (1 : ℕ)) ⟶ (show FinBasedSet.Skel from (1 : ℕ)) =>
      g.hom.hom.toFun x) (IsIso.hom_inv_id f)
  rcases x with _ | i
  · exact f.hom.hom.map_point
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (fun hx : f.hom.hom.toFun (some i) = none =>
      Option.some_ne_none i ((h (some i)).symm.trans ((congrArg _ hx).trans h0)))
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j i))

/-- A presentation of the opposite of the category of types, with its coproduct, over the finite
pointed sets: the nerve of a category over them that is equivalent to the finite families. -/
structure TypePresentation {X : SSet.{1}} (q : X ⟶ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ) where
  /-- The category of tuples. -/
  tuples : Type 1
  [category : SmallCategory tuples]
  /-- The length of a tuple. -/
  length : tuples ⥤ (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ
  /-- The tuples are the finite families of types. -/
  equiv : AsSmall.{1} TypeFamily ≌ tuples
  functor_length : equiv.functor ⋙ length = TypeFamily.overFin
  inverse_overFin : equiv.inverse ⋙ TypeFamily.overFin = length
  /-- The presentation is the nerve of the category of tuples. -/
  iso : nerve tuples ≅ X
  iso_hom : iso.hom ≫ q = nerveMap length

namespace TypePresentation

open TypeFamily

variable {X : SSet.{1}} {q : X ⟶ nerve (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ} (D : TypePresentation q)

instance : SmallCategory D.tuples := D.category

/-- The product of the types of a tuple. -/
abbrev prod : D.tuples ⥤ Typeᵒᵖ :=
  D.equiv.inverse ⋙ prodOver

/-- The type of a tuple of length one. -/
abbrev points : Functor.Fiber D.length opOne.{1} ⥤ Typeᵒᵖ :=
  Functor.Fiber.fiberInclusion ⋙ D.prod

theorem inclusion_inverse : (Functor.Fiber.fiberInclusion ⋙ D.equiv.inverse) ⋙ overFin =
    (Functor.const (Functor.Fiber D.length opOne.{1})).obj opOne.{1} :=
  (congrArg (Functor.Fiber.fiberInclusion ⋙ ·) D.inverse_overFin).trans
    Functor.Fiber.fiberInclusion_comp_eq_const

/-- The family of a tuple of length one. -/
def toFiber : Functor.Fiber D.length opOne.{1} ⥤ Functor.Fiber overFin opOne.{1} :=
  Functor.Fiber.inducedFunctor D.inclusion_inverse

theorem isHomLift_of_inverse {a b : D.tuples} (f : a ⟶ b)
    (h : overFin.IsHomLift (𝟙 opOne.{1}) (D.equiv.inverse.map f)) :
    D.length.IsHomLift (𝟙 opOne.{1}) f := by
  have h' : (D.equiv.inverse ⋙ overFin).IsHomLift (𝟙 opOne.{1}) f :=
    IsHomLift.of_fac _ _ _ (IsHomLift.domain_eq overFin (𝟙 opOne.{1}) (D.equiv.inverse.map f))
      (IsHomLift.codomain_eq overFin (𝟙 opOne.{1}) (D.equiv.inverse.map f))
      (IsHomLift.fac overFin (𝟙 opOne.{1}) (D.equiv.inverse.map f))
  exact D.inverse_overFin ▸ h'

/-- An isomorphism of families of one type lies over an identity. -/
theorem isHomLift_of_isIso {A B : AsSmall.{1} TypeFamily} (hA : overFin.obj A = opOne.{1})
    (hB : overFin.obj B = opOne.{1}) (f : A ⟶ B) [IsIso f] :
    overFin.IsHomLift (𝟙 opOne.{1}) f := by
  refine IsHomLift.of_fac _ _ _ hA hB ?_
  let g : opOne.{1} ⟶ opOne.{1} := eqToHom hA.symm ≫ overFin.map f ≫ eqToHom hB
  have h : IsIso g.unop := inferInstance
  exact (Quiver.Hom.unop_inj (ULift.ext _ _ (@eq_id_of_isIso _
    (Functor.map_isIso AsSmall.down g.unop)))).symm

instance : D.toFiber.Faithful where
  map_injective h := Subtype.ext (D.equiv.inverse.map_injective (congrArg Subtype.val h))

instance : D.toFiber.Full where
  map_surjective {a b} f := by
    have h : overFin.IsHomLift (𝟙 opOne.{1}) (D.equiv.inverse.map (D.equiv.inverse.preimage f.1)) :=
      (D.equiv.inverse.map_preimage f.1).symm ▸ f.2
    exact ⟨⟨D.equiv.inverse.preimage f.1, D.isHomLift_of_inverse _ h⟩,
      Subtype.ext (D.equiv.inverse.map_preimage f.1)⟩

instance : D.toFiber.EssSurj where
  mem_essImage A := by
    have h : D.length.obj (D.equiv.functor.obj A.1) = opOne.{1} :=
      (Functor.congr_obj D.functor_length A.1).trans A.2
    have h' : overFin.obj (D.equiv.inverse.obj (D.equiv.functor.obj A.1)) = opOne.{1} :=
      (Functor.congr_obj D.inverse_overFin _).trans h
    exact ⟨⟨_, h⟩, ⟨⟨(D.equiv.unitIso.app A.1).inv, isHomLift_of_isIso h' A.2 _⟩,
      ⟨(D.equiv.unitIso.app A.1).hom, isHomLift_of_isIso A.2 h' _⟩,
      Subtype.ext (D.equiv.unitIso.app A.1).inv_hom_id,
      Subtype.ext (D.equiv.unitIso.app A.1).hom_inv_id⟩⟩

instance : D.toFiber.IsEquivalence where

instance : D.points.IsEquivalence :=
  inferInstanceAs (D.toFiber ⋙ Functor.Fiber.fiberInclusion ⋙ prodOver).IsEquivalence

theorem exists_retraction : ∃ T : D.tuples ⥤ Functor.Fiber D.length opOne.{1},
    Functor.Fiber.fiberInclusion ⋙ T = 𝟭 _ ∧ Nonempty (T ⋙ D.points ≅ D.prod) :=
  exists_functor_comp_eq_id _ Functor.Fiber.fiberInclusion_obj_inj D.prod

/-- The retraction of tuples onto tuples of length one, given by the product of types. -/
def retraction : D.tuples ⥤ Functor.Fiber D.length opOne.{1} :=
  D.exists_retraction.choose

theorem inclusion_retraction : Functor.Fiber.fiberInclusion ⋙ D.retraction = 𝟭 _ :=
  D.exists_retraction.choose_spec.1

/-- The type of the tensor product of a tuple is the product of its types. -/
def retractionPoints : D.retraction ⋙ D.points ≅ D.prod :=
  D.exists_retraction.choose_spec.2.some

/-- The tensor product of tuples, for the nerve of the category of tuples. -/
def tensorNerve : TensorOfTuples (nerveOver D.length) :=
  TensorOfTuples.ofFunctor D.length D.retraction D.inclusion_retraction fun {x y} n f h h' => by
    have h1 : (nerveOver overFin).app _ (nerve.edgeMk (D.equiv.inverse.map f)).edge =
        foldOpEdge.{1} n :=
      (congrArg ((nerveOver overFin).app _) (nerveMap_app_mk₁ D.equiv.inverse f)).symm.trans
        ((congrArg (fun P : D.tuples ⥤ _ => (nerveMap P).app _ (nerve.edgeMk f).edge)
          D.inverse_overFin).trans h)
    have := isIso_prodOver_map n _ h1
      (isCartesianEdge_map_of_isEquivalence D.equiv.inverse D.inverse_overFin f h')
    have h2 : IsIso (D.points.map (D.retraction.map f)) :=
      (NatIso.isIso_map_iff D.retractionPoints f).2 this
    exact isIso_of_reflects_iso _ D.points

/-- The tensor product of tuples. -/
def tensor : TensorOfTuples q :=
  D.tensorNerve.ofIso D.iso D.iso_hom

section Monoid

variable (M : Type) [CommMonoid M]

/-- The commutative monoid `M` as a coalgebra, for the nerve of the category of tuples. -/
def coalgebraNerve : CommCoalgebraObject (nerveOver D.length) where
  sec := nerveMap (sectionOver M ⋙ D.equiv.functor)
  sec_proj := (congrArg (fun P => nerveMap (sectionOver M ⋙ P)) D.functor_length).trans
    (coalgebra M).sec_proj
  map_inert e he := by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have h := (coalgebra M).map_inert _ he
    rw [coalgebra, nerveMap_app_mk₁] at h
    rw [nerveMap_app_mk₁]
    exact isCartesianEdge_map_of_isEquivalence D.equiv.functor D.functor_length _ h

/-- The commutative monoid `M` as a commutative coalgebra. -/
def coalgebra : CommCoalgebraObject q :=
  commCoalgebraOfIso D.iso D.iso_hom (D.coalgebraNerve M)

/-- The tensor powers of `M`. -/
def powers : (AsSmall.{1} FinBasedSet.Skel)ᵒᵖ ⥤ Functor.Fiber D.length opOne.{1} :=
  sectionOver M ⋙ D.equiv.functor ⋙ D.retraction

/-- The type of the `n`-th tensor power of `M` is `Mⁿ`. -/
def powersPoints : D.powers M ⋙ D.points ≅ sectionOver M ⋙ prodOver :=
  Functor.isoWhiskerLeft (sectionOver M ⋙ D.equiv.functor) D.retractionPoints ≪≫
    Functor.isoWhiskerLeft (sectionOver M) (Functor.isoWhiskerRight D.equiv.unitIso.symm prodOver)

/-- The objects over `⟨1⟩` are the vertices of the presentation over `⟨1⟩`. -/
def fibre : nerve (Functor.Fiber D.length opOne.{1}) ≅ fiber q (finPointedOpVertex 1) :=
  fiberNerveIso D.length ≪≫ fibreOfIso D.iso D.iso_hom _

theorem sec_comp_toMap :
    (D.coalgebra M).sec ≫ D.tensor.toMap = nerveMap (D.powers M) ≫ D.fibre.hom :=
  (sec_comp_toMap_ofIso D.iso D.iso_hom _ _).trans (Category.assoc _ _ _)

/-- The functor `(B, ⟨n⟩) ↦ Map(Mⁿ, B)` takes values in commutative monoids. -/
theorem isCMonValued_mapsFrom :
    IsCMonValued (mapsFrom ((D.coalgebra M).sec ≫ D.tensor.toMap)) := by
  rw [sec_comp_toMap]
  refine isCMonValued_mapsFrom_nerveMap (D.powers M) (fun n => ?_) D.fibre.hom
  exact ⟨isColimitOfReflects D.points (IsColimit.mapCoconeEquiv (D.powersPoints M).symm
    (isColimitPowers M n))⟩

end Monoid

end TypePresentation

end ComplementaryLemmas

end
