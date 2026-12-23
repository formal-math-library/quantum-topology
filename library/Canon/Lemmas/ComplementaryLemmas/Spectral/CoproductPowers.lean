import Canon.AlgebraicGeometry.Spectral.AffineLine.TensorPowers
import Canon.Lemmas.ComplementaryLemmas.Spectral.FibreHomotopyEquivalence
import Canon.Lemmas.ComplementaryLemmas.Spectral.SectionSpace
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# Maps out of the powers of an object for the coproduct

Let `M` be a functor from `Fin∗ᵒᵖ` to an infinity-category `Q` such that `M⟨n⟩` is the coproduct of
`n` copies of `M⟨1⟩` by the maps opposite to `ρⁱ : ⟨n⟩ → ⟨1⟩`.  Then the functor
`(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)` takes values in commutative monoids of spaces.

The sections of this functor over the Segal cone of `⟨n⟩` have the maps `M⟨1⟩ → M⟨n⟩` as initial
object.  Their restrictions to the legs of the cone are initial because these maps are the legs of a
colimit cocone.

## Main results

* `ComplementaryLemmas.rhoCocone`: the maps opposite to `ρⁱ`, as a cocone.
* `ComplementaryLemmas.isCMonValued_mapsFrom`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {Q : SSet.{u}}

/-! ### Twisted arrows of a category -/

/-- The source and the target of a twisted arrow of a category. -/
theorem inv_twistedChains_comp (C : Type u) [SmallCategory C] [IsIso (SatakeTheory.twistedChains C)] :
    inv (SatakeTheory.twistedChains C) ≫ (nerve C).twistedDiagonal =
      lift (nerveMap (CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.fst _ _) ≫
        (nerveOppositeIso C).hom)
        (nerveMap (CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.snd _ _)) := by
  rw [IsIso.inv_comp_eq]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst]
    ext n s
    exact (SatakeTheory.twistedChains_fst s).symm
  · rw [Category.assoc, lift_snd]
    ext n s
    exact (SatakeTheory.twistedChains_snd s).symm

/-- Sources and targets of twisted arrows are natural. -/
theorem edgewiseSubdivision_map_comp {X Y : SSet.{u}} (f : X ⟶ Y) :
    edgewiseSubdivision.map f ≫ twistedDiagonal Y =
      twistedDiagonal X ≫ (opFunctor.map f ⊗ₘ f) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d x
  · exact (NatTrans.naturality_apply f
      (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).op x).symm
  · exact (NatTrans.naturality_apply f
      (AugmentedSimplexCategory.inr' d.unop d.unop).op x).symm

/-- The arrows to the value of a functor at an initial object, in the opposite category. -/
def arrowsFromInitial {J D : Type u} [SmallCategory J] [SmallCategory D] (F : J ⥤ D) {i : J}
    (hi : IsInitial i) : J ⥤ TwistedArrow Dᵒᵖ where
  obj k := ⟨(op (op (F.obj k)), op (F.obj i)), (F.map (hi.to k)).op⟩
  map {k l} f := ⟨((F.map f).op.op, 𝟙 _), by
    change (F.map f).op ≫ (F.map (hi.to k)).op ≫ 𝟙 _ = (F.map (hi.to l)).op
    rw [Category.comp_id, ← op_comp, ← F.map_comp, hi.hom_ext (hi.to k ≫ f) (hi.to l)]⟩
  map_id k := CategoryOfElements.ext _ _ _ (Prod.ext
    (congrArg (fun f => f.op.op) (F.map_id k)) rfl)
  map_comp f g := CategoryOfElements.ext _ _ _ (Prod.ext
    (congrArg (fun f => f.op.op) (F.map_comp f g)) (Category.id_comp _).symm)

/-! ### The Segal cone -/

/-- The maps `⟨1⟩ → ⟨n⟩` of `Fin∗ᵒᵖ` opposite to the `n` maps `ρⁱ`, as a cocone. -/
def rhoCocone (n : ℕ) : Cocone ((Functor.const (AsSmall.{u} (Discrete (Fin n)))).obj
    (op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))) :
      (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)) where
  pt := op (AsSmall.up.obj (show FinBasedSet.Skel from n))
  ι :=
    { app i := (AsSmall.up.map (FinBasedSet.rho n (AsSmall.down.obj i).as)).op
      naturality _ _ f := (Category.id_comp _).trans ((congrArg
        (fun k => (AsSmall.up.map (FinBasedSet.rho n k)).op)
        (Discrete.eq_of_hom (AsSmall.down.map f)).symm).trans (Category.comp_id _).symm) }

/-- The vertex `⋆` of the Segal cone is initial. -/
def isInitialStar (n : ℕ) : IsInitial (AsSmall.up.obj
    (WithInitial.star : WithInitial (Discrete (Fin n))) : AsSmall.{u} _) :=
  IsInitial.ofUniqueHom (fun k => AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj k)))
    fun _ _ => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

/-- The Segal cone as a functor. -/
abbrev segalConeFunctor (n : ℕ) :
    AsSmall.{u} (WithInitial (Discrete (Fin n))) ⥤ AsSmall.{u} FinBasedSet.Skel :=
  AsSmall.down ⋙ FinBasedSet.segalCone n ⋙ AsSmall.up

/-- The inclusion of the legs of the Segal cone. -/
abbrev segalLegsFunctor (n : ℕ) :
    AsSmall.{u} (Discrete (Fin n)) ⥤ AsSmall.{u} (WithInitial (Discrete (Fin n))) :=
  AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up

/-- The legs of the Segal cone lie over `⟨1⟩`. -/
theorem segalLegs_comp (n : ℕ) :
    segalLegs.{u} n ≫ segalConeNerve n = SSet.const (finPointedVertex 1) := by
  have e : segalLegsFunctor.{u} n ⋙ segalConeFunctor n =
      (Functor.const _).obj (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))) := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
    rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨⟨h⟩⟩⟩
    obtain rfl : i = j := h
    rfl
  exact (congrArg nerveMap e).trans (nerveMap_const _)

/-- The identity of `⟨n⟩` as a twisted arrow. -/
def idTwistedArrow (n : ℕ) : (nerve (TwistedArrow (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)) _⦋0⦌ :=
  nerveEquiv.symm (show TwistedArrow (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ from
    ⟨(op (op (AsSmall.up.obj (show FinBasedSet.Skel from n))),
      op (AsSmall.up.obj (show FinBasedSet.Skel from n))), 𝟙 _⟩)

/-- The maps `⟨1⟩ → ⟨n⟩` as maps of twisted arrows out of the identity of `⟨1⟩`. -/
def legTransformation (n : ℕ) : (Functor.const (AsSmall.{u} (Discrete (Fin n)))).obj
      (nerveEquiv (idTwistedArrow.{u} 1)) ⟶
    segalLegsFunctor n ⋙ arrowsFromInitial (segalConeFunctor n) (isInitialStar n) where
  app i := ⟨(𝟙 (op (op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)))) :
      (AsSmall.{u} FinBasedSet.Skel)ᵒᵖᵒᵖ), ((segalConeFunctor n).map
      ((isInitialStar n).to ((segalLegsFunctor n).obj i))).op),
    (Category.id_comp (X := (op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))) :
      (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)) _).trans (Category.id_comp _)⟩
  naturality i j f := by
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain ⟨⟨⟨h⟩⟩⟩ := f
    obtain rfl : i = j := h
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      ((segalLegsFunctor n ⋙ arrowsFromInitial (segalConeFunctor n)
        (isInitialStar n)).map_id _).symm))

/-! ### The functor of maps out of the powers -/

variable (M : nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⟶ Q)

/-- An arrow `a → b` of `Fin∗ᵒᵖ` gives a map `M a → M b`. -/
def arrowsToMapsFrom : nerve (TwistedArrow (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ) ⟶ mapsFromTotal M :=
  have := SatakeTheory.isIso_twistedChains (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ
  pullback.lift (inv (SatakeTheory.twistedChains _) ≫ edgewiseSubdivision.map M)
    (lift (nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.snd _ _) ≫ M)
      (nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.fst _ _ ⋙
        unopUnop _))) (by
      rw [Category.assoc, edgewiseSubdivision_map_comp, ← Category.assoc, inv_twistedChains_comp,
        lift_map, comp_lift, lift_snd_assoc, lift_fst]
      rfl)

/-- The map of an arrow `a → b` lies over `(M b, a)`. -/
theorem arrowsToMapsFrom_comp : arrowsToMapsFrom M ≫ mapsFrom M =
    lift (nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.snd _ _) ≫ M)
      (nerveMap (CategoryOfElements.π (Functor.hom _) ⋙ CategoryTheory.Prod.fst _ _ ⋙
        unopUnop _)) :=
  pullback.lift_snd _ _ _

/-- The identity of `M⟨n⟩` is an initial object of the functor `B ↦ Map(M⟨n⟩, B)`. -/
theorem exists_isStronglyInitial_fibre [Quasicategory Q] (n : ℕ) :
    ∃ (L : SSet.{u}) (j : L ⟶ mapsFromTotal M) (π : L ⟶ Q) (x : L _⦋0⦌),
      IsPullback j π (mapsFrom M) (lift (𝟙 Q) (SSet.const (finPointedVertex n))) ∧
      IsStronglyInitial x ∧ j.app _ x = (arrowsToMapsFrom M).app _ (idTwistedArrow n) := by
  let y : Q _⦋0⦌ := M.app _ (finPointedOpVertex n)
  let g : Q ⟶ Q.op ⊗ Q := lift (SSet.const (opObjEquiv.symm y)) (𝟙 Q)
  let g' : Q ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel) :=
    lift (𝟙 Q) (SSet.const (finPointedVertex n))
  have hg : g = g' ≫ lift (snd _ _ ≫ nerveReverse _ ≫ opFunctor.map M) (fst _ _) := by
    rw [comp_lift, lift_fst, lift_snd_assoc, const_comp]
    rfl
  let j : pullback (twistedDiagonal Q) g ⟶ mapsFromTotal M :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g') (by
      rw [Category.assoc, ← hg, pullback.condition])
  have hj : IsPullback j (pullback.snd _ _) (mapsFrom M) g' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [← hg, pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  let t := (arrowsToMapsFrom M).app _ (idTwistedArrow n)
  have ht : (SSet.const t : Δ[0] ⟶ _) ≫ mapsFrom M = SSet.const y ≫ g' := by
    rw [const_comp, const_comp]
    refine congrArg SSet.const ((congrArg (fun φ => φ.app _ (idTwistedArrow n))
      (arrowsToMapsFrom_comp M)).trans (Prod.ext ?_ ?_))
    · exact congrArg (M.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    · exact (ComposableArrows.ext₀ rfl : _ = finPointedVertex n).trans
        (SSet.const_app_vertex _ _).symm
  let x := SSet.yonedaEquiv (hj.lift _ _ ht)
  have hx : j.app _ x = t := by
    rw [← SSet.yonedaEquiv_comp, hj.lift_fst, yonedaEquiv_const]
  refine ⟨_, j, _, x, hj, ?_, hx⟩
  refine SatakeTheory.isStronglyInitial_sourceFibre (IsPullback.of_hasPullback _ _) (a := y) ?_
  have hj' : j ≫ pullback.fst _ _ = pullback.fst (twistedDiagonal Q) g := pullback.lift_fst _ _ _
  rw [← hj']
  refine (congrArg ((pullback.fst _ _ : mapsFromTotal M ⟶ _).app (op ⦋0⦌)) hx).trans ?_
  have := SatakeTheory.isIso_twistedChains (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ
  have h : arrowsToMapsFrom M ≫ pullback.fst _ _ =
      inv (SatakeTheory.twistedChains _) ≫ edgewiseSubdivision.map M := pullback.lift_fst _ _ _
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (idTwistedArrow n)) h).trans ?_
  refine Eq.trans ?_ (TwistedArrow.map_idArrow M (finPointedOpVertex n))
  refine congrArg ((edgewiseSubdivision.map M).app (op ⦋0⦌)) ?_
  have e : (SatakeTheory.twistedChains _).app _ (TwistedArrow.idArrow (finPointedOpVertex n)) =
      idTwistedArrow.{u} n := ComposableArrows.ext₀ rfl
  exact (congrArg ((inv (SatakeTheory.twistedChains _)).app (op ⦋0⦌)) e.symm).trans
    (congrArg (fun φ => φ.app (op ⦋0⦌) (TwistedArrow.idArrow (finPointedOpVertex n)))
      (IsIso.hom_inv_id (SatakeTheory.twistedChains (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)))

/-- The section over the Segal cone of `⟨n⟩` given by the maps `M⟨1⟩ → M⟨n⟩`. -/
def segalSection (n : ℕ) : nerve (AsSmall.{u} (WithInitial (Discrete (Fin n)))) ⟶
    mapsFromTotal M :=
  nerveMap (arrowsFromInitial (segalConeFunctor n) (isInitialStar n)) ≫ arrowsToMapsFrom M

/-- The section lies over `M⟨n⟩` and the Segal cone. -/
theorem segalSection_comp (n : ℕ) : segalSection M n ≫ mapsFrom M =
    lift (SSet.const (M.app _ (finPointedOpVertex n))) (segalConeNerve n) := by
  rw [segalSection, Category.assoc, arrowsToMapsFrom_comp, comp_lift]
  congr 1
  rw [← const_comp, ← Category.assoc]
  exact congrArg (· ≫ M) (nerveMap_const (J := AsSmall.{u} (WithInitial (Discrete (Fin n))))
    (op (AsSmall.up.obj (show FinBasedSet.Skel from n))))

/-- The maps out of the identity of `M⟨1⟩` lie over the cocone of the maps `ρⁱ`. -/
theorem legTransformation_comp (n : ℕ) :
    nerveHomotopy (legTransformation n) ≫ arrowsToMapsFrom M ≫ mapsFrom M =
      lift (nerveCocone (rhoCocone.{u} n) ≫ M) (SSet.const (finPointedVertex 1)) := by
  rw [arrowsToMapsFrom_comp, comp_lift]
  congr 1
  · rw [← Category.assoc, nerveHomotopy_whiskerRight]
    exact congrArg (· ≫ M) (nerveHomotopy_congr rfl rfl fun i => HEq.rfl)
  · refine nerveHomotopy_comp_nerveMap_eq_const _ _ _ (CategoryTheory.Functor.hext ?_ ?_)
    · rintro ⟨b, i⟩
      fin_cases b <;> rfl
    · rintro ⟨b, ⟨⟨i⟩⟩⟩ ⟨b', ⟨⟨j⟩⟩⟩ ⟨f, ⟨⟨⟨h⟩⟩⟩⟩
      obtain rfl : i = j := h
      fin_cases b <;> fin_cases b'
      · rfl
      · rfl
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · rfl

/-- **Maps out of coproducts of copies of an object.**  If `M⟨n⟩` is the coproduct of `n` copies of
`M⟨1⟩`, the functor `(B, ⟨n⟩) ↦ Map(M⟨n⟩, B)` takes values in commutative monoids. -/
theorem isCMonValued_mapsFrom [Quasicategory Q] (hM : ∀ n : ℕ, InfinityCat.IsColimitCocone
    (nerveCocone (rhoCocone.{u} n) ≫ M) (M.app _ (finPointedOpVertex n))) :
    IsCMonValued (mapsFrom M) := by
  have hX : leftFibrations (mapsFrom M) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
    (SatakeTheory.leftFibrations_twistedDiagonal Q)
  refine ⟨hX, fun n => ?_⟩
  obtain ⟨L, j, π, x, hL, hx, hjx⟩ := exists_isStronglyInitial_fibre M n
  obtain ⟨L', j', π', x', hL', hx', hjx'⟩ := exists_isStronglyInitial_fibre M 1
  refine isFiberHomotopyEquiv_of_isStronglyInitial (leftFibrations_sectionSpaceProj hX _)
    (leftFibrations_sectionSpaceProj hX _) _ (pullback.lift_snd _ _ _)
    (t := sectionVertex _ (segalSection M n) (segalSection_comp M n)) ?_ ?_
  · let k : (nerve (AsSmall.{u} (WithInitial (Discrete (Fin n))))) _⦋0⦌ :=
      nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
    have hk : IsStronglyInitial k := fun m σ hσ =>
      nerve_boundary_extension_of_isInitial (isInitialStar n) m σ hσ
    have hk' := hk.leftAnodyne
    rw [SSet.yonedaEquiv_symm_zero] at hk'
    refine isStronglyInitial_section_of_leftAnodyne hX hk' (π := π) ?_ hx _ (hjx.trans ?_)
    · exact (ComposableArrows.ext₀ rfl : (segalConeNerve n).app _ k = finPointedVertex n) ▸ hL
    · exact congrArg ((arrowsToMapsFrom M).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · rw [sectionRestrict_sectionVertex]
    refine isStronglyInitial_section_of_isColimitCocone hX ?_ hL' hx' (hM n)
      (nerveHomotopy (legTransformation n) ≫ arrowsToMapsFrom M) ?_ ?_ ?_ _
    · exact segalLegs_comp n
    · rw [Category.assoc, legTransformation_comp]
    · rw [ι₀_nerveHomotopy_assoc, hjx']
      exact (congrArg (· ≫ arrowsToMapsFrom M) (nerveMap_const _)).trans (const_comp _ _)
    · exact ι₁_nerveHomotopy_assoc _ _

end ComplementaryLemmas
