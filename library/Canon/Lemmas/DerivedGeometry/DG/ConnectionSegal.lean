import Canon.Lemmas.DerivedGeometry.DG.ConnectionFibres
import Canon.Lemmas.DerivedGeometry.DG.ConnectionLocalization
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.RelativeLocalization.OpfibrationFibres
import Canon.Lemmas.InfinityCat.SymmetricMonoidalLocalization
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# The symmetric monoidal infinity-category of connections

The localisation of the tuples of semifree modules with connections at the quasi-isomorphisms is a
symmetric monoidal infinity-category: on the fibre over `{*, 1, …, n}` it localises the families
of `n` modules with connection, and the transports along `ρ^a` are the projections.

## Main results

* `DerivedGeometry.ConnectionTuples.exists_symMonLocalization`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.RelativeLocalization

noncomputable section

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

/-- The families of modules with connection, with lifted morphisms. -/
abbrev Families (n : ℕ) : Type (u + 1) :=
  ULiftHom.{u + 1} (Fin n → ConnectionModule δ)

/-- The quasi-isomorphisms of families, position by position. -/
def familyQuasiIsos (n : ℕ) : MorphismProperty (Families δ n) := fun _ _ f =>
  ∀ a, ModuleTuple.IsQuasiIso
    ((ConnectionModule.single δ).map ((ULiftHom.down.map f) a)).1.1

instance (n : ℕ) : (familyQuasiIsos δ n).ContainsIdentities where
  id_mem X a := by
    have h : (ULiftHom.down.map (𝟙 X)) a = 𝟙 _ := rfl
    rw [h, CategoryTheory.Functor.map_id]
    exact isQuasiIso_of_isIso _

instance (n : ℕ) : (familyQuasiIsos δ n).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun {X Y Z} e f hf a => by
      have : IsIso ((ConnectionModule.single δ).map ((ULiftHom.down.map e.hom) a)) :=
        ((ConnectionModule.single δ).mapIso
          ((Pi.eval _ a).mapIso (ULiftHom.down.mapIso e))).isIso_hom
      rw [Functor.map_comp, show (ULiftHom.down.map e.hom ≫ ULiftHom.down.map f) a =
        (ULiftHom.down.map e.hom) a ≫ (ULiftHom.down.map f) a from rfl, Functor.map_comp]
      exact isQuasiIso_comp (isQuasiIso_of_isIso _) (hf a))
    (fun {X Y Z} e f hf a => by
      have : IsIso ((ConnectionModule.single δ).map ((ULiftHom.down.map e.hom) a)) :=
        ((ConnectionModule.single δ).mapIso
          ((Pi.eval _ a).mapIso (ULiftHom.down.mapIso e))).isIso_hom
      rw [Functor.map_comp, show (ULiftHom.down.map f ≫ ULiftHom.down.map e.hom) a =
        (ULiftHom.down.map f) a ≫ (ULiftHom.down.map e.hom) a from rfl, Functor.map_comp]
      exact isQuasiIso_comp (hf a) (isQuasiIso_of_isIso _))

/-- The member at a position, as a family of length one. -/
def memberFamily (n : ℕ) (a : Fin n) : Families δ n ⥤ Families δ 1 :=
  ULiftHom.down ⋙ Functor.pi' (fun _ : Fin 1 => Pi.eval (fun _ : Fin n => ConnectionModule δ) a) ⋙
    ULiftHom.up

/-- A family is the family of its members. -/
instance isEquivalence_pi_memberFamily (n : ℕ) :
    (Functor.pi' (memberFamily δ n)).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => ULift.ext _ _ (funext fun a =>
    congrArg (fun φ : (Functor.pi' (memberFamily δ n)).obj X ⟶
      (Functor.pi' (memberFamily δ n)).obj Y => (φ a).down (0 : Fin 1)) h)⟩
  full := ⟨fun {X Y} g => ⟨ULift.up fun a => (g a).down (0 : Fin 1), funext fun a => ULift.ext _ _
    (funext fun j => by obtain rfl := Fin.fin_one_eq_zero j; rfl)⟩⟩
  essSurj := ⟨fun G => ⟨ULiftHom.objUp fun a => ULiftHom.objDown (G a) (0 : Fin 1),
    ⟨eqToIso (funext fun a => funext fun j => by obtain rfl := Fin.fin_one_eq_zero j; rfl)⟩⟩⟩

/-- The positions, with lifted morphisms. -/
abbrev liftedPositions : ULiftHom.{u + 1} (ConnectionTuples δ) ⥤ ULiftHom.{u + 1} FinPtd.{u + 1} :=
  (positions δ).liftHoms

/-- The pointed set of `n` points, with lifted morphisms. -/
abbrev liftedPoints (n : ℕ) : ULiftHom.{u + 1} FinPtd.{u + 1} :=
  ULiftHom.objUp (FinPtd.of n)

/-- Families as the lifted tuples of their length. -/
def fibreTuples (n : ℕ) : Families δ n ⥤ (liftedPositions δ).Fiber (liftedPoints n) where
  obj M := ⟨ULiftHom.objUp (tupleOf δ (ULiftHom.objDown M)), rfl⟩
  map f := ⟨ULift.up (tupleMap f.down), (Functor.isHomLift_liftHoms_iff (positions δ) _ _).2
    ((tupleFunctor δ n).map f.down).2⟩
  map_id _ := Subtype.ext (ULift.ext _ _ (tupleMap_id _))
  map_comp f g := Subtype.ext (ULift.ext _ _ (tupleMap_comp f.down g.down))

instance isEquivalence_fibreTuples (n : ℕ) : (fibreTuples δ n).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => ULift.ext _ _
    (tupleMap_injective (congrArg (fun φ => φ.1.down) h))⟩
  full := ⟨fun {X Y} g => by
    obtain ⟨f, hf⟩ := (tupleFunctor δ n).map_surjective
      (show (tupleFunctor δ n).obj (ULiftHom.objDown X) ⟶ (tupleFunctor δ n).obj (ULiftHom.objDown Y)
        from ⟨g.1.down, (Functor.isHomLift_liftHoms_iff (positions δ) _ _).1 g.2⟩)
    exact ⟨ULift.up f, Subtype.ext (ULift.ext _ _ (congrArg Subtype.val hf))⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨⟨m⟩, M⟩, h⟩
    obtain rfl : m = n := congrArg (fun i => ULift.down (ULiftHom.objDown i)) h
    exact ⟨ULiftHom.objUp M, ⟨Iso.refl _⟩⟩⟩

/-- Families as lifted tuples. -/
abbrev familyTuples (n : ℕ) : Families δ n ⥤ ULiftHom.{u + 1} (ConnectionTuples δ) :=
  fibreTuples δ n ⋙ Functor.Fiber.fiberInclusion

/-- The projections of the tuples to their members. -/
def memberTransformationTuples (n : ℕ) (a : Fin n) :
    familyTuples δ n ⟶ memberFamily δ n a ⋙ familyTuples δ 1 where
  app M := ULift.up (memberProjection (ULiftHom.objDown M) a)
  naturality _ _ f := ULift.ext _ _ (memberProjection_natural f.down a)

/-- The transformation of the projections lies over `ρ^a`. -/
theorem transformationFunctor_memberTransformationTuples (n : ℕ) (a : Fin n) :
    transformationFunctor (memberTransformationTuples δ n a) ⋙ liftedPositions δ =
      CategoryTheory.Prod.fst (Fin 2) (Families δ n) ⋙ ComposableArrows.mk₁
        (ULift.up (FinPtd.rho.{u + 1} n a) : liftedPoints.{u} n ⟶ liftedPoints 1) := by
  have hobj : ∀ X : Fin 2 × Families δ n,
      (transformationFunctor (memberTransformationTuples δ n a) ⋙ liftedPositions δ).obj X =
        (CategoryTheory.Prod.fst (Fin 2) (Families δ n) ⋙ ComposableArrows.mk₁
          (ULift.up (FinPtd.rho.{u + 1} n a) : liftedPoints.{u} n ⟶ liftedPoints 1)).obj X := by
    rintro ⟨s, M⟩
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨s, M⟩ ⟨t, N⟩ ⟨h, f⟩
  obtain ⟨hst⟩ : Nonempty (s ≤ t) := ⟨leOfHom h⟩
  fin_cases s <;> fin_cases t
  · simp [transformationFunctor]; rfl
  · simp [transformationFunctor]; rfl
  · exact absurd hst (by decide)
  · simp [transformationFunctor]; rfl

/-- **The connections form a symmetric monoidal infinity-category**: a localisation of the tuples
at the quasi-isomorphisms, over pointed finite sets, that sends strongly coCartesian maps to
coCartesian edges, satisfies the Segal condition, and on the fibre over one point localises the
modules with connection. -/
theorem exists_symMonLocalization :
    ∃ (E : SSet.{u + 1}) (L : nerve (ConnectionTuples δ) ⟶ E) (q : E ⟶ NFin.{u + 1})
      (l : nerve (Families δ 1) ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1})),
      Quasicategory E ∧ IsSymmetricMonoidal q ∧ L ≫ q = toNFin δ ∧
        IsLocalization L (quasiIsos δ) ∧
        (∀ {X Y : ConnectionTuples δ} (φ : X ⟶ Y),
          (positions δ).IsStronglyCocartesian ((positions δ).map φ) φ →
            IsCoCartesianEdge q (L.app _ (ComposableArrows.mk₁ φ))) ∧
        l ≫ (fibre q (NFin.pt 1)).ι = nerveMap (familyTuples δ 1) ≫
          (nerveLiftHomsIso.{u + 1, u, u + 1} (ConnectionTuples δ)).inv ≫ L ∧
        IsLocalizationAt (nerveEdges (familyQuasiIsos δ 1)) l := by
  let eI : nerve (ULiftHom.{u + 1} FinPtd.{u + 1}) ⟶ NFin.{u + 1} :=
    (nerveLiftHomsIso.{u + 1, 0, u + 1} FinPtd.{u + 1}).inv
  have : IsIso eI := inferInstanceAs (IsIso (nerveLiftHomsIso.{u + 1, 0, u + 1} FinPtd.{u + 1}).inv)
  have hstable := isStableVertical_liftedQuasiIsos δ
  obtain ⟨E, L, q, hE, hq, hLq, hL, hcc, hfib⟩ :=
    RelativeLocalization.exists_localization_over_fibres
      (fun d {i} f => Functor.exists_isStronglyCocartesian_liftHoms (positions δ)
        exists_isStronglyCocartesian d f) hstable eI
  have : Quasicategory E := hE
  choose l hlι hl using fun n => hfib (liftedPoints n)
  let S (n : ℕ) : MorphismProperty ((liftedPositions δ).Fiber (liftedPoints n)) :=
    (liftedQuasiIsos δ).inverseImage Functor.Fiber.fiberInclusion
  have hS : ∀ n ⦃M N : Families δ n⦄ (f : M ⟶ N),
      S n ((fibreTuples δ n).map f) ↔ familyQuasiIsos δ n f := fun n M N f =>
    ⟨fun h => (isQuasiIso_tupleMap_iff f.down).1 h.2,
      fun h => ⟨((tupleFunctor δ n).map f.down).2, (isQuasiIso_tupleMap_iff f.down).2 h⟩⟩
  have hiso : ∀ n {X Y : (liftedPositions δ).Fiber (liftedPoints n)} (f : X ⟶ Y) [IsIso f],
      S n f := fun n X Y f hf => by
    have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
    refine hstable.iso f.1 ?_
    change (liftedPositions δ).IsHomLift (𝟙 ((liftedPositions δ).obj X.1)) f.1
    rw [show (liftedPositions δ).obj X.1 = liftedPoints n from X.2]
    exact f.2
  have hresp : ∀ n, (S n).RespectsIso := fun n => MorphismProperty.RespectsIso.mk _
    (fun e f hf => hstable.comp _ _ (hiso n e.hom) hf)
    (fun e f hf => hstable.comp _ _ hf (hiso n e.hom))
  have hl' : ∀ n, IsLocalizationAt (nerveEdges (familyQuasiIsos δ n))
      (nerveMap (fibreTuples δ n) ≫ l n) := fun n => by
    have : Quasicategory (fibre q (eI.app _ (Monadicity.objVertex (liftedPoints.{u} n))) :
        SSet.{u + 1}) :=
      have := hq.1
      inferInstance
    have := hresp n
    let P := fibreTuples δ n
    refine isLocalizationAt_nerveMap_comp_of_deformation (hl n) P P.inv
      (fun X Y f hf => (hS n f).2 hf) (fun X Y f hf => (hS n _).1 ?_)
      P.asEquivalence.unit (fun X => ?_) P.asEquivalence.counitInv (fun X => ?_)
    · exact ((S n).arrow_mk_iso_iff (Arrow.isoMk (P.asEquivalence.counitIso.app X)
        (P.asEquivalence.counitIso.app Y) (P.asEquivalence.counit.naturality f).symm)).2 hf
    · exact @MorphismProperty.of_isIso _ _ (familyQuasiIsos δ n) _ _ _ _ _
        (P.asEquivalence.unitIso.app X).isIso_hom
    · exact @hiso n _ _ _ (P.asEquivalence.counitIso.app X).symm.isIso_hom
  have htrans : ∀ n a, ∃ h : nerve (Families δ n) ⊗ Δ[1] ⟶ E,
      IsCoCartesianTransformation q (NFin.rho.{u + 1} n a).edge h ∧
        ι₀ ≫ h = (nerveMap (fibreTuples δ n) ≫ l n) ≫ (fibre q _).ι ∧
        ι₁ ≫ h = nerveMap (memberFamily δ n a) ≫ (nerveMap (fibreTuples δ 1) ≫ l 1) ≫
          (fibre q _).ι := by
    intro n a
    refine ⟨nerveHomotopy (memberTransformationTuples δ n a) ≫ L, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
    · rw [Category.assoc, hLq, ← Category.assoc, nerveHomotopy_comp_nerveMap _ _ _
        (transformationFunctor_memberTransformationTuples δ n a), Category.assoc]
      refine congrArg (snd _ _ ≫ ·) ?_
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective x
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
      exact hcc _ ((Functor.isStronglyCocartesian_liftHoms (positions δ) _ _)
        (isStronglyCocartesian_memberProjection (ULiftHom.objDown M) a))
    · rw [ι₀_nerveHomotopy_assoc, Category.assoc, hlι]
      rfl
    · rw [ι₁_nerveHomotopy_assoc, Category.assoc, hlι]
      rfl
  let e := nerveLiftHomsIso.{u + 1, u, u + 1} (ConnectionTuples δ)
  have hsym : IsSymmetricMonoidal q :=
    isSymmetricMonoidal_of_fibre_localizations hq (familyQuasiIsos δ)
      (fun n => nerveMap (fibreTuples δ n) ≫ l n) hl' (memberFamily δ)
      (fun n => inferInstance) (fun n X Y f => ⟨fun h b j => h b, fun h b => h b (0 : Fin 1)⟩)
      htrans
  refine ⟨E, e.hom ≫ L, q, nerveMap (fibreTuples δ 1) ≫ l 1, hE, hsym, ?_, ?_, ?_, ?_, hl' 1⟩
  · rw [Category.assoc, hLq]
    rfl
  · let S₀ : (nerve (ConnectionTuples δ)) _⦋1⦌ → Prop := fun x =>
      nerveEdges (liftedQuasiIsos δ) (e.hom.app _ x)
    refine isLocalization_of_isLocalizationAt_mem (isLocalizationAt_of_generated
      (isLocalizationAt_iso_comp (S := S₀) e (fun _ => Iff.rfl) hL)
      (fun x hx => hx.2) fun E' hE' G hG x hx => ?_)
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective x
    exact isInvertibleEdge_of_vertical δ G (fun {X Y} g hg => hG _ hg) f hx
  · intro X Y φ hφ
    have := hcc (ULift.up φ : (ULiftHom.objUp X : ULiftHom.{u + 1} (ConnectionTuples δ)) ⟶
      ULiftHom.objUp Y) (Functor.isStronglyCocartesian_liftHoms (positions δ) _ _ hφ)
    refine Eq.subst (motive := fun z => IsCoCartesianEdge q z) ?_ this
    exact congrArg (L.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine (Category.assoc (nerveMap (fibreTuples δ 1)) (l 1) _).trans
      ((congrArg (nerveMap (fibreTuples δ 1) ≫ ·) (hlι 1)).trans ?_)
    exact congrArg (nerveMap (familyTuples δ 1) ≫ ·) (e.inv_hom_id_assoc L).symm

end DerivedGeometry.ConnectionTuples
