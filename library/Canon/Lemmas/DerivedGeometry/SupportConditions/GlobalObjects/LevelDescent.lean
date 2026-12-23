import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSection
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveRestriction

/-!
# Descent along the levels indexed by all nonempty finite sets

For a left fibration `f : U ⟶ K` over a quasicategory coCartesian sections over the image of `f`
descend along the relative nerve of its fibre powers over nonempty finite sets and all maps of
them, adding a point being the shift.  So if these powers have initial tuples and sections descend
to the image, they descend along the diagram of the initial tuples.  The same holds for every
category mapping to these sets in which adding a point is a shift, as the category of injective
maps, and so along the restriction of the diagram to it.

## Main results

* `DerivedGeometry.tuplePower.descends_lift_powers`: descent from the image to the powers.
* `DerivedGeometry.tuplePower.exists_levelDiagram_descends`: descent along initial tuples.
* `DerivedGeometry.tuplePower.descends_restrict_section`: descent along their restrictions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase toFamily)

noncomputable section

namespace DerivedGeometry.tuplePower

/-- Adding a point to a nonempty finite set. -/
def addPoint : Index ⥤ Index where
  obj S := ⟨FintypeCat.of (Option S.1), ⟨(none : Option S.1)⟩⟩
  map φ := ObjectProperty.homMk (FintypeCat.homMk (Option.map φ.hom))
  map_id S := by
    ext a
    cases a <;> rfl
  map_comp φ ψ := by
    ext a
    cases a <;> rfl

/-- Adding a point, in the universe of the points. -/
def addPointSmall : SmallIndex.{u} ⥤ SmallIndex.{u} :=
  AsSmall.down ⋙ addPoint ⋙ AsSmall.up

/-- The old points. -/
def oldPoints : 𝟭 SmallIndex.{u} ⟶ addPointSmall.{u} where
  app S := AsSmall.up.map
    (ObjectProperty.homMk (FintypeCat.homMk fun a : (AsSmall.down.obj S).1 => some a) :
      AsSmall.down.obj S ⟶ addPoint.obj (AsSmall.down.obj S))
  naturality _ _ _ := rfl

/-- The set with one point. -/
abbrev singleton : SmallIndex.{u} :=
  AsSmall.up.obj ⟨FintypeCat.of PUnit.{1}, ⟨PUnit.unit⟩⟩

/-- The new point. -/
def newPoint : (Functor.const SmallIndex.{u}).obj singleton ⟶ addPointSmall.{u} where
  app S := AsSmall.up.map
    (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} =>
      (none : Option (AsSmall.down.obj S).1)))
  naturality _ _ _ := rfl

variable {I : Type (u + 1)} [SmallCategory I]

/-- Adding a point to the nonempty finite sets of an indexing category is a shift: it has the old
points and the new point, and its points are told apart naturally. -/
def HasPointShift (e : I ⥤ SmallIndex.{u}) : Prop :=
  ∃ (D : I ⥤ I) (η : 𝟭 I ⟶ D) (i₀ : I) (η₀ : (Functor.const I).obj i₀ ⟶ D)
    (split : ∀ i, (AsSmall.down.obj (e.obj (D.obj i))).1 →
      Option (AsSmall.down.obj (e.obj i)).1),
    (∀ {i j} (g : i ⟶ j) a, split j ((AsSmall.down.map (e.map (D.map g))).hom a) =
      Option.map (AsSmall.down.map (e.map g)).hom (split i a)) ∧
    (∀ i a, split i ((AsSmall.down.map (e.map (η.app i))).hom a) = some a) ∧
    ∀ i a, split i ((AsSmall.down.map (e.map (η₀.app i))).hom a) = none

/-- All maps of nonempty finite sets shift by adding a point. -/
theorem hasPointShift_id : HasPointShift (𝟭 SmallIndex.{u}) :=
  ⟨addPointSmall, oldPoints, singleton, newPoint, fun _ a => a, fun _ a => by cases a <;> rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

variable {U K K' X S : SSet.{u + 1}} {q : X ⟶ S} [Quasicategory S] {f : U ⟶ K}

variable {e : I ⥤ SmallIndex.{u}}

/-- The common images of the tuples indexed through a functor. -/
abbrev restrictedImage (e : I ⥤ SmallIndex.{u}) (f : U ⟶ K) :
    e.op ⋙ powers f ⟶ (Functor.const Iᵒᵖ).obj K :=
  Functor.whiskerLeft e.op (powersImage f)

/-- **Sections descend along the powers of a map with a section.** -/
theorem descends_powers_of_section (hq : InnerFibration q) (he : HasPointShift e) (v : K ⟶ S)
    (σ : K ⟶ U) (hσ : σ ≫ f = 𝟙 K) :
    Descends q v (relativeContravariantNerve.desc (restrictedImage e f)) := by
  obtain ⟨D, η, i₀, η₀, split, hsplit, hold, hnew⟩ := he
  refine relativeContravariantNerve.descends_of_shift (P := e.op ⋙ powers f) hq v
    (restrictedImage e f) D η η₀
    { app := fun i =>
        { app := fun n => ↾fun p => ⟨(p.1.1,
            fun a => (split i.unop a).elim (σ.app n p.1.1) p.1.2),
            fun a => by
              change f.app n ((split i.unop a).elim _ _) = p.1.1
              cases split i.unop a with
              | none => exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) p.1.1
              | some b => exact p.2 b⟩
          naturality := fun n m φ => ?_ }
      naturality := fun i j φ => ?_ }
    { app := fun n => ↾fun z => ⟨(z, fun _ => σ.app n z),
        fun _ => ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) z⟩
      naturality := fun n m φ => ?_ } ?_ ?_ ?_ ?_
  · refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
    change (split i.unop a).elim _ _ = U.map φ ((split i.unop a).elim _ _)
    cases split i.unop a with
    | none => exact NatTrans.naturality_apply σ φ p.1.1
    | some a => rfl
  · ext n p
    refine tuplePower.ext f rfl fun a => ?_
    change (split j.unop a).elim _ _ = (split i.unop _).elim _ _
    erw [hsplit φ.unop a]
    cases split j.unop a <;> rfl
  · refine ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Subtype.ext (Prod.ext rfl (funext fun a => ?_))
    exact NatTrans.naturality_apply σ φ z
  · ext n z
    rfl
  · intro i
    ext n p
    refine tuplePower.ext f rfl fun a => ?_
    exact congrArg (Option.elim · _ _) (hold i.unop a)
  · intro i
    ext n p
    refine tuplePower.ext f rfl fun a => ?_
    exact congrArg (Option.elim · _ _) (hnew i.unop a)
  · intro i
    ext n p
    rfl

/-- **Sections descend along the pullback of the powers along a map that lifts.** -/
theorem descends_toBase_powers (hq : InnerFibration q) (he : HasPointShift e) (v : K' ⟶ S)
    (p : K' ⟶ K) (σ : K' ⟶ U) (hσ : σ ≫ f = p) :
    Descends q v (toBase (relativeContravariantNerve.desc (restrictedImage e f)) p) := by
  obtain ⟨s, hs⟩ := exists_section_toBase f p σ hσ
  let base : e.op ⋙ powers (toBase f p) ⟶ e.op ⋙ powers f :=
    { app := fun i =>
        { app := fun n => ↾fun t => ⟨(p.app n t.1.1, fun a => (t.1.2 a).1.1),
            fun a => ((t.1.2 a).2 : _).trans (congrArg (p.app n) (t.2 a))⟩
          naturality := fun n m φ => by
            refine ConcreteCategory.hom_ext _ _ fun t => ?_
            refine Subtype.ext (Prod.ext ?_ (funext fun a => ?_))
            · exact NatTrans.naturality_apply p φ t.1.1
            · rfl }
      naturality := fun _ _ _ => rfl }
  refine relativeContravariantNerve.descends_toBase p hq v (P := e.op ⋙ powers f)
    (P' := e.op ⋙ powers (toBase f p)) (ε' := restrictedImage e (toBase f p)) base (fun i => rfl)
    (fun i n x y h hb => ?_) (fun i n x z h => ?_) (descends_powers_of_section hq he v s hs)
  · refine tuplePower.ext _ hb fun a => Subtype.ext (Prod.ext ?_ ?_)
    · exact congrFun (congrArg (fun t => t.1.2) h) a
    · exact ((x.2 a).trans hb).trans (y.2 a).symm
  · exact ⟨⟨(z, fun a => ⟨(x.1.2 a, z), (x.2 a).trans h⟩), fun _ => rfl⟩,
      tuplePower.ext f h.symm fun _ => rfl, rfl⟩

omit [Quasicategory S] in
/-- The images of tuples lift to `U`. -/
theorem range_desc_powers_le (e : I ⥤ SmallIndex.{u}) (f : U ⟶ K) :
    Subcomplex.range (relativeContravariantNerve.desc (restrictedImage e f)) ≤
      InfinityCat.fullSubcomplex K (imageVertices f) := by
  rintro n _ ⟨s, rfl⟩ v
  let s' : ContravariantNerveSimplex (e.op ⋙ powers f) n.unop := s
  let t := s'.family n.unop (𝟙 _)
  obtain ⟨a⟩ :=
    (AsSmall.down.obj (e.obj (s'.chain.obj ((𝟙 n.unop : n.unop ⟶ _).toOrderHom 0)))).2
  exact ⟨U.map v.op (t.1.2 a), (NatTrans.naturality_apply f v.op _).trans
    (congrArg (K.map v.op) (t.2 a))⟩

/-- **Sections over the image descend along the powers.** -/
theorem descends_lift_powers [Quasicategory K] (hq : IsCoCartesianFibration q)
    (hf : leftFibrations f) (he : HasPointShift e)
    (v : (InfinityCat.fullSubcomplex K (imageVertices f) : SSet.{u + 1}) ⟶ S) :
    Descends q v (Subcomplex.lift (relativeContravariantNerve.desc (restrictedImage e f))
      (range_desc_powers_le e f)) := by
  refine MarkedPair.descends_of_forall_slice hq _ fun z => descends_toBase_lift _ _ _ _ hq.1 _ ?_
  obtain ⟨u, hu⟩ : z.1 ∈ imageVertices f := by simpa using z.2 (𝟙 _)
  obtain ⟨σ, hσ⟩ := exists_lift_of_isStronglyInitial hf
    (altSlice.forget
        (const z : Δ[0] ⟶ (InfinityCat.fullSubcomplex K (imageVertices f) : SSet.{u + 1})) ≫
      (InfinityCat.fullSubcomplex K (imageVertices f)).ι)
    (HomInitial.isStronglyInitial_identity z) u
    (hu.trans (congrArg Subtype.val (SSet.yonedaEquiv_const z)).symm)
  exact descends_toBase_powers hq.1 he _ _ σ hσ

/-- **Sections descend along the restriction of a section through initial tuples.** -/
theorem descends_restrict_section [Quasicategory K] (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (hf : leftFibrations f) (he : HasPointShift e)
    (c : ∀ T : Index, ((tuplePower f).obj (op T.1)) _⦋0⦌) (hc : ∀ T, IsStronglyInitial (c T))
    {φ : nerve SmallIndex.{u} ⟶ relativeContravariantNerve (powers f)}
    (hφp : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hφ : ∀ T, φ.app (op ⦋0⦌) (nerveEquiv.symm T) =
      (relativeContravariantNerve.inclusion (powers f) T).app _ (c (AsSmall.down.obj T)))
    (hW : Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι) :
    Descends q v (nerveMap e ≫ φ ≫ relativeContravariantNerve.desc (powersImage f)) := by
  -- the section, pulled back to the index
  obtain ⟨ψ, hψp, hψ⟩ := relativeContravariantNerve.exists_section_restrict e hφp
  have hdesc : ψ ≫ relativeContravariantNerve.desc (restrictedImage e f) =
      nerveMap e ≫ φ ≫ relativeContravariantNerve.desc (powersImage f) := by
    rw [← relativeContravariantNerve.map_desc e (𝟙 _) (powersImage f) (restrictedImage e f)
      fun i => Category.id_comp _, reassoc_of% hψ]
  have : Mono ψ := mono_of_mono_fac hψp
  have hψd : Descends q (relativeContravariantNerve.desc (restrictedImage e f) ≫ v) ψ := by
    refine MarkedPair.descends_of_leftAnodyne hq
      (IsInitialOver.leftAnodyne_section hψp fun a => ?_) _
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
    have hi : ψ.app (op ⦋0⦌) (nerveEquiv.symm i) =
        (relativeContravariantNerve.inclusion (e.op ⋙ powers f) i).app _
          (c (AsSmall.down.obj (e.obj i))) :=
      relativeContravariantNerve.vertex_ext e
        (ConcreteCategory.congr_hom (NatTrans.congr_app hψp (op ⦋0⦌)) _)
        (((ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op ⦋0⦌)) _).trans
          (congrArg (φ.app _) (show (nerveMap e).app (op ⦋0⦌) (nerveEquiv.symm i) =
            nerveEquiv.symm (e.obj i) from ComposableArrows.ext₀ rfl))).trans
          ((hφ (e.obj i)).trans (relativeContravariantNerve.map_inclusion e i _).symm))
    rw [hi]
    exact relativeContravariantNerve.isInitialOver_proj _ fun {j} h => by
      obtain rfl : i = j := h
      refine (congrArg IsStronglyInitial (relativeContravariantNerve.firstValue_inclusion
        (P := e.op ⋙ powers f) i _ rfl)).mpr ?_
      rw [eqToHom_refl, op_id, (e.op ⋙ powers f).map_id]
      exact hc _
  rw [← hdesc]
  exact (hW.comp (descends_lift_powers hq hf he _)).comp hψd

/-- **The diagram of the initial tuples.**  Sections descend along it when they descend to the
image. -/
theorem exists_levelDiagram_descends [Quasicategory K] (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    (hf : leftFibrations f) (c : ∀ T : Index, ((tuplePower f).obj (op T.1)) _⦋0⦌)
    (hc : ∀ T, IsStronglyInitial (c T))
    (hW : Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι) :
    ∃ L : nerve SmallIndex.{u} ⟶ K,
      (∀ T : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm T) =
        ((image f).app (op (AsSmall.down.obj T).1)).app _ (c (AsSmall.down.obj T))) ∧
      Descends q v L := by
  let r := relativeContravariantNerve.desc (powersImage f)
  obtain ⟨φ, -, hφ, -, hdφ⟩ := relativeContravariantNerve.exists_section_descends (P := powers f)
    hq (r ≫ v) (fun T => c (AsSmall.down.obj T)) fun T => hc _
  refine ⟨φ ≫ r, fun T => ?_, (hW.comp (descends_lift_powers hq hf hasPointShift_id _)).comp hdφ⟩
  refine (NatTrans.comp_app_apply φ r _ _).trans ((congrArg (r.app _) (hφ T)).trans ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativeContravariantNerve.inclusion_desc (powersImage f) T) (op ⦋0⦌)) _

end DerivedGeometry.tuplePower
