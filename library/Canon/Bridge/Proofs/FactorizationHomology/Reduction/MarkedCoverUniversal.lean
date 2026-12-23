/-
The comparisons of values along covers of marked surfaces have universal coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.CoverUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPick
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSymMon

/-!
# Values along covers of marked surfaces

* `FamPseudoOn.selectCoconeIso`: the cocone of the members after keeping some of them.
* `FamPseudoOn.isUniversalHom_of_isMarkedCover`: a morphism of the values at the members over a
  cover, compatible with the cocones, has universal coordinates.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor.PathCocone

/-- Functors that agree after a full functor that is surjective on objects agree. -/
theorem nonempty_iso_of_comp_full {A : Type*} {B : Type*} {C : Type*} [Category A] [Category B]
    [Category C] (Q : A ⥤ B) [Q.Full] (hQ : Function.Surjective Q.obj) {G G' : B ⥤ C}
    (e : Q ⋙ G ≅ Q ⋙ G') : Nonempty (G ≅ G') := by
  obtain ⟨a, ha⟩ := (bijective_whiskerLeft_of_full Q hQ G G').2 e.hom
  obtain ⟨b, hb⟩ := (bijective_whiskerLeft_of_full Q hQ G' G).2 e.inv
  simp only at ha hb
  exact ⟨⟨a, b, (bijective_whiskerLeft_of_full Q hQ G G).1 (by
    simp [Functor.whiskerLeft_comp, ha, hb]), (bijective_whiskerLeft_of_full Q hQ G' G').1 (by
    simp [Functor.whiskerLeft_comp, ha, hb])⟩⟩

variable (X : coveringClass.{w + 1}.Wide) {n : ℕ} {ι : Fin n → Fin X.fam.1}
  (hι : Function.Injective ι)

variable (ι) in
/-- The family of some members. -/
abbrev selectMembers : coveringClass.{w + 1}.Wide :=
  ⟨⟨n, fun l => X.fam.2 (ι l)⟩⟩

include hι in
theorem exists_selectMembers : ∃ s : X ⟶ selectMembers X ι,
    (∀ i l, Fam.Hom.index s.1 i = some l ↔ ι l = i) ∧
      ∀ l (h : Fam.Hom.index s.1 (ι l) = some l), slot s.1 h = 𝟙 _ := by
  classical
  let α (i : Fin X.fam.1) : Option (Fin n) :=
    if h : ∃ l, ι l = i then some h.choose else none
  have hα : ∀ i l, α i = some l ↔ ι l = i := fun i l => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hi : ∃ l, ι l = i
      · exact (congrArg ι (Option.some_injective _ ((dif_pos hi).symm.trans h))).symm.trans
          hi.choose_spec
      · exact absurd ((dif_neg hi).symm.trans h) (Option.some_ne_none l).symm
    · have hi : ∃ l, ι l = i := ⟨l, h⟩
      exact (dif_pos hi).trans (congrArg some (hι (hi.choose_spec.trans h.symm)))
  obtain ⟨S, hS, hs⟩ := exists_hom_of_slots (X := X.fam) (Y := (selectMembers X ι).fam) α
    (fun i l h => eqToHom (congrArg X.fam.2 ((hα i l).1 h).symm))
    (fun i l h => injective_markedForget_map _)
    (fun i i' hne l h h' => absurd (((hα i l).1 h).symm.trans ((hα i' l).1 h')) hne)
  refine ⟨⟨S, fun l q hq => ?_⟩, fun i l => by rw [hS]; exact hα i l,
    fun l h => (hs _ _ ((congrFun hS _).symm.trans h) h).trans (eqToHom_refl _ _)⟩
  have hl : Fam.Hom.index S (ι l) = some l := (congrFun hS _).trans ((hα _ _).2 rfl)
  refine ⟨ι l, _, slot_spec S hl, q, ?_⟩
  exact (congrArg (fun g : X.fam.2 (ι l) ⟶ X.fam.2 (ι l) => MarkedPointSurface.forget.map g q)
    ((hs _ l ((congrFun hS _).symm.trans hl) hl).trans (eqToHom_refl _ _))).trans
      (MarkedPointSurface.forget.map_id_apply _ _)

/-- The covering morphism that keeps some members. -/
def selectTo : X ⟶ selectMembers X ι :=
  (exists_selectMembers X hι).choose

theorem index_selectTo {i : Fin X.fam.1} {l : Fin n} :
    Fam.Hom.index (selectTo X hι).1 i = some l ↔ ι l = i :=
  (exists_selectMembers X hι).choose_spec.1 i l

theorem slot_selectTo (l : Fin n) (h : Fam.Hom.index (selectTo X hι).1 (ι l) = some l) :
    slot (selectTo X hι).1 h = 𝟙 _ :=
  (exists_selectMembers X hι).choose_spec.2 l h

/-- Keeping a kept member is keeping it. -/
theorem selectTo_inertTo (l : Fin n) :
    selectTo X hι ≫ inertTo (selectMembers X ι) l = inertTo X (ι l) := by
  refine (comp_inertTo (X := X) (Y := selectMembers X ι) (selectTo X hι) (i := ι l)
    ((index_selectTo X hι).2 rfl) (fun _ h => ((index_selectTo X hι).1 h).symm)
    (𝟙 _) (slot_selectTo X hι l _).symm).trans ?_
  exact (congrArg (inertTo X (ι l) ≫ ·) (coveredSingle.map_id _)).trans (Category.comp_id _)

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion} {X}
  (m : ∀ j, V.MarkedMember (memberSurface X j))

/-- The projection to the values at some members. -/
abbrev selectEval (ι : Fin n → Fin X.fam.1) : (markedValues m).total ⥤
    (markedValues (X := selectMembers X ι) fun l => m (ι l)).total :=
  Pi.comap (fun i => (markedValues m).cat i) ι

/-- The cocone of the members, on some of them, is theirs after keeping them. -/
def selectCoconeIso : (markedCocone m).postcomp (selectEval m ι) ≅
    (markedCocone (X := selectMembers X ι) fun l => m (ι l)).precomp (selectTo X hι) :=
  (piIso fun l => postcompComp (markedCocone m) (selectEval m ι) (Pi.eval _ l) ≪≫
    whiskerIso (markedCocone m) (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
        selectEval m ι ⋙ Pi.eval _ l ≅ Pi.eval _ (ι l)) ≪≫
    piEval _ (ι l) ≪≫ eqToIso (congrArg (m (ι l)).lift.precomp (selectTo_inertTo X hι l).symm) ≪≫
    precompComp (m (ι l)).lift (selectTo X hι) (inertTo (selectMembers X ι) l) _ rfl) ≪≫
  (piIso fun l => (postcompPrecomp _ _ _).symm ≪≫
    precompMapIso (piEval _ l) (selectTo X hι)).symm

end FamPseudoOn

namespace FamPseudoOn

variable {k : Type w} [Field k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  (hV : V.HasMarkedProjections) (hF : V.IsMarkedFusing) {X Y : coveringClass.{w + 1}.Wide}
  (mX : ∀ i, V.MarkedMember (memberSurface X i)) (mY : ∀ j, V.MarkedMember (memberSurface Y j))
  {F : X ⟶ Y} {g : markedValues mX ⟶ markedValues mY}

omit [Field k] in
theorem isLargeSurface_member {i : Fin X.fam.1} {j : Fin Y.fam.1}
    (h : Fam.Hom.index F.1 i = some j) (hi : ¬ Small.{w} (memberSurface X i).marked.surface) :
    IsLargeSurface.{w + 1, w} (memberSurface Y j).marked.surface :=
  isLargeSurface_of_hom (slot F.1 h).1 hi

include hV hF in
/-- A morphism of the values over a cover, compatible with the cocones of the members, has
universal coordinates. -/
theorem isUniversalHom_of_isMarkedCover
    (hg : PrOp.Fam.Hom.index g = OperadicNerve.Fam.Hom.index F.1)
    (e : (markedCocone mX).postcomp (PrOp.Fam.Hom.functor g) ≅ (markedCocone mY).precomp F)
    (hc : IsMarkedCover F.1) : IsUniversalHom g := by
  classical
  choose G hG hGeq using fun j => exists_coord g hg j
  refine isUniversalHom_of_coord g hg G (fun j => ?_) fun j => ⟨eqToIso (hGeq j)⟩
  let p (i : Fin X.fam.1) : Prop := Fam.Hom.index F.1 i = some j
  let A := fun i : {i : Fin X.fam.1 // p i} => (markedValues mX).cat i.1
  by_cases hs : ∀ i, p i → Small.{w} (memberSurface X i).marked.surface
  · obtain ⟨n, σ, -⟩ : ∃ (n : ℕ) (_ : Fin n ≃ {i : Fin X.fam.1 // p i}), True :=
      ⟨_, (Fintype.equivFin _).symm, trivial⟩
    let ι : Fin n → Fin X.fam.1 := fun l => (σ l).1
    have hι : Function.Injective ι := Subtype.val_injective.comp σ.injective
    let W := selectMembers X ι
    let mW : ∀ l, V.MarkedMember (memberSurface W l) := fun l => mX (ι l)
    have : ∀ l, Small.{w} (memberSurface W l).marked.surface := fun l => hs _ (σ l).2
    have : Small.{w} (memberSurface Y j).marked.surface := small_of_surjective
      (f := fun q : Σ l, (memberSurface W l).marked.surface =>
        Surface.Hom.toContinuousMap (slot F.1 (σ q.1).2).1 q.2) fun y => by
          obtain ⟨i, hi, x, hx⟩ := hc j y
          have key : ∀ (s : {i : Fin X.fam.1 // p i}) (l : Fin n), σ l = s →
              ∀ x, ∃ x', Surface.Hom.toContinuousMap (slot F.1 (σ l).2).1 x' =
                Surface.Hom.toContinuousMap (slot F.1 s.2).1 x := by
            rintro _ l rfl x
            exact ⟨x, rfl⟩
          obtain ⟨x', hx'⟩ := key ⟨i, hi⟩ _ (σ.apply_symm_apply _) x
          exact ⟨⟨_, x'⟩, hx'.trans hx⟩
    obtain ⟨Φ, hΦi, hΦs⟩ := exists_hom_of_slots (X := W.fam)
      (Y := (coveredSingle.obj (memberSurface Y j)).fam) (fun _ => some (0 : Fin 1))
      (fun l o h => slot F.1 (σ l).2 ≫ eqToHom (congrArg (fun _ => Y.fam.2 j) h))
      (fun l o h => injective_markedForget_map _) (fun l l' hne o h h' => by
        obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact disjoint_slot F.1 (fun h => hne (hι h)) (σ l).2 (σ l').2)
    have hΦ : ∀ l, Fam.Hom.index Φ l = some (0 : Fin 1) := congrFun hΦi
    have hΦslot : ∀ l, slot Φ (hΦ l) = slot F.1 (σ l).2 := fun l =>
      (hΦs l (0 : Fin 1) rfl (hΦ l)).trans (Category.comp_id _)
    have hΦc : IsCover fun l => (slot Φ (hΦ l)).1 := by
      simp only [hΦslot]
      refine ⟨fun l l' hne => disjoint_slot F.1 (fun h => hne (hι h)) (σ l).2 (σ l').2,
        fun y => ?_⟩
      obtain ⟨⟨i, hi⟩, x, hx⟩ := (hc.isCover j).exists_eq y
      obtain ⟨l, hl⟩ := σ.surjective ⟨i, hi⟩
      have key : ∀ (s : {i : Fin X.fam.1 // p i}), σ l = s → ∀ x, ∃ x',
          Surface.Hom.toContinuousMap (slot F.1 (σ l).2).1 x' =
            Surface.Hom.toContinuousMap (slot F.1 s.2).1 x := by
        rintro _ rfl x
        exact ⟨x, rfl⟩
      obtain ⟨x', hx'⟩ := key _ hl x
      exact ⟨l, x', hx'.trans hx⟩
    let Φ' : W ⟶ coveredSingle.obj (memberSurface Y j) := ⟨Φ, fun o q hq => by
      obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨l, x, hx⟩ := hΦc.exists_eq q
      exact ⟨l, _, slot_spec Φ (hΦ l), x, hx⟩⟩
    have hsq : selectTo X hι ≫ Φ' = F ≫ inertTo Y j := by
      refine FamClass.wide_ext (hom_ext_slots (funext fun i => Option.ext fun o => ?_)
        fun i o h₁ h₂ => ?_)
      · obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1
            ((Fam.Hom.index_comp (selectTo X hι).1 Φ i).symm.trans h)
          obtain rfl := (index_selectTo X hι).1 hl
          exact (Fam.Hom.index_comp F.1 (inertTo Y j).1 _).trans
            (Option.bind_eq_some_iff.2 ⟨j, (σ l).2, index_inertTo_eq_some.2 rfl⟩)
        · obtain ⟨j', hj', hj⟩ := Option.bind_eq_some_iff.1
            ((Fam.Hom.index_comp F.1 (inertTo Y j).1 i).symm.trans h)
          obtain rfl := index_inertTo_eq_some.1 hj
          obtain ⟨l, hl⟩ := σ.surjective ⟨i, hj'⟩
          exact (Fam.Hom.index_comp (selectTo X hι).1 Φ i).trans (Option.bind_eq_some_iff.2
            ⟨l, (index_selectTo X hι).2 (congrArg Subtype.val hl), hΦ l⟩)
      · obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1
          ((Fam.Hom.index_comp (selectTo X hι).1 Φ i).symm.trans h₁)
        obtain rfl := (index_selectTo X hι).1 hl
        refine (slot_comp (selectTo X hι).1 Φ hl (hΦ l) h₁).trans ?_
        refine Eq.trans ?_ (slot_comp F.1 (inertTo Y j).1 (σ l).2
          (index_inertTo_eq_some.2 rfl) h₂).symm
        rw [slot_selectTo, hΦslot]
        refine (Category.id_comp _).trans (Eq.trans ?_
          (congrArg (slot F.1 (σ l).2 ≫ ·) (slot_inertTo Y j _).symm))
        exact (Category.comp_id _).symm
    have hsee : LegsSee (V := V) (E := (mY j).value) (X := W) (fun _ => True) ((mY j).lift.precomp Φ').cocone := fun D f => by
      refine ((mY j).isMultiOn D (f ≫ Φ')).congr fun i =>
        ⟨fun h => ?_, fun ⟨l, hl, _⟩ => (Fam.Hom.index_comp f.1 Φ i).trans
          (Option.bind_eq_some_iff.2 ⟨l, hl, hΦ l⟩)⟩
      obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1
        ((Fam.Hom.index_comp f.1 Φ i).symm.trans h)
      exact ⟨l, hl, trivial⟩
    obtain ⟨T₀, hT₀, ⟨iT⟩⟩ := exists_factor_marked mW hV (E := (mY j).value)
      (p := fun _ => True) ((mY j).lift.precomp Φ') hsee
    have hT : IsCocontinuousMultilinear k T₀ :=
      hT₀.isCocontinuousMultilinear fun _ => trivial
    have hu := isUniversal_of_markedCover hV hF (Φ := Φ') hΦ hΦc mW (mY j) hT iT
    let c : (markedCocone mX).postcomp (selectEval mX ι ⋙ T₀) ≅
        (markedCocone mX).postcomp (PrOp.Fam.Hom.functor g ⋙ Pi.eval (fun j => (markedValues mY).cat j) j) :=
      (postcompComp _ _ _).symm ≪≫ postcompMapIso (selectCoconeIso hι mX) T₀ ≪≫
        (postcompPrecomp _ _ _).symm ≪≫ precompMapIso iT (selectTo X hι) ≪≫
        (precompComp (mY j).lift (selectTo X hι) Φ' _ rfl).symm ≪≫
        eqToIso (congrArg (mY j).lift.precomp hsq) ≪≫
        precompComp (mY j).lift F (inertTo Y j) _ rfl ≪≫
        precompMapIso (piEval (fun j => (mY j).lift.precomp (inertTo Y j)) j).symm F ≪≫
        postcompPrecomp _ _ _ ≪≫ postcompMapIso e.symm _ ≪≫ postcompComp _ _ _
    have hm₁ : IsMultiOn p (selectEval mX ι ⋙ T₀) :=
      isMultiOn_comap_comp (A := markedValues mX) (Pi.comap A σ ⋙ T₀)
        ((isTested_multi_iff (C := fun i : {i : Fin X.fam.1 // p i} => (mX i.1).value)).1
          ((isTested_comap_iff σ (𝔸 := A) fun i => idTests (mX i.1).value).1
            ((isTested_multi_iff (C := fun l => (mX (ι l)).value)).2 hT)))
    have hm₂ : IsMultiOn p (PrOp.Fam.Hom.functor g ⋙ Pi.eval (fun j => (markedValues mY).cat j) j) :=
      (isMultiOn_coord g j).congr fun i => iff_of_eq (congrArg (· = some j) (congrFun hg i))
    have hp : (∀ i, p i → Small.{w} (memberSurface X i).marked.surface) ∨
        IsZeroCat (mY j).value.carrier := Or.inl hs
    obtain ⟨θ, -⟩ := ((determines_coordinate mX hV hp hm₁ hm₂).existsUnique_iso
      (determines_coordinate mX hV hp hm₂ hm₁) (determines_coordinate mX hV hp hm₁ hm₁)
      (determines_coordinate mX hV hp hm₂ hm₂) c).exists
    have : (Pi.comap (fun i => (markedValues mX).cat i) (Subtype.val (p := p))).Full :=
      full_comap Subtype.val_injective
    obtain ⟨θ'⟩ := nonempty_iso_of_comp_full
      (Pi.comap (fun i => (markedValues mX).cat i) (Subtype.val (p := p)))
      (surjective_comap Subtype.val_injective fun i => nonempty_carrier (mX i).value)
      (G := Pi.comap A σ ⋙ T₀) (G' := G j) (θ ≪≫ eqToIso (hGeq j))
    exact ((IsUniversal.of_equivalence (Pi.equivalenceOfEquiv A σ).symm fun D' H =>
      isTested_comap_iff σ (𝔸 := A) fun i => idTests (mX i.1).value).comp hu).of_iso θ'
  · obtain ⟨i, hi⟩ := not_forall.1 hs
    obtain ⟨hi, hi'⟩ := Classical.not_imp.1 hi
    exact isUniversal_of_isZeroCat
      (fun i : {i : Fin X.fam.1 // p i} => (mX i.1).value) (i := ⟨i, hi⟩)
      ((mX i).isZeroCat hi') ((mY j).isZeroCat (isLargeSurface_member (F := F) hi hi')) (G j)

end FamPseudoOn

end FactorizationHomology.Bridge

end
