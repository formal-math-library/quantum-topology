/-
The values at the members give universal cocones at every family of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Extension
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pick
import Canon.Bridge.Proofs.FactorizationHomology.Families.Replace
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSeen

/-!
# Universal cocones at families of marked surfaces

* `FamPseudoOn.exists_markedPick`: at every family of marked surfaces the values at the members,
  with the cocone of the members, classify the cocones whose legs are functors of several
  variables, where the targets of members too large for the universe are zero.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam Canon.PresentableLinearCategory

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  {X : coveringClass.{w + 1}.Wide} (m : ∀ j, V.MarkedMember (memberSurface X j))

/-- A marked surface that is too large for the universe. -/
abbrev IsLargeMarked (M : MarkedPointSurface.{w + 1}) : Prop :=
  IsLargeSurface.{w + 1, w} M.surface

variable {E : Pr.{w, w, w + 1} k} {p : Fin X.fam.1 → Prop} (hV : V.HasMarkedProjections)
  (hp : (∀ j, p j → Small.{w} (memberSurface X j).marked.surface) ∨ IsZeroCat E.carrier)

include hV hp in
/-- A cocone that sees some members, small ones or into a zero category, factors. -/
theorem exists_factor_coordinate (H : V.diskFunctor.PathCocone X E.carrier)
    (hH : LegsSee p H.cocone) : ∃ G : (markedValues m).total ⥤ E.carrier, IsMultiOn p G ∧
      Nonempty ((markedCocone m).postcomp G ≅ H) := by
  classical
  rcases hp with hp | hE
  · obtain ⟨Φ, hΦ, ⟨e⟩⟩ := (classifiesSeen_seenData m hV p hp).exists_factor H hH
    exact ⟨seenValues m p ⋙ Φ, isMultiOn_comap_comp (A := markedValues m) Φ hΦ,
      ⟨(DiskFunctor.PathCocone.postcompMapIso (seenPiIso m p) Φ ≪≫
        DiskFunctor.PathCocone.postcompComp _ _ _).symm ≪≫ e⟩⟩
  · obtain ⟨x⟩ := nonempty_carrier E
    refine ⟨(Functor.const _).obj x, isMultiOn_of_subsingleton hE.subsingleton
      hE.subsingleton_hom _ _, ⟨DiskFunctor.PathCocone.isoMk (fun D f => eqToIso ?_) ?_ ?_⟩⟩
    · exact CategoryTheory.Functor.ext (fun _ => hE.subsingleton.elim _ _)
        fun _ _ _ => (hE.subsingleton_hom _ _).elim _ _
    · exact fun _ _ _ _ => NatTrans.ext (funext fun _ => (hE.subsingleton_hom _ _).elim _ _)
    · exact fun _ _ _ _ => NatTrans.ext (funext fun _ => (hE.subsingleton_hom _ _).elim _ _)

include hV hp in
/-- The cocone of the members determines functors of these members. -/
theorem determines_coordinate {G G' : (markedValues m).total ⥤ E.carrier} (hG : IsMultiOn p G)
    (hG' : IsMultiOn p G') : (markedCocone m).Determines G G' := by
  classical
  rcases hp with hp | hE
  · obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_multi_of_isMultiOn (A := markedValues m) hG
    obtain ⟨Φ', hΦ', ⟨i'⟩⟩ := exists_multi_of_isMultiOn (A := markedValues m) hG'
    have : (seenValues m p).Full := full_comap Subtype.val_injective
    exact (DiskFunctor.PathCocone.Determines.comp
      (surjective_comap Subtype.val_injective fun j => nonempty_carrier (m j).value)
      (((classifiesSeen_seenData m hV p hp).determines hΦ hΦ').congr
        (seenPiIso m p).symm)).congr_functor i i'
  · have := hE.subsingleton
    exact DiskFunctor.PathCocone.Determines.of_subsingleton hE.subsingleton_hom _ _ _

include hV in
/-- At every family of marked surfaces the values at the members classify the cocones whose legs
are functors of several variables, with a cocone isomorphic to that of the members. -/
theorem exists_markedPick : ∃ P : V.Pick IsLargeMarked X fun j => (m j).value,
    Nonempty (P.col ≅ markedCocone m) := by
  have hg : ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) (f : D.1 ⟶ X),
      ∃ g : V.obj D ⟶ markedValues m, PrOp.Fam.Hom.index g = OperadicNerve.Fam.Hom.index f.1 ∧
        Nonempty (PrOp.Fam.Hom.functor g ≅ (markedCocone m).cocone.leg D f) := fun D f =>
    exists_iso_functor (A := V.obj D) (T := markedValues m)
      (OperadicNerve.Fam.Hom.index (X := D.1.fam) (Y := X.fam) f.1)
      ((markedCocone m).cocone.leg D f) (isMultiOn_markedCocone m D f)
  choose g hgi hge using hg
  let e D f : PrOp.Fam.Hom.functor (g D f) ≅ (markedCocone m).cocone.leg D f := (hge D f).some
  let R : V.diskFunctor.PathCocone X (markedValues m).total :=
    DiskFunctor.PathCocone.replace (markedCocone m) e
  let iR : R ≅ markedCocone m := DiskFunctor.PathCocone.replaceIso (markedCocone m) e
  have hc : ∀ (Y : PrOp.Fam.{w} k) (α : Fin X.fam.1 → Option (Fin Y.1)),
      IsAdmissible IsLargeMarked X α → ∀ j, (∀ l, α l = some j →
        Small.{w} (memberSurface X l).marked.surface) ∨ IsZeroCat (Y.2 j).carrier :=
    fun Y α hα j => (em _).imp_right fun h => by
      obtain ⟨l, hl⟩ := not_forall.1 h
      obtain ⟨hl, hl'⟩ := Classical.not_imp.1 hl
      exact hα l j hl fun hs => hl' hs
  have hout : ∀ (Y : PrOp.Fam.{w} k) (α : Fin X.fam.1 → Option (Fin Y.1)),
      IsAdmissible IsLargeMarked X α → ∀ G : V.diskFunctor.PathCocone X Y.total,
        V.HasMultiLegs α G → Nonempty (V.Factor (Y := markedValues m) R α G) :=
    fun Y α hα G hG => by
    have hH : ∀ j, LegsSee (E := Y.2 j) (fun l => α l = some j)
        (G.postcomp (Pi.eval (fun j => Y.cat j) j)).cocone := fun j D f => by
      obtain ⟨h, hi, hf⟩ := hG D f
      exact ((isMultiOn_coord h j).of_iso (Functor.isoWhiskerRight (eqToIso hf) _)).congr
        fun i => (iff_of_eq (congrArg (· = some j) (congrFun hi i))).trans
          Option.bind_eq_some_iff
    choose G₁ hG₁ hi using fun j =>
      exists_factor_coordinate m hV (hc Y α hα j) (G.postcomp (Pi.eval _ j)) (hH j)
    obtain ⟨h, hhi, ⟨eh⟩⟩ := exists_iso_functor (A := markedValues m) (T := Y) α (Functor.pi' G₁)
      hG₁
    let i₁ : (markedCocone m).postcomp (Functor.pi' G₁) ≅ G :=
      DiskFunctor.PathCocone.piIso (fun j => DiskFunctor.PathCocone.postcompComp _ _ _ ≪≫
          DiskFunctor.PathCocone.whiskerIso (markedCocone m)
            (NatIso.ofComponents (fun _ => Iso.refl _)
              fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
                Functor.pi' G₁ ⋙ Pi.eval _ j ≅ G₁ j) ≪≫ (hi j).some) ≪≫
        (DiskFunctor.PathCocone.piIso fun j => Iso.refl _).symm
    exact ⟨⟨h, hhi, DiskFunctor.PathCocone.postcompMapIso iR (PrOp.Fam.Hom.functor h) ≪≫
      DiskFunctor.PathCocone.whiskerIso (markedCocone m) eh ≪≫ i₁⟩⟩
  have hdet : ∀ (Y : PrOp.Fam.{w} k) (α : Fin X.fam.1 → Option (Fin Y.1)),
      IsAdmissible IsLargeMarked X α → ∀ h h' : markedValues m ⟶ Y, PrOp.Fam.Hom.index h = α →
        PrOp.Fam.Hom.index h' = α →
          R.Determines (PrOp.Fam.Hom.functor h) (PrOp.Fam.Hom.functor h') :=
    fun Y α hα h h' hi hi' => DiskFunctor.PathCocone.Determines.congr
      (DiskFunctor.PathCocone.Determines.pi fun j => determines_coordinate m hV (hc Y α hα j)
        ((isMultiOn_coord h j).congr fun l => iff_of_eq (congrArg (fun β => β l = some j) hi))
        ((isMultiOn_coord h' j).congr fun l => iff_of_eq (congrArg (fun β => β l = some j) hi')))
      iR
  exact ⟨{ col := R
           hasMultiLegs := fun D d => ⟨g D d,
             (hgi D d).trans (funext fun i => (Option.bind_fun_some _).symm), rfl⟩
           out := fun Y α hα G hG => (hout Y α hα G hG).some
           existsUnique := fun Y α hα h h' hi hi' e' =>
             (hdet Y α hα h h' hi hi').existsUnique_iso (hdet Y α hα h' h hi' hi)
               (hdet Y α hα h h hi hi) (hdet Y α hα h' h' hi' hi') e'
           isZeroCat := fun i => (m i).isZeroCat }, ⟨iR⟩⟩

theorem exists_extMarked (V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion)
    (M : MarkedPointSurface.{w + 1}) :
    ∃ m : V.MarkedMember ⟨M⟩, ∀ hM : M.IsDiskUnion, m.value = V.value M hM := by
  by_cases h : M.IsDiskUnion
  · obtain ⟨m, hm⟩ := exists_markedMember_of_isDiskUnion (V := V) (M := ⟨M⟩) h
    exact ⟨m, fun _ => hm⟩
  · obtain ⟨m⟩ := exists_markedMember V ⟨M⟩
    exact ⟨m, fun hM => absurd hM h⟩

variable (V) in
/-- The chosen category with cocone at a marked surface. -/
def extMarked (M : MarkedPointSurface.{w + 1}) : V.MarkedMember ⟨M⟩ :=
  (exists_extMarked V M).choose

variable (V) in
/-- The value at a marked surface. -/
def markedExtValue (M : MarkedPointSurface.{w + 1}) : Pr.{w, w, w + 1} k :=
  (extMarked V M).value

theorem markedExtValue_eq {M : MarkedPointSurface.{w + 1}} (hM : M.IsDiskUnion) :
    markedExtValue V M = V.value M hM :=
  (exists_extMarked V M).choose_spec hM

theorem not_isLargeMarked_of_isDiskUnion {M : MarkedPointSurface.{w + 1}} (hM : M.IsDiskUnion) :
    ¬ IsLargeMarked.{w} M :=
  not_not.2 (small_of_markedDiscs hM)

open Classical in
/-- The cocone at a family of marked surfaces, that of the data when all members are unions of
marked discs. -/
def markedExtPick (hV : V.HasMarkedProjections) (X : coveringClass.{w + 1}.Wide) :
    V.Pick IsLargeMarked X fun j => markedExtValue V (X.fam.2 j) :=
  if h : ∀ i, (X.fam.2 i).IsDiskUnion then
    (Pick.taut V IsLargeMarked ⟨X, h⟩ fun i => not_isLargeMarked_of_isDiskUnion (h i)).castValue
      (funext fun i => (markedExtValue_eq (h i)).symm)
  else (exists_markedPick (fun j => extMarked V (X.fam.2 j)) hV).choose

theorem pickIndex_markedExtPick (hV : V.HasMarkedProjections)
    (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion) :
    pickIndex (markedExtValue V) (markedExtPick hV) D.1 =
      tautIndex (V := V) (Large := IsLargeMarked)
        fun i => not_isLargeMarked_of_isDiskUnion (D.2 i) := by
  have h : ∀ i, (D.1.fam.2 i).IsDiskUnion := D.2
  exact (congrArg (fun p => (⟨D.1, fun l => markedExtValue V (D.1.fam.2 l), p⟩ :
    PickIndex V IsLargeMarked)) (dif_pos h)).trans (sigma_castValue _ _)

/-- The coherent data on all families of marked surfaces. -/
def markedExtension (hV : V.HasMarkedProjections) :
    FamPseudoOn k coveringClass.{w + 1} fun _ => True :=
  assemble (V := V) (fun f h => isLargeSurface_of_hom f.1 h) (markedExtValue V) (markedExtPick hV)

end FamPseudoOn

end FactorizationHomology.Bridge

end
