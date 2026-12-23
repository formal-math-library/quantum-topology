/-
Cocones on families of marked discs over one marked surface, read on the unions of marked discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.KanExtension
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RestrictCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPick
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSinglesData

/-!
# The value of the extension at a marked surface, on unions of marked discs

* `FamPseudoOn.markedRestrict S`: a cocone at the one-member family of a marked surface as a
  cocone on its unions of marked discs.
* `FamPseudoOn.markedValueCocone q`: that of a value at the one-member family.
* `FamPseudoOn.isUniversal_markedValueCocone`: at a small marked surface that of the extension is
  universal.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat InfinityCat.OperadicNerve
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.LinearStructure

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  {M : CoveredSurface.{w + 1}} {E : Type (w + 1)} [Category.{w} E]

variable (V) in
/-- The inclusion of the value at a union of marked discs in that at its one-member family. -/
abbrev discIncl (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    V.discsFunctor.obj K ⥤ (V.obj (discSingle K)).total :=
  oneIncl (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K)

/-- A cocone at a one-member family as a cocone on the unions of marked discs. -/
def markedRestrict (S : V.diskFunctor.PathCocone (coveredSingle.obj M) E) :
    V.discsFunctor.PathCocone M E :=
  (S.comap (hC := CoveredSurface.continuous_comp) (P := IsMarkedDiscs) coveredSingle
    continuous_coveredSingle_map fun _ h _ => h).conj _ _ _ _ _

theorem markedRestrict_cell_app (S : V.diskFunctor.PathCocone (coveredSingle.obj M) E)
    {K K' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}} (a : K.1 ⟶ K'.1) (f' : K'.1 ⟶ M)
    (f : K.1 ⟶ M) (w : a ≫ f' = f) (x : V.discsFunctor.obj K) :
    ((markedRestrict S).cocone.cell a f' f w).hom.app x =
      (S.cocone.cell (D := discSingle K) (D' := discSingle K') (coveredSingle.map a)
        (coveredSingle.map f') (coveredSingle.map f)
        ((coveredSingle.map_comp a f').symm.trans (congrArg coveredSingle.map w))).hom.app
          ((V.discIncl K).obj x) ≫
        eqToHom (congrArg (S.cocone.leg (discSingle K') (coveredSingle.map f')).obj
          (DiskFunctor.obj_of_comp_eq_id (discEval_comp_incl K') _).symm) :=
  DiskFunctor.PathCocone.conjCell_hom_app
    (F := V.diskFunctor.comap (hC := CoveredSurface.continuous_comp) (P := IsMarkedDiscs)
      coveredSingle continuous_coveredSingle_map fun _ h _ => h)
    (fun K => Cat.of (V.markedValue (fun _ h => h) K).carrier)
    (fun K => oneIncl (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K))
    (fun K => oneEval (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K))
    (fun _ => oneEval_comp_oneIncl _)
    (DiskFunctor.PathCocone.comapCocone coveredSingle continuous_coveredSingle_map
      (fun _ h _ => h) S.cocone) a f' f w x

/-- Isomorphic cocones have isomorphic restrictions. -/
def markedRestrictIso {S S' : V.diskFunctor.PathCocone (coveredSingle.obj M) E} (j : S ≅ S') :
    markedRestrict S ≅ markedRestrict S' :=
  DiskFunctor.PathCocone.conjIso _ _ _ _ _ (DiskFunctor.PathCocone.comapIso _ _ _ j)

/-- The cocone of a chart restricts to a universal one. -/
theorem isUniversal_markedRestrict [Small.{w} M.marked.surface] (m : V.MarkedMember M) :
    V.discsStructure.IsUniversal (markedRestrict m.lift) := by
  let χ : MarkedChart m.lift := m.chart
  refine isUniversal_of_restriction (markedDiscs_le_iff (markedCopy M))
    (markedShrinkSystem V.discsFunctor M) χ.isBicolimit _ (DiskFunctor.Representatives.Cocone.isoMk
      (fun U => Functor.isoWhiskerLeft
          (V.discIncl ((markedReps M).obj U))
          (χ.iso U) ≪≫
        eqToIso (congrArg (· ⋙ (χ.σ.app ⟨U⟩).functor) (oneIncl_comp_oneEval
          (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) ((markedReps M).obj U)))))
      fun {U U'} a w => ?_)
  obtain ⟨h, rfl⟩ : ∃ h, a =
      DiskFunctor.LinearStructure.arrow (markedReps M) (markedDiscs_le_iff (markedCopy M)) h :=
    ⟨_, eq_arrow (markedReps M) (markedDiscs_le_iff (markedCopy M)) a w⟩
  ext x
  refine (chart_paste (V.discEval ((markedReps M).obj U))
    (I' := V.discIncl ((markedReps M).obj U'))
    (h := oneIncl_comp_oneEval _) (h' := oneIncl_comp_oneEval _)
    (p := (DiskFunctor.obj_of_comp_eq_id (discEval_comp_incl _) _).symm)
    (χ.σ.app ⟨U'⟩).functor (χ.iso U')
    (fun z => ((V.diskFunctor.map (discSingle ((markedReps M).obj U))
      (discSingle ((markedReps M).obj U'))).obj ⟨coveredSingle.map (markedArrow M (homOfLE h))⟩).obj
        ((V.discIncl ((markedReps M).obj U)).obj z))
    (χ.iso_natural (homOfLE h) _)
    (DiskFunctor.Representatives.Cocone.ofDiagramCocone_iso V.discsStructure
      (markedDiscs_le_iff (markedCopy M)) χ.σ (homOfLE h) x)).trans
        (congrArg (· ≫ _) (markedRestrict_cell_app m.lift _ _ _ _ x).symm)
where
  chart_paste {A A' B B' D : Type (w + 1)} [Category.{w} A] [Category.{w} A'] [Category.{w} B]
      [Category.{w} B'] [Category.{w} D] {I : A ⥤ B} (Q : B ⥤ A) {h : I ⋙ Q = 𝟭 A}
      {I' : A' ⥤ B'} {Q' : B' ⥤ A'} {h' : I' ⋙ Q' = 𝟭 A'} {s : A ⥤ D} (s' : A' ⥤ D)
      {L : B ⥤ D} {L' : B' ⥤ D} {ι : L ≅ Q ⋙ s} (ι' : L' ≅ Q' ⋙ s') (G : A → B') {x : A}
      {cell : L.obj (I.obj x) ⟶ L'.obj (G x)} {p : G x = I'.obj (Q'.obj (G x))}
      {N : ∀ z : A, s.obj z ⟶ s'.obj (Q'.obj (G z))}
      {e : Q'.obj (G x) = Q'.obj (G (Q.obj (I.obj x)))}
      (hnat : cell ≫ ι'.hom.app (G x) ≫ s'.map (eqToHom e) =
        ι.hom.app (I.obj x) ≫ N (Q.obj (I.obj x)))
      {c : s.obj x ⟶ s'.obj (Q'.obj (G x))} (hc : c = N x) :
      (ι.hom.app (I.obj x) ≫ (eqToIso (congrArg (· ⋙ s) h)).hom.app x) ≫ c =
        (cell ≫ eqToHom (congrArg L'.obj p)) ≫ ι'.hom.app (I'.obj (Q'.obj (G x))) ≫
          (eqToIso (congrArg (· ⋙ s') h')).hom.app (Q'.obj (G x)) := by
    have hx : Q.obj (I.obj x) = x := Functor.congr_obj h x
    have hN : N (Q.obj (I.obj x)) = eqToHom (congrArg s.obj hx) ≫ N x ≫
        eqToHom (congrArg (fun z => s'.obj (Q'.obj (G z))) hx.symm) := by
      generalize Q.obj (I.obj x) = z at hx
      subst hx
      simp
    have hy : eqToHom (congrArg L'.obj p) ≫ ι'.hom.app (I'.obj (Q'.obj (G x))) =
        ι'.hom.app (G x) ≫ eqToHom (congrArg (fun t => s'.obj (Q'.obj t)) p) := by
      generalize I'.obj (Q'.obj (G x)) = z at p
      subst p
      simp
    rw [hN, eqToHom_map] at hnat
    simp only [← Category.assoc, cancel_mono] at hnat
    simp [hc, reassoc_of% hy, hnat]

variable {N : CoveredSurface.{w + 1}} {E₀ : Pr.{w, w, w + 1} k}

/-- The cocone on unions of marked discs of a value at a one-member family. -/
abbrev markedValueCocone (q : V.Pick IsLargeMarked (coveredSingle.obj N) fun _ => E₀) :
    V.discsFunctor.PathCocone N E₀.carrier :=
  markedRestrict (q.col.postcomp (oneEval (rfl : PrOp.Fam.single E₀ = PrOp.Fam.single E₀)))

/-- The values of the data at the one-member family of a union of marked discs. -/
abbrev tautMarkedSingle (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    V.Pick IsLargeMarked (coveredSingle.obj K.1) fun _ => V.value K.1.marked K.2 :=
  Pick.taut V IsLargeMarked (discSingle K) fun _ => not_isLargeMarked_of_isDiskUnion K.2

theorem isUniversal_markedValueCocone_taut (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    V.discsStructure.IsUniversal (D := asPresentable (V.value K.1.marked K.2))
      (markedValueCocone (tautMarkedSingle K)) := by
  let i : markedValueCocone (tautMarkedSingle (V := V) K) ≅ V.discsFunctor.tautCocone K :=
    DiskFunctor.PathCocone.isoMk (fun _ _ => Iso.refl _)
      (fun a f' f w => NatTrans.ext (funext fun x => (Category.id_comp _).trans
        ((Category.comp_id _).trans (congrArg₂ (· ≫ ·) (Category.comp_id _) rfl)).symm))
      fun D {_ _} γ => NatTrans.ext (funext fun x =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
  exact (isUniversal_tautCocone (L := V.discsStructure) K).of_inverse (𝟙 _)
    (inferInstanceAs (𝟭 (V.value K.1.marked K.2).carrier).IsEquivalence) (𝟙 _)
    ((V.discsFunctor.tautCocone K).postcompId ≪≫ i.symm)
    (DiskFunctor.PathCocone.postcompId _ ≪≫ i)

variable (hV : V.HasMarkedProjections)

/-- The value of the extension at a one-member family. -/
abbrev markedSinglePick (N : CoveredSurface.{w + 1}) :
    V.Pick IsLargeMarked (coveredSingle.obj N) fun _ => markedExtValue V N.marked :=
  markedExtPick hV (coveredSingle.obj N)

include hV in
/-- At a small marked surface the value of the extension is universal. -/
theorem isUniversal_markedValueCocone (N : CoveredSurface.{w + 1}) [Small.{w} N.marked.surface] :
    V.discsStructure.IsUniversal (D := asPresentable (markedExtValue V N.marked))
      (markedValueCocone (markedSinglePick hV N)) := by
  by_cases hd : N.marked.IsDiskUnion
  · have h := pickIndex_markedExtPick hV (discSingle ⟨N, hd⟩)
    have key : ∀ i : PickIndex V IsLargeMarked,
        i = tautIndex (V := V) (D := discSingle ⟨N, hd⟩)
          (fun _ => not_isLargeMarked_of_isDiskUnion hd) →
        ∀ (E : Pr.{w, w, w + 1} k)
          (q : V.Pick IsLargeMarked (coveredSingle.obj N) fun _ => E),
          i = ⟨coveredSingle.obj N, _, q⟩ →
          V.discsStructure.IsUniversal (D := asPresentable E) (markedValueCocone q) := by
      rintro _ rfl E q hq
      obtain ⟨hv, hq'⟩ := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)
      obtain rfl : V.value N.marked hd = E := congrFun hv (0 : Fin 1)
      obtain rfl := eq_of_heq hq'
      exact isUniversal_markedValueCocone_taut ⟨N, hd⟩
    exact key _ h _ _ rfl
  · let m : ∀ l, V.MarkedMember (memberSurface (coveredSingle.obj N) l) :=
      fun _ => extMarked V N.marked
    have hcol : Nonempty ((markedSinglePick hV N).col ≅ markedCocone m) := by
      have hne : ¬ ∀ i : Fin 1, ((coveredSingle.obj N).fam.2 i).IsDiskUnion := fun h => hd (h 0)
      have e : markedSinglePick hV N = (exists_markedPick m hV).choose := dif_neg hne
      rw [e]
      exact (exists_markedPick m hV).choose_spec
    obtain ⟨i⟩ := hcol
    let j : markedValueCocone (markedSinglePick hV N) ≅
        markedRestrict (extMarked V N.marked).lift :=
      markedRestrictIso
        (DiskFunctor.PathCocone.postcompMapIso i _ ≪≫
          memberCoconeSingleIso (extMarked V N.marked))
    exact (isUniversal_markedRestrict (extMarked V N.marked)).of_inverse (𝟙 _)
      (inferInstanceAs (𝟭 (markedExtValue V N.marked).carrier).IsEquivalence) (𝟙 _)
      (DiskFunctor.PathCocone.postcompId _ ≪≫ j.symm)
      (DiskFunctor.PathCocone.postcompId _ ≪≫ j)

end FamPseudoOn

end FactorizationHomology.Bridge

end
