import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Lemmas.DerivedGeometry.AffineMorphism.OpenIntersection
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.DerivedGeometry.Sieves.InitialTransfer

/-!
# Initial points of opens and their preimages

An affine open of the source of a map to a prestack with affine diagonal meets the preimage of an
affine open of the target in a set with an initial dg point, and so do finite intersections of
such sets.  Initial points pass between an open and the prestack it spans.

## Main results

* `DerivedGeometry.Prestack.exists_initial_preimage`: preimages along maps from an affine;
* `DerivedGeometry.Prestack.isStronglyInitial_subprestack_iff`: transfer to the open;
* `DerivedGeometry.Prestack.exists_initial_intersections`: the intersections.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat

noncomputable section

namespace InfinityCat

/-- A monomorphism onto the simplices with vertices in `P` matches initial vertices of a set with
those of its preimage. -/
theorem isStronglyInitial_preimage_mono_iff {A K : SSet.{u}} (j : A ⟶ K) [Mono j]
    {P S : Set (K _⦋0⦌)} (hj : InfinityCat.fullSubcomplex K P ≤ SSet.Subcomplex.range j)
    (hS : S ⊆ P) {x : A _⦋0⦌}
    {h : x ∈ (InfinityCat.fullSubcomplex A {v | j.app _ v ∈ S}).obj (op ⦋0⦌)}
    {h' : j.app _ x ∈ (InfinityCat.fullSubcomplex K S).obj (op ⦋0⦌)} :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex K S : SSet.{u})) ⟨j.app _ x, h'⟩ ↔
      IsStronglyInitial
        (X := (InfinityCat.fullSubcomplex A {v | j.app _ v ∈ S} : SSet.{u})) ⟨x, h⟩ := by
  have e : (InfinityCat.fullSubcomplex K S).preimage j =
      InfinityCat.fullSubcomplex A {v | j.app _ v ∈ S} :=
    (DerivedGeometry.preimage_fullSubcomplex_eq j (𝟙 A) (P := S) (Q := {v | j.app _ v ∈ S})
      fun _ => Iff.rfl).trans (Subfunctor.ext rfl)
  suffices ∀ (B : A.Subcomplex) (hB : (InfinityCat.fullSubcomplex K S).preimage j = B)
      (hx : x ∈ B.obj (op ⦋0⦌)),
      (IsStronglyInitial (X := (InfinityCat.fullSubcomplex K S : SSet.{u})) ⟨j.app _ x, h'⟩ ↔
        IsStronglyInitial (X := (B : SSet.{u})) ⟨x, hx⟩) from this _ e _
  rintro _ rfl hx
  let φ := SSet.Subcomplex.fromPreimage (InfinityCat.fullSubcomplex K S) j
  have : ∀ d, IsIso (φ.app d) := fun d => (isIso_iff_bijective (φ.app d)).2
    ⟨fun a b h => Subtype.ext ((mono_iff_injective (j.app d)).1 inferInstance
      (congrArg Subtype.val h :)), fun v => by
      obtain ⟨a, ha⟩ := hj d (fun w => hS (v.2 w) : v.1 ∈ (InfinityCat.fullSubcomplex K P).obj d)
      exact ⟨⟨a, show j.app d a ∈ _ from ha ▸ v.2⟩, Subtype.ext ha⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact isStronglyInitial_app_iff_of_isIso φ ⟨x, hx⟩

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

section Open

variable {X : Prestack k} {P : Set (X.points _⦋0⦌)} (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P)

omit [CharZero k] in
/-- The dg points of a prestack spanned by an upward closed set are those over it. -/
theorem fullSubcomplex_le_range_subprestackMap :
    InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) {v | v.1.1 ∈ P} ≤
      SSet.Subcomplex.range (dgPointsMap (subprestackMap X hP)) :=
  fun _ v hv => ⟨⟨(⟨v.1.1, hv⟩, v.1.2), v.2⟩, rfl⟩

omit [CharZero k] in
/-- The points of a prestack spanned by an upward closed set lie in it. -/
theorem dgPointsMap_subprestackMap_mem
    (a : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌) :
    ((dgPointsMap (subprestackMap X hP)).app _ a).1.1 ∈ P :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.1.1.2

omit [CharZero k] in
/-- **Initial points of a set inside an open are those of the prestack it spans.** -/
theorem isStronglyInitial_subprestack_iff {S : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌)}
    (hS : S ⊆ {v | v.1.1 ∈ P}) {x : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌}
    {h : x ∈ (InfinityCat.fullSubcomplex (dgPoints (subprestack X hP) : SSet.{u + 1})
      {v | (dgPointsMap (subprestackMap X hP)).app _ v ∈ S}).obj (op ⦋0⦌)}
    {h' : (dgPointsMap (subprestackMap X hP)).app _ x ∈
      (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) S).obj (op ⦋0⦌)} :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) S : SSet.{u + 1}))
        ⟨(dgPointsMap (subprestackMap X hP)).app _ x, h'⟩ ↔
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex
        (dgPoints (subprestack X hP) : SSet.{u + 1})
        {v | (dgPointsMap (subprestackMap X hP)).app _ v ∈ S} : SSet.{u + 1})) ⟨x, h⟩ :=
  have := mono_dgPointsMap_subprestackMap X hP
  isStronglyInitial_preimage_mono_iff _ (fullSubcomplex_le_range_subprestackMap hP) hS

end Open

variable {U Z : Prestack k} (g : U ⟶ Z)
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hdiag : HasAffineDiagonal Z.proj)
  (hU : ∃ o : U.points _⦋0⦌, IsStronglyInitial o)

include hT hdiag hU in
/-- **The preimage of an affine set along a map from an affine has an initial point.** -/
theorem exists_initial_preimage
    {R : Set ((dgPoints Z : SSet.{u + 1}) _⦋0⦌)} (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)
    {z : (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) R : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) :
    ∃ x : (InfinityCat.fullSubcomplex (dgPoints U : SSet.{u + 1})
      {v | (dgPointsMap g).app _ v ∈ R} : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial x := by
  let π := pathReplacement.proj g
  let s := fibreProduct.snd (𝟙 Z) g
  let i := pathReplacement.incl g
  have := quasicategory_dgPoints Z
  have := quasicategory_dgPoints U
  have := quasicategory_dgPoints (pathReplacement g)
  have hs : SSet.trivialFibrations (dgPointsMap s) :=
    pathReplacement.trivialFibrations_dgPointsMap_snd g
  obtain ⟨p, hp⟩ := (exists_isStronglyInitial_pullback_iff
      (leftFibrations_fullSubcomplex_ι R hR) hz (dgPointsMap π)).2
    (isAffineMorphism_iff_forall_underObjects.1
      (isAffineMorphism_pathReplacement_proj g hT hdiag hU) _)
  have e : (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) R).preimage (dgPointsMap π) =
      InfinityCat.fullSubcomplex (dgPoints (pathReplacement g) : SSet.{u + 1})
        {v | (dgPointsMap π).app _ v ∈ R} :=
    (preimage_fullSubcomplex_eq (dgPointsMap π) (𝟙 _) (P := R) (Q := {v | (dgPointsMap π).app _ v ∈ R})
      fun _ => Iff.rfl).trans (Subfunctor.ext rfl)
  have hsub : ∃ a : (InfinityCat.fullSubcomplex (dgPoints (pathReplacement g) : SSet.{u + 1})
      {v | (dgPointsMap π).app _ v ∈ R} : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial a := by
    have key : ∀ (B : (dgPoints (pathReplacement g) : SSet.{u + 1}).Subcomplex),
        (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) R).preimage (dgPointsMap π) = B →
          ∃ a : (B : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial a := by
      rintro _ rfl
      exact (exists_isStronglyInitial_iff_of_iso
        (LeftLocalization.isPullback_fromPreimage (dgPointsMap π) _).flip.isoPullback).2 ⟨p, hp⟩
    exact key _ e
  obtain ⟨⟨a, ha⟩, hai⟩ := hsub
  have hfs : (Truncated.mapHomotopyCategory
      ((SSet.truncation 2).map (dgPointsMap s))).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_of_trivialFibration _ fun _ =>
      hs _ (MorphismProperty.monomorphisms.infer_property _))
  have hπs : ∀ v, ((dgPointsMap g).app _ ((dgPointsMap s).app _ v) ∈ R ↔
      v ∈ {v | (dgPointsMap π).app _ v ∈ R}) := fun v => by
    have hsi : (dgPointsMap s).app _ ((dgPointsMap i).app _ ((dgPointsMap s).app _ v)) =
        (dgPointsMap s).app _ v := by
      rw [← NatTrans.comp_app_apply (dgPointsMap i), pathReplacement.dgPointsMap_incl_snd]
      rfl
    have hπi : (dgPointsMap π).app _ ((dgPointsMap i).app _ ((dgPointsMap s).app _ v)) =
        (dgPointsMap g).app _ ((dgPointsMap s).app _ v) := by
      rw [← NatTrans.comp_app_apply (dgPointsMap i), ← dgPointsMap_comp, pathReplacement.incl_proj]
    let fs := Truncated.mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap s))
    let a₁ : Truncated.HomotopyCategory
        ((SSet.truncation 2).obj (dgPoints (pathReplacement g) : SSet.{u + 1})) :=
      Truncated.HomotopyCategory.mk v
    let a₂ : Truncated.HomotopyCategory
        ((SSet.truncation 2).obj (dgPoints (pathReplacement g) : SSet.{u + 1})) :=
      Truncated.HomotopyCategory.mk ((dgPointsMap i).app _ ((dgPointsMap s).app _ v))
    have hfs₂ : fs.obj a₂ = fs.obj a₁ :=
      congrArg (Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj (dgPoints U : SSet.{u + 1}))) hsi
    obtain ⟨e₁, -⟩ := TwoCells.exists_homMk_eq
      (fs.preimage (X := a₁) (Y := a₂) (eqToHom hfs₂.symm))
    obtain ⟨e₂, -⟩ := TwoCells.exists_homMk_eq
      (fs.preimage (X := a₂) (Y := a₁) (eqToHom hfs₂))
    exact ⟨fun h => hR _ _ ((e₂ : Edge _ _).map (dgPointsMap π)) (hπi.symm ▸ h),
      fun h => hπi ▸ hR _ _ ((e₁ : Edge _ _).map (dgPointsMap π)) h⟩
  exact ⟨_, (InfinityCat.LeftLocalization.isStronglyInitial_preimage_iff hs
    (Q := {v | (dgPointsMap g).app _ v ∈ R}) hπs
    ((vertex_mem_fullSubcomplex_iff _).1 ha)).2 hai⟩

section Intersections

variable {X Y : Prestack k} (f : X ⟶ Y) {κ : Type*} (P : κ → Set (X.points _⦋0⦌))
  (R : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌))

/-- The dg points in the members of `s` of a family of opens over a set of dg points of the
target. -/
def coverSet (s : Finset κ) : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) :=
  {v | (∀ i ∈ s, v.1.1 ∈ P i) ∧ (dgPointsMap f).app _ v ∈ R}

variable {f P R} (hP : ∀ i a b, Edge a b → a ∈ P i → b ∈ P i)
  (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)

omit [CharZero k] in
include hP hR in
/-- The sets of a family of opens over a set are upward closed. -/
theorem mem_coverSet_of_edge (s : Finset κ) (a b : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
    (e : Edge a b) (ha : a ∈ coverSet f P R s) : b ∈ coverSet f P R s :=
  ⟨fun i hi => hP i _ _ (e.map ((dgPoints X).ι ≫ fst _ _)) (ha.1 i hi),
    hR _ _ (e.map (dgPointsMap f)) ha.2⟩

include hP hR hT in
/-- **Intersections of affine opens with the preimage of an affine set have initial points.** -/
theorem exists_initial_intersections (hX : HasAffineDiagonal X.proj)
    (hY : HasAffineDiagonal Y.proj) (haff : ∀ i, IsAffineSubprestack (P i))
    {z : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) R : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) (s : Finset κ) (hs : s.Nonempty) :
    ∃ d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) (coverSet f P R s) :
      SSet.{u + 1}) _⦋0⦌, IsStronglyInitial d := by
  classical
  have := quasicategory_dgPoints X
  have hone : ∀ i, ∃ c : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1})
      (coverSet f P R {i}) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c := fun i => by
    let j := subprestackMap X (hP i)
    obtain ⟨⟨x, hx⟩, hxi⟩ := exists_initial_preimage (j ≫ f) hT hY (haff i) hR hz
    have hcov : ∀ v, v ∈ {v | (dgPointsMap (j ≫ f)).app _ v ∈ R} ↔
        v ∈ {v | (dgPointsMap j).app _ v ∈ coverSet f P R {i}} := fun v => by
      show (dgPointsMap (j ≫ f)).app _ v ∈ R ↔ _
      rw [dgPointsMap_comp, NatTrans.comp_app_apply]
      exact ⟨fun h => ⟨fun l hl => Finset.mem_singleton.1 hl ▸
        dgPointsMap_subprestackMap_mem (hP i) v, h⟩, fun h => h.2⟩
    have hx' := (hcov x).1 ((vertex_mem_fullSubcomplex_iff _).1 hx)
    refine ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 hx'⟩,
      (isStronglyInitial_subprestack_iff (hP i)
        (fun v hv => hv.1 i (Finset.mem_singleton_self i))
        (h := (vertex_mem_fullSubcomplex_iff _).2 hx')).2 ?_⟩
    have key : ∀ (S : Set ((dgPoints (subprestack X (hP i)) : SSet.{u + 1}) _⦋0⦌))
        (hS : {v | (dgPointsMap (j ≫ f)).app _ v ∈ R} = S)
        (h : x ∈ (InfinityCat.fullSubcomplex _ S).obj (op ⦋0⦌)),
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ S : SSet.{u + 1})) ⟨x, h⟩ := by
      rintro _ rfl h
      exact hxi
    exact key _ (Set.ext hcov) _
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact hone i
  | cons i t hi ht ih =>
    obtain ⟨d, hd⟩ := ih
    have e : coverSet f P R t ∩ coverSet f P R {i} = coverSet f P R (Finset.cons i t hi) :=
      Set.ext fun v => ⟨fun h => ⟨fun l hl => (Finset.mem_cons.1 hl).elim
          (fun h' => h' ▸ h.2.1 i (Finset.mem_singleton_self i)) (h.1.1 l), h.1.2⟩,
        fun h => ⟨⟨fun l hl => h.1 l (Finset.mem_cons_of_mem hl), h.2⟩,
          fun l hl => Finset.mem_singleton.1 hl ▸ h.1 i (Finset.mem_cons_self i t), h.2⟩⟩
    obtain ⟨c, hc⟩ := hone i
    rw [← e]
    exact exists_isStronglyInitial_inter (isAffineMorphism_forget_dgPoints hT hX)
      (mem_coverSet_of_edge hP hR t) hd (mem_coverSet_of_edge hP hR {i}) hc

end Intersections

end DerivedGeometry.Prestack

end
