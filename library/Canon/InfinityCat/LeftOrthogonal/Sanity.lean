import Canon.InfinityCat.LeftOrthogonal
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Models.ChaoticNerve.Zero
import Canon.Models.NerveCofiberAb
import Canon.Models.NerveSquare
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-!
# Tests of connective parts, hearts and simple objects

The connective part that a class `Q` determines is the left orthogonal, in the sense of Mathlib, of
the objects of degree at most `-1`, and every left orthogonal in a stable category arises so.  For a
t-structure both the connective part and the heart are the given ones.  In the derived
infinity-category of a Grothendieck abelian category these are the complexes without homology in
negative degrees and those with homology in degree zero only; the latter are the abelian category
itself, with its simple objects.
-/

noncomputable section

namespace InfinityCat.LeftOrthogonalSanity

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  NerveSquare NerveCofiberAb DerivedHo FurtherTheory.DerivedInfinityCategory

universe w v u

variable {C : SSet.{u}} {x y : C _⦋0⦌} {N P Q S : Set (C _⦋0⦌)}

/-! ### The connective part -/

/-- Everything is orthogonal to no objects. -/
theorem leftOrthogonal_empty : leftOrthogonal C ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hy => hy.elim

/-- A larger class has a smaller orthogonal. -/
theorem leftOrthogonal_antitone {Q' : Set (C _⦋0⦌)} (h : Q ⊆ Q') :
    leftOrthogonal C Q' ⊆ leftOrthogonal C Q :=
  fun _ hx _ hy => hx _ (h hy)

/-- It is the left orthogonal of Mathlib of the objects of degree at most `-1`, the shifts `y[-1]`
of the objects of `Q`: every map from `x` to one of them is zero. -/
theorem mem_leftOrthogonal_iff [Quasicategory C] [HasZeroMorphisms (hoFunctor.obj C)] :
    x ∈ leftOrthogonal C Q ↔ ObjectProperty.leftOrthogonal
      (fun z : hoFunctor.obj C => z.as.as ∈ coconnectiveUpTo C Q (-1)) (hoObj x) := by
  constructor
  · rintro hx z f ⟨y, hy, v, hv, ⟨i⟩⟩
    obtain ⟨w, hw, ⟨j⟩⟩ := isSuspension_of_iso_target hv i
    have := hx y hy w hw
    exact ((Iso.refl (hoObj x)).homCongr j).subsingleton.elim f 0
  · exact fun h y hy y' hy' => ⟨fun f g => (h f ⟨y, hy, y, hy', ⟨Iso.refl _⟩⟩).trans
      (h g ⟨y, hy, y, hy', ⟨Iso.refl _⟩⟩).symm⟩

/-- In a stable category the left orthogonal of a class `N` in the sense of Mathlib is the
connective part determined by the suspensions of the objects of `N`. -/
theorem mem_leftOrthogonal_suspensions_iff (hC : IsStableCategory C)
    [HasZeroMorphisms (hoFunctor.obj C)] :
    x ∈ leftOrthogonal C {z | ∃ y ∈ N, IsSuspension C y z} ↔
      ObjectProperty.leftOrthogonal (fun z : hoFunctor.obj C => z.as.as ∈ N) (hoObj x) := by
  constructor
  · intro hx z f hz
    obtain ⟨v, hv⟩ := exists_isSuspension hC z.as.as
    exact (hx v ⟨_, hz, hv⟩ _ hv).elim f 0
  · rintro h z ⟨y, hy, hz⟩ y' hy'
    obtain ⟨i⟩ := (nonempty_iso_iff_of_isSuspension hC hz hy').2 ⟨Iso.refl _⟩
    have : Subsingleton (hoObj x ⟶ hoObj y) := ⟨fun f g => (h f hy).trans (h g hy).symm⟩
    exact ((Iso.refl _).homCongr i).symm.subsingleton

/-- **Either half of a t-structure determines the other**: its coconnective part determines its
connective part. -/
theorem leftOrthogonal_eq (h : IsTStructure C P Q) : leftOrthogonal C Q = P := by
  have h₀ : connectiveFrom C P 0 = P := Set.ext fun x =>
    ⟨fun ⟨_, hy, ⟨e⟩⟩ => h.connective_of_iso ⟨e⟩ hy, fun hx => ⟨x, hx, ⟨Iso.refl _⟩⟩⟩
  ext x
  rw [← h₀, ← neg_add_cancel (1 : ℤ), FurtherTheory.mem_connectiveFrom_iff h]
  refine ⟨fun hx y ⟨q, hq, z, hz, ⟨e⟩⟩ => hx z (h.coconnective_of_iso ⟨e.symm⟩ hq) y hz,
    fun hx y hy y' h => hx y' ⟨y, hy, y, h, ⟨Iso.refl _⟩⟩⟩

/-- In all degrees: the objects of degree at most `n` determine those of degree at least `n`. -/
theorem leftOrthogonal_coconnectiveUpTo (h : IsTStructure C P Q) (n : ℤ) :
    leftOrthogonal C (coconnectiveUpTo C Q n) = connectiveFrom C P n :=
  leftOrthogonal_eq (FurtherTheory.isTStructure_degree h n)

/-- In a chaotic nerve, a model of the zero stable category, all objects are orthogonal to all
objects. -/
theorem leftOrthogonal_chaotic (S : Type) :
    leftOrthogonal (SSet.ChaoticNerve.chaotic S) Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ _ _ => ⟨fun _ _ => (hoNerveTo (Codiscrete S)).map_injective
    (Subsingleton.elim (α := Unit) _ _)⟩

/-- In abelian groups the zero group is a suspension of `ℤ`. -/
theorem isSuspension_int_zero :
    IsSuspension (nerve AbCat) (nerveEquiv.symm intObj) (nerveEquiv.symm NerveSquare.zeroObj) := by
  refine ⟨square _ _ _ _ toZero_comm, (mem_suspensionDiagrams_iff _).2 ?_, ?_, ?_⟩
  · rw [square, homOfVertex_diagramVertex_eq, isPushoutSquare_squareMap_iff,
      (squareMap_app_unitSquareVertex toZero_comm).2.1,
      (squareMap_app_unitSquareVertex toZero_comm).2.2.1, isZeroVertex_nerve_iff_isZero]
    refine ⟨⟨isZero_zeroObj, ?_⟩, isZero_zeroObj⟩
    rw [isZero_zeroObj.eq_of_tgt intToZero (isZero_zeroObj.from_ intObj)]
    exact IsPushout.of_isZero isZero_zeroObj intObj
  all_goals rw [squareCorner, square, homOfVertex_diagramVertex_eq]
  · exact (squareMap_app_unitSquareVertex toZero_comm).1
  · exact (squareMap_app_unitSquareVertex toZero_comm).2.2.2

/-- In abelian groups `ℤ` is not left orthogonal to the shifts of the zero group, though its only
map to that group is zero: `ℤ` is a loop of zero. -/
theorem int_notMem_leftOrthogonal :
    nerveEquiv.symm intObj ∉
      leftOrthogonal (nerve AbCat) {nerveEquiv.symm NerveSquare.zeroObj} := by
  intro h
  have := h _ rfl _ isSuspension_int_zero
  have : Subsingleton (intObj ⟶ intObj) :=
    ((Functor.FullyFaithful.ofFullyFaithful (hoNerveTo AbCat)).homEquiv
      (X := hoObj (nerveEquiv.symm intObj)) (Y := hoObj (nerveEquiv.symm intObj))).symm.subsingleton
  exact not_isZero_Z1 ((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _))

section Stable

variable (hC : IsStableCategory C) (hQ : ∀ y ∈ Q, ∀ w, IsSuspension C w y → w ∈ Q)

include hC hQ

/-- In a stable infinity-category, for a class closed under loops, the whole mapping space from a
connective object to a loop is contractible, not only its set of components. -/
theorem mapSpace_contractible {x y y' : C _⦋0⦌} (hx : x ∈ leftOrthogonal C Q) (hy : y ∈ Q)
    (h : IsSuspension C y' y) (n : ℕ) (β : (∂Δ[n] : SSet.{u}) ⟶ C.mapSpace x y') :
    ∃ σ : Δ[n] ⟶ C.mapSpace x y', ∂Δ[n].ι ≫ σ = β := by
  have := hC.quasicategory
  obtain ⟨F, h₀, h₁, hF⟩ := arrowsFill_of_orthogonal (N := {w | ∃ y ∈ Q, IsSuspension C w y}) hC
    (fun w ⟨y, hy, hw⟩ v hv => ⟨w, hQ y hy w hw, hv⟩) (exists_isSuspension_to hC)
    (fun w ⟨y, hy, hw⟩ => hx y hy w hw) ⟨y, hy, h⟩ n (MapSpace.family β) (MapSpace.ι₀_family β)
    (MapSpace.ι₁_family β)
  obtain ⟨σ, rfl⟩ := MapSpace.exists_family_eq F h₀ h₁
  exact ⟨σ, RepresentableExamples.eq_of_family_eq ((MapSpace.family_comp _ _).trans hF)⟩

/-- It is closed under small colimits. -/
theorem isClosedUnderSmallColimits_leftOrthogonal :
    IsClosedUnderSmallColimits.{w} C (leftOrthogonal C Q) := by
  have := InfinityCat.isClosedUnderSmallColimits_leftOrthogonal.{w}
    (N := {w | ∃ y ∈ Q, IsSuspension C w y}) hC
    (fun w ⟨y, hy, hw⟩ v hv => ⟨w, hQ y hy w hw, hv⟩) (exists_isSuspension_to hC)
  convert this using 1
  ext x
  exact ⟨fun h w ⟨y, hy, hw⟩ => h y hy w hw, fun h y hy w hw => h w ⟨y, hy, hw⟩⟩

end Stable

/-! ### Hearts -/

/-- The heart that the coconnective part of a t-structure determines is its heart. -/
theorem coconnectiveHeart_eq (h : IsTStructure C P Q) : coconnectiveHeart C Q = P ∩ Q := by
  rw [coconnectiveHeart, leftOrthogonal_eq h]

/-- The heart of the zero stable category is everything. -/
theorem coconnectiveHeart_chaotic (S : Type) :
    coconnectiveHeart (SSet.ChaoticNerve.chaotic S) Set.univ = Set.univ := by
  rw [coconnectiveHeart, leftOrthogonal_chaotic, Set.inter_self]

/-- Nothing is in the heart of an empty coconnective part. -/
theorem coconnectiveHeart_empty : coconnectiveHeart C ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => hx.2

/-- In abelian groups `ℤ` is not in the heart of the class of `ℤ` and zero, being a loop of
zero. -/
theorem int_notMem_coconnectiveHeart :
    nerveEquiv.symm intObj ∉ coconnectiveHeart (nerve AbCat)
      {nerveEquiv.symm intObj, nerveEquiv.symm NerveSquare.zeroObj} :=
  fun h => int_notMem_leftOrthogonal fun z hz =>
    h.1 z (Or.inr (Set.mem_singleton_iff.1 hz))

section Homotopy

open Pretriangulated InfinityFoundations

variable [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
  [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]

/-- A connective part is closed under extensions. -/
theorem mem_leftOrthogonal_of_triangle [Quasicategory C] {T : Triangle (hoFunctor.obj C)}
    (hT : T ∈ distTriang (hoFunctor.obj C)) (h₁ : T.obj₁.as.as ∈ leftOrthogonal C Q)
    (h₃ : T.obj₃.as.as ∈ leftOrthogonal C Q) : T.obj₂.as.as ∈ leftOrthogonal C Q :=
  mem_leftOrthogonal_iff.2 (ObjectProperty.ext_of_isTriangulatedClosed₂ _ T hT
    (mem_leftOrthogonal_iff.1 h₁) (mem_leftOrthogonal_iff.1 h₃))

/-- For a t-structure on the homotopy category this is the heart of Mathlib. -/
theorem mem_coconnectiveHeart_iff
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)
    (t : Triangulated.TStructure (hoFunctor.obj C)) :
    x ∈ coconnectiveHeart C {y | t.ge 0 (hoObj y)} ↔ t.heart (hoObj x) := by
  have := hC.quasicategory
  refine and_congr_left fun _ => ?_
  rw [mem_leftOrthogonal_iff, coconnectiveUpTo_neg_ge_eq φ hC t 1, t.le_iff_isLE,
    t.isLE_iff_orthogonal 0 1 (by omega)]
  exact forall₂_congr fun z f => ⟨fun h hz => h hz.ge, fun h hz => h ⟨hz⟩⟩

end Homotopy

/-! ### The derived infinity-category -/

section Derived

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- In the derived infinity-category of a Grothendieck abelian category the complexes without
homology above degree `n` determine those without homology below degree `n`. -/
theorem leftOrthogonal_derivedLE (n : ℤ) :
    leftOrthogonal (derivedInfinityCategory A) (derivedLE A n) = derivedGE A n := by
  have hC := isStableCategory_derivedInfinityCategory A
  have hA := hasConeCofibres_derived A
  convert leftOrthogonal_coconnectiveUpTo (isTStructure_derived.{w} A hC hA) n using 2 <;> ext x
  · rw [mem_derivedLE_iff x n (-n) rfl, ← RightCompleteness.mem_coconnectiveUpTo_iff hA hC, neg_neg]
  · rw [mem_derivedGE_iff x n (-n) rfl, ← RightCompleteness.mem_connectiveFrom_iff hA hC, neg_neg]

/-- The heart consists of the complexes with homology in degree zero only. -/
theorem mem_coconnectiveHeart_derivedLE_iff (x : (derivedInfinityCategory A) _⦋0⦌) :
    x ∈ coconnectiveHeart (derivedInfinityCategory A) (derivedLE A 0) ↔
      ∀ i ≠ 0, IsZero ((derivedUnderlying A x).homology i) := by
  rw [coconnectiveHeart, leftOrthogonal_derivedLE.{w}]
  exact ⟨fun h i hi => hi.lt_or_gt.elim (h.1 i) (h.2 i), fun h => ⟨fun i hi => h i hi.ne,
    fun i hi => h i hi.ne'⟩⟩

/-- The heart is the abelian category itself: this lies fully in the homotopy category, as the
objects of the heart, and the homology in degree zero gives it back. -/
theorem exists_fullyFaithful_coconnectiveHeart :
    ∃ G : A ⥤ hoFunctor.obj (derivedInfinityCategory A), G.Full ∧ G.Faithful ∧
      (∀ x : (derivedInfinityCategory A) _⦋0⦌,
        x ∈ coconnectiveHeart (derivedInfinityCategory A) (derivedLE A 0) ↔
          G.essImage (hoObj x)) ∧
      ∀ (X : A) (x : (derivedInfinityCategory A) _⦋0⦌), Nonempty (G.obj X ≅ hoObj x) →
        Nonempty (X ≅ (derivedUnderlying A x).homology 0) := by
  let := HasDerivedCategory.standard A
  have := isEquivalence_toDerived.{_, w} (A := A)
  let F := toDerived A
  let S := DerivedCategory.singleFunctor A 0
  let G : A ⥤ ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory := S ⋙ F.inv
  have h₁ : G.Full := inferInstance
  have h₂ : G.Faithful := inferInstance
  let t := DerivedCategory.TStructure.t (C := A)
  have key {X : A} {x : (derivedInfinityCategory A) _⦋0⦌} (i : G.obj X ≅ hoObj x) :
      S.obj X ≅ DerivedCategory.Q.obj (complexOf x) :=
    (F.asEquivalence.counitIso.app _).symm ≪≫ F.mapIso i ≪≫ toDerivedObjIso x
  refine ⟨G, h₁, h₂, fun x => ?_, fun X x ⟨i⟩ =>
    ⟨((DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app X).symm ≪≫
      (DerivedCategory.homologyFunctor A 0).mapIso (key i) ≪≫
      (DerivedCategory.homologyFunctorFactors A 0).app _ ≪≫ homologyReindexIso _ 0 0 neg_zero⟩⟩
  rw [coconnectiveHeart, leftOrthogonal_derivedLE.{w}, Set.mem_inter_iff,
    mem_derivedGE_iff x 0 0 neg_zero, mem_derivedLE_iff x 0 0 neg_zero]
  constructor
  · rintro ⟨h, h'⟩
    have := t.isLE_of_iso (toDerivedObjIso x).symm 0
    have := t.isGE_of_iso (toDerivedObjIso x).symm 0
    obtain ⟨Y, ⟨i⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (F.obj (hoObj x)) 0
    exact ⟨Y, ⟨F.inv.mapIso i.symm ≪≫ (F.asEquivalence.unitIso.app _).symm⟩⟩
  · rintro ⟨Y, ⟨i⟩⟩
    exact ⟨(DerivedCategory.isLE_Q_obj_iff _ 0).1 (t.isLE_of_iso (key i) 0),
      (DerivedCategory.isGE_Q_obj_iff _ 0).1 (t.isGE_of_iso (key i) 0)⟩

end Derived

/-! ### Simple objects -/

/-- A simple object is not zero. -/
theorem not_isZeroVertex_of_isSimpleIn (h : IsSimpleIn C Q x) : ¬ IsZeroVertex C x :=
  (h.2 x h.1 (𝟙 _) fun _ _ f g e => by simpa using e).1 inferInstance

/-- No object of the zero stable category is simple. -/
theorem not_isSimpleIn_chaotic {S : Type} (x : (SSet.ChaoticNerve.chaotic S) _⦋0⦌) :
    ¬ IsSimpleIn (SSet.ChaoticNerve.chaotic S) Set.univ x := fun h =>
  not_isZeroVertex_of_isSimpleIn h
    (SSet.ChaoticNerve.h_zero _ (SSet.ChaoticNerve.isChaotic_chaotic S) _)

/-- A simple object of a class lies in it. -/
theorem not_isSimpleIn_empty : ¬ IsSimpleIn C ∅ x :=
  fun h => h.1

/-- A full subcategory sees its own monomorphisms. -/
theorem injective_comp_iff_mono {D E : Type*} [Category D] [Category E] (G : D ⥤ E) [G.Full]
    [G.Faithful] {m a : D} {v x : E} (j : G.obj m ≅ v) (i : G.obj a ≅ x) (f : m ⟶ a) :
    (∀ w, G.essImage w → Function.Injective fun l : w ⟶ v => l ≫ j.inv ≫ G.map f ≫ i.hom) ↔
      Mono f := by
  refine ⟨fun h => ⟨fun {b} l l' e => G.map_injective ((cancel_mono j.hom).1 ?_)⟩, ?_⟩
  · refine h _ (G.obj_mem_essImage b) ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp_assoc, e]
  · rintro hf w ⟨b, ⟨k⟩⟩ l l' e
    obtain ⟨p, hp⟩ := G.map_surjective (k.hom ≫ l ≫ j.inv)
    obtain ⟨p', hp'⟩ := G.map_surjective (k.hom ≫ l' ≫ j.inv)
    have : p = p' := (cancel_mono f).1 (G.map_injective (by
      rw [G.map_comp, G.map_comp, hp, hp', ← cancel_mono i.hom]
      simpa using e))
    rw [this, hp', cancel_epi, cancel_mono] at hp
    exact hp.symm

/-- If a category with zero morphisms lies fully in the homotopy category and `S` consists of its
objects, then the simple objects in `S` are the simple objects of that category. -/
theorem isSimpleIn_iff_simple {D : Type*} [Category D] [HasZeroMorphisms D]
    {G : D ⥤ hoFunctor.obj C} [G.Full] [G.Faithful]
    (hS : ∀ v : C _⦋0⦌, v ∈ S ↔ G.essImage (hoObj v))
    (hz : ∀ (v : C _⦋0⦌) (m : D), Nonempty (G.obj m ≅ hoObj v) → (IsZeroVertex C v ↔ IsZero m))
    {a : D} (i : G.obj a ≅ hoObj x) : IsSimpleIn C S x ↔ Simple a := by
  have mono {v : C _⦋0⦌} {m : D} (j : G.obj m ≅ hoObj v) (f : m ⟶ a) :
      (∀ w ∈ S, Function.Injective fun l : hoObj w ⟶ hoObj v => l ≫ j.inv ≫ G.map f ≫ i.hom) ↔
        Mono f :=
    ((injective_comp_iff_mono G j i f).symm.trans ⟨fun h w hw => h _ ((hS w).1 hw),
      fun h w hw => h w.as.as ((hS _).2 hw)⟩).symm
  have zero {v : C _⦋0⦌} {m : D} (j : G.obj m ≅ hoObj v) (f : m ⟶ a) [Mono f] :
      f ≠ 0 ↔ ¬ IsZeroVertex C v := by
    rw [hz v m ⟨j⟩, IsZero.iff_id_eq_zero, ne_eq]
    exact not_congr ⟨fun h => (cancel_mono f).1 (by simp [h]),
      fun h => by rw [← Category.id_comp f, h, zero_comp]⟩
  have iso {v : C _⦋0⦌} {m : D} (j : G.obj m ≅ hoObj v) (f : m ⟶ a) :
      IsIso (j.inv ≫ G.map f ≫ i.hom) ↔ IsIso f := by
    rw [isIso_comp_left_iff, isIso_comp_right_iff, isIso_iff_of_reflects_iso]
  constructor
  · refine fun h => ⟨fun {m} f hf => ?_⟩
    let v : C _⦋0⦌ := (G.obj m).as.as
    let j : G.obj m ≅ hoObj v := Iso.refl _
    rw [zero j f, ← iso j f]
    exact h.2 v ((hS v).2 ⟨m, ⟨j⟩⟩) _ ((mono j f).2 hf)
  · refine fun h => ⟨(hS x).2 ⟨a, ⟨i⟩⟩, fun v hv g hg => ?_⟩
    obtain ⟨m, ⟨j⟩⟩ := (hS v).1 hv
    obtain ⟨f, hf⟩ := G.map_surjective (j.hom ≫ g ≫ i.inv)
    obtain rfl : j.inv ≫ G.map f ≫ i.hom = g := by simp [hf]
    have := (mono j f).1 hg
    rw [← zero j f, iso j f]
    exact Simple.mono_isIso_iff_nonzero f

/-- In the nerve of a category with zero morphisms the simple objects among all objects are the
simple objects of the category. -/
theorem isSimpleIn_nerve_iff {D : Type u} [SmallCategory D] [HasZeroMorphisms D] (a : D) :
    IsSimpleIn (nerve D) Set.univ (nerveEquiv.symm a) ↔ Simple a :=
  let E := (hoNerveTo D).asEquivalence
  isSimpleIn_iff_simple (G := E.inverse)
    (fun _ => iff_of_true trivial (Functor.EssSurj.mem_essImage _ _))
    (fun v m ⟨j⟩ => by
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
      exact (isZeroVertex_nerve_iff_isZero b).trans
        ((E.counitIso.app m).symm ≪≫ E.functor.mapIso j).isZero_iff.symm)
    (E.unitIso.symm.app (hoObj (nerveEquiv.symm a)))

/-- An object of the heart of the derived infinity-category is simple there exactly when its
homology in degree zero is a simple object of the abelian category. -/
theorem isSimpleIn_coconnectiveHeart_iff (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] {x : (derivedInfinityCategory A) _⦋0⦌}
    (hx : x ∈ coconnectiveHeart (derivedInfinityCategory A) (derivedLE A 0)) :
    IsSimpleIn (derivedInfinityCategory A)
      (coconnectiveHeart (derivedInfinityCategory A) (derivedLE A 0)) x ↔
        Simple ((derivedUnderlying A x).homology 0) := by
  obtain ⟨G, _, _, h, h'⟩ := exists_fullyFaithful_coconnectiveHeart.{w} A
  obtain ⟨X, ⟨i⟩⟩ := (h x).1 hx
  obtain ⟨e⟩ := h' X x ⟨i⟩
  rw [← Simple.iff_of_iso e]
  have hC := isStableCategory_derivedInfinityCategory A
  have := hC.quasicategory
  refine isSimpleIn_iff_simple h (fun v m ⟨j⟩ => ⟨fun hv => ?_, fun hm => ?_⟩) i
  · exact ((isZero_hoObj hv).of_iso j).of_full_of_faithful_of_isZero G _
  · obtain ⟨z, hz⟩ := hC.exists_zero
    have hz' := isZero_hoObj hz
    have : Subsingleton (m ⟶ m) := ⟨hm.eq_of_src⟩
    have := ((j.symm.homCongr j.symm).trans
      (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.symm).subsingleton
    exact isZeroVertex_of_iso ⟨hz'.to_ _, hz'.from_ _, hz'.eq_of_src _ _, Subsingleton.elim _ _⟩ hz

/-- The group of two elements is simple among the abelian groups. -/
theorem isSimpleIn_two :
    IsSimpleIn (nerve AbCat) Set.univ
      (nerveEquiv.symm (toAb.obj (ModuleCat.of ℤ (ZMod 2)))) := by
  have htwo : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleModule ℤ (ZMod 2) := by
    rw [isSimpleModule_iff]
    refine { eq_bot_or_eq_top := fun N => ?_ }
    by_cases h : (1 : ZMod 2) ∈ N
    · exact Or.inr (eq_top_iff.2 fun x _ =>
        (htwo x).elim (fun e => e ▸ N.zero_mem) (fun e => e ▸ h))
    · exact Or.inl (eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2
        ((htwo x).resolve_right fun e => h (e ▸ hx)))
  have : Simple (ModuleCat.of ℤ (ZMod 2)) := simple_iff_isSimpleModule.2 this
  exact (isSimpleIn_nerve_iff _).2 ((simple_obj_iff toAb _).2 this)

/-- The group of integers is not. -/
theorem not_isSimpleIn_int :
    ¬ IsSimpleIn (nerve AbCat) Set.univ (nerveEquiv.symm intObj) := fun h => by
  have : IsSimpleModule ℤ ℤ :=
    simple_iff_isSimpleModule.1 ((simple_obj_iff toAb _).1 ((isSimpleIn_nerve_iff _).1 h))
  have h2 := Int.isUnit_iff.1 ((isSimpleModule_self_iff_isUnit.1 this).2 2 two_ne_zero)
  omega

end InfinityCat.LeftOrthogonalSanity

end
