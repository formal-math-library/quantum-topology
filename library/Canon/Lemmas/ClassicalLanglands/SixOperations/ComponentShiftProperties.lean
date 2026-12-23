import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplit

/-!
# Properties of the componentwise shift

On an open contained in one of the parts the componentwise shift is the plain shift by the number
of that part. Hence componentwise shifts add up, a constant one is the shift, and boundedness and
local conditions on cohomology are preserved. The componentwise shift commutes with restriction to
an open.

## Main definitions

* `ClassicalLanglands.componentShiftRestrictIso`: on an open inside one part it is the shift.
* `ClassicalLanglands.componentShiftAddIso`: componentwise shifts add up.
* `ClassicalLanglands.componentShiftConstIso`: a constant componentwise shift is the shift.

## Main results

* `ClassicalLanglands.bounded_componentShift`: boundedness is preserved.
* `ClassicalLanglands.homologyIn_componentShift`: local conditions on cohomology are preserved.
-/

universe w w' u t

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Extend

variable {D V : Opens X}

/-- On an open inside `V` the extension from `V` changes nothing. -/
theorem isIso_restrictModules_extendFromOpenUnit (h : D ≤ V) :
    IsIso (Functor.whiskerRight (extendFromOpenUnit V R) (restrictModules D R)) := by
  suffices hM : ∀ M, IsIso ((restrictModules D R).map ((extendFromOpenUnit V R).app M)) from
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hM
  intro M
  let f := (restrictModules D R).map ((extendFromOpenUnit V R).app M)
  have (W : (Opens ((Opens.toTopCat X).obj D))ᵒᵖ) : IsIso (f.val.app W) := by
    have hW : (openImage D).obj W.unop ≤ V ⊓ (openImage D).obj W.unop :=
      le_inf (fun x hx => h (by obtain ⟨y, -, rfl⟩ := hx; exact y.2)) le_rfl
    have : IsIso (homOfLE (inf_le_right : V ⊓ (openImage D).obj W.unop ≤ _)) :=
      ⟨homOfLE hW, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso
      (M.val.presheaf.map (homOfLE (inf_le_right : V ⊓ (openImage D).obj W.unop ≤ _)).op)
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
      fun {_ _} i => f.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]

/-- The extension from a closed open `V`, restricted to an open inside `V`. -/
def restrictShiftedPartIso (hV : IsClosed (V : Set X)) (h : D ≤ V) (n : ℤ) :
    shiftedPart R hV n ⋙ (restrictModules D R).mapDerivedCategory ≅
      (restrictModules D R).mapDerivedCategory ⋙ shiftFunctor _ n :=
  haveI := preservesHomology_extendFromOpen R hV
  haveI : PreservesFiniteLimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteLimits_of_preservesHomology
  haveI : PreservesFiniteColimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteColimits_of_preservesHomology
  haveI := isIso_restrictModules_extendFromOpenUnit (R := R) h
  haveI : PreservesFiniteLimits (extendFromOpen V R ⋙ restrictModules D R) :=
    comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits (extendFromOpen V R ⋙ restrictModules D R) :=
    comp_preservesFiniteColimits _ _
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((restrictModules D R).mapDerivedCategory.commShiftIso n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.mapDerivedComp (extendFromOpen V R) (restrictModules D R)).symm ≪≫
        NatIso.mapDerived (F := extendFromOpen V R ⋙ restrictModules D R)
          (G := restrictModules D R)
          ((asIso (Functor.whiskerRight (extendFromOpenUnit V R) (restrictModules D R))).symm ≪≫
            Functor.leftUnitor _)) _

/-- On an open disjoint from a closed open `V` the extension from `V` vanishes. -/
theorem isZero_restrict_shiftedPart (hV : IsClosed (V : Set X)) (h : D ⊓ V = ⊥) (n : ℤ)
    (A : DerivedCategory (SheafOfModules.{u} R)) :
    IsZero ((restrictModules D R).mapDerivedCategory.obj ((shiftedPart R hV n).obj A)) := by
  have := preservesHomology_extendFromOpen R hV
  have : PreservesFiniteLimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteColimits_of_preservesHomology
  refine ((shiftFunctor _ n).map_isZero ?_).of_iso
    (((restrictModules D R).mapDerivedCategory.commShiftIso n).app _)
  let Z := (restrictModules D R).mapDerivedCategory.obj
    ((extendFromOpen V R).mapDerivedCategory.obj A)
  change IsZero Z
  suffices h0 : IsIso (0 : Z ⟶ Z) from (IsZero.iff_id_eq_zero _).2 (by
    have e := @IsIso.hom_inv_id _ _ _ _ (0 : Z ⟶ Z) h0
    rw [zero_comp] at e
    exact e.symm)
  rw [DerivedCategory.isIso_iff]
  intro k
  have hk : IsZero ((DerivedCategory.homologyFunctor _ k).obj Z) := by
    refine IsZero.of_iso ?_ (((restrictModules D R).mapDerivedHomologyIso k).app _ ≪≫
      (restrictModules D R).mapIso (((extendFromOpen V R).mapDerivedHomologyIso k).app A ≪≫
        ((restrictDirectImageIso V R).app _).symm))
    exact isZero_restrictModules_directImageModules (by rwa [inf_comm]) _
  exact ⟨0, hk.eq_of_src _ _, hk.eq_of_src _ _⟩

end Extend

/-- Modules on the empty open vanish, and so do their complexes. -/
theorem isZero_derived_restrictSheafRing_of_eq_bot {D : Opens X} (hD : D = ⊥)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
    (A : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R))) : IsZero A := by
  suffices h0 : IsIso (0 : A ⟶ A) from (IsZero.iff_id_eq_zero _).2 (by
    have e := @IsIso.hom_inv_id _ _ _ _ (0 : A ⟶ A) h0
    rw [zero_comp] at e
    exact e.symm)
  rw [DerivedCategory.isIso_iff]
  intro k
  have hk : IsZero ((DerivedCategory.homologyFunctor _ k).obj A) := by
    rw [IsZero.iff_id_eq_zero]
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
    exact (subsingleton_sections_of_le_bot _ (V := V.unop) fun x _ => (hD.le x.2).elim).elim _ _
  exact ⟨0, hk.eq_of_src _ _, hk.eq_of_src _ _⟩

variable {ι : Type t} {W : ι → Opens X} [CompactSpace X]
  (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

section Restrict

variable {D : Opens X} [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]

/-- The projection of the componentwise shift to the part of a non-empty member. -/
def componentShiftπ (d : ι → ℤ) (i : {i // W i ≠ ⊥}) :
    componentShift R hdisj hcov d ⟶ shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1) where
  app A :=
    haveI := finite_nonempty_of_cover hdisj hcov
    biproduct.π (fun j : {i // W i ≠ ⊥} =>
      (shiftedPart R (isClosed_of_cover hdisj hcov j.1) (d j.1)).obj A) i
  naturality A B f := by
    have := finite_nonempty_of_cover hdisj hcov
    exact biproduct.map_π (fun j : {i // W i ≠ ⊥} =>
      (shiftedPart R (isClosed_of_cover hdisj hcov j.1) (d j.1)).map f) i

lemma isIso_restrict_componentShiftπ (d : ι → ℤ) (i : {i // W i ≠ ⊥}) (h : D ≤ W i.1) :
    IsIso (Functor.whiskerRight (componentShiftπ (R := R) hdisj hcov d i)
      (restrictModules D R).mapDerivedCategory) := by
  suffices ∀ A, IsIso ((restrictModules D R).mapDerivedCategory.map
      ((componentShiftπ (R := R) hdisj hcov d i).app A)) from
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this
  intro A
  have := finite_nonempty_of_cover hdisj hcov
  have := Fintype.ofFinite {i // W i ≠ ⊥}
  let f : {i // W i ≠ ⊥} → DerivedCategory (SheafOfModules.{u} R) := fun j =>
    (shiftedPart R (isClosed_of_cover hdisj hcov j.1) (d j.1)).obj A
  let F := (restrictModules D R).mapDerivedCategory
  refine ⟨F.map (biproduct.ι f i), ?_, ?_⟩
  · refine (F.map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ (F.map_id (⨁ f))
    have htot : ∑ j, biproduct.π f j ≫ biproduct.ι f j = 𝟙 (⨁ f) :=
      IsBilimit.total (biproduct.isBilimit f)
    rw [← htot, Functor.map_sum]
    refine (Finset.sum_eq_single_of_mem (f := fun j => F.map (biproduct.π f j ≫ biproduct.ι f j))
      i (Finset.mem_univ _) fun j _ hj => ?_).symm
    have hne : i.1 ≠ j.1 := fun e => hj (Subtype.ext e.symm)
    change F.map (biproduct.π f j ≫ biproduct.ι f j) = 0
    rw [F.map_comp, (isZero_restrict_shiftedPart (isClosed_of_cover hdisj hcov j.1)
      (le_bot_iff.1 ((inf_le_inf_right _ h).trans (hdisj hne).le)) (d j.1) A).eq_of_tgt
        (F.map (biproduct.π f j)) 0, zero_comp]
  · exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (biproduct.ι_π_self f i)).trans (F.map_id _))

/-- On an open inside one part, the componentwise shift is the shift by the number of that
part. -/
def componentShiftRestrictIso (d : ι → ℤ) (i : ι) (h : D ≤ W i) :
    componentShift R hdisj hcov d ⋙ (restrictModules D R).mapDerivedCategory ≅
      (restrictModules D R).mapDerivedCategory ⋙ shiftFunctor _ (d i) :=
  open Classical in
  if hi : W i = ⊥ then
    NatIso.ofComponents (fun _ =>
      (isZero_derived_restrictSheafRing_of_eq_bot (le_bot_iff.1 (h.trans hi.le)) _).iso
        (isZero_derived_restrictSheafRing_of_eq_bot (le_bot_iff.1 (h.trans hi.le)) _))
      fun _ => (isZero_derived_restrictSheafRing_of_eq_bot
        (le_bot_iff.1 (h.trans hi.le)) _).eq_of_tgt _ _
  else
    haveI := isIso_restrict_componentShiftπ (R := R) hdisj hcov d ⟨i, hi⟩ h
    asIso (Functor.whiskerRight (componentShiftπ (R := R) hdisj hcov d ⟨i, hi⟩)
        (restrictModules D R).mapDerivedCategory) ≪≫
      restrictShiftedPartIso (isClosed_of_cover hdisj hcov i) h (d i)

end Restrict

section Parts

variable [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))]

include hcov in
omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))] in
omit [CompactSpace X] in
lemma iSup_nonempty_parts : ⨆ i : {i // W i ≠ ⊥}, W i.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (trivial : x ∈ (⊤ : Opens X)))
  exact Opens.mem_iSup.2 ⟨⟨i, fun e => (e.le hi).elim⟩, hi⟩

/-- The splitting along the non-empty parts. -/
def nonemptyPartsSplitFamily :
    haveI := finite_nonempty_of_cover hdisj hcov
    SplitFamily (fun i : {i // W i ≠ ⊥} => (restrictModules (W i.1) R).mapDerivedCategory)
      (partExtension (W := fun i : {i // W i ≠ ⊥} => W i.1) (R := R)
        (fun _ _ h => hdisj fun e => h (Subtype.ext e)) (iSup_nonempty_parts hcov)) :=
  haveI := finite_nonempty_of_cover hdisj hcov
  derivedRestrictSplitFamily (W := fun i : {i // W i ≠ ⊥} => W i.1) _ _

/-- Componentwise shifts add up. -/
def componentShiftAddIso (d e : ι → ℤ) :
    componentShift R hdisj hcov d ⋙ componentShift R hdisj hcov e ≅
      componentShift R hdisj hcov (d + e) :=
  haveI := finite_nonempty_of_cover hdisj hcov
  (nonemptyPartsSplitFamily (R := R) hdisj hcov).natIso fun i =>
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (componentShiftRestrictIso hdisj hcov e i.1 le_rfl) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (componentShiftRestrictIso hdisj hcov d i.1 le_rfl) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (shiftFunctorAdd' _ (d i.1) (e i.1) ((d + e) i.1) rfl).symm ≪≫
      (componentShiftRestrictIso hdisj hcov (d + e) i.1 le_rfl).symm

/-- A constant componentwise shift is the shift. -/
def componentShiftConstIso (c : ℤ) :
    componentShift R hdisj hcov (fun _ => c) ≅
      shiftFunctor (DerivedCategory (SheafOfModules.{u} R)) c :=
  haveI := finite_nonempty_of_cover hdisj hcov
  (nonemptyPartsSplitFamily (R := R) hdisj hcov).natIso fun i =>
    componentShiftRestrictIso hdisj hcov (fun _ => c) i.1 le_rfl ≪≫
      ((restrictModules (W i.1) R).mapDerivedCategory.commShiftIso c).symm

/-- The componentwise shift by zero is the identity. -/
def componentShiftZeroIso :
    componentShift R hdisj hcov (fun _ => 0) ≅ 𝟭 (DerivedCategory (SheafOfModules.{u} R)) :=
  componentShiftConstIso hdisj hcov 0 ≪≫ shiftFunctorZero _ ℤ

/-- The componentwise shift only depends on the numbers of the non-empty parts. -/
def componentShiftCongr {d e : ι → ℤ} (h : ∀ i, W i ≠ ⊥ → d i = e i) :
    componentShift R hdisj hcov d ≅ componentShift R hdisj hcov e :=
  haveI := finite_nonempty_of_cover hdisj hcov
  (nonemptyPartsSplitFamily (R := R) hdisj hcov).natIso fun i =>
    componentShiftRestrictIso hdisj hcov d i.1 le_rfl ≪≫
      eqToIso (by rw [h i.1 i.2]) ≪≫ (componentShiftRestrictIso hdisj hcov e i.1 le_rfl).symm

/-- The cohomology of a componentwise shift on a part. -/
def homologyComponentShiftIso (d : ι → ℤ) (i : ι) (n : ℤ)
    (A : DerivedCategory (SheafOfModules.{u} R)) :
    (restrictModules (W i) R).obj ((DerivedCategory.homologyFunctor _ n).obj
        ((componentShift R hdisj hcov d).obj A)) ≅
      (restrictModules (W i) R).obj ((DerivedCategory.homologyFunctor _ (d i + n)).obj A) :=
  (((restrictModules (W i) R).mapDerivedHomologyIso n).app _).symm ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso
      ((componentShiftRestrictIso hdisj hcov d i le_rfl).app A) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (d i) n (d i + n) rfl).app _ ≪≫
    ((restrictModules (W i) R).mapDerivedHomologyIso (d i + n)).app A

/-- A condition on cohomology that is local on the parts is preserved by componentwise shifts. -/
theorem homologyIn_componentShift (P : ObjectProperty (SheafOfModules.{u} R))
    (Q : ∀ i, ObjectProperty (SheafOfModules.{u} (restrictSheafRing (W i) R)))
    [∀ i, (Q i).IsClosedUnderIsomorphisms]
    (hP : ∀ M, P M ↔ ∀ i, Q i ((restrictModules (W i) R).obj M)) (d : ι → ℤ)
    {A : DerivedCategory (SheafOfModules.{u} R)} (hA : DerivedCategory.homologyIn P A) :
    DerivedCategory.homologyIn P ((componentShift R hdisj hcov d).obj A) := fun n =>
  (hP _).2 fun i => (Q i).prop_of_iso (homologyComponentShiftIso hdisj hcov d i n A).symm
    ((hP _).1 (hA _) i)

/-- Componentwise shifts of bounded objects are bounded. -/
theorem bounded_componentShift (d : ι → ℤ) {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : DerivedCategory.TStructure.t.bounded A) :
    DerivedCategory.TStructure.t.bounded ((componentShift R hdisj hcov d).obj A) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hA
  have := finite_nonempty_of_cover hdisj hcov
  obtain ⟨m, hm⟩ := (Set.finite_range fun i : {i // W i ≠ ⊥} => d i.1).bddAbove
  obtain ⟨l, hl⟩ := (Set.finite_range fun i : {i // W i ≠ ⊥} => d i.1).bddBelow
  have key : ∀ n, n < a - m ∨ b - l < n → IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((componentShift R hdisj hcov d).obj A)) := fun n hn => by
    refine isZero_of_forall_isZero_restrictModules
      (D := fun i : {i // W i ≠ ⊥} => W i.1) (iSup_nonempty_parts hcov) fun i => ?_
    refine ((restrictModules (W i.1) R).map_isZero ?_).of_iso
      (homologyComponentShiftIso hdisj hcov d i.1 n A)
    have hmi := hm (Set.mem_range_self i)
    have hli := hl (Set.mem_range_self i)
    rcases hn with hn | hn
    · exact DerivedCategory.isZero_of_isGE A a _ (by omega) (hX := ha)
    · exact DerivedCategory.isZero_of_isLE A b _ (by omega) (hX := hb)
  exact ⟨⟨a - m, (DerivedCategory.isGE_iff _ _).2 fun n hn => key n (Or.inl hn)⟩, b - l,
    (DerivedCategory.isLE_iff _ _).2 fun n hn => key n (Or.inr hn)⟩

end Parts

end ClassicalLanglands
