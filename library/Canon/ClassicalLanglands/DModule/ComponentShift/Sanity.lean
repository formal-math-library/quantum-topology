import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Mathlib.AlgebraicGeometry.Limits

/-!
# Tests for the componentwise shift

When one part is everything the componentwise shift is the shift. A module in degree zero has, after the
shift, its part on `W j` in degree `-d j`, and nothing in a degree that is no `-d j`. On the two
points of the spectrum of `ℚ × ℚ`, shifted by different amounts, each degree lives on one point. The
same holds on the disjoint union of any two schemes, compact or not.
-/

noncomputable section

universe w u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ClassicalLanglands.ComponentShiftTests

variable {T : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  {ι : Type} {W : ι → Opens T} [Finite (CoverIndex W)]

variable (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤) (d : ι → ℤ)

/-- When one part is everything the componentwise shift is the shift by its integer: the shift of
a complex on a connected space. -/
theorem componentShift_eq_top [Nonempty T] (j : ι) (hj : W j = ⊤) :
    Nonempty (componentShift R hdisj hcov d ≅
      shiftFunctor (DerivedCategory (SheafOfModules.{u} R)) (d j)) := by
  have hne : W j ≠ ⊥ := hj ▸ (Opens.ne_bot_iff_nonempty _).2 Set.univ_nonempty
  let i₀ : {i // W i ≠ ⊥} := ⟨j, hne⟩
  have huniq : ∀ i : {i // W i ≠ ⊥}, i = i₀ := fun i => Subtype.ext <| by
    by_contra h
    exact i.2 (by simpa [i₀, hj] using hdisj h)
  have := finite_nonempty_of_cover hdisj hcov
  have hV : IsClosed (W j : Set T) := isClosed_of_cover hdisj hcov j
  have := preservesHomology_extendFromOpen R hV
  have : PreservesFiniteLimits (extendFromOpen (W j) R) :=
    (extendFromOpen (W j) R).preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits (extendFromOpen (W j) R) :=
    (extendFromOpen (W j) R).preservesFiniteColimits_of_preservesHomology
  refine ⟨NatIso.ofComponents (fun M =>
    let f : {i // W i ≠ ⊥} → _ := fun i =>
      (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).obj M
    { hom := biproduct.π f i₀
      inv := biproduct.ι f i₀
      hom_inv_id := biproduct.hom_ext' _ _ fun i => ?_
      inv_hom_id := biproduct.ι_π_self f i₀ }) (fun φ => biproduct.map_π
      (fun i : {i // W i ≠ ⊥} =>
        (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).map φ) i₀) ≪≫ ?_⟩
  · obtain rfl := huniq i
    exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ biproduct.ι f i₀)
      (biproduct.ι_π_self f i₀)).trans (Category.id_comp _)).trans (Category.comp_id _).symm)
  · exact Functor.isoWhiskerRight (mapDerivedCategoryIdIso _
      (extendFromTopIso R ≪≫ eqToIso (congrArg (fun V => extendFromOpen V R) hj.symm))) _ ≪≫
        Functor.leftUnitor _

theorem nonempty_shiftedPart_single {V : Opens T} (hV : IsClosed (V : Set T)) (n : ℤ)
    (M : SheafOfModules.{u} R) :
    Nonempty ((shiftedPart R hV n).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      ((DerivedCategory.singleFunctor _ 0).obj ((extendFromOpen V R).obj M))⟦n⟧) := by
  have := preservesHomology_extendFromOpen R hV
  have : PreservesFiniteLimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteLimits_of_preservesHomology
  have : PreservesFiniteColimits (extendFromOpen V R) :=
    (extendFromOpen V R).preservesFiniteColimits_of_preservesHomology
  exact ⟨(shiftFunctor _ n).mapIso
    (((extendFromOpen V R).mapDerivedCategorySingleFunctor 0).app M)⟩

/-- The part of a module on `W j` moves to degree `-d j`, when no other part has that shift. -/
theorem homology_componentShift_single (M : SheafOfModules.{u} R) (j : ι) (hj : W j ≠ ⊥)
    (hd : ∀ i, W i ≠ ⊥ → d i = d j → i = j) :
    Nonempty ((DerivedCategory.homologyFunctor _ (-d j)).obj
      ((componentShift R hdisj hcov d).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
        (extendFromOpen (W j) R).obj M) := by
  have := finite_nonempty_of_cover hdisj hcov
  obtain ⟨e⟩ := nonempty_shiftedPart_single R (isClosed_of_cover hdisj hcov j) (d j) M
  obtain ⟨e'⟩ := nonempty_homology_single_shift ((extendFromOpen (W j) R).obj M) (d j)
  obtain ⟨e''⟩ := nonempty_map_biproduct_iso (DerivedCategory.homologyFunctor _ (-d j))
    (fun i : {i // W i ≠ ⊥} => (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)) ⟨j, hj⟩ fun i hi => by
    obtain ⟨f⟩ := nonempty_shiftedPart_single R (isClosed_of_cover hdisj hcov i.1) (d i.1) M
    exact (isZero_homology_single_shift _ _ _
      (fun h => hi (Subtype.ext (hd i.1 i.2 (neg_injective h).symm)))).of_iso
        ((DerivedCategory.homologyFunctor _ _).mapIso f)
  exact ⟨e'' ≪≫ (DerivedCategory.homologyFunctor _ _).mapIso e ≪≫ e'⟩

/-- A module has no homology after the shift in a degree that is not minus one of the shifts. -/
theorem isZero_homology_componentShift_single (M : SheafOfModules.{u} R) (n : ℤ)
    (hn : ∀ i, W i ≠ ⊥ → n ≠ -d i) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((componentShift R hdisj hcov d).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  have := finite_nonempty_of_cover hdisj hcov
  refine isZero_map_biproduct (DerivedCategory.homologyFunctor _ n)
    (fun i : {i // W i ≠ ⊥} => (shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)) fun i => ?_
  obtain ⟨f⟩ := nonempty_shiftedPart_single R (isClosed_of_cover hdisj hcov i.1) (d i.1) M
  exact (isZero_homology_single_shift _ _ _ (hn i.1 i.2)).of_iso
    ((DerivedCategory.homologyFunctor _ _).mapIso f)

section TwoPoints

attribute [local instance] HasDerivedCategory.standard

/-- On the two points of `ℚ × ℚ`, shifted by `2` and by `0`, the functions give homology in degree
`-2` that lives on the first point only, and none in degree `-1`. -/
theorem componentShift_twoPoints :
    ∃ S : DerivedCategory (SheafOfModules.{0} (Spec (CommRingCat.of (ℚ × ℚ))).ringCatSheaf),
      S = (componentShift (Spec (CommRingCat.of (ℚ × ℚ))).ringCatSheaf twoPointPart_inf
        iSup_twoPointPart (fun b => cond b 2 0)).obj ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit.{0} (Spec (CommRingCat.of (ℚ × ℚ))).ringCatSheaf)) ∧
      Nontrivial (((DerivedCategory.homologyFunctor _ (-2)).obj S).val.obj
        (op (twoPointPart true))) ∧
      Subsingleton (((DerivedCategory.homologyFunctor _ (-2)).obj S).val.obj
        (op (twoPointPart false))) ∧
      IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj S) := by
  refine ⟨_, rfl, ?_⟩
  set M := SheafOfModules.unit.{0} (Spec (CommRingCat.of (ℚ × ℚ))).ringCatSheaf with hM
  obtain ⟨e⟩ := homology_componentShift_single (Spec (CommRingCat.of (ℚ × ℚ))).ringCatSheaf
    twoPointPart_inf iSup_twoPointPart (fun b => cond b 2 0) M true (twoPointPart_ne_bot true)
    fun i _ h => by cases i <;> simp_all
  have key := fun V : Opens (Spec (CommRingCat.of (ℚ × ℚ))).toTopCat =>
    ((SheafOfModules.evaluation _ (op V)).mapIso e).toLinearEquiv.toEquiv
  refine ⟨?_, ?_, isZero_homology_componentShift_single _ _ _ _ M (-1) fun i _ => by
    cases i <;> simp⟩
  · have := nontrivial_unit_sections (X := Spec (CommRingCat.of (ℚ × ℚ)))
      (U := twoPointPart true ⊓ twoPointPart true) (by simpa using twoPointPart_ne_bot true)
    exact @Equiv.nontrivial _ _ (key (twoPointPart true)) this
  · have : Subsingleton (M.val.obj (op (twoPointPart true ⊓ twoPointPart false))) :=
      subsingleton_sections_of_eq_bot M (twoPointPart_inf (by decide : true ≠ false))
    exact @Equiv.subsingleton _ _ (key (twoPointPart false)) this

end TwoPoints

section Coproduct

attribute [local instance] HasDerivedCategory.standard

variable (X Y : Scheme.{u})

/-- The two summands of a disjoint union of schemes. -/
def summand (b : Bool) : Opens (X ⨿ Y : Scheme.{u}).toTopCat :=
  cond b (coprod.inl : X ⟶ X ⨿ Y).opensRange (coprod.inr : Y ⟶ X ⨿ Y).opensRange

theorem summand_inf : Pairwise fun a b => summand X Y a ⊓ summand X Y b = ⊥ := by
  have h := (isCompl_opensRange_inl_inr X Y).inf_eq_bot
  rintro (_ | _) (_ | _) hab
  · exact (hab rfl).elim
  · exact (inf_comm _ _).trans h
  · exact h
  · exact (hab rfl).elim

theorem iSup_summand : ⨆ b, summand X Y b = ⊤ :=
  (iSup_bool_eq (f := summand X Y)).trans (isCompl_opensRange_inl_inr X Y).sup_eq_top

theorem summand_ne_bot [Nonempty X] [Nonempty Y] (b : Bool) : summand X Y b ≠ ⊥ :=
  (Opens.ne_bot_iff_nonempty _).2 <| by
    cases b
    · exact ⟨_, Classical.arbitrary Y, rfl⟩
    · exact ⟨_, Classical.arbitrary X, rfl⟩

/-- On the disjoint union of two non-empty schemes, shifted by different numbers, the functions of
each summand are in minus its own degree. The schemes need not be compact. -/
theorem componentShift_coproduct [Nonempty X] [Nonempty Y] (d : Bool → ℤ) (hd : d true ≠ d false)
    (b c : Bool) :
    Nontrivial (((DerivedCategory.homologyFunctor _ (-d b)).obj
      ((componentShift (X ⨿ Y : Scheme.{u}).ringCatSheaf (summand_inf X Y) (iSup_summand X Y) d).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit.{u} (X ⨿ Y : Scheme.{u}).ringCatSheaf)))).val.obj
            (op (summand X Y c))) ↔ b = c := by
  set M := SheafOfModules.unit.{u} (X ⨿ Y : Scheme.{u}).ringCatSheaf with hM
  obtain ⟨e⟩ := homology_componentShift_single (X ⨿ Y : Scheme.{u}).ringCatSheaf
    (summand_inf X Y) (iSup_summand X Y) d M b (summand_ne_bot X Y b) fun i _ h => by
      cases i <;> cases b <;> first | rfl | exact (hd h).elim | exact (hd h.symm).elim
  have key := ((SheafOfModules.evaluation _ (op (summand X Y c))).mapIso e).toLinearEquiv.toEquiv
  refine ⟨fun h => by_contra fun hbc => ?_, ?_⟩
  · have : Subsingleton (M.val.obj (op (summand X Y b ⊓ summand X Y c))) :=
      subsingleton_sections_of_eq_bot M (summand_inf X Y hbc)
    exact @not_subsingleton _ h (@Equiv.subsingleton _ _ key this)
  · rintro rfl
    have := nontrivial_unit_sections (X := X ⨿ Y) (U := summand X Y b ⊓ summand X Y b)
      (by simpa using summand_ne_bot X Y b)
    exact @Equiv.nontrivial _ _ key this

end Coproduct

end ClassicalLanglands.ComponentShiftTests

end
