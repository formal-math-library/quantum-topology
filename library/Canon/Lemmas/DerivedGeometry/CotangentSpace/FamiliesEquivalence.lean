import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.GraphFibration
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.CorepresentedFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.HomComplexSquares
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Quasi-isomorphisms and families of chains

The homotopy of the simplicial group of families of chains of a complex is the homology of the
complex in natural degrees.  So quasi-isomorphisms give weak equivalences of the families of maps
out of a bounded below complex of projective modules.

## Main results

* `DerivedGeometry.isMooreEquivalence_chainFamilies`
* `DerivedGeometry.isWeakEquivalence_familiesSpace_map`
-/

universe u

open CategoryTheory Limits Simplicial EnrichedDGCategory LanglandsSpectral
open LanglandsSpectral.chainFamilies (topFamily)

noncomputable section

namespace DerivedGeometry

section Families

variable {C C' : ChainComplex (ModuleCat.{u} ℤ) ℤ} {n : ℕ}

/-- The value of a family on the whole simplex. -/
abbrev topEntry (x : (chainFamilies.obj C) _⦋n⦌) : C.X (n : ℤ) :=
  (show familySubgroup C ⦋n⦌ from x).1 n (𝟙 _)

/-- A family without faces is determined by its value on the whole simplex. -/
theorem eq_of_topEntry_eq {x y : (chainFamilies.obj C) _⦋n⦌} (hx : HasNoFaces x)
    (hy : HasNoFaces y) (h : topEntry x = topEntry y) : x = y := by
  cases n with
  | zero => exact chainFamilies.vertex_ext h
  | succ n => exact chainFamilies.ext_of_faces h fun j => (hx j).trans (hy j).symm

/-- The boundary of the value on the whole simplex. -/
theorem d_topEntry (y : (chainFamilies.obj C) _⦋n + 1⦌) :
    (C.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom (topEntry y) =
      ∑ t : Fin (n + 2), faceSign n t • topEntry ((chainFamilies.obj C).δ t y) := by
  let y' : familySubgroup C ⦋n + 1⦌ := y
  refine (y'.2.2.2 n (𝟙 _)).trans (Finset.sum_congr rfl fun t _ => congrArg (faceSign n t • ·) ?_)
  exact congrArg (y'.1 n) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The face `0` of a family whose other faces vanish is the boundary, up to sign. -/
theorem topEntry_δ_zero {y : (chainFamilies.obj C) _⦋n + 1⦌}
    (hy : ∀ j, j ≠ 0 → (chainFamilies.obj C).δ j y = 0) :
    topEntry ((chainFamilies.obj C).δ 0 y) =
      faceSign n 0 • (C.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom (topEntry y) := by
  rw [d_topEntry, Finset.sum_eq_single 0 (fun t _ ht => by rw [hy t ht]; exact zsmul_zero _)
    fun h => absurd (Finset.mem_univ _) h, ← mul_zsmul]
  exact ((congrArg (· • _) (faceSign_mul_self n 0)).trans (one_zsmul _)).symm

/-- The value on the whole simplex of a family without faces is a cycle. -/
theorem d_topEntry_eq_zero {x : (chainFamilies.obj C) _⦋n⦌} (hx : HasNoFaces x) (j : ℤ) :
    (C.d (n : ℤ) j).hom (topEntry x) = 0 := by
  by_cases hj : j + 1 = n
  swap
  · rw [C.shape _ _ hj]
    rfl
  cases n with
  | zero =>
    obtain rfl : j = -1 := by simpa [← eq_neg_iff_add_eq_zero] using hj
    exact (show familySubgroup C ⦋0⦌ from x).2.2.1 (𝟙 _)
  | succ n =>
    obtain rfl : j = n := by simpa using hj
    rw [d_topEntry]
    exact Finset.sum_eq_zero fun t _ => by rw [hx t]; exact zsmul_zero _

/-- Every cycle is the value on the whole simplex of a family without faces. -/
theorem exists_topEntry_eq (Y : C.X (n : ℤ)) (hY : ∀ j, (C.d (n : ℤ) j).hom Y = 0) :
    ∃ x : (chainFamilies.obj C) _⦋n⦌, HasNoFaces x ∧ topEntry x = Y := by
  cases n with
  | zero =>
    exact ⟨chainFamilies.vertexFamily Y (hY _), trivial, chainFamilies.vertexFamily_value Y _⟩
  | succ n =>
    have h₁ : ∀ j, j ≠ 0 → (chainFamilies.obj C).δ j (topFamily 0 Y) = 0 := fun j hj =>
      chainFamilies.δ_topFamily 0 Y hj
    have h₀ : (chainFamilies.obj C).δ 0 (topFamily 0 Y) = 0 := by
      refine eq_of_topEntry_eq (hasNoFaces_δ_zero h₁)
        (by cases n; exacts [trivial, fun l => map_zero _]) ?_
      refine (topEntry_δ_zero h₁).trans ?_
      rw [show topEntry (topFamily 0 Y) = Y from chainFamilies.topFamily_top 0 Y, hY]
      exact zsmul_zero _
    exact ⟨topFamily 0 Y, fun j => if hj : j = 0 then hj ▸ h₀ else h₁ j hj,
      chainFamilies.topFamily_top 0 Y⟩

/-- The homotopy of the families is the homology of the complex. -/
theorem isMooreNull_iff {x : (chainFamilies.obj C) _⦋n⦌} (hx : HasNoFaces x) :
    IsMooreNull x ↔ ∃ Y, (C.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom Y = topEntry x := by
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact ⟨faceSign n 0 • topEntry y, (map_zsmul _ _ _).trans (topEntry_δ_zero hy).symm⟩
  · rintro ⟨Y, hY⟩
    have h₁ : ∀ j, j ≠ 0 → (chainFamilies.obj C).δ j (topFamily 0 (faceSign n 0 • Y)) = 0 :=
      fun j hj => chainFamilies.δ_topFamily 0 _ hj
    refine ⟨topFamily 0 (faceSign n 0 • Y), eq_of_topEntry_eq (hasNoFaces_δ_zero h₁) hx ?_, h₁⟩
    refine (topEntry_δ_zero h₁).trans ?_
    rw [show topEntry (topFamily 0 (faceSign n 0 • Y)) = _ from chainFamilies.topFamily_top 0 _,
      map_zsmul, hY, ← mul_zsmul]
    exact (congrArg (· • _) (faceSign_mul_self n 0)).trans (one_zsmul _)

/-- **A chain map bijective on homology in natural degrees is an equivalence of families.** -/
theorem isMooreEquivalence_chainFamilies (φ : C ⟶ C')
    (hi : ∀ (n : ℕ) (x : C.X (n : ℤ)), (∀ j, (C.d (n : ℤ) j).hom x = 0) →
      (∃ y, (C'.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom y = (φ.f _).hom x) →
        ∃ z, (C.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom z = x)
    (hs : ∀ (n : ℕ) (y : C'.X (n : ℤ)), (∀ j, (C'.d (n : ℤ) j).hom y = 0) →
      ∃ x, (∀ j, (C.d (n : ℤ) j).hom x = 0) ∧
        ∃ z, (C'.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom z = y - (φ.f _).hom x) :
    IsMooreEquivalence (chainFamilies.map φ) where
  injective n a ha hn := (isMooreNull_iff ha).2
    (hi n _ (d_topEntry_eq_zero ha) ((isMooreNull_iff (ha.map _)).1 hn))
  surjective n b hb := by
    obtain ⟨x, hx, z, hz⟩ := hs n _ (d_topEntry_eq_zero hb)
    obtain ⟨a, ha, rfl⟩ := exists_topEntry_eq x hx
    exact ⟨a, ha, (isMooreNull_iff (hb.sub (ha.map _))).2 ⟨z, hz⟩⟩

/-- Moore equivalences in a larger universe. -/
theorem IsMooreEquivalence.uliftFunctor {A B : SimplicialObject AddCommGrpCat.{u}} {f : A ⟶ B}
    (hf : IsMooreEquivalence f) :
    IsMooreEquivalence (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  have hF : ∀ {A : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}
      {x : (A ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) _⦋n⦌}, HasNoFaces x →
        HasNoFaces (show A _⦋n⦌ from x.down) := fun {A n x} hx => by
    cases n with
    | zero => trivial
    | succ n => exact fun l => congrArg ULift.down (hx l)
  have hU : ∀ {A : SimplicialObject AddCommGrpCat.{u}} {n : ℕ} {x : A _⦋n⦌}, HasNoFaces x →
      HasNoFaces (A := A ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) (ULift.up x) :=
    fun {A n x} hx => by
    cases n with
    | zero => trivial
    | succ n => exact fun l => ULift.ext _ _ (hx l)
  refine ⟨fun n a ha ⟨y, hy₀, hy⟩ => ?_, fun n b hb => ?_⟩
  · obtain ⟨z, hz₀, hz⟩ := hf.injective _ (hF ha)
      ⟨y.down, congrArg ULift.down hy₀, fun j hj => congrArg ULift.down (hy j hj)⟩
    exact ⟨ULift.up z, ULift.ext _ _ hz₀, fun j hj => ULift.ext _ _ (hz j hj)⟩
  · obtain ⟨a, ha, z, hz₀, hz⟩ := hf.surjective _ (hF hb)
    exact ⟨ULift.up a, hU ha, ULift.up z, ULift.ext _ _ hz₀, fun j hj => ULift.ext _ _ (hz j hj)⟩

end Families

section Classes

open CochainComplex CochainComplex.HomComplex

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] {P X Y : CochainComplex A ℤ}
  [P.IsKProjective] (g : X ⟶ Y) [QuasiIso g] {n : ℤ}

attribute [local instance] HasDerivedCategory.standard in
/-- Classes of maps out of a K-projective complex compose bijectively with quasi-isomorphisms. -/
theorem bijective_comp_quotient_map :
    Function.Bijective fun f : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj X =>
        f ≫ (HomotopyCategory.quotient A (.up ℤ)).map g := by
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (.up ℤ)).map g)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) g).2 inferInstance
  refine (Function.Bijective.of_comp_iff' (IsKProjective.Qh_map_bijective P _) _).1 ?_
  exact (congrArg Function.Bijective (funext fun f => (Functor.map_comp _ _ _).symm)).mp
    ((asIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient A (.up ℤ)).map g))).homToEquiv.bijective.comp
        (IsKProjective.Qh_map_bijective P _))

omit [P.IsKProjective] [QuasiIso g] in
/-- The class of a composite. -/
theorem toHom_postcomp (x : Cocycle P X n) : CohomologyClass.toHom (.mk (x.postcomp g)) =
    CohomologyClass.toHom (.mk x) ≫ (HomotopyCategory.quotient A (.up ℤ)).map
      ((CategoryTheory.shiftFunctor _ n).map g) := by
  rw [CohomologyClass.toHom_mk, CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_postcomp,
    Functor.map_comp]

/-- A cocycle is a coboundary if its composite with a quasi-isomorphism is. -/
theorem mem_coboundaries_of_postcomp {x : Cocycle P X n}
    (h : x.postcomp g ∈ coboundaries P Y n) : x ∈ coboundaries P X n := by
  rw [← CohomologyClass.toHom_mk_eq_zero_iff] at h ⊢
  rw [toHom_postcomp] at h
  exact (bijective_comp_quotient_map ((CategoryTheory.shiftFunctor _ n).map g)).1
    (h.trans zero_comp.symm)

/-- Every cocycle is a composite with a quasi-isomorphism, up to coboundaries. -/
theorem exists_sub_postcomp_mem (y : Cocycle P Y n) :
    ∃ x : Cocycle P X n, y - x.postcomp g ∈ coboundaries P Y n := by
  obtain ⟨f, hf⟩ := (bijective_comp_quotient_map ((CategoryTheory.shiftFunctor _ n).map g)).2
    (CohomologyClass.toHom (.mk y))
  obtain ⟨c, rfl⟩ := (CohomologyClass.toHom_bijective P X n).2 f
  obtain ⟨x, rfl⟩ := c.mk_surjective
  refine ⟨x, ?_⟩
  rw [← CohomologyClass.toHom_mk_eq_zero_iff, CohomologyClass.mk_sub, map_sub, toHom_postcomp,
    sub_eq_zero]
  exact hf.symm

/-- **Quasi-isomorphisms give weak equivalences of the maps out of a K-projective complex.** -/
theorem isWeakEquivalence_familiesSpace_map {R : Type u} [CommRing R]
    {L E E' : ChainComplex (ModuleCat.{u} R) ℤ} [(reindexUp _ L).IsKProjective] (g : E ⟶ E')
    [hg : QuasiIso g] :
    HigherCat.IsWeakEquivalence ((familiesSpace L).map ((chainMapCycles _).map g)) := by
  let G := (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} R)).functor.map g
  have hG : QuasiIso G := (InfinityCat.quasiIso_cochainComplexEquivalence_functor_map_iff g).2 hg
  refine (isMooreEquivalence_chainFamilies (postCycle L ((chainMapCycles _).map g))
    (fun n x hx ⟨y, hy⟩ => ?_) fun n y hy => ?_).uliftFunctor.isWeakEquivalence_underlyingSetMap
  · let c : Cocycle _ _ (-(n : ℤ)) :=
      Cocycle.mk (asCochain x) (-((n : ℤ) - 1)) (by omega) (hx _)
    obtain ⟨z, hz⟩ := (mem_coboundaries_iff c (-((n + 1 : ℕ) : ℤ)) (by omega)).1
      (mem_coboundaries_of_postcomp G ((mem_coboundaries_iff (c.postcomp G)
        (-((n + 1 : ℕ) : ℤ)) (by omega)).2 ⟨asCochain y, hy⟩))
    exact ⟨z, hz⟩
  · let c : Cocycle _ _ (-(n : ℤ)) :=
      Cocycle.mk (asCochain y) (-((n : ℤ) - 1)) (by omega) (hy _)
    obtain ⟨x, hx⟩ := exists_sub_postcomp_mem G c
    obtain ⟨z, hz⟩ := (mem_coboundaries_iff _ (-((n + 1 : ℕ) : ℤ)) (by omega)).1 hx
    exact ⟨x.1, fun j => x.δ_eq_zero _, z, hz⟩

end Classes

end DerivedGeometry

end
