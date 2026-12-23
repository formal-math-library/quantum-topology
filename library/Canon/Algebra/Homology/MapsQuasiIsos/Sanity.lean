/-
Tests for functors of complexes that preserve quasi-isomorphisms.
-/
import Canon.Algebra.Homology.MapsQuasiIsos
import Canon.Lemmas.Algebra.Homology.TermwiseExact
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Tests for functors that preserve quasi-isomorphisms

Additive functors applied termwise preserve quasi-isomorphisms exactly if they are exact, so the
tensor product with the integers modulo two does not.  Composites and the zero functor preserve
them.  Taking one term of a complex does not: the cone of an identity map is quasi-isomorphic to
zero although its terms are not zero.
-/

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject

namespace CochainComplex.MapsQuasiIsosSanity

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- Preserving quasi-isomorphisms says that the class of quasi-isomorphisms lies in the inverse
image of that class. -/
theorem mapsQuasiIsos_iff_le (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ) :
    MapsQuasiIsos F ↔ quasiIso C (ComplexShape.up ℤ) ≤
      (quasiIso D (ComplexShape.up ℤ)).inverseImage F :=
  ⟨fun h _ _ f hf => have := (mem_quasiIso_iff f).1 hf
    (mem_quasiIso_iff _).2 (h.quasiIso_map f),
    fun h => ⟨fun f hf => (mem_quasiIso_iff _).1 (h f ((mem_quasiIso_iff f).2 hf))⟩⟩

/-- An exact functor applied termwise preserves quasi-isomorphisms. -/
theorem mapsQuasiIsos_mapHomologicalComplex (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] :
    MapsQuasiIsos (H.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ⟨fun _ _ => inferInstance⟩

/-- An additive functor applied termwise preserves quasi-isomorphisms exactly if it is exact. -/
theorem mapsQuasiIsos_mapHomologicalComplex_iff (H : C ⥤ D) [H.Additive] :
    MapsQuasiIsos (H.mapHomologicalComplex (ComplexShape.up ℤ)) ↔
      PreservesFiniteLimits H ∧ PreservesFiniteColimits H :=
  ⟨fun h => (forall_quasiIso_map_iff H).1 h.quasiIso_map,
    fun h => ⟨(forall_quasiIso_map_iff H).2 h⟩⟩

/-- The tensor product with the integers modulo two, applied termwise, does not preserve
quasi-isomorphisms. -/
theorem not_mapsQuasiIsos_tensorLeft :
    ¬ MapsQuasiIsos ((MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))).mapHomologicalComplex
      (ComplexShape.up ℤ)) := fun h =>
  not_preservesFiniteLimits_tensorLeft ((forall_quasiIso_map_iff _).1 h.quasiIso_map).1

/-- Restriction of scalars from the rationals to the integers preserves quasi-isomorphisms. -/
theorem mapsQuasiIsos_restrictScalars :
    MapsQuasiIsos ((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).mapHomologicalComplex
      (ComplexShape.up ℤ)) :=
  mapsQuasiIsos_mapHomologicalComplex _

/-- The composite of two such functors is one. -/
theorem mapsQuasiIsos_comp (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
    (G : CochainComplex D ℤ ⥤ CochainComplex E ℤ) [MapsQuasiIsos F] [MapsQuasiIsos G] :
    MapsQuasiIsos (F ⋙ G) :=
  ⟨fun f _ => have := MapsQuasiIsos.quasiIso_map (F := F) f
    MapsQuasiIsos.quasiIso_map (F := G) (F.map f)⟩

/-- The zero functor, which has no inverse, preserves quasi-isomorphisms. -/
theorem mapsQuasiIsos_zero :
    MapsQuasiIsos ((Functor.const (CochainComplex (ModuleCat.{0} ℚ) ℤ)).obj
      (0 : CochainComplex (ModuleCat.{0} ℚ) ℤ)) :=
  ⟨fun _ _ => inferInstanceAs (QuasiIso (𝟙 (0 : CochainComplex (ModuleCat.{0} ℚ) ℤ)))⟩

/-- The line in degree zero. -/
abbrev line : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  (single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- The term of degree `-1`, put in degree `3`. -/
abbrev term : CochainComplex (ModuleCat.{0} ℚ) ℤ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  eval _ (ComplexShape.up ℤ) (-1) ⋙ single _ (ComplexShape.up ℤ) 3

/-- The cone of an identity is contractible. -/
def coneEquivZero (K : CochainComplex (ModuleCat.{0} ℚ) ℤ) :
    HomotopyEquiv (mappingCone (𝟙 K)) (0 : CochainComplex (ModuleCat.{0} ℚ) ℤ) where
  hom := 0
  inv := 0
  homotopyHomInvId := (Homotopy.ofEq zero_comp).trans (mappingCone.homotopyToZeroOfId K).symm
  homotopyInvHomId := Homotopy.ofEq ((isZero_zero _).eq_of_src _ _)

/-- Taking one term does not preserve quasi-isomorphisms. -/
theorem not_mapsQuasiIsos_term : ¬ MapsQuasiIsos term := fun h => by
  have : QuasiIso (coneEquivZero line).hom := inferInstance
  have := h.quasiIso_map (coneEquivZero line).hom
  have hX : IsZero ((mappingCone (𝟙 line)).X (-1)) := by
    have hz : IsZero ((0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).X (-1)) :=
      (eval _ (ComplexShape.up ℤ) (-1)).map_isZero (isZero_zero _)
    exact ((hz.of_iso (singleObjHomologySelfIso _ 3 _)).of_iso
      (isoOfQuasiIsoAt (term.map (coneEquivZero line).hom) 3)).of_iso
      (singleObjHomologySelfIso _ 3 _).symm
  have h1 : (1 : ℚ) = 0 := by
    have hs : IsZero (line.X 0) := by
      rw [IsZero.iff_id_eq_zero, ← mappingCone.inl_v_fst_v (𝟙 line) 0 (-1) (by omega),
        hX.eq_of_tgt ((mappingCone.inl (𝟙 line)).v 0 (-1) (by omega)) 0, zero_comp]
    have hQ : IsZero (ModuleCat.of ℚ ℚ) := hs.of_iso (singleObjXSelf _ 0 _).symm
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hQ.eq_of_src (𝟙 _) 0)) (1 : ℚ)
  exact one_ne_zero h1

/-- The constant functor at the line preserves quasi-isomorphisms, though it sends acyclic complexes
to one that is not acyclic. -/
theorem mapsQuasiIsos_const_line :
    MapsQuasiIsos ((Functor.const (CochainComplex (ModuleCat.{0} ℚ) ℤ)).obj line) :=
  ⟨fun _ _ => inferInstanceAs (QuasiIso (𝟙 line))⟩

/-- The families of elements of the terms of a complex that vanish in all but finitely many
degrees. -/
def finitelySupported (K : CochainComplex (ModuleCat.{0} ℚ) ℤ) : Submodule ℚ (∀ n, K.X n) where
  carrier := {x | {n | x n ≠ 0}.Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset fun n hn => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hn (show x n + y n = 0 by rw [not_not.1 h.1, not_not.1 h.2, add_zero])
  zero_mem' := by simp
  smul_mem' c x hx := hx.subset fun n hn h => hn (by simp [h])

/-- The families of elements of the terms of a complex up to changes in finitely many degrees: zero
for a bounded complex. -/
def tailQuotient : CochainComplex (ModuleCat.{0} ℚ) ℤ ⥤ ModuleCat.{0} ℚ where
  obj K := ModuleCat.of ℚ ((∀ n, K.X n) ⧸ finitelySupported K)
  map {K L} f := ModuleCat.ofHom ((finitelySupported K).mapQ (finitelySupported L)
    (LinearMap.pi fun n => (f.f n).hom ∘ₗ LinearMap.proj n)
    fun x hx => Set.Finite.subset hx fun n hn h => hn (by simp [h]))
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
  map_comp _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

/-- The line in every degree, with differential zero. -/
def lines : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d _ _ := 0

/-- Quasi-isomorphisms between unbounded complexes count: the functor `tailQuotient`, put in degree
zero, preserves those between bounded complexes, but not all. -/
theorem not_mapsQuasiIsos_tailQuotient :
    ¬ MapsQuasiIsos (tailQuotient ⋙ single _ (ComplexShape.up ℤ) 0) := fun h => by
  have : QuasiIso (coneEquivZero lines).hom := inferInstance
  have := h.quasiIso_map (coneEquivZero lines).hom
  have h0 : ∀ n, Subsingleton ((0 : CochainComplex (ModuleCat.{0} ℚ) ℤ).X n) := fun n =>
    ModuleCat.subsingleton_of_isZero ((eval _ (ComplexShape.up ℤ) n).map_isZero (isZero_zero _))
  have hz : IsZero (tailQuotient.obj (0 : CochainComplex (ModuleCat.{0} ℚ) ℤ)) :=
    @ModuleCat.isZero_of_subsingleton _ _ _
      (inferInstanceAs (Subsingleton (_ ⧸ finitelySupported 0)))
  have hX : IsZero (tailQuotient.obj (mappingCone (𝟙 lines))) :=
    ((hz.of_iso (singleObjHomologySelfIso _ 0 _)).of_iso
      (isoOfQuasiIsoAt ((tailQuotient ⋙ single _ (ComplexShape.up ℤ) 0).map
        (coneEquivZero lines).hom) 0)).of_iso (singleObjHomologySelfIso _ 0 _).symm
  let x : ∀ n, (mappingCone (𝟙 lines)).X n := fun n =>
    ((mappingCone.inl (𝟙 lines)).v (n + 1) n (by omega)).hom (1 : ℚ)
  have hx : ∀ n, x n ≠ 0 := fun n hn => one_ne_zero (α := ℚ)
    ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (mappingCone.inl_v_fst_v (𝟙 lines) (n + 1) n (by omega))) (1 : ℚ)).symm.trans
      ((congrArg ((mappingCone.fst (𝟙 lines)).1.v n (n + 1) rfl).hom hn).trans (map_zero _)))
  have := ModuleCat.subsingleton_of_isZero hX
  have hs : (Submodule.Quotient.mk x : _ ⧸ finitelySupported (mappingCone (𝟙 lines))) =
      Submodule.Quotient.mk 0 := Subsingleton.elim (α := tailQuotient.obj _) _ _
  have hf := (Submodule.Quotient.eq _).1 hs
  rw [sub_zero] at hf
  exact Set.infinite_univ (α := ℤ) (Set.Finite.subset hf fun n _ => hx n)

end CochainComplex.MapsQuasiIsosSanity

end
