import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Order
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.KrullDimension

/-!
# The divisor of a rational section is a finite sum of closed points

On an integral Noetherian scheme a non-zero rational section of a line bundle has an order other
than zero at finitely many points only.  On a curve over a field these points are closed, and their
residue fields have finite degree over the field.

## Main statements

* `Checks.SectionDivisor.finite_support_orderAt`.
* `Checks.SectionDivisor.isClosed_and_residueDegree_pos`.
-/

universe u

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

namespace Checks.SectionDivisor

variable {X : Scheme.{u}}

/-- A closed point of a scheme of finite type over a field has a residue field of finite degree. -/
theorem residueDegree_pos {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {x : X} (hx : IsClosed {x}) : 0 < f.residueDegree x := by
  have := isClosed_singleton_iff_isClosedImmersion.1 hx
  have h : IsFinite (X.fromSpecResidueField x ≫ f) := by
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at h
  have hfin := (IsFinite.SpecMap_iff _).1 (IsFinite.of_comp (Spec.map (f.residueFieldMap x))
    ((Spec (.of k)).fromSpecResidueField (f x)))
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite ((Spec (.of k)).residueField (f x)) (X.residueField x) := hfin
  exact Module.finrank_pos

variable [IsIntegral X]

/-- A point with a strict generisation other than the generic point has codimension two at
least. -/
theorem two_le_coheight {x z : X} (h : x < z) (hz : z ≠ genericPoint X) : 2 ≤ coheight x := by
  have hlt : z < genericPoint X := lt_of_le_not_ge (genericPoint_specializes z) fun h =>
    hz (Specializes.antisymm h (genericPoint_specializes z)).eq
  have h₁ : 1 ≤ coheight z := le_add_self.trans (coheight_add_one_le hlt)
  exact (add_le_add_left h₁ 1).trans (coheight_add_one_le h)

variable {L : X.Modules} {U : X.Opens} {s : Γ(L, U)}

/-- A non-zero rational section of a line bundle is a frame on some non-empty open set. -/
theorem exists_isTrivializingSection_map (hL : L.IsInvertible) (hs : s ≠ 0) :
    ∃ (V : X.Opens) (h : V ≤ U), Nonempty V ∧
      L.IsTrivializingSection (L.presheaf.map (homOfLE h).op s) := by
  obtain ⟨p, hp⟩ := Scheme.Modules.nonempty_of_ne_zero hs
  obtain ⟨V, hVU, hpV, t, ht⟩ := hL.exists_isTrivializingSection (U := U) hp
  have : Nonempty V := ⟨⟨p, hpV⟩⟩
  obtain ⟨a, ha⟩ := (ht V le_rfl).2 (L.presheaf.map (homOfLE hVU).op s)
  have ha₀ : a ≠ 0 := fun h => hL.map_ne_zero hVU hs (by rw [← ha, h]; exact zero_smul _ _)
  have hle := X.basicOpen_le a
  refine ⟨X.basicOpen a, hle.trans hVU, ?_, fun W hW => ?_⟩
  · by_contra h
    exact ha₀ ((basicOpen_eq_bot_iff a).1 (eq_bot_iff.2 fun x hx => h ⟨⟨x, hx⟩⟩))
  · have hu : IsUnit (X.presheaf.map (homOfLE (hW.trans hle)).op a) := by
      have e : X.presheaf.map (homOfLE (hW.trans hle)).op a =
          X.presheaf.map (homOfLE hW).op (X.presheaf.map (homOfLE hle).op a) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      rw [e]
      exact (X.toRingedSpace.isUnit_res_basicOpen a).map (X.presheaf.map (homOfLE hW).op).hom
    have hb := (ht W (hW.trans hle)).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu)
    have h := congrArg (L.presheaf.map (homOfLE (hW.trans hle)).op) ha
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_map_apply, Scheme.Modules.map_map_apply] at h
    convert hb using 1
    funext b
    rw [Scheme.Modules.map_map_apply, Function.comp_apply, mul_smul, ← h]

variable [IsLocallyNoetherian X]

/-- The order of a rational section is zero except at points of codimension one. -/
theorem coheight_eq_one {x : X} (h : L.orderAt s x ≠ 0) : coheight x = 1 := by
  by_contra hx
  refine h ?_
  rw [Scheme.Modules.orderAt]
  split_ifs with hn
  · obtain ⟨V, t, -, -, W, hU, hV, _, a, -, -, hord⟩ := hn.choose_spec
    rw [← hord, Scheme.ord_eq_zero_of_coheight_neq_one hx]
  · rfl

/-- **The divisor of a rational section is a finite sum.** -/
theorem finite_support_orderAt [CompactSpace X] (hL : L.IsInvertible) (hs : s ≠ 0) :
    (Function.support fun x => L.orderAt s x).Finite := by
  have : IsNoetherian X := {}
  obtain ⟨V, hVU, hne, ht⟩ := exists_isTrivializingSection_map hL hs
  obtain ⟨S, hS, hcl, hirr, hV⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible V.2.isClosed_compl
  refine (hS.biUnion fun Z _ => Set.Subsingleton.finite (s := {x | IsGenericPoint x Z})
    fun x hx y hy => hx.eq hy).subset fun x hx => ?_
  have hxV : x ∈ V.carrierᶜ := fun h => hx (Scheme.Modules.orderAt_eq L ⟨V, _, h, ht, V, hVU,
    le_rfl, hne, 1, one_ne_zero, by rw [one_smul, Scheme.Modules.map_map_apply],
    Scheme.ord_of_isUnit isUnit_one h⟩)
  rw [hV] at hxV
  obtain ⟨Z, hZ, hxZ⟩ := hxV
  obtain ⟨z, hz⟩ := QuasiSober.sober (hirr Z hZ) (hcl Z hZ)
  have hzV : z ∈ V.carrierᶜ := hV ▸ ⟨Z, hZ, hz.mem⟩
  refine Set.mem_biUnion hZ ?_
  obtain rfl : x = z := by
    by_contra hxz
    have h := two_le_coheight (lt_of_le_not_ge (hz.specializes hxZ) fun h =>
      hxz (Specializes.antisymm h (hz.specializes hxZ)).eq) (z := z) ?_
    · rw [coheight_eq_one hx] at h
      exact absurd h (by decide)
    · rintro rfl
      exact hzV ((genericPoint_spec X).mem_open_set_iff V.2 |>.2 (by
        simpa [Set.nonempty_coe_sort] using hne))
  exact hz

/-- **On a curve over a field** the points of the divisor of a rational section are closed, with
residue fields of finite degree. -/
theorem isClosed_and_residueDegree_pos {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) {x : X} (h : L.orderAt s x ≠ 0) :
    IsClosed {x} ∧ 0 < f.residueDegree x := by
  suffices hx : IsClosed {x} from ⟨hx, residueDegree_pos f hx⟩
  have hx₁ := coheight_eq_one h
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_contra hyx
  have hlt : y < x := lt_of_le_not_ge (specializes_iff_mem_closure.2 hy) fun h =>
    hyx (Specializes.antisymm h (specializes_iff_mem_closure.2 hy)).eq
  have hx₀ : x ≠ genericPoint X := by
    rintro rfl
    rw [coheight_eq_zero.2 fun z _ => genericPoint_specializes z] at hx₁
    exact zero_ne_one hx₁
  have hdim : topologicalKrullDim X = krullDim X :=
    letI := specializationOrder X
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))
  have := (WithBot.coe_le_coe.2 (two_le_coheight hlt hx₀)).trans
    ((coheight_le_krullDim y).trans (hdim ▸ hX))
  exact absurd this (by decide)

end Checks.SectionDivisor
