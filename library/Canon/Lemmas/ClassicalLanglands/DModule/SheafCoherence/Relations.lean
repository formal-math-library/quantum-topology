/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DModule.SheafCoherence.Criterion
import Canon.Lemmas.LanglandsSatake.Transversal.SlicePresentation

/-!
# Coherent D-modules are coherent over the sheaf of differential operators

On small affine opens of a smooth scheme over a field of characteristic zero the ring of
differential operators is left Noetherian. So finitely many relations between given sections of a
quasi-coherent `D_X`-module generate all relations there, and, since denominators can be cleared,
also those over smaller opens. Hence a quasi-coherent, locally finitely generated `D_X`-module is
coherent over the sheaf of rings `D_X`.

## Main results

* `ClassicalLanglands.exists_locallyPresent`: finitely many relations generate all.
* `ClassicalLanglands.IsCoherentDModule.isCoherentSheaf`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace SheafOfModules

/-- A property of smaller opens that passes to smaller opens holds on a covering sieve once it holds
near each point. -/
theorem exists_covering_sieve {X : Type u} [TopologicalSpace X] {W : Opens X}
    {P : ∀ V : Opens X, (V ⟶ W) → Prop} (hP : ∀ V V' (h : V ⟶ W) (g : V' ⟶ V), P V h → P V' (g ≫ h))
    (h : ∀ x ∈ W, ∃ (V : Opens X) (h : V ⟶ W), x ∈ V ∧ P V h) :
    ∃ T ∈ Opens.grothendieckTopology X W, ∀ ⦃V : Opens X⦄ (h : V ⟶ W), T h → P V h :=
  ⟨⟨fun V h => P V h, fun h g => hP _ _ _ g h⟩, fun x hx => by
    obtain ⟨V, h, hxV, hV⟩ := h x hx
    exact ⟨V, h, hV, hxV⟩, fun _ _ h => h⟩

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}

/-- Over an object with left Noetherian functions the relations between finitely many sections are
combinations of finitely many. -/
theorem exists_relations {X : C} [IsNoetherianRing (R.obj.obj (op X))] {n : ℕ}
    (s : Fin n → M.val.obj (op X)) : ∃ (m : ℕ) (r : Fin m → Fin n → R.obj.obj (op X)),
      (∀ j, ∑ a, r j a • s a = 0) ∧ ∀ y : Fin n → R.obj.obj (op X), ∑ a, y a • s a = 0 →
        ∃ c : Fin m → R.obj.obj (op X), ∀ a, ∑ j, c j * r j a = y a := by
  obtain ⟨m, r, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination (R.obj.obj (op X)) s)))
  refine ⟨m, r, fun j => ?_, fun y hy => ?_⟩
  · have h : r j ∈ LinearMap.ker (Fintype.linearCombination (R.obj.obj (op X)) s) :=
      hr ▸ Submodule.subset_span ⟨j, rfl⟩
    exact h
  · have hy : y ∈ Submodule.span (R.obj.obj (op X)) (Set.range r) := hr ▸ hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
    refine ⟨c, fun a => ?_⟩
    rw [← hc, Finset.sum_apply]
    rfl

end SheafOfModules

namespace ClassicalLanglands

open SheafOfModules

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {V : X.left.Opens} {n : ℕ}

/-- Clearing the denominators of a relation on a basic open. -/
private theorem exists_relation_lift (hM : isQuasicoherentDModule X M) (hV : IsAffineOpen V)
    (s : Fin n → M.val.obj (op V)) (g : Γ(X.left, V))
    (y : Fin n → (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g)))
    (hy : ∑ a, y a • restr (homOfLE (X.left.basicOpen_le g)) (s a) = 0) :
    ∃ (w : Fin n → (differentialOperatorSheaf X).obj.obj (op V))
      (t : (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g))),
      ∑ a, w a • s a = 0 ∧ ∀ a, y a = t *
        (differentialOperatorSheaf X).obj.map (homOfLE (X.left.basicOpen_le g)).op (w a) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  LanglandsSatake.Transversal.exists_relation_lift (hU := hV)
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hV) g y hy

/-- Around each point of an open of a smooth scheme there is a smaller affine open with left
Noetherian ring of differential operators. -/
theorem exists_isNoetherianRing_operators {x : X.left} (hx : x ∈ V) :
    ∃ W : X.left.Opens, W ≤ V ∧ x ∈ W ∧ IsAffineOpen W ∧
      IsNoetherianRing ((differentialOperatorSheaf X).obj.obj (op W)) := by
  obtain ⟨U, hU, hxU, hUV⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
  obtain ⟨f, hxf, d, ⟨c⟩⟩ := exists_coordinateSystem_basicOpen hU hxU
  have := isNoetherianRing_sections (hU.basicOpen f)
  exact ⟨_, (X.left.basicOpen_le f).trans hUV, hxf, hU.basicOpen f,
    LanglandsStatement.isNoetherianRing_differentialOperatorsOn _ (hU.basicOpen f) c⟩

/-- On an affine open with left Noetherian ring of differential operators finitely many relations
between given sections of a quasi-coherent `D_X`-module generate all relations. -/
theorem exists_locallyPresent (hM : isQuasicoherentDModule X M) (hV : IsAffineOpen V)
    [IsNoetherianRing ((differentialOperatorSheaf X).obj.obj (op V))]
    (s : Fin n → M.val.obj (op V)) :
    ∃ (m : ℕ) (r : Fin m → Fin n → (differentialOperatorSheaf X).obj.obj (op V)),
      LocallyPresent s r := by
  obtain ⟨m, r, hr, hr'⟩ := exists_relations s
  refine ⟨m, r, hr, fun W g a ha =>
    exists_covering_sieve (fun T T' h l ⟨b, hb⟩ => ?_) fun x hx => ?_⟩
  · refine ⟨fun j => (differentialOperatorSheaf X).obj.map l.op (b j), fun i => ?_⟩
    rw [← map_map_apply, ← hb, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_map_apply, Category.assoc]
  · obtain ⟨f, hfW, hxf⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ (g.le hx)
    obtain ⟨w, t, hw, hwt⟩ := exists_relation_lift hM hV s f
      (fun i => (differentialOperatorSheaf X).obj.map (homOfLE hfW).op (a i)) (by
        have := congrArg (restr (homOfLE hfW)) ha
        simp only [restr_sum_smul, restr_zero, restr_restr] at this
        exact this)
    obtain ⟨c, hc⟩ := hr' w hw
    refine ⟨_, homOfLE hfW, hxf, fun j => t *
      (differentialOperatorSheaf X).obj.map (homOfLE (X.left.basicOpen_le f)).op (c j), fun i => ?_⟩
    rw [hwt, ← hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
    rfl

omit [CharZero k] [Smooth X.hom] in
/-- A section over a basic open is a multiple of a restriction. -/
theorem exists_smul_restr_eq (hM : isQuasicoherentDModule X M) (hV : IsAffineOpen V)
    (g : Γ(X.left, V)) (y : M.val.obj (op (X.left.basicOpen g))) :
    ∃ (v : (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen g))) (t : M.val.obj (op V)),
      v • restr (homOfLE (X.left.basicOpen_le g)) t = y := by
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hV g y
  obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hV g j
  have hy : mulOn X (X.left.basicOpen g) v • restrictModule X M (X.left.basicOpen_le g) t = y := by
    rw [ht, mulOn_smul_smul, hv, map_one, one_smul]
  exact ⟨_, t, hy⟩

omit [CharZero k] [Smooth X.hom] in
/-- Generators of the module of sections over an affine open generate locally. -/
theorem exists_locallyGenerate (hM : isQuasicoherentDModule X M) (hV : IsAffineOpen V)
    [Module.Finite ((differentialOperatorSheaf X).obj.obj (op V)) (M.val.obj (op V))] :
    ∃ (n : ℕ) (s : Fin n → M.val.obj (op V)), LocallyGenerate s := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin
    (R := (differentialOperatorSheaf X).obj.obj (op V)) (M := M.val.obj (op V))
  refine ⟨n, s, fun W g m => exists_covering_sieve (fun T T' h l ⟨b, hb⟩ => ?_) fun x hx => ?_⟩
  · refine ⟨fun j => (differentialOperatorSheaf X).obj.map l.op (b j), ?_⟩
    rw [← restr_restr, ← hb, restr_sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [restr_restr, Category.assoc]
  · obtain ⟨f, hfW, hxf⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ (g.le hx)
    obtain ⟨v, t, ht⟩ := exists_smul_restr_eq hM hV f (restr (homOfLE hfW) m)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hs ▸ Submodule.mem_top : t ∈ Submodule.span _ (Set.range s))
    refine ⟨_, homOfLE hfW, hxf, fun i => v *
      (differentialOperatorSheaf X).obj.map (homOfLE (X.left.basicOpen_le f)).op (c i), ?_⟩
    rw [← ht, ← hc, restr_sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

/-- A coherent `D_X`-module is a coherent module over the sheaf of rings `D_X`. -/
theorem IsCoherentDModule.isCoherentSheaf (hM : IsCoherentDModule M) : M.IsCoherentSheaf := by
  refine isCoherentSheaf_of_locallyPresent (isFiniteType_iff.2 fun Y => exists_covering_sieve
    (fun _ _ _ l ⟨n, s, hs⟩ => ⟨n, _, hs.restr l⟩) fun x hx => ?_) fun Y n s =>
      exists_covering_sieve (fun _ _ f l ⟨m, r, hr⟩ => ?_) fun x hx => ?_
  · obtain ⟨U, hU, hxU, hUY⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hx
    have : Module.Finite ((differentialOperatorSheaf X).obj.obj (op U)) (M.val.obj (op U)) :=
      hM.finite hU
    exact ⟨U, homOfLE hUY, hxU, exists_locallyGenerate hM.1 hU⟩
  · have := hr.restr l
    simp only [restr_restr] at this
    exact ⟨m, _, this⟩
  · obtain ⟨W, hWY, hxW, hW, _⟩ := exists_isNoetherianRing_operators hx
    exact ⟨W, homOfLE hWY, hxW, exists_locallyPresent hM.1 hW _⟩

end ClassicalLanglands
