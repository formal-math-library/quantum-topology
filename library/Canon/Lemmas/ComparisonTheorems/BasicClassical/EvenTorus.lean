/-
A Cartan subalgebra of the semisimple part of the even part of a Lie superalgebra.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.CartanDiagonal
import Canon.Lemmas.LieSuper.Kac.WeightPairing
import Canon.Lemmas.LieSuper.Kac.EvenPart
import Mathlib.Algebra.Lie.CartanExists

/-!
# A torus in a reductive even part

Let `g` be a finite-dimensional Lie superalgebra over an algebraically closed field of
characteristic zero whose even part is a reductive Lie algebra: its radical is its centre.  Then
the even part is the direct sum of its centre and its derived algebra, which is semisimple, and a
Cartan subalgebra `T` of the derived algebra acts diagonally on `g`.

## Main definitions

* `ComparisonTheorems.BasicClassical.evenCenter g`: the centre of the even part.
* `ComparisonTheorems.BasicClassical.IsEvenTorus g T`: the properties of `T` that are used: it lies in
  the derived algebra of the even part, is commutative and acts diagonally on `g`, its centraliser
  in the even part is the sum of `T` and the centre, and the even weight spaces for non-zero weights
  are lines, with `sl₂`-triples.

## Main results

* `ComparisonTheorems.BasicClassical.exists_isEvenTorus`: existence of `T`.
* `ComparisonTheorems.BasicClassical.exists_eq_add_of_mem_part_zero`: the even part is the sum of its
  centre and its derived algebra.
-/

open LieModule LieSuperalgebraB

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- The **centre of the even part** of a Lie superalgebra: the even elements that commute with
every even element. -/
def evenCenter (g : LieSuperalgebraB K L) : Submodule K L where
  carrier := {c | c ∈ g.part 0 ∧ ∀ a ∈ g.part 0, g.bracket c a = 0}
  add_mem' := fun {c d} hc hd => ⟨add_mem hc.1 hd.1, fun a ha => by
    rw [map_add, LinearMap.add_apply, hc.2 a ha, hd.2 a ha, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun a _ => by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun r c hc => ⟨Submodule.smul_mem _ _ hc.1, fun a ha => by
    rw [map_smul, LinearMap.smul_apply, hc.2 a ha, smul_zero]⟩

/-- A subspace `T` of a Lie superalgebra `g` is an **even torus** if it behaves like a Cartan
subalgebra of the derived algebra of a reductive even part. -/
structure IsEvenTorus [CharZero K] (g : LieSuperalgebraB K L) (T : Submodule K L) : Prop where
  /-- The subspace lies in the derived algebra of the even part. -/
  exists_eq_coe : ∀ t ∈ T, ∃ d : LieAlgebra.derivedSeries K (g.part 0) 1, t = ((d : g.part 0) : L)
  /-- The subspace is commutative. -/
  bracket_eq_zero : ∀ x ∈ T, ∀ y ∈ T, g.bracket x y = 0
  /-- The subspace acts diagonally. -/
  iSup_weightSpace : ⨆ α : Module.Dual K T, g.weightSpace T α = ⊤
  /-- The even vectors of weight zero are the sums of an element of the subspace and a central
  element of the even part. -/
  exists_eq_add : ∀ a ∈ g.part 0, a ∈ g.weightSpace T 0 →
    ∃ t ∈ T, ∃ c ∈ evenCenter g, a = t + c
  /-- The even weight space of a non-zero weight is at most a line. -/
  exists_eq_smul : ∀ α : Module.Dual K T, α ≠ 0 → ∀ v ∈ g.part 0, v ∈ g.weightSpace T α → v ≠ 0 →
    ∀ w ∈ g.part 0, w ∈ g.weightSpace T α → ∃ r : K, w = r • v
  /-- An even vector of non-zero weight is the first vector of an `sl₂`-triple. -/
  exists_triple : ∀ α : Module.Dual K T, α ≠ 0 → ∀ e ∈ g.part 0, e ∈ g.weightSpace T α → e ≠ 0 →
    ∃ f ∈ g.part 0, f ∈ g.weightSpace T (-α) ∧ ∃ h : T, g.bracket e f = h ∧ α h = 2

/-- An even torus is even. -/
theorem IsEvenTorus.le_part_zero [CharZero K] {g : LieSuperalgebraB K L} {T : Submodule K L}
    (hT : IsEvenTorus g T) : T ≤ g.part 0 := by
  intro t ht
  obtain ⟨d, rfl⟩ := hT.exists_eq_coe t ht
  exact (d : g.part 0).2

section Reductive

variable [CharZero K] [FiniteDimensional K L] (g : LieSuperalgebraB K L)
  [hg : LieAlgebra.HasCentralRadical K (g.part 0)]

/-- The derived algebra of a reductive even part has non-degenerate Killing form. -/
instance isKilling_derivedSeries :
    LieAlgebra.IsKilling K (LieAlgebra.derivedSeries K (g.part 0) 1) := by
  have := LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hg.radical_eq_center
  infer_instance

omit [FiniteDimensional K L] hg in
/-- An element of the centre of the Lie algebra `g.part 0` lies in the centre of the even part. -/
theorem coe_mem_evenCenter {c : g.part 0} (hc : c ∈ LieAlgebra.center K (g.part 0)) :
    (c : L) ∈ evenCenter g := by
  refine ⟨c.2, fun a ha => ?_⟩
  have h1 := (LieModule.mem_maxTrivSubmodule K (g.part 0) (g.part 0) c).1 hc ⟨a, ha⟩
  have h2 : g.bracket a (c : L) = 0 := congrArg Subtype.val h1
  rw [g.bracket_eq_neg_of_mem_part_zero c.2, h2, neg_zero]

/-- A reductive even part is the sum of its centre and its derived algebra. -/
theorem exists_eq_add_of_mem_part_zero (a : g.part 0) : ∃ c ∈ LieAlgebra.center K (g.part 0),
    ∃ d ∈ LieAlgebra.derivedSeries K (g.part 0) 1, a = c + d := by
  have h := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hg.radical_eq_center
  obtain ⟨c, hc, d, hd, h1⟩ := (LieSubmodule.mem_sup _ _ a).1
    (h.sup_eq_top ▸ LieSubmodule.mem_top a)
  exact ⟨c, hc, d, hd, h1.symm⟩

variable [IsAlgClosed K]

/-- A Lie superalgebra with reductive even part has an even torus: a Cartan subalgebra of the
derived algebra of the even part. -/
theorem exists_isEvenTorus : ∃ T : Submodule K L, IsEvenTorus g T := by
  let s : LieIdeal K (g.part 0) := LieAlgebra.derivedSeries K (g.part 0) 1
  obtain ⟨a, ha⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K s
  set H : LieSubalgebra K s := LieSubalgebra.engel K a
  let f : H →ₗ[K] L :=
    { toFun := fun h => (((h : s) : g.part 0) : L)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (Subtype.ext (Subtype.ext hxy))
  let e : H ≃ₗ[K] LinearMap.range f := LinearEquiv.ofInjective f hf
  have he : ∀ x : LinearMap.range f, (x : L) = f (e.symm x) := by
    intro x
    conv_lhs => rw [← e.apply_symm_apply x]
    rfl
  have hT : ∀ x : LinearMap.range f, (x : L) ∈ g.part 0 := by
    rintro ⟨_, h, rfl⟩
    exact (((h : s) : g.part 0)).2
  -- the weight spaces in terms of the Cartan subalgebra
  have hw : ∀ (α : Module.Dual K (LinearMap.range f)) (v : L),
      v ∈ g.weightSpace (LinearMap.range f) α ↔ ∀ h : H, g.bracket (f h) v = α (e h) • v := by
    intro α v
    constructor
    · exact fun hv h => hv (e h)
    · intro hv x
      have h1 := hv (e.symm x)
      rwa [e.apply_symm_apply, ← he x] at h1
  have hcs : ∀ c ∈ LieAlgebra.center K (g.part 0), c ∈ s → c = 0 := by
    intro c hc hcs
    have h := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hg.radical_eq_center
    have h1 : c ∈ LieAlgebra.center K (g.part 0) ⊓ s := ⟨hc, hcs⟩
    rw [h.inf_eq_bot] at h1
    simpa using h1
  -- even vectors of non-zero weight are root vectors of the derived algebra
  have hroot : ∀ α : Module.Dual K (LinearMap.range f), α ≠ 0 → ∀ v ∈ g.part 0,
      v ∈ g.weightSpace (LinearMap.range f) α →
      ∃ d : s, v = ((d : g.part 0) : L) ∧ d ∈ LieAlgebra.rootSpace H (fun h => α (e h)) := by
    intro α hα v hv hvα
    obtain ⟨c, hc, d, hd, hcd⟩ := exists_eq_add_of_mem_part_zero g ⟨v, hv⟩
    have hc0 : c = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, α t ≠ 0 := by
        by_contra hne
        push Not at hne
        exact hα (LinearMap.ext hne)
      have h1 : ⁅(⟨t, hT t⟩ : g.part 0), d⁆ = α t • c + α t • d := by
        have h2 := hvα t
        have h3 : (⟨v, hv⟩ : g.part 0) = c + d := hcd
        have h4 : ⁅(⟨t, hT t⟩ : g.part 0), (⟨v, hv⟩ : g.part 0)⁆ = α t • (⟨v, hv⟩ : g.part 0) :=
          Subtype.ext h2
        rw [h3, lie_add, (LieModule.mem_maxTrivSubmodule K (g.part 0) (g.part 0) c).1 hc, zero_add,
          smul_add] at h4
        exact h4
      have h5 : α t • c ∈ s := by
        rw [← add_sub_cancel_right (α t • c) (α t • d), ← h1]
        exact s.sub_mem (s.lie_mem hd) (s.smul_mem _ hd)
      have h6 := hcs _ ((LieAlgebra.center K (g.part 0)).smul_mem _ hc) h5
      exact (smul_eq_zero.mp h6).resolve_left ht
    subst hc0
    rw [zero_add] at hcd
    have hvd : v = (d : L) := congrArg Subtype.val hcd
    refine ⟨⟨d, hd⟩, hvd, ?_⟩
    refine LieModule.weightSpace_le_genWeightSpace s _ ?_
    rw [LieModule.mem_weightSpace]
    intro h
    have h6 := (hw α v).1 hvα h
    rw [hvd] at h6
    exact Subtype.ext (Subtype.ext h6)
  -- the root spaces are lines
  have hline : ∀ α : Module.Dual K (LinearMap.range f), α ≠ 0 → ∀ d d' : s, d ≠ 0 →
      d ∈ LieAlgebra.rootSpace H (fun h => α (e h)) →
      d' ∈ LieAlgebra.rootSpace H (fun h => α (e h)) → ∃ r : K, d' = r • d := by
    intro α hα d d' hd0 hd hd'
    let β : Weight K H s := ⟨fun h => α (e h), fun hbot => hd0 (by
      have h1 : d ∈ (⊥ : LieSubmodule K H s) := hbot ▸ hd
      simpa using h1)⟩
    have hβ : β.IsNonZero := fun h0 => hα (by
      refine LinearMap.ext fun x => ?_
      have h1 := congrFun h0 (e.symm x)
      change α (e (e.symm x)) = 0 at h1
      rwa [e.apply_symm_apply] at h1)
    have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one β hβ
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨d, hd⟩ : LieAlgebra.rootSpace H β)
      (fun h2 => hd0 (congrArg Subtype.val h2))).1 h1 ⟨d', hd'⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  refine ⟨LinearMap.range f, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨h, rfl⟩
    exact ⟨(h : s), rfl⟩
  · rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
    exact congrArg (fun n : H => f n) (trivial_lie_zero H H h₁ h₂)
  · rw [eq_top_iff, ← LieAlgebra.IsKilling.iSup_weightSpace_eq_top H L]
    refine iSup_le fun χ => le_trans ?_
      (le_iSup _ ((χ : H →ₗ[K] K) ∘ₗ (e.symm : LinearMap.range f →ₗ[K] H)))
    intro v hv
    rw [hw]
    intro h
    have h1 : g.bracket (f h) v = χ h • v := (LieModule.mem_weightSpace (M := L) χ v).1 hv h
    change g.bracket (f h) v = χ (e.symm (e h)) • v
    rw [e.symm_apply_apply, h1]
  · intro a ha ha0
    obtain ⟨c, hc, d, hd, hcd⟩ := exists_eq_add_of_mem_part_zero g ⟨a, ha⟩
    have hdH : (⟨d, hd⟩ : s) ∈ H := by
      have h1 : (⟨d, hd⟩ : s) ∈ LieAlgebra.rootSpace H (0 : H → K) := by
        refine LieModule.weightSpace_le_genWeightSpace s _ ?_
        rw [LieModule.mem_weightSpace]
        intro h
        have h2 := (hw 0 a).1 ha0 h
        have h4 : ⁅((h : s) : g.part 0), (⟨a, ha⟩ : g.part 0)⁆ = 0 :=
          Subtype.ext (by rw [LinearMap.zero_apply, zero_smul] at h2; exact h2)
        rw [hcd, lie_add, (LieModule.mem_maxTrivSubmodule K (g.part 0) (g.part 0) c).1 hc,
          zero_add] at h4
        rw [Pi.zero_apply, zero_smul]
        exact Subtype.ext h4
      rw [LieAlgebra.rootSpace_zero_eq K s H] at h1
      exact h1
    refine ⟨f ⟨⟨d, hd⟩, hdH⟩, ⟨_, rfl⟩, c, coe_mem_evenCenter g hc, ?_⟩
    have h3 : a = (c : L) + (d : L) := congrArg Subtype.val hcd
    rw [h3, add_comm]
    rfl
  · intro α hα v hv hvα hv0 w hw hwα
    obtain ⟨d, hd, hdα⟩ := hroot α hα v hv hvα
    obtain ⟨d', hd', hdα'⟩ := hroot α hα w hw hwα
    obtain ⟨r, hr⟩ := hline α hα d d' (fun h0 => hv0 (by rw [hd, h0]; rfl)) hdα hdα'
    exact ⟨r, by rw [hd', hr, hd]; rfl⟩
  · intro α hα v hv hvα hv0
    obtain ⟨d, hd, hdα⟩ := hroot α hα v hv hvα
    have hd0 : d ≠ 0 := fun h0 => hv0 (by rw [hd, h0]; rfl)
    obtain ⟨β, hβα⟩ : ∃ β : Weight K H s, ∀ h, β h = α (e h) :=
      ⟨⟨fun h => α (e h), fun hbot => hd0 (by
        have h1 : d ∈ (⊥ : LieSubmodule K H s) := hbot ▸ hdα
        simpa using h1)⟩, fun h => rfl⟩
    have hβ' : (fun h => α (e h)) = β := funext fun h => (hβα h).symm
    have hβ : β.IsNonZero := fun h0 => hα (by
      refine LinearMap.ext fun x => ?_
      have h1 := congrFun h0 (e.symm x)
      rw [hβα, e.apply_symm_apply] at h1
      exact h1)
    obtain ⟨t, e', f', ht, he', hf'⟩ :=
      LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hβ
    obtain ⟨r, hr⟩ := hline α hα d e' hd0 hdα (hβ' ▸ he')
    have htc := ht.h_eq_coroot hβ he' hf'
    refine ⟨r • (f' : L), Submodule.smul_mem _ _ (f' : g.part 0).2, Submodule.smul_mem _ _ ?_,
      e (LieAlgebra.IsKilling.coroot β), ?_, ?_⟩
    · rw [hw]
      intro h
      have h1 := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hf' h
      rw [LinearMap.neg_apply, ← hβα]
      exact congrArg (fun n : s => ((n : g.part 0) : L)) h1
    · have h1 : ⁅r • d, f'⁆ = (LieAlgebra.IsKilling.coroot β : s) := by
        rw [← hr, ht.lie_e_f, htc]
      rw [hd, map_smul, ← LinearMap.smul_apply, ← map_smul]
      exact congrArg (fun n : s => ((n : g.part 0) : L)) h1
    · rw [← hβα, LieAlgebra.IsKilling.root_apply_coroot hβ]

end Reductive

end ComparisonTheorems.BasicClassical
