/-
The suspension of p-DG modules.
-/
import Canon.Algebra.PDG.Cone
import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Lemmas.PDG.Homotopy
import Mathlib.LinearAlgebra.Pi

/-!
# The suspension of p-DG modules

The suspension `M[1]` of a p-DG module is the cokernel of the embedding `M → H ⊗ M`.  It is the
cone of `M → 0`, it respects homotopies and quasi-isomorphisms, and so it acts on the derived
category.

## Main definitions

* `PDG.Mod.suspension M`: the suspension `M[1]`.
* `PDG.DerivedCategory.suspension A`: the suspension on the derived category.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {M N P : Mod A}

/-- The zero p-DG module. -/
def zero (A : Alg k p δ) : Mod A where
  carrier := PUnit
  grading _ := ⊥
  d := 0
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun _ => disjoint_bot_left) (Subsingleton.elim _ _)
  smul_mem _ _ _ _ _ _ := by simp
  map_mem _ _ _ := by simp
  leibniz _ _ := Subsingleton.elim _ _
  pow_eq_zero := Subsingleton.elim _ _

instance : Subsingleton (zero A).carrier :=
  inferInstanceAs (Subsingleton PUnit)

variable [Fact p.Prime] [CharP k p]

/-- The suspension `M[1]` of a p-DG module: the quotient of `H ⊗ M` by the image of `M`, written
as the cone of `M → 0`, whose components are the `∂ⁱ ⊗ M`, `i < p - 1`.

See more: khovanov-qi-approach-categorification-some p.15
Convention: the source's `Ṽ_{p-2}{-p} ⊗ M` at `δ = 2`; component `i` has the degrees of `M` lowered by `(p - 1 - i) δ`. -/
def suspension (M : Mod A) : Mod A :=
  cone (0 : M ⟶ zero A)

/-- A map on each component of a suspension, as a linear function of the map. -/
def suspensionLift (M N : Mod A) :
    (M.carrier →ₗ[k] N.carrier) →ₗ[k]
      ((suspension M).carrier →ₗ[k] (suspension N).carrier) where
  toFun g := (0 : (zero A).carrier →ₗ[k] (zero A).carrier).prodMap (g.compLeft (Fin (p - 1)))
  map_add' _ _ := LinearMap.ext fun _ =>
    Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl
  map_smul' _ _ := LinearMap.ext fun _ =>
    Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl

/-- The suspension of a morphism, the morphism on each component. -/
def suspensionMap (f : M ⟶ N) : suspension M ⟶ suspension N where
  toLinearMap := (0 : (zero A).carrier →ₗ[A.carrier] (zero A).carrier).prodMap
    (f.toLinearMap.compLeft (Fin (p - 1)))
  map_mem _ _ hx := Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun i hi =>
    f.map_mem _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 i hi)⟩
  map_d x := by
    refine Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) (funext fun i => ?_)
    change f.toLinearMap (M.d (x.2 i) + if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) =
      N.d (f.toLinearMap (x.2 i)) +
        if _ : (i : ℕ) = 0 then 0 else f.toLinearMap (x.2 ⟨i - 1, by omega⟩)
    rw [map_add, f.map_d]
    split_ifs <;> simp

/-- The suspension of p-DG modules as a functor. -/
def suspensionFunctor (A : Alg k p δ) : Mod A ⥤ Mod A where
  obj := suspension
  map f := suspensionMap f
  map_id _ := hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl
  map_comp _ _ := hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl

/-- A homotopy over the ground ring, applied on each component, is one on the suspensions. -/
theorem suspensionLift_homotopy {h : M.carrier →ₗ[k] N.carrier}
    (hh : ∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i - ((p : ℤ) - 1) * δ)) :
    (∀ e, ∀ x ∈ (suspension M).grading e,
        suspensionLift M N h x ∈ (suspension N).grading (e - ((p : ℤ) - 1) * δ)) ∧
      ∀ x : (suspension M).carrier, ∀ i : Fin (p - 1),
        (∑ j ∈ Finset.range p, ((suspension N).d ^ j)
          (suspensionLift M N h (((suspension M).d ^ (p - 1 - j)) x))).2 i =
            ∑ j ∈ Finset.range p, (N.d ^ j) (h ((M.d ^ (p - 1 - j)) (x.2 i))) := by
  refine ⟨fun e x hx => Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun i hi => ?_⟩,
    fun x i => ?_⟩
  · have := hh _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 i hi)
    rwa [← sub_add_eq_add_sub] at this
  have key := LinearMap.congr_fun (PComplex.map_sum_homotopy M.d N.d Fact.out
    (CharP.cast_eq_zero k p) (suspension M).d (suspension N).d (suspensionLift M N) (fun g => ?_) h) x
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply] at key
    rw [← Finset.sum_range_reflect, ← Finset.sum_range_reflect (fun j => (N.d ^ j) _)]
    have hr : ∀ j ∈ Finset.range p, p - 1 - (p - 1 - j) = j := fun j hj => by
      have := Finset.mem_range.1 hj
      omega
    refine (congrArg (fun y : (suspension N).carrier => y.2 i)
      ((Finset.sum_congr rfl fun j hj => ?_).trans key.symm)).trans ?_
    · rw [hr j hj]
    change ((∑ j ∈ Finset.range p, (N.d ^ (p - 1 - j)).comp (h.comp (M.d ^ j))) (x.2 i)) = _
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun j hj => by rw [hr j hj]
  · refine LinearMap.ext fun y => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _)
      (funext fun l => ?_)
    change N.d (g (y.2 l)) - g (M.d (y.2 l)) =
      (N.d (g (y.2 l)) + if _ : (l : ℕ) = 0 then 0 else g (y.2 ⟨l - 1, by omega⟩)) -
        g (M.d (y.2 l) + if _ : (l : ℕ) = 0 then 0 else y.2 ⟨l - 1, by omega⟩)
    rw [map_add]
    split_ifs <;> simp

/-- Null-homotopic maps over the ground ring have null-homotopic suspensions. -/
theorem isNullHomotopic_suspension {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic k (M := M) (N := N) f)
    {F : (suspension M).carrier → (suspension N).carrier} (hF : ∀ x i, (F x).2 i = f (x.2 i)) :
    IsNullHomotopic k (M := suspension M) (N := suspension N) F := by
  obtain ⟨h, hh, he⟩ := hf
  obtain ⟨h₁, h₂⟩ := suspensionLift_homotopy hh
  exact ⟨suspensionLift M N h, h₁, fun x => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _)
    (funext fun i => ((hF x i).trans (he _)).trans (h₂ x i).symm)⟩

/-- Homotopic morphisms have homotopic suspensions. -/
theorem homotopic_suspensionMap {f g : M ⟶ N} (h : homotopic A f g) :
    homotopic A (suspensionMap f) (suspensionMap g) := by
  obtain ⟨H, hH, he⟩ := h
  obtain ⟨h₁, h₂⟩ := suspensionLift_homotopy (h := H.restrictScalars k) hH
  exact ⟨(0 : (zero A).carrier →ₗ[A.carrier] (zero A).carrier).prodMap
      (H.compLeft (Fin (p - 1))), h₁,
    fun x => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _)
      (funext fun i => (he (x.2 i)).trans (h₂ x i).symm)⟩

/-- The suspension of a quasi-isomorphism is one. -/
theorem isQuasiIso_suspensionMap {f : M ⟶ N} (hf : IsQuasiIso f) :
    IsQuasiIso (suspensionMap f) := by
  obtain ⟨g, hg, hgd, hl, hr⟩ := hf
  refine ⟨suspensionLift N M g, fun e x hx => Submodule.mem_prod.2
    ⟨zero_mem _, Submodule.mem_pi.2 fun i hi => hg _ _
      (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 i hi)⟩,
    fun x => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) (funext fun i => ?_),
    isNullHomotopic_suspension hl fun _ _ => rfl, isNullHomotopic_suspension hr fun _ _ => rfl⟩
  change g (N.d (x.2 i) + if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) =
    M.d (g (x.2 i)) + if _ : (i : ℕ) = 0 then 0 else g (x.2 ⟨i - 1, by omega⟩)
  rw [map_add, hgd]
  split_ifs <;> simp

end Mod

variable [Fact p.Prime] [CharP k p]

/-- The suspension on the homotopy category. -/
def HomotopyCategory.suspension (A : Alg k p δ) : HomotopyCategory A ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift _ (Mod.suspensionFunctor A ⋙ toHomotopy A)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (Mod.homotopic_suspensionMap h)

/-- The suspension `[1]` on the derived category, induced by that of p-DG modules.

See more: khovanov-qi-approach-categorification-some p.17
See more: khovanov-qi-approach-categorification-some p.15 -/
def DerivedCategory.suspension (A : Alg k p δ) : DerivedCategory A ⥤ DerivedCategory A :=
  Localization.Construction.lift (HomotopyCategory.suspension A ⋙ derivedQ A)
    fun _ _ _ ⟨f, hf, he⟩ => he ▸ Localization.inverts (derivedQ A) (quasiIso A)
      ((toHomotopy A).map (Mod.suspensionMap f))
      ⟨Mod.suspensionMap f, Mod.isQuasiIso_suspensionMap hf, rfl⟩

end PDG
