/-
Tests for homogeneous chain maps.
-/
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.ClarkMorrisonWalker.Discs
import Mathlib.Algebra.Homology.Additive

/-!
# Tests for homogeneous chain maps

The disc from the empty smoothing shifted by `k` to a circle shifted by `k'` is homogeneous of
degree `1 + k' - k` alone, the two maps of delooping are homogeneous of degree zero, identities are
of degree zero and degrees add under composition; the disc alone in any height is tested too.
-/

namespace ClarkMorrisonWalker.HomogeneousTest

open CategoryTheory Discs

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Smoothings side by side in height zero, with no differential. -/
noncomputable def flat {ι : Type} [Fintype ι] (S : ι → DisorientedSmoothing) :
    CochainComplex (Mat_ (DisCob R ω)) ℤ where
  X r := ⟨{_i : ι // r = 0}, fun i => DisCob.of (S i.1)⟩
  d _ _ := 0

/-- A matrix of morphisms as a chain map. -/
noncomputable def flatMap {ι κ : Type} [Fintype ι] [Fintype κ] {S : ι → DisorientedSmoothing}
    {T : κ → DisorientedSmoothing} (g : ∀ i j, (DisCob.of (S i) : DisCob R ω) ⟶ DisCob.of (T j)) :
    (flat S : CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶ flat T where
  f _ := fun p q => g p.1 q.1
  comm' _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm

/-- A matrix in height zero is judged entry by entry. -/
theorem isHomogeneous_flatMap {ι κ : Type} [Fintype ι] [Fintype κ]
    {S : ι → DisorientedSmoothing} {T : κ → DisorientedSmoothing}
    (g : ∀ i j, (DisCob.of (S i) : DisCob R ω) ⟶ DisCob.of (T j)) (s : ι → ℤ) (t : κ → ℤ) (n : ℤ) :
    IsHomogeneous (flatMap g) (fun _ p => s p.1) (fun _ q => t q.1) n ↔
      ∀ i j, g i j ∈ DisCob.ofDegree R ω (n + s i - t j) (S i) (T j) :=
  ⟨fun h i j => h 0 ⟨i, rfl⟩ ⟨j, rfl⟩, fun h _ p q => h p.1 q.1⟩

/-- The map of one disc from the empty smoothing to a circle. -/
noncomputable def cupMap :
    (flat fun _ : Unit => DisorientedSmoothing.empty : CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶
      flat fun _ : Unit => circle :=
  flatMap fun _ _ => cupClass 0

/-- The disc from the empty smoothing shifted by `k` to the circle shifted by `k'` has the Euler
characteristic plus the shift of the target less that of the source as degree, and no other. -/
theorem isHomogeneous_cupMap_iff [Algebra R (ZMod 2)] (k k' n : ℤ) :
    IsHomogeneous (cupMap : (flat fun _ : Unit => DisorientedSmoothing.empty :
        CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶ _) (fun _ _ => k) (fun _ _ => k') n ↔
      n = 1 + k' - k := by
  refine (isHomogeneous_flatMap (fun _ _ => cupClass 0) (fun _ => k) (fun _ => k') n).trans
    ⟨fun h => ?_, fun h _ _ => ?_⟩
  · by_contra hne
    exact cupClass_notMem zero_le_one (by push_cast; omega) (h () ())
  · have := cupClass_mem (R := R) (ω := ω) 0
    convert this using 2
    push_cast; omega

/-- The circle as one summand. -/
noncomputable abbrev oneCircle : CochainComplex (Mat_ (DisCob R ω)) ℤ :=
  flat fun _ : Unit => circle

/-- Two empty smoothings. -/
noncomputable abbrev twoEmpty : CochainComplex (Mat_ (DisCob R ω)) ℤ :=
  flat fun _ : Bool => DisorientedSmoothing.empty

/-- The shifts `q` and `q⁻¹` of the two empty smoothings of delooping. -/
def deloopShift (b : Bool) : ℤ := cond b 1 (-1)

/-- From the circle: the dotted cap to `q ∅` and the cap to `q⁻¹ ∅`. -/
noncomputable def deloop : (oneCircle : CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶ twoEmpty :=
  flatMap fun _ b => DisCob.ofSurface (cap (cond b 1 0))

/-- To the circle: the cup from `q ∅` and the dotted cup from `q⁻¹ ∅`. -/
noncomputable def reloop : (twoEmpty : CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶ oneCircle :=
  flatMap fun b _ => cupClass (cond b 0 1)

/-- The two matrices of delooping have degree zero once the shifts are taken into account. -/
theorem isHomogeneous_deloop :
    IsHomogeneous (deloop (R := R) (ω := ω)) (fun _ _ => 0) (fun _ q => deloopShift q.1) 0 ∧
      IsHomogeneous (reloop (R := R) (ω := ω)) (fun _ p => deloopShift p.1) (fun _ _ => 0) 0 := by
  constructor
  · refine (isHomogeneous_flatMap _ (fun _ => 0) deloopShift 0).2 fun _ b => ?_
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [degree_cap]
    cases b <;> rfl
  · refine (isHomogeneous_flatMap _ deloopShift (fun _ => 0) 0).2 fun b _ => ?_
    have := cupClass_mem (R := R) (ω := ω) (cond b 0 1)
    cases b <;> exact this

/-- Without the shifts the map back of delooping is homogeneous of no degree. -/
theorem not_isHomogeneous_reloop_unshifted [Algebra R (ZMod 2)] (n : ℤ) :
    ¬ IsHomogeneous (reloop (R := R) (ω := ω)) (fun _ _ => 0) (fun _ _ => 0) n := fun h => by
  have h' := (isHomogeneous_flatMap _ (fun _ => 0) (fun _ => 0) n).1 h
  by_cases hn : n = 1
  · exact cupClass_notMem (d := 1) le_rfl (by push_cast; omega) (h' false ())
  · exact cupClass_notMem (d := 0) zero_le_one (by push_cast; omega) (h' true ())

/-- An identity is homogeneous of degree zero. -/
theorem isHomogeneous_id {C : CochainComplex (Mat_ (DisCob R ω)) ℤ} (s : ∀ r, (C.X r).ι → ℤ) :
    IsHomogeneous (𝟙 C) s s 0 := by
  intro r p q
  rw [HomologicalComplex.id_f]
  by_cases hpq : p = q
  · subst hpq
    rw [Mat_.id_apply_self, zero_add, sub_self]
    have h0 : (DisorientedCobordism.mk (DisorientedSurface.product
        (DisCob.smoothing ((C.X r).X p)))).degree = 0 := by
      show (DisorientedSurface.product _).eulerChar - 2 * ∑ᶠ _, (_ : ℤ) = 0
      rw [DisorientedSurface.eulerChar_product]
      refine (congrArg (fun k : ℤ => 0 - 2 * k) (finsum_eq_zero_of_forall_eq_zero fun x => ?_)).trans
        (by norm_num)
      rfl
    exact Submodule.subset_span ⟨_, h0, (DisCob.ofSurface_product (R := R) (ω := ω)).symm⟩
  · rw [Mat_.id_apply_of_ne _ _ _ hpq]
    exact Submodule.zero_mem _

/-- A composite of homogeneous maps is homogeneous of the sum of their degrees. -/
theorem isHomogeneous_comp {C C' C'' : CochainComplex (Mat_ (DisCob R ω)) ℤ} {φ : C ⟶ C'}
    {ψ : C' ⟶ C''} {s : ∀ r, (C.X r).ι → ℤ} {s' : ∀ r, (C'.X r).ι → ℤ}
    {s'' : ∀ r, (C''.X r).ι → ℤ} {n m : ℤ} (hφ : IsHomogeneous φ s s' n)
    (hψ : IsHomogeneous ψ s' s'' m) : IsHomogeneous (φ ≫ ψ) s s'' (n + m) := by
  intro r p q
  rw [HomologicalComplex.comp_f, Mat_.comp_apply]
  refine Submodule.sum_mem _ fun u _ => ?_
  have key : ∀ (S T U : DisorientedSmoothing) (a b : ℤ), a + b = n + m + s r p - s'' r q →
      ∀ x ∈ DisCob.ofDegree R ω a S T, ∀ y ∈ DisCob.ofDegree R ω b T U,
        x ≫ y ∈ DisCob.ofDegree R ω (n + m + s r p - s'' r q) S U := by
    intro S T U a b hab x hx y hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ hx hx' => rw [Preadditive.add_comp]; exact add_mem hx hx'
    | smul c x _ hx => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add y y' _ _ hy hy' => rw [Preadditive.comp_add]; exact add_mem hy hy'
      | smul c y _ hy => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c hy
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        exact Submodule.subset_span
          ⟨f.comp g, by rw [degree_comp, hf, hg, hab], DisCob.ofCobordism_comp f g⟩
  exact key _ _ _ (n + s r p - s' r u) (m + s' r u - s'' r q) (by ring) _ (hφ r p u) _ (hψ r u q)

/-- Homogeneous maps of one degree form a submodule. -/
theorem isHomogeneous_add {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ} {φ ψ : C ⟶ C'}
    {s : ∀ r, (C.X r).ι → ℤ} {s' : ∀ r, (C'.X r).ι → ℤ} {n : ℤ} (hφ : IsHomogeneous φ s s' n)
    (hψ : IsHomogeneous ψ s s' n) :
    IsHomogeneous (φ + ψ) s s' n ∧ IsHomogeneous (0 : C ⟶ C') s s' n := by
  refine ⟨fun r p q => ?_, fun _ _ _ => Submodule.zero_mem _⟩
  rw [HomologicalComplex.add_f_apply, Mat_.add_apply]
  exact add_mem (hφ r p q) (hψ r p q)

/-- One smoothing in height `h`, with no differential. -/
noncomputable def flatAt (h : ℤ) (S : DisorientedSmoothing) :
    CochainComplex (Mat_ (DisCob R ω)) ℤ where
  X r := ⟨{_i : Unit // r = h}, fun _ => DisCob.of S⟩
  d _ _ := 0

/-- The map of one disc in height `h`. -/
noncomputable def cupAt (h : ℤ) :
    (flatAt h DisorientedSmoothing.empty : CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶
      flatAt h circle where
  f _ := fun _ _ => cupClass 0
  comm' _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm

/-- Every height is judged: the disc alone in height `h` has degree one and no other. -/
theorem isHomogeneous_cupAt_iff [Algebra R (ZMod 2)] (h n : ℤ) :
    IsHomogeneous (cupAt (R := R) (ω := ω) h) (fun _ _ => 0) (fun _ _ => 0) n ↔ n = 1 := by
  refine ⟨fun H => ?_, fun hn r p q => ?_⟩
  · by_contra hne
    exact cupClass_notMem zero_le_one (by push_cast; omega) (H h ⟨(), rfl⟩ ⟨(), rfl⟩)
  · have := cupClass_mem (R := R) (ω := ω) 0
    subst hn
    exact this

end ClarkMorrisonWalker.HomogeneousTest
