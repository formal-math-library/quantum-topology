import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.HomologyElements
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Bounded complexes of comodules with finite-dimensional cohomology

A bounded complex of comodules with finite-dimensional cohomology contains a quasi-isomorphic
complex of finite-dimensional comodules, built from the top degree by means of the fact that
finitely many vectors lie in a finite-dimensional subcomodule.

## Main results

* `Comod.exists_finite_model`: the finite-dimensional subcomplex.
-/

open CategoryTheory Limits ZeroObject

universe u

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {A : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- Finitely many vectors of a comodule lie in a finite-dimensional subcomodule. -/
theorem exists_finite_mono_finset (M : Comod.{u, u, u} k A) (t : Finset M.carrier) :
    ∃ (S : Comod.{u, u, u} k A) (ι : S ⟶ M), Mono ι ∧ Module.Finite k ((forget k A).obj S) ∧
      ∀ x ∈ t, x ∈ LinearMap.range ((forget k A).map ι).hom := by
  classical
  suffices h : ∃ (S : Comod.{u, u, u} k A) (f : S ⟶ M), Module.Finite k ((forget k A).obj S) ∧
      ∀ x ∈ t, x ∈ LinearMap.range ((forget k A).map f).hom by
    obtain ⟨S, f, _, hf⟩ := h
    refine ⟨_, Abelian.image.ι f, inferInstance, Module.Finite.of_surjective _
      ((ModuleCat.epi_iff_surjective ((forget k A).map (Abelian.factorThruImage f))).1
        inferInstance), fun x hx => ?_⟩
    obtain ⟨v, rfl⟩ := hf x hx
    refine ⟨((forget k A).map (Abelian.factorThruImage f)).hom v, ?_⟩
    have e := congrArg (forget k A).map (Abelian.image.fac f)
    rw [Functor.map_comp] at e
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) v
  induction t using Finset.induction_on with
  | empty =>
    have := ModuleCat.subsingleton_of_isZero
      ((forget k A).map_isZero (isZero_zero (Comod.{u, u, u} k A)))
    exact ⟨0, 0, inferInstance, by simp⟩
  | insert x t _ ih =>
    obtain ⟨S, f, _, hf⟩ := ih
    obtain ⟨d, g, -, hg⟩ := exists_finite_mono_mem M x
    have : Module.Finite k ((forget k A).obj (coordComod d)) :=
      inferInstanceAs (Module.Finite k (Fin d.1 → k))
    have : PreservesBinaryBiproduct S (coordComod d) (forget k A) :=
      preservesBinaryBiproduct_of_preservesBiproduct _ _ _
    refine ⟨S ⊞ coordComod d, biprod.desc f g, Module.Finite.equiv
      ((forget k A).mapBiprod _ _ ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm, ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · obtain ⟨v, hv⟩ := hg
      refine ⟨((forget k A).map biprod.inr).hom v, ?_⟩
      have e := congrArg (forget k A).map (biprod.inr_desc f g)
      rw [Functor.map_comp] at e
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) v).trans hv
    · obtain ⟨v, hv⟩ := hf y hy
      refine ⟨((forget k A).map biprod.inl).hom v, ?_⟩
      have e := congrArg (forget k A).map (biprod.inl_desc f g)
      rw [Functor.map_comp] at e
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) v).trans hv

/-- One step down: a finite-dimensional subcomodule of the source which is sent into a given one
of the target, covers its part in the image, and contains given vectors of the kernel. -/
theorem exists_finite_step {M N S' : Comod.{u, u, u} k A} (f : M ⟶ N) (ι' : S' ⟶ N)
    [Module.Finite k ((forget k A).obj S')] (t : Finset ((forget k A).obj M))
    (ht : ∀ x ∈ t, ((forget k A).map f).hom x = 0) :
    ∃ (S : Comod.{u, u, u} k A) (ι : S ⟶ M), Mono ι ∧ Module.Finite k ((forget k A).obj S) ∧
      ι ≫ f ≫ cokernel.π ι' = 0 ∧
      (∀ x ∈ t, x ∈ LinearMap.range ((forget k A).map ι).hom) ∧
      LinearMap.range ((forget k A).map ι').hom ⊓ LinearMap.range ((forget k A).map f).hom ≤
        (LinearMap.range ((forget k A).map ι).hom).map ((forget k A).map f).hom := by
  classical
  let U := forget k A
  let g := f ≫ cokernel.π ι'
  have hex : ∀ x : U.obj M, (U.map g).hom x = 0 →
      ∃ p : U.obj (kernel g), (U.map (kernel.ι g)).hom p = x :=
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.Exact.map
      (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (kernel.condition g))
        (kernelIsKernel g)) U)
  have hg : ∀ x, (U.map f).hom x ∈ LinearMap.range (U.map ι').hom → (U.map g).hom x = 0 := by
    rintro x ⟨s, hs⟩
    have e : U.map ι' ≫ U.map (cokernel.π ι') = 0 := by
      rw [← U.map_comp, cokernel.condition, U.map_zero]
    rw [show U.map g = U.map f ≫ U.map (cokernel.π ι') from U.map_comp _ _]
    change (U.map (cokernel.π ι')).hom ((U.map f).hom x) = 0
    rw [← hs]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) s
  let p := LinearMap.range (U.map ι').hom ⊓ LinearMap.range (U.map f).hom
  have hp : p.FG := by
    change (LinearMap.range (U.map ι').hom ⊓ LinearMap.range (U.map f).hom).FG
    rw [← Submodule.map_comap_eq]
    exact (IsNoetherian.noetherian _).map _
  obtain ⟨T, hT⟩ := hp
  have hTp : ∀ y ∈ T, y ∈ p := fun y hy => hT ▸ Submodule.subset_span hy
  choose pre hpre using fun y : T => (hTp y y.2).2
  choose q₁ hq₁ using fun x : t => hex x (hg x (by rw [ht x x.2]; exact zero_mem _))
  choose q₂ hq₂ using fun y : T =>
    hex (pre y) (hg (pre y) (by rw [hpre]; exact (hTp y y.2).1))
  obtain ⟨S, j, hj, hS, hmem⟩ :=
    exists_finite_mono_finset (kernel g) (Finset.univ.image q₁ ∪ Finset.univ.image q₂)
  refine ⟨S, j ≫ kernel.ι g, inferInstance, hS, ?_, fun x hx => ?_, ?_⟩
  · rw [Category.assoc, kernel.condition, comp_zero]
  · obtain ⟨v, hv⟩ := hmem _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem q₁ (Finset.mem_univ ⟨x, hx⟩)))
    refine ⟨v, ?_⟩
    rw [show U.map (j ≫ kernel.ι g) = U.map j ≫ U.map (kernel.ι g) from U.map_comp _ _]
    exact ((congrArg (U.map (kernel.ι g)).hom hv).trans (hq₁ ⟨x, hx⟩) :)
  · change p ≤ _
    rw [← hT, Submodule.span_le]
    intro y hy
    obtain ⟨v, hv⟩ := hmem _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem q₂ (Finset.mem_univ ⟨y, hy⟩)))
    refine ⟨pre ⟨y, hy⟩, ⟨v, ?_⟩, hpre _⟩
    rw [show U.map (j ≫ kernel.ι g) = U.map j ≫ U.map (kernel.ι g) from U.map_comp _ _]
    exact ((congrArg (U.map (kernel.ι g)).hom hv).trans (hq₂ ⟨y, hy⟩) :)

/-- Finite-dimensional cohomology is spanned by finitely many cycles. -/
theorem exists_finite_cycles (L : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ)
    [Module.Finite k (L.homology i)] :
    ∃ t : Finset (L.X i), (∀ x ∈ t, (L.d i (i + 1)).hom x = 0) ∧
      ∀ x, (L.d i (i + 1)).hom x = 0 →
        ∃ w ∈ Submodule.span k (t : Set (L.X i)), ∃ y, x = w + (L.d (i - 1) i).hom y := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := k) (M := L.homology i)
  choose z hz using (ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance
  refine ⟨T.image fun h => (L.iCycles i).hom (z h), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hx
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.iCycles_d i (i + 1))) (z h)
  obtain ⟨c, rfl⟩ := CochainComplex.exists_iCycles_eq i x hx
  obtain ⟨w, hw, hwc⟩ : (L.homologyπ i).hom c ∈
      (Submodule.span k (z '' (T : Set (L.homology i)))).map (L.homologyπ i).hom := by
    have : (fun h => (L.homologyπ i).hom (z h)) = id := funext hz
    rw [Submodule.map_span, ← Set.image_comp]
    change _ ∈ Submodule.span k ((fun h => (L.homologyπ i).hom (z h)) '' _)
    rw [this, Set.image_id, hT]
    trivial
  obtain ⟨y, hy⟩ := CochainComplex.exists_toCycles_eq i (c - w)
    (by rw [map_sub, hwc, sub_self])
  refine ⟨(L.iCycles i).hom w, ?_, y, ?_⟩
  · rw [Finset.coe_image, ← Set.image_image (L.iCycles i).hom z]
    exact (Submodule.span_image (L.iCycles i).hom).ge ⟨w, hw, rfl⟩
  · have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_i (i - 1) i)) y
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hy, map_sub] at e
    rw [← e]
    abel

/-- The underlying differential. -/
abbrev dLinear (K : CochainComplex (Comod.{u, u, u} k A) ℤ) (i j : ℤ) :
    (forget k A).obj (K.X i) →ₗ[k] (forget k A).obj (K.X j) :=
  ((forget k A).map (K.d i j)).hom

/-- The underlying range of a map. -/
abbrev rangeLinear {M N : Comod.{u, u, u} k A} (f : M ⟶ N) :
    Submodule k ((forget k A).obj N) :=
  LinearMap.range ((forget k A).map f).hom

/-- The conditions on the subobjects in degrees `i` and `i + 1` of a complex which make them part
of a quasi-isomorphic subcomplex. -/
def IsGoodPair (K : CochainComplex (Comod.{u, u, u} k A) ℤ) (i : ℤ) {S S' : Comod.{u, u, u} k A}
    (ι : S ⟶ K.X i) (ι' : S' ⟶ K.X (i + 1)) : Prop :=
  ι ≫ K.d i (i + 1) ≫ cokernel.π ι' = 0 ∧
    LinearMap.ker (dLinear K i (i + 1)) ≤
      (LinearMap.ker (dLinear K i (i + 1)) ⊓ rangeLinear ι) ⊔ rangeLinear (K.d (i - 1) i) ∧
    rangeLinear ι' ⊓ rangeLinear (K.d i (i + 1)) ≤
      (rangeLinear ι).map (dLinear K i (i + 1))

/-- The conditions hold where the complex vanishes. -/
theorem isGoodPair_of_isZero (K : CochainComplex (Comod.{u, u, u} k A) ℤ) (i : ℤ)
    {S S' : Comod.{u, u, u} k A} (ι : S ⟶ K.X i) (ι' : S' ⟶ K.X (i + 1))
    (h : IsZero (K.X i)) : IsGoodPair K i ι ι' := by
  have := ModuleCat.subsingleton_of_isZero ((forget k A).map_isZero h)
  refine ⟨by rw [h.eq_of_src (K.d i (i + 1) ≫ _) 0, comp_zero], fun x _ => ?_, ?_⟩
  · rw [Subsingleton.elim x 0]
    exact zero_mem _
  · rintro y ⟨-, x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

/-- A subobject one degree further down. -/
theorem exists_isGoodPair (K : CochainComplex (Comod.{u, u, u} k A) ℤ) (i : ℤ)
    [Module.Finite k ((((forget k A).mapHomologicalComplex _).obj K).homology i)]
    {S' : Comod.{u, u, u} k A} (ι' : S' ⟶ K.X (i + 1))
    [Module.Finite k ((forget k A).obj S')] :
    ∃ (S : Comod.{u, u, u} k A) (ι : S ⟶ K.X i), Mono ι ∧
      Module.Finite k ((forget k A).obj S) ∧ IsGoodPair K i ι ι' := by
  obtain ⟨t, ht, ht'⟩ := exists_finite_cycles (((forget k A).mapHomologicalComplex _).obj K) i
  obtain ⟨S, ι, hι, hS, h₁, h₂, h₃⟩ := exists_finite_step (K.d i (i + 1)) ι' t ht
  refine ⟨S, ι, hι, hS, h₁, fun x hx => ?_, h₃⟩
  obtain ⟨w, hw, y, rfl⟩ := ht' x hx
  exact Submodule.add_mem_sup
    ((Submodule.span_le (p := LinearMap.ker (dLinear K i (i + 1)) ⊓ rangeLinear ι)).2
      (fun v hv => ⟨ht v hv, h₂ v hv⟩) hw) ⟨y, rfl⟩

/-- A subcomplex all of whose consecutive pairs satisfy the conditions is quasi-isomorphic. -/
theorem quasiIso_of_isGoodPair {K K' : CochainComplex (Comod.{u, u, u} k A) ℤ} (φ : K' ⟶ K)
    (mono : ∀ i, Mono (φ.f i)) (good : ∀ i, IsGoodPair K i (φ.f i) (φ.f (i + 1))) :
    QuasiIso φ := by
  let φ' := ((forget k A).mapHomologicalComplex (ComplexShape.up ℤ)).map φ
  have hinj : ∀ i, Function.Injective ((forget k A).map (φ.f i)).hom := fun i =>
    have := mono i
    (ModuleCat.mono_iff_injective ((forget k A).map (φ.f i))).1 inferInstance
  have hcomm : ∀ i j x, ((forget k A).map (φ.f j)).hom (dLinear K' i j x) =
      dLinear K i j (((forget k A).map (φ.f i)).hom x) := fun i j x =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ'.comm i j)) x).symm
  have : QuasiIso φ' := by
    refine CochainComplex.quasiIso_of_elements φ' (fun i x hx => ?_) fun i w y _ hwy => ?_
    · obtain ⟨_, ⟨hw, w, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 ((good i).2.1 hx)
      exact ⟨w, y, hinj _ ((hcomm _ _ _).trans (hw.trans (map_zero _).symm)), e.symm⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      revert y
      rw [show j + 1 - 1 = j by omega]
      intro y hwy
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (good j).2.2 ⟨⟨w, hwy⟩, ⟨y, rfl⟩⟩
      exact ⟨v, hinj _ ((hcomm _ _ _).trans (hv.trans hwy.symm))⟩
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ (forget k A)).1 this

/-- A bounded complex of comodules with finite-dimensional cohomology has a quasi-isomorphic
bounded subcomplex of finite-dimensional comodules. -/
theorem exists_finite_model (K : CochainComplex (Comod.{u, u, u} k A) ℤ) (a b : ℤ)
    (hK : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hH : ∀ i, Module.Finite k
      ((((forget k A).mapHomologicalComplex _).obj K).homology i)) :
    ∃ (K' : CochainComplex (Comod.{u, u, u} k A) ℤ) (φ : K' ⟶ K), (∀ i, Mono (φ.f i)) ∧
      (∀ i, Module.Finite k ((forget k A).obj (K'.X i))) ∧
      (∀ i, i < a ∨ b < i → IsZero (K'.X i)) ∧ QuasiIso φ := by
  classical
  let Sub (i : ℤ) := { p : Over (K.X i) // Mono p.hom ∧ Module.Finite k ((forget k A).obj p.left) }
  have hsteps : ∀ n : ℕ, ∃ W : ∀ i, Sub i,
      ∀ i, b - n < i → IsGoodPair K i (W i).1.hom (W (i + 1)).1.hom := by
    intro n
    induction n with
    | zero =>
      have hfin : Module.Finite k ((forget k A).obj (0 : Comod.{u, u, u} k A)) := by
        have := ModuleCat.subsingleton_of_isZero
          ((forget k A).map_isZero (isZero_zero (Comod.{u, u, u} k A)))
        infer_instance
      refine ⟨fun i => ⟨Over.mk (0 : (0 : Comod.{u, u, u} k A) ⟶ K.X i),
        ⟨fun _ _ _ => (isZero_zero _).eq_of_tgt _ _⟩, hfin⟩, fun i hi => ?_⟩
      exact isGoodPair_of_isZero K i _ _ (hK i (Or.inr (by simpa using hi)))
    | succ n ih =>
      obtain ⟨W, hW⟩ := ih
      generalize hm : b - (n : ℤ) = m at hW
      have := hH m
      have := (W (m + 1)).2.2
      obtain ⟨S, ι, hι, hS, h⟩ := exists_isGoodPair K m (W (m + 1)).1.hom
      refine ⟨Function.update W m ⟨Over.mk ι, hι, hS⟩, fun i hi => ?_⟩
      rw [Function.update_of_ne (show i + 1 ≠ m by omega)]
      by_cases him : i = m
      · subst him
        rw [Function.update_self]
        exact h
      · rw [Function.update_of_ne him]
        exact hW i (by omega)
  obtain ⟨W, hW⟩ := hsteps (b + 1 - a).toNat
  have good : ∀ i, IsGoodPair K i (W i).1.hom (W (i + 1)).1.hom := fun i =>
    if h : i < a then isGoodPair_of_isZero K i _ _ (hK i (Or.inl h)) else hW i (by omega)
  have mono (i : ℤ) : Mono (W i).1.hom := (W i).2.1
  have hd (i j : ℤ) : ((W i).1.hom ≫ K.d i j) ≫ cokernel.π (W j).1.hom = 0 := by
    by_cases h : i + 1 = j
    · subst h
      rw [Category.assoc]
      exact (good i).1
    · rw [K.shape i j h, comp_zero, zero_comp]
  let K' : CochainComplex (Comod.{u, u, u} k A) ℤ :=
    { X := fun i => (W i).1.left
      d := fun i j => Abelian.monoLift _ _ (hd i j)
      shape := fun i j h => by
        rw [← cancel_mono (W j).1.hom, Abelian.monoLift_comp, K.shape i j h, comp_zero, zero_comp]
      d_comp_d' := fun i j l _ _ => by
        rw [← cancel_mono (W l).1.hom, Category.assoc, Abelian.monoLift_comp, ← Category.assoc,
          Abelian.monoLift_comp, Category.assoc, K.d_comp_d, comp_zero, zero_comp] }
  let φ : K' ⟶ K :=
    { f := fun i => (W i).1.hom
      comm' := fun i j _ => (Abelian.monoLift_comp _ _ (hd i j)).symm }
  refine ⟨K', φ, mono, fun i => (W i).2.2, fun i hi => IsZero.of_mono (φ.f i) (hK i hi), ?_⟩
  exact quasiIso_of_isGoodPair φ mono good

end Comod
