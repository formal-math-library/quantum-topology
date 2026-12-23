/-
Reducing vanishing of groupoid cohomology to simpler modules.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Invariant
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Dévissage

Vanishing of cohomology of a cartesian module in one degree may be checked on its finite cartesian
submodules, and, if a product of invariant ideals kills the module, on modules killed by one of
the ideals.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- A monomorphism is injective on cochains. -/
theorem injective_cochains_map {M N : NerveModule U} (f : M ⟶ N) [Mono f] (n : ℕ) :
    Function.Injective (((cochains U).map f).f n) :=
  injective_eval_map f (of (Fin (n + 1)))

/-- Vanishing may be checked on finite cartesian submodules. -/
theorem isZero_homology_cochains_of_finite (hU : IsGroupoidNerve U)
    [IsNoetherianRing (U.obj point)] {M : NerveModule U} (hM : IsCartesian M) (n : ℕ)
    (h : ∀ (K : NerveModule U) (i : K ⟶ M), Mono i → IsCartesian K →
      Module.Finite (U.obj point) ((eval U point).obj K) →
        IsZero (((cochains U).obj K).homology n)) :
    IsZero (((cochains U).obj M).homology n) := by
  classical
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff,
    ShortComplex.ab_exact_iff]
  intro (x : (eval U (of (Fin (n + 1)))).obj M) hx
  -- a cochain comes from a finite submodule
  obtain ⟨z, hz⟩ :=
    (hM.bijective_liftAddHom (vertex (S := of (Fin (n + 1))) 0) PUnit.unit).surjective x
  obtain ⟨s, hs⟩ : ∃ s : Finset ((eval U point).obj M), ∀ (K : NerveModule U) (i : K ⟶ M),
      (∀ m ∈ s, ∃ y, (eval U point).map i y = m) →
        ∃ y, (eval U (of (Fin (n + 1)))).map i y = x := by
    rw [← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun K i _ ↦ ⟨0, (map_zero _).trans (map_zero _).symm⟩⟩
    | tmul c₀ m =>
      refine ⟨{m}, fun K i hi ↦ ?_⟩
      obtain ⟨y, rfl⟩ := hi m (Finset.mem_singleton_self m)
      let c : U.obj (of (Fin (n + 1))) := c₀
      let v : point ⟶ of (Fin (n + 1)) := vertex (0 : Fin (n + 1))
      refine ⟨c • transition K v y, ?_⟩
      refine (map_smul _ c _).trans (Eq.trans ?_ (liftAddHom_tmul _ c _).symm)
      exact congrArg (fun p : (eval U (of (Fin (n + 1)))).obj M ↦ c • p)
        (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
          (((underlying U).map i).naturality v)) y)
    | add z z' hz hz' =>
      obtain ⟨s, hs⟩ := hz
      obtain ⟨s', hs'⟩ := hz'
      refine ⟨s ∪ s', fun K i hi ↦ ?_⟩
      obtain ⟨y, hy⟩ := hs K i fun m hm ↦ hi m (Finset.mem_union_left _ hm)
      obtain ⟨y', hy'⟩ := hs' K i fun m hm ↦ hi m (Finset.mem_union_right _ hm)
      exact ⟨y + y', ((map_add _ y y').trans (congrArg₂ (· + ·) hy hy')).trans (map_add _ z z').symm⟩
  obtain ⟨K, i, hi, hK, hfin, hsK⟩ := exists_finite_submodule hM hU s
  obtain ⟨y, hy⟩ := hs K i hsK
  let f := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).map
    ((cochains U).map i)
  have hex := h K i hi hK hfin
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff,
    ShortComplex.ab_exact_iff] at hex
  obtain ⟨w, hw⟩ := hex y (injective_cochains_map i _ (by
    refine (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom f.comm₂₃) y).symm.trans ?_
    refine (congrArg (((cochains U).obj M).sc n).g hy).trans (hx.trans ?_)
    exact (map_zero _).symm))
  refine ⟨f.τ₁ w, ?_⟩
  refine (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom f.comm₁₂) w).trans ?_
  exact (congrArg f.τ₂ hw).trans hy

/-- Vanishing may be checked on a submodule and its quotient. -/
theorem isZero_homology_cochains_of_mono {K M : NerveModule U} (i : K ⟶ M) [Mono i] {n : ℕ}
    (hK : IsZero (((cochains U).obj K).homology n))
    (hQ : IsZero (((cochains U).obj (cokernel i)).homology n)) :
    IsZero (((cochains U).obj M).homology n) :=
  CochainComplex.isZero_homology_middle
    (({ exact := ShortComplex.exact_cokernel i } :
      (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact).map_of_exact
        (cochains U)) hK hQ

/-- A cartesian module killed by the unit ideal has no cohomology. -/
theorem isZero_homology_cochains_of_top {M : NerveModule U} (hM : IsCartesian M)
    (hk : KilledBy ⊤ M) (n : ℕ) : IsZero (((cochains U).obj M).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  refine HomologicalComplex.exactAt_iff .. |>.mpr (ShortComplex.exact_of_isZero_X₂ _ ?_)
  have h : ∀ x : (eval U (of (Fin (n + 1)))).obj M, x = 0 := fun x ↦ by
    obtain ⟨z, rfl⟩ :=
      (hM.bijective_liftAddHom (vertex (S := of (Fin (n + 1))) 0) PUnit.unit).surjective x
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul c₀ m =>
      let c : U.obj (of (Fin (n + 1))) := c₀
      rw [show m = 0 from (one_smul (U.obj point) m).symm.trans (hk 1 trivial m)]
      exact (liftAddHom_tmul _ c 0).trans
        ((congrArg (c • ·) (map_zero _)).trans (smul_zero c))
    | add z z' hz hz' =>
      exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (add_zero _))
  have : Subsingleton (((cochains U).obj M).sc n).X₂ := ⟨fun x y ↦ (h x).trans (h y).symm⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

/-- If a product of invariant ideals kills a module, vanishing may be checked on modules killed by
one of them. -/
theorem isZero_homology_cochains_of_prod (hU : IsGroupoidNerve U)
    [IsNoetherianRing (U.obj point)] (n : ℕ) (s : List (Ideal (U.obj point)))
    (hs : ∀ J ∈ s, IsInvariant U J)
    (h : ∀ J ∈ s, ∀ K : NerveModule U, IsCartesian K → KilledBy J K →
      IsZero (((cochains U).obj K).homology n))
    {M : NerveModule U} (hM : IsCartesian M) (hk : KilledBy s.prod M) :
    IsZero (((cochains U).obj M).homology n) := by
  induction s generalizing M with
  | nil => exact isZero_homology_cochains_of_top hM (by simpa using hk) n
  | cons J s ih =>
    obtain ⟨K, i, hi, hK, hJK, hKx⟩ := exists_killed_submodule hM hU (hs J List.mem_cons_self)
      (IsNoetherian.noetherian J)
    refine isZero_homology_cochains_of_mono i (h J List.mem_cons_self K hK hJK)
      (ih (fun J hJ ↦ hs J (List.mem_cons_of_mem _ hJ))
        (fun J hJ ↦ h J (List.mem_cons_of_mem _ hJ)) (hK.cokernel hM i) fun a ha x ↦ ?_)
    obtain ⟨x, rfl⟩ := surjective_eval_cokernel_π i point x
    obtain ⟨y, hy⟩ := hKx (a • x) fun b hb ↦ by
      rw [smul_smul]
      exact hk (b * a) (by rw [List.prod_cons]; exact Ideal.mul_mem_mul hb ha) x
    rw [← map_smul, ← hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero]
    rfl

end DerivedGeometry.SupportConditions.NerveModule
