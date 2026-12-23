import Canon.Lemmas.ComplementaryLemmas.BundlePowers.ExteriorBundle
import Canon.Lemmas.ComplementaryLemmas.BundlePowers.WedgeSum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The exterior powers of classes of complex vector bundles

Over every space the exterior powers of the fibres of complex vector bundles give operations on the
semiring of classes of bundles.  They satisfy the laws of exterior powers and are natural.

## Main definitions

* `ComplementaryLemmas.BundlePowers.lam k`: the operation given by the `k`-th exterior power.

## Main results

* `ComplementaryLemmas.BundlePowers.lam_add`: the exterior powers of a sum.
* `ComplementaryLemmas.BundlePowers.lam_line`: the higher exterior powers of a line bundle vanish.
* `ComplementaryLemmas.BundlePowers.pullback_lam`: exterior powers commute with pullbacks.
-/

noncomputable section

open Bundle Topology TensorProduct Supplements.AlgebraClasses ComplexVectorBundle Finset

namespace ComplementaryLemmas.BundlePowers

variable {X : Type} [TopologicalSpace X] {ξ ξ' η : ComplexVectorBundle X}

/-- The fibres have finite dimension. -/
theorem finiteDimensional_fiber (ξ : ComplexVectorBundle X) (x : X) :
    FiniteDimensional ℂ (ξ.E x) := by
  obtain ⟨c, hc⟩ := exists_localChart ξ x
  exact FiniteDimensional.of_injective (c.coord x) (c.coord_injective hc)

/-- A fibrewise linear map out of an exterior power is continuous on sections if it is so on
exterior products of sections through any given vectors. -/
theorem isContinuousOnSection_exterior {k : ℕ} {g : ∀ x, ⋀[ℂ]^k (ξ.E x) →ₗ[ℂ] η.E x} {x : X}
    (hg : ∀ v : Fin k → ξ.E x, ∃ s : Fin k → ∀ y, ξ.E y, (∀ i, IsSectionAt ξ x (s i)) ∧
      (∀ i, s i x = v i) ∧ IsSectionAt η x fun y => g y (exteriorPower.ιMulti ℂ k fun i => s i y))
    (v) : IsContinuousOnSection (ξ := exteriorBundle k ξ) g x v := by
  have hv : v ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k (M := ξ.E x))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨v, rfl⟩ := hv
    obtain ⟨s, hs, hv, h⟩ := hg v
    exact ⟨_, isSectionAt_ιMulti hs, congrArg (exteriorPower.ιMulti ℂ k) (funext hv), h⟩
  | zero => exact .zero (ξ := exteriorBundle k ξ) g x
  | add v w _ _ hv hw => exact hv.add hw
  | smul a v _ hv => exact hv.smul a

/-- **The exterior power of a bundle is determined by its fibres** and by the continuity of the
exterior product. -/
theorem exteriorBundle_isomorphic {k : ℕ} (h : ∀ x, ⋀[ℂ]^k (ξ.E x) ≃ₗ[ℂ] η.E x)
    (hh : ∀ x (s : Fin k → ∀ y, ξ.E y), (∀ i, IsSectionAt ξ x (s i)) →
      IsSectionAt η x fun y => h y (exteriorPower.ιMulti ℂ k fun i => s i y)) :
    (exteriorBundle k ξ).Isomorphic η :=
  isomorphic_of_continuous (ξ := exteriorBundle k ξ) h (continuous_of_sections
    (ξ := exteriorBundle k ξ) (fun x => (h x).toLinearMap) fun x =>
      isContinuousOnSection_exterior fun v => by
        choose s hs hv using fun i => exists_isSectionAt (v i)
        exact ⟨s, hs, hv, hh x s hs⟩)

/-- The exterior powers of isomorphic bundles. -/
theorem exteriorBundle_congr (k : ℕ) (h : ξ.Isomorphic η) :
    (exteriorBundle k ξ).Isomorphic (exteriorBundle k η) := by
  obtain ⟨h, hh, -⟩ := h
  let e (x : X) : ⋀[ℂ]^k (ξ.E x) ≃ₗ[ℂ] ⋀[ℂ]^k (η.E x) :=
    .ofLinearMap (exteriorPower.map k (h x).toLinearMap)
      (exteriorPower.map k (h x).symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])
  exact exteriorBundle_isomorphic (η := exteriorBundle k η) e fun x s hs =>
    (isSectionAt_ιMulti fun i => (hs i).map (h := fun x => (h x).toLinearMap) hh).congr fun y =>
      exteriorPower.map_apply_ιMulti _ _

/-- The exterior power of degree zero is the trivial line bundle. -/
theorem exteriorBundle_zero (ξ : ComplexVectorBundle X) :
    (exteriorBundle 0 ξ).Isomorphic (trivial 1) := by
  let e (x : X) : ⋀[ℂ]^0 (ξ.E x) ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    (exteriorPower.zeroEquiv ℂ (ξ.E x)).trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  exact exteriorBundle_isomorphic (η := trivial 1) e fun x s _ =>
    (isSectionAt_trivial x fun _ => 1).congr fun y =>
      congrArg (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (exteriorPower.zeroEquiv_ιMulti _)

/-- The exterior power of degree one is the bundle itself. -/
theorem exteriorBundle_one (ξ : ComplexVectorBundle X) : (exteriorBundle 1 ξ).Isomorphic ξ :=
  exteriorBundle_isomorphic (fun x => exteriorPower.oneEquiv ℂ (ξ.E x)) fun _ _ hs =>
    (hs 0).congr fun _ => exteriorPower.oneEquiv_ιMulti _

/-- The rank of an exterior power. -/
theorem finrank_exterior (k : ℕ) (ξ : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ (⋀[ℂ]^k (ξ.E x)) = (Module.finrank ℂ (ξ.E x)).choose k := by
  have := finiteDimensional_fiber ξ x
  exact exteriorPower.finrank_eq ℂ k

/-- The product of exterior powers of two bundles is continuous in the exterior power of their
sum. -/
theorem isContinuousOnSection_wedgePair {i j k : ℕ} (h : i + j = k) (x : X) (u) :
    IsContinuousOnSection (ξ := tensor (exteriorBundle i ξ) (exteriorBundle j η))
      (η := exteriorBundle k (ξ.whitneySum η)) (fun x => wedgePair ℂ (ξ.E x) (η.E x) i j k) x
      u := by
  refine wedge_induction (.zero _ x) (fun _ _ hu hv => hu.add hv) (fun c _ hu => hu.smul c)
    (fun v w => ?_) u
  choose s hs hv using fun a => exists_isSectionAt (v a)
  choose t ht hw using fun b => exists_isSectionAt (w b)
  have hr : ∀ l : Fin (i + j), IsSectionAt (ξ.whitneySum η) x fun y =>
      Fin.append (fun a => (s a y, (0 : η.E y))) (fun b => ((0 : ξ.E y), t b y)) l := by
    intro l
    induction l using Fin.addCases with
    | left a => exact ((hs a).prodMk (.zero η x)).congr fun y => Fin.append_left _ _ a
    | right b => exact ((IsSectionAt.zero ξ x).prodMk (ht b)).congr fun y => Fin.append_right _ _ b
  refine ⟨_, (isSectionAt_ιMulti hs).tmul (isSectionAt_ιMulti ht), ?_, ?_⟩
  · exact congrArg₂ (fun (a : Fin i → ξ.E x) (b : Fin j → η.E x) =>
      exteriorPower.ιMulti ℂ i a ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ j b) (funext hv) (funext hw)
  · exact (isSectionAt_ιMulti fun l => hr (Fin.cast h.symm l)).congr fun y =>
      wedgePair_ιMulti h _ _

/-- Partial sums of the products of exterior powers of two bundles map to the exterior power of
their sum. -/
theorem exists_partialSum (k : ℕ) (ξ η : ComplexVectorBundle X) (s : Finset (ℕ × ℕ))
    (hs : s ⊆ antidiagonal k) : ∃ (ω : ComplexVectorBundle X)
      (g : ∀ x, ω.E x →ₗ[ℂ] ⋀[ℂ]^k (ξ.E x × η.E x)),
      Vect.mk ω = ∑ p ∈ s, Vect.mk (tensor (exteriorBundle p.1 ξ) (exteriorBundle p.2 η)) ∧
      (∀ x v, IsContinuousOnSection (η := exteriorBundle k (ξ.whitneySum η)) g x v) ∧
      (∀ x, LinearMap.range (g x) =
        ⨆ p ∈ s, LinearMap.range (wedgePair ℂ (ξ.E x) (η.E x) p.1 p.2 k)) ∧
      ∀ x, Module.finrank ℂ (ω.E x) = ∑ p ∈ s,
        (Module.finrank ℂ (ξ.E x)).choose p.1 * (Module.finrank ℂ (η.E x)).choose p.2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨trivial 0, fun _ => 0, rfl, fun x v => ?_, fun x => by simp, fun x => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
      exact ⟨s, hs, rfl, .zero _ x⟩
    · exact Module.finrank_zero_of_subsingleton (M := Fin 0 → ℂ)
  | insert p s hp ih =>
    obtain ⟨ω, g, hω, hg, hr, hd⟩ := ih ((subset_insert p s).trans hs)
    have hpk : p.1 + p.2 = k := mem_antidiagonal.1 (hs (mem_insert_self p s))
    refine ⟨(tensor (exteriorBundle p.1 ξ) (exteriorBundle p.2 η)).whitneySum ω,
      fun x => (wedgePair ℂ (ξ.E x) (η.E x) p.1 p.2 k).coprod (g x), ?_, fun x v => ?_,
      fun x => ?_, fun x => ?_⟩
    · rw [sum_insert hp, ← hω]
      rfl
    · obtain ⟨s, hs, hs', hs''⟩ := isContinuousOnSection_wedgePair (ξ := ξ) (η := η) hpk x v.1
      obtain ⟨t, ht, ht', ht''⟩ := hg x v.2
      exact ⟨_, hs.prodMk ht, Prod.ext hs' ht', hs''.add ht''⟩
    · exact (LinearMap.range_coprod _ _).trans (by rw [hr, Finset.iSup_insert])
    · have := finiteDimensional_fiber ω x
      have := finiteDimensional_fiber ξ x
      have := finiteDimensional_fiber η x
      rw [sum_insert hp, ← hd, ← finrank_exterior, ← finrank_exterior,
        ← Module.finrank_tensorProduct]
      exact Module.finrank_prod (R := ℂ)
        (M := ⋀[ℂ]^p.1 (ξ.E x) ⊗[ℂ] ⋀[ℂ]^p.2 (η.E x)) (M' := ω.E x)

/-- **The exterior power of a sum of bundles.** -/
theorem mk_exteriorBundle_whitneySum (k : ℕ) (ξ η : ComplexVectorBundle X) :
    Vect.mk (exteriorBundle k (ξ.whitneySum η)) = ∑ p ∈ antidiagonal k,
      Vect.mk (tensor (exteriorBundle p.1 ξ) (exteriorBundle p.2 η)) := by
  obtain ⟨ω, g, hω, hg, hr, hd⟩ := exists_partialSum k ξ η (antidiagonal k) subset_rfl
  have hb (x : X) : Function.Bijective (g x) := by
    have := finiteDimensional_fiber ω x
    have := finiteDimensional_fiber ξ x
    have := finiteDimensional_fiber η x
    have hs : Function.Surjective (g x) :=
      LinearMap.range_eq_top.1 ((hr x).trans (iSup_range_wedgePair k))
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
    rw [hd, exteriorPower.finrank_eq, Module.finrank_prod, Nat.add_choose_eq]
  rw [← hω]
  exact (Quotient.sound (isomorphic_of_continuous (η := exteriorBundle k (ξ.whitneySum η))
    (fun x => LinearEquiv.ofBijective (g x) (hb x)) (continuous_of_sections
      (η := exteriorBundle k (ξ.whitneySum η)) g hg))).symm

/-- A bundle whose fibres are zero has the class zero. -/
theorem mk_eq_zero (h : ∀ x, Subsingleton (ξ.E x)) : Vect.mk ξ = 0 :=
  Quotient.sound (isomorphic_of_continuous (η := trivial 0)
    (fun x => (0 : ξ.E x ≃ₗ[ℂ] (Fin 0 → ℂ))) (continuous_of_sections (η := trivial 0)
      (fun x => ((0 : ξ.E x ≃ₗ[ℂ] (Fin 0 → ℂ)) : ξ.E x →ₗ[ℂ] (Fin 0 → ℂ))) fun x v => by
        obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
        exact ⟨s, hs, rfl, isSectionAt_trivial x 0⟩))

/-- A bundle with an inverse for the tensor product has rank one. -/
theorem finrank_eq_one (h : Vect.mk (tensor ξ η) = Vect.mk (trivial 1)) (x : X) :
    Module.finrank ℂ (ξ.E x) = 1 := by
  obtain ⟨e, -, -⟩ := Quotient.exact h
  have he : Module.finrank ℂ (ξ.E x ⊗[ℂ] η.E x) = Module.finrank ℂ (Fin 1 → ℂ) :=
    LinearEquiv.finrank_eq (e x)
  have := finiteDimensional_fiber ξ x
  have := finiteDimensional_fiber η x
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun] at he
  exact Nat.eq_one_of_mul_eq_one_right he

/-- **The exterior powers of classes of complex vector bundles.** -/
def lam (k : ℕ) : Vect X → Vect X :=
  Quotient.map (exteriorBundle k) fun _ _ => exteriorBundle_congr k

/-- They are the exterior powers of the fibres. -/
theorem lam_mk (k : ℕ) (ξ : ComplexVectorBundle X) :
    lam k (Vect.mk ξ) = Vect.mk (exteriorBundle k ξ) := rfl

/-- The exterior power of degree zero is the unit of the semiring of classes. -/
theorem lam_zero (T : TensorProductData X) (a : Vect X) :
    letI := T.vectCommSemiring
    lam 0 a = 1 :=
  Quotient.inductionOn a fun ξ => Quotient.sound (exteriorBundle_zero ξ)

/-- The exterior power of degree one is the identity. -/
theorem lam_one (a : Vect X) : lam 1 a = a :=
  Quotient.inductionOn a fun ξ => Quotient.sound (exteriorBundle_one ξ)

/-- **The exterior powers of a sum**, in the semiring of classes of any tensor product. -/
theorem lam_add (T : TensorProductData X) (k : ℕ) (a b : Vect X) :
    letI := T.vectCommSemiring
    lam k (a + b) = ∑ p ∈ antidiagonal k, lam p.1 a * lam p.2 b := by
  rw [vectCommSemiring_eq T (tensorProductData X)]
  exact Quotient.inductionOn₂ a b fun ξ η => mk_exteriorBundle_whitneySum k ξ η

/-- **The higher exterior powers of a line bundle vanish**: of a class with an inverse for the
tensor product. -/
theorem lam_line (T : TensorProductData X) (k : ℕ) (hk : 2 ≤ k) :
    letI := T.vectCommSemiring
    ∀ L : (Vect X)ˣ, lam k (L : Vect X) = 0 := by
  rw [vectCommSemiring_eq T (tensorProductData X)]
  let _ := (tensorProductData X).vectCommSemiring
  intro L
  obtain ⟨ξ, hξ⟩ := Quotient.exists_rep (L : Vect X)
  obtain ⟨η, hη⟩ := Quotient.exists_rep ((L⁻¹ : (Vect X)ˣ) : Vect X)
  have h : Vect.mk (tensor ξ η) = Vect.mk (trivial 1) := by
    have h := L.mul_inv
    rw [← hξ, ← hη] at h
    exact h
  rw [← hξ]
  refine mk_eq_zero (ξ := exteriorBundle k ξ) fun x => ?_
  have := finiteDimensional_fiber ξ x
  refine (Module.finrank_zero_iff (R := ℂ) (M := ⋀[ℂ]^k (ξ.E x))).1 ?_
  rw [finrank_exterior, finrank_eq_one h, Nat.choose_eq_zero_of_lt hk]

variable {Y : Type} [TopologicalSpace Y]

/-- The pullback of a continuous section. -/
theorem IsSectionAt.pullback {ξ : ComplexVectorBundle Y} (f : C(X, Y)) {x : X} {s : ∀ y, ξ.E y}
    (hs : IsSectionAt ξ (f x) s) :
    IsSectionAt (ComplexVectorBundle.pullback f ξ) x fun y => s (f y) :=
  (IsInducing.induced fun p : TotalSpace ℂ (ComplexVectorBundle.pullback f ξ).E =>
    (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E))).continuousAt_iff.2
      (continuousAt_id.prodMk (ContinuousAt.comp (f := f) hs f.continuous.continuousAt))

/-- **Exterior powers commute with pullbacks.** -/
theorem pullback_exteriorBundle (f : C(X, Y)) (k : ℕ) (ξ : ComplexVectorBundle Y) :
    (exteriorBundle k (ComplexVectorBundle.pullback f ξ)).Isomorphic
      (ComplexVectorBundle.pullback f (exteriorBundle k ξ)) :=
  isomorphic_of_continuous (ξ := exteriorBundle k (ComplexVectorBundle.pullback f ξ))
    (η := ComplexVectorBundle.pullback f (exteriorBundle k ξ))
    (fun x => LinearEquiv.refl ℂ (⋀[ℂ]^k (ξ.E (f x)))) (continuous_of_sections
      (ξ := exteriorBundle k (ComplexVectorBundle.pullback f ξ))
      (η := ComplexVectorBundle.pullback f (exteriorBundle k ξ)) (fun _ => LinearMap.id) fun x =>
        isContinuousOnSection_exterior (ξ := ComplexVectorBundle.pullback f ξ) fun v => by
          choose s hs hv using fun i => exists_isSectionAt (ξ := ξ) (v i)
          exact ⟨fun i y => s i (f y), fun i => (hs i).pullback f, hv,
            (isSectionAt_ιMulti hs).pullback f⟩)

/-- The exterior powers of classes of bundles are natural. -/
theorem pullback_lam (f : C(X, Y)) (k : ℕ) (a : Vect Y) :
    Vect.pullback f (lam k a) = lam k (Vect.pullback f a) :=
  Quotient.inductionOn a fun ξ => (Quotient.sound (pullback_exteriorBundle f k ξ)).symm

end ComplementaryLemmas.BundlePowers
