/-
Exact triangles from chain maps that are triangular for an order of the generators.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exact triangle of an ordered pair of maps

This is the algebra of the surgery exact triangle.  The generators of the middle complex are split
into a copy of those of the first and a copy of those of the third, two maps have these
identifications as leading parts for a strict order of the generators, and their composite is null
homotopic by a homotopy that lowers the order.  Then the first map is homotopic to an inclusion
onto the kernel of the second, and the homologies form an exact triangle.

## Main results

* `FloerAnalysis.Surgery.exists_exact_triangle_of_shortExact`: the triangle of a short exact
  sequence of differential modules.
* `FloerAnalysis.Surgery.exists_shortExact_of_ordered`: the correction of an ordered pair.
* `FloerAnalysis.Surgery.exists_exact_triangle_of_ordered`: the triangle of an ordered pair.
* `FloerAnalysis.Surgery.bijective_of_ordered`: the second map when the first complex is exact.
* `FloerAnalysis.Surgery.exists_exact_triangle_reverse`: an exact triangle of finite-dimensional
  spaces gives one in the opposite order.
* `FloerAnalysis.Surgery.finrank_le_add_of_exact`: the middle term of an exact sequence has
  dimension at most the sum of those of its neighbours.
-/

namespace FloerAnalysis.Surgery

open HeegaardFloer Module

section ShortExact

variable {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
  [AddCommGroup C] [Module (ZMod 2) C] {dA : A →ₗ[ZMod 2] A} {dB : B →ₗ[ZMod 2] B}
  {dC : C →ₗ[ZMod 2] C}

/-- A short exact sequence of differential modules gives an exact triangle of homology. -/
theorem exists_exact_triangle_of_shortExact (g₁ : A →ₗ[ZMod 2] B) (g₂ : B →ₗ[ZMod 2] C)
    (h₁ : g₁ ∘ₗ dA = dB ∘ₗ g₁) (h₂ : g₂ ∘ₗ dB = dC ∘ₗ g₂) (hB : dB ∘ₗ dB = 0)
    (hinj : Function.Injective g₁) (hsurj : Function.Surjective g₂)
    (hex : Function.Exact g₁ g₂) :
    ∃ h : differentialHomology dC →ₗ[ZMod 2] differentialHomology dA,
      Function.Exact (homologyMap g₁ h₁) (homologyMap g₂ h₂) ∧
        Function.Exact (homologyMap g₂ h₂) h ∧ Function.Exact h (homologyMap g₁ h₁) := by
  have h₁' := fun a => LinearMap.congr_fun h₁ a
  have h₂' := fun b => LinearMap.congr_fun h₂ b
  have hB' := fun b => LinearMap.congr_fun hB b
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h₁' h₂' hB'
  -- the projection of the cone of the inclusion is an isomorphism of homology
  have hp : (g₂ ∘ₗ LinearMap.fst (ZMod 2) B A) ∘ₗ cone dB dA g₁ =
      dC ∘ₗ g₂ ∘ₗ LinearMap.fst (ZMod 2) B A := by
    refine LinearMap.ext fun p => ?_
    simp [cone_apply, h₂', hex.apply_apply_eq_zero]
  have hbij : Function.Bijective (homologyMap (g₂ ∘ₗ LinearMap.fst (ZMod 2) B A) hp) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨⟨⟨b, a⟩, hba⟩, rfl⟩ := homologyMk_surjective _ x
      rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at hx
      obtain ⟨c, hc⟩ := hx
      obtain ⟨r, rfl⟩ := hsurj c
      replace hc : g₂ (dB r) = g₂ b := (h₂' r).trans hc
      obtain ⟨a₀, ha₀⟩ := (hex (b - dB r)).1 (by rw [map_sub, hc, sub_self])
      rw [LinearMap.mem_ker, cone_apply, Prod.mk_eq_zero] at hba
      have hda : dA a₀ = a := hinj <| by
        rw [h₁', ha₀, map_sub, hB', sub_zero, eq_neg_of_add_eq_zero_left hba.1,
          ZModModule.neg_eq_self]
      refine homologyMk_eq_zero_iff.2 ⟨(r, a₀), ?_⟩
      rw [cone_apply, ha₀, hda]
      simp
    · obtain ⟨⟨c, hc⟩, rfl⟩ := homologyMk_surjective _ y
      obtain ⟨r, rfl⟩ := hsurj c
      obtain ⟨a, ha⟩ := (hex (dB r)).1 (by rw [h₂']; exact hc)
      have hda : dA a = 0 := hinj <| by rw [h₁', ha, hB', map_zero]
      refine ⟨homologyMk _ ⟨(r, a), ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, cone_apply, ha, hda, ZModModule.add_self]
      rfl
  set P := LinearEquiv.ofBijective _ hbij
  set i := homologyMap (LinearMap.inl (ZMod 2) B A) (inl_comp_comm (δU := dB) (δV := dA) g₁)
  set j := homologyMap (LinearMap.snd (ZMod 2) B A) (snd_comp_comm (δU := dB) (δV := dA) g₁)
  have hPi : ∀ x, homologyMap g₂ h₂ x = P (i x) := fun x => by
    obtain ⟨c, rfl⟩ := homologyMk_surjective _ x
    rfl
  refine ⟨j ∘ₗ P.symm.toLinearMap, fun x => ?_, fun y => ?_, fun x => ?_⟩
  · rw [hPi, LinearEquiv.map_eq_zero_iff]
    exact exact_map_inl g₁ h₁ x
  · rw [LinearMap.comp_apply, exact_inl_snd g₁ h₁ _]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [hPi, hx]
      exact P.apply_symm_apply y
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [hPi]; exact (P.symm_apply_apply _).symm⟩
  · rw [exact_snd_map g₁ h₁ x]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨P z, congrArg j (P.symm_apply_apply z)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨P.symm z, rfl⟩

/-- The middle term of an exact sequence has dimension at most the sum of those of its
neighbours. -/
theorem finrank_le_add_of_exact [Module.Finite (ZMod 2) A] [Module.Finite (ZMod 2) B]
    [Module.Finite (ZMod 2) C] {f : A →ₗ[ZMod 2] B} {g : B →ₗ[ZMod 2] C}
    (hfg : Function.Exact f g) :
    finrank (ZMod 2) B ≤ finrank (ZMod 2) A + finrank (ZMod 2) C := by
  rw [← g.finrank_range_add_finrank_ker, LinearMap.exact_iff.1 hfg, add_comm]
  exact add_le_add (LinearMap.finrank_range_le f) (Submodule.finrank_le _)

/-- The duals of an exact pair of linear maps of vector spaces form an exact pair. -/
theorem exact_dualMap {f : A →ₗ[ZMod 2] B} {g : B →ₗ[ZMod 2] C} (hfg : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.exact_iff.1 hfg]

/-- **Reversal of an exact triangle.**  If finite-dimensional spaces carry an exact triangle
`A → B → C → A`, they carry one in the order `A → C → B → A`: the dual triangle. -/
theorem exists_exact_triangle_reverse [Module.Finite (ZMod 2) A] [Module.Finite (ZMod 2) B]
    [Module.Finite (ZMod 2) C] {f : A →ₗ[ZMod 2] B} {g : B →ₗ[ZMod 2] C} {h : C →ₗ[ZMod 2] A}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hhf : Function.Exact h f) :
    ∃ (f' : A →ₗ[ZMod 2] C) (g' : C →ₗ[ZMod 2] B) (h' : B →ₗ[ZMod 2] A),
      Function.Exact f' g' ∧ Function.Exact g' h' ∧ Function.Exact h' f' := by
  set eA := (Module.finBasis (ZMod 2) A).toDualEquiv
  set eB := (Module.finBasis (ZMod 2) B).toDualEquiv
  set eC := (Module.finBasis (ZMod 2) C).toDualEquiv
  refine ⟨eC.symm.toLinearMap ∘ₗ h.dualMap ∘ₗ eA.toLinearMap,
    eB.symm.toLinearMap ∘ₗ g.dualMap ∘ₗ eC.toLinearMap,
    eA.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ eB.toLinearMap, ?_, ?_, ?_⟩
  · exact (exact_dualMap hgh).of_ladder_linearEquiv_of_exact
      (e₁ := eA.symm) (e₂ := eC.symm) (e₃ := eB.symm) (by ext; simp) (by ext; simp)
  · exact (exact_dualMap hfg).of_ladder_linearEquiv_of_exact
      (e₁ := eC.symm) (e₂ := eB.symm) (e₃ := eA.symm) (by ext; simp) (by ext; simp)
  · exact (exact_dualMap hhf).of_ladder_linearEquiv_of_exact
      (e₁ := eB.symm) (e₂ := eA.symm) (e₃ := eC.symm) (by ext; simp) (by ext; simp)

end ShortExact

section Ordered

variable {R : Type*} [CommRing R] {GA GB GC : Type*} [Finite GA] [Finite GC]

/-- Under the hypotheses of the triangle of an ordered pair, over any commutative ring and with
units as leading entries, the second map has a section `S` such that `f₁`, corrected by the homotopy
`S H`, is injective onto the kernel of the second. -/
theorem exists_shortExact_of_ordered (e : GA ⊕ GC ≃ GB) (lt : GA ⊕ GC → GA ⊕ GC → Prop)
    [IsStrictOrder (GA ⊕ GC) lt] {dA : (GA →₀ R) →ₗ[R] (GA →₀ R)}
    {dB : (GB →₀ R) →ₗ[R] (GB →₀ R)} {dC : (GC →₀ R) →ₗ[R] (GC →₀ R)}
    (f₁ : (GA →₀ R) →ₗ[R] (GB →₀ R)) (f₂ : (GB →₀ R) →ₗ[R] (GC →₀ R))
    (H : (GA →₀ R) →ₗ[R] (GC →₀ R)) (h₂ : f₂ ∘ₗ dB = dC ∘ₗ f₂)
    (hH : f₂ ∘ₗ f₁ + dC ∘ₗ H + H ∘ₗ dA = 0)
    (f₁_diag : ∀ x, IsUnit (f₁ (Finsupp.single x 1) (e (Sum.inl x))))
    (f₁_lower : ∀ x x', x' ≠ x → f₁ (Finsupp.single x 1) (e (Sum.inl x')) ≠ 0 →
      lt (Sum.inl x') (Sum.inl x))
    (f₂_diag : ∀ y, IsUnit (f₂ (Finsupp.single (e (Sum.inr y)) 1) y))
    (f₂_lower : ∀ y y', y' ≠ y → f₂ (Finsupp.single (e (Sum.inr y)) 1) y' ≠ 0 →
      lt (Sum.inr y') (Sum.inr y))
    (dB_lower : ∀ y x, dB (Finsupp.single (e (Sum.inr y)) 1) (e (Sum.inl x)) ≠ 0 →
      lt (Sum.inl x) (Sum.inr y))
    (H_lower : ∀ x y, H (Finsupp.single x 1) y ≠ 0 → lt (Sum.inr y) (Sum.inl x)) :
    ∃ S : (GC →₀ R) →ₗ[R] (GB →₀ R), (∀ c, f₂ (S c) = c) ∧
      Function.Injective (f₁ + dB ∘ₗ S ∘ₗ H + S ∘ₗ H ∘ₗ dA) ∧
      Function.Exact (f₁ + dB ∘ₗ S ∘ₗ H + S ∘ₗ H ∘ₗ dA) f₂ := by
  have hwf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl _
  set I : (GC →₀ R) →ₗ[R] (GB →₀ R) := Finsupp.lmapDomain _ _ (e ∘ Sum.inr)
  set L : (GB →₀ R) →ₗ[R] (GA →₀ R) :=
    Finsupp.lcomapDomain (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  have hL : ∀ b x, L b x = b (e (Sum.inl x)) := fun b x => rfl
  have hI : ∀ y, I (Finsupp.single y 1) = Finsupp.single (e (Sum.inr y)) 1 := fun y =>
    Finsupp.mapDomain_single
  have hI' : ∀ c y, I c (e (Sum.inr y)) = c y := fun c y =>
    Finsupp.mapDomain_apply (e.injective.comp Sum.inr_injective) c y
  have hLI : ∀ c, L (I c) = 0 := fun c => Finsupp.ext fun x => by
    rw [hL, Finsupp.zero_apply]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => Sum.inr_ne_inl (e.injective hy)
  -- the second map is triangular on the copy of the third complex
  set T := f₂ ∘ₗ I
  have hT : ∀ y, T (Finsupp.single y 1) = f₂ (Finsupp.single (e (Sum.inr y)) 1) := fun y =>
    congrArg f₂ (hI y)
  have hTs : ∀ s : Set GC, (∀ x y, lt (Sum.inr y) (Sum.inr x) → x ∈ s → y ∈ s) →
      Finsupp.supported R R s ≤ (Finsupp.supported R R s).map T := fun s hs =>
    HS.supported_le_map_of_triangular (InvImage.wf Sum.inr hwf)
      (fun y => by rw [hT]; exact f₂_diag y)
      (fun y y' h h' => f₂_lower y y' h (by rwa [hT] at h')) hs
  have hTb : Function.Bijective T := by
    refine (fun h => ⟨OrzechProperty.injective_of_surjective_endomorphism T h, h⟩) fun c => ?_
    obtain ⟨v, -, hv⟩ := hTs Set.univ (fun _ _ _ _ => trivial) (by simp : c ∈ _)
    exact ⟨v, hv⟩
  set Te := LinearEquiv.ofBijective T hTb
  set S := I ∘ₗ Te.symm.toLinearMap
  have hS : ∀ c, f₂ (S c) = c := fun c => Te.apply_symm_apply c
  -- the inverse of `T` keeps the generators below one of the first kind
  have hTinv : ∀ x y, Te.symm (H (Finsupp.single x 1)) y ≠ 0 → lt (Sum.inr y) (Sum.inl x) := by
    intro x y hy
    by_contra h
    obtain ⟨v, hv, hv'⟩ := hTs {y | lt (Sum.inr y) (Sum.inl x)} (fun _ _ => _root_.trans)
      ((Finsupp.mem_supported' R (H (Finsupp.single x 1))).2 fun y h => by_contra fun h' =>
        h (H_lower x y h'))
    refine hy ?_
    rw [← hv', show T v = Te v from rfl, Te.symm_apply_apply]
    exact (Finsupp.mem_supported' R v).1 hv y h
  -- the corrected first map
  set g₁ := f₁ + dB ∘ₗ S ∘ₗ H + S ∘ₗ H ∘ₗ dA
  have h₂' := fun b => LinearMap.congr_fun h₂ b
  have hH' := fun a => LinearMap.congr_fun hH a
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] at h₂' hH'
  have hg₁ : ∀ a, g₁ a = f₁ a + dB (S (H a)) + S (H (dA a)) := fun a => rfl
  have hgf : ∀ a, f₂ (g₁ a) = 0 := fun a => by simp only [hg₁, map_add, h₂', hS, hH']
  -- its part of the first kind is triangular
  set U := L ∘ₗ g₁
  have hU : ∀ x z, U (Finsupp.single x 1) z = f₁ (Finsupp.single x 1) (e (Sum.inl z)) +
      dB (S (H (Finsupp.single x 1))) (e (Sum.inl z)) := fun x z => by
    have h0 : L (S (H (dA (Finsupp.single x 1)))) = 0 := hLI _
    rw [show U (Finsupp.single x 1) z = L (g₁ (Finsupp.single x 1)) z from rfl, hg₁, map_add,
      map_add, h0, add_zero, Finsupp.add_apply, hL, hL]
  have hlow : ∀ x z, dB (S (H (Finsupp.single x 1))) (e (Sum.inl z)) ≠ 0 →
      lt (Sum.inl z) (Sum.inl x) := by
    intro x z hz
    set c := Te.symm (H (Finsupp.single x 1))
    have hsum : dB (S (H (Finsupp.single x 1))) =
        c.sum fun y t => t • dB (Finsupp.single (e (Sum.inr y)) 1) := by
      rw [show S (H (Finsupp.single x 1)) = I c from rfl]
      conv_lhs => rw [← c.sum_single]
      simp only [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← map_smul, ← hI, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum, Finsupp.sum_apply] at hz
    obtain ⟨y, hy, hyz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact _root_.trans (dB_lower y z fun h => hyz (by simp [h]))
      (hTinv x y (Finsupp.mem_support_iff.1 hy))
  have hUs : Function.Surjective U := fun a => by
    obtain ⟨v, -, hv⟩ := HS.supported_le_map_of_triangular (T := U) (s := Set.univ)
      (InvImage.wf Sum.inl hwf) (fun x => by
        rw [hU, show dB (S (H (Finsupp.single x 1))) (e (Sum.inl x)) = 0 from
          by_contra fun h => irrefl _ (hlow x x h), add_zero]
        exact f₁_diag x) (fun x z hne hz => by
        rw [hU] at hz
        by_cases h0 : dB (S (H (Finsupp.single x 1))) (e (Sum.inl z)) = 0
        · exact f₁_lower x z hne fun h => hz (by rw [h, h0, add_zero])
        · exact hlow x z h0) (fun _ _ _ _ => trivial) (by simp : a ∈ _)
    exact ⟨v, hv⟩
  refine ⟨S, hS, fun u v h => OrzechProperty.injective_of_surjective_endomorphism U hUs
    (congrArg L h), fun b => ⟨fun hb => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hUs (L b)
    refine ⟨a, ?_⟩
    -- the difference is a copy of a chain of the third complex that `T` takes to zero
    set c : GC →₀ R := Finsupp.comapDomain (e ∘ Sum.inr) (b - g₁ a)
      (e.injective.comp Sum.inr_injective).injOn
    have hc : I c = b - g₁ a := Finsupp.ext fun z => by
      obtain ⟨x | y, rfl⟩ := e.surjective z
      · rw [← hL, ← hL, hLI, map_sub, ← ha]
        exact (congrFun (congrArg DFunLike.coe (sub_self (U a))) x).symm
      · exact hI' c y
    have hc0 : c = 0 := hTb.1 <| by
      rw [map_zero, show T c = f₂ (I c) from rfl, hc, map_sub, hb, hgf, sub_zero]
    rw [hc0, map_zero] at hc
    exact (sub_eq_zero.1 hc.symm).symm
  · rintro ⟨a, rfl⟩
    exact hgf a

/-- **The exact triangle of an ordered pair of maps.**  The generators of the middle complex
correspond by `e` to those of the first and of the third.  For a strict order of the pairs, `f₁`
sends `x` to the copy of `x` plus copies of smaller generators of the first kind plus anything of
the second kind; `f₂` sends the copy of `y` to `y` plus smaller generators; the middle differential
lowers the copies of the second kind into those of the first; and a homotopy from `f₂ f₁` to zero
lowers the order.  Then `f₁` and `f₂` lie in an exact triangle on homology. -/
theorem exists_exact_triangle_of_ordered (e : GA ⊕ GC ≃ GB) (lt : GA ⊕ GC → GA ⊕ GC → Prop)
    [IsStrictOrder (GA ⊕ GC) lt] {dA : (GA →₀ ZMod 2) →ₗ[ZMod 2] (GA →₀ ZMod 2)}
    {dB : (GB →₀ ZMod 2) →ₗ[ZMod 2] (GB →₀ ZMod 2)}
    {dC : (GC →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2)}
    (f₁ : (GA →₀ ZMod 2) →ₗ[ZMod 2] (GB →₀ ZMod 2))
    (f₂ : (GB →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2))
    (H : (GA →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2))
    (h₁ : f₁ ∘ₗ dA = dB ∘ₗ f₁) (h₂ : f₂ ∘ₗ dB = dC ∘ₗ f₂) (hA : dA ∘ₗ dA = 0) (hB : dB ∘ₗ dB = 0)
    (hH : dC ∘ₗ H + H ∘ₗ dA = f₂ ∘ₗ f₁)
    (f₁_diag : ∀ x, f₁ (Finsupp.single x 1) (e (Sum.inl x)) = 1)
    (f₁_lower : ∀ x x', x' ≠ x → f₁ (Finsupp.single x 1) (e (Sum.inl x')) ≠ 0 →
      lt (Sum.inl x') (Sum.inl x))
    (f₂_diag : ∀ y, f₂ (Finsupp.single (e (Sum.inr y)) 1) y = 1)
    (f₂_lower : ∀ y y', y' ≠ y → f₂ (Finsupp.single (e (Sum.inr y)) 1) y' ≠ 0 →
      lt (Sum.inr y') (Sum.inr y))
    (dB_lower : ∀ y x, dB (Finsupp.single (e (Sum.inr y)) 1) (e (Sum.inl x)) ≠ 0 →
      lt (Sum.inl x) (Sum.inr y))
    (H_lower : ∀ x y, H (Finsupp.single x 1) y ≠ 0 → lt (Sum.inr y) (Sum.inl x)) :
    ∃ h : differentialHomology dC →ₗ[ZMod 2] differentialHomology dA,
      Function.Exact (homologyMap f₁ h₁) (homologyMap f₂ h₂) ∧
        Function.Exact (homologyMap f₂ h₂) h ∧ Function.Exact h (homologyMap f₁ h₁) := by
  obtain ⟨R', hR', hinj, hex⟩ := exists_shortExact_of_ordered e lt f₁ f₂ H h₂
    (by rw [add_assoc, hH]; exact LinearMap.ext fun _ => ZModModule.add_self _)
    (fun x => by rw [f₁_diag]; exact isUnit_one) f₁_lower
    (fun y => by rw [f₂_diag]; exact isUnit_one) f₂_lower dB_lower H_lower
  set g₁ := f₁ + dB ∘ₗ R' ∘ₗ H + R' ∘ₗ H ∘ₗ dA
  have hg : g₁ ∘ₗ dA = dB ∘ₗ g₁ := LinearMap.ext fun a => by
    simp only [g₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
      show ∀ v, dA (dA v) = 0 from fun v => LinearMap.congr_fun hA v,
      show ∀ v, dB (dB v) = 0 from fun v => LinearMap.congr_fun hB v,
      show ∀ v, f₁ (dA v) = dB (f₁ v) from fun v => LinearMap.congr_fun h₁ v, map_zero, add_zero]
  have hsurj : Function.Surjective f₂ := fun c => ⟨R' c, hR' c⟩
  have heq : homologyMap g₁ hg = homologyMap f₁ h₁ :=
    homologyMap_eq_of_homotopic hg h₁ (R' ∘ₗ H) (LinearMap.ext fun a => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, g₁]
      abel)
  obtain ⟨h, ha, hb, hc⟩ := exists_exact_triangle_of_shortExact g₁ f₂ hg h₂ hB hinj hsurj hex
  rw [heq] at ha hc
  exact ⟨h, ha, hb, hc⟩

/-- **The second map of an ordered pair whose first complex is exact**: over any commutative ring,
with units as leading entries, it is bijective on homology. -/
theorem bijective_of_ordered (e : GA ⊕ GC ≃ GB) (lt : GA ⊕ GC → GA ⊕ GC → Prop)
    [IsStrictOrder (GA ⊕ GC) lt] {dA : (GA →₀ R) →ₗ[R] (GA →₀ R)}
    {dB : (GB →₀ R) →ₗ[R] (GB →₀ R)} {dC : (GC →₀ R) →ₗ[R] (GC →₀ R)}
    (f₁ : (GA →₀ R) →ₗ[R] (GB →₀ R)) (f₂ : (GB →₀ R) →ₗ[R] (GC →₀ R))
    (H : (GA →₀ R) →ₗ[R] (GC →₀ R)) (hA : Function.Exact dA dA) (hB : dB ∘ₗ dB = 0)
    (h₁ : f₁ ∘ₗ dA = dB ∘ₗ f₁) (h₂ : f₂ ∘ₗ dB = dC ∘ₗ f₂)
    (hH : f₂ ∘ₗ f₁ + dC ∘ₗ H + H ∘ₗ dA = 0)
    (f₁_diag : ∀ x, IsUnit (f₁ (Finsupp.single x 1) (e (Sum.inl x))))
    (f₁_lower : ∀ x x', x' ≠ x → f₁ (Finsupp.single x 1) (e (Sum.inl x')) ≠ 0 →
      lt (Sum.inl x') (Sum.inl x))
    (f₂_diag : ∀ y, IsUnit (f₂ (Finsupp.single (e (Sum.inr y)) 1) y))
    (f₂_lower : ∀ y y', y' ≠ y → f₂ (Finsupp.single (e (Sum.inr y)) 1) y' ≠ 0 →
      lt (Sum.inr y') (Sum.inr y))
    (dB_lower : ∀ y x, dB (Finsupp.single (e (Sum.inr y)) 1) (e (Sum.inl x)) ≠ 0 →
      lt (Sum.inl x) (Sum.inr y))
    (H_lower : ∀ x y, H (Finsupp.single x 1) y ≠ 0 → lt (Sum.inr y) (Sum.inl x)) :
    (∀ b, dB b = 0 → f₂ b ∈ LinearMap.range dC → b ∈ LinearMap.range dB) ∧
      ∀ c, dC c = 0 → ∃ b, dB b = 0 ∧ f₂ b = c := by
  obtain ⟨S, hS, hinj, hex⟩ := exists_shortExact_of_ordered e lt f₁ f₂ H h₂ hH f₁_diag f₁_lower
    f₂_diag f₂_lower dB_lower H_lower
  set g₁ := f₁ + dB ∘ₗ S ∘ₗ H + S ∘ₗ H ∘ₗ dA
  have h₂' := fun b => LinearMap.congr_fun h₂ b
  have hB' := fun b => LinearMap.congr_fun hB b
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h₂' hB'
  have hg : ∀ a, dB (g₁ a) = g₁ (dA a) := fun a => by
    simp only [g₁, LinearMap.comp_apply, LinearMap.add_apply, map_add, hB', hA.apply_apply_eq_zero,
      show ∀ v, f₁ (dA v) = dB (f₁ v) from fun v => LinearMap.congr_fun h₁ v, map_zero, add_zero]
  -- a cycle in the kernel of the second map is a boundary there
  have key : ∀ r, f₂ r = 0 → dB r = 0 → ∃ a, r = dB (g₁ a) := fun r hr hr' => by
    obtain ⟨a, rfl⟩ := (hex r).1 hr
    obtain ⟨a', rfl⟩ := (hA a).1 (hinj (by rw [← hg, hr', map_zero]))
    exact ⟨a', (hg a').symm⟩
  refine ⟨?_, fun c hc => ?_⟩
  · rintro b hb ⟨c, hc⟩
    obtain ⟨a, ha⟩ := key (b - dB (S c)) (by rw [map_sub, h₂', hS, hc, sub_self])
      (by rw [map_sub, hb, hB', sub_zero])
    exact ⟨S c + g₁ a, by rw [map_add, ← ha, add_sub_cancel]⟩
  · obtain ⟨a, ha⟩ := key (dB (S c)) (by rw [h₂', hS, hc]) (hB' _)
    exact ⟨S c - g₁ a, by rw [map_sub, ← ha, sub_self],
      by rw [map_sub, hS, hex.apply_apply_eq_zero, sub_zero]⟩

end Ordered

end FloerAnalysis.Surgery
