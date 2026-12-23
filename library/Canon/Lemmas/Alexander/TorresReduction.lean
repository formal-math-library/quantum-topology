/-
The multivariable Alexander polynomial of a link with the variable of one component set to one.
-/
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Alexander.SublinkGroup
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraidEmptyWord
import Canon.Lemmas.Burau.TrivialComponentOrder
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Lemmas.RingTheory.GroupRingPi

/-!
# The Alexander polynomial of a link with the last variable set to one

A link in the 3-sphere with at least two components is a closed braid, and its group is presented
by the Artin relators of the braid word.  Setting the generators of the last component to one
presents the group of the link without this component.  In the coloured Burau matrix the colour
of the strands of this component becomes one, and a principal cofactor splits into one minus the
product of the colours that these strands pass, whose exponents are linking numbers, and the
cofactor of the other strands.

## Main results

* `Knot.Link.exists_presentation_sphere`: the groups of a link with at least two components and
  of the link without its last component have finite presentations.
* `Knot.Link.associated_mapDomain_castSucc_of_two_le`,
  `Knot.Link.associated_mapDomain_castSucc_of_eq_one`: the polynomial at the last variable one.
-/

open scoped Manifold

open Metric AddMonoidAlgebra

namespace Braid

variable {m N : ℕ} {w : List (Fin (N - 1) × Bool)} {f : Fin m → Fin N}
  {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The exponents passed by a component.**  If a coordinate `p` of the colours is `-1` on the
strands of the component `b` and `0` on the others, then the strands of another component `a`
pass the product whose coordinate `p` is minus the linking number of `a` and `b`. -/
theorem IsClosedBraidFrom.sum_passProd (hC : IsClosedBraidFrom w f C) (cmp : Fin N → Fin m)
    (hcmp : ∀ k, (strandPerm w).SameCycle (f (cmp k)) k) {A : Type*} [AddCommGroup A]
    (χ : FreeGroup (Fin N) →* Multiplicative A) (p : A →+ ℤ) {a b : Fin m} (hab : a ≠ b)
    (hχ : ∀ k, p (χ (FreeGroup.of k)).toAdd = if cmp k = b then -1 else 0) :
    ∑ k with cmp k = a, p (Burau.passProd w (fun j => χ (FreeGroup.of j)) k).toAdd =
      -C.linkingNumber a b := by
  have hiff : ∀ c k, cmp k = c ↔ ReshetikhinTuraev.Component.mk w k =
      ReshetikhinTuraev.Component.mk w (f c) := fun c k => by
    rw [ReshetikhinTuraev.Component.mk_eq_mk_iff]
    exact ⟨fun h => h ▸ (hcmp k).symm, fun h => (hC.1 k).unique (hcmp k) h.symm⟩
  have hσ : ∀ k, cmp (strandPerm w k) = cmp k := fun k =>
    (hC.1 _).unique (hcmp _) (Equiv.Perm.sameCycle_apply_right.2 (hcmp k))
  have h := Burau.two_mul_sum_passProd_of_comp_eq w (fun k => if cmp k = a then 1 else 0)
    (fun k => if cmp k = b then -1 else 0) (fun k => by simp only [hσ]) (fun k => by simp only [hσ])
  have hpass : ∀ k, p (Burau.passProd w (fun j => χ (FreeGroup.of j)) k).toAdd =
      (Burau.passProd w (fun j => Multiplicative.ofAdd (if cmp j = b then (-1 : ℤ) else 0))
        k).toAdd := fun k => by
    refine (congrArg Multiplicative.toAdd
      (Burau.map_passProd (AddMonoidHom.toMultiplicative p) w _ k)).trans ?_
    exact congrArg (fun c => (Burau.passProd w c k).toAdd)
      (funext fun j => congrArg Multiplicative.ofAdd (hχ j))
  have hsum : ∑ x, ∑ y, (if cmp x = a then 1 else 0 : ℤ) * (if cmp y = b then -1 else 0) *
      ReshetikhinTuraev.crossing w x y = -(2 * C.linkingNumber a b) := by
    rw [ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hC hab,
      ReshetikhinTuraev.two_mul_linkingMatrix, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [← hiff]
    by_cases hx : cmp x = a <;> by_cases hy : cmp y = b <;> simp [hx, hy]
  rw [hsum] at h
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, ← hpass] at h
  linarith

end Braid

namespace Knot

namespace Link

variable {n : ℕ}

/-- Isotopic links in the 3-sphere have isomorphic groups. -/
theorem IsotopicB.exists_mulEquiv_fundamentalGroup_sphere
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (y : L'.complement) :
    ∃ x : L.complement,
      Nonempty (FundamentalGroup L'.complement y ≃* FundamentalGroup L.complement x) := by
  obtain ⟨Ψ, -, -, h1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : L.mapDiffeo (Ψ 1) = L' := Link.ext h1
  exact ⟨_, ⟨MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective (mapDiffeoComplementHomeomorph L (Ψ 1)) y)⟩⟩

/-- **Alexander's theorem in the 3-sphere**: a link with at least two components is isotopic to
the closed braid of a word on at least two strands. -/
theorem exists_isClosedBraidFrom_isotopic_toSphere (hn : 0 < n)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    ∃ (N : ℕ) (w : List (Fin (N - 1) × Bool)) (f : Fin (n + 1) → Fin N)
      (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      2 ≤ N ∧ Braid.IsClosedBraidFrom w f C ∧ L.IsotopicB C.toSphere := by
  obtain ⟨k, hk⟩ := exists_isotopic_toSphere L
  obtain ⟨k', hkk', hbr⟩ := k.exists_isotopic_braided
  obtain ⟨N, β, w, C, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure (K := k') hbr
  have hinj : Function.Injective f := fun a b hab =>
    (hf.1 (f a)).unique (Equiv.Perm.SameCycle.refl _ _) (hab ▸ Equiv.Perm.SameCycle.refl _ _)
  have h2 := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h2
  exact ⟨N, w, f, C, by omega, hf, (hk.trans hkk'.toSphere).trans hiso.symm.toSphere⟩

variable {N : ℕ} {w : List (Fin (N - 1) × Bool)} {f : Fin (n + 1) → Fin N}
  {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}

/-- **A closed braid without its last component.**  The groups of a closed braid and of the
closed braid without its last component have finite presentations, and the polynomial of the
first at the last variable one is that of the second times `t^l - 1`, for the linking numbers `l`
with the last component, divided by `t - 1` in the case of two components. -/
theorem exists_presentation_and_reduction (hn : 0 < n) (hN : 2 ≤ N)
    (hC : Braid.IsClosedBraidFrom w f C) :
    (∃ (x : C.toSphere.complement) (k m : ℕ) (r : Fin m → FreeGroup (Fin k)),
      Nonempty (PresentedGroup (Set.range r) ≃* FundamentalGroup C.toSphere.complement x)) ∧
    (∃ (y : (C.toSphere.sublink Fin.castSuccEmb).complement) (k m : ℕ)
      (r : Fin m → FreeGroup (Fin k)), Nonempty (PresentedGroup (Set.range r) ≃*
        FundamentalGroup (C.toSphere.sublink Fin.castSuccEmb).complement y)) ∧
    ∀ Δ Δ', C.toSphere.IsMultivariableAlexanderPolynomial Δ →
      (C.toSphere.sublink Fin.castSuccEmb).IsMultivariableAlexanderPolynomial Δ' →
      (2 ≤ n → Associated (mapDomain (fun (s : Fin (n + 1) → ℤ) (i : Fin n) => s i.castSucc) Δ)
        ((single (fun i : Fin n => C.linkingNumber i.castSucc (Fin.last n)) 1 - 1) * Δ')) ∧
      (n = 1 → ∀ i : Fin n, Associated ((single (Pi.single i 1) 1 - 1) *
          mapDomain (fun (s : Fin (n + 1) → ℤ) (i : Fin n) => s i.castSucc) Δ)
        ((single (fun i : Fin n => C.linkingNumber i.castSucc (Fin.last n)) 1 - 1) * Δ')) := by
  classical
  have := C.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty C.toSphere.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := C.toSphere.exists_monoidHom_meridian x
  obtain ⟨E, hE⟩ := hC.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hN x
  let π : FreeGroup (Fin N) →* FundamentalGroup C.toSphere.complement x :=
    E.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w)))
  have hπ : Function.Surjective π := Alexander.surjective_comp_presentedGroup_mk _ E
  have hπker : π.ker = Subgroup.normalClosure (Set.range (Braid.artinRelator w)) :=
    Alexander.ker_comp_presentedGroup_mk _ E
  -- the components of the strands
  choose cmp hcmp using fun k => (hC.1 k).exists
  have hcu : ∀ {c k}, (Braid.strandPerm w).SameCycle (f c) k → cmp k = c := fun h =>
    (hC.1 _).unique (hcmp _) h
  have hcmpf : ∀ c, cmp (f c) = c := fun c => hcu (Equiv.Perm.SameCycle.refl _ _)
  have hψk : ∀ k, ψ (π (FreeGroup.of k)) =
      Multiplicative.ofAdd (-Pi.single (cmp k) (1 : ℤ)) := fun k => by
    have h := hmer _ _ (hE (cmp k) k (hcmp k))
    rw [map_inv, inv_eq_iff_eq_inv] at h
    exact h
  -- the strands that are kept
  let e : Fin (Fintype.card {k : Fin N // cmp k ≠ Fin.last n}) → Fin N :=
    fun b => ((Fintype.equivFin {k : Fin N // cmp k ≠ Fin.last n}).symm b : Fin N)
  have he : Function.Injective e := Subtype.val_injective.comp (Equiv.injective _)
  have hrange : ∀ k, k ∉ Set.range e ↔ cmp k = Fin.last n := fun k => by
    refine ⟨fun h => ?_, ?_⟩
    · by_contra h'
      exact h ⟨Fintype.equivFin _ ⟨k, h'⟩, by simp [e]⟩
    · rintro h ⟨b, rfl⟩
      exact ((Fintype.equivFin {k : Fin N // cmp k ≠ Fin.last n}).symm b).2 h
  have hcyc : ∀ k, k ∉ Set.range e ↔ (Braid.strandPerm w).SameCycle (f (Fin.last n)) k := fun k =>
    (hrange k).trans ⟨fun h => h ▸ hcmp k, hcu⟩
  have hstable : ∀ k ∉ Set.range e, Braid.strandPerm w k ∉ Set.range e := fun k hk =>
    (hcyc _).2 (Equiv.Perm.sameCycle_apply_right.2 ((hcyc k).1 hk))
  have hkept : ∀ i : Fin n, ∃ b, e b = f i.castSucc := fun i => by
    by_contra h
    have h' := (hrange (f i.castSucc)).1 fun ⟨b, hb⟩ => h ⟨b, hb⟩
    rw [hcmpf] at h'
    exact (Fin.castSucc_lt_last i).ne h'
  -- the group without the last component
  obtain ⟨y, j, hj, hjmer, hjker⟩ := C.toSphere.exists_monoidHom_sublink_castSucc x
  have hlastmer : ∀ k ∉ Set.range e,
      C.toSphere.IsMeridian (Fin.last n) (π (FreeGroup.of k))⁻¹ := fun k hk =>
    hE (Fin.last n) k ((hcyc k).1 hk)
  have hkill : ∀ k ∉ Set.range e, j (π (FreeGroup.of k)) = 1 := fun k hk => by
    have h : (π (FreeGroup.of k))⁻¹ ∈ j.ker := by
      rw [hjker _ (hlastmer k hk)]
      exact Subgroup.subset_normalClosure rfl
    exact inv_eq_one.1 ((map_inv j _).symm.trans (MonoidHom.mem_ker.1 h))
  have hflast : f (Fin.last n) ∉ Set.range e := (hrange _).2 (hcmpf _)
  obtain ⟨π', hπ'of, hπ'comp, hπ', hπ'ker⟩ := Alexander.exists_presentation_keepGen he
    (Braid.artinRelator w) π hπ hπker j hj hkill (by
      rw [hjker _ (hlastmer _ hflast)]
      refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      exact inv_mem (Subgroup.subset_normalClosure ⟨_, ⟨_, hflast, rfl⟩, rfl⟩))
  refine ⟨⟨x, N, N, Braid.artinRelator w, ⟨E⟩⟩, ⟨y, _, N, _,
    ⟨(QuotientGroup.quotientMulEquivOfEq hπ'ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π' hπ')⟩⟩, fun Δ Δ' hΔ hΔ' => ?_⟩
  obtain ⟨ψ', hψ', hker', hmer'⟩ :=
    (C.toSphere.sublink Fin.castSuccEmb).exists_monoidHom_meridian y
  -- the colours with the last variable set to one
  let F : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
    AddMonoidHom.pi fun i => Pi.evalAddMonoidHom (fun _ : Fin (n + 1) => ℤ) i.castSucc
  let χ : FreeGroup (Fin N) →* Multiplicative (Fin n → ℤ) :=
    (AddMonoidHom.toMultiplicative F).comp (ψ.comp π)
  have hχk : ∀ k, χ (FreeGroup.of k) =
      Multiplicative.ofAdd (F (-Pi.single (cmp k) (1 : ℤ))) := fun k => by
    change Multiplicative.ofAdd (F (ψ (π (FreeGroup.of k))).toAdd) = _
    rw [hψk]
    rfl
  have hχrel : ∀ k, χ (Braid.artinRelator w k) = 1 := fun k => by
    rw [MonoidHom.comp_apply, Alexander.comp_relator_eq_one _ π ψ hπker k, map_one]
  have hψ'b : ∀ (i : Fin n) b, cmp (e b) = i.castSucc →
      ψ' (π' (FreeGroup.of b)) = Multiplicative.ofAdd (-Pi.single i (1 : ℤ)) := fun i b hb => by
    have h := hmer' i _ (hjmer i _ (hE i.castSucc (e b) (hb ▸ hcmp (e b))))
    rw [map_inv, map_inv, inv_eq_iff_eq_inv] at h
    rw [hπ'of]
    exact h
  have hFsingle : ∀ i : Fin n, F (-Pi.single i.castSucc (1 : ℤ)) = -Pi.single i 1 := fun i => by
    funext i'
    change (-Pi.single i.castSucc (1 : ℤ) : Fin (n + 1) → ℤ) i'.castSucc = _
    simp [Pi.single_apply, Fin.castSucc_inj]
  have hcomp : (ψ'.comp π').comp (Alexander.keepGen e) = χ := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    by_cases hk : k ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hk
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 fun h =>
        ((hrange (e b)).2 h) ⟨b, rfl⟩
      rw [MonoidHom.comp_apply, Alexander.keepGen_of_apply he, MonoidHom.comp_apply,
        hψ'b i b hi.symm, hχk, ← hi, hFsingle]
    · rw [MonoidHom.comp_apply, Alexander.keepGen_of_notMem hk, map_one, hχk,
        (hrange k).1 hk, ← ofAdd_zero]
      congr 1
      funext i
      simp [F]
  -- the orders for these homomorphisms
  have := isGCDMonoid_int_pi (n + 1)
  have := isNoetherianRing_int_pi (n + 1)
  have := isGCDMonoid_int_pi n
  have := isNoetherianRing_int_pi n
  have hord : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
      (Alexander.MultiModule ψ hψ) Δ := by
    obtain ⟨Δ₁, hΔ₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
      (M := Alexander.MultiModule ψ hψ)
    exact hΔ₁.of_associated (hΔ.associated_sphere ⟨x, ψ, hψ, hker, hmer, hΔ₁⟩).symm
  -- a principal cofactor at a strand of another component
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨b₀, hb₀⟩ := hkept i₀
  have hb₀cmp : cmp (e b₀) = i₀.castSucc := by rw [hb₀, hcmpf]
  have hadj := Burau.associated_adjugate_one_sub_foxMatrix w E ψ hψ hord (e b₀)
    (f (Fin.last n)) (by
      change IsRelPrime (single (ψ (π (FreeGroup.of (e b₀)))).toAdd (1 : ℤ) - 1 :
          AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
        (single (ψ (π (FreeGroup.of (f (Fin.last n))))).toAdd (1 : ℤ) - 1)
      rw [hψk, hψk, hb₀cmp, hcmpf, toAdd_ofAdd, toAdd_ofAdd]
      exact isRelPrime_single_neg_sub_one (Fin.castSucc_lt_last i₀).ne)
  let G : AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ) →+* AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    mapDomainRingHom ℤ F
  have hmap : G ((1 - Burau.foxMatrix w (ψ.comp π)).adjugate (e b₀) (e b₀)) =
      (1 - Burau.foxMatrix w χ).adjugate (e b₀) (e b₀) := by
    rw [show Burau.foxMatrix w χ = G.mapMatrix (Burau.foxMatrix w (ψ.comp π)) from
        Burau.foxMatrix_comp F w (ψ.comp π), ← map_one G.mapMatrix, ← map_sub G.mapMatrix,
      ← RingHom.map_adjugate]
    rfl
  have hleft := Associated.map G hadj
  rw [hmap, map_mul, Burau.adjugate_one_sub_foxMatrix_of_trivial w χ hχrel he hcyc
    (fun k hk => Burau.apply_eq_one_of_notMem χ π' ψ' hcomp hk) b₀] at hleft
  -- the exponent is minus the vector of linking numbers
  let l : Fin n → ℤ := fun i => C.linkingNumber i.castSucc (Fin.last n)
  have hexp : ∑ k with k ∉ Set.range e,
      (Burau.passProd w (fun j => χ (FreeGroup.of j)) k).toAdd = -l := by
    rw [Finset.filter_congr fun k _ => hrange k]
    funext i
    simp only [Finset.sum_apply, Pi.neg_apply, l]
    rw [linkingNumber_symm]
    refine hC.sum_passProd cmp hcmp χ (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i)
      (Fin.castSucc_lt_last i).ne' fun k => ?_
    rw [hχk, toAdd_ofAdd]
    change -(Pi.single (cmp k) (1 : ℤ) : Fin (n + 1) → ℤ) i.castSucc = _
    simp [Pi.single_apply, eq_comm]
    split <;> simp
  have hGq : G (single (ψ (π (FreeGroup.of (e b₀)))).toAdd (1 : ℤ) - 1) =
      single (-Pi.single i₀ (1 : ℤ)) (1 : ℤ) - 1 := by
    rw [map_sub, map_one, hψk, hb₀cmp, toAdd_ofAdd, mapDomainRingHom_apply, mapDomain_single,
      hFsingle]
  rw [hexp] at hleft
  replace hleft : Associated
      ((1 - single (-l) 1) * ((1 - Burau.foxMatrix w χ).submatrix e e).adjugate b₀ b₀)
      ((single (-Pi.single i₀ 1) 1 - 1) * G Δ) := hGq ▸ hleft
  have hGΔ : G Δ = mapDomain (fun (s : Fin (n + 1) → ℤ) (i : Fin n) => s i.castSucc) Δ := rfl
  -- signs
  have hneg : ∀ a : Fin n → ℤ, Associated (single (-a) (1 : ℤ) - 1) (single a 1 - 1) := fun a => by
    refine ⟨-Burau.monomialUnit (Multiplicative.ofAdd a), ?_⟩
    rw [Units.val_neg, Burau.monomialUnit_val, toAdd_ofAdd, sub_mul, one_mul, mul_neg,
      single_mul_single, neg_add_cancel, mul_one, ← one_def]
    ring
  have hone : Associated (1 - single (-l) (1 : ℤ)) (single l 1 - 1) :=
    (Associated.of_eq (neg_sub _ _).symm).trans ((Associated.neg_left (Associated.refl _)).trans
      (hneg l))
  rw [← hGΔ]
  refine ⟨fun hn2 => ?_, fun hn1 i => ?_⟩
  · have hord' : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ))
        (Alexander.MultiModule ψ' hψ') Δ' := by
      obtain ⟨Δ₁, hΔ₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
        (M := Alexander.MultiModule ψ' hψ')
      exact hΔ₁.of_associated (hΔ'.associated_sphere ⟨y, ψ', hψ', hker', hmer', hΔ₁⟩).symm
    obtain ⟨b₁, hb₁⟩ := hkept ⟨1, hn2⟩
    have hblock := Burau.associated_adjugate_submatrix_of_isRelPrime w χ π' ψ' hπ' hπ'ker hψ'
      hcomp hχrel he hstable hord' b₀ b₁ (by
        rw [hψ'b i₀ b₀ hb₀cmp, hψ'b _ b₁ (by rw [hb₁, hcmpf]), toAdd_ofAdd, toAdd_ofAdd]
        exact isRelPrime_single_neg_sub_one fun h => by simp [i₀, Fin.ext_iff] at h)
    rw [hψ'b i₀ b₀ hb₀cmp, toAdd_ofAdd] at hblock
    have hne : (single (-Pi.single i₀ (1 : ℤ)) (1 : ℤ) - 1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) ≠ 0 :=
      fun h => (prime_single_sub_one i₀).ne_zero
        ((associated_zero_iff_eq_zero _).1 ((hneg _).symm.trans (Associated.of_eq h)))
    have h := hleft.symm.trans ((hone.mul_mul hblock).trans (Associated.of_eq (mul_left_comm _ _ _)))
    exact h.of_mul_left (Associated.refl _) hne
  · subst hn1
    obtain rfl : i = i₀ := Subsingleton.elim _ _
    have hgen : ∀ a : Fin 1 → ℤ, ∃ k : ℤ, a = k • (ψ' (π' (FreeGroup.of b₀))).toAdd := fun a =>
      ⟨-a 0, by
        rw [hψ'b i₀ b₀ hb₀cmp, toAdd_ofAdd]
        funext k
        rw [Subsingleton.elim k i₀, Subsingleton.elim (0 : Fin 1) i₀]
        simp⟩
    have hne : (single (ψ' (π' (FreeGroup.of b₀))).toAdd (1 : ℤ) - 1 :
        AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ≠ 0 := by
      rw [hψ'b i₀ b₀ hb₀cmp, toAdd_ofAdd]
      exact fun h => (prime_single_sub_one i₀).ne_zero
        ((associated_zero_iff_eq_zero _).1 ((hneg _).symm.trans (Associated.of_eq h)))
    have hblock : Associated (((1 - Burau.foxMatrix w χ).submatrix e e).adjugate b₀ b₀) Δ' :=
      IsMultivariableAlexanderPolynomial.associated_sphere ⟨y, ψ', hψ', hker', hmer',
        Burau.isOrder_adjugate_submatrix_of_generator w χ π' ψ' hπ' hπ'ker hψ' hcomp hχrel he
          hstable b₀ hgen hne⟩ hΔ'
    exact ((hneg _).symm.mul_right _).trans (hleft.symm.trans (hone.mul_mul hblock))

variable (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))

/-- The groups of a link with at least two components and of the link without its last component
have finite presentations. -/
theorem exists_presentation_sphere (hn : 0 < n) :
    (∃ (x : L.complement) (k m : ℕ) (r : Fin m → FreeGroup (Fin k)),
      Nonempty (PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)) ∧
    ∃ (y : (L.sublink Fin.castSuccEmb).complement) (k m : ℕ) (r : Fin m → FreeGroup (Fin k)),
      Nonempty (PresentedGroup (Set.range r) ≃*
        FundamentalGroup (L.sublink Fin.castSuccEmb).complement y) := by
  obtain ⟨N, w, f, C, hN, hC, hiso⟩ := exists_isClosedBraidFrom_isotopic_toSphere hn L
  obtain ⟨⟨x, k, m, r, ⟨E⟩⟩, ⟨y, k', m', r', ⟨E'⟩⟩, -⟩ :=
    exists_presentation_and_reduction hn hN hC
  obtain ⟨x₁, ⟨Φ⟩⟩ := hiso.exists_mulEquiv_fundamentalGroup_sphere x
  obtain ⟨y₁, ⟨Φ'⟩⟩ := (hiso.sublink Fin.castSuccEmb).exists_mulEquiv_fundamentalGroup_sphere y
  exact ⟨⟨x₁, k, m, r, ⟨E.trans Φ⟩⟩, y₁, k', m', r', ⟨E'.trans Φ'⟩⟩

variable {L}

/-- **The last variable set to one, at least three components.** -/
theorem associated_mapDomain_castSucc_of_two_le (hn : 2 ≤ n)
    {Δ : AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ)} (hΔ : L.IsMultivariableAlexanderPolynomial Δ)
    {Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hΔ' : (L.sublink Fin.castSuccEmb).IsMultivariableAlexanderPolynomial Δ') :
    Associated (mapDomain (fun (s : Fin (n + 1) → ℤ) (i : Fin n) => s i.castSucc) Δ)
      ((single (fun i : Fin n => L.sphereLinkingNumber i.castSucc (Fin.last n)) 1 - 1) * Δ') := by
  obtain ⟨N, w, f, C, hN, hC, hiso⟩ :=
    exists_isClosedBraidFrom_isotopic_toSphere (Nat.lt_of_lt_of_le zero_lt_two hn) L
  simp only [sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
  exact ((exists_presentation_and_reduction (Nat.lt_of_lt_of_le zero_lt_two hn) hN hC).2.2 Δ Δ'
    ((hiso.isMultivariableAlexanderPolynomial_iff Δ).1 hΔ)
    (((hiso.sublink Fin.castSuccEmb).isMultivariableAlexanderPolynomial_iff Δ').1 hΔ')).1 hn

/-- **The second variable set to one.** -/
theorem associated_mapDomain_castSucc_of_eq_one
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (hΔ : L.IsMultivariableAlexanderPolynomial Δ)
    {Δ' : AddMonoidAlgebra ℤ (Fin 1 → ℤ)}
    (hΔ' : (L.component 0).IsMultivariableAlexanderPolynomial Δ') :
    Associated ((single (fun _ => 1) 1 - 1) *
        mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ)
      ((single (fun _ => L.sphereLinkingNumber 0 1) 1 - 1) * Δ') := by
  obtain ⟨N, w, f, C, hN, hC, hiso⟩ := exists_isClosedBraidFrom_isotopic_toSphere one_pos L
  have hsub : L.sublink Fin.castSuccEmb = L.component 0 := Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    rfl
  rw [← hsub] at hΔ'
  have h := ((exists_presentation_and_reduction one_pos hN hC).2.2 Δ Δ'
    ((hiso.isMultivariableAlexanderPolynomial_iff Δ).1 hΔ)
    (((hiso.sublink Fin.castSuccEmb).isMultivariableAlexanderPolynomial_iff Δ').1 hΔ')).2 rfl 0
  have h1 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ => 1 :=
    funext fun i => by rw [Subsingleton.elim i 0, Pi.single_eq_same]
  have h2 : (fun (s : Fin 2 → ℤ) (i : Fin 1) => s i.castSucc) = fun s _ => s 0 :=
    funext fun s => funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have h3 : (fun i : Fin 1 => C.linkingNumber i.castSucc (Fin.last 1)) =
      fun _ => L.sphereLinkingNumber 0 1 :=
    funext fun i => by
      rw [Subsingleton.elim i 0, sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
      rfl
  rw [h1, h2, h3] at h
  exact h

end Link

end Knot
