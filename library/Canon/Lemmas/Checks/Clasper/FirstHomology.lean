/-
Surgery on a connected allowable graph clasper preserves the first homology.
-/
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# The first homology under surgery on claspers

Habiro recalls the theorem of Matveev that two closed 3-manifolds are related by surgeries on
claspers with a node exactly when some isomorphism of their first homology groups preserves the
torsion linking pairing. This file proves that such surgeries do not change the first homology.

* `Checks.Clasper.exists_mulEquiv_meridian`: an automorphism of the first homology of the complement
  of the link of a clasper carries the meridians to the parallels.
* `Checks.Clasper.nonempty_abelianization_mulEquiv`: surgery on a connected allowable graph clasper
  preserves the abelianised fundamental group.
* `Checks.Clasper.nonempty_homology_addEquiv_of_isYSurgery`,
  `Checks.Clasper.nonempty_homology_addEquiv_of_yEquivalent`: two connected closed 3-manifolds that
  are related by a `Y_n`-surgery, or by a chain of them, have isomorphic first homology groups.
-/

open scoped Manifold ContDiff
open FundamentalGroup

namespace Checks.Clasper

open _root_.Clasper

/-- Let `m j` and `l j` be elements of a commutative group, the classes of the meridian and of the
parallel of the component `j` of a link, and let `partner` be an involution of the components.
Suppose that each component `x` of a set `N`, which contains `x` or its partner for every `x`, has a
homomorphism to the integers that is `1` on its meridian, `±1` on the parallel of its partner and
`0` on the other meridians and parallels, and that its parallel is the meridian of its partner, up
to inversion. Then an automorphism of the group carries each meridian to the parallel of the
partner, up to inversion. -/
theorem exists_mulEquiv {ι H : Type*} [Fintype ι] [DecidableEq ι] [CommGroup H] (N : Finset ι)
    (partner : ι → ι) (m l : ι → H) (I : ι → H →* Multiplicative ℤ) (τ : ι → ℤˣ)
    (hpartner : ∀ j, partner (partner j) = j) (hN : ∀ y, y ∉ N → partner y ∈ N)
    (hIm : ∀ x ∈ N, ∀ j, I x (m j) = Multiplicative.ofAdd (if j = x then 1 else 0))
    (hIl : ∀ x ∈ N, ∀ j, I x (l j) = Multiplicative.ofAdd (if j = partner x then (τ x : ℤ) else 0))
    (hl : ∀ x ∈ N, ∃ u : ℤˣ, l x = m (partner x) ^ (u : ℤ)) :
    ∃ α : H ≃* H, ∀ j, ∃ u : ℤˣ, α (m j) = l (partner j) ^ (u : ℤ) := by
  have hsq (u : ℤˣ) (h : H) : (h ^ (u : ℤ)) ^ (u : ℤ) = h := by
    rw [← zpow_mul, Int.units_coe_mul_self, zpow_one]
  let k (y : ι) : H := l y * m (partner y) ^ (-(τ (partner y) : ℤ))
  have hIk : ∀ x ∈ N, ∀ y, I x (k y) = 1 := by
    intro x hx y
    rw [map_mul, map_zpow, hIm x hx, hIl x hx]
    by_cases h : partner y = x
    · rw [if_pos h, if_pos (by rw [← h, hpartner]), h, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    · rw [if_neg h, if_neg fun h' ↦ h (by rw [h', hpartner])]
      simp
  let F (ε : ℤ) : H →* H := MonoidHom.id H * ∏ y ∈ Nᶜ,
    (zpowersHom H (k y ^ (ε * (τ (partner y) : ℤ)))).comp (I (partner y))
  have hF (ε : ℤ) (h : H) :
      F ε h = h * ∏ y ∈ Nᶜ, (k y ^ (ε * (τ (partner y) : ℤ))) ^ (I (partner y) h).toAdd := by
    simp only [F, MonoidHom.mul_apply, MonoidHom.finsetProd_apply]
    rfl
  have hIF (ε : ℤ) (h : H) {x : ι} (hx : x ∈ N) : I x (F ε h) = I x h := by
    rw [hF, map_mul, map_prod, Finset.prod_eq_one fun y _ ↦ by rw [map_zpow, map_zpow, hIk x hx,
      one_zpow, one_zpow], mul_one]
  have hFF (ε : ℤ) (h : H) : F (-ε) (F ε h) = h := by
    rw [hF (-ε), hF ε h, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
    intro y hy
    rw [← hF ε h, hIF ε h (hN y (Finset.mem_compl.1 hy)), ← mul_zpow, ← zpow_add]
    simp
  refine ⟨(F 1).toMulEquiv (F (-1)) (MonoidHom.ext fun h ↦ hFF 1 h)
    (MonoidHom.ext fun h ↦ by simpa using hFF (-1) h), fun j ↦ ?_⟩
  change ∃ u : ℤˣ, F 1 (m j) = _
  by_cases hj : partner j ∈ N
  · obtain ⟨u, hu⟩ := hl _ hj
    rw [hpartner] at hu
    refine ⟨u, ?_⟩
    rw [hu, hsq, hF, Finset.prod_eq_one, mul_one]
    intro y hy
    rw [hIm _ (hN y (Finset.mem_compl.1 hy)), if_neg]
    · simp
    · rintro rfl
      rw [hpartner] at hj
      exact Finset.mem_compl.1 hy hj
  · refine ⟨τ j, ?_⟩
    rw [hF, Finset.prod_eq_single_of_mem (partner j) (Finset.mem_compl.2 hj), hpartner,
      hIm j (by simpa [hpartner] using hN _ hj), if_pos rfl]
    · simp only [k, hpartner]
      rw [toAdd_ofAdd, zpow_one, one_mul, mul_zpow, ← zpow_mul, neg_mul, Int.units_coe_mul_self,
        mul_left_comm]
      simp
    · intro y hy hyj
      rw [hIm _ (hN y (Finset.mem_compl.1 hy)), if_neg]
      · simp
      · rintro rfl
        exact hyj (hpartner y).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Let the solid tori of a tube around a link in a path-connected 3-manifold be those of the framed
link of a graph clasper with an atlas of star charts, without disk-leaves, with a node and with a
connected incidence graph. Then an automorphism of the abelianised fundamental group of the
complement carries the meridian of each component to the parallel of another one, up to inversion,
and all parallels occur. -/
theorem exists_mulEquiv_meridian [PathConnectedSpace M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (b : L.complementOf Finset.univ) :
    ∃ (partner : Fin c → Fin c) (m l : Fin c → FundamentalGroup (L.complementOf Finset.univ) b)
      (α : Abelianization (FundamentalGroup (L.complementOf Finset.univ) b) ≃*
        Abelianization (FundamentalGroup (L.complementOf Finset.univ) b)),
      (∀ j, partner (partner j) = j) ∧
      (∀ j, RepresentsLoop (m j) (T.meridianOf Finset.univ j)) ∧
      (∀ j, ∃ ℓ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) ∧ RepresentsLoop (l j) ℓ) ∧
      ∀ j, ∃ u : ℤˣ, α (Abelianization.of (m j)) = Abelianization.of (l (partner j)) ^ (u : ℤ) := by
  classical
  obtain ⟨N, partner, m, l, I, τ, hm, hl, hpartner, hNp, hIm, hIl, hN, hep⟩ :=
    h.exists_winding_data hcon hd hn T e hT b
  refine ⟨partner, m, l, ?_⟩
  suffices hnode : ∀ x ∈ N, ∃ u : ℤˣ,
      Abelianization.of (l x) = Abelianization.of (m (partner x)) ^ (u : ℤ) by
    obtain ⟨α, hα⟩ := exists_mulEquiv N partner (fun j ↦ Abelianization.of (m j))
      (fun j ↦ Abelianization.of (l j)) (fun x ↦ Abelianization.lift (I x)) τ hpartner hNp
      (fun x hx j ↦ by simpa using hIm x hx j) (fun x hx j ↦ by simpa using hIl x hx j) hnode
    exact ⟨α, hpartner, hm, hl, hα⟩
  intro x hx
  let S : Finset (Fin c) := Nᶜ
  let ψ : FundamentalGroup (L.complementOf Finset.univ) b →* Abelianization _ :=
    Abelianization.of * ∏ y ∈ N, (zpowersHom _ (Abelianization.of (m y))⁻¹).comp (I y)
  have hψm (j : Fin c) : ψ (m j) = Abelianization.of (m j) *
      if j ∈ N then (Abelianization.of (m j))⁻¹ ^ (1 : ℤ) else 1 :=
    SurgeryAlgebra.mul_prod_zpowersHom_comp_apply_of_ite _ N _ I (fun _ ↦ 1) j _
      fun y hy ↦ by simpa using hIm y hy j
  have hψl : ψ (l x) = Abelianization.of (l x) *
      if partner x ∈ N then (Abelianization.of (m (partner x)))⁻¹ ^ (τ (partner x) : ℤ) else 1 :=
    SurgeryAlgebra.mul_prod_zpowersHom_comp_apply_of_ite _ N _ I (fun y ↦ (τ y : ℤ)) (partner x) _
      fun y hy ↦ by
        rw [hIl y hy x]
        congr 1
        exact if_congr ⟨fun h ↦ by rw [h, hpartner], fun h ↦ by rw [← h, hpartner]⟩ rfl rfl
  obtain ⟨ψ₁, hψ₁⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.subset_univ S) ψ
    fun i _ hi ↦ KillsLoop.of_representsLoop (hm i) (by
      rw [hψm, if_pos (by simpa [S] using hi)]
      simp)
  obtain ⟨v, k, hvk⟩ := (hN x).1 hx
  obtain ⟨lam, mu, hlam, hmu, hhom⟩ :=
    h.exists_homotopic_parallel_meridian T e hT v k S fun j hj ↦ by
      rcases hplj : ends.symm (e j) with l₀ | d | ⟨v', k'⟩
      · exact ⟨l₀, by rw [← hplj]; simp⟩
      · exact (hd ▸ d).elim0
      · exact absurd ((hN j).2 ⟨v', k', by rw [← hplj]; simp⟩) (Finset.mem_compl.1 hj)
  obtain ⟨par, hpar, hlpar⟩ := hl x
  have h₁ : RepresentsLoop
      (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ S)) b (l x)) mu :=
    ((hlpar.map (L.inclusionOf (Finset.subset_univ S))).of_homotopic
      (homotopic_parallel_neg T S x (fun z ↦ hpar z) fun z ↦ by
        rw [hlam z, ← hvk, Equiv.symm_apply_apply])).of_homotopic hhom
  have h₂ : RepresentsLoop
      (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ S)) b (m (partner x)))
      (T.meridianOf S (partner x)) := (hm _).map (L.inclusionOf (Finset.subset_univ S))
  have hy : e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) =
      partner x := by
    rw [← hvk, ← hep, Equiv.symm_apply_apply]
  rw [hy] at hmu
  have key : ∃ u : ℤˣ, ψ (l x) = ψ (m (partner x)) ^ (u : ℤ) := by
    rw [← hψ₁]
    rcases hmu with hmu | hmu
    · refine ⟨1, ?_⟩
      rw [Units.val_one, zpow_one]
      refine RepresentsLoop.map_eq ψ₁ h₁ ?_
      convert h₂ using 1
      exact ContinuousMap.ext fun z ↦ Subtype.ext (by rw [hmu, T.coe_meridianOf])
    · refine ⟨-1, ?_⟩
      rw [Units.val_neg, Units.val_one, zpow_neg_one, ← map_inv, MonoidHom.comp_apply,
        MonoidHom.comp_apply, map_inv]
      exact RepresentsLoop.map_eq ψ₁ h₁ (h₂.inv fun z ↦ Subtype.ext (by
        rw [hmu, T.coe_meridianOf]))
  obtain ⟨u, hu⟩ := key
  rw [hψl, hψm] at hu
  by_cases hp : partner x ∈ N
  · refine ⟨τ (partner x), ?_⟩
    rw [if_pos hp, if_pos hp] at hu
    simpa [mul_inv_eq_one] using hu
  · refine ⟨u, ?_⟩
    rw [if_neg hp, if_neg hp, mul_one, mul_one] at hu
    exact hu

/-- Let `p : K → A` and `q : K → B` be surjective homomorphisms that are universal among those which
kill the elements `m j`, and the elements `l j`, in commutative groups. If an automorphism of the
abelianisation of `K` carries the classes of the `m j` to those of the `l j`, up to inversion and to
an involution of the indices, then the abelianisations of `A` and `B` are isomorphic. -/
theorem nonempty_mulEquiv_of_factor {ι K A B : Type*} [Group K] [Group A] [Group B] (p : K →* A)
    (q : K →* B) (hp : Function.Surjective p) (hq : Function.Surjective q) (partner : ι → ι)
    (hpartner : ∀ j, partner (partner j) = j) (m l : ι → K) (hpm : ∀ j, p (m j) = 1)
    (hql : ∀ j, q (l j) = 1)
    (hpf : ∀ φ : K →* Abelianization B, (∀ j, φ (m j) = 1) →
      ∃ ψ : A →* Abelianization B, ψ.comp p = φ)
    (hqf : ∀ φ : K →* Abelianization A, (∀ j, φ (l j) = 1) →
      ∃ ψ : B →* Abelianization A, ψ.comp q = φ)
    (α : Abelianization K ≃* Abelianization K)
    (hα : ∀ j, ∃ u : ℤˣ, α (Abelianization.of (m j)) =
      Abelianization.of (l (partner j)) ^ (u : ℤ)) :
    Nonempty (Abelianization A ≃* Abelianization B) := by
  obtain ⟨ψ, hψ⟩ := hpf ((Abelianization.map q).comp (α.toMonoidHom.comp Abelianization.of))
    fun j ↦ by
      obtain ⟨u, hu⟩ := hα j
      simp [hu, hql]
  obtain ⟨φ, hφ⟩ := hqf ((Abelianization.map p).comp (α.symm.toMonoidHom.comp Abelianization.of))
    fun j ↦ by
      obtain ⟨u, hu⟩ := hα (partner j)
      have h : Abelianization.of (l j) = α (Abelianization.of (m (partner j)) ^ (u : ℤ)) := by
        rw [map_zpow, hu, hpartner, ← zpow_mul, Int.units_coe_mul_self, zpow_one]
      simp [h, hpm]
  have hψ' (x : Abelianization K) :
      Abelianization.lift ψ (Abelianization.map p x) = Abelianization.map q (α x) := by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun hψ k
  have hφ' (x : Abelianization K) :
      Abelianization.lift φ (Abelianization.map q x) = Abelianization.map p (α.symm x) := by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun hφ k
  refine ⟨(Abelianization.lift ψ).toMulEquiv (Abelianization.lift φ) ?_ ?_⟩
  · ext a
    obtain ⟨k, rfl⟩ := hp a
    have h := hφ' (α (Abelianization.of k))
    rw [← hψ', α.symm_apply_apply] at h
    exact h
  · ext b
    obtain ⟨k, rfl⟩ := hq b
    have h := hψ' (α.symm (Abelianization.of k))
    rw [← hφ', α.apply_symm_apply] at h
    exact h

/-- **Surgery on claspers preserves the first homology.** Let `N` be a result of surgery on a
connected allowable graph clasper in a path-connected oriented 3-manifold `M`. Then the abelianised
fundamental groups of `M` and `N` are isomorphic. -/
theorem nonempty_abelianization_mulEquiv [PathConnectedSpace M] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {G : GraphClasper o γ}
    {oN : Manifold.Orientation (𝓡 3) N} (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    (hr : G.IsSurgeryResult oN) (x : M) (y : N) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃* Abelianization (FundamentalGroup N y)) := by
  obtain ⟨U, κ, ⟨ends, twist, χ, hat, -, hκ⟩, c, e, L, T, hTκ, hs⟩ := hr
  have hn : 0 < G.numNodes := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨i, -⟩ := ha.2 p hp
    exact i.pos
  have hT : ∀ (j : Fin c) (x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)
      (t : ℝ) (w : ℂ), e j = ends x → ‖w‖ ≤ 1 →
      T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
    intro j x t w hj hw
    rw [hTκ j, hj]
    exact hκ x t w hw
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨b⟩ : Nonempty (L.complementOf Finset.univ) := inferInstance
  have : PathConnectedSpace N := hs.pathConnectedSpace
  obtain ⟨ε, hεs, hεk, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  obtain ⟨partner, m, l, α, hpartner, hm, hl, hα⟩ := exists_mulEquiv_meridian hat
    (hat.connected_incidenceGraph hc) ha.1 hn T e hT b
  let Ψ : L.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  obtain ⟨Θ⟩ := nonempty_mulEquiv_of_factor
    (FundamentalGroup.map (L.inclusionOf (Finset.empty_subset Finset.univ)) b)
    (FundamentalGroup.map ε b) (T.map_inclusionOf_surjective _ b) (hεs b) partner hpartner m l
    (fun j ↦ by
      have h : RepresentsLoop
          (FundamentalGroup.map (L.inclusionOf (Finset.empty_subset Finset.univ)) b (m j))
          (T.meridianOf ∅ j) := (hm j).map _
      exact h.eq_one_iff_nullhomotopic.2 (nullhomotopic_complementOf_empty
        (H := fun p ↦ T j (0, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
        ((T.continuous j).comp (by fun_prop)) (fun z ↦ by simp [T.coe_meridianOf])
        (fun z ↦ by simp)))
    (fun j ↦ by
      obtain ⟨ℓ, hℓ, h⟩ := hl j
      exact hεk j 1 one_ne_zero ℓ hℓ b _ h)
    (fun φ hφ ↦ T.exists_monoidHom_comp_map_inclusionOf _ φ fun j _ _ ↦
      KillsLoop.of_representsLoop (hm j) (hφ j))
    (fun φ hφ ↦ hεf b φ fun j ℓ hℓ ↦ by
      obtain ⟨ℓ', hℓ', h⟩ := hl j
      rw [show ℓ = ℓ' from ContinuousMap.ext fun z ↦ Subtype.ext ((hℓ z).trans (hℓ' z).symm)]
      exact KillsLoop.of_representsLoop h (hφ j))
    α hα
  exact ⟨((((fundamentalGroupMulEquivOfPathConnected x _).trans
    (MulEquiv.ofBijective _ (map_homeomorph_bijective Ψ _)).symm).abelianizationCongr).trans
      Θ).trans (fundamentalGroupMulEquivOfPathConnected _ y).abelianizationCongr⟩

/-- **A `Y_n`-surgery preserves the first homology.** If a closed oriented 3-manifold `Q` is
obtained by a `Y_n`-surgery from a connected closed oriented 3-manifold `P`, then the first singular
homology groups of `P` and `Q` with integer coefficients are isomorphic. -/
theorem nonempty_homology_addEquiv_of_isYSurgery {n : ℕ} {P Q : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace P.carrier] (h : IsYSurgery n P Q) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of P.carrier)) ≃+
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of Q.carrier))) := by
  obtain ⟨G, hc, ha, -, hr⟩ := h
  have : ConnectedSpace Q.carrier := hr.connectedSpace_iff.1 inferInstance
  have : PathConnectedSpace P.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) P.carrier
  have : PathConnectedSpace Q.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Q.carrier
  obtain ⟨x⟩ : Nonempty P.carrier := inferInstance
  obtain ⟨y⟩ : Nonempty Q.carrier := inferInstance
  obtain ⟨Θ⟩ := nonempty_abelianization_mulEquiv hc ha hr x y
  exact ⟨((Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).symm.trans (MulEquiv.toAdditive Θ)).trans
    (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv y)⟩

/-- Two `Y_n`-equivalent closed oriented 3-manifolds, one of which is connected, have isomorphic
first singular homology groups with integer coefficients. -/
theorem nonempty_homology_addEquiv_of_yEquivalent {n : ℕ}
    {P Q : BordismB.ClosedOrientedManifold 3} [hP : ConnectedSpace P.carrier]
    (h : YEquivalent n P Q) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of P.carrier)) ≃+
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of Q.carrier))) := by
  suffices h : (ConnectedSpace P.carrier ↔ ConnectedSpace Q.carrier) ∧
      (ConnectedSpace P.carrier →
        Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of P.carrier)) ≃+
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of Q.carrier)))) from h.2 hP
  clear hP
  induction h with
  | rel P Q h =>
    rcases h with h | ⟨f, -⟩
    · obtain ⟨G, -, -, -, hr⟩ := id h
      exact ⟨hr.connectedSpace_iff, fun _ ↦ nonempty_homology_addEquiv_of_isYSurgery h⟩
    · exact ⟨⟨fun _ ↦ f.toHomeomorph.surjective.connectedSpace f.toHomeomorph.continuous,
        fun _ ↦ f.symm.toHomeomorph.surjective.connectedSpace f.symm.toHomeomorph.continuous⟩,
        fun _ ↦ ⟨(((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ (ULift ℤ))).mapIso
            (TopCat.isoOfHomeo f.toHomeomorph)).toLinearEquiv.toAddEquiv⟩⟩
  | refl P => exact ⟨Iff.rfl, fun _ ↦ ⟨AddEquiv.refl _⟩⟩
  | symm P Q _ ih => exact ⟨ih.1.symm, fun hQ ↦ (ih.2 (ih.1.2 hQ)).map AddEquiv.symm⟩
  | trans P Q R _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hP ↦
      (ih.2 hP).elim fun a ↦ (ih'.2 (ih.1.1 hP)).map fun b ↦ a.trans b⟩

end Checks.Clasper
