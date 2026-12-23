/-
Tests for the Massey invariant of a closed 3-manifold.
-/
import Canon.AlgebraicTopology.CapProduct.Sanity
import Canon.HomologyCylinder.Johnson.Sanity
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.LowerCentralImage
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.ThreeTorusProducts
import Canon.Lemmas.FurtherTheorems.TreeLevel.ClosureQuotient
import Canon.FurtherTheorems.TreeLevel

/-!
# Tests for `FurtherTheorems.TreeLevel.IsMasseyInvariant`

* The maps of which the first map of the exact sequence consists.  `H₂(M) → H₂(π)` is defined on
  every class, has one value and is onto (Hopf).  `H₂(F / F_n) → F_n / F_{n+1}` is defined on every
  class, has one value, and sends the class of `[f | g] - [g | f]` to the commutator of `f` and `g`.
* The exact sequence `H₂(M) → F_n / F_{n+1} → π_n / π_{n+1} → 0`.
* Every `n`-equivalence of a free group to the group of a closed connected 3-manifold has exactly
  one Massey invariant.  It is zero exactly for an `(n + 1)`-equivalence.  It changes sign with the
  orientation, and changes with the free group by the homomorphism of the groups.
* The formula by Massey products holds for every free basis, so the invariant lies in the kernel of
  the bracket `H ⊗ L_n(H) → L_{n+1}(H)`.
* On the 3-torus, with the free group on the three coordinate loops, `μ_2` sends the winding number
  of a coordinate to the commutator of the two other letters.  So it is not zero.  For the closure
  of a trivial cylinder over a surface, `μ_n` is zero for every `n`.
* There is no invariant of length one, none for a class that is not fundamental, none for a point,
  and none for a homomorphism that is no `n`-equivalence.
-/

namespace FurtherTheorems.TreeLevel.Sanity

open CategoryTheory Simplicial AlgebraicTopology AlgebraicTopology.CapProductSanity
open FurtherTheorems.EdgeLabel TopManifold groupHomology
open scoped commutatorElement Manifold

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k r : ℕ} {w : (singularHomologyB ℤ (2 + 1)).obj (TopCat.of M)}
  {μ : singularCohomologyB ℤ M ℤ 1 →+ Additive (Group.lowerCentralPiece F k)}

/-! ### The maps of the exact sequence -/

/-- Every class of `H₂(M)` has exactly one image in `H₂(π)`. -/
theorem existsUnique_isHopfImage [PathConnectedSpace M]
    (y : (singularHomologyB ℤ 2).obj (TopCat.of M)) : ∃! v, IsHopfImage (x := x) y v := by
  obtain ⟨H, hH⟩ := exists_hom_isHopfImage_iff x
  exact ⟨H y, (hH _ _).2 rfl, fun v => (hH _ _).1⟩

/-- **Hopf**: every class of `H₂(π)` is the image of a class of `H₂(M)`. -/
theorem exists_isHopfImage [PathConnectedSpace M]
    (v : groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup M x) ℤ)) : ∃ y, IsHopfImage y v := by
  classical
  let q : ∀ b, Path x b := fun b =>
    if h : b = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x b
  obtain ⟨c, hc⟩ :=
    FundamentalGroup.singularClass_edgeLabel_surjective q (dif_pos rfl) (-v)
  exact ⟨_, c, q, rfl, by rw [hc, neg_neg]⟩

/-- Every class of `H₂(F / F_n)` has exactly one image in `F_n / F_{n+1}`. -/
theorem existsUnique_isStallingsImage
    (z : groupHomology.H2 (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)) :
    ∃! a, IsStallingsImage k z a := by
  obtain ⟨S, hS⟩ := exists_hom_isStallingsImage_iff F k
  exact ⟨S z, (hS _ _).2 rfl, fun a => (hS _ _).1⟩

/-- If `f` and `g` commute up to an element of `F_n`, then the class of `[f | g] - [g | f]` goes to
their commutator. -/
theorem isStallingsImage_commutator {f g : F}
    (h : ⁅f, g⁆ ∈ (⊤ : Subgroup F).lowerCentralSeries k) :
    ∃ c : cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ),
      c.1 = Finsupp.single (QuotientGroup.mk f, QuotientGroup.mk g) 1 -
        Finsupp.single (QuotientGroup.mk g, QuotientGroup.mk f) 1 ∧
      ∀ a, IsStallingsImage k (H2π _ c) a ↔ a.toMul.1 = QuotientGroup.mk ⁅f, g⁆ := by
  have hfg : (QuotientGroup.mk f * QuotientGroup.mk g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) =
      QuotientGroup.mk g * QuotientGroup.mk f := by
    rw [← commutatorElement_eq_one_iff_mul_comm]
    exact (QuotientGroup.eq_one_iff _).2 h
  refine ⟨⟨_, ?_⟩, rfl, fun a => ?_⟩
  · change d₂₁ (Rep.trivial ℤ _ ℤ) (_ - _) = 0
    rw [map_sub]
    erw [d₂₁_single_trivial, d₂₁_single_trivial]
    rw [hfg]
    abel
  have hs : ∀ g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k, QuotientGroup.mk g.out = g :=
    QuotientGroup.out_eq'
  obtain ⟨K, hK⟩ := exists_hom_of_mem fun t : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
    (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) => mk_defect_mem hs t.1 t.2
  have hval := apply_single_sub_single hs (fun g h => hK (g, h)) h
  obtain ⟨S, hS⟩ := exists_hom_isStallingsImage_iff F k
  rw [hS, ← (hS _ _).1 ⟨_, _, K, rfl, hs, fun g h => hK (g, h), rfl⟩]
  exact ⟨fun h => h ▸ hval, fun h => Subtype.ext (h.trans hval.symm)⟩

/-- Every class of `H₂(M)` has exactly one image in `F_n / F_{n+1}`, and it depends
additively on the class. -/
theorem exists_hom_isLowerCentralImage_iff [PathConnectedSpace M]
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    ∃ Λ : (singularHomologyB ℤ 2).obj (TopCat.of M) →+ Additive (Group.lowerCentralPiece F k),
      ∀ y a, IsLowerCentralImage p k y a ↔ a = Λ y := by
  obtain ⟨θ, hθ⟩ := exists_classHom hp
  refine ⟨θ.comp (-AddMonoidHom.id _), fun y a => (isLowerCentralImage_iff hp hθ).trans ?_⟩
  exact (congrArg (a = ·) (map_neg θ y).symm).to_iff

/-- The first map of the exact sequence by labels of the edges. -/
theorem exists_labels [PathConnectedSpace M]
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    ∃ (ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F)
      (K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)), IsLifting p k ℓ ∧
      (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
        QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
            (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) ∧
      ∀ c, singularChainBoundary M 2 c = 0 → IsLowerCentralImage p k (chainClass c) (K (-c)) := by
  obtain ⟨θ, hθ⟩ := exists_classHom hp
  obtain ⟨ℓ, hℓ⟩ := exists_isLifting hp
  obtain ⟨K, hK⟩ := exists_hom_of_mem (F := F) (n := k)
    fun σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ =>
      (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 σ)
  exact ⟨ℓ, K, hℓ, hK, fun c hc => (isLowerCentralImage_iff hp hθ).2
    ((map_neg K c).trans (congrArg Neg.neg (hθ ℓ hℓ K hK c hc).symm))⟩

/-- **Exactness at** `F_n / F_{n+1}`: the images of the classes of `H₂(M)` are the elements that `p`
sends to `1`. -/
theorem exists_isLowerCentralImage_iff [PathConnectedSpace M]
    {p : FreeGroup (Fin r) →* FundamentalGroup M x} (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (a : Additive (Group.lowerCentralPiece (FreeGroup (Fin r)) k)) :
    (∃ y, IsLowerCentralImage p k y a) ↔
      QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1)) a.toMul.1 = 1 := by
  have := FundamentalGroup.projective_homology_one_of_abelianization x p
    (bijective_abelianization hk hp)
  obtain ⟨Λ, hΛ⟩ := exists_hom_isLowerCentralImage_iff hp
  obtain ⟨ℓ, K, hℓ, hK, h⟩ := exists_labels hp
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, rfl⟩ := exists_chain y
    rw [(hΛ _ _).1 hy, ← (hΛ _ _).1 (h c hc)]
    exact hℓ.map_apply_eq_one hK (by rw [map_neg, hc, neg_zero])
  · intro ha
    obtain ⟨f, hf, hfa⟩ := a.toMul.2
    obtain ⟨c, hc, hcf⟩ := hℓ.exists_apply_eq hk hp.1 hK hf
      ((QuotientGroup.eq_one_iff _).1 ((congrArg _ hfa).trans ha))
    have ha : a = K (- -c) := by
      rw [neg_neg]
      exact Subtype.ext (hfa.symm.trans hcf.symm)
    exact ⟨chainClass (-c), ha ▸ h _ (by rw [map_neg, hc, neg_zero])⟩

/-- **Exactness at** `π_n / π_{n+1}`: every element is the image of one of `F_n / F_{n+1}`. -/
theorem exists_map_eq (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {b} (hb : b ∈ Group.lowerCentralPiece (FundamentalGroup M x) k) :
    ∃ a ∈ Group.lowerCentralPiece F k,
      QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1)) a = b := by
  obtain ⟨g, hg, rfl⟩ := hb
  obtain ⟨f, hf⟩ := exists_inv_mul_mem hk hp.2 (k + 1) g
  have hpf : p f ∈ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k := by
    have h := Subgroup.mul_mem _ hg
      (Subgroup.inv_mem _ (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k) hf))
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h
  refine ⟨QuotientGroup.mk f, (Group.mk_mem_lowerCentralPiece_iff k f).2
    ((QuotientGroup.eq_one_iff f).1 (hp.1 ?_)), QuotientGroup.eq.2 hf⟩
  rw [map_one, QuotientGroup.map_mk, QuotientGroup.eq_one_iff]
  exact hpf

/-! ### The invariant -/

/-- The values of the invariant. -/
theorem isLowerCentralImage_apply (h : IsMasseyInvariant p k w μ) {u : singularCohomologyB ℤ M ℤ 1}
    {y : (singularHomologyB ℤ 2).obj (TopCat.of M)} (hy : IsCapProduct (p := 2) (q := 1) u w y) :
    IsLowerCentralImage p k y (μ u) := by
  obtain ⟨y', hy', h'⟩ := h.exists_isCapProduct u
  rwa [eq_of_isCapProduct hy hy']

/-- **Existence and uniqueness.**  Every `n`-equivalence of a free group to the group of a closed
3-manifold has exactly one Massey invariant. -/
theorem existsUnique_isMasseyInvariant [PathConnectedSpace M] [IsFreeGroup F]
    (hM : IsClosedManifold 3 M) (hw : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w)
    (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    ∃! μ, IsMasseyInvariant p k w μ := by
  obtain ⟨Λ, hΛ⟩ := exists_hom_isLowerCentralImage_iff hp
  choose d hd using fun u : singularCohomologyB ℤ M ℤ 1 =>
    (existsUnique_isCapProduct (p := 2) (q := 1) u w).exists
  refine ⟨Λ.comp (AddMonoidHom.mk' d fun u v => eq_of_isCapProduct (hd _)
    (isCapProduct_add_left (hd u) (hd v))), ⟨hM, inferInstance, hw, inferInstance, hk, hp,
      fun u => ⟨d u, hd u, (hΛ _ _).2 rfl⟩⟩, fun μ hμ => AddMonoidHom.ext fun u => ?_⟩
  exact (hΛ _ _).1 (isLowerCentralImage_apply hμ (hd u))

/-- **The criterion.**  When the cap product with `w` is Poincaré duality, the invariant is zero
exactly when the homomorphism is an `(n + 1)`-equivalence. -/
theorem isMasseyInvariant_zero_iff [PathConnectedSpace M]
    {p : FreeGroup (Fin r) →* FundamentalGroup M x} (hM : IsClosedManifold 3 M)
    (hw : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w) (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hd : ∀ y, ∃ u, IsCapProduct (p := 2) (q := 1) u w y) :
    IsMasseyInvariant p k w 0 ↔ Function.Bijective
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1))) := by
  have := FundamentalGroup.projective_homology_one_of_abelianization x p
    (bijective_abelianization hk hp)
  obtain ⟨Λ, hΛ⟩ := exists_hom_isLowerCentralImage_iff hp
  obtain ⟨ℓ, K, hℓ, hK, h⟩ := exists_labels hp
  have hval : ∀ c, singularChainBoundary M 2 c = 0 → (Λ (chainClass c) = 0 ↔ K c = 0) :=
    fun c hc => by rw [← (hΛ _ _).1 (h c hc), map_neg, neg_eq_zero]
  rw [hℓ.bijective_succ_iff hk hp hK]
  constructor
  · intro h0 c hc
    obtain ⟨u, hu⟩ := hd (chainClass c)
    exact (hval c hc).1 ((hΛ _ _).1 (isLowerCentralImage_apply h0 hu)).symm
  · refine fun h0 => ⟨hM, inferInstance, hw, inferInstance, hk, hp, fun u => ?_⟩
    obtain ⟨y, hy, -⟩ := existsUnique_isCapProduct (p := 2) (q := 1) u w
    obtain ⟨c, hc, rfl⟩ := exists_chain y
    exact ⟨_, hy, (hΛ _ _).2 ((hval c hc).2 (h0 c hc)).symm⟩

/-- **The formula for any basis.**  The products `u ∪ ⟨u_I⟩` with the Massey products of the dual
basis of any free basis give the Lie elements of the values of the invariant. -/
theorem toFreeAlgebra_eq_sum (h : IsMasseyInvariant p k w μ) (b : FreeGroupBasis (Fin r) F)
    {Φ : Additive (Group.lowerCentralPiece F k) ≃+ FreeLieAlgebra.gradedPart ℤ (Fin r) (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {v : Fin r → singularCohomologyB ℤ M ℤ 1}
    (hv : ∀ i j, singularCohomologyB.kronecker ℤ M ℤ 1 (v i) (hurewicz x (.ofMul (p (b j)))) =
      if i = j then 1 else 0)
    {m : (Fin (k + 1) → Fin r) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun s => v (I s)) (m I)) (u : singularCohomologyB ℤ M ℤ 1) :
    FreeLieAlgebra.toFreeAlgebra ℤ (Fin r) (Φ (μ u)) =
      ∑ I, singularCohomologyB.kronecker ℤ M ℤ 3
        (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) u (m I)) w •
          (List.ofFn fun s => FreeAlgebra.ι ℤ (I s)).prod := by
  have := h.pathConnectedSpace
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (μ u).toMul.1
  obtain ⟨y, hy, h'⟩ := h.exists_isCapProduct u
  rw [← component_magnusHom_eq hΦ hf.symm]
  exact (component_eq_sum_iff_isLowerCentralImage b h.one_le h.bijective hv hm hy hf.symm).2 h'

/-- **The invariant lies in the kernel of the bracket** `H ⊗ L_n(H) → L_{n+1}(H)`. -/
theorem sum_lie_eq_zero (h : IsMasseyInvariant p k w μ) (b : FreeGroupBasis (Fin r) F)
    {Φ : Additive (Group.lowerCentralPiece F k) ≃+ FreeLieAlgebra.gradedPart ℤ (Fin r) (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {v : Fin r → singularCohomologyB ℤ M ℤ 1}
    (hv : ∀ i j, singularCohomologyB.kronecker ℤ M ℤ 1 (v i) (hurewicz x (.ofMul (p (b j)))) =
      if i = j then 1 else 0) :
    ∑ i, ⁅FreeLieAlgebra.of ℤ i, (Φ (μ (v i)) : FreeLieAlgebra ℤ (Fin r))⁆ = 0 := by
  have := h.pathConnectedSpace
  choose m hm using fun I : Fin (k + 1) → Fin r =>
    (existsUnique_isMasseyProduct b h.one_le h.bijective fun s => v (I s)).exists
  let c : Fin r → (Fin (k + 1) → Fin r) → ℤ := fun i I => singularCohomologyB.kronecker ℤ M ℤ 3
    (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) (v i) (m I)) w
  have hcyc : ∀ J : Fin (k + 2) → Fin r,
      c (J 0) (fun s => J s.succ) = c (J (Fin.last _)) fun s => J s.castSucc := fun J => by
    refine Eq.trans ?_ (JohnsonMassey.kronecker_cupProduct_comm _ _ w)
    exact congrArg (fun z => singularCohomologyB.kronecker ℤ M ℤ 3 z w)
      (Checks.MasseyProduct.cup_eq_cup (Nat.lt_succ_of_le h.one_le)
        (fun _ h1 h2 v _ => eq_zero_of_isMasseyProduct b h.bijective h1 h2 v) (fun s => v (J s))
        (hm fun s => J s.castSucc) (hm fun s => J s.succ))
  refine FreeLieAlgebra.eq_of_toFreeAlgebra_eq_of_charZero (Submodule.sum_mem _ fun i _ =>
    FreeLieAlgebra.lie_mem_gradedPart (FreeLieAlgebra.of_mem_gradedPart_one i) (Φ (μ (v i))).2)
      (Submodule.zero_mem _) ?_
  have h1 : ∑ i, FreeAlgebra.ι ℤ i * FreeLieAlgebra.toFreeAlgebra ℤ (Fin r) (Φ (μ (v i))) =
      ∑ J : Fin (k + 2) → Fin r, c (J 0) (fun s => J s.succ) •
        (List.ofFn fun s => FreeAlgebra.ι ℤ (J s)).prod := by
    rw [← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toFreeAlgebra_eq_sum h b hΦ hv hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => (mul_smul_comm _ _ _).trans ?_
    rw [List.ofFn_succ (f := fun s => FreeAlgebra.ι ℤ (Fin.consEquiv (fun _ => Fin r) (i, I) s)),
      List.prod_cons]
    rfl
  have h2 : ∑ i, FreeLieAlgebra.toFreeAlgebra ℤ (Fin r) (Φ (μ (v i))) * FreeAlgebra.ι ℤ i =
      ∑ J : Fin (k + 2) → Fin r, c (J (Fin.last _)) (fun s => J s.castSucc) •
        (List.ofFn fun s => FreeAlgebra.ι ℤ (J s)).prod := by
    rw [← (Fin.snocEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toFreeAlgebra_eq_sum h b hΦ hv hm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => (smul_mul_assoc _ _ _).trans ?_
    rw [List.ofFn_succ' (f := fun s => FreeAlgebra.ι ℤ (Fin.snocEquiv (fun _ => Fin r) (i, I) s)),
      List.prod_concat]
    simp [Fin.snocEquiv, c]
  rw [map_sum, map_zero]
  simp only [FreeLieAlgebra.toFreeAlgebra_lie, FreeLieAlgebra.toFreeAlgebra_of,
    Finset.sum_sub_distrib]
  rw [h1, h2, sub_eq_zero]
  exact Finset.sum_congr rfl fun J _ => by rw [hcyc]

/-- The invariant changes sign with the orientation. -/
theorem eq_neg_of_isMasseyInvariant_neg
    {μ' : singularCohomologyB ℤ M ℤ 1 →+ Additive (Group.lowerCentralPiece F k)}
    (h : IsMasseyInvariant p k w μ) (h' : IsMasseyInvariant p k (-w) μ')
    (u : singularCohomologyB ℤ M ℤ 1) : μ' u = -μ u := by
  have := h.pathConnectedSpace
  obtain ⟨Λ, hΛ⟩ := exists_hom_isLowerCentralImage_iff h.bijective
  obtain ⟨y, hy, hμ⟩ := h.exists_isCapProduct u
  obtain ⟨y', hy', hμ'⟩ := h'.exists_isCapProduct u
  have h0 := isCapProduct_add_right (isCapProduct_add_right hy hy') hy
  rw [add_neg_cancel, zero_add] at h0
  have hyy := eq_of_isCapProduct h0 hy
  rw [add_eq_right] at hyy
  rw [(hΛ _ _).1 hμ, (hΛ _ _).1 hμ', eq_neg_of_add_eq_zero_right hyy, map_neg]

/-- **Change of the free group**: the invariants of `p` and of `p ∘ h` correspond under `h`. -/
theorem map_eq_of_isMasseyInvariant_comp {F' : Type} [Group F'] {h : F' →* F}
    {μ' : singularCohomologyB ℤ M ℤ 1 →+ Additive (Group.lowerCentralPiece F' k)}
    (hμ : IsMasseyInvariant p k w μ) (hμ' : IsMasseyInvariant (p.comp h) k w μ')
    (u : singularCohomologyB ℤ M ℤ 1) :
    QuotientGroup.map _ _ h (Group.lowerCentralSeries_le_comap h (k + 1)) (μ' u).toMul.1 =
      (μ u).toMul.1 := by
  have := hμ.pathConnectedSpace
  obtain ⟨Λ, hΛ⟩ := exists_hom_isLowerCentralImage_iff hμ.bijective
  obtain ⟨Λ', hΛ'⟩ := exists_hom_isLowerCentralImage_iff hμ'.bijective
  obtain ⟨y, hy, h1⟩ := hμ.exists_isCapProduct u
  have h2 := isLowerCentralImage_apply hμ' hy
  obtain ⟨c, hc, rfl⟩ := exists_chain y
  obtain ⟨ℓ, K, hℓ, hK, hc1⟩ := exists_labels hμ.bijective
  obtain ⟨ℓ', K', hℓ', hK', hc2⟩ := exists_labels hμ'.bijective
  let P : Group.lowerCentralPiece F' k →* Group.lowerCentralPiece F k :=
    ((QuotientGroup.map _ _ h (Group.lowerCentralSeries_le_comap h (k + 1))).comp
      (Subgroup.subtype _)).codRestrict _ fun y => by
        obtain ⟨_, f, hf, rfl⟩ := y
        exact ⟨h f, Group.lowerCentralSeries_le_comap h k hf, rfl⟩
  have key := IsLifting.apply_eq hμ.bijective.1 (ℓ := ℓ) (ℓ' := fun σ => h (ℓ' σ)) hℓ
    ⟨hℓ'.1, fun τ => by
      rw [← map_mul, ← map_inv, ← map_mul]
      exact Group.lowerCentralSeries_le_comap h k (hℓ'.2 τ)⟩ hK
    (K' := (MonoidHom.toAdditive P).comp K') (fun σ => by
      change QuotientGroup.map _ _ h (Group.lowerCentralSeries_le_comap h (k + 1))
        (K' (Finsupp.single σ 1)).toMul.1 = _
      rw [hK', QuotientGroup.map_mk]
      simp only [map_mul, map_inv]) (c := -c) (by rw [map_neg, hc, neg_zero])
  rw [(hΛ _ _).1 h1, (hΛ' _ _).1 h2, ← (hΛ _ _).1 (hc1 c hc), ← (hΛ' _ _).1 (hc2 c hc), ← key]
  rfl

/-! ### The 3-torus -/

attribute [local instance] Manifold.FlatTorus.isPathConnected_torus

/-- **The 3-torus.**  With the free group on the three coordinate loops, the invariant `μ_2` sends
the winding number of a coordinate to the commutator of the two other letters, in cyclic order. -/
theorem isMasseyInvariant_threeTorus_iff {μ : singularCohomologyB ℤ (Manifold.FlatTorus 3) ℤ 1 →+
      Additive (Group.lowerCentralPiece (FreeGroup (Fin 3)) 1)} :
    IsMasseyInvariant ThreeTorus.loops 1 ThreeTorus.cubeClass μ ↔
      ∀ i, (μ (ThreeTorus.windingClass i)).toMul.1 =
        QuotientGroup.mk ⁅FreeGroup.of (i + 1), FreeGroup.of (i + 2)⁆ := by
  have hval : ∀ {μ}, IsMasseyInvariant ThreeTorus.loops 1 ThreeTorus.cubeClass μ →
      ∀ i, (μ (ThreeTorus.windingClass i)).toMul.1 =
        QuotientGroup.mk ⁅FreeGroup.of (i + 1), FreeGroup.of (i + 2)⁆ := by
    intro μ hμ i
    let b := FreeGroupBasis.ofFreeGroup (Fin 3)
    obtain ⟨Φ, hΦ, -⟩ := b.exists_isLieClassEquiv 1
    obtain ⟨v, hv⟩ := exists_dualClass b le_rfl hμ.bijective
    replace hv : ∀ i j, singularCohomologyB.kronecker ℤ (Manifold.FlatTorus 3) ℤ 1 (v i)
        (hurewicz 0 (.ofMul (ThreeTorus.loops (b j)))) = if i = j then 1 else 0 := fun i j =>
      (congrArg _ (loopHomologyClass_eq_loopClass _)).trans
        ((hv i j).trans (if_congr eq_comm rfl rfl))
    choose m hm using fun I : Fin 2 → Fin 3 =>
      (existsUnique_isMasseyProduct b le_rfl hμ.bijective fun s => v (I s)).exists
    let y : Additive (Group.lowerCentralPiece (FreeGroup (Fin 3)) 1) := .ofMul
      ⟨QuotientGroup.mk ⁅FreeGroup.of (i + 1), FreeGroup.of (i + 2)⁆,
        (Group.mk_mem_lowerCentralPiece_iff 1 _).2 <| by
          rw [Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
    suffices e : μ (ThreeTorus.windingClass i) = y from congrArg (fun a => a.toMul.1) e
    refine Φ.injective (Subtype.ext (FreeLieAlgebra.eq_of_toFreeAlgebra_eq_of_charZero (Φ _).2
      (Φ _).2 ((toFreeAlgebra_eq_sum hμ b hΦ hv hm _).trans ?_)))
    exact ThreeTorus.sum_kronecker_cupProduct_eq hΦ hv hm i rfl
  refine ⟨hval, fun h => ?_⟩
  obtain ⟨μ₀, h₀, -⟩ := existsUnique_isMasseyInvariant IsClosedManifold.of_chartedSpace
    ThreeTorus.exists_isFundamentalClass_cubeClass le_rfl
    ThreeTorus.bijective_map_loops
  suffices e : μ = μ₀ from e ▸ h₀
  refine AddMonoidHom.ext fun u => ?_
  obtain ⟨n, rfl⟩ := ThreeTorus.exists_eq_sum_windingClass u
  have hi : ∀ i, μ (ThreeTorus.windingClass i) = μ₀ (ThreeTorus.windingClass i) := fun i =>
    Subtype.ext ((h i).trans (hval h₀ i).symm)
  rw [Fin.sum_univ_three]
  simp only [map_add, map_zsmul, hi]

/-- The 3-torus has an invariant, with these values. -/
theorem exists_isMasseyInvariant_threeTorus :
    ∃ μ, IsMasseyInvariant ThreeTorus.loops 1 ThreeTorus.cubeClass μ ∧
      ∀ i, (μ (ThreeTorus.windingClass i)).toMul.1 =
        QuotientGroup.mk ⁅FreeGroup.of (i + 1), FreeGroup.of (i + 2)⁆ := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_isMasseyInvariant IsClosedManifold.of_chartedSpace
    ThreeTorus.exists_isFundamentalClass_cubeClass le_rfl
    ThreeTorus.bijective_map_loops
  exact ⟨μ, hμ, isMasseyInvariant_threeTorus_iff.1 hμ⟩

/-- The invariant of the 3-torus is not zero. -/
theorem not_isMasseyInvariant_threeTorus_zero :
    ¬IsMasseyInvariant ThreeTorus.loops 1 ThreeTorus.cubeClass 0 := fun h => by
  refine ThreeTorus.zpow_commutator_notMem (a := 1) (b := 2) (by decide) one_ne_zero ?_
  rw [zpow_one, ← QuotientGroup.eq_one_iff]
  exact (isMasseyInvariant_threeTorus_iff.1 h 0).symm

/-! ### Trivial cylinders -/

/-- **Trivial cylinders.**  The free group of a surface and the group of the closure of the trivial
cylinder over it have the same nilpotent quotients, and `μ_n` is zero for every `n`. -/
theorem isMasseyInvariant_trivialCylinder {g : ℕ} {S : Surface.OneBoundary g}
    {N : HomologyCylinder S} (hN : HomologyCylinder.IsMappingCylinder 1 N)
    {w : (singularHomologyB ℤ 3).obj (TopCat.of N.Closure)}
    (hw : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w) (hk : 1 ≤ k) :
    IsMasseyInvariant ((FundamentalGroup.map N.toClosure _).comp N.piPlus) k w 0 := by
  have := N.pathConnectedSpace_closure
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  have hp : ∀ k, Function.Bijective (QuotientGroup.map _ _
      ((FundamentalGroup.map N.toClosure _).comp N.piPlus)
        (Group.lowerCentralSeries_le_comap _ k)) := fun k =>
    bijective_map_closure N (HomologyCylinder.JohnsonTests.inJohnsonTerm_trivial hN (k + 1))
      fun y => (N.closurePlus_homologyClass y).symm
  obtain ⟨ℓ, K, hℓ, hK, h⟩ := exists_labels (hp k)
  refine ⟨N.isClosedManifold_closure, inferInstance, hw, b.isFreeGroup, hk, hp k, fun u => ?_⟩
  obtain ⟨y, hy, -⟩ := existsUnique_isCapProduct (p := 2) (q := 1) u w
  obtain ⟨c, hc, rfl⟩ := exists_chain y
  have h1 := hℓ.map_apply_eq_one hK (c := -c) (by rw [map_neg, hc, neg_zero])
  have h2 : 0 = K (-c) := Subtype.ext ((hp (k + 1)).1 ((map_one _).trans h1.symm))
  exact ⟨_, hy, (congrArg (IsLowerCentralImage _ k _) h2).mpr (h c hc)⟩

/-! ### What has no invariant -/

/-- There is no Massey product of a single class. -/
theorem not_isMasseyInvariant_length_one :
    ¬IsMasseyInvariant ThreeTorus.loops 0 ThreeTorus.cubeClass 0 := fun h =>
  absurd h.one_le (by decide)

/-- The class zero is no fundamental class of the 3-torus. -/
theorem not_isMasseyInvariant_class_zero : ¬IsMasseyInvariant ThreeTorus.loops 1 0 0 := fun h => by
  obtain ⟨o, ho⟩ := h.exists_isFundamentalClass
  have h0 : (o.toFun 0).val = 0 :=
    (ho 0).symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))
  refine (Checks.FundamentalOrientation.eq_or_eq_neg (𝓡 3) (finrank_euclideanSpace_fin)
    (o.toFun 0).span_eq_top (o.toFun 0).span_eq_top).2 ?_
  rw [h0, neg_zero]

/-- A point is no closed 3-manifold. -/
theorem not_isMasseyInvariant_point :
    ¬IsMasseyInvariant (1 : FreeGroup (Fin 0) →* FundamentalGroup Unit ()) 1 0 0 := fun h =>
  absurd (h.isClosedManifold.dim_unique isClosedManifold_zero_of_finite) (by decide)

/-- The loop of one coordinate of the 3-torus is no equivalence. -/
theorem not_isMasseyInvariant_coordinate :
    ¬IsMasseyInvariant (ThreeTorus.loops.comp (FreeGroup.map fun _ : Fin 1 => 0)) 1
      ThreeTorus.cubeClass 0 := fun h => by
  obtain ⟨y, hy⟩ := h.bijective.2 (QuotientGroup.mk (ThreeTorus.loop 1))
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
  have hy' : _ = ThreeTorus.loop 1 := inv_mul_eq_one.1 <| Subgroup.mem_bot.1 <|
    ThreeTorus.lowerCentralSeries_one_eq_bot ▸ QuotientGroup.eq.1 hy
  let χ := (Pi.evalMonoidHom _ (1 : Fin 3)).comp (Manifold.FlatTorus.windingEquiv 3).toMonoidHom
  have h1 : χ.comp (ThreeTorus.loops.comp (FreeGroup.map fun _ : Fin 1 => 0)) = 1 :=
    FreeGroup.ext_hom _ _ fun i => by
      simp [χ, ThreeTorus.loops, ThreeTorus.loop, Manifold.FlatTorus.windingEquiv_coordLoop]
  have h2 := DFunLike.congr_fun h1 f
  have h3 : χ (ThreeTorus.loop 1) = 1 := (congrArg χ hy'.symm).trans h2
  simp [χ, ThreeTorus.loop, Manifold.FlatTorus.windingEquiv_coordLoop] at h3

end FurtherTheorems.TreeLevel.Sanity
