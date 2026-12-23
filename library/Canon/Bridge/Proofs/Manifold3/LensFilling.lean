import Canon.Bridge.Proofs.Manifold3.LensAxisTorus
import Canon.Bridge.Proofs.Manifold3.LensTwoComponent
import Canon.Lemmas.Manifold3.LensClassification.Arithmetic
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup

/-!
# A filling of the axis with infinite cyclic group

Let the complement of the core of a tube be the complement of a link of a knot and the axis, the
meridian of the tube going to the slope `(p, -m)` of a torus about the axis.  When the space of
the tube is an open solid torus, the linking number is `± 1` or `± 1 / m` modulo `p`.

## Main results

* `Canon.Link.modEq_of_solidTorus_filling`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A homeomorphism of a space onto another induces an isomorphism at given base points. -/
theorem bijective_mapOfEq_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (E : X ≃ₜ Y)
    {x : X} {y : Y} (h : E x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq (E : C(X, Y)) h) := by
  subst h
  rw [show ⇑(FundamentalGroup.mapOfEq (E : C(X, Y)) rfl) = FundamentalGroup.map (E : C(X, Y)) x from
    funext fun g => (FundamentalGroup.mapOfEq_apply _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)]
  exact FundamentalGroup.map_homeomorph_bijective E x

namespace Link

variable {L : Link}

/-- A degree of the group of a link at a point in space is the weighted sum of linking numbers. -/
theorem exists_eq_weightedDegree (y : ↥L.complement)
    (ψ : knotGroup L.sphereImage (L.complementMap y) →* Multiplicative ℤ) :
    ∃ w, ψ = L.weightedDegree w (L.complementMap y) := by
  obtain ⟨k, hk⟩ :=
    L.exists_eq_prod_zpow_angleHom y (ψ.comp (FundamentalGroup.map L.complementMap y))
  refine ⟨fun i => (k i).toAdd, MonoidHom.ext fun g => ?_⟩
  obtain ⟨g', rfl⟩ := (L.bijective_map_complementMap y).2 g
  refine Multiplicative.toAdd.injective ?_
  rw [weightedDegree_apply]
  refine (congrArg Multiplicative.toAdd (hk g')).trans ?_
  simp [toAdd_prod, mul_comm]

variable {U : Type*} [TopologicalSpace U] {τ : SolidTorus → U} (hτ : IsTube τ)
  (T : C(Torus, ↥(L.sphereImage)ᶜ)) {E : ↥(tubeCore τ)ᶜ ≃ₜ ↥(L.sphereImage)ᶜ}

/-- The slopes of a tube go to the straight loops of the torus given by the matrix of the
coordinates. -/
theorem mapOfEq_slopeLoopClass {p : ℕ} {m k j : ℤ}
    (hET : ∀ u v, E (hτ.torusInCompl (u, v)) = T (u ^ j * v ^ (-m), v ^ (p : ℤ) * u ^ k))
    (hbase : E (hτ.torusInCompl (1, 1)) = T 1) {P Q P' Q' : ℤ}
    (hP : P' = p * P + k * Q) (hQ : Q' = j * Q - m * P) :
    FundamentalGroup.mapOfEq (E : C(↥(tubeCore τ)ᶜ, ↥(L.sphereImage)ᶜ)) hbase (hτ.slopeLoopClass P Q) =
      FundamentalGroup.mapOfEq T rfl (torusBaseClass P' Q') := by
  let γ : C(Circle, ↥(L.sphereImage)ᶜ) := T.comp (torusCurve P' Q')
  have hγ : T 1 = γ 1 := congrArg T (by simp [torusCurve, Prod.ext_iff])
  have hc : ∀ z, ((E : C(↥(tubeCore τ)ᶜ, ↥(L.sphereImage)ᶜ)).comp hτ.torusInCompl) (torusCurve P Q z) = γ z := fun z => by
    refine (hET (z ^ Q) (z ^ P)).trans (congrArg T (Prod.ext ?_ ?_))
    · show (z ^ Q) ^ j * (z ^ P) ^ (-m) = z ^ Q'
      rw [hQ, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1; ring
    · show (z ^ P) ^ (p : ℤ) * (z ^ Q) ^ k = z ^ P'
      rw [hP, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1; ring
  have h1 := mapOfEq_torusBaseClass ((E : C(↥(tubeCore τ)ᶜ, ↥(L.sphereImage)ᶜ)).comp hτ.torusInCompl) γ P Q hc (hbase.trans hγ)
  have h2 := mapOfEq_torusBaseClass T γ P' Q' (fun z => rfl) hγ
  have key : ∀ y (hy : E (hτ.torusInCompl (1, 1)) = y) (hy' : T 1 = y),
      FundamentalGroup.mapOfEq ((E : C(↥(tubeCore τ)ᶜ, ↥(L.sphereImage)ᶜ)).comp hτ.torusInCompl) hy (torusBaseClass P Q) =
        FundamentalGroup.mapOfEq T hy' (torusBaseClass P' Q') →
      FundamentalGroup.mapOfEq (E : C(↥(tubeCore τ)ᶜ, ↥(L.sphereImage)ᶜ)) hbase (hτ.slopeLoopClass P Q) =
        FundamentalGroup.mapOfEq T rfl (torusBaseClass P' Q') := by
    intro y hy hy' he
    subst hy'
    exact (mapOfEq_comp _ _ rfl hy hy _).trans he
  exact key _ _ _ (h1.trans h2.symm)

include hτ in
/-- In an open solid torus the complement of the core of a tube has a degree onto `ℤ` whose
kernel the meridian normally generates. -/
theorem exists_degree_of_solidTorus [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) U]
    (eU : U ≃ₜ Circle × ball (0 : ℂ) 1) {G : Type*} [Group G]
    (e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) ≃* G) :
    ∃ ψ : G →* Multiplicative ℤ, Function.Surjective ψ ∧ ψ (e (hτ.slopeLoopClass 1 0)) = 1 ∧
      ψ.ker ≤ Subgroup.normalClosure {e (hτ.slopeLoopClass 1 0)} := by
  have : LocallyPathConnectedSpace U :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) U
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : PreconnectedSpace U := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (eU.symm.surjective.connectedSpace eU.symm.continuous).toPreconnectedSpace
  obtain ⟨Φ, hΦ, hΦs, hΦker⟩ := hτ.exists_hom_surgery_ker (hτ.isDehnFillingBy_meridian)
    (p := 1) (q := 0) (hpq := isCoprime_one_left) rfl (EuclideanSpace ℝ (Fin 3))
  let x₀ : U := ((hτ.isTubeFamily.boundaryTorus () (1, 1) : knotExterior τ) : U)
  obtain ⟨eZ⟩ :=
    AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv (ball (0 : ℂ) 1) (eU x₀)
  let iso := (MulEquiv.ofBijective (FundamentalGroup.map (eU : C(U, Circle × ball (0 : ℂ) 1)) x₀)
    (FundamentalGroup.map_homeomorph_bijective eU x₀)).trans eZ
  refine ⟨(iso.toMonoidHom.comp Φ).comp e.symm.toMonoidHom,
    (iso.surjective.comp hΦ).comp e.symm.surjective, ?_, fun g hg => ?_⟩
  · show iso (Φ (e.symm (e _))) = 1
    rw [e.symm_apply_apply, hΦs]
    exact map_one iso
  · rw [MonoidHom.mem_ker] at hg
    have hg' : Φ (e.symm g) = 1 := iso.injective (hg.trans (map_one iso).symm)
    have h := Subgroup.mem_map_of_mem e.toMonoidHom (hΦker hg')
    rw [Subgroup.map_normalClosure _ _ e.surjective, image_singleton] at h
    simpa using h

include hτ in
/-- **The filling.** For a link of a knot and the axis, if the space of a tube whose core has
the complement of the link as complement is an open solid torus and the coordinates of the torus
are related by `(p, -m; k, j)`, then `|ℓ|` or `m ℓ` is `± 1` modulo `p`. -/
theorem modEq_of_solidTorus_filling [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) U]
    (eU : U ≃ₜ Circle × ball (0 : ℂ) 1) {K A : Fin L.numComponents} (hKA : K ≠ A)
    (hall : ∀ i, i = K ∨ i = A) (hLA : L.curve A = AxisLink.axisCurve)
    {p : ℕ} (hp : 3 ≤ p) {m k j : ℤ} (hkj : m * k + j * p = 1)
    (hET : ∀ u v, E (hτ.torusInCompl (u, v)) = T (u ^ j * v ^ (-m), v ^ (p : ℤ) * u ^ k))
    (hT1 : (T 1).1 ≠ SphereThree.northPole) {d : ℤ} (hd : IsUnit d)
    (hμK : (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 1 0))).toAdd K = 0)
    (hlK : (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 0 1))).toAdd K =
      L.linkingNumber hKA)
    (hμA : (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 1 0))).toAdd A = d)
    (hlA : (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 0 1))).toAdd A = 0)
    (hpℓ : IsCoprime (p : ℤ) (L.linkingNumber hKA)) :
    ∃ b : ℤ, (b = m * L.linkingNumber hKA ∨ b = -(m * L.linkingNumber hKA)) ∧
      (((L.linkingNumber hKA).natAbs : ℤ) ≡ 1 [ZMOD p] ∨
        ((L.linkingNumber hKA).natAbs : ℤ) ≡ -1 [ZMOD p] ∨ b ≡ 1 [ZMOD p] ∨ b ≡ -1 [ZMOD p]) := by
  set ℓ := L.linkingNumber hKA
  have hbase : E (hτ.torusInCompl (1, 1)) = T 1 :=
    (hET 1 1).trans (congrArg T (by simp [Prod.ext_iff]))
  let e := MulEquiv.ofBijective _ (bijective_mapOfEq_of_homeomorph E hbase)
  let cls : ℤ → ℤ → knotGroup L.sphereImage (T 1) := fun P Q =>
    FundamentalGroup.mapOfEq T rfl (torusBaseClass P Q)
  have hs : e (hτ.slopeLoopClass 1 0) = cls (p : ℤ) (-m) :=
    mapOfEq_slopeLoopClass hτ T hET hbase (by ring) (by ring)
  obtain ⟨ψ, hψsurj, hψs, hψker⟩ := exists_degree_of_solidTorus hτ eU e
  rw [hs] at hψs hψker
  have hy : toSphereThree (ofSphereThree (T 1).1) = (T 1).1 := toSphereThree_ofSphereThree hT1
  let y : ↥L.complement := ⟨ofSphereThree (T 1).1, fun h => (T 1).2 (hy ▸ ⟨_, h, rfl⟩)⟩
  obtain ⟨w, hw⟩ : ∃ w, ψ = L.weightedDegree w (T 1) := by
    have hX : L.complementMap y = T 1 := Subtype.ext hy
    have := L.exists_eq_weightedDegree y
    rw [hX] at this
    exact this ψ
  have hψval : ∀ P Q, (ψ (cls P Q)).toAdd = w K * (Q * ℓ) + w A * (P * d) := fun P Q => by
    have hc : cls P Q = cls 1 0 ^ P * cls 0 1 ^ Q := by
      simp only [cls, ← map_zpow, ← map_mul, torusBaseClass_zpow, torusBaseClass_mul]
      simp
    rw [hw, L.weightedDegree_apply, hc, show (Finset.univ : Finset (Fin L.numComponents)) = {K, A}
      from (Finset.eq_univ_of_forall fun i => by simpa using hall i).symm, Finset.sum_pair hKA]
    simp only [cls, map_mul, map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply, hμK,
      hlK, hμA, hlA, smul_eq_mul, mul_zero, zero_add, add_zero]
  have hrel : (p : ℤ) * d * w A = m * ℓ * w K := by
    have h := hψval (p : ℤ) (-m)
    rw [hψs, toAdd_one] at h
    linear_combination -h
  obtain ⟨g₁, hg₁⟩ := hψsurj (Multiplicative.ofAdd 1)
  have hab : IsCoprime (w K) (w A) := by
    refine ⟨(L.angleHom (T 1) g₁).toAdd K, (L.angleHom (T 1) g₁).toAdd A, ?_⟩
    have h := congrArg Multiplicative.toAdd hg₁
    rw [hw, L.weightedDegree_apply, show (Finset.univ : Finset (Fin L.numComponents)) = {K, A}
      from (Finset.eq_univ_of_forall fun i => by simpa using hall i).symm, Finset.sum_pair hKA,
      toAdd_ofAdd] at h
    linear_combination h
  obtain ⟨hℓ0, hwK, hwA, hpK, hpA, hℓA, hKℓ, hdeg, hb⟩ :=
    Manifold3.LensClassification.weights_of_relation hp hkj hd hpℓ hab hrel
  obtain ⟨f, hf⟩ := exists_isAlexanderConwayFunction L (fun h0 => (Fin.cast h0 K).elim0)
  have hxA : ofSphereThree (T 1).1 ∈ (L.sublink {A}).complement := fun h => y.2 (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨_, hi⟩)
  have hcomm : cls (p : ℤ) (-m) * cls k j = cls k j * cls (p : ℤ) (-m) := by
    simp only [cls, ← map_mul, torusBaseClass_mul, add_comm]
  refine ⟨w A, hb, Manifold3.LensClassification.modEq_or_modEq_of_norm_eq hp
    (hpA.mul_right hpℓ) fun t ht => ?_⟩
  refine norm_mul_norm_eq_of_filling hf hKA hall ⟨_, hxA⟩ (AxisLink.isCyclic_sublink hLA _) w
    (s := cls (p : ℤ) (-m)) (γ := cls k j) (g₁ := g₁) (by rw [← hw, hg₁])
    (by rw [← hw, hψs]) hcomm (by rw [← hw]; exact hψker) (Int.natAbs_pos.2 hℓ0)
    (by rw [← hw, hψval]; exact hdeg) rfl ?_ ?_ hwA hwK hpK hpA ht (by omega)
  · rw [Int.natCast_natAbs, abs_dvd]; exact hℓA
  · rw [Int.natCast_natAbs, IsCoprime.abs_right_iff]; exact hKℓ

end Link

end Canon

end
