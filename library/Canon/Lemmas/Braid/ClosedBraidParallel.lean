/-
The parallels of a closed braid link in the Artin presentation of its group.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Braid.ClosedBraidPushOff
import Canon.Lemmas.Braid.StrandConjugatorExponent
import Canon.Lemmas.Dichromatic.FixedStates
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# The blackboard parallels of a closed braid link

Let `L` be the closed braid of a non-empty word `w`, seen in the 3-sphere.  Its group has a
presentation by the Artin relators of `w` in which the inverse generators are meridians and in
which, for every tube whose parallels have the framings of the diagonal of the linking matrix
of `w`, the parallel of a component is, up to conjugation, the inverse of the product of the
conjugators along the strands of the component.

A push-off of the component differs from this product by a power of the meridian, and so does
the parallel of a tube; the power is read in the homology of the complement of the component,
where the product counts the crossings of the component with itself.

## Main results

* `Knot.Tube.exists_monoidHom_meridian_parallel`: the winding number about one component, on
  the meridians and on its parallel.
* `Braid.IsClosedBraidFrom.exists_mulEquiv_tube_zpow`: a tube in the Artin presentation, up to
  powers of the meridian.
* `Braid.IsClosedBraidFrom.exists_mulEquiv_parallel`: parallels as inverse loop words.
* `Braid.IsClosedBraidFrom.exists_mulEquiv_peripheral`: meridians and parallels in the Artin
  presentation.
-/

open scoped Manifold
open Metric Set unitInterval FundamentalGroup

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The winding number about one component.**  For a tube `T` of a link in the 3-sphere that
preserves orientation and a component `c`, the group of the link has a homomorphism to the
integers that is `1` on the meridians of `c` and `0` on the other meridians, and that takes the
linking number of the component with its parallel on the parallel. -/
theorem exists_monoidHom_meridian_parallel (T : Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (c : Fin n) {x : L.complement}
    (q : Path (T.basePoint c) x) :
    ∃ χ : FundamentalGroup L.complement x →* Multiplicative ℤ,
      (∀ j g, L.IsMeridian j g → χ g = Multiplicative.ofAdd (if j = c then (1 : ℤ) else 0)) ∧
        χ (fundamentalGroupMulEquivOfPath q (T.parallelClass c)) =
          Multiplicative.ofAdd ((T.corePair c).sphereLinkingNumber 0 1) := by
  let i := L.complementInclusion c
  let μ := (T.torusLoop c 1 0).map i.continuous
  have hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T c (0, Complex.exp (2 * Real.pi * s * Complex.I)) :=
    fun s => T.coe_torusLoop_one_zero c s
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere c μ hμ
  let χ : FundamentalGroup L.complement x →* Multiplicative ℤ :=
    (φ.comp (FundamentalGroup.map i (T.basePoint c))).comp
      (fundamentalGroupMulEquivOfPath q.symm).toMonoidHom
  have hback : ∀ g, χ (fundamentalGroupMulEquivOfPath q g) = φ (FundamentalGroup.map i _ g) :=
    fun g => congrArg (fun h => φ (FundamentalGroup.map i _ h))
      (fundamentalGroupMulEquivOfPath_symm_apply q g)
  have hm : L.IsMeridian c (fundamentalGroupMulEquivOfPath q (T.meridianClass c)) :=
    ⟨T, hT, q, rfl⟩
  refine ⟨χ, fun j g hg => ?_, ?_⟩
  · by_cases hj : j = c
    · subst hj
      obtain ⟨ψ, -, hker, hψ⟩ := L.exists_monoidHom_meridian x
      have h1 : (fundamentalGroupMulEquivOfPath q (T.meridianClass j))⁻¹ * g ∈
          commutator (FundamentalGroup L.complement x) := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hψ j _ hg, hψ j _ hm, inv_mul_cancel]
      have h2 := Abelianization.commutator_subset_ker χ h1
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, hback] at h2
      rw [if_pos rfl, ← h2]
      exact hφ
    · obtain ⟨T', -, γ, rfl⟩ := hg
      rw [if_neg hj]
      show φ (FundamentalGroup.map i _ (fundamentalGroupMulEquivOfPath q.symm
        (fundamentalGroupMulEquivOfPath γ (T'.meridianClass j)))) = _
      rw [← fundamentalGroupMulEquivOfPath_trans, map_fundamentalGroupMulEquivOfPath,
        Link.map_complementInclusion_meridianClass_of_ne T' hj, map_one, map_one]
      rfl
  · let l := (T.torusLoop c 0 1).map i.continuous
    have h := congrArg (Abelianization.lift φ)
      (T.abelianization_parallel_eq_meridian_zpow_sphereLinkingNumber c
        ((preservesOrientation_sphere_iff T).1 hT c (0, 0)) l μ
        (fun s => T.coe_torusLoop_zero_one c s) hμ)
    rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hφ,
      ← ofAdd_zsmul, smul_eq_mul, mul_one] at h
    rw [hback]
    exact h

end Knot.Tube

namespace Braid

open ReshetikhinTuraev

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **A tube of a closed braid link in the Artin presentation, up to powers of the meridian.**
The group of the closed braid has a presentation by the Artin relators in which the inverse
generators are meridians and such that, for every tube and every slot `k` of a component, one
path carries some power of the meridian of the tube to the generator of `k`, and the parallel
times some power of the meridian to the inverse of a conjugator of this generator to its image
under the power of the automorphism that brings the slot back. -/
theorem IsClosedBraidFrom.exists_mulEquiv_tube_zpow {f : Fin m → Fin n} (hw : w ≠ [])
    (hL : IsClosedBraidFrom w f L) (x : L.toSphere.complement) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x,
      (∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        L.toSphere.IsMeridian c (E (PresentedGroup.of k))⁻¹) ∧
      ∀ (T : Knot.Tube L.toSphere) (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        ∃ (q : Path (T.basePoint c) x) (b : FreeGroup (Fin n)) (e' e₁ : ℤ),
          (artinWordEquiv w)^[Function.minimalPeriod (strandPerm w) k] (FreeGroup.of k) =
            b * FreeGroup.of k * b⁻¹ ∧
          fundamentalGroupMulEquivOfPath q (T.meridianClass c) ^ e' = E (PresentedGroup.of k) ∧
          fundamentalGroupMulEquivOfPath q (T.parallelClass c) *
              fundamentalGroupMulEquivOfPath q (T.meridianClass c) ^ e₁ =
            (E (PresentedGroup.mk _ b))⁻¹ := by
  obtain ⟨T₀, y, e, hT₀, hmer, hpush⟩ := hL.exists_mulEquiv_presentedGroup_pushOff hw
  -- the inverse stereographic projection, from the complement in space to that in the sphere
  have hcar : L.toSphere.carrier = Knot.stereoInv '' L.carrier := Knot.Link.carrier_toSphere L
  have := L.toSphere.pathConnectedSpace_complement_sphere
  have hAC : ∀ z, Knot.stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := fun z => by
    rw [hcar]
    exact Knot.stereoInv_injective.mem_set_image
  have hpole : Knot.spherePole ∉ L.toSphere.carrier := by
    rw [hcar]
    rintro ⟨z, -, hz⟩
    have h1 : Knot.stereoInv z ∈ Set.range Knot.stereoInv := Set.mem_range_self z
    rw [Knot.range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  let ι : C(L.complement, L.toSphere.complement) :=
    ⟨fun z => ⟨Knot.stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ :=
    L.toSphere.pathConnectedSpace_complement_sphere
  have hbij : Function.Bijective (FundamentalGroup.map ι y) :=
    Knot.map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier hpole hAC ι
      (fun _ => rfl) y
  let p : Path (ι y) x := PathConnectedSpace.somePath _ _
  let E := (e.trans (MulEquiv.ofBijective (FundamentalGroup.map ι y) hbij)).trans
    (fundamentalGroupMulEquivOfPath p)
  have hE : ∀ g, E g = fundamentalGroupMulEquivOfPath p (FundamentalGroup.map ι y (e g)) :=
    fun g => rfl
  have hmer' : ∀ c k, (strandPerm w).SameCycle (f c) k →
      L.toSphere.IsMeridian c (E (PresentedGroup.of k))⁻¹ := by
    intro c k hk
    obtain ⟨γ, hγ⟩ := hmer c k hk
    rw [hE, ← map_inv, ← map_inv, ← hγ, map_fundamentalGroupMulEquivOfPath]
    exact Knot.Link.IsMeridian.map_path ⟨T₀.toSphere, hT₀, γ.map ι.continuous, rfl⟩ p
  refine ⟨E, hmer', fun T c k hk => ?_⟩
  -- the two loops of the slot `k` inside this tube
  obtain ⟨z, δ, M, Λ, b, ⟨Hμ, hμ, hμ0, hμ1⟩, ⟨Hℓ, θ, hθ, hℓ, hℓ0, hℓ1⟩, hM, hb, hΛ⟩ :=
    hpush c k hk (Knot.stereoInv ⁻¹' Set.range (T c))
      ((T.isOpenMap c).isOpen_range.preimage Knot.continuous_stereoInv) (by
        rintro _ ⟨t, rfl⟩
        exact ⟨(t, 0), T.core c t⟩)
  let j : C(↥(Knot.stereoInv ⁻¹' Set.range (T c)), ↥(Set.range (T c))) :=
    ⟨fun u => ⟨Knot.stereoInv u, u.2⟩,
      (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hy : (ι z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Set.range (T c) := by
    have h := (Hμ (0, 0)).2
    rwa [hμ0 0, M.source] at h
  obtain ⟨γ₁, hγμ, hγℓ⟩ := T.exists_path_forall_transport_eq_zpow c hy
  obtain ⟨e', hMe⟩ := hγμ (M.map ι.continuous) (j.comp Hμ)
    (fun r => congrArg j (hμ r)) (fun s => congrArg Knot.stereoInv (hμ0 s))
    fun s => congrArg j (hμ1 s)
  obtain ⟨e₁, hΛe⟩ := hγℓ (Λ.map ι.continuous) (j.comp Hℓ) θ hθ
    (fun r => congrArg j (hℓ r)) (fun s => congrArg Knot.stereoInv (hℓ0 s))
    fun s => congrArg Knot.stereoInv (hℓ1 s)
  -- both read at the base point `x`
  let q : Path (T.basePoint c) x := γ₁.symm.trans ((δ.map ι.continuous).trans p)
  have hq : ∀ g g', fundamentalGroupMulEquivOfPath δ g = e g' →
      fundamentalGroupMulEquivOfPath q
        (fundamentalGroupMulEquivOfPath γ₁ (FundamentalGroup.map ι z g)) = E g' := by
    intro g g' h
    rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
      fundamentalGroupMulEquivOfPath_trans, ← map_fundamentalGroupMulEquivOfPath, h]
    rfl
  have hμE : fundamentalGroupMulEquivOfPath q (T.meridianClass c) ^ e' =
      E (PresentedGroup.of k) := by
    rw [← hq _ _ hM, ← map_zpow, ← hMe]
    rfl
  have hPE : fundamentalGroupMulEquivOfPath q (T.parallelClass c) *
      fundamentalGroupMulEquivOfPath q (T.meridianClass c) ^ e₁ =
        (E (PresentedGroup.mk _ b))⁻¹ := by
    rw [← map_inv E, ← hq _ _ (hΛ.trans (map_inv e _).symm), ← map_zpow, ← map_mul, ← hΛe]
    rfl
  exact ⟨q, b, e', e₁, hb, hμE, hPE⟩

/-- **The blackboard parallels in the Artin presentation, up to conjugation.**  For an oriented
tube whose parallels have the linking numbers of the diagonal of the linking matrix of `w`, some
path carries the parallel of a component to the inverse of the product of the conjugators along
the cycle of each of its slots. -/
theorem IsClosedBraidFrom.exists_mulEquiv_parallel {f : Fin m → Fin n} (hw : w ≠ [])
    (hL : IsClosedBraidFrom w f L) (x : L.toSphere.complement) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x,
      (∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        L.toSphere.IsMeridian c (E (PresentedGroup.of k))⁻¹) ∧
      ∀ T : Knot.Tube L.toSphere, T.PreservesOrientation (Manifold.sphereOrientation 3) →
        (∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
          linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c))) →
        ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
          ∃ q : Path (T.basePoint c) x, fundamentalGroupMulEquivOfPath q (T.parallelClass c) =
            (E (PresentedGroup.mk _ (Dichromatic.loopWord w k)))⁻¹ := by
  obtain ⟨E, hmer', hpush⟩ := hL.exists_mulEquiv_tube_zpow hw x
  refine ⟨E, hmer', fun T ho hT c k hk => ?_⟩
  obtain ⟨q, b, e', e₁, hb, hμE, hPE⟩ := hpush T c k hk
  refine ⟨q, ?_⟩
  set μ := fundamentalGroupMulEquivOfPath q (T.meridianClass c)
  set P := fundamentalGroupMulEquivOfPath q (T.parallelClass c) with hP
  -- the winding number about the component fixes the two exponents
  obtain ⟨χ, hχm, hχP⟩ := T.exists_monoidHom_meridian_parallel ho c q
  rw [← hP, hT c] at hχP
  have hχμ : (χ μ).toAdd = 1 := by rw [hχm c μ ⟨T, ho, q, rfl⟩, if_pos rfl, toAdd_ofAdd]
  choose lab hlab hlab' using hL.1
  have hlab'' : ∀ k c, lab k = c ↔ (strandPerm w).SameCycle (f c) k :=
    fun k c => ⟨fun h => h ▸ hlab k, fun h => (hlab' k c h).symm⟩
  have hχg : ∀ g : FreeGroup (Fin n), χ (E (PresentedGroup.mk _ g)) =
      (FreeGroup.lift (fun l => Multiplicative.ofAdd (if lab l = c then (1 : ℤ) else 0)) g)⁻¹ := by
    refine DFunLike.congr_fun (f := (χ.comp E.toMonoidHom).comp (PresentedGroup.mk _))
      (g := (FreeGroup.lift fun l => Multiplicative.ofAdd (if lab l = c then (1 : ℤ) else 0))⁻¹)
      (FreeGroup.ext_hom _ _ fun l => ?_)
    show χ (E (PresentedGroup.of l)) =
      (FreeGroup.lift (fun l => Multiplicative.ofAdd (if lab l = c then (1 : ℤ) else 0))
        (FreeGroup.of l))⁻¹
    rw [FreeGroup.lift_apply_of, ← hχm (lab l) _ (hmer' _ l (hlab l)), map_inv, inv_inv]
  have hkc : lab k = c := (hlab'' k c).2 hk
  have hχk : (χ (E (PresentedGroup.of k))).toAdd = -1 := by
    have h := hχg (FreeGroup.of k)
    rw [FreeGroup.lift_apply_of, if_pos hkc] at h
    exact congrArg Multiplicative.toAdd h
  have he' : e' = -1 := by
    rw [← hμE, map_zpow, toAdd_zpow, hχμ, smul_eq_mul, mul_one] at hχk
    exact hχk
  obtain ⟨i, hi⟩ := exists_zpow_mul_mk_prod_eq_of_iterate w
    (artinWordEquiv_of_eq_strandConjugator w) Function.iterate_minimalPeriod hb
  have hχw : (χ (E (PresentedGroup.mk _ (Dichromatic.loopWord w k)))).toAdd =
      -linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
    rw [hχg, toAdd_inv]
    exact congrArg Neg.neg (lift_prod_strandConjugator_cycle w hL.1 hlab'' hk)
  change _ = PresentedGroup.of k ^ i * PresentedGroup.mk _ (Dichromatic.loopWord w k) at hi
  rw [hi, map_mul, map_zpow, ← hμE, he', zpow_neg_one, inv_zpow', mul_inv_rev, ← zpow_neg,
    neg_neg] at hPE
  have he₁ : e₁ = i := by
    have h := congrArg (fun g => (χ g).toAdd) hPE
    simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, hχP, hχμ, hχw,
      toAdd_ofAdd, smul_eq_mul, mul_one, neg_neg] at h
    omega
  rw [he₁, mul_left_inj] at hPE
  exact hPE

/-- **Meridians and blackboard parallels of a closed braid link in the Artin presentation.**  For
the closed braid `L` of a non-empty word `w`, seen in the 3-sphere, and a tube whose parallels
have the linking numbers of the diagonal of the linking matrix of `w`, the group of `L` has a
presentation by the Artin relators of `w` in which the inverse generators of a cycle are meridians
of its component and a homomorphism kills the parallel of a component exactly when it is trivial
on the product of the conjugators along its cycle. -/
theorem IsClosedBraidFrom.exists_mulEquiv_peripheral {f : Fin m → Fin n} (hw : w ≠ [])
    (hL : IsClosedBraidFrom w f L) (T : Knot.Tube L.toSphere)
    (hT : ∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
      linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)))
    (x : L.toSphere.complement) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x,
      (∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        L.toSphere.IsMeridian c (E (PresentedGroup.of k))⁻¹) ∧
      ∀ (c : Fin m) (γ : C(Circle, L.toSphere.complement)),
        (∀ t : ℝ, (γ (Circle.exp t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T c (t, 1)) →
        ∀ k : Fin n, (strandPerm w).SameCycle (f c) k → ∀ {G : Type*} [Group G]
          (Ψ : FundamentalGroup L.toSphere.complement x →* G),
          KillsLoop Ψ γ ↔ Ψ (E (PresentedGroup.mk _ (Dichromatic.loopWord w k))) = 1 := by
  obtain ⟨E, hmer', hpar⟩ := hL.exists_mulEquiv_parallel hw x
  refine ⟨E, hmer', fun c γ hγ k hk {G} _ Ψ => ?_⟩
  -- an oriented tube with the same parallels
  obtain ⟨cb, ho⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set T₁ := T.conjOn cb
  obtain ⟨q, hPE⟩ := hpar T₁ ho (fun c => by rw [T.corePair_conjOn cb c, hT c]) c k hk
  set P := fundamentalGroupMulEquivOfPath q (T₁.parallelClass c) with hP
  -- the parallel represents the loop
  have hγ1 : γ 1 = T₁.basePoint c := by
    apply Subtype.ext
    have h := hγ 0
    rw [Circle.exp_zero] at h
    rw [h]
    exact (T.conjOn_apply_one cb c 0).symm
  have hrep : RepresentsLoop P γ := by
    refine ⟨q.symm.trans ((Path.refl (γ 1)).cast hγ1.symm rfl), ?_⟩
    rw [fundamentalGroupMulEquivOfPath_trans, hP, fundamentalGroupMulEquivOfPath_symm_apply]
    refine fundamentalGroupMulEquivOfPath_cast_refl hγ1.symm _ _ fun s => Subtype.ext ?_
    rw [T₁.coe_torusLoop_zero_one, T.conjOn_apply_one]
    exact (hγ _).symm
  constructor
  · intro h
    have h1 := h P hrep
    rwa [hPE, map_inv, inv_eq_one] at h1
  · intro h
    refine KillsLoop.of_representsLoop hrep ?_
    rw [hPE, map_inv, h, inv_one]

end Braid
