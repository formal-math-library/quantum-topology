/-
The primitive first cohomology of a cyclic cover from generators of the fundamental group below.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.PrimitivePart
import Canon.Lemmas.CassonGordon.PrimitiveCrossed.Crossed
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Primitive first cohomology of a cover of a space with a central loop

Let `q : E → Y` be a quotient covering by a cyclic group of order `N` with generator `g`, `Y` be
path-connected with fundamental group generated at the image of `e` by elements commuting with
`z`.  If `z` does not lift to a loop, `H¹(E; ℚ)` has no primitive part for `g`.  If `z` lifts to
a loop, `a`, `b`, `c` generate with it, `a b c = 1`, `b ^ n_b z = 1`, `c ^ n_c z = 1` and `a`
does not lift to a loop, the primitive part has dimension at most `φ(N)`, and is zero when `b` or
`c` lifts to a loop.  `E` need not be connected.

## Main results

* `CassonGordon.primitivePart_one_eq_bot_of_central`.
* `CassonGordon.finrank_primitivePart_one_le`.
-/

open AlgebraicTopology SingularCochain MulOpposite Polynomial Module

noncomputable section

namespace CassonGordon

/-- Off multiples of `N` a power minus one is invertible on primitive vectors. -/
theorem exists_inverse_on_primitivePart {V : Type*} [AddCommGroup V] [Module ℚ V] {N : ℕ}
    (hN : 0 < N) (T : Module.End ℚ V) {k : ℕ} (hk : ¬ N ∣ k) :
    ∃ u : ℚ[X], ∀ v ∈ primitivePart N T,
      aeval T u v ∈ primitivePart N T ∧ (T ^ k) (aeval T u v) - aeval T u v = v := by
  have hndvd : ¬ cyclotomic N ℚ ∣ X ^ k - 1 := fun hd => by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N := ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
    have h0 : aeval ζ (X ^ k - 1 : ℚ[X]) = 0 := by
      rw [cyclotomic_eq_minpoly_rat hζ hN] at hd
      exact aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℚ ζ)
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h0
    exact hk (hζ.dvd_of_pow_eq_one k h0)
  obtain ⟨c, u, hcu⟩ := (cyclotomic.irreducible_rat hN).coprime_iff_not_dvd.2 hndvd
  refine ⟨u, fun v hv => ⟨apply_mem_primitivePart _
    (fun x => by rw [← aeval_X_mul_apply, aeval_mul_X_apply]) hv, ?_⟩⟩
  have h := congrArg (fun r : ℚ[X] => aeval T r v) hcu
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, map_one,
    Module.End.one_apply, show aeval T (cyclotomic N ℚ) v = 0 from hv, map_zero, zero_add,
    aeval_aeval_comm T u (X ^ k - 1)] at h
  simpa using h

/-- The polynomial span of a vector killed by a monic polynomial. -/
theorem finiteDimensional_range_aeval_apply {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Module.End ℚ W) (w : W) {Φ : ℚ[X]} (hΦ : Φ.Monic) (hw : aeval T Φ w = 0) :
    FiniteDimensional ℚ (LinearMap.range
        ((LinearMap.applyₗ w).comp (aeval T).toLinearMap : ℚ[X] →ₗ[ℚ] W)) ∧
      finrank ℚ (LinearMap.range
        ((LinearMap.applyₗ w).comp (aeval T).toLinearMap : ℚ[X] →ₗ[ℚ] W)) ≤ Φ.natDegree := by
  let L : ℚ[X] →ₗ[ℚ] W := (LinearMap.applyₗ w).comp (aeval T).toLinearMap
  let L' : degreeLT ℚ Φ.natDegree →ₗ[ℚ] W := L.domRestrict _
  have hrange : LinearMap.range L = LinearMap.range L' := by
    refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨p %ₘ Φ, mem_degreeLT.2 ?_⟩, ?_⟩
    · exact lt_of_lt_of_le (degree_modByMonic_lt p hΦ) degree_le_natDegree
    · show aeval T (p %ₘ Φ) w = aeval T p w
      conv_rhs => rw [← modByMonic_add_div p Φ, mul_comm]
      rw [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hw, map_zero, add_zero]
  let e := degreeLTEquiv ℚ Φ.natDegree
  have : FiniteDimensional ℚ (degreeLT ℚ Φ.natDegree) := Module.Finite.equiv e.symm
  rw [show (LinearMap.applyₗ w).comp (aeval T).toLinearMap = L from rfl, hrange]
  exact ⟨inferInstance, (LinearMap.finrank_range_le L').trans (by rw [e.finrank_eq]; simp)⟩

variable {E : Type} [TopologicalSpace E] {G : Type} [CommGroup G] [MulAction G E]
  [ContinuousConstSMul G E]

/-- The value of a class on a homotopy class of loops. -/
theorem exists_loopValue (e : E) :
    ∃ f : Additive (FundamentalGroup E e) →+ (singularCohomologyB ℚ E ℚ 1 →ₗ[ℚ] ℚ),
      ∀ α : Path e e, f (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk α))) = singularCohomologyB.evalLoop ℚ ℚ α := by
  have hmem : ∀ φ : singularCocyclesB ℚ E ℚ 1, (φ : singularCochain E ℚ 1) ∈ oneCocycles E ℚ :=
    fun φ => (mem_oneCocyclesSubmodule ℚ).1 ((singularCocycles_one_eq ℚ E ℚ).le φ.2)
  let V : FundamentalGroup E e → (singularCohomologyB ℚ E ℚ 1 →ₗ[ℚ] ℚ) := fun a =>
    Quotient.lift (s := Path.Homotopic.setoid e e)
      (fun α : Path e e => singularCohomologyB.evalLoop ℚ ℚ α)
      (fun α β h => LinearMap.ext fun c => by
        obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
        exact map_ofPath_eq_of_homotopic (hmem φ) h) (FundamentalGroup.toPath a)
  refine ⟨AddMonoidHom.mk' (fun a => V a.toMul) fun a b => LinearMap.ext fun c => ?_, fun α => rfl⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hV : ∀ u : Additive (FundamentalGroup E e),
      V u.toMul (Submodule.Quotient.mk φ) = loopHom e ⟨_, hmem φ⟩ u := by
    intro u
    induction u using Additive.rec with | ofMul u => ?_
    induction u using Path.Homotopic.Quotient.ind with | mk α => ?_
    rfl
  show V (a + b).toMul _ = V a.toMul _ + V b.toMul _
  rw [hV, hV, hV, map_add]

variable {Y : Type} [TopologicalSpace Y] {q : E → Y} (hq : IsQuotientCoveringMap q G)

include hq in
/-- **The equivariant map to the dual of the primitive classes.** -/
theorem exists_kerMap (e : E) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) (hfin : IsOfFinOrder g)
    (χ : FundamentalGroup Y (q e) →* G)
    (hχ : ∀ γ, hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = op (χ γ)) [PathConnectedSpace Y] :
    ∃ (ρ : G →* Module.End ℚ (primitivePart (orderOf g) (cohomologyRep G E 1 g) →ₗ[ℚ] ℚ))
      (h : χ.ker → (primitivePart (orderOf g) (cohomologyRep G E 1 g) →ₗ[ℚ] ℚ)),
      (∀ t f v, ∀ hv, ρ t f v = f ⟨cohomologyRep G E 1 t v, hv⟩) ∧
      (∀ x y, h (x * y) = h x + h y) ∧
      (∀ (a : FundamentalGroup Y (q e)) (κ : χ.ker),
        h ⟨a * κ * a⁻¹, (MonoidHom.normal_ker χ).conj_mem _ κ.2 a⟩ = ρ (χ a) (h κ)) ∧
      (∀ t, t ≠ 1 → ∀ f, ρ t f = f → f = 0) ∧
      ∀ v, (∀ t κ, ρ t (h κ) v = 0) → v = 0 := by
  classical
  set N := orderOf g
  set R := cohomologyRep G E 1
  set P := primitivePart N (R g)
  have hcomm : ∀ t s v, R t (R s v) = R s (R t v) := fun t s v => by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  have hinv : ∀ t, ∀ v ∈ P, R t v ∈ P := fun t v hv => apply_mem_primitivePart _ (hcomm t g) hv
  let ρ : G →* Module.End ℚ (P →ₗ[ℚ] ℚ) :=
    { toFun := fun t => LinearMap.lcomp ℚ ℚ ((R t).restrict (hinv t))
      map_one' := LinearMap.ext fun f => LinearMap.ext fun v => congrArg f (Subtype.ext (by
        show R 1 v.1 = v.1
        rw [map_one, Module.End.one_apply]))
      map_mul' := fun t s => LinearMap.ext fun f => LinearMap.ext fun v =>
        congrArg f (Subtype.ext (by
        show R (t * s) v.1 = R s (R t v.1)
        rw [map_mul, Module.End.mul_apply, hcomm])) }
  obtain ⟨F, hF⟩ := exists_loopValue e
  have hlift : ∀ κ : χ.ker, ∃ a : FundamentalGroup E e,
      FundamentalGroup.map ⟨q, hq.continuous⟩ e a = (κ : FundamentalGroup Y (q e)) := fun κ =>
    MonoidHom.mem_range.1 (by
      rw [Hurewicz.range_map_eq_ker hq e, MonoidHom.mem_ker, hχ, MonoidHom.mem_ker.1 κ.2, op_one])
  choose lift hl using hlift
  let h : χ.ker → (P →ₗ[ℚ] ℚ) := fun κ => (F (Additive.ofMul (lift κ))).comp P.subtype
  have hinj := Hurewicz.map_injective hq e
  refine ⟨ρ, h, fun t f v hv => rfl, fun x y => ?_, fun a κ => ?_, fun t ht f hf => ?_,
    fun v hv => ?_⟩
  · have hxy : lift (x * y) = lift x * lift y := hinj (by
      rw [map_mul, hl, hl, hl, Subgroup.coe_mul])
    show (F (Additive.ofMul (lift (x * y)))).comp P.subtype = _
    rw [hxy, ofMul_mul, map_add, LinearMap.add_comp]
  · -- conjugation is translation
    obtain ⟨c, hc⟩ : ∃ c : Path (q e) (q e), a⁻¹ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) := by
      induction a⁻¹ using Path.Homotopic.Quotient.ind with | mk c => exact ⟨c, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : Path e e, lift κ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) := by
      induction lift κ using Path.Homotopic.Quotient.ind with | mk α => exact ⟨α, rfl⟩
    set t := (χ a)⁻¹
    have hγ : hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = op t := by
      rw [← hc, hχ, map_inv]
    have h1 := hq.fundamentalGroupToMulOpposite_apply_eq_Iff.1 hγ
    let Γ : Path e (t • e) :=
      ⟨hq.isCoveringMap.liftPath c e c.source, hq.isCoveringMap.liftPath_zero _ _ _, h1.symm⟩
    have hΓ : ∀ s, q (Γ s) = c s := fun s =>
      congrFun (hq.isCoveringMap.liftPath_lifts c e c.source) s
    let β : Path e e := Γ.trans ((α.map (hq.continuous_const_smul t)).trans Γ.symm)
    have hβ : lift ⟨a * κ * a⁻¹, (MonoidHom.normal_ker χ).conj_mem _ κ.2 a⟩ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) := hinj (by
      rw [hl]
      show a * (κ : FundamentalGroup Y (q e)) * a⁻¹ =
        Path.Homotopic.Quotient.mk (β.map hq.continuous)
      rw [Hurewicz.map_trans_smul_trans hq t c Γ hΓ α, ← hl κ, hα, hc,
        show a = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))⁻¹ by rw [← hc, inv_inv]]
      rfl)
    refine LinearMap.ext fun v => ?_
    show F (Additive.ofMul (lift _)) v.1 = F (Additive.ofMul (lift κ)) (R (χ a) v.1)
    rw [hβ, hα, hF, hF]
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq v.1
    rw [← hφ]
    have hmem : (φ : singularCochain E ℚ 1) ∈ oneCocycles E ℚ :=
      (mem_oneCocyclesSubmodule ℚ).1 ((singularCocycles_one_eq ℚ E ℚ).le φ.2)
    show (φ : singularCochain E ℚ 1) (SingularSimplex.ofPath β) = _
    rw [map_ofPath_trans hmem, map_ofPath_trans hmem, map_ofPath_symm hmem,
      add_comm ((φ : singularCochain E ℚ 1) _) (-_), add_neg_cancel_left]
    show _ = singularCochainMap ℚ ℚ 1 _ (φ : singularCochain E ℚ 1) (SingularSimplex.ofPath α)
    rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
    congr 2
  · -- no fixed vector
    obtain ⟨k, rfl⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers hfin).2 (hg t)
    have hk : ¬ N ∣ k := fun hd => ht (orderOf_dvd_iff_pow_eq_one.1 hd)
    obtain ⟨u, hu⟩ := exists_inverse_on_primitivePart hfin.orderOf_pos (R g) hk
    refine LinearMap.ext fun v => ?_
    obtain ⟨hmem, huv⟩ := hu v.1 v.2
    have h2 := LinearMap.congr_fun hf ⟨_, hmem⟩
    have h3 : v = ⟨R (g ^ k) (aeval (R g) u v.1), hinv _ _ hmem⟩ - ⟨_, hmem⟩ :=
      Subtype.ext (by simpa [map_pow] using huv.symm)
    rw [LinearMap.zero_apply, h3, map_sub, sub_eq_zero]
    exact h2
  · -- the values at the translates of one point separate the classes
    refine Subtype.ext (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℚ E ℚ _
      fun y γ => ?_)
    obtain ⟨π₀⟩ := PathConnectedSpace.joined (q y) (q e)
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (v.1)
    have hmem : (φ : singularCochain E ℚ 1) ∈ oneCocycles E ℚ :=
      (mem_oneCocyclesSubmodule ℚ).1 ((singularCocycles_one_eq ℚ E ℚ).le φ.2)
    let L := hq.isCoveringMap.liftPath π₀ y π₀.source
    have hLe : q (L 1) = q e :=
      (congrFun (hq.isCoveringMap.liftPath_lifts π₀ y π₀.source) 1).trans π₀.target
    obtain ⟨t, ht⟩ := hq.apply_eq_iff_mem_orbit.1 hLe
    have ht' : t • e = L 1 := ht
    let δ : Path y (t • e) := ⟨L, hq.isCoveringMap.liftPath_zero _ _ _, ht'.symm⟩
    let α' : Path (t • e) (t • e) := δ.symm.trans (γ.trans δ)
    let α : Path e e := (α'.map (hq.continuous_const_smul t⁻¹)).cast
      (inv_smul_smul t e).symm (inv_smul_smul t e).symm
    let a : FundamentalGroup E e := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)
    have hker : FundamentalGroup.map ⟨q, hq.continuous⟩ e a ∈ χ.ker := by
      have h1 : FundamentalGroup.map ⟨q, hq.continuous⟩ e a ∈
          (hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩).ker :=
        (Hurewicz.range_map_eq_ker hq e).le ⟨a, rfl⟩
      rw [MonoidHom.mem_ker, hχ, op_eq_one_iff] at h1
      exact MonoidHom.mem_ker.2 h1
    have hl' : lift ⟨_, hker⟩ = a := hinj (hl _)
    have h1 : F (Additive.ofMul (lift ⟨_, hker⟩)) (R t⁻¹ v.1) = 0 := hv t⁻¹ ⟨_, hker⟩
    rw [hl', hF, ← hφ] at h1
    rw [← hφ]
    change
      singularCochainMap ℚ ℚ 1 _ (φ : singularCochain E ℚ 1) (SingularSimplex.ofPath α) = 0 at h1
    rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath] at h1
    show (φ : singularCochain E ℚ 1) (SingularSimplex.ofPath γ) = 0
    have h2 : (φ : singularCochain E ℚ 1) (SingularSimplex.ofPath α') = 0 := by
      rw [← SingularSimplex.ofPath_cast (α.map _)
        (show t • e = ((Homeomorph.smul (t⁻¹)⁻¹ : E ≃ₜ E) : C(E, E)) e by simp)
        (show t • e = ((Homeomorph.smul (t⁻¹)⁻¹ : E ≃ₜ E) : C(E, E)) e by simp)] at h1
      refine Eq.trans (congrArg (fun x => (φ : singularCochain E ℚ 1) (SingularSimplex.ofPath x))
        (Path.ext (funext fun s => ?_))) h1
      simp [α]
    rw [map_ofPath_trans hmem, map_ofPath_trans hmem, map_ofPath_symm hmem,
      add_comm ((φ : singularCochain E ℚ 1) (SingularSimplex.ofPath γ)) _,
      neg_add_cancel_left] at h2
    exact h2

variable [PathConnectedSpace Y]

include hq in
/-- **A central loop that does not lift kills the primitive first cohomology.** -/
theorem primitivePart_one_eq_bot_of_central (e : E) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hfin : IsOfFinOrder g) (χ : FundamentalGroup Y (q e) →* G)
    (hχ : ∀ γ, hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = op (χ γ))
    {s : Set (FundamentalGroup Y (q e))} (hs : Subgroup.closure s = ⊤)
    {z : FundamentalGroup Y (q e)} (hz : ∀ a ∈ s, Commute a z) (hχz : χ z ≠ 1) :
    primitivePart (orderOf g) (cohomologyRep G E 1 g) = ⊥ := by
  obtain ⟨ρ, h, -, hadd, hconj, hfix, hsep⟩ := exists_kerMap hq e hg hfin χ hχ
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  refine congrArg Subtype.val (hsep ⟨v, hv⟩ fun t κ => ?_)
  rw [kerMap_eq_zero_of_central ρ χ h hadd hconj hfix hs hz hχz κ, map_zero, LinearMap.zero_apply]

include hq in
/-- **Three elements over a central loop that lifts**: the primitive first cohomology has
dimension at most `φ(N)`, and is zero when `b` or `c` lifts to a loop. -/
theorem finrank_primitivePart_one_le (e : E) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hfin : IsOfFinOrder g) (χ : FundamentalGroup Y (q e) →* G)
    (hχ : ∀ γ, hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = op (χ γ))
    {a b c z : FundamentalGroup Y (q e)} (hgen : Subgroup.closure {a, b, c, z} = ⊤)
    (habc : a * b * c = 1) (haz : Commute a z) (hz : χ z = 1) (ha : χ a ≠ 1) {nb nc : ℤ}
    (hnb : nb ≠ 0) (hnc : nc ≠ 0) (hb : b ^ nb * z = 1) (hc : c ^ nc * z = 1) :
    FiniteDimensional ℚ (primitivePart (orderOf g) (cohomologyRep G E 1 g)) ∧
      finrank ℚ (primitivePart (orderOf g) (cohomologyRep G E 1 g)) ≤ (orderOf g).totient ∧
      (χ b = 1 ∨ χ c = 1 → primitivePart (orderOf g) (cohomologyRep G E 1 g) = ⊥) := by
  set N := orderOf g with hN
  set P := primitivePart N (cohomologyRep G E 1 g) with hP
  obtain ⟨ρ, h, hρ, hadd, hconj, hfix, hsep⟩ := exists_kerMap hq e hg hfin χ hχ
  obtain ⟨w, hw0, hw⟩ := exists_kerMap_mem ρ χ h hadd hconj hfix hgen habc haz hz ha hnb hnc hb hc
  let L : ℚ[X] →ₗ[ℚ] (P →ₗ[ℚ] ℚ) := (LinearMap.applyₗ w).comp (aeval (ρ g)).toLinearMap
  have hcyc : aeval (ρ g) (cyclotomic N ℚ) w = 0 := by
    refine LinearMap.ext fun v => ?_
    have key : ∀ (r : ℚ[X]) (f : P →ₗ[ℚ] ℚ) (hmem : ∀ u ∈ P, cohomologyRep G E 1 g u ∈ P),
        aeval (ρ g) r f v = f (aeval ((cohomologyRep G E 1 g).restrict hmem) r v) := by
      intro r f hmem
      induction r using Polynomial.induction_on generalizing f v with
      | C x => simp [Module.algebraMap_end_apply]
      | add r s hr hs => simp [hr, hs]
      | monomial n x ih =>
        rw [pow_succ, ← mul_assoc, aeval_mul_X_apply, ih, aeval_mul_X_apply]
        refine (hρ g f _ (hmem _ (SetLike.coe_mem _))).trans ?_
        refine congrArg f (Eq.trans ?_ (apply_aeval_of_comm ((cohomologyRep G E 1 g).restrict hmem)
          (fun _ => rfl) _ v))
        rfl
    have hmem : ∀ u ∈ P, cohomologyRep G E 1 g u ∈ P := fun u hu =>
      apply_mem_primitivePart _ (fun _ => rfl) hu
    rw [key _ _ hmem, show aeval ((cohomologyRep G E 1 g).restrict hmem) (cyclotomic N ℚ) v = 0
      from Subtype.ext ((apply_aeval_of_comm P.subtype (fun _ => rfl) _ v).trans v.2), map_zero,
      LinearMap.zero_apply]
  obtain ⟨hfd, hle⟩ := finiteDimensional_range_aeval_apply (ρ g) w (cyclotomic.monic N ℚ) hcyc
  rw [natDegree_cyclotomic] at hle
  have hinv : ∀ t, ∀ x ∈ LinearMap.range L, ρ t x ∈ LinearMap.range L := by
    intro t
    obtain ⟨k, rfl⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers hfin).2 (hg t)
    rintro _ ⟨r, rfl⟩
    refine ⟨X ^ k * r, ?_⟩
    show aeval (ρ g) (X ^ k * r) w = ρ (g ^ k) (aeval (ρ g) r w)
    rw [map_mul, map_pow, aeval_X, map_pow, Module.End.mul_apply]
  have hmemS : ∀ κ, h κ ∈ LinearMap.range L := hw _ hfd hinv ⟨1, by simp [L]⟩
  have hsep' : ∀ v : P, (∀ x ∈ LinearMap.range L, x v = 0) → v = 0 := fun v hv =>
    hsep v fun t κ => hv _ (hinv t _ (hmemS κ))
  let ev : P →ₗ[ℚ] (LinearMap.range L →ₗ[ℚ] ℚ) :=
    (LinearMap.range L).subtype.lcomp ℚ ℚ ∘ₗ Module.Dual.eval ℚ P
  have hev : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun v hv =>
    hsep' v fun x hx => LinearMap.congr_fun hv ⟨x, hx⟩
  have : FiniteDimensional ℚ (LinearMap.range L) := hfd
  have : Module.Finite ℚ (LinearMap.range L →ₗ[ℚ] ℚ) :=
    Module.Finite.linearMap ℚ ℚ (LinearMap.range L) ℚ
  refine ⟨Module.Finite.of_injective ev hev,
    (LinearMap.finrank_le_finrank_of_injective hev).trans (by
      rw [Subspace.dual_finrank_eq]; exact hle), fun hbc => ?_⟩
  refine (Submodule.eq_bot_iff _).2 fun v hv => congrArg Subtype.val (hsep' ⟨v, hv⟩ ?_)
  rintro _ ⟨r, rfl⟩
  simp [L, hw0 hbc]

end CassonGordon
