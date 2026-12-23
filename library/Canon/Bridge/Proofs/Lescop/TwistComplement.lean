import Canon.Bridge.Proofs.Lescop.Exponents
import Canon.Bridge.Proofs.Lescop.TwistLink
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AngleHomSurjective
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryKnot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LinkingKnot

/-!
# The twist of the complement of a link with an unknotted component

Full twists about a component on the great circle carry the complement of the link onto that of
the twisted link, with the change `v ↦ v + v_u c` of linking numbers, `c` being `m` times the
linking numbers with that component. So the symmetrised Alexander polynomial of the twisted link
is that of the link under this change of exponents.

## Main results

* `Knot.Link.exists_complementTwist`
* `Knot.Link.isSymmetrisedAlexanderPolynomial_twist`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Metric Function Real

namespace Knot.Link

variable {n : ℕ}

/-- The shear `v ↦ v + v_u c` of vectors, for a vector `c` that vanishes at `u`. -/
def vectorShear {R : Type*} [CommRing R] (u : Fin n) (c : Fin n → R) (hc : c u = 0) :
    (Fin n → R) ≃+ (Fin n → R) where
  toFun v i := v i + c i * v u
  invFun v i := v i - c i * v u
  left_inv v := funext fun i => by simp [hc]
  right_inv v := funext fun i => by simp [hc]
  map_add' v w := funext fun i => by simp only [Pi.add_apply]; ring

@[simp]
theorem vectorShear_apply {R : Type*} [CommRing R] (u : Fin n) (c : Fin n → R) (hc : c u = 0)
    (v : Fin n → R) (i : Fin n) : vectorShear u c hc v i = v i + c i * v u :=
  rfl

variable {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {u : Fin n} {m : ℤ}

/-- The twists carry the complement of a link in the sphere onto that of the twisted link. -/
theorem exists_complementTwist
    (hu : ∀ t, (K.toSphere u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K'.toSphere i t = Kirby.fullTwistSphere m (K.toSphere i t)) :
    ∃ h : ↥(K.toPeriodOne.sphereImage)ᶜ ≃ₜ ↥(K'.toPeriodOne.sphereImage)ᶜ,
      ∀ x, (h x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Kirby.fullTwistSphere m x := by
  have hcancel : ∀ (a : ℤ) x, Kirby.fullTwistSphere (-a) (Kirby.fullTwistSphere a x) = x :=
    fun a x => by
      rw [Kirby.fullTwistSphere_fullTwistSphere, neg_add_cancel]
      exact Subtype.ext (Kirby.fullTwist_zero _)
  have hiff : ∀ x, Kirby.fullTwistSphere m x ∈ K'.toPeriodOne.sphereImage ↔
      x ∈ K.toPeriodOne.sphereImage := fun x => by
    rw [sphereImage_toPeriodOne, sphereImage_toPeriodOne]
    simp only [carrier, Set.mem_iUnion, Set.mem_range, hK,
      (Kirby.fullTwistSphere_injective m).eq_iff]
  have hu' : ∀ t, (K'.toSphere u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] :=
    fun t => by rw [hK, Kirby.fullTwistSphere_greatCircle m (hu t), hu]
  have hback : ∀ x, Kirby.fullTwistSphere m (Kirby.fullTwistSphere (-m) x) = x := fun x => by
    simpa using hcancel (-m) x
  refine ⟨{ toFun := fun x => ⟨Kirby.fullTwistSphere m x, fun h => x.2 ((hiff _).1 h)⟩
            invFun := fun y => ⟨Kirby.fullTwistSphere (-m) y, fun h => y.2 (by
              simpa only [hback] using (hiff _).2 h)⟩
            left_inv := fun x => Subtype.ext (hcancel m x)
            right_inv := fun y => Subtype.ext (hback y)
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => rfl⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    refine ContinuousAt.comp (Kirby.contMDiffAt_fullTwistSphere m
      (Kirby.mem_complement_greatCircle_of_notMem_range hu fun ⟨t, ht⟩ => x.2 ?_)).continuousAt
      continuous_subtype_val.continuousAt
    exact (Set.ext_iff.1 (sphereImage_toPeriodOne K) _).2 (ht ▸ apply_mem_carrier _ u t)
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    refine ContinuousAt.comp (Kirby.contMDiffAt_fullTwistSphere (-m)
      (Kirby.mem_complement_greatCircle_of_notMem_range hu' fun ⟨t, ht⟩ => x.2 ?_)).continuousAt
      continuous_subtype_val.continuousAt
    exact (Set.ext_iff.1 (sphereImage_toPeriodOne K') _).2 (ht ▸ apply_mem_carrier _ u t)

/-- With a vector of linking numbers given in advance there is a knot off a link. -/
theorem exists_linkingVector (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (a : Fin n → ℤ) :
    ∃ J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1),
      (∀ i t, J i.castSucc t = K i t) ∧
      ∀ i, J.toSphere.sphereLinkingNumber (Fin.last n) i.castSucc = a i := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ i, Canon.IsFraming (K.toPeriodOne.curve i) (φ i) := by
    obtain ⟨A, a', ha⟩ := IntFramedLink.exists_eq_ofPeriodOne
      (⟨K, fun _ => 0⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    suffices ∀ i : Fin n, Canon.IsFraming (K.toPeriodOne.curve i) (A.framing (a' i)) from
      ⟨fun i => A.framing (a' i), this⟩
    intro i
    have e : K.toPeriodOne.curve i = A.curve (a' i) := funext fun t => by
      rw [toPeriodOne_curve, show K = ofPeriodOne A.toLink a' from
        (congrArg IntFramedLink.toLink ha).symm, ofPeriodOne_apply,
        inv_mul_cancel_left₀ two_pi_pos.ne']
    exact e ▸ A.isFraming (a' i)
  let G : Canon.SpaceRibbonGraph 2 := Canon.ClosedEmbeddedRibbonGraph.empty _ _ _ _
  have hG : G.1.image = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy => by
    simp only [Canon.EmbeddedRibbonGraph.image, Set.mem_union, Set.mem_iUnion] at hy
    rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
    exacts [e.elim0, e.elim0, k.elim0]
  let M : Canon.Link :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0 }
  obtain ⟨U, hn, hd, hlk⟩ := Canon.exists_knot_linking_eq G ⟨K.toPeriodOne, φ, hφ⟩ M
    (by rw [hG]; exact Set.disjoint_empty _)
    (by rw [show M.image = ∅ from Set.iUnion_of_empty _]; exact Set.empty_disjoint _)
    ∅ Set.finite_empty a
  let u₀ : Fin U.numComponents := ⟨0, by omega⟩
  obtain ⟨L', h', hL, hU⟩ := Canon.Link.exists_snoc_component K.toPeriodOne U.toLink u₀
    fun i s t e => ((hlk u₀).2.1 i).choose.apply_ne t s e.symm
  refine ⟨ofPeriodOne L' (finCongr h'.symm), fun i t => ?_, fun i => ?_⟩
  · show L'.curve (i.castSucc.cast h'.symm) ((2 * π)⁻¹ * t) = K i t
    refine (congrFun (hL i) _).trans ?_
    rw [toPeriodOne_curve, mul_inv_cancel_left₀ two_pi_pos.ne']
  · obtain ⟨hd', h1⟩ := (hlk u₀).2.1 i
    rw [sphereLinkingNumber_toSphere_ofPeriodOne L' _ (Fin.castSucc_ne_last i).symm, ← h1]
    show round (Canon.gaussLinkingIntegral (L'.curve ((Fin.last n).cast h'.symm))
      (L'.curve (i.castSucc.cast h'.symm))) = round (Canon.gaussLinkingIntegral _ _)
    exact congrArg₂ (fun f g => round (Canon.gaussLinkingIntegral f g)) hU (hL i)

/-- Beside a link there are a knot with given linking numbers and its image under the twists,
whose linking numbers with the twisted link are the given ones sheared. -/
theorem exists_twisted_loop
    (hu : ∀ t, (K.toSphere u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K'.toSphere i t = Kirby.fullTwistSphere m (K.toSphere i t)) (a : Fin n → ℤ) :
    ∃ (γ δ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hγ : ∀ i : Fin n, Canon.AreDisjointLoops γ (K.toPeriodOne.curve i))
      (hδ : ∀ i : Fin n, Canon.AreDisjointLoops δ (K'.toPeriodOne.curve i)),
      (∀ t, Canon.toSphereThree (δ t) = Kirby.fullTwistSphere m (Canon.toSphereThree (γ t))) ∧
      (∀ i, Canon.linkingNumber (hγ i) = a i) ∧
      ∀ i, Canon.linkingNumber (hδ i) = a i + m * K.toSphere.sphereLinkingNumber u i * a u := by
  obtain ⟨J, hJ, hJlk⟩ := exists_linkingVector K a
  have hJu : ∀ t, (J.toSphere u.castSucc t : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos t, sin t, 0, 0] := fun t => by rw [toSphere_apply, hJ, ← toSphere_apply, hu]
  obtain ⟨Z, hZ⟩ := Kirby.exists_twistedLink hJu m
  have hmiss : ∀ i t, Z i t ≠ spherePole := fun i t e => by
    have hp : Kirby.fullTwistSphere m spherePole = spherePole := Subtype.ext
      (Kirby.fullTwist_of_eq_zero m (by simp [spherePole]) (by simp [spherePole]))
    exact stereoInv_ne_spherePole (J i t)
      (Kirby.fullTwistSphere_injective m ((hZ i t).symm.trans (e.trans hp.symm)))
  obtain ⟨J', hJ', -⟩ := Link.exists_toSphere_eq Z hmiss
  have hJ'K : ∀ i t, J' i.castSucc t = K' i t := fun i t => stereoInv_injective (by
    rw [← toSphere_apply, hJ', hZ, toSphere_apply, hJ, ← toSphere_apply, ← hK]; rfl)
  have hcurve : ∀ i : Fin n, K.toPeriodOne.curve i = J.toPeriodOne.curve i.castSucc := fun i =>
    funext fun t => (hJ i _).symm
  have hcurve' : ∀ i : Fin n, K'.toPeriodOne.curve i = J'.toPeriodOne.curve i.castSucc := fun i =>
    funext fun t => (hJ'K i _).symm
  refine ⟨J.toPeriodOne.curve (Fin.last n), J'.toPeriodOne.curve (Fin.last n),
    fun i => hcurve i ▸ J.toPeriodOne.areDisjointLoops (Fin.castSucc_ne_last i).symm,
    fun i => hcurve' i ▸ J'.toPeriodOne.areDisjointLoops (Fin.castSucc_ne_last i).symm,
    fun t => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [toPeriodOne_curve, toSphereThree_eq_stereoInv]
    rw [← toSphere_apply, hJ', hZ]
    rfl
  · rw [← hJlk i, sphereLinkingNumber_toSphere_eq_toPeriodOne J (Fin.castSucc_ne_last i).symm]
    simp only [Canon.Link.linkingNumber, Canon.linkingNumber, hcurve i]
  · have h1 : J'.toSphere.sphereLinkingNumber (Fin.last n) i.castSucc =
        a i + m * K.toSphere.sphereLinkingNumber u i * a u := by
      have hsub : J.toSphere.sublink Fin.castSuccEmb = K.toSphere :=
        Link.ext fun b t => congrArg stereoInv (hJ b t)
      rw [hJ', Kirby.sphereLinkingNumber_twistedLink hJu hZ (Fin.castSucc_ne_last i).symm,
        hJlk, hJlk, ← hsub, sphereLinkingNumber_sublink]
      show _ + _ * J.toSphere.sphereLinkingNumber u.castSucc i.castSucc = _ +
        m * J.toSphere.sphereLinkingNumber u.castSucc i.castSucc * _
      ring
    rw [← h1, sphereLinkingNumber_toSphere_eq_toPeriodOne J' (Fin.castSucc_ne_last i).symm]
    simp only [Canon.Link.linkingNumber, Canon.linkingNumber, hcurve' i]

/-- A class represented by a loop, its image under a map of the complements in the sphere and
their linking numbers. -/
theorem exists_class_of_loop {P P' : Canon.Link}
    (h : C(↥(P.sphereImage)ᶜ, ↥(P'.sphereImage)ᶜ)) {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, Canon.AreDisjointLoops γ (P.curve i))
    (hδ : ∀ i, Canon.AreDisjointLoops δ (P'.curve i))
    (hcγ : Continuous γ) (hcδ : Continuous δ) (hpγ : γ 1 = γ 0) (hpδ : δ 1 = δ 0)
    (hh : ∀ (y : ↥P.complement) t, (y : EuclideanSpace ℝ (Fin 3)) = γ t →
      (h (P.complementMap y) : Canon.SphereThree) = Canon.toSphereThree (δ t))
    (x : ↥P.complement) :
    ∃ g : FundamentalGroup ↥P.complement x,
      (∀ i, (P.angleHom _ (FundamentalGroup.map P.complementMap x g)).toAdd i =
        Canon.linkingNumber (hγ i)) ∧
      ∀ i, (P'.angleHom _ (FundamentalGroup.map h _
          (FundamentalGroup.map P.complementMap x g))).toAdd i = Canon.linkingNumber (hδ i) := by
  have hoff : ∀ t, γ t ∈ P.complement := fun t ht => by
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 ht
    exact (hγ i).apply_ne t s hs.symm
  have hoff' : ∀ t, δ t ∈ P'.complement := fun t ht => by
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 ht
    exact (hδ i).apply_ne t s hs.symm
  let z : ↥P.complement := ⟨γ 0, hoff 0⟩
  let l : Path z z :=
    { toFun := fun t => ⟨γ t, hoff t⟩
      continuous_toFun := (hcγ.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext hpγ }
  let z' : ↥P'.complement := ⟨δ 0, hoff' 0⟩
  let l' : Path z' z' :=
    { toFun := fun t => ⟨δ t, hoff' t⟩
      continuous_toFun := (hcδ.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext hpδ }
  have := isPathConnected_iff_pathConnectedSpace.1 P.isPathConnected_complement
  let a : Path z x := PathConnectedSpace.somePath z x
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath a
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)), fun i => ?_, fun i => ?_⟩
  · rw [Canon.Link.map_complementMap_conj, Canon.Link.angleHom_conj]
    exact P.isLinkingHom_angleHom z γ hγ l (fun t => rfl) i
  · rw [Canon.Link.map_complementMap_conj, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      Canon.Link.angleHom_conj, ← P'.isLinkingHom_angleHom z' δ hδ l' (fun t => rfl) i]
    -- the same loop at equal base points
    have hgen : ∀ (X : ↥(P'.sphereImage)ᶜ) (q : Path X X) (_ : X = P'.complementMap z'),
        (∀ t, q t = P'.complementMap (l' t)) →
        P'.angleHom X (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
          P'.angleHom (P'.complementMap z') (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (l'.map P'.complementMap.continuous))) := by
      rintro X q rfl hq
      rw [show q = l'.map P'.complementMap.continuous from Path.ext (funext hq)]
    exact congrArg (fun w : Multiplicative (Fin P'.numComponents → ℤ) => w.toAdd i)
      (hgen _ ((l.map P.complementMap.continuous).map h.continuous)
        (Subtype.ext (hh z 0 rfl)) fun t => Subtype.ext (hh (l t) t rfl))

/-- Two homomorphisms of the group of a link to a lattice agree when they agree at classes that
link the components once each. -/
theorem monoidHom_eq_of_single {P : Canon.Link} {G : Type*} [CommGroup G] (x : ↥P.complement)
    (Φ Ψ : FundamentalGroup ↥P.complement x →* G)
    (hj : ∀ j, ∃ γ, (∀ i, (P.angleHom _ (FundamentalGroup.map P.complementMap x γ)).toAdd i =
      Pi.single (M := fun _ => ℤ) j 1 i) ∧ Φ γ = Ψ γ) : Φ = Ψ := by
  classical
  choose γ hγ1 hγ2 using hj
  obtain ⟨k₁, hk₁⟩ := P.exists_eq_prod_zpow_angleHom x Φ
  obtain ⟨k₂, hk₂⟩ := P.exists_eq_prod_zpow_angleHom x Ψ
  have hk : k₁ = k₂ := funext fun j => by
    have e := hγ2 j
    rw [hk₁, hk₂] at e
    simp only [hγ1] at e
    rwa [Finset.prod_eq_single j, Finset.prod_eq_single j, Pi.single_eq_same, zpow_one,
      zpow_one] at e
    all_goals simp +contextual
  exact MonoidHom.ext fun y => by rw [hk₁, hk₂, hk]

/-- The change of linking numbers of the loops under the twists. -/
theorem angleHom_twist
    (hu : ∀ t, (K.toSphere u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K'.toSphere i t = Kirby.fullTwistSphere m (K.toSphere i t))
    (h : C(↥(K.toPeriodOne.sphereImage)ᶜ, ↥(K'.toPeriodOne.sphereImage)ᶜ))
    (hh : ∀ x, (h x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Kirby.fullTwistSphere m x)
    (hc : (fun i => m * K.toSphere.sphereLinkingNumber u i) u = 0)
    (x : ↥K.toPeriodOne.complement)
    (g : Canon.knotGroup K.toPeriodOne.sphereImage (K.toPeriodOne.complementMap x)) :
    (K'.toPeriodOne.angleHom _ (FundamentalGroup.map h _ g)).toAdd =
      vectorShear u (fun i => m * K.toSphere.sphereLinkingNumber u i) hc
        (K.toPeriodOne.angleHom _ g).toAdd := by
  obtain ⟨g, rfl⟩ := (K.toPeriodOne.bijective_map_complementMap x).2 g
  let α : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ℤ) :=
    (vectorShear u (fun i => m * K.toSphere.sphereLinkingNumber u i)
      hc).toAddMonoidHom.toMultiplicative
  have key := monoidHom_eq_of_single x
    ((K'.toPeriodOne.angleHom (h (K.toPeriodOne.complementMap x))).comp
      ((FundamentalGroup.map h _).comp (FundamentalGroup.map K.toPeriodOne.complementMap x)))
    (α.comp ((K.toPeriodOne.angleHom _).comp
      (FundamentalGroup.map K.toPeriodOne.complementMap x))) fun j => by
        obtain ⟨γ, δ, hγ, hδ, hγδ, hlγ, hlδ⟩ := exists_twisted_loop hu hK (Pi.single j 1)
        obtain ⟨c, hc1, hc2⟩ := exists_class_of_loop h hγ hδ (hγ u).contDiff_left.continuous
          (hδ u).contDiff_left.continuous (by simpa using (hγ u).periodic_left 0)
          (by simpa using (hδ u).periodic_left 0)
          (fun y t e => by rw [hh, hγδ, ← e]; rfl) x
        refine ⟨c, fun i => (hc1 i).trans (hlγ i),
          Multiplicative.toAdd.injective (funext fun i => (hc2 i).trans ?_)⟩
        rw [hlδ i, ← hlγ i, ← hlγ u, ← hc1 i, ← hc1 u]
        rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun key g :)

/-- The symmetrised Alexander polynomial of the twisted link is that of the link with the
exponents sheared. -/
theorem isSymmetrisedAlexanderPolynomial_twist
    (hu : ∀ t, (K.toSphere u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K'.toSphere i t = Kirby.fullTwistSphere m (K.toSphere i t))
    {p : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (hp : K.toPeriodOne.IsSymmetrisedAlexanderPolynomial p) :
    K'.toPeriodOne.IsSymmetrisedAlexanderPolynomial
      (AddMonoidAlgebra.mapDomain
        (fun v i => v i + (m * K.toSphere.sphereLinkingNumber u i : ℤ) * v u) p) := by
  have hc : (fun i => m * K.toSphere.sphereLinkingNumber u i) u = 0 := by simp
  obtain ⟨x, φ, hφ, hp⟩ := hp
  obtain rfl := hφ.unique _ (K.toPeriodOne.isLinkingHom_angleHom x)
  obtain ⟨h, hh⟩ := exists_complementTwist hu hK
  set hc' : C(↥(K.toPeriodOne.sphereImage)ᶜ, ↥(K'.toPeriodOne.sphereImage)ᶜ) := ↑h
  let e := MulEquiv.ofBijective (FundamentalGroup.map hc' (K.toPeriodOne.complementMap x))
    (FundamentalGroup.map_homeomorph_bijective h _)
  have hsurj : Function.Surjective (K.toPeriodOne.angleHom (K.toPeriodOne.complementMap x)) :=
    fun v => by
      obtain ⟨γ, hγ⟩ := K.toPeriodOne.exists_angleHom_eq x v.toAdd
      exact ⟨_, Multiplicative.toAdd.injective hγ⟩
  let A : (Fin n → ℚ) →+ (Fin n → ℚ) := (vectorShear u
    (fun i => ((m * K.toSphere.sphereLinkingNumber u i : ℤ) : ℚ)) (by simp)).toAddMonoidHom
  have hh' : ∀ y, (hc' y : Canon.SphereThree) = Kirby.fullTwistSphere m y := hh
  have heg : ∀ g, (K'.toPeriodOne.angleHom (hc' (K.toPeriodOne.complementMap x)) (e g)).toAdd =
      vectorShear u (fun i => m * K.toSphere.sphereLinkingNumber u i) hc
        (K.toPeriodOne.angleHom (K.toPeriodOne.complementMap x) g).toAdd := fun g =>
    angleHom_twist hu hK hc' hh' hc x g
  have hp' := Canon.IsSymmetrisedAlexanderPolynomial.map_exponents (ι := Fin n) (ι' := Fin n)
    (ψ := K'.toPeriodOne.angleHom (hc' (K.toPeriodOne.complementMap x))) e
    (vectorShear u (fun i => m * K.toSphere.sphereLinkingNumber u i) hc) hsurj heg A
    (fun v => funext fun i => by simp [A]) hp
  have hne : (hc' (K.toPeriodOne.complementMap x) : Canon.SphereThree) ≠
      Canon.SphereThree.northPole := fun e' => by
    rw [hh', ← spherePole_eq_northPole] at e'
    have hp0 : Kirby.fullTwistSphere m spherePole = spherePole := Subtype.ext
      (Kirby.fullTwist_of_eq_zero m (by simp [spherePole]) (by simp [spherePole]))
    have := Kirby.fullTwistSphere_injective m (e'.trans hp0.symm)
    rw [spherePole_eq_northPole] at this
    exact Canon.toSphereThree_ne_northPole _ this
  have key : ∀ X : ↥(K'.toPeriodOne.sphereImage)ᶜ,
      (X : Canon.SphereThree) ≠ Canon.SphereThree.northPole →
      Canon.IsSymmetrisedAlexanderPolynomial (K'.toPeriodOne.angleHom X)
        (AddMonoidAlgebra.mapDomain A p) →
      K'.toPeriodOne.IsSymmetrisedAlexanderPolynomial (AddMonoidAlgebra.mapDomain A p) := by
    intro X hX hX'
    obtain ⟨y, rfl⟩ : ∃ y, K'.toPeriodOne.complementMap y = X :=
      ⟨⟨Canon.ofSphereThree X, fun hm => X.2 ⟨_, hm, Canon.toSphereThree_ofSphereThree hX⟩⟩,
        Subtype.ext (Canon.toSphereThree_ofSphereThree hX)⟩
    exact ⟨y, _, K'.toPeriodOne.isLinkingHom_angleHom y, hX'⟩
  exact key _ hne hp'

end Knot.Link

end
