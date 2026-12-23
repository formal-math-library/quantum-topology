/-
The meridians in the group of the complement of an alternating link in the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.Menasco.DehnWirtinger
import Canon.Bridge.Proofs.Knot.Menasco.LinkMeridians
import Canon.Bridge.Proofs.Knot.Menasco.LinkTorus
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.Menasco.DehnCover
import Canon.Lemmas.Knot.Menasco.DehnNecklace
import Canon.Lemmas.Knot.Menasco.DehnPeripheral
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Meridians of prime alternating codes in the sphere

For a link with a connected reduced prime alternating code the group of the complement in the
sphere is the Dehn group of the code.  The elements over the conjugates of meridians fix pieces
over the boundary tori and have commutative centralisers, and a free abelian subgroup of rank two
commutes with one of them unless two of them generate as a necklace does.

## Main results

* `Knot.DehnGroup.closure_range_meridian`: the meridians generate the Dehn group;
* `Canon.TwoSidedCut.exists_smul_eq_self_of_curve`: a curve in a collar fixes a piece;
* `Knot.exists_meridians_sphere`.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold

namespace Canon.TwoSidedCut

open Path.Homotopic.Quotient renaming mk → qmk

/-- A closed curve in the collar of a surface, carried to the base point, fixes a piece. -/
theorem exists_smul_eq_self_of_curve {M : Type*} [TopologicalSpace M] (D : TwoSidedCut M)
    {x₀ : M} (γ : C(Circle, M)) (hγ : ∀ z, γ z ∈ range D.collar) (c : Path (γ 1) x₀) :
    ∃ b : Piece x₀ D.surface,
      FundamentalGroup.fundamentalGroupMulEquivOfPath c (curveClass γ) • b = b := by
  let l : Path (γ 1) (γ 1) := circlePath.map γ.continuous
  set g := FundamentalGroup.fundamentalGroupMulEquivOfPath c (curveClass γ)
  refine ⟨D.collarLabelling.toFun _ (hγ 1) (qmk c).symm, ?_⟩
  have h : g.toPath.trans (qmk c).symm = (qmk c).symm.trans (qmk l) := by
    show ((qmk c.symm).trans ((qmk l).trans (qmk c))).trans (qmk c).symm = _
    rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  have h1 := D.collarLabelling.map_loop _ (hγ 1) g (qmk c).symm
  rw [h, D.collarLabelling.map_path _ _ (hγ 1) (hγ 1) (qmk c).symm l fun t => hγ _] at h1
  exact (eq_inv_smul_iff.1 h1)

end Canon.TwoSidedCut

namespace Knot

open Diagram

/-- The meridians generate the Dehn group of a connected code. -/
theorem DehnGroup.closure_range_meridian {D : PD} (d₀ : D.Dart) (hc : D.IsConnected) :
    Subgroup.closure (range (meridian D d₀)) = ⊤ := by
  set W := Subgroup.closure (range (meridian D d₀))
  have hrot : ∀ d, of D d₀ d ∈ W ↔ of D d₀ (D.rot d) ∈ W := fun d => by
    have h : of D d₀ d = meridian D d₀ d * of D d₀ (D.rot d) := by simp [meridian]
    rw [h, Subgroup.mul_mem_cancel_left _ (Subgroup.subset_closure (mem_range_self d))]
  have hcr : ∀ d d' : D.Dart, d.1 = d'.1 → of D d₀ d ∈ W → of D d₀ d' ∈ W := by
    rintro ⟨c, i⟩ ⟨c', j⟩ (rfl : c = c') h
    have hk : ∀ k : ℕ, of D d₀ (c, i + k) ∈ W := fun k => by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact (hrot (c, i + k)).1 ih
    simpa using hk (j - i).val
  have hedge : ∀ d, of D d₀ d ∈ W → of D d₀ (D.edge d) ∈ W := fun d h => by
    refine hcr (D.nextCorner d) _ ?_ ((of_nextCorner D d₀ d).symm ▸ h)
    rw [PD.nextCorner_apply]
    rfl
  obtain ⟨h0, -⟩ | ⟨-, hconn⟩ := hc
  · exact (Fin.elim0 (Fin.cast h0 d₀.1))
  have hall : ∀ c, Relation.ReflTransGen
      (SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c').Adj d₀.1 c :=
    fun c => (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn d₀.1 c)
  have hmem : ∀ d, of D d₀ d ∈ W := fun d => by
    suffices h : ∀ c, Relation.ReflTransGen
        (SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c').Adj d₀.1 c →
        ∀ e : D.Dart, e.1 = c → of D d₀ e ∈ W from h _ (hall d.1) d rfl
    intro c hcc
    induction hcc with
    | refl => exact fun e he => hcr d₀ e he.symm ((of_base D d₀).symm ▸ one_mem W)
    | @tail b c _ hbc ih =>
      intro e he
      rw [SimpleGraph.fromRel_adj] at hbc
      rcases hbc.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact hcr _ e (hi.trans he.symm) (hedge _ (ih (b, i) rfl))
      · have h := hedge _ (ih (D.edge (c, i)) hi)
        rw [D.edge_edge] at h
        exact hcr _ e he.symm h
  refine eq_top_iff.2 fun g _ => ?_
  have hg : g ∈ Subgroup.closure (range (PresentedGroup.of (rels := dehnRels D d₀))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  refine (Subgroup.closure_le W).2 ?_ hg
  rintro _ ⟨d, rfl⟩
  exact hmem d

/-- An isomorphism onto the group of the code, and a fixed piece for each meridian. -/
theorem exists_mulEquiv_dehnGroup_sphere {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PD} {o : D.Orientation} (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (d₀ : D.Dart)
    (T : Tube L.toSphere) :
    ∃ (x₀ : L.toSphere.complement)
      (Ψ : FundamentalGroup L.toSphere.complement x₀ ≃* DehnGroup D d₀),
      ∀ d, ∃ (i : Fin n) (b : Canon.Piece x₀ (T.endCut i).surface),
        Ψ.symm (DehnGroup.meridian D d₀ d) • b = b := by
  classical
  obtain ⟨u, E, m, -, hgen, -, -, hsmall⟩ := hD.exists_meridianClasses
  obtain ⟨Φ, hΦi, hΦ⟩ := DehnGroup.exists_injective_monoidHom D d₀ o hc
  -- into the sphere
  have hAC : ∀ z, stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := fun z => by
    rw [Link.carrier_toSphere]
    exact ⟨fun ⟨z', hz', h⟩ => stereoInv_injective h ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩
  have hpole : spherePole ∉ L.toSphere.carrier := by
    rw [Link.carrier_toSphere]
    rintro ⟨z, -, hz⟩
    have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hz
  let ι : C(L.complement, L.toSphere.complement) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hpc : PathConnectedSpace L.toSphere.complement :=
    L.toSphere.pathConnectedSpace_complement_sphere
  have : PathConnectedSpace ↥(L.toSphere.carrierᶜ) := hpc
  have hpc₀ : PathConnectedSpace L.complement :=
    have := isPathConnected_iff_pathConnectedSpace.1
      (Canon.Link.isPathConnected_complement L.toPeriodOne)
    L.complementPeriodOne.surjective.pathConnectedSpace L.complementPeriodOne.continuous
  let F : FundamentalGroup L.complement u ≃* FundamentalGroup L.toSphere.complement (ι u) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι u)
      (map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier hpole hAC ι (fun _ => rfl) u)
  let Ψ : FundamentalGroup L.toSphere.complement (ι u) →* DehnGroup D d₀ :=
    Φ.comp (F.symm.trans E).toMonoidHom
  have hΨi : Injective Ψ := hΦi.comp (F.symm.trans E).injective
  -- every meridian comes from a component
  have hmer : ∀ d, ∃ (i : Fin n) (g : FundamentalGroup L.toSphere.complement (ι u)),
      IsConj (F (m i)) g ∧ (Ψ g = DehnGroup.meridian D d₀ d ∨
        Ψ g = (DehnGroup.meridian D d₀ d)⁻¹) := fun d => by
    obtain ⟨x, rfl⟩ := (D.slotDart o).surjective d
    obtain ⟨i, hi⟩ := hgen x
    refine ⟨i, F (E.symm ((D.toLinkDiagram o).arcGen x)), ?_, ?_⟩
    · simpa using (F.toMonoidHom.map_isConj (E.symm.toMonoidHom.map_isConj hi))
    · simp only [Ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply, hΦ x]
      by_cases h : o.out (D.slotDart o x) <;> simp [h]
  have hΨs : Surjective Ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← DehnGroup.closure_range_meridian d₀ hc,
      Subgroup.closure_le]
    rintro _ ⟨d, rfl⟩
    obtain ⟨i, g, -, hg | hg⟩ := hmer d
    · exact ⟨g, hg⟩
    · exact ⟨g⁻¹, by rw [map_inv, hg, inv_inv]⟩
  let Ψe : FundamentalGroup L.toSphere.complement (ι u) ≃* DehnGroup D d₀ :=
    MulEquiv.ofBijective Ψ ⟨hΨi, hΨs⟩
  -- a meridian class fixes a piece over its boundary torus
  have hfix₀ : ∀ i, ∃ b : Canon.Piece (ι u) (T.endCut i).surface, F (m i) • b = b := fun i => by
    obtain ⟨γ, hγ, hfree⟩ := hsmall i (L i 0) (mem_range_self 0)
      (stereoInv ⁻¹' range (T i)) (continuous_stereoInv.continuousAt.preimage_mem_nhds
        ((T.isOpenMap i).isOpen_range.mem_nhds ⟨(0, 0), T.core i 0⟩))
    let c : Path (ι (γ 1)) (ι u) := hpc.somePath _ _
    have hcollar : ∀ z, ι (γ z) ∈ range (T.endCut i).collar := fun z => by
      rw [T.range_endCut_collar]
      exact hγ z
    obtain ⟨b, hb⟩ := (T.endCut i).exists_smul_eq_self_of_curve (ι.comp γ) hcollar c
    obtain ⟨a, ha⟩ := isConj_iff.1 ((hfree.map ι (hpc₀.somePath _ _)) c)
    exact ⟨a • b, by
      show (FundamentalGroup.map ι u (m i)) • a • b = a • b
      rw [← ha, mul_smul, mul_smul, inv_smul_smul, hb]⟩
  refine ⟨ι u, Ψe, fun d => ?_⟩
  obtain ⟨i, g, hconj, hg⟩ := hmer d
  obtain ⟨b, hb⟩ := hfix₀ i
  obtain ⟨a, rfl⟩ := isConj_iff.1 hconj
  have hab : (a * F (m i) * a⁻¹) • a • b = a • b := by
    rw [mul_smul, mul_smul, inv_smul_smul, hb]
  refine ⟨i, a • b, ?_⟩
  rcases hg with h | h
  · rw [← h, show Ψe.symm (Ψ _) = _ from Ψe.symm_apply_apply _, hab]
  · rw [inv_eq_iff_eq_inv.1 h.symm, ← map_inv,
      show Ψe.symm (Ψ _) = _ from Ψe.symm_apply_apply _]
    exact inv_smul_eq_iff.2 hab.symm

/-- Pulled back to a group, a free abelian subgroup of rank two commutes with a conjugate of a
meridian, unless the code is a necklace of bigons. -/
theorem DehnGroup.exists_commute_meridian_of_mulEquiv {G : Type*} [Group G] {D : PD} {d₀ : D.Dart}
    (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPrime)
    (hN : ¬(Menasco.arcData D hc hr ha hp d₀).IsNecklace) (Ψ : G ≃* DehnGroup D d₀)
    (A : Subgroup G) (χ : A ≃* Multiplicative ℤ × Multiplicative ℤ) :
    ∃ (c : G) (d : D.Dart),
      ∀ a ∈ A, Commute a (c * Ψ.symm (DehnGroup.meridian D d₀ d) * c⁻¹) := by
  classical
  let A' := A.map Ψ.toMonoidHom
  let η : A' ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (A.equivMapOfInjective Ψ.toMonoidHom Ψ.injective).symm.trans χ
  have : IsMulCommutative A' :=
    ⟨⟨fun a b => η.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hsq : ∀ a ∈ A', a * a = 1 → a = 1 := fun a hA' h => by
    have h2 : η ⟨a, hA'⟩ ^ 2 = 1 := by
      rw [← map_pow, MulEquiv.map_eq_one_iff, pow_two]
      exact Subtype.ext h
    obtain ⟨⟨p, q⟩, hpq⟩ : ∃ z, η ⟨a, hA'⟩ = z := ⟨_, rfl⟩
    rw [hpq] at h2
    have h2' : p.toAdd = 0 ∧ q.toAdd = 0 := by
      have := congrArg (fun z => (z.1.toAdd, z.2.toAdd)) h2
      simp only [Prod.pow_fst, Prod.pow_snd, toAdd_pow, Prod.fst_one, Prod.snd_one, toAdd_one,
        Prod.mk.injEq, nsmul_eq_mul, Nat.cast_ofNat] at this
      omega
    have h1 : η ⟨a, hA'⟩ = η 1 := by
      rw [hpq, map_one]
      exact Prod.ext (toAdd_eq_zero.1 h2'.1) (toAdd_eq_zero.1 h2'.2)
    exact congrArg Subtype.val (η.injective h1)
  have hrank : ∀ τ : A' →* Multiplicative ℤ, ¬Injective τ := fun τ hτ => by
    let f := τ.comp η.symm.toMonoidHom
    let a := (f (.ofAdd 1, 1)).toAdd
    let b := (f (1, .ofAdd 1)).toAdd
    have hf : ∀ p q : ℤ, (f (.ofAdd p, .ofAdd q)).toAdd = p * a + q * b := fun p q => by
      have : ((Multiplicative.ofAdd p, Multiplicative.ofAdd q) :
          Multiplicative ℤ × Multiplicative ℤ) =
          ((.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ) ^ p *
            ((1, .ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ) ^ q := by
        apply Prod.ext <;> simp [← ofAdd_zsmul]
      rw [this, map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul,
        smul_eq_mul]
    have hfi : Injective f := hτ.comp η.symm.injective
    have h0 : ∀ p q : ℤ, p * a + q * b = 0 → p = 0 ∧ q = 0 := fun p q h => by
      have := hfi (a₁ := (.ofAdd p, .ofAdd q)) (a₂ := 1)
        (Multiplicative.toAdd.injective (by rw [hf, h, map_one, toAdd_one]))
      exact ⟨congrArg (fun z => z.1.toAdd) this, congrArg (fun z => z.2.toAdd) this⟩
    obtain ⟨hb, ha'⟩ := h0 b (-a) (by ring)
    have := (h0 1 0 (by rw [neg_eq_zero.1 ha']; ring)).1
    exact one_ne_zero this
  obtain ⟨g, d, hgd⟩ := DehnGroup.exists_commute_meridian hc hr ha hp hN A' hsq hrank
  refine ⟨Ψ.symm g, d, fun a ha' => ?_⟩
  simpa using (hgd _ ⟨a, ha', rfl⟩).map Ψ.symm

/-- Pulled back to a group, the conjugates of meridians have commutative centralisers, and a free
abelian group of rank two commutes with one unless two of them generate. -/
theorem DehnGroup.exists_meridians {G : Type*} [Group G] {D : PD} (d₀ : D.Dart)
    (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPrime)
    (Ψ : G ≃* DehnGroup D d₀) (Mer : Set G)
    (hMer : ∀ g, g ∈ Mer ↔ ∃ c d, g = c * Ψ.symm (DehnGroup.meridian D d₀ d) * c⁻¹) :
    (∀ m ∈ Mer, ∀ g h, Commute g m → Commute h m → Commute g h) ∧
      ∀ A : Subgroup G, Nonempty (A ≃* Multiplicative ℤ × Multiplicative ℤ) →
        (∃ m ∈ Mer, ∀ g ∈ A, Commute g m) ∨
          ∃ x ∈ Mer, ∃ y ∈ Mer, ∃ k : ℕ, Subgroup.closure {x, y} = ⊤ ∧ 0 < k ∧
            Commute ((y * x⁻¹) ^ k) x ∧ Commute ((y * x⁻¹) ^ k) y := by
  classical
  have hback : ∀ {a b : DehnGroup D d₀}, Commute a b → Commute (Ψ.symm a) (Ψ.symm b) :=
    fun h => h.map Ψ.symm
  have hmem : ∀ {z}, (∃ d, z = DehnGroup.meridian D d₀ d ∨ z = (DehnGroup.meridian D d₀ d)⁻¹) →
      Ψ.symm z ∈ Mer := by
    rintro _ ⟨d, rfl | rfl⟩
    · exact (hMer _).2 ⟨1, d, by simp⟩
    · exact (hMer _).2 ⟨1, D.edge d, by simp [DehnGroup.meridian_edge]⟩
  refine ⟨fun m hm g h hg hh => ?_, fun A ⟨χ⟩ => ?_⟩
  · obtain ⟨c, d, rfl⟩ := (hMer m).1 hm
    have key : ∀ x, Commute x (c * Ψ.symm (DehnGroup.meridian D d₀ d) * c⁻¹) →
        Commute (Ψ (c⁻¹ * x * c)) (DehnGroup.meridian D d₀ d) := fun x hx => by
      simpa [MulAut.conj_apply, mul_assoc] using
        ((hx.map (MulAut.conj c⁻¹).toMonoidHom).map Ψ)
    have h1 := hback (DehnGroup.commute_of_commute_meridian ha hp d (key g hg) (key h hh))
    simp only [MulEquiv.symm_apply_apply] at h1
    simpa [MulAut.conj_apply, mul_assoc] using h1.map (MulAut.conj c).toMonoidHom
  by_cases hN : (Menasco.arcData D hc hr ha hp d₀).IsNecklace
  · obtain ⟨x, y, k, hx, hy, hxy, hk, hkx, hky⟩ :=
      DehnGroup.exists_generators_of_isNecklace hc hr ha hp hN
    refine .inr ⟨_, hmem hx, _, hmem hy, k, ?_, hk, ?_, ?_⟩
    · have h := congrArg (Subgroup.map Ψ.symm.toMonoidHom) hxy
      rw [MonoidHom.map_closure, image_pair,
        Subgroup.map_top_of_surjective _ Ψ.symm.surjective] at h
      exact h
    · simpa using hback hkx
    · simpa using hback hky
  obtain ⟨c, d, hcd⟩ := DehnGroup.exists_commute_meridian_of_mulEquiv hc hr ha hp hN Ψ A χ
  exact .inl ⟨_, (hMer _).2 ⟨c, d, rfl⟩, hcd⟩

/-- **The meridians of a prime alternating code in the sphere.** -/
theorem exists_meridians_sphere {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (hr : D.IsReduced)
    (ha : D.IsAlternating) (hp : D.IsPrime) (d₀ : D.Dart) (T : Tube L.toSphere) :
    ∃ (x₀ : L.toSphere.complement) (Mer : Set (FundamentalGroup L.toSphere.complement x₀)),
      (∀ m ∈ Mer, ∃ (i : Fin n) (b : Canon.Piece x₀ (T.endCut i).surface), m • b = b) ∧
      (∀ m ∈ Mer, ∀ g h, Commute g m → Commute h m → Commute g h) ∧
      ∀ A : Subgroup (FundamentalGroup L.toSphere.complement x₀),
        Nonempty (A ≃* Multiplicative ℤ × Multiplicative ℤ) →
        (∃ m ∈ Mer, ∀ g ∈ A, Commute g m) ∨
          ∃ x ∈ Mer, ∃ y ∈ Mer, ∃ k : ℕ, Subgroup.closure {x, y} = ⊤ ∧ 0 < k ∧
            Commute ((y * x⁻¹) ^ k) x ∧ Commute ((y * x⁻¹) ^ k) y := by
  obtain ⟨x₀, Ψ, hfix⟩ := exists_mulEquiv_dehnGroup_sphere hD hc d₀ T
  refine ⟨x₀, {g | ∃ c d, g = c * Ψ.symm (DehnGroup.meridian D d₀ d) * c⁻¹}, ?_,
    DehnGroup.exists_meridians d₀ hc hr ha hp Ψ _ fun g => Iff.rfl⟩
  rintro _ ⟨c, d, rfl⟩
  obtain ⟨i, b, hb⟩ := hfix d
  exact ⟨i, c • b, by rw [mul_smul, mul_smul, inv_smul_smul, hb]⟩

end Knot

end
