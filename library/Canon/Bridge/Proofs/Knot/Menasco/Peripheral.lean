/-
Free abelian subgroups of rank two in the group of an alternating link exterior are peripheral.
-/
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTorusInjective
import Canon.Bridge.Proofs.Knot.Menasco.EndCentraliser
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement
import Canon.Bridge.Proofs.Knot.Menasco.MeridianGroup
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeExteriorBoundary

/-!
# Algebraic atoroidality of prime alternating links

For a prime alternating code that is no necklace of bigons a free abelian subgroup of rank two of
the group of the link commutes with a meridian.  The centraliser of a meridian is commutative, so
it fixes the piece over the boundary torus that the meridian fixes, and the subgroup is peripheral.

## Main results

* `Knot.Tube.smul_eq_self_of_commute`: the centraliser of a meridian fixes its piece;
* `Knot.Tube.exists_mem_peripheralStructureB_of_smul`: the stabiliser of a piece is peripheral;
* `Knot.Tube.exists_mem_peripheralStructureB_of_isAlternating`.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold
open Path.Homotopic.Quotient renaming mk → qmk

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- In the group of a link with π₁-injective boundary tori what commutes with a meridian fixes
the piece of the meridian, if the centraliser of the meridian is commutative. -/
theorem smul_eq_self_of_commute (T : Tube L)
    (hπ₂ : ∀ x : L.complement, Subsingleton (π_ 2 L.complement x))
    (hDi : ∀ i, Canon.IsPi1Injective (T.endCut i).surface) {x₀ : L.complement} {i : Fin n}
    {b : Canon.Piece x₀ (T.endCut i).surface} {m : FundamentalGroup L.complement x₀}
    (hm : m • b = b) (hcent : ∀ g h, Commute g m → Commute h m → Commute g h)
    {g : FundamentalGroup L.complement x₀} (hg : Commute g m) : g • b = b := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨φ⟩ := T.nonempty_homeomorph_endCut i
  have : PathConnectedSpace (T.endCut i).surface :=
    φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  obtain ⟨s⟩ := (inferInstance : Nonempty (T.endCut i).surface)
  obtain ⟨e₁⟩ := (T.endCut i).nonempty_mulEquiv_stabilizer (hDi i) b s
  let τ : stabilizer (FundamentalGroup L.complement x₀) b ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
    e₁.trans ((MulEquiv.ofBijective _
      (Canon.fundamentalGroup_map_bijective_of_homeomorph φ s)).trans
        (FundamentalGroup.torusEquiv (φ s).1 (φ s).2))
  -- the stabiliser is abelian, so it centralises the meridian
  have hstab : ∀ h ∈ stabilizer (FundamentalGroup L.complement x₀) b, Commute h m := fun h hh =>
    congrArg Subtype.val (τ.injective (show
      τ ((⟨h, hh⟩ : stabilizer (FundamentalGroup L.complement x₀) b) * ⟨m, hm⟩) =
        τ (⟨m, hm⟩ * ⟨h, hh⟩) by rw [map_mul, map_mul, mul_comm]))
  by_contra hgb
  obtain ⟨hone, htwo⟩ := (Canon.TwoSidedCut.smul_eq_self_or_of_commute hπ₂ T.endCut
    T.nonempty_homeomorph_endCut hDi T.isClosed_closed_endCut
    (fun i j h => T.disjoint_closed_endCut h) (b := b) (g := g)
    fun h hh => hcent g h hg (hstab h hh)).resolve_left hgb
  -- with one end and two pieces the group would be abelian
  have hall : ∀ h, Commute h m := fun h => by
    rcases htwo h with h1 | h1
    · exact hstab h h1
    · have h2 : (g⁻¹ * h) • b = b := by rw [mul_smul, h1, inv_smul_smul]
      have := hg.mul_left (hstab _ h2)
      rwa [mul_inv_cancel_left] at this
  have habel : ∀ u v : FundamentalGroup L.complement x₀, Commute u v := fun u v =>
    hcent u v (hall u) (hall v)
  have hn : n = 1 := by
    have h : Subsingleton (Fin n) := ⟨fun a c => (hone a).trans (hone c).symm⟩
    have h1 := Fintype.card_le_one_iff_subsingleton.2 h
    rw [Fintype.card_fin] at h1
    exact le_antisymm h1 i.pos
  subst hn
  obtain ⟨ab⟩ := L.nonempty_abelianization_addEquiv_sphere x₀
  have hcomm : commutator (FundamentalGroup L.complement x₀) = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact fun u _ => Subgroup.mem_centralizer_iff.2 fun v _ => habel v u
  have hinj : Injective (Abelianization.of (G := FundamentalGroup L.complement x₀)) := by
    rw [← MonoidHom.ker_eq_bot_iff, Abelianization.ker_of, hcomm]
  let f : FundamentalGroup L.complement x₀ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun u => .ofAdd (ab (Additive.ofMul (Abelianization.of u)) 0)) fun u v => by
      rw [map_mul, ofMul_mul, map_add, Pi.add_apply, ofAdd_add]
  have hfi : Injective f := fun u v huv => hinj <| by
    refine Additive.ofMul.injective (ab.injective (funext fun k => ?_))
    rw [Subsingleton.elim k 0]
    exact Multiplicative.ofAdd.injective huv
  let F : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
    f.comp ((Subgroup.subtype _).comp τ.symm.toMonoidHom)
  have hF : Injective F := hfi.comp (Subtype.val_injective.comp τ.symm.injective)
  set p := Multiplicative.toAdd (F (.ofAdd 1, 1))
  set q := Multiplicative.toAdd (F (1, .ofAdd 1))
  have hpq : ∀ a c : ℤ, Multiplicative.toAdd (F (.ofAdd a, .ofAdd c)) = a * p + c * q :=
    fun a c => by
    have e : ((Multiplicative.ofAdd a, Multiplicative.ofAdd c) :
        Multiplicative ℤ × Multiplicative ℤ) =
        ((.ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ) ^ a *
          ((1, .ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ) ^ c := by
      apply Prod.ext <;> simp [← ofAdd_zsmul]
    rw [e, map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul,
      smul_eq_mul]
  have hker : ∀ a c : ℤ, a * p + c * q = 0 → a = 0 ∧ c = 0 := fun a c h => by
    have h' := hF (a₁ := (.ofAdd a, .ofAdd c)) (a₂ := 1)
      (Multiplicative.toAdd.injective (by rw [hpq, h, map_one, toAdd_one]))
    exact ⟨congrArg (fun z => z.1.toAdd) h', congrArg (fun z => z.2.toAdd) h'⟩
  obtain ⟨hq, hp⟩ := hker q (-p) (by ring)
  exact one_ne_zero (hker 1 0 (by rw [neg_eq_zero.1 hp]; ring)).1

/-- A map carries an equation between two loops, each taken along a path, to the equation between
the images. -/
theorem conj_eq_of_map_conj_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X, Y)) {x₀ z s : X} {x' a' : Y} (hz : r z = x') (hs : r s = a') (p : Path x₀ z)
    (q : Path x₀ s) (l : Path z z) (η : Path s s) (l' : Path x' x') (η' : Path a' a')
    (hl : ∀ t, r (l t) = l' t) (hη : ∀ t, r (η t) = η' t)
    (e : qmk (p.trans (l.trans p.symm)) = qmk (q.trans (η.trans q.symm))) :
    qmk ((((q.symm.trans p).map r.continuous).cast hs.symm hz.symm).symm.trans
      (η'.trans (((q.symm.trans p).map r.continuous).cast hs.symm hz.symm))) = qmk l' := by
  subst hz hs
  obtain rfl : l' = l.map r.continuous := Path.ext (funext fun t => (hl t).symm)
  obtain rfl : η' = η.map r.continuous := Path.ext (funext fun t => (hη t).symm)
  have e' : qmk ((p.trans (l.trans p.symm)).map r.continuous) =
      qmk ((q.trans (η.trans q.symm)).map r.continuous) := by
    rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map, e]
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at e'
  simp only [Path.cast_rfl_rfl, Path.map_trans, ← Path.map_symm, Path.trans_symm,
    Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  have e'' := congrArg (fun w => Path.Homotopic.Quotient.trans (qmk (p.map r.continuous)).symm
    (w.trans (qmk (p.map r.continuous)))) e'
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at e''
  rw [← Path.Homotopic.Quotient.trans_assoc (qmk (p.map r.continuous)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at e''
  exact e''.symm

/-- Loops of the exterior that fix a piece over a boundary torus lie in a subgroup of the
peripheral structure. -/
theorem exists_mem_peripheralStructureB_of_smul (T : Tube L) (x : T.exterior)
    {x₀ : L.complement} (p : Path x₀ (T.exteriorInclusion x)) {i : Fin n}
    (b : Canon.Piece x₀ (T.endCut i).surface)
    (H : Subgroup (FundamentalGroup T.exterior x))
    (hH : ∀ h ∈ H, (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm
      (FundamentalGroup.map T.exteriorInclusion x h)) • b = b) :
    ∃ C ∈ FundamentalGroup.peripheralStructureB 3 T.exterior x, ∃ K ∈ C, H ≤ K := by
  obtain ⟨s, hs, q, rfl⟩ := b.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have hmem : ∀ z ∈ (T.endCut i).surface, (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      T.exterior := fun z hz => T.boundaryTorus_subset_exterior i hz
  let r : C(L.complement, T.exterior) := T.exteriorRetraction
  have hr : ∀ z (hz : z ∈ (T.endCut i).surface), r z = ⟨z.1, hmem z hz⟩ := fun z hz => by
    conv_lhs => rw [show z = T.exteriorInclusion ⟨z.1, hmem z hz⟩ from Subtype.ext rfl]
    exact T.exteriorRetraction_exteriorInclusion _
  have hrx : r (T.exteriorInclusion x) = x := T.exteriorRetraction_exteriorInclusion x
  let a : TopManifold.boundary 3 ↥T.exterior := ⟨⟨s.1, hmem s hs⟩, by
    rw [T.boundary_exterior]
    exact mem_iUnion.2 ⟨i, hs⟩⟩
  let γ : Path (a : T.exterior) x :=
    ((q.symm.trans p).map r.continuous).cast (hr s hs).symm hrx.symm
  refine ⟨_, ⟨a, γ, rfl⟩, FundamentalGroup.peripheralSubgroupB _ a γ, ⟨1, ?_⟩,
    fun h hh => ?_⟩
  · exact (Subgroup.map_id _).symm.trans (congrArg (fun f => Subgroup.map f _)
      (MonoidHom.ext fun u => by
        show u = MulAut.conj 1 u
        rw [map_one]
        rfl))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective h
  obtain ⟨η, hη⟩ := (Canon.Piece.smul_mk_eq_iff _ hs q).1 (hH _ hh)
  obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective η
  have hbd : ∀ t, (⟨(η t).1.1, hmem _ (η t).2⟩ : T.exterior) ∈
      TopManifold.boundary 3 ↥T.exterior := fun t => by
    rw [T.boundary_exterior]
    exact mem_iUnion.2 ⟨i, (η t).2⟩
  let η' : Path a a :=
    { toFun := fun t => ⟨⟨(η t).1.1, hmem _ (η t).2⟩, hbd t⟩
      continuous_toFun := ((continuous_subtype_val.comp
        (continuous_subtype_val.comp η.continuous)).subtype_mk _).subtype_mk hbd
      source' := Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) η.source))
      target' := Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) η.target)) }
  refine ⟨_, ⟨FundamentalGroup.fromPath (qmk η'), rfl⟩, ?_⟩
  -- in the complement
  have e : qmk (p.trans ((l.map T.exteriorInclusion.continuous).trans p.symm)) =
      qmk (q.trans ((η.map continuous_subtype_val).trans q.symm)) := by
    refine Eq.trans ?_ (hη.symm.trans ?_)
    · show _ = (qmk p.symm).symm.trans ((qmk (l.map T.exteriorInclusion.continuous)).trans
        (qmk p.symm))
      rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
      simp only [Path.Homotopic.Quotient.mk_trans]
    · simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rfl
  -- back in the exterior
  exact congrArg FundamentalGroup.fromPath (conj_eq_of_map_conj_eq r hrx (hr s hs) p q
    (l.map T.exteriorInclusion.continuous) (η.map continuous_subtype_val) l
    (η'.map continuous_subtype_val) (fun t => T.exteriorRetraction_exteriorInclusion (l t))
    (fun t => hr _ (η t).2) e)

/-- **Algebraic atoroidality.**  In the exterior of a link with a connected reduced prime
alternating code that is no necklace of bigons every free abelian subgroup of rank two lies in a
subgroup of the peripheral structure. -/
theorem exists_mem_peripheralStructureB_of_isAlternating
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L.toSphere) (hn : 0 < n)
    (hs : ¬L.IsSplitLink) (hu : n = 1 → ¬L.UnorientedEquivalent (trivialLink n))
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOf o L) (hc : D.IsConnected)
    (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPrime) {d₀ : D.Dart}
    (hN : ¬(Menasco.arcData D hc hr ha hp d₀).IsNecklace) (x : T.exterior)
    (H : Subgroup (FundamentalGroup T.exterior x)) (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ C ∈ FundamentalGroup.peripheralStructureB 3 T.exterior x, ∃ K ∈ C, H ≤ K := by
  have := L.toSphere.pathConnectedSpace_complement_sphere
  have hπ₂ := L.toSphere.subsingleton_piTwo_complement T (L.isIrreducible_complement hn hs)
  have hDi : ∀ i, Canon.IsPi1Injective (T.endCut i).surface :=
    T.isPi1Injective_boundaryTorus_of_not_isSplitLink hn hs hu
  obtain ⟨x₀, Ψ, hfix⟩ := exists_mulEquiv_dehnGroup_sphere hD hc d₀ T
  obtain ⟨p⟩ := PathConnectedSpace.joined x₀ (T.exteriorInclusion x)
  let Φ : FundamentalGroup T.exterior x ≃* FundamentalGroup L.toSphere.complement x₀ :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm)
  have hΦ : ∀ h, Φ h = FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm
      (FundamentalGroup.map T.exteriorInclusion x h) := fun h => rfl
  obtain ⟨χ⟩ := hH
  obtain ⟨c, d, hcd⟩ := DehnGroup.exists_commute_meridian_of_mulEquiv hc hr ha hp hN Ψ
    (H.map Φ.toMonoidHom) (((H.equivMapOfInjective Φ.toMonoidHom Φ.injective).symm.trans χ).trans
      (MulEquiv.prodMultiplicative ℤ ℤ))
  have hcent := (DehnGroup.exists_meridians d₀ hc hr ha hp Ψ
    {g | ∃ c d, g = c * Ψ.symm (DehnGroup.meridian D d₀ d) * c⁻¹} fun g => Iff.rfl).1 _
      ⟨c, d, rfl⟩
  obtain ⟨i, b, hb⟩ := hfix d
  have hcb : (c * Ψ.symm (DehnGroup.meridian D d₀ d) * c⁻¹) • c • b = c • b := by
    rw [mul_smul, mul_smul, inv_smul_smul, hb]
  refine T.exists_mem_peripheralStructureB_of_smul x p (c • b) H fun h hh => ?_
  rw [← hΦ]
  exact T.smul_eq_self_of_commute hπ₂ hDi hcb hcent
    (hcd _ (Subgroup.mem_map_of_mem Φ.toMonoidHom hh))

end Knot.Tube

end
