/-
A toral piece with a normal cyclic subgroup in every boundary group is Seifert fibred.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.FreeCut
import Canon.Bridge.Proofs.TorusTheorem.Fibre.Kernel
import Canon.Lemmas.Knot.Menasco.TreeFixed
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.OfAction
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SlopeOfAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.Abelian
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Schreier

/-!
# A normal cyclic subgroup in every boundary group

Let a class `c` of infinite order of a geometrically atoroidal toral piece generate a normal
subgroup and lie in every boundary group.  If a class of the piece that is not zero on the
boundary kills `c`, its line is a tree on which `c` fixes a vertex and a boundary element does
not, so there is an essential annulus and the piece is Seifert fibred.  Otherwise `c` is central
and the kernel of the class is the group of a fibre surface, so it is free and the quotient by
`c` is virtually free.  It acts on a tree with finite edge stabilisers; if all boundary elements
fixed vertices the action would give a closed surface with free group, which is a sphere and
bounds a ball.

Route: in place of the Seifert fibre space theorem for Haken manifolds (Waldhausen,
Gordon–Heil), the fibre surface of a class with finitely generated kernel, Stallings' theorem
for a virtually free group and the essential annulus of an action on a tree.

## Main results

* `TorusTheorem.nonempty_seifertFibration_of_normal`
-/

open Set Function Topology FundamentalGroup MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon.TreeSplitting (PreservesAdj NoInversion)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

noncomputable section

namespace TorusTheorem

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A boundary element without fixed vertex gives a Seifert fibration. -/
theorem nonempty_seifertFibration_of_free (hX : IsToralPiece X)
    (hXo : Manifold3.IsOrientableManifold X) (hg : IsGeomAtoroidal X)
    {c : FundamentalGroup X x₀} (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    {V : Type*} [MulAction (FundamentalGroup X x₀) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : PreservesAdj (FundamentalGroup X x₀) T) (hinv : NoInversion (FundamentalGroup X x₀) T)
    (hv : ∃ v : V, c • v = v) (y : Canon.manifoldBoundary 3 X) (γ : Path x₀ (y : X))
    (hcy : fundamentalGroupMulEquivOfPath γ c ∈ (map (boundaryVal X) y).range)
    {g : FundamentalGroup X x₀}
    (hgy : fundamentalGroupMulEquivOfPath γ g ∈ (map (boundaryVal X) y).range)
    (hfree : ∀ v : V, g • v ≠ v) : Nonempty (Manifold3.SeifertFibration X) := by
  set E := fundamentalGroupMulEquivOfPath γ
  let _ : MulAction (FundamentalGroup X (y : X)) V := MulAction.compHom V E.symm.toMonoidHom
  have hsmul : ∀ (u : FundamentalGroup X x₀) (v : V), E u • v = u • v := fun u v => by
    show E.symm (E u) • v = u • v
    rw [E.symm_apply_apply]
  have hnormal : (Subgroup.zpowers (E c)).Normal := by
    have := hn.map E.toMonoidHom E.surjective
    rwa [MonoidHom.map_zpowers] at this
  obtain ⟨a, -, -, -, ha, -⟩ := NormalSurfaces.TorusUniqueness.exists_essentialAnnulus_of_action
    hX y (E c) (fun h => hc (E.symm_apply_apply c ▸ E.symm.toMonoidHom.isOfFinOrder h)) hnormal
    one_ne_zero (by rw [zpow_one]; exact hcy) hT
    (fun u => hadj (E.symm u)) (fun u => hinv (E.symm u))
    (hv.imp fun v hv => by rw [zpow_one, hsmul, hv])
    ⟨E g, hgy, fun v => by rw [hsmul]; exact hfree v⟩
  obtain ⟨S, -⟩ :=
    NormalSurfaces.TorusUniqueness.exists_hasSlope_of_isGeomAtoroidal hX hXo hg a ha
  exact ⟨S⟩

/-- A piece over the boundary is carried to the point and path that define it. -/
theorem mem_range_of_smul_eq {c : FundamentalGroup X x₀} (y : Canon.manifoldBoundary 3 X)
    (γ : Path x₀ (y : X))
    (h : c • Canon.Piece.of y.2 (qmk γ) = Canon.Piece.of y.2 (qmk γ)) :
    fundamentalGroupMulEquivOfPath γ c ∈ (map (boundaryVal X) y).range := by
  rw [Canon.Piece.smul_mk_eq_iff] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [← hu]
  exact ((fundamentalGroupMulEquivOfPath γ).apply_symm_apply _).symm

/-- An action with free edge stabilisers in which each boundary group fixes a vertex fixes a
vertex, as its surface would be closed, with free group, and no ball. -/
theorem exists_fixed_of_isFreeGroup_stabilizer {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M) {x₀ : M} {V : Type}
    [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : PreservesAdj (FundamentalGroup M x₀) T) (hinv : NoInversion (FundamentalGroup M x₀) T)
    (hbd : ∀ w : Canon.Piece x₀ (Canon.manifoldBoundary 3 M),
      ∃ v : V, ∀ g : FundamentalGroup M x₀, g • w = w → g • v = v)
    (hfree : ∀ u v : V, T.Adj u v → IsFreeGroup
      ↥(stabilizer (FundamentalGroup M x₀) u ⊓ stabilizer (FundamentalGroup M x₀) v)) :
    ∃ v : V, ∀ g : FundamentalGroup M x₀, g • v = v := by
  classical
  by_contra hfix
  push Not at hfix
  have := hor.1.t2Space
  have : LocallyPathConnectedSpace M := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the pieces over the boundary get vertices
  choose f hf using hbd
  let R := orbitRel (FundamentalGroup M x₀) (Canon.Piece x₀ (Canon.manifoldBoundary 3 M))
  let r : Canon.Piece x₀ (Canon.manifoldBoundary 3 M) → _ := fun w => (Quotient.mk R w).out
  have hr : ∀ w, ∃ g : FundamentalGroup M x₀, g • r w = w := fun w =>
    orbitRel_apply.1 (Setoid.symm (Quotient.exact (Quotient.out_eq (Quotient.mk R w))))
  choose k hk using hr
  let F : Canon.Piece x₀ (Canon.manifoldBoundary 3 M) → V := fun w => k w • f (r w)
  have hF : ∀ (g : FundamentalGroup M x₀) w, F (g • w) = g • F w := fun g w => by
    have hrw : r (g • w) = r w := congrArg Quotient.out
      (Quotient.sound (orbitRel_apply.2 (mem_orbit w g)))
    have h : ((g * k w)⁻¹ * k (g • w)) • r w = r w := by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, hk]
      calc k (g • w) • r w = k (g • w) • r (g • w) := by rw [hrw]
        _ = g • w := hk _
    show k (g • w) • f (r (g • w)) = g • k w • f (r w)
    rw [hrw, smul_smul, ← inv_smul_eq_iff, smul_smul]
    exact hf _ _ h
  let L₀ : Canon.Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
      (Canon.manifoldBoundary 3 M) :=
    { toFun := fun x hx p => F (Canon.Piece.of hx p)
      map_loop := fun x hx g p => by
        rw [show Canon.Piece.of hx (g.toPath.trans p) = g⁻¹ • Canon.Piece.of hx p by
          rw [Canon.Piece.smul_of, inv_inv], hF]
      map_path := fun x y hx hy p η hη => by rw [Canon.Piece.of_trans hx hy p η hη] }
  obtain ⟨S, hS, ⟨z, hz⟩, hSb, ⟨-, hinj⟩, hred⟩ :=
    Canon.exists_reduced_surface_of_action hT hadj hinv L₀ (.inr rfl) hfix
  obtain ⟨Ls⟩ := hS.surface
  let _ : MulAction (FundamentalGroup M x₀) {e : V × V // T.Adj e.1 e.2} :=
    { smul := Canon.smulEdge hadj
      one_smul := fun e => Subtype.ext (one_smul _ e.1)
      mul_smul := fun g h e => Subtype.ext (mul_smul g h e.1) }
  obtain ⟨p, hp⟩ := Canon.inter_manifoldBoundary_nonempty_of_isFreeGroup_stabilizer
    (x₀ := x₀) hS.smooth hinj Ls (fun x hx p => by
      set e := Ls.toFun x hx p
      have he : stabilizer (FundamentalGroup M x₀) e =
          stabilizer (FundamentalGroup M x₀) e.1.1 ⊓ stabilizer (FundamentalGroup M x₀) e.1.2 := by
        refine Subgroup.ext fun g => ⟨fun (h : g • e = e) =>
          ⟨congrArg (fun a : {e : V × V // T.Adj e.1 e.2} => a.1.1) h,
            congrArg (fun a : {e : V × V // T.Adj e.1 e.2} => a.1.2) h⟩,
          fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
      rw [he]
      exact hfree _ _ e.2)
    (fun x hx => ⟨fun φ => (hred x hx).1 ⟨φ⟩ (hirr.2 _ ⟨φ⟩ (hS.smooth.component x).isTwoSided)⟩)
    hz
  exact eq_empty_iff_forall_notMem.1 hSb p ⟨connectedComponentIn_subset S z hp.1, hp.2⟩

/-- The two generators of a boundary group fix a common vertex when all of it is elliptic, so all
of it fixes this vertex. -/
theorem exists_fixed_of_elliptic {G A V : Type*} [Group G] [Group A] [MulAction G V]
    {T : SimpleGraph V} (hT : T.IsTree) (hadj : PreservesAdj G T) (φ : A →* G)
    (e : A ≃* Multiplicative (ℤ × ℤ)) (hell : ∀ a, ∃ v : V, φ a • v = v) :
    ∃ v : V, ∀ a, φ a • v = v := by
  set a := e.symm (.ofAdd (1, 0)) with ha
  set b := e.symm (.ofAdd (0, 1)) with hb
  obtain ⟨v, hv⟩ := hell a
  obtain ⟨w, hw⟩ := hell b
  have hcomm : ∀ p q : A, Commute (φ p) (φ q) := fun p q =>
    (show Commute p q from e.injective (by rw [map_mul, map_mul, mul_comm])).map φ
  obtain ⟨u, hua, hub⟩ := hT.exists_common_fixed (fun g _ _ h => hadj g h) hv hw one_pos
    (by rw [pow_one]; exact (hcomm b a).mul_left ((Commute.refl _).inv_left))
  refine ⟨u, fun p => ?_⟩
  have hp : p = a ^ (e p).toAdd.1 * b ^ (e p).toAdd.2 := e.injective (by
    rw [ha, hb, map_mul, map_zpow, map_zpow, e.apply_symm_apply, e.apply_symm_apply]
    refine Multiplicative.toAdd.injective ?_
    simp)
  have hu : ∀ {q : A} (n : ℤ), φ q • u = u → φ q ^ n ∈ stabilizer G u := fun {q} n h =>
    zpow_mem (mem_stabilizer_iff.2 h) n
  rw [hp, map_mul, map_zpow, map_zpow]
  exact mem_stabilizer_iff.1 (mul_mem (hu _ hua) (hu _ hub))

/-- The kernel of a homomorphism to the integers that does not kill a central element is finitely
generated in a finitely generated group, and it has finite index modulo that element. -/
theorem exists_kernel_quotient {G : Type*} [Group G] [Group.FG G] (χ : G →* Multiplicative ℤ)
    {c : G} (hc : χ c ≠ 1) (hcomm : ∀ g, g * c = c * g) [(Subgroup.zpowers c).Normal] :
    χ.ker.FG ∧ Injective ((QuotientGroup.mk' (Subgroup.zpowers c)).comp χ.ker.subtype) ∧
      ((QuotientGroup.mk' (Subgroup.zpowers c)).comp χ.ker.subtype).range.FiniteIndex := by
  set m := (χ c).toAdd with hm
  have hm0 : m ≠ 0 := fun h => hc (Multiplicative.toAdd.injective h)
  have : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.2 hm0⟩
  let η : G →* Multiplicative (ZMod m.natAbs) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m.natAbs))).comp χ
  have : η.ker.FiniteIndex := inferInstance
  have hdvd : ∀ h : η.ker, m ∣ (χ h).toAdd := fun h => by
    have := congrArg Multiplicative.toAdd h.2
    exact Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
  have hcz : ∀ g (n : ℤ), Commute g (c ^ n) := fun g n => Commute.zpow_right (hcomm g) n
  let r : η.ker →* χ.ker :=
    { toFun := fun h => ⟨h * c ^ (-((χ h).toAdd / m)), by
        rw [MonoidHom.mem_ker, map_mul, map_zpow]
        refine Multiplicative.toAdd.injective ?_
        rw [toAdd_mul, toAdd_zpow, smul_eq_mul, ← hm, neg_mul, Int.ediv_mul_cancel (hdvd h)]
        simp⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        simp only [Subgroup.coe_mul, map_mul, toAdd_mul]
        rw [Int.add_ediv_of_dvd_left (hdvd a), neg_add, zpow_add, mul_assoc, mul_assoc,
          ← mul_assoc (b : G), (hcz (b : G) _).eq, mul_assoc]) }
  have hr : Surjective r := fun k => by
    have hk : (k : G) ∈ η.ker := by simp [η, MonoidHom.mem_ker.1 k.2]
    exact ⟨⟨k, hk⟩, Subtype.ext (by simp [r, MonoidHom.mem_ker.1 k.2])⟩
  refine ⟨(Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective hr), ?_, ?_⟩
  · refine (injective_iff_map_eq_one _).2 fun k hk => ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 hk)
    have hn' : (k : G) = c ^ n := hn.symm
    have h := congrArg (fun g => (χ g).toAdd) hn'
    simp only [map_zpow, toAdd_zpow, MonoidHom.mem_ker.1 k.2, toAdd_one, smul_eq_mul,
      zero_eq_mul] at h
    exact Subtype.ext (show (k : G) = 1 by rw [hn', h.resolve_right hm0, zpow_zero])
  · have : (η.ker.map (QuotientGroup.mk' (Subgroup.zpowers c))).FiniteIndex := ⟨fun h0 =>
      Subgroup.FiniteIndex.index_ne_zero (H := η.ker) (Nat.eq_zero_of_zero_dvd
        (h0 ▸ Subgroup.index_map_dvd η.ker (QuotientGroup.mk'_surjective _)))⟩
    refine Subgroup.finiteIndex_of_le (H := η.ker.map (QuotientGroup.mk' _)) ?_
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨r ⟨h, hh⟩, ?_⟩
    show QuotientGroup.mk' (Subgroup.zpowers c) (h * c ^ (-((χ h).toAdd / m))) = _
    rw [map_mul, map_zpow, show QuotientGroup.mk' (Subgroup.zpowers c) c = 1 from
      (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_zpowers c), one_zpow, mul_one]

/-- **A normal cyclic subgroup in every boundary group gives a Seifert fibration.** -/
theorem nonempty_seifertFibration_of_normal (hX : IsToralPiece X)
    (hXo : Manifold3.IsOrientableManifold X) (hg : IsGeomAtoroidal X) (x₀ : X)
    (c : FundamentalGroup X x₀) (hc : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal)
    (hW : ∀ w : Canon.Piece x₀ (Canon.manifoldBoundary 3 X), c • w = w) :
    Nonempty (Manifold3.SeifertFibration X) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcy : ∀ (y : Canon.manifoldBoundary 3 X) (γ : Path x₀ (y : X)),
      fundamentalGroupMulEquivOfPath γ c ∈ (map (boundaryVal X) y).range :=
    fun y γ => mem_range_of_smul_eq y γ (hW _)
  obtain ⟨y, φy, gy, hgy, hφg⟩ := exists_hom_ne_one_on_boundary hX
  let γ : Path x₀ (y : X) := PathConnectedSpace.somePath _ _
  set P := fundamentalGroupMulEquivOfPath γ
  let φ : FundamentalGroup X x₀ →* Multiplicative ℤ := φy.comp P.toMonoidHom
  have hφ : φ (P.symm gy) ≠ 1 := by simpa [φ] using hφg
  by_cases hφc : φ c = 1
  · -- the line of the class
    let _ : MulAction (FundamentalGroup X x₀) ℤ := MulAction.compHom ℤ φ
    have hsmul : ∀ (g : FundamentalGroup X x₀) (n : ℤ), g • n = (φ g).toAdd + n := fun _ _ => rfl
    refine nonempty_seifertFibration_of_free hX hXo hg hc hn Canon.isTree_intLine
      (fun g a b h => ?_) (fun g a b h hab hba => ?_) ⟨0, by simp [hsmul, hφc]⟩ y γ (hcy y γ)
      (g := P.symm gy) (by rwa [P.apply_symm_apply]) fun n h => hφ ?_
    · rw [Canon.intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
    · rw [Canon.intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
    · rw [hsmul] at h
      exact Multiplicative.toAdd.injective (by simpa using h)
  obtain ⟨L, χ, -, hχs, hχ⟩ :=
    NormalSurfaces.TorusUniqueness.exists_surjective_step φ ⟨c, hφc⟩
  have hχc : χ c ≠ 1 := fun h => hφc (Multiplicative.toAdd.injective (by simp [← hχ, h]))
  have hcomm : ∀ g, g * c = c * g := fun g => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hn.conj_mem c (Subgroup.mem_zpowers c) g)
    have h := congrArg (fun u => (χ u).toAdd) hk
    simp only [map_zpow, map_mul, map_inv, toAdd_zpow, toAdd_mul, toAdd_inv, smul_eq_mul] at h
    have hk1 : k = 1 := by
      refine (mul_eq_right₀ (fun h0 => hχc (Multiplicative.toAdd.injective h0))).1
        (h.trans ?_)
      ring
    rw [hk1, zpow_one] at hk
    conv_rhs => rw [hk]
    group
  have := fg_fundamentalGroup hX x₀
  obtain ⟨hfg, hj, hjfin⟩ := exists_kernel_quotient χ hχc hcomm
  have hKfree := isFreeGroup_ker hX x₀ hχs hfg hχc hcy
  -- the kernel meets each boundary group
  obtain ⟨eA⟩ := hX.nonempty_mulEquiv y
  let α : FundamentalGroup (Canon.manifoldBoundary 3 X) y →* FundamentalGroup X x₀ :=
    P.symm.toMonoidHom.comp (map (boundaryVal X) y)
  obtain ⟨a, ha, hχa⟩ :=
    NormalSurfaces.TorusUniqueness.exists_ne_one_of_kernel eA (χ.comp α)
  have : Nontrivial χ.ker := ⟨⟨α a, hχa⟩, 1, fun h => ha
    (hX.isPi1Injective y (P.symm.injective
      ((congrArg Subtype.val h).trans (map_one α).symm)))⟩
  obtain ⟨V, act, T, hT, hadj, hinv, hfix, hfin⟩ :=
    exists_tree_of_isFreeGroup ((QuotientGroup.mk' (Subgroup.zpowers c)).comp χ.ker.subtype) hj
  let π := QuotientGroup.mk' (Subgroup.zpowers c)
  let _ : MulAction (FundamentalGroup X x₀) V := MulAction.compHom V π
  have hπ : ∀ (g : FundamentalGroup X x₀) (v : V), g • v = π g • v := fun _ _ => rfl
  have hadj' : PreservesAdj (FundamentalGroup X x₀) T := fun g => hadj (π g)
  have hinv' : NoInversion (FundamentalGroup X x₀) T := fun g => hinv (π g)
  by_cases hell : ∀ (z : Canon.manifoldBoundary 3 X) (δ : Path x₀ (z : X))
      (g : FundamentalGroup X x₀),
      fundamentalGroupMulEquivOfPath δ g ∈ (map (boundaryVal X) z).range → ∃ v : V, g • v = v
  swap
  · push Not at hell
    obtain ⟨z, δ, g, hgz, hfree⟩ := hell
    exact nonempty_seifertFibration_of_free hX hXo hg hc hn hT hadj' hinv'
      (hT.connected.nonempty.elim fun v => ⟨v, by
        rw [hπ, show π c = 1 from (QuotientGroup.eq_one_iff c).2 (Subgroup.mem_zpowers c),
          one_smul]⟩) z δ (hcy z δ) hgz hfree
  -- all boundary groups are elliptic
  exfalso
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have := e.compactSpace
  have hor := hX.isOrientableManifold.of_homeomorph e
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  let E : FundamentalGroup X x₀ ≃* FundamentalGroup M (e x₀) :=
    MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph e x₀)
  let _ : MulAction (FundamentalGroup M (e x₀)) V := MulAction.compHom V E.symm.toMonoidHom
  have hE : ∀ (g : FundamentalGroup X x₀) (v : V), E g • v = g • v := fun g v => by
    show E.symm (E g) • v = g • v
    rw [E.symm_apply_apply]
  obtain ⟨v, hv⟩ := exists_fixed_of_isFreeGroup_stabilizer hor (hX.isIrreducible.of_homeomorph e)
    (x₀ := e x₀) hT (fun g => hadj' (E.symm g)) (fun g => hinv' (E.symm g)) (fun w => by
      obtain ⟨z', hz', p, rfl⟩ := w.exists_of
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      obtain ⟨z, rfl⟩ := e.surjective z'
      have hz : z ∈ Canon.manifoldBoundary 3 X := by
        rwa [← e.injective.mem_set_image, Canon.image_manifoldBoundary e]
      let δ : Path x₀ z :=
        (p.map e.symm.continuous).cast (e.symm_apply_apply x₀).symm (e.symm_apply_apply z).symm
      have hδ : δ.map e.continuous = p := Path.ext (funext fun t => e.apply_symm_apply _)
      obtain ⟨eZ⟩ := hX.nonempty_mulEquiv ⟨z, hz⟩
      obtain ⟨v, hv⟩ := exists_fixed_of_elliptic hT hadj'
        ((fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom.comp (map (boundaryVal X) ⟨z, hz⟩)) eZ
        fun a => hell ⟨z, hz⟩ δ _ ⟨a, (MulEquiv.apply_symm_apply _ _).symm⟩
      refine ⟨v, fun g hgw => ?_⟩
      obtain ⟨g, rfl⟩ := E.surjective g
      rw [hE]
      have h : fundamentalGroupMulEquivOfPath δ g ∈ (map (boundaryVal X) ⟨z, hz⟩).range := by
        refine mem_range_boundaryVal_of_map e ⟨z, hz⟩ hz' ?_
        rw [map_fundamentalGroupMulEquivOfPath, hδ]
        exact mem_range_of_smul_eq ⟨e z, hz'⟩ p hgw
      obtain ⟨a, ha⟩ := h
      have := hv a
      rwa [MonoidHom.comp_apply, ha, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.symm_apply_apply] at this) fun u v huv => by
    -- an edge group embeds in the integers
    let St : Subgroup (FundamentalGroup M (e x₀)) :=
      stabilizer (FundamentalGroup M (e x₀)) u ⊓ stabilizer (FundamentalGroup M (e x₀)) v
    let res : St →* Multiplicative ℤ := (χ.comp E.symm.toMonoidHom).comp St.subtype
    let eFree := IsFreeGroup.toFreeGroup χ.ker
    have hres : Injective res := (injective_iff_map_eq_one _).2 fun ⟨g, hgu, hgv⟩ hg1 => by
      refine Subtype.ext (E.symm.injective ?_)
      let k : χ.ker := ⟨E.symm g, hg1⟩
      suffices k = 1 from (congrArg Subtype.val this).trans (map_one E.symm).symm
      apply eFree.injective
      rw [map_one]
      refine (isOfFinOrder_iff_eq_one _).1 ?_
      refine eFree.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ?_)
      -- the powers of the image are in a finite set
      have hmem : ∀ n : ℕ, π (E.symm g) ^ n ∈ {q | q • u = u ∧ q • v = v} := fun n => by
        exact ⟨mem_stabilizer_iff.1 (pow_mem (mem_stabilizer_iff.2
            (show π (E.symm g) • u = u from hgu)) n),
          mem_stabilizer_iff.1 (pow_mem (mem_stabilizer_iff.2
            (show π (E.symm g) • v = v from hgv)) n)⟩
      have hfo : IsOfFinOrder (π (E.symm g)) := finite_powers.1
        ((hfin u v huv).subset fun _ ⟨n, hn⟩ => hn ▸ hmem n)
      obtain ⟨n, hn0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
      exact ⟨n, hn0, hj (by rw [map_pow, map_one]; exact hn)⟩
    have : IsFreeGroup (Multiplicative ℤ) :=
      IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))
    exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hres).symm
  obtain ⟨q, hq⟩ := hfix v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers c) q
  exact hq ((hE g v).symm.trans (hv (E g)))

end TorusTheorem
