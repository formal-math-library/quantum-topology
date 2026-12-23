import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.LevineTristram.EndKernel
import Canon.Lemmas.Manifold3.BoundaryToriEnd
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold.Orientation
import Canon.Manifold3.SlopeDistance
import Canon.Surface.Torus

/-!
# Two cyclic fillings when the rank is two

At most one dimension of the classes of a compact oriented manifold bounded by a torus is seen on
the torus. So if two elements of the abelianised group are independent and two slopes have fillings
with cyclic groups, each slope is primitive, the two are congruent up to sign modulo the slope
that dies, and each filling has an infinite cyclic group.

## Main results

* `Canon.SpherePair.restriction_det_eq_zero`
* `Canon.SpherePair.exists_nonempty_mulEquiv_int`
* `Canon.SpherePair.exists_framing`
-/

noncomputable section

open Set Topology Module AlgebraicTopology Manifold3
open scoped Manifold ContDiff unitInterval

namespace Canon.SpherePair

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The loop `s ↦ (p s, q s)` on the torus of the boundary. -/
def torusPath (T : BoundaryTori M 1) (v : ℤ × ℤ) : Path (T.torus 0 (1, 1)) (T.torus 0 (1, 1)) where
  toFun s := T.torus 0 (Circle.exp (2 * Real.pi * (v.1 * s)), Circle.exp (2 * Real.pi * (v.2 * s)))
  continuous_toFun := (T.isEmbedding 0).continuous.comp (by fun_prop)
  source' := by simp
  target' := by
    simp [mul_comm (2 * Real.pi)]

/-- The class of the loop in the abelianised group. -/
def torusClass (T : BoundaryTori M 1) (v : ℤ × ℤ) :
    Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) :=
  Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (torusPath T v))))

/-- The class is linear in the slope. -/
theorem torusClass_eq (T : BoundaryTori M 1) (v : ℤ × ℤ) :
    torusClass T v = v.1 • torusClass T (1, 0) + v.2 • torusClass T (0, 1) := by
  have h := FundamentalGroup.torus_eq_zpow_mul_zpow (T.isEmbedding 0).continuous (1 : Circle) 1
    v.1 v.2 (torusPath T (1, 0)) (torusPath T (0, 1)) (torusPath T v)
    (fun t => by simp [torusPath]) (fun t => by simp [torusPath])
    (fun t => by simp [torusPath])
  simp only [torusClass]
  rw [h, map_mul, map_zpow, map_zpow, ofMul_mul, ofMul_zpow, ofMul_zpow]

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **At most half lives on one torus.** Two integral classes restrict to dependent classes of the
boundary torus. -/
theorem restriction_det_eq_zero (o : Manifold.Orientation (𝓡∂ 3) M) (T : BoundaryTori M 1)
    (f g : Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) →+ ℤ) :
    f (torusClass T (1, 0)) * g (torusClass T (0, 1)) =
      f (torusClass T (0, 1)) * g (torusClass T (1, 0)) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  let W : TopologicalSpace.Opens M :=
    ⟨((𝓡∂ 3).boundary M)ᶜ, (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  obtain ⟨β, s, hβ, hclosed, hcpt, hs, hid⟩ := T.exists_end_interior W rfl
  have hint : ∀ x : W, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  have : IsManifold (𝓡∂ (2 + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hO' : IsOrientation fun (z : singularChain W (2 + 1)) x =>
      Manifold.IsLocalCycleAt (o.restrictOpens W) z x :=
    Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by norm_num) hint
  have hT := Manifold.isOrientation_isLocalCycleAt
    Surface.torusOrientation (n := 2) (by simp) two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint
  let p : C(Fin 1 × (Circle × Circle), Circle × Circle) := ⟨Prod.snd, continuous_snd⟩
  have hp : IsLocalHomeomorph p :=
    (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).isLocalHomeomorph
  have hV := hT.pullback hp
  have hle := End.two_mul_finrank_restrictionClasses_le hβ hV hO' two_ne_zero (k := 1) rfl hclosed
    hcpt
  have := Oriented.finiteDimensional_middle hV two_ne_zero (rfl : (1 : ℕ) + 1 = 2)
  let i : C(Circle × Circle, Fin 1 × (Circle × Circle)) := ⟨fun a => (0, a), by fun_prop⟩
  let j : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  have htop : finrank ℚ (singularCohomologyB ℚ (Fin 1 × (Circle × Circle)) ℚ 1) ≤ 2 := by
    have hinj : Function.Injective (singularCohomologyB.map ℚ ℚ 1 i) :=
      Function.LeftInverse.injective (g := singularCohomologyB.map ℚ ℚ 1 p) fun c => by
        rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
          show i.comp p = ContinuousMap.id _ from
            ContinuousMap.ext fun x => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl,
          singularCohomologyB.map_id]
        rfl
    have : FiniteDimensional ℚ (singularCohomologyB ℚ (Circle × Circle) ℚ 1) :=
      Module.Finite.equiv (singularCohomologyOneTorusEquiv ℚ ℚ).symm
    refine (LinearMap.finrank_le_finrank_of_injective hinj).trans (le_of_eq ?_)
    rw [(singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq, finrank_prod, finrank_self]
  set R := (End.restrictionClasses β 1).map (singularCohomologyB.map ℚ ℚ 1 i)
  have hR : finrank ℚ R ≤ 1 := (Submodule.finrank_map_le _ _).trans (by omega)
  set H := singularCohomologyOneEquivHom ℚ M ℚ (T.torus 0 (1, 1))
  let ab : Additive (FundamentalGroup M (T.torus 0 (1, 1))) →+
      Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) :=
    MonoidHom.toAdditive Abelianization.of
  let cl : (Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) →+ ℤ) →
      singularCohomologyB ℚ M ℚ 1 :=
    fun φ => H.symm ((Int.castAddHom ℚ).comp (φ.comp ab))
  have hmem : ∀ c, singularCohomologyB.map ℚ ℚ 1 j c ∈ R := fun c => by
    let val : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨_, ⟨singularCohomologyB.map ℚ ℚ 1 val c, rfl⟩, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp,
      show val.comp ((End.slice β (-1)).comp i) = (val.comp s).comp j from
        ContinuousMap.ext fun x => congrArg val (hs (0, x)).symm,
      singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1
        (f := (val.comp s).comp j) (g := j) (hid.symm.comp (ContinuousMap.Homotopic.refl j))]
  obtain ⟨u, hu⟩ : ∃ u : R, ∀ w : R, ∃ r : ℚ, r • u = w :=
    finrank_le_one_iff.1 hR
  obtain ⟨a, ha⟩ := hu ⟨_, hmem (cl f)⟩
  obtain ⟨b, hb⟩ := hu ⟨_, hmem (cl g)⟩
  -- the values on the loops of the torus are proportional
  let δ : ℤ × ℤ → FundamentalGroup (Circle × Circle) (1, 1) := fun v =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      { toFun := fun s : I => ((Circle.exp (2 * Real.pi * (v.1 * s)) : Circle),
          (Circle.exp (2 * Real.pi * (v.2 * s)) : Circle))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [mul_comm (2 * Real.pi)] })
  have hval : ∀ (φ : Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) →+ ℤ)
      (r : ℚ), r • (u : singularCohomologyB ℚ (Circle × Circle) ℚ 1) =
        singularCohomologyB.map ℚ ℚ 1 j (cl φ) → ∀ v, (φ (torusClass T v) : ℚ) =
          r * singularCohomologyOneEquivHom ℚ (Circle × Circle) ℚ (1, 1) u
            (Additive.ofMul (δ v)) := by
    intro φ r hr v
    have h := singularCohomologyOneEquivHom_map ℚ ℚ j (1, 1) (cl φ)
    rw [← hr, map_smul] at h
    have h' := DFunLike.congr_fun h (Additive.ofMul (δ v))
    rw [AddMonoidHom.smul_apply, smul_eq_mul] at h'
    rw [h']
    exact (DFunLike.congr_fun (H.apply_symm_apply ((Int.castAddHom ℚ).comp (φ.comp ab)))
      (Additive.ofMul (FundamentalGroup.map j (1, 1) (δ v)))).symm
  have ef := hval f a (congrArg Subtype.val ha)
  have eg := hval g b (congrArg Subtype.val hb)
  have : (f (torusClass T (1, 0)) * g (torusClass T (0, 1)) : ℚ) =
      f (torusClass T (0, 1)) * g (torusClass T (1, 0)) := by
    rw [ef, ef, eg, eg]; ring
  exact_mod_cast this

omit [SecondCountableTopology M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- When two classes of the manifold are independent, a cyclic filling makes the class of its
slope one of a basis of all classes, and its group is infinite cyclic. -/
theorem exists_nonempty_mulEquiv_int (T : BoundaryTori M 1)
    {va vb : Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1))))}
    (hab : ∀ m n : ℤ, m • va + n • vb = 0 → m = 0 ∧ n = 0) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r.1 r.2) W)
    (x : W) [IsCyclic (FundamentalGroup W x)] :
    (∃ e : Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) ≃+ ℤ × ℤ,
        e (torusClass T r) = (0, 1)) ∧
      PathConnectedSpace W ∧ ∀ y : W, Nonempty (FundamentalGroup W y ≃* Multiplicative ℤ) := by
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨j, hWpc, -, hj⟩ := T.exists_fillingMap 0 hr hW
  obtain ⟨hsurj, hker⟩ := hj (T.torus 0 (1, 1))
  have hcyc : IsCyclic (FundamentalGroup W (j (T.torus 0 (1, 1)))) :=
    isCyclic_of_surjective
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (j (T.torus 0 (1, 1))))
      (MulEquiv.surjective _)
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_zpow_surjective
  obtain ⟨t₀, ht₀⟩ := hsurj g₀
  set c := torusClass T r
  set t := Additive.ofMul (Abelianization.of t₀)
  let Q := Abelianization (FundamentalGroup M (T.torus 0 (1, 1))) ⧸
    Subgroup.zpowers (Additive.toMul c : Abelianization (FundamentalGroup M (T.torus 0 (1, 1))))
  have hkill : ∀ {G : Type} [CommGroup G] (ψ :
      Abelianization (FundamentalGroup M (T.torus 0 (1, 1))) →* G),
      ψ (Additive.toMul c) = 1 →
      (FundamentalGroup.map j (T.torus 0 (1, 1))).ker ≤ (ψ.comp Abelianization.of).ker := by
    intro G _ ψ hψ
    refine hker _ (Canon.killsLoopsThrough_of_curve _ _ ((Path.refl (T.torus 0 (1, 1))).cast rfl (by
      show T.curve 0 r.1 r.2 1 = (T.torus 0 (1, 1))
      simp [BoundaryTori.curve])) ?_)
    refine Eq.trans (congrArg (fun q => ψ (Abelianization.of (FundamentalGroup.fromPath q))) ?_) hψ
    rw [Path.Homotopic.Quotient.mk_refl_cast_conj]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
    show T.curve 0 r.1 r.2 (Canon.circlePath s) = torusPath T r s
    simp only [BoundaryTori.curve, Canon.circlePath, torusPath, Path.coe_mk',
      ContinuousMap.coe_mk, ← Circle.exp_zsmul, zsmul_eq_mul]
    exact congrArg (T.torus 0) (Prod.ext (congrArg Circle.exp (by ring))
      (congrArg Circle.exp (by ring)))
  have hgen : ∀ z, ∃ n m : ℤ, z = n • t + m • c := fun z => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain ⟨n, hn⟩ := hg₀ (FundamentalGroup.map j (T.torus 0 (1, 1)) y)
    have h1 : t₀ ^ n / y ∈ (FundamentalGroup.map j (T.torus 0 (1, 1))).ker := by
      rw [MonoidHom.mem_ker, map_div, map_zpow, ht₀, show g₀ ^ n = _ from hn, div_self']
    have h2 : QuotientGroup.mk' (Subgroup.zpowers (Additive.toMul c))
        (Abelianization.of (t₀ ^ n / y)) = 1 :=
      MonoidHom.mem_ker.1 (hkill (QuotientGroup.mk' (Subgroup.zpowers (Additive.toMul c)))
        ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)) h1)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 h2)
    refine ⟨n, -m, ?_⟩
    rw [map_div, map_zpow, show Abelianization.of y = _ from hy] at hm
    have h3 : m • c = n • t - z := congrArg Additive.ofMul hm
    rw [neg_smul, eq_comm, add_neg_eq_iff_eq_add, ← sub_eq_iff_eq_add']
    exact h3.symm
  have hind : ∀ n m : ℤ, n • t + m • c = 0 → n = 0 ∧ m = 0 := by
    intro n m hnm
    obtain ⟨u₁, u₂, hu⟩ := hgen va
    obtain ⟨v₁, v₂, hv⟩ := hgen vb
    obtain ⟨h1, h2⟩ := hab (n * v₂ - m * v₁) (u₁ * m - u₂ * n) (by
      rw [hu, hv]
      linear_combination (norm := module) (u₁ * v₂ - u₂ * v₁) • hnm)
    rcases eq_or_ne (u₁ * v₂ - u₂ * v₁) 0 with hD | hD
    · exfalso
      obtain ⟨hv1, hu1⟩ := hab v₁ (-u₁) (by
        rw [hu, hv, show v₁ • (u₁ • t + u₂ • c) + -u₁ • (v₁ • t + v₂ • c) =
          (-(u₁ * v₂ - u₂ * v₁)) • c by module, hD, neg_zero, zero_smul])
      obtain ⟨hv2, hu2⟩ := hab v₂ (-u₂) (by
        rw [hu, hv, show v₂ • (u₁ • t + u₂ • c) + -u₂ • (v₁ • t + v₂ • c) =
          (u₁ * v₂ - u₂ * v₁) • t by module, hD, zero_smul])
      refine one_ne_zero (hab 1 0 ?_).1
      rw [hu, neg_eq_zero.1 hu1, neg_eq_zero.1 hu2]
      simp
    · exact ⟨mul_left_cancel₀ hD (by linear_combination u₁ * h1 + v₁ * h2),
        mul_left_cancel₀ hD (by linear_combination u₂ * h1 + v₂ * h2)⟩
  let Φ : ℤ × ℤ →+ Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1)))) :=
    (zmultiplesHom _ t).coprod (zmultiplesHom _ c)
  have hΦ : Function.Bijective Φ := ⟨(injective_iff_map_eq_zero Φ).2 fun v hv =>
    Prod.ext (hind v.1 v.2 hv).1 (hind v.1 v.2 hv).2, fun z => by
    obtain ⟨n, m, rfl⟩ := hgen z; exact ⟨(n, m), rfl⟩⟩
  set e := (AddEquiv.ofBijective Φ hΦ).symm
  have het : e t = (1, 0) := e.symm.injective (by simp [e, Φ])
  have hec : e c = (0, 1) := e.symm.injective (by simp [e, Φ])
  refine ⟨⟨e, hec⟩, hWpc, fun y => ?_⟩
  let ψ : Abelianization (FundamentalGroup M (T.torus 0 (1, 1))) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicativeRight ((AddMonoidHom.fst ℤ ℤ).comp e.toAddMonoidHom)
  let χ : FundamentalGroup W (j (T.torus 0 (1, 1))) →* Multiplicative ℤ :=
    MonoidHom.liftOfSurjective (FundamentalGroup.map j (T.torus 0 (1, 1))) hsurj
      ⟨ψ.comp Abelianization.of, hkill ψ (congrArg Prod.fst hec)⟩
  have hχ : χ g₀ = Multiplicative.ofAdd 1 := by
    rw [← ht₀]
    exact (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans
      (congrArg Multiplicative.ofAdd (congrArg Prod.fst het))
  have hχn : ∀ n : ℤ, χ (g₀ ^ n) = Multiplicative.ofAdd n := fun n => by
    rw [map_zpow, hχ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (j (T.torus 0 (1, 1)))).trans
    (MulEquiv.ofBijective χ ⟨fun g g' h => ?_, fun k => ⟨g₀ ^ k.toAdd, hχn _⟩⟩)⟩
  obtain ⟨m, rfl⟩ := hg₀ g
  obtain ⟨m', rfl⟩ := hg₀ g'
  exact congrArg (g₀ ^ ·) (Multiplicative.ofAdd.injective ((hχn m).symm.trans (h.trans (hχn m'))))

/-- **The framing.** If the abelianised group has two independent elements then two slopes with
cyclic fillings differ, up to sign, by a multiple of a slope that dies in it and completes the
first to a basis. -/
theorem exists_framing (o : Manifold.Orientation (𝓡∂ 3) M) (T : BoundaryTori M 1)
    {a b : Additive (Abelianization (FundamentalGroup M (T.torus 0 (1, 1))))}
    (hab : ∀ m n : ℤ, m • a + n • b = 0 → m = 0 ∧ n = 0) {r₁ r₂ : ℤ × ℤ}
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2) (hne : slopeDistance r₁ r₂ ≠ 0)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)]
    (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)] :
    ∃ (k₁ k₂ n ε : ℤ), k₁ * r₁.1 + k₂ * r₁.2 = 1 ∧ n ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      r₂.1 = ε * r₁.1 + ε * n * k₂ ∧ r₂.2 = ε * r₁.2 - ε * n * k₁ ∧
      torusClass T (k₂, -k₁) = 0 := by
  obtain ⟨⟨e, he⟩, -, -⟩ := exists_nonempty_mulEquiv_int T hab h₁ hW₁ x₁
  obtain ⟨⟨e', he'⟩, -, -⟩ := exists_nonempty_mulEquiv_int T hab h₂ hW₂ x₂
  set k₁ := (e (torusClass T (1, 0))).2
  set k₂ := (e (torusClass T (0, 1))).2
  have hlin : ∀ v : ℤ × ℤ, e (torusClass T v) =
      v.1 • e (torusClass T (1, 0)) + v.2 • e (torusClass T (0, 1)) := fun v => by
    conv_lhs => rw [torusClass_eq, map_add, map_zsmul, map_zsmul]
  have hdet := restriction_det_eq_zero o T ((AddMonoidHom.fst ℤ ℤ).comp e.toAddMonoidHom)
    ((AddMonoidHom.snd ℤ ℤ).comp e.toAddMonoidHom)
  have hk : k₁ * r₁.1 + k₂ * r₁.2 = 1 := by
    have := congrArg Prod.snd ((hlin r₁).symm.trans he)
    simp at this
    linarith
  have hz₁ := congrArg Prod.fst ((hlin r₁).symm.trans he)
  simp at hz₁ hdet
  have hfst₁ : (e (torusClass T (1, 0))).1 = 0 := by
    linear_combination k₁ * hz₁ + r₁.2 * hdet - (e (torusClass T (1, 0))).1 * hk
  have hfst₂ : (e (torusClass T (0, 1))).1 = 0 := by
    linear_combination k₂ * hz₁ - r₁.1 * hdet - (e (torusClass T (0, 1))).1 * hk
  have hcl : ∀ v : ℤ × ℤ, torusClass T v = (k₁ * v.1 + k₂ * v.2) • torusClass T r₁ := fun v =>
    e.injective (by
      rw [map_zsmul, he, hlin]
      refine Prod.ext ?_ ?_ <;> simp [hfst₁, hfst₂, k₁, k₂] <;> ring)
  set ε := k₁ * r₂.1 + k₂ * r₂.2
  have hunit : ε * (e' (torusClass T r₁)).2 = 1 := by
    have := congrArg Prod.snd ((congrArg e' (hcl r₂)).symm.trans he')
    simpa using this
  have hε : ε = 1 ∨ ε = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hunit
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> rfl
  set m := r₂.1 * r₁.2 - r₂.2 * r₁.1
  refine ⟨k₁, k₂, ε * m, ε, hk, ?_, hε, ?_, ?_, ?_⟩
  · refine mul_ne_zero (fun h => by rw [h, mul_zero] at hε2; exact zero_ne_one hε2) fun h => hne ?_
    simp only [slopeDistance]
    rw [show r₁.1 * r₂.2 - r₁.2 * r₂.1 = 0 by linear_combination -h]
    rfl
  · linear_combination -r₂.1 * hk - m * k₂ * hε2
  · linear_combination -r₂.2 * hk + m * k₁ * hε2
  · rw [hcl, show k₁ * k₂ + k₂ * -k₁ = 0 by ring, zero_smul]

end Canon.SpherePair

end
