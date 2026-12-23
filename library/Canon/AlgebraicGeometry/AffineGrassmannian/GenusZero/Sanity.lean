import Canon.AlgebraicGeometry.AffineGrassmannian.GenusZero
import Mathlib.Tactic.Group

noncomputable section

open HopfAlgebra IsLocalRing WithConv
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry.GenusZeroSanity

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- `G(ψ ∘ φ) = G(ψ) ∘ G(φ)`. -/
lemma pointsMap_comp {R S T : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] (ψ : S →ₐ[k] T) (φ : R →ₐ[k] S) (u : Points k H R) :
    pointsMap k H (ψ.comp φ) u = pointsMap k H ψ (pointsMap k H φ u) := Units.ext rfl

/-- `G(id) = id`. -/
lemma pointsMap_id {R : Type*} [CommRing R] [Algebra k R] (u : Points k H R) :
    pointsMap k H (AlgHom.id k R) u = u := Units.ext rfl

/-- An injective ring map gives an injective map of points. -/
lemma pointsMap_injective {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (hφ : Function.Injective φ) : Function.Injective (pointsMap k H φ) :=
  fun u v h => by
    have h' := congrArg (fun w : Points k H S => ofConv (w : WithConv (H →ₐ[k] S))) h
    exact Units.ext (ofConv_injective (AlgHom.ext fun x => hφ (AlgHom.congr_fun h' x)))

/-- For the trivial group `G = Spec k`, `G(R)` is a point. -/
lemma points_trivial_subsingleton (R : Type*) [CommRing R] [Algebra k R] :
    Subsingleton (Points k k R) :=
  ⟨fun _ _ => Units.ext (ofConv_injective (Subsingleton.elim _ _))⟩

/-- `k[z, z⁻¹] → k((t))` sends `zⁿ` to `tⁿ`. -/
lemma toLaurentSeriesAlgHom_T (n : ℤ) :
    LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T n) = HahnSeries.single n 1 :=
  (AddMonoidAlgebra.lift_single _ _ _).trans (by rw [Algebra.smul_def, map_one, one_mul]; rfl)

/-- The genus-zero loop map sends `zⁿ ↦ u⁻ⁿ` (`u = z⁻¹` the coordinate at `∞`): `z ↦ u⁻¹`. -/
theorem toLaurentSeriesAtInfinity_T (n : ℤ) :
    LaurentPolynomial.toLaurentSeriesAtInfinity k (LaurentPolynomial.T n) =
      HahnSeries.single (-n) 1 := by
  rw [LaurentPolynomial.toLaurentSeriesAtInfinity, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    LaurentPolynomial.invert_T, toLaurentSeriesAlgHom_T]

/-- `k[z, z⁻¹] → k((t))` preserves every coefficient. -/
lemma toLaurentSeriesAlgHom_coeff (f : LaurentPolynomial k) (n : ℤ) :
    (LaurentPolynomial.toLaurentSeriesAlgHom k f).coeff n = f.coeff n := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.toLaurentSeriesAlgHom,
      AddMonoidAlgebra.lift_single, Algebra.smul_def]
    erw [HahnSeries.algebraMap_apply']
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    change (a • (HahnSeries.single m (1 : k) : HahnSeries ℤ k)).coeff n = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | simp only [smul_eq_mul, mul_one, mul_zero]

/-- The loop map `k[z, z⁻¹] → k((u))`, `z ↦ u⁻¹`, is injective. -/
lemma toLaurentSeriesAtInfinity_injective :
    Function.Injective (LaurentPolynomial.toLaurentSeriesAtInfinity k) := by
  intro f g h
  apply LaurentPolynomial.invert.injective
  ext n
  have h' : ∀ p, (LaurentPolynomial.toLaurentSeriesAtInfinity k p).coeff n =
      (LaurentPolynomial.invert p).coeff n := fun p => by
    rw [LaurentPolynomial.toLaurentSeriesAtInfinity, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      toLaurentSeriesAlgHom_coeff]
  rw [← h', ← h', h]

/-- `s ↦ z⁻¹`. -/
lemma toLaurentInvAlg_X : Polynomial.toLaurentInvAlg k Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [Polynomial.toLaurentInvAlg]

/-- `G(O_x) → G(K_x)` is injective: the completed local ring embeds in its ring of fractions. -/
theorem arcGroup_toLoopGroupAtPoint_injective (A : Type*) [CommRing A] [IsLocalRing A]
    [Algebra k A] : Function.Injective (ArcGroup.toLoopGroupAtPoint k H A) :=
  pointsMap_injective k H _ fun _ _ h =>
    IsFractionRing.injective (AdicCompletion (maximalIdeal A) A) (FractionRing _) h

/-- For the trivial group (`H = k`) the loop group `G(K_x)` at any point is trivial. -/
theorem loopGroupAtPoint_trivial_subsingleton (A : Type*) [CommRing A] [IsLocalRing A]
    [Algebra k A] : Subsingleton (LoopGroup.atPoint k k A) :=
  ⟨fun _ _ => Units.ext (ofConv_injective (Subsingleton.elim _ _))⟩

variable {K : Type*} [CommRing K] [Algebra k K]

/-- In `G(O_x)\G(K_x)/G(O_x)`, multiplying on either side by `G(O_x)` does not change the class. -/
theorem localHecke_mk_arc_mul_mul_arc (O : Subalgebra k K) (a b : Points k H O)
    (g : Points k H K) :
    (Quotient.mk'' (pointsMap k H O.val a * g * pointsMap k H O.val b) :
      AffineGrassmannian.LocalHecke k H O) = Quotient.mk'' g :=
  (DoubleCoset.eq _ _ _ _).2 ⟨(pointsMap k H O.val a)⁻¹, inv_mem ⟨a, rfl⟩,
    (pointsMap k H O.val b)⁻¹, inv_mem ⟨b, rfl⟩, by group⟩

/-- With `O_x = K_x` the local Hecke double quotient is a point. -/
theorem localHecke_top_subsingleton :
    Subsingleton (AffineGrassmannian.LocalHecke k H (⊤ : Subalgebra k K)) := by
  have hmem : ∀ g : Points k H K, g ∈ (pointsMap k H (⊤ : Subalgebra k K).val).range := fun g =>
    ⟨pointsMap k H (Subalgebra.topEquiv (R := k) (A := K)).symm.toAlgHom g, by
      rw [← pointsMap_comp]; exact Units.ext rfl⟩
  refine ⟨fun x y => Quotient.inductionOn₂' x y fun g g' => ?_⟩
  exact (DoubleCoset.eq _ _ g g').2 ⟨g' * g⁻¹, hmem _, 1, one_mem _, by group⟩

/-- In `G_out\G(F_x)/G(O_x)`, `G_out` acts on the left and `G(O_x)` on the right. -/
theorem bunG_mk_out_mul_mul_arc {B : Type*} [CommRing B] [Algebra k B] (ι : B →ₐ[k] K)
    (O : Subalgebra k K) (a : Points k H B) (b : Points k H O) (g : Points k H K) :
    (Quotient.mk'' (pointsMap k H ι a * g * pointsMap k H O.val b) :
      BunG.DoubleQuotient k H ι O) = Quotient.mk'' g :=
  (DoubleCoset.eq _ _ _ _).2 ⟨(pointsMap k H ι a)⁻¹, inv_mem (MonoidHom.mem_range.mpr ⟨a, rfl⟩),
    (pointsMap k H O.val b)⁻¹, inv_mem ⟨b, rfl⟩, by group⟩

/-- If `k[X ∖ x] → F_x` is the identity of `F_x`, the double quotient is a point. -/
theorem bunG_id_subsingleton (O : Subalgebra k K) :
    Subsingleton (BunG.DoubleQuotient k H (AlgHom.id k K) O) := by
  refine ⟨fun x y => Quotient.inductionOn₂' x y fun g g' => ?_⟩
  exact (DoubleCoset.eq _ _ g g').2 ⟨g' * g⁻¹,
    MonoidHom.mem_range.mpr ⟨g' * g⁻¹, pointsMap_id k H _⟩, 1, one_mem _, by group⟩

/-- A constant loop `c ∈ G(k)` lies in `L⁻G` only if `c = 1` (normalisation `f(∞) = 1`). -/
theorem negativeLoopGroup_const (c : Points k H k)
    (hc : pointsMap k H (Algebra.ofId k (LaurentPolynomial k)) c ∈
      AffineGrassmannian.negativeLoopGroup k H) : c = 1 := by
  obtain ⟨γ, hγ, hγc⟩ := hc
  have hinj : Function.Injective (Polynomial.toLaurentInvAlg k) := fun x y h =>
    Polynomial.toLaurent_injective ((LaurentPolynomial.invert (R := k)).injective
      (show LaurentPolynomial.invert (Polynomial.toLaurent x) =
        LaurentPolynomial.invert (Polynomial.toLaurent y) from h))
  have hconst : Algebra.ofId k (LaurentPolynomial k) =
      (Polynomial.toLaurentInvAlg k).comp (Algebra.ofId k (Polynomial k)) := Subsingleton.elim _ _
  rw [hconst, pointsMap_comp] at hγc
  replace hγ : pointsMap k H (Polynomial.aeval (0 : k)) γ = 1 := hγ
  rw [pointsMap_injective k H _ hinj hγc, ← pointsMap_comp,
    show (Polynomial.aeval (0 : k)).comp (Algebra.ofId k (Polynomial k)) = AlgHom.id k k from
      Subsingleton.elim _ _, pointsMap_id] at hγ
  exact hγ

/-- In `G(K_∞)`, `L⁻G` lies in the first congruence subgroup of `G(O_∞) = G(k[[u]])`. -/
theorem negativeLoopGroup_map_le_congruence :
    (AffineGrassmannian.negativeLoopGroup k H).map
        (pointsMap k H (LaurentPolynomial.toLaurentSeriesAtInfinity k)) ≤
      (parahoricSubgroup k H ⊥).map (ArcGroup.toLoopGroup k H k) := by
  rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  have e1 : (LaurentPolynomial.toLaurentSeriesAtInfinity k).comp (Polynomial.toLaurentInvAlg k) =
      (LaurentSeries.ofPowerSeriesAlgHom k k).comp (Polynomial.coeToPowerSeries.algHom k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toLaurentInvAlg_X, toLaurentSeriesAtInfinity_T,
      neg_neg, Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X, PowerSeries.map_X]
    exact (HahnSeries.ofPowerSeries_X).symm
  refine ⟨pointsMap k H (Polynomial.coeToPowerSeries.algHom k) γ, ?_, ?_⟩
  · show ArcGroup.reduction k H _ ∈ (⊥ : Subgroup (Points k H k))
    rw [Subgroup.mem_bot]
    replace hγ : pointsMap k H (Polynomial.aeval (0 : k)) γ = 1 := hγ
    rw [ArcGroup.reduction, ← pointsMap_comp]
    convert hγ using 3
    apply Polynomial.algHom_ext
    show PowerSeries.constantCoeff
      (Polynomial.coeToPowerSeries.algHom k (Polynomial.X : Polynomial k)) = _
    simp
  · rw [ArcGroup.toLoopGroup, ← pointsMap_comp, ← e1, pointsMap_comp]

/-- A polynomial in `z⁻¹` that is also a polynomial in `z` is constant. -/
lemma eq_C_of_toLaurentInvAlg_eq (p q : Polynomial k)
    (h : Polynomial.toLaurentInvAlg k p = Polynomial.toLaurentAlg q) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (fun f : LaurentPolynomial k => f.coeff (-((n + 1 : ℕ) : ℤ))) h
    simp only [Polynomial.toLaurentInvAlg, AlgHom.coe_comp, Function.comp_apply,
      Polynomial.toLaurentAlg_apply, AlgEquiv.coe_toAlgHom, LaurentPolynomial.invert_apply,
      neg_neg, LaurentPolynomial.coeff_toLaurent] at this
    have h1 : (Finsupp.mapDomain (⇑Nat.castEmbedding) p.toFinsupp.coeff) ((n + 1 : ℕ) : ℤ) =
        p.toFinsupp.coeff (n + 1) :=
      Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _
    have h2 : (Finsupp.mapDomain (⇑Nat.castEmbedding) q.toFinsupp.coeff)
        (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨m, hm⟩
      simp only [Nat.castEmbedding_apply] at hm
      omega
    rw [h1, h2] at this
    rw [Polynomial.coeff_C, if_neg (by omega)]
    exact this

/-- `L⁻G ∩ L⁺G = {1}` in `LG = G(k[z, z⁻¹])`. -/
theorem negativeLoopGroup_inf_positive :
    AffineGrassmannian.negativeLoopGroup k H ⊓
      (pointsMap k H (Polynomial.toLaurentAlg (R := k))).range = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨γ, hγ, rfl⟩, p, hp⟩
  replace hγ : pointsMap k H (Polynomial.aeval (0 : k)) γ = 1 := hγ
  rw [Subgroup.mem_bot]
  refine Units.ext (ofConv_injective (AlgHom.ext fun x => ?_))
  have e1 := congrArg (fun u : (WithConv (H →ₐ[k] LaurentPolynomial k))ˣ =>
    (Units.val u).ofConv x) hp
  have e0 := congrArg (fun u : (WithConv (H →ₐ[k] k))ˣ => (Units.val u).ofConv x) hγ
  unfold pointsMap at e1 e0 ⊢
  simp only [Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.coe_comp,
    Function.comp_apply, Units.val_one] at e1 e0 ⊢
  rw [eq_C_of_toLaurentInvAlg_eq k _ _ e1.symm]
  rw [← Polynomial.coeff_zero_eq_aeval_zero] at e0
  rw [e0]
  simp [Polynomial.toLaurentInvAlg, AlgHom.convOne_apply]

/-- For the trivial group `G = Spec k`, `Gr = LG/L⁺G` is a point. -/
theorem polynomialLoopQuotient_trivial_subsingleton :
    Subsingleton (AffineGrassmannian.PolynomialLoopQuotient k k) :=
  have := points_trivial_subsingleton k (LaurentPolynomial k)
  QuotientGroup.mk_surjective.subsingleton

/-- For the trivial group `G = Spec k`, there is a single `L⁻G`-orbit on `Gr`. -/
theorem negativeOrbits_trivial_subsingleton :
    Subsingleton (AffineGrassmannian.NegativeOrbits k k) :=
  have := polynomialLoopQuotient_trivial_subsingleton k
  Quotient.mk''_surjective.subsingleton

/-- The coset of `g` in `Gr = LG/L⁺G` is the base point iff `g ∈ L⁺G = G(k[z])`. -/
theorem polynomialLoopQuotient_mk_eq_mk_one_iff (g : Points k H (LaurentPolynomial k)) :
    (QuotientGroup.mk g : AffineGrassmannian.PolynomialLoopQuotient k H) = QuotientGroup.mk 1 ↔
      ∃ p : Points k H (Polynomial k), pointsMap k H (Polynomial.toLaurentAlg (R := k)) p = g := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]
  exact MonoidHom.mem_range

/-- The big cell: the `L⁻G`-orbit of the base point of `Gr` is `L⁻G · L⁺G`, i.e. `x` lies in it
iff `x = γ L⁺G` for some `γ ∈ L⁻G`. -/
theorem negativeOrbits_mk_eq_base_iff (x : AffineGrassmannian.PolynomialLoopQuotient k H) :
    (Quotient.mk'' x : AffineGrassmannian.NegativeOrbits k H) =
        Quotient.mk'' (QuotientGroup.mk 1) ↔
      ∃ γ ∈ AffineGrassmannian.negativeLoopGroup k H, x = QuotientGroup.mk γ := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ, γ.2, congrArg QuotientGroup.mk (mul_one _)⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨γ, hγ⟩, congrArg QuotientGroup.mk (mul_one _)⟩

/-- The big cell is a free `L⁻G`-orbit: `γ ↦ γ L⁺G` is injective on `L⁻G`. -/
theorem negativeLoopGroup_mk_injOn :
    Set.InjOn (fun γ => (QuotientGroup.mk γ : AffineGrassmannian.PolynomialLoopQuotient k H))
      (AffineGrassmannian.negativeLoopGroup k H) := by
  intro γ hγ γ' hγ' h
  have hm : γ⁻¹ * γ' ∈ AffineGrassmannian.negativeLoopGroup k H ⊓
      (pointsMap k H (Polynomial.toLaurentAlg (R := k))).range :=
    Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hγ) hγ', QuotientGroup.eq.1 h⟩
  rw [negativeLoopGroup_inf_positive, Subgroup.mem_bot, inv_mul_eq_one] at hm
  exact hm

/-- For the trivial group `G = Spec k`, `M = G(K_∞)/G(O_out)` is a point. -/
theorem genusZeroM_trivial_subsingleton : Subsingleton (AffineGrassmannian.GenusZeroM k k) :=
  have := points_trivial_subsingleton k (LaurentSeries k)
  QuotientGroup.mk_surjective.subsingleton

/-- The class of `g` in `M = G(K_∞)/G(O_out)` is the base point iff `g ∈ G(O_out)`, the image of
`G(k[z])` under `k[z] → k((u))`, `z ↦ u⁻¹`. -/
theorem genusZeroM_mk_eq_mk_one_iff (g : LoopGroup k H k) :
    (QuotientGroup.mk g : AffineGrassmannian.GenusZeroM k H) = QuotientGroup.mk 1 ↔
      ∃ p : Points k H (Polynomial k), pointsMap k H ((LaurentPolynomial.toLaurentSeriesAtInfinity
        k).comp (Polynomial.toLaurentAlg (R := k))) p = g := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, pointsMap_comp k H _ _ p⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨p, rfl⟩, (pointsMap_comp k H _ _ p).symm⟩

/-- The genus-zero imbedding sends each `L⁻G`-translate of the base point of `Gr` into the
`G(O_∞)`-orbit of the base point of `M`. -/
theorem genusZeroEmbedding_negative (γ : Points k H (LaurentPolynomial k))
    (hγ : γ ∈ AffineGrassmannian.negativeLoopGroup k H) :
    ∃ a : ArcGroup k H k, AffineGrassmannian.genusZeroEmbedding k H (QuotientGroup.mk γ) =
      QuotientGroup.mk (ArcGroup.toLoopGroup k H k a) := by
  obtain ⟨a, -, ha⟩ := negativeLoopGroup_map_le_congruence k H (Subgroup.mem_map_of_mem _ hγ)
  exact ⟨a, by rw [ha]; rfl⟩

/-- The genus-zero imbedding `Gr → M` is injective. -/
theorem genusZeroEmbedding_injective :
    Function.Injective (AffineGrassmannian.genusZeroEmbedding k H) := by
  have hφ := pointsMap_injective k H _ (toLaurentSeriesAtInfinity_injective k)
  intro x y h
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H g' => ?_
  obtain ⟨l, hl, he⟩ := Subgroup.mem_map.1 (QuotientGroup.eq.1 h)
  rw [← map_inv, ← map_mul] at he
  exact QuotientGroup.eq.2 (hφ he ▸ hl)

/-- The fibre of `Gr → M` over the base point of `M` is the base point of `Gr`. -/
theorem genusZeroEmbedding_eq_mk_one_iff (x : AffineGrassmannian.PolynomialLoopQuotient k H) :
    AffineGrassmannian.genusZeroEmbedding k H x = QuotientGroup.mk 1 ↔
      x = QuotientGroup.mk 1 := by
  have h1 : AffineGrassmannian.genusZeroEmbedding k H (QuotientGroup.mk 1) = QuotientGroup.mk 1 :=
    congrArg QuotientGroup.mk (map_one _)
  rw [← h1]
  exact (genusZeroEmbedding_injective k H).eq_iff

/-- The cone `G·(k e)` contains the vertex `0`. -/
theorem zero_mem_lineOrbitCone {F G V : Type*} [CommSemiring F] [Monoid G] [AddCommMonoid V]
    [Module F V] (ρ : Representation F G V) (e : V) : (0 : V) ∈ ρ.lineOrbitCone e :=
  ⟨1, 0, by rw [zero_smul, map_zero]⟩

/-- The set `G·(k e)` is a cone: stable under scalars. -/
theorem smul_mem_lineOrbitCone {F G V : Type*} [CommSemiring F] [Monoid G] [AddCommMonoid V]
    [Module F V] (ρ : Representation F G V) (e v : V) (c : F) (hv : v ∈ ρ.lineOrbitCone e) :
    c • v ∈ ρ.lineOrbitCone e := by
  obtain ⟨g, c', rfl⟩ := hv
  exact ⟨g, c * c', by rw [← LinearMap.map_smul, smul_smul]⟩

/-- For a cone `C`, the chart point `[v : 1]` lies in `C̄` iff `v ∈ C`. -/
theorem mk_one_mem_coneClosure_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (C : Set V) (hC : ∀ (c : F) (v : V), v ∈ C → c • v ∈ C) (v : V) (h : (v, (1 : F)) ≠ 0) :
    Projectivization.mk F (v, (1 : F)) h ∈ Projectivization.coneClosure C ↔ v ∈ C := by
  constructor
  · rintro ⟨w, hw, a, ha, he⟩
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ h ha).1 he
    have h1 : (u : F) • w = v := congrArg Prod.fst hu
    exact h1 ▸ hC _ w hw
  · exact fun hv => ⟨v, hv, 1, h, rfl⟩

/-- A nonzero `e ∈ C` gives the point `[e : 0]` at infinity of `C̄`. -/
theorem mk_zero_mem_coneClosure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (C : Set V) (e : V) (he : e ∈ C) (h : (e, (0 : F)) ≠ 0) :
    Projectivization.mk F (e, (0 : F)) h ∈ Projectivization.coneClosure C :=
  ⟨e, he, 0, h, rfl⟩

/-- The shear action of `V^*` on `ℙ(V ⊕ k)`: `φ` sends `[v : a]` to `[v : a + φ v]`. -/
theorem dualShear_mk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Module.Dual F V) (v : V) (a : F) (h : (v, a) ≠ 0) (h' : (v, a + φ v) ≠ 0) :
    Projectivization.dualShear φ (Projectivization.mk F (v, a) h) =
      Projectivization.mk F (v, a + φ v) h' :=
  rfl

/-- `V^*` fixes the vertex `0 = [0 : 1]` of the chart `V ⊆ V̄`. -/
theorem dualShear_mk_zero_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Module.Dual F V) (h : ((0 : V), (1 : F)) ≠ 0) :
    Projectivization.dualShear φ (Projectivization.mk F ((0 : V), (1 : F)) h) =
      Projectivization.mk F ((0 : V), (1 : F)) h := by
  rw [dualShear_mk φ 0 1 h (by rwa [map_zero, add_zero])]
  congr 1
  rw [map_zero, add_zero]

/-- The closure `C̄` is `V^*`-invariant. -/
theorem dualShear_mem_coneClosure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (C : Set V) (φ : Module.Dual F V) {p : ℙ F (V × F)}
    (hp : p ∈ Projectivization.coneClosure C) :
    Projectivization.dualShear φ p ∈ Projectivization.coneClosure C := by
  obtain ⟨v, hv, a, h, rfl⟩ := hp
  refine ⟨v, hv, a + φ v, fun h0 => h ?_, rfl⟩
  have hv0 : v = 0 := congrArg Prod.fst h0
  have ha : a + φ v = 0 := congrArg Prod.snd h0
  rw [hv0, map_zero, add_zero] at ha
  rw [hv0, ha]
  rfl

/-- Degenerate case: for the trivial representation, the cone `G·(k e)` is the line `k e`. -/
theorem lineOrbitCone_one {F G V : Type*} [CommSemiring F] [Monoid G] [AddCommMonoid V]
    [Module F V] (e : V) :
    (1 : Representation F G V).lineOrbitCone e = Set.range (fun c : F => c • e) := by
  ext v
  constructor
  · rintro ⟨g, c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨1, c, rfl⟩

/-- Degenerate case: the closure of the empty cone is empty. -/
theorem coneClosure_empty {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    Projectivization.coneClosure (F := F) (∅ : Set V) = ∅ :=
  Set.eq_empty_of_subset_empty fun _ ⟨_, hv, _⟩ => hv

/-- Degenerate case: `φ = 0` acts on `ℙ(V ⊕ k)` as the identity. -/
theorem dualShear_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    Projectivization.dualShear (0 : Module.Dual F V) = id := by
  funext p
  induction p using Projectivization.ind with
  | h x hx =>
    rw [dualShear_mk 0 x.1 x.2 hx (by rwa [LinearMap.zero_apply, add_zero])]
    congr 1
    rw [LinearMap.zero_apply, add_zero]

variable {k H} {Conn : Type*} [MulAction (LoopGroup k H k) Conn]

/-- A regular form `r` gauge-transformed by `g` is recorded at the point `g G(O)` of `Gr`. -/
theorem smul_mem_monodromyFreeOpers (Op Reg : Set Conn) (g : LoopGroup k H k) (r : Conn)
    (hr : r ∈ Reg) (hop : g • r ∈ Op) :
    (g • r, (QuotientGroup.mk g : AffineGrassmannian k H k)) ∈
      AffineGrassmannian.monodromyFreeOpers Op Reg :=
  ⟨hop, g, rfl, by rwa [inv_smul_smul]⟩

/-- With no opers there are no monodromy-free opers. -/
theorem monodromyFreeOpers_empty (Reg : Set Conn) :
    AffineGrassmannian.monodromyFreeOpers (k := k) (H := H) (∅ : Set Conn) Reg = ∅ :=
  Set.eq_empty_of_subset_empty fun _ hp => hp.1

/-- If `G(O)` preserves the regular forms, membership does not depend on the representative. -/
theorem mem_monodromyFreeOpers_iff (Op Reg : Set Conn)
    (hReg : ∀ a : ArcGroup k H k, ∀ r ∈ Reg, ArcGroup.toLoopGroup k H k a • r ∈ Reg)
    (α : Conn) (g : LoopGroup k H k) :
    (α, (QuotientGroup.mk g : AffineGrassmannian k H k)) ∈
      AffineGrassmannian.monodromyFreeOpers Op Reg ↔ α ∈ Op ∧ g⁻¹ • α ∈ Reg := by
  constructor
  · rintro ⟨hα, g', hg', hr⟩
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 hg'
    have e : ArcGroup.toLoopGroup k H k a⁻¹ * g'⁻¹ = g⁻¹ := by rw [map_inv, ha]; group
    exact ⟨hα, by rw [← e, ← smul_smul]; exact hReg _ _ hr⟩
  · rintro ⟨hα, hr⟩
    exact ⟨hα, g, rfl, hr⟩

end AlgebraicGeometry.GenusZeroSanity
