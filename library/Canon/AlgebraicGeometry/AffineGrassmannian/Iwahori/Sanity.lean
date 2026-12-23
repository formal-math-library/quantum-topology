import Canon.AlgebraicGeometry.AffineGrassmannian.Iwahori
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry

namespace AffineGrassmannianIwahoriSanity

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- `T(R) → G(R)` for `T = G` is the identity. -/
theorem comap_id_apply (R : Type*) [CommRing R] [Algebra k R] (x : Points k H R) :
    Points.comap k (BialgHom.id k H) R x = x :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

/-- For `T = G` the image of `T(B⁺) → G(B)` is the image of `G(B⁺) → G(B)`. -/
theorem mem_range_comp_comap_id {Bp B : Type*} [CommRing Bp] [Algebra k Bp] [CommRing B]
    [Algebra k B] (ι : Bp →ₐ[k] B) (x : Points k H B) :
    x ∈ ((pointsMap k H ι).comp (Points.comap k (BialgHom.id k H) Bp)).range ↔
      x ∈ (pointsMap k H ι).range :=
  ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy, MonoidHom.comp_apply, comap_id_apply]⟩,
    fun ⟨y, hy⟩ => ⟨y, by rw [MonoidHom.comp_apply, comap_id_apply, hy]⟩⟩

/-- Degenerate (`T = G`): `N(T)(B) = G(B)`, every element of `G(B)` normalises `T(B) = G(B)`.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem mem_torusNormalizer_id (B : Type*) [CommRing B] [Algebra k B] (g : Points k H B) :
    g ∈ torusNormalizer k H (BialgHom.id k H) B :=
  Subgroup.mem_set_normalizer_iff.mpr fun _ =>
    ⟨fun _ => MonoidHom.mem_range.mpr ⟨_, comap_id_apply k H B _⟩,
      fun _ => MonoidHom.mem_range.mpr ⟨_, comap_id_apply k H B _⟩⟩

/-- For `B = G` the Iwahori subgroup, inside `G(k((t)))`, is `G(k[[t]])`. -/
theorem iwahori_id_map :
    (iwahoriSubgroup k H (BialgHom.id k H) k).map (ArcGroup.toLoopGroup k H k) =
      (ArcGroup.toLoopGroup k H k).range := by
  rw [MonoidHom.range_eq_map]
  congr 1
  exact eq_top_iff.mpr fun g _ => ⟨ArcGroup.evalZero k H k g, rfl⟩

/-- Characterisation (`T = G`): two lifts of the same element of `W̃` differ by
`T(k[[t]]) = G(k[[t]])`, not merely by `T(k((t)))`.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem lift_rel {n m : torusNormalizer k H (BialgHom.id k H) (LaurentSeries k)}
    (h : (QuotientGroup.mk n : ExtendedAffineWeylGroup k H (BialgHom.id k H)
      (LaurentSeries.ofPowerSeriesAlgHom k k)) = QuotientGroup.mk m) :
    (n : LoopGroup k H k)⁻¹ * m ∈ (ArcGroup.toLoopGroup k H k).range := by
  have h1 := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mem_range_comp_comap_id] at h1
  exact h1

/-- The point `t ∈ 𝔾_m(k((t)))`, `T ↦ t` (`t^λ` for the identity cocharacter). -/
def tGm : LoopGroup k (LaurentPolynomial k) k :=
  AffineGrassmannian.tPow k (LaurentPolynomial k) (BialgHom.id k _)

/-- `t ∉ 𝔾_m(k[[t]])` (its value at `T⁻¹` is `t⁻¹`, not a power series). -/
theorem tGm_not_mem_range [Nontrivial k] :
    tGm k ∉ (ArcGroup.toLoopGroup k (LaurentPolynomial k) k).range := by
  rintro ⟨g, hg⟩
  have h := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    ((u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv
      (LaurentPolynomial.T (-1))).coeff (-1)) hg
  change (HahnSeries.ofPowerSeries ℤ k
      ((g : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv
        (LaurentPolynomial.T (-1)))).coeff (-1) =
    (LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T (-1))).coeff (-1) at h
  rw [PowerSeries.coeff_coe, if_pos (by norm_num), LaurentPolynomial.toLaurentSeriesAlgHom,
    LaurentPolynomial.T, AddMonoidAlgebra.lift_single] at h
  simp only [Int.reduceNeg, ofAdd_neg, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_inv, toAdd_ofAdd,
    Algebra.smul_def, map_one, one_mul, HahnSeries.coeff_single_same, zero_ne_one] at h

/-- `t` as an element of `N(T)(k((t)))` for `T = 𝔾_m`. -/
def tN : torusNormalizer k (LaurentPolynomial k) (BialgHom.id k _) (LaurentSeries k) :=
  ⟨tGm k, mem_torusNormalizer_id k _ _ _⟩

/-- Test (`X_*(T) ↪ W̃`): for `G = T = 𝔾_m` over a nonzero ring, the class of `t` in
`W̃ = N(T)(k((t)))/T(k[[t]])` is not the identity class.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem extendedAffineWeylGroup_tGm_ne [Nontrivial k] :
    (QuotientGroup.mk (tN k) : ExtendedAffineWeylGroup k (LaurentPolynomial k) (BialgHom.id k _)
      (LaurentSeries.ofPowerSeriesAlgHom k k)) ≠ QuotientGroup.mk 1 := by
  intro h
  have h1 := lift_rel k _ h
  rw [OneMemClass.coe_one, mul_one, inv_mem_iff] at h1
  exact tGm_not_mem_range k h1

/-- The value `g(T)` of a point `g ∈ 𝔾_m(R)`. -/
def gmEv {R : Type*} [CommRing R] [Algebra k R] (g : Points k (LaurentPolynomial k) R) : R :=
  (g : WithConv (LaurentPolynomial k →ₐ[k] R)).ofConv (LaurentPolynomial.T 1)

/-- `(fg)(T) = f(T) g(T)`. -/
theorem gmEv_mul {R : Type*} [CommRing R] [Algebra k R] (f g : Points k (LaurentPolynomial k) R) :
    gmEv k (f * g) = gmEv k f * gmEv k g := by
  simp only [gmEv, Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

/-- `1(T) = 1`. -/
theorem gmEv_one {R : Type*} [CommRing R] [Algebra k R] :
    gmEv k (1 : Points k (LaurentPolynomial k) R) = 1 := by
  simp only [gmEv, Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

/-- `g(T)` is a unit. -/
theorem gmEv_isUnit {R : Type*} [CommRing R] [Algebra k R]
    (g : Points k (LaurentPolynomial k) R) : IsUnit (gmEv k g) :=
  IsUnit.of_mul_eq_one (gmEv k g⁻¹) (by rw [← gmEv_mul, mul_inv_cancel, gmEv_one])

/-- A point of `𝔾_m` is determined by its value at `T`. -/
theorem gmEv_injective {R : Type*} [CommRing R] [Algebra k R] :
    Function.Injective (gmEv k (R := R)) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective
    ((AddMonoidAlgebra.lift k R ℤ).symm.injective (MonoidHom.ext_mint h)))

/-- `𝔾_m(R)` is commutative. -/
theorem gm_mul_comm {R : Type*} [CommRing R] [Algebra k R]
    (f g : Points k (LaurentPolynomial k) R) : f * g = g * f :=
  gmEv_injective k (by rw [gmEv_mul, gmEv_mul, mul_comm])

/-- For `G = B = 𝔾_m`, every loop normalises the Iwahori subgroup. -/
theorem gm_mem_normalizer (g : LoopGroup k (LaurentPolynomial k) k) :
    g ∈ Subgroup.normalizer ((iwahoriSubgroup k (LaurentPolynomial k) (BialgHom.id k _) k).map
      (ArcGroup.toLoopGroup k _ k) : Set (LoopGroup k (LaurentPolynomial k) k)) :=
  Subgroup.mem_normalizer_iff.mpr fun h => by rw [gm_mul_comm k g h, mul_inv_cancel_right]

/-- `t(T) = t`. -/
theorem gmEv_tGm : gmEv k (tGm k) = HahnSeries.single 1 1 := by
  change LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
    Algebra.smul_def, map_one, one_mul]
  rfl

/-- `tⁿ(T) = tⁿ` in `k((t))`. -/
theorem gmEv_tGm_zpow {K : Type*} [Field K] (n : ℤ) :
    gmEv K (tGm K ^ n) = HahnSeries.single n 1 := by
  have hinv : gmEv K (tGm K)⁻¹ = HahnSeries.single (-1) 1 := by
    have h := gmEv_mul K (tGm K) (tGm K)⁻¹
    rw [mul_inv_cancel, gmEv_one, gmEv_tGm] at h
    refine mul_left_cancel₀ (HahnSeries.single_ne_zero (one_ne_zero (α := K)) (a := (1 : ℤ))) ?_
    rw [← h, HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, gmEv_one, HahnSeries.single_zero_one]
  | succ i ih =>
    rw [zpow_add_one, gmEv_mul, ih, gmEv_tGm, HahnSeries.single_mul_single, mul_one]
  | pred i ih =>
    rw [zpow_sub_one, gmEv_mul, ih, hinv, HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

/-- The value at `T` of an arc, in `k((t))`, is the power series it takes. -/
theorem gmEv_toLoopGroup (a : ArcGroup k (LaurentPolynomial k) k) :
    gmEv k (ArcGroup.toLoopGroup k _ k a) = HahnSeries.ofPowerSeries ℤ k (gmEv k a) :=
  rfl

/-- The arc of `𝔾_m(k[[t]])` taking the value `u` at `T`, for a unit `u` of `k[[t]]`. -/
def gmArc (u : (PowerSeries k)ˣ) : ArcGroup k (LaurentPolynomial k) k :=
  Points.ofAlgHom k _ (AddMonoidAlgebra.lift k (PowerSeries k) ℤ
    ((Units.coeHom _).comp (zpowersHom _ u)))

theorem gmEv_gmArc (u : (PowerSeries k)ˣ) : gmEv k (gmArc k u) = u := by
  change AddMonoidAlgebra.lift k (PowerSeries k) ℤ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]

section Torus

variable (K : Type*) [Field K]

/-- Test (Fargues–Scholze p. 209, `T(B)/T(B⁺) = X_*(T)`, torus instance): for `G = T = 𝔾_m`
over a field `K`, `n ↦ [tⁿ]` is a bijection `ℤ → W̃ = 𝔾_m(K((t)))/𝔾_m(K[[t]])`.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem test_W_Gm_bijective :
    Function.Bijective (fun n : ℤ =>
      (QuotientGroup.mk (⟨tGm K ^ n, mem_torusNormalizer_id K _ _ _⟩ :
          torusNormalizer K (LaurentPolynomial K) (BialgHom.id K _) (LaurentSeries K)) :
        ExtendedAffineWeylGroup K (LaurentPolynomial K) (BialgHom.id K _)
          (LaurentSeries.ofPowerSeriesAlgHom K K))) := by
  constructor
  · intro m n h
    obtain ⟨a, ha⟩ := lift_rel K _ h
    have hv := congrArg (gmEv K) ha
    change gmEv K (ArcGroup.toLoopGroup K _ K a) = gmEv K ((tGm K ^ m)⁻¹ * tGm K ^ n) at hv
    rw [← zpow_neg, ← zpow_add, gmEv_tGm_zpow, gmEv_toLoopGroup] at hv
    by_contra hmn
    have h0 := congrArg (fun x : LaurentSeries K => x.coeff 0) hv
    have hu := gmEv_isUnit K a
    change (HahnSeries.ofPowerSeries ℤ K (gmEv K a)).coeff ((0 : ℕ) : ℤ) = _ at h0
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_single_of_ne (by omega)] at h0
    exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero
      (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    set x := gmEv K (g : LoopGroup K (LaurentPolynomial K) K)
    have hx : x ≠ 0 := (gmEv_isUnit K _).ne_zero
    have hc : IsUnit x.powerSeriesPart := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
      rw [← HahnSeries.leadingCoeff_eq]
      exact (HahnSeries.leadingCoeff_ne_zero.mpr hx).isUnit
    refine ⟨x.order, QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr
      ((mem_range_comp_comap_id K _ _ _).mpr ⟨gmArc K hc.unit, gmEv_injective K ?_⟩))⟩
    change gmEv K (ArcGroup.toLoopGroup K _ K _) =
      gmEv K ((tGm K ^ x.order)⁻¹ * (g : LoopGroup K (LaurentPolynomial K) K))
    rw [gmEv_toLoopGroup, gmEv_gmArc, IsUnit.unit_spec, gmEv_mul, ← zpow_neg, gmEv_tGm_zpow,
      LaurentSeries.ofPowerSeries_powerSeriesPart]

end Torus

/-- Degenerate (`B⁺ = B`): `W̃ = N(T)(B)/T(B)` is the finite Weyl group, a point for `T = G`.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem extendedAffineWeylGroup_id_subsingleton (B : Type*) [CommRing B] [Algebra k B] :
    Subsingleton (ExtendedAffineWeylGroup k H (BialgHom.id k H) (AlgHom.id k B)) := by
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with | H n =>
  induction y using QuotientGroup.induction_on with | H m =>
  refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr
    ((mem_range_comp_comap_id k H _ _).mpr ⟨((n⁻¹ * m : torusNormalizer k H _ B) : Points k H B),
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))⟩))

/-- Degenerate: the parahoric of the empty set of reflections is the Iwahori subgroup.
Catalogue: nt-con-parahoric-subgroup. -/
theorem standardParahoricSubgroup_empty {HT HB : Type*} [CommRing HT] [HopfAlgebra k HT]
    [CommRing HB] [HopfAlgebra k HB] (qT : H →ₐc[k] HT) (qB : H →ₐc[k] HB) :
    standardParahoricSubgroup k H qT qB ∅ =
      (iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) := by
  unfold standardParahoricSubgroup
  refine le_antisymm (sup_le le_rfl ((Subgroup.closure_le _).mpr ?_)) le_sup_left
  rintro _ ⟨_, _, h⟩
  exact absurd h (Set.notMem_empty _)

/-- Characterisation (`T ⊆ B`): `P_{1} = I`, the lifts of the identity lie in `I`.
Catalogue: nt-con-parahoric-subgroup. -/
theorem standardParahoricSubgroup_id_one :
    standardParahoricSubgroup k H (BialgHom.id k H) (BialgHom.id k H) {QuotientGroup.mk 1} =
      (iwahoriSubgroup k H (BialgHom.id k H) k).map (ArcGroup.toLoopGroup k H k) := by
  unfold standardParahoricSubgroup
  refine le_antisymm (sup_le le_rfl ((Subgroup.closure_le _).mpr ?_)) le_sup_left
  rintro _ ⟨n, rfl, hn⟩
  have h := lift_rel k H (Set.mem_singleton_iff.mp hn)
  rw [OneMemClass.coe_one, mul_one, inv_mem_iff] at h
  rw [SetLike.mem_coe, iwahori_id_map]
  exact h

/-- Mechanics (not a parahoric: a torus has no affine simple reflection, so `[t]` is not one):
for `G = T = B = 𝔾_m` and `J = {[t]}`, `t ∈ P_J` and `P_J ≠ I = 𝔾_m(k[[t]])`.
Catalogue: nt-con-parahoric-subgroup. -/
theorem standardParahoricSubgroup_tGm [Nontrivial k] :
    tGm k ∈ standardParahoricSubgroup k _ (BialgHom.id k _) (BialgHom.id k _)
        {QuotientGroup.mk (tN k)} ∧
      standardParahoricSubgroup k _ (BialgHom.id k _) (BialgHom.id k _) {QuotientGroup.mk (tN k)} ≠
        (iwahoriSubgroup k (LaurentPolynomial k) (BialgHom.id k _) k).map
          (ArcGroup.toLoopGroup k _ k) := by
  have ht : tGm k ∈ standardParahoricSubgroup k _ (BialgHom.id k _) (BialgHom.id k _)
      {QuotientGroup.mk (tN k)} :=
    Subgroup.mem_sup_right (Subgroup.subset_closure ⟨tN k, rfl, rfl⟩)
  refine ⟨ht, fun h => tGm_not_mem_range k ?_⟩
  rw [← iwahori_id_map, ← h]
  exact ht

/-- Degenerate (`T = B = G`): the cell of the identity is the base point alone.
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem affineSchubertCell_id_one :
    affineSchubertCell k H (BialgHom.id k H) (BialgHom.id k H) (QuotientGroup.mk 1) =
      {QuotientGroup.mk 1} := by
  ext x
  simp only [affineSchubertCell, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, i, -, rfl⟩
    have h := lift_rel k H hn
    rw [OneMemClass.coe_one, mul_one, inv_mem_iff] at h
    refine QuotientGroup.eq.mpr ?_
    rw [iwahori_id_map, mul_one]
    exact inv_mem (mul_mem (MonoidHom.mem_range.mpr ⟨i, rfl⟩) h)
  · rintro rfl
    exact ⟨1, rfl, 1, one_mem _, by rw [map_one, one_mul, OneMemClass.coe_one]⟩

/-- Test (`G = T = B = 𝔾_m`): `t x₀` lies in the cell of `[t]`, and the base point does not.
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem affineSchubertCell_tGm [Nontrivial k] :
    (QuotientGroup.mk (tGm k) : AffineFlag k (LaurentPolynomial k) (BialgHom.id k _) k) ∈
        affineSchubertCell k _ (BialgHom.id k _) (BialgHom.id k _) (QuotientGroup.mk (tN k)) ∧
      (QuotientGroup.mk 1 : AffineFlag k (LaurentPolynomial k) (BialgHom.id k _) k) ∉
        affineSchubertCell k _ (BialgHom.id k _) (BialgHom.id k _) (QuotientGroup.mk (tN k)) := by
  simp only [affineSchubertCell, Set.mem_ofPred_eq]
  refine ⟨⟨tN k, rfl, 1, one_mem _, by rw [map_one, one_mul]; rfl⟩, ?_⟩
  rintro ⟨n, hn, i, -, hx⟩
  have h1 := lift_rel k _ hn
  have h2 := QuotientGroup.eq.mp hx
  rw [iwahori_id_map, inv_one, one_mul] at h2
  have hn' : (n : LoopGroup k (LaurentPolynomial k) k) ∈
      (ArcGroup.toLoopGroup k (LaurentPolynomial k) k).range := by
    have := mul_mem (inv_mem (MonoidHom.mem_range.mpr ⟨i, rfl⟩)) h2
    rwa [inv_mul_cancel_left] at this
  have := mul_mem hn' h1
  rw [mul_inv_cancel_left] at this
  exact tGm_not_mem_range k this

section Variety

variable {HT HB : Type*} [CommRing HT] [HopfAlgebra k HT] [CommRing HB] [HopfAlgebra k HB]
  (qT : H →ₐc[k] HT) (qB : H →ₐc[k] HB)
  (S : Set (ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k)))

/-- Characterisation (`Ω` has length zero): if `w` has a lift normalising `I`, then `w` is the
only element below `w` in the Bruhat order, for every set `S` of affine simple reflections.
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem affineBruhatLE_iff_of_normalizer
    {w w' : ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k)}
    (n : torusNormalizer k H qT (LaurentSeries k))
    (hn : (n : LoopGroup k H k) ∈ Subgroup.normalizer
      ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)))
    (hw : (QuotientGroup.mk n : ExtendedAffineWeylGroup k H qT
      (LaurentSeries.ofPowerSeriesAlgHom k k)) = w) :
    AffineBruhatLE k H qT qB S w' w ↔ w' = w := by
  constructor
  · rintro ⟨L, ω, -, -, hLw, hmin, L'', hsub, rfl⟩
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp
      (hmin [] n (fun _ h => nomatch h) hn (by rw [List.prod_nil, one_mul, hw])))
    subst hL
    rw [List.sublist_nil.mp hsub]
    exact hLw
  · rintro rfl
    refine ⟨[], n, (fun _ h => nomatch h), hn, ?_, fun _ _ _ _ _ => Nat.zero_le _, [],
      List.Sublist.refl _, ?_⟩ <;>
    rw [List.prod_nil, one_mul, hw]

/-- Degenerate (`S = ∅`, no affine simple reflections, as for a torus): `Fl_{≤w} = Fl_w` for
`w` with a lift normalising `I` (for every other `w`, `w` has no word and `Fl_{≤w} = ∅`).
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem affineSchubertVariety_empty
    (w : ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k))
    (hw : ∃ n : torusNormalizer k H qT (LaurentSeries k), (n : LoopGroup k H k) ∈
      Subgroup.normalizer ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) :
        Set (LoopGroup k H k)) ∧
      (QuotientGroup.mk n : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) = w) :
    affineSchubertVariety k H qT qB ∅ w = affineSchubertCell k H qT qB w := by
  obtain ⟨n, hn, hw⟩ := hw
  ext x
  constructor
  · rintro ⟨w', hle, hx⟩
    rwa [(affineBruhatLE_iff_of_normalizer k H qT qB ∅ n hn hw).mp hle] at hx
  · exact fun hx => ⟨w, (affineBruhatLE_iff_of_normalizer k H qT qB ∅ n hn hw).mpr rfl, hx⟩

/-- Characterisation (reflexivity): `Fl_w ⊆ Fl_{≤w}` whenever `w = [ṡ_1 ⋯ ṡ_l ω̇]` for some word
in `S` and `ω̇` normalising `I` (a word of minimal length then exists).
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem affineSchubertCell_subset_variety
    (w : ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k))
    (hw : ∃ (L : List (torusNormalizer k H qT (LaurentSeries k)))
      (ω : torusNormalizer k H qT (LaurentSeries k)),
      (∀ n ∈ L, (QuotientGroup.mk n : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) ∈ S) ∧
      (ω : LoopGroup k H k) ∈ Subgroup.normalizer
        ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)) ∧
      (QuotientGroup.mk (L.prod * ω) : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) = w) :
    affineSchubertCell k H qT qB w ⊆ affineSchubertVariety k H qT qB S w := by
  classical
  have hex : ∃ m, ∃ (L : List (torusNormalizer k H qT (LaurentSeries k)))
      (ω : torusNormalizer k H qT (LaurentSeries k)), L.length = m ∧
      (∀ n ∈ L, (QuotientGroup.mk n : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) ∈ S) ∧
      (ω : LoopGroup k H k) ∈ Subgroup.normalizer
        ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)) ∧
      (QuotientGroup.mk (L.prod * ω) : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) = w := by
    obtain ⟨L, ω, h⟩ := hw
    exact ⟨L.length, L, ω, rfl, h⟩
  obtain ⟨L, ω, hlen, hL, hω, hLw⟩ := Nat.find_spec hex
  intro x hx
  refine ⟨w, ⟨L, ω, hL, hω, hLw, fun L' ω' hL' hω' hL'w => ?_, L, List.Sublist.refl L, hLw⟩, hx⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨L', ω', rfl, hL', hω', hL'w⟩

/-- Characterisation (the `Ω`-part lies below `w`): for a minimal word `w = [ṡ_1 ⋯ ṡ_l ω̇]`, the
point `ω̇ x₀` lies in `Fl_{≤w}` (the empty subword, with the same `ω̇`).
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem omegaPoint_mem_affineSchubertVariety
    (w : ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k))
    (L : List (torusNormalizer k H qT (LaurentSeries k)))
    (ω : torusNormalizer k H qT (LaurentSeries k))
    (hL : ∀ n ∈ L, (QuotientGroup.mk n : ExtendedAffineWeylGroup k H qT
      (LaurentSeries.ofPowerSeriesAlgHom k k)) ∈ S)
    (hω : (ω : LoopGroup k H k) ∈ Subgroup.normalizer
      ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)))
    (hLw : (QuotientGroup.mk (L.prod * ω) : ExtendedAffineWeylGroup k H qT
      (LaurentSeries.ofPowerSeriesAlgHom k k)) = w)
    (hmin : ∀ (L' : List (torusNormalizer k H qT (LaurentSeries k)))
      (ω' : torusNormalizer k H qT (LaurentSeries k)),
      (∀ n ∈ L', (QuotientGroup.mk n : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) ∈ S) →
      (ω' : LoopGroup k H k) ∈ Subgroup.normalizer
        ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)) →
      (QuotientGroup.mk (L'.prod * ω') : ExtendedAffineWeylGroup k H qT
        (LaurentSeries.ofPowerSeriesAlgHom k k)) = w →
      L.length ≤ L'.length) :
    (QuotientGroup.mk (ω : LoopGroup k H k) : AffineFlag k H qB k) ∈
      affineSchubertVariety k H qT qB S w :=
  ⟨QuotientGroup.mk ω, ⟨L, ω, hL, hω, hLw, hmin, [], List.nil_sublist L,
    by rw [List.prod_nil, one_mul]⟩, ω, rfl, 1, one_mem _, by rw [map_one, one_mul]⟩

/-- Degenerate (empty word): `Dem_∅ → Fl` is the point `ω̇ x₀`.
Catalogue: nt-def-demazure-resolution-bott-samelson-resolution. -/
theorem demazureVariety_nil
    (s : Fin 0 → ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k))
    (ω : Subgroup.normalizer
      ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)))
    (x : DemazureVariety k H qT qB s) :
    DemazureVariety.toAffineFlag k H qT qB s ω x = QuotientGroup.mk (ω : LoopGroup k H k) :=
  Quot.inductionOn x fun p => congrArg QuotientGroup.mk
    ((congrArg (· * (ω : LoopGroup k H k)) (Fin.partialProd_zero p.1)).trans (one_mul _))

/-- Multiplying the first factor by `c` multiplies the product by `c` on the left. -/
theorem partialProd_mul_head {G : Type*} [Monoid G] {m : ℕ} (c : G) (f : Fin (m + 1) → G) :
    Fin.partialProd (fun j => if (j : ℕ) = 0 then c * f j else f j) (Fin.last (m + 1)) =
      c * Fin.partialProd f (Fin.last (m + 1)) := by
  rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.partialProd_succ',
    Fin.partialProd_succ']
  have ht : Fin.tail (fun j : Fin (m + 1) => if (j : ℕ) = 0 then c * f j else f j) =
      Fin.tail f := by
    funext j
    simp only [Fin.tail, Fin.val_succ, Nat.add_one_ne_zero, if_false]
  rw [ht]
  simp only [Fin.val_zero, if_true, mul_assoc]

/-- Characterisation (Fargues–Scholze Definition VI.5.6): `Dem_ẇ → Fl`,
`(p_j) ↦ p_1 ⋯ p_l ω̇ x₀`, is `I`-equivariant, for every `ω̇` normalising `I`.
Catalogue: nt-def-demazure-resolution-bott-samelson-resolution. -/
theorem demazure_equivariant {l : ℕ}
    (s : Fin l → ExtendedAffineWeylGroup k H qT (LaurentSeries.ofPowerSeriesAlgHom k k))
    (ω : Subgroup.normalizer
      ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k) : Set (LoopGroup k H k)))
    (i : ↥((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k)))
    (x : DemazureVariety k H qT qB s) :
    DemazureVariety.toAffineFlag k H qT qB s ω (i • x) =
      (i : LoopGroup k H k) • DemazureVariety.toAffineFlag k H qT qB s ω x := by
  induction x using Quot.ind with | mk p => ?_
  change (QuotientGroup.mk (Fin.partialProd
      (fun j => if (j : ℕ) = 0 then (i : LoopGroup k H k) * p.1 j else p.1 j) (Fin.last l) *
        (ω : LoopGroup k H k)) : AffineFlag k H qB k) =
    QuotientGroup.mk ((i : LoopGroup k H k) *
      (Fin.partialProd p.1 (Fin.last l) * (ω : LoopGroup k H k)))
  rcases l with _ | m
  · refine QuotientGroup.eq.mpr ?_
    have h0 : ∀ f : Fin 0 → LoopGroup k H k, Fin.partialProd f (Fin.last 0) = 1 :=
      fun f => Fin.partialProd_zero f
    rw [h0, h0, one_mul, ← mul_assoc]
    have hω := (Subgroup.mem_normalizer_iff.mp (inv_mem ω.2) i).mp i.2
    rwa [inv_inv] at hω
  · rw [partialProd_mul_head, mul_assoc]

end Variety

/-- Test (torus: `W̃ = Ω`, every element has length zero): for `G = T = B = 𝔾_m`, every loop
normalises `I`, so `Fl_{≤w} = Fl_w` for every `w` and every set `S`, `S = ∅` included.
Catalogue: nt-def-affine-schubert-cell-affine-schubert-variety. -/
theorem affineSchubertVariety_tGm
    (S : Set (ExtendedAffineWeylGroup k (LaurentPolynomial k) (BialgHom.id k _)
      (LaurentSeries.ofPowerSeriesAlgHom k k)))
    (w : ExtendedAffineWeylGroup k (LaurentPolynomial k) (BialgHom.id k _)
      (LaurentSeries.ofPowerSeriesAlgHom k k)) :
    affineSchubertVariety k _ (BialgHom.id k _) (BialgHom.id k _) S w =
      affineSchubertCell k _ (BialgHom.id k _) (BialgHom.id k _) w := by
  obtain ⟨n, hw⟩ := QuotientGroup.mk_surjective w
  ext x
  constructor
  · rintro ⟨w', hle, hx⟩
    rwa [(affineBruhatLE_iff_of_normalizer k _ _ _ S n (gm_mem_normalizer k _) hw).mp hle] at hx
  · exact fun hx =>
      ⟨w, (affineBruhatLE_iff_of_normalizer k _ _ _ S n (gm_mem_normalizer k _) hw).mpr rfl, hx⟩

/-- Degenerate (`T = B = G`, word `(1)`): `Dem = P_1/I = I/I` is a point (the final `/I`).
Catalogue: nt-def-demazure-resolution-bott-samelson-resolution. -/
theorem demazureVariety_id_one_subsingleton :
    Subsingleton (DemazureVariety k H (BialgHom.id k H) (BialgHom.id k H)
      ![QuotientGroup.mk 1]) := by
  have key : ∀ p, Quot.mk (DemazureVariety.Rel k H (BialgHom.id k H) (BialgHom.id k H)
      ![QuotientGroup.mk 1]) p = Quot.mk _ ⟨1, fun _ => one_mem _⟩ := by
    intro p
    have hp0 : p.1 0 ∈
        (iwahoriSubgroup k H (BialgHom.id k H) k).map (ArcGroup.toLoopGroup k H k) := by
      rw [← standardParahoricSubgroup_id_one]
      exact p.2 0
    refine Quot.sound ⟨fun j => if j = 0 then 1 else (p.1 0)⁻¹,
      by simp only [Fin.isValue, ↓reduceIte], fun j => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs
      · exact one_mem _
      · exact inv_mem hp0
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [Pi.one_apply, Fin.isValue, Fin.castSucc_zero, ↓reduceIte, inv_one, one_mul,
        Fin.succ_zero_eq_one, one_ne_zero, mul_inv_cancel]
  exact ⟨fun x y => Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    (key p).trans (key q).symm⟩

/-- Test (`G = T = B = 𝔾_m`, word `([t])`): `Dem → Fl` hits `t x₀`.
Catalogue: nt-def-demazure-resolution-bott-samelson-resolution. -/
theorem demazureVariety_tGm_hits :
    ∃ x : DemazureVariety k (LaurentPolynomial k) (BialgHom.id k _) (BialgHom.id k _)
        ![QuotientGroup.mk (tN k)],
      DemazureVariety.toAffineFlag k _ _ _ _ 1 x = QuotientGroup.mk (tGm k) := by
  refine ⟨Quot.mk _ ⟨fun _ => tGm k, fun j => ?_⟩, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨tN k, rfl, rfl⟩)
  · change (QuotientGroup.mk (Fin.partialProd (fun _ : Fin 1 => tGm k) (Fin.last 1) * 1) :
      AffineFlag k (LaurentPolynomial k) (BialgHom.id k _) k) = _
    rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, Fin.partialProd_succ, Fin.castSucc_zero,
      Fin.partialProd_zero, one_mul, mul_one]

section GL2

open ReductivePinningSanity.GL2

variable (K : Type) [Field K]

/-- The value of the point of `G(R)` given by `f : H → R` at `a ∈ H` is `f a`. -/
theorem ofAlgHom_ofConv {A R : Type*} [CommRing A] [HopfAlgebra K A] [CommRing R] [Algebra K R]
    (f : A →ₐ[K] R) (a : A) : (Points.ofAlgHom K A f).val.ofConv a = f a := rfl

/-- The value of `T(R) → G(R)` at `a ∈ H` is the value of the torus point at `q_T a`. -/
theorem comap_ofConv {A B R : Type*} [CommRing A] [HopfAlgebra K A] [CommRing B]
    [HopfAlgebra K B] [CommRing R] [Algebra K R] (q : A →ₐc[K] B) (s : Points K B R) (a : A) :
    (Points.comap K q R s).val.ofConv a = s.val.ofConv (q a) := rfl

/-- The point of `GL₂` given by a torus point `s` is `diag(s(e₁), s(e₂))`. -/
theorem comap_torusGL2_val {R : Type*} [CommRing R] [Algebra K R]
    (s : Points K (AddMonoidAlgebra K XG) R) (i j : Fin 2) :
    (Points.comap K (torusGL2 K) R s).val.ofConv (x i j) = s.val.ofConv
      (![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]] i j) := by
  rw [← torusAlgHom_x]; rfl

/-- The finite Weyl element `[[0, 1], [1, 0]] ∈ GL₂(K((t)))`. -/
def weylPtGL2 : Points K (GL2 K) (LaurentSeries K) :=
  Points.ofAlgHom K _ (liftGL2 ![![0, 1], ![1, 0]] (by simp))

/-- The unipotent element `[[1, 1], [0, 1]] ∈ GL₂(K((t)))`. -/
def unipotentPtGL2 : Points K (GL2 K) (LaurentSeries K) :=
  Points.ofAlgHom K _ (liftGL2 ![![1, 1], ![0, 1]] (by simp))

/-- The torus point `diag(t, 1) ∈ T(K((t)))`, `χ ↦ t^{χ(1, 0)}`. -/
def diagPtGL2 : Points K (AddMonoidAlgebra K XG) (LaurentSeries K) :=
  Points.ofAlgHom K _ (AddMonoidAlgebra.lift K (LaurentSeries K) XG
    (cocharacterPoint (LinearMap.applyₗ ((1, 0) : ℤ × ℤ))
      (Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero))))

/-- `diag(t, 1)` takes the value `t` at `e₁`. -/
theorem diagPtGL2_e₁ :
    (diagPtGL2 K).val.ofConv (AddMonoidAlgebra.single e₁ 1) = HahnSeries.single 1 1 := by
  rw [diagPtGL2, ofAlgHom_ofConv, AddMonoidAlgebra.lift_single]
  simp only [cocharacterPoint, MonoidHom.coe_comp, Function.comp_apply]
  simp
  rw [Algebra.smul_def, map_one, one_mul]

/-- `diag(t, 1)` takes the value `1` at `e₂`. -/
theorem diagPtGL2_e₂ : (diagPtGL2 K).val.ofConv (AddMonoidAlgebra.single e₂ 1) = 1 := by
  rw [diagPtGL2, ofAlgHom_ofConv, AddMonoidAlgebra.lift_single]
  simp only [cocharacterPoint, MonoidHom.coe_comp, Function.comp_apply]
  simp
  rw [Algebra.smul_def, map_one, one_mul]

/-- `t ≠ 1` in `K((t))`. -/
theorem single_one_ne_one : (HahnSeries.single 1 1 : LaurentSeries K) ≠ 1 := by
  intro h
  have h0 := congrArg (fun f : LaurentSeries K => f.coeff 0) h
  simp only [HahnSeries.coeff_one, HahnSeries.coeff_single_of_ne (by norm_num : (0 : ℤ) ≠ 1),
    if_true] at h0
  exact zero_ne_one h0

/-- The entries of the Weyl element. -/
theorem weylPtGL2_val (i j : Fin 2) :
    (weylPtGL2 K).val.ofConv (x i j) = ![![0, 1], ![1, 0]] i j := by
  rw [weylPtGL2, ofAlgHom_val, liftGL2_x]

/-- The entries of the unipotent element. -/
theorem unipotentPtGL2_val (i j : Fin 2) :
    (unipotentPtGL2 K).val.ofConv (x i j) = ![![1, 1], ![0, 1]] i j := by
  rw [unipotentPtGL2, ofAlgHom_val, liftGL2_x]

/-- The swap `χ ↦ χ ∘ ((a, b) ↦ (b, a))` of the characters of the diagonal torus. -/
def swapXG : XG →+ XG :=
  AddMonoidHom.mk' (fun χ => χ.comp (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap) fun _ _ => rfl

/-- The swap sends `e₁` to `e₂`. -/
theorem swapXG_e₁ : swapXG e₁ = e₂ := LinearMap.ext fun _ => rfl

/-- The swap sends `e₂` to `e₁`. -/
theorem swapXG_e₂ : swapXG e₂ = e₁ := LinearMap.ext fun _ => rfl

/-- The swap of the diagonal torus, `diag(a, b) ↦ diag(b, a)`, on `T(R)`. -/
abbrev torusSwap (R : Type*) [CommRing R] [Algebra K R] :
    Points K (AddMonoidAlgebra K XG) R →* Points K (AddMonoidAlgebra K XG) R :=
  Points.comap K (AddMonoidAlgebra.mapDomainBialgHom K swapXG) R

/-- The swapped torus point takes at `e₁` the value of the original at `e₂`. -/
theorem torusSwap_e₁ {R : Type*} [CommRing R] [Algebra K R]
    (s : Points K (AddMonoidAlgebra K XG) R) :
    (torusSwap K R s).val.ofConv (AddMonoidAlgebra.single e₁ 1) =
      s.val.ofConv (AddMonoidAlgebra.single e₂ 1) := by
  rw [comap_ofConv, AddMonoidAlgebra.mapDomainBialgHom_single, swapXG_e₁]

/-- The swapped torus point takes at `e₂` the value of the original at `e₁`. -/
theorem torusSwap_e₂ {R : Type*} [CommRing R] [Algebra K R]
    (s : Points K (AddMonoidAlgebra K XG) R) :
    (torusSwap K R s).val.ofConv (AddMonoidAlgebra.single e₂ 1) =
      s.val.ofConv (AddMonoidAlgebra.single e₁ 1) := by
  rw [comap_ofConv, AddMonoidAlgebra.mapDomainBialgHom_single, swapXG_e₂]

/-- `w diag(a, b) = diag(b, a) w` for the Weyl element `w`. -/
theorem weylPtGL2_mul_comap (s : Points K (AddMonoidAlgebra K XG) (LaurentSeries K)) :
    weylPtGL2 K * Points.comap K (torusGL2 K) _ s =
      Points.comap K (torusGL2 K) _ (torusSwap K _ s) * weylPtGL2 K := by
  refine point_ext fun i j => ?_
  simp only [mul_val, Fin.sum_univ_two, comap_torusGL2_val, weylPtGL2_val]
  fin_cases i <;> fin_cases j <;> simp [torusSwap_e₁, torusSwap_e₂, map_zero]

/-- `diag(a, b) w = w diag(b, a)` for the Weyl element `w`. -/
theorem comap_mul_weylPtGL2 (s : Points K (AddMonoidAlgebra K XG) (LaurentSeries K)) :
    Points.comap K (torusGL2 K) _ s * weylPtGL2 K =
      weylPtGL2 K * Points.comap K (torusGL2 K) _ (torusSwap K _ s) := by
  refine point_ext fun i j => ?_
  simp only [mul_val, Fin.sum_univ_two, comap_torusGL2_val, weylPtGL2_val]
  fin_cases i <;> fin_cases j <;> simp [torusSwap_e₁, torusSwap_e₂, map_zero]

/-- Characterisation (`W̃` sees the finite Weyl group; Fargues–Scholze p. 209): for `G = GL₂`
over a field `K` with its diagonal torus, the permutation matrix `[[0, 1], [1, 0]]` normalises
`T(K((t)))`, does not centralise it, and its class in `W̃` is not the identity.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem extendedAffineWeylGroup_weylPtGL2 :
    ∃ h : weylPtGL2 K ∈ torusNormalizer K (GL2 K) (torusGL2 K) (LaurentSeries K),
      weylPtGL2 K ∉ Subgroup.centralizer
          ((Points.comap K (torusGL2 K) (LaurentSeries K)).range :
            Set (Points K (GL2 K) (LaurentSeries K))) ∧
        (QuotientGroup.mk ⟨weylPtGL2 K, h⟩ : ExtendedAffineWeylGroup K (GL2 K) (torusGL2 K)
          (LaurentSeries.ofPowerSeriesAlgHom K K)) ≠ QuotientGroup.mk 1 := by
  refine ⟨Subgroup.mem_set_normalizer_iff.mpr fun g => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨torusSwap K _ s, (mul_inv_eq_of_eq_mul (weylPtGL2_mul_comap K s)).symm⟩
  · rintro ⟨s, hs⟩
    refine ⟨torusSwap K _ s, mul_left_cancel (a := weylPtGL2 K) ?_⟩
    rw [← comap_mul_weylPtGL2, hs, inv_mul_cancel_right]
  · intro hc
    have h := congrArg (fun p : Points K (GL2 K) (LaurentSeries K) => p.val.ofConv (x 0 1))
      (Subgroup.mem_centralizer_iff.mp hc _ ⟨diagPtGL2 K, rfl⟩)
    simp only [mul_val, Fin.sum_univ_two, comap_torusGL2_val, weylPtGL2_val] at h
    simp [diagPtGL2_e₁, diagPtGL2_e₂] at h
    exact single_one_ne_one K h
  · intro h
    have h1 := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)
    rw [mul_one, Subgroup.coe_inv, inv_mem_iff] at h1
    obtain ⟨y, hy⟩ := h1
    have h01 := congrArg (fun p : Points K (GL2 K) (LaurentSeries K) => p.val.ofConv (x 0 1)) hy
    change LaurentSeries.ofPowerSeriesAlgHom K K
      ((Points.comap K (torusGL2 K) _ y).val.ofConv (x 0 1)) = _ at h01
    rw [comap_torusGL2_val, weylPtGL2_val] at h01
    simp at h01

/-- Exclusion (`N(T) ≠ G`): for `G = GL₂` over a field `K` with its diagonal torus, the
unipotent `[[1, 1], [0, 1]]` does not normalise `T(K((t)))`: it conjugates `diag(t, 1)` to a
matrix with `(0, 1)`-entry `1 - t ≠ 0`.
Catalogue: nt-def-affine-weyl-group-extended. -/
theorem unipotentPtGL2_notMem_torusNormalizer :
    unipotentPtGL2 K ∉ torusNormalizer K (GL2 K) (torusGL2 K) (LaurentSeries K) := by
  intro hu
  obtain ⟨s, hs⟩ := (Subgroup.mem_set_normalizer_iff.mp hu _).mp ⟨diagPtGL2 K, rfl⟩
  have h := eq_mul_of_mul_inv_eq hs.symm
  have h0 := congrArg (fun p : Points K (GL2 K) (LaurentSeries K) => p.val.ofConv (x 0 0)) h
  have h1 := congrArg (fun p : Points K (GL2 K) (LaurentSeries K) => p.val.ofConv (x 0 1)) h
  simp only [mul_val, Fin.sum_univ_two, comap_torusGL2_val, unipotentPtGL2_val] at h0 h1
  simp [diagPtGL2_e₁, diagPtGL2_e₂] at h0 h1
  exact single_one_ne_one K (h0.trans h1.symm)

end GL2

end AffineGrassmannianIwahoriSanity
