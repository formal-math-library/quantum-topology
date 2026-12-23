import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori
import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution.Sanity
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace IwahoriSanity

section General

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {HB : Type*} [CommRing HB] [HopfAlgebra k HB]

/-- The image of a map from the trivial group scheme `Spec k` is trivial. -/
theorem range_comap_trivial (q : H →ₐc[k] k) (R : Type*) [CommRing R] [Algebra k R] :
    (Points.comap k q R).range = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨y, hy⟩ => ?_
  have : y = 1 := Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))
  rw [← hy, this, map_one]
  exact Subgroup.one_mem _

/-- Degenerate case `N = 1`: `I⁰` is the first congruence subgroup `ker (G(R[[t]]) → G(R))`. -/
theorem iwahoriProUnipotentRadical_counit (q : H →ₐc[k] HB) (R : Type*) [CommRing R]
    [Algebra k R] :
    iwahoriProUnipotentRadical k H q (Bialgebra.counitBialgHom k HB) R =
      (ArcGroup.evalZero k H R).ker := by
  ext g
  rw [iwahoriProUnipotentRadical, iwahoriSubgroup, Subgroup.mem_comap, range_comap_trivial,
    Subgroup.mem_bot, MonoidHom.mem_ker]

/-- Degenerate case `N = B`: `I⁰` is the Iwahori subgroup itself. -/
theorem iwahoriProUnipotentRadical_id (q : H →ₐc[k] HB) (R : Type*) [CommRing R] [Algebra k R] :
    iwahoriProUnipotentRadical k H q (BialgHom.id k HB) R = iwahoriSubgroup k H q R := by
  rw [iwahoriProUnipotentRadical, BialgHom.id_comp]

/-- `I⁰ ⊆ I`. -/
theorem iwahoriProUnipotentRadical_le {HN : Type*} [CommRing HN] [HopfAlgebra k HN]
    (qB : H →ₐc[k] HB) (qN : HB →ₐc[k] HN) (R : Type*) [CommRing R] [Algebra k R] :
    iwahoriProUnipotentRadical k H qB qN R ≤ iwahoriSubgroup k H qB R := by
  rintro g ⟨n, hn⟩
  refine ⟨Points.comap k qN R n, ?_⟩
  rw [← hn]
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

/-- The constant arcs `G(R) → G(R[[t]])`. -/
def constArc (R : Type*) [CommRing R] [Algebra k R] : Points k H R →* ArcGroup k H R :=
  pointsMap k H
    { PowerSeries.C (R := R) with commutes' := fun _ => PowerSeries.algebraMap_apply.symm }

/-- Evaluation at `t = 0` is a retraction of the constant arcs. -/
theorem evalZero_constArc (R : Type*) [CommRing R] [Algebra k R] (g : Points k H R) :
    ArcGroup.evalZero k H R (constArc k H R g) = g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => PowerSeries.constantCoeff_C _))

/-- Agreement: the image of the Iwahori subgroup of `B` under `t ↦ 0` is `B(R)`. -/
theorem borelOfIwahori_iwahoriSubgroup (q : H →ₐc[k] HB) (R : Type*) [CommRing R]
    [Algebra k R] : borelOfIwahori k H (iwahoriSubgroup k H q R) = (Points.comap k q R).range := by
  ext b
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hb
    refine ⟨constArc k H R b, ?_, evalZero_constArc k H R b⟩
    show ArcGroup.evalZero k H R (constArc k H R b) ∈ (Points.comap k q R).range
    rw [evalZero_constArc]
    exact hb

/-- Degenerate case: the image of all of `G(R[[t]])` is all of `G(R)`. -/
theorem borelOfIwahori_top (R : Type*) [CommRing R] [Algebra k R] :
    borelOfIwahori k H (⊤ : Subgroup (ArcGroup k H R)) = ⊤ :=
  eq_top_iff.mpr fun b _ => ⟨constArc k H R b, trivial, evalZero_constArc k H R b⟩

/-- Degenerate case `B^- = 1`: `I^-` is the negative congruence subgroup `𝒦_-`. -/
theorem oppositeIwahoriSubgroup_counit (R : Type*) [CommRing R] [Algebra k R] :
    oppositeIwahoriSubgroup k H (Bialgebra.counitBialgHom k H) R =
      negativeCongruenceSubgroup k H R := by
  ext g
  rw [oppositeIwahoriSubgroup, Subgroup.mem_comap, range_comap_trivial, Subgroup.mem_bot,
    negativeCongruenceSubgroup, MonoidHom.mem_ker]

/-- Degenerate case `B^- = G`: `I^-` is all of `G(R[t⁻¹])`. -/
theorem oppositeIwahoriSubgroup_id (R : Type*) [CommRing R] [Algebra k R] :
    oppositeIwahoriSubgroup k H (BialgHom.id k H) R = ⊤ :=
  eq_top_iff.mpr fun g _ => ⟨OppositeArcGroup.evalInfty k H R g, rfl⟩

/-- Agreement: for `B = G` the Iwahori cell is the `G_O^-`-orbit. -/
theorem iwahoriCell_id (lam : H →ₐc[k] LaurentPolynomial k) :
    iwahoriCell k H (BialgHom.id k H) lam = oppositeArcOrbit k H lam := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, OppositeArcGroup.evalInfty k H k g, rfl⟩, rfl⟩

/-- The point `t^λ` lies in its cell `C^λ`, for every `B`. -/
theorem tPow_mem_iwahoriCell (q : H →ₐc[k] HB) (lam : H →ₐc[k] LaurentPolynomial k) :
    (QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k) ∈ iwahoriCell k H q lam :=
  ⟨1, by simp⟩

/-- The trivial cocharacter `𝔾_m → G`. -/
def trivialCocharacter : H →ₐc[k] LaurentPolynomial k :=
  (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)

/-- `t^0 = 1`. -/
theorem tPow_trivial : tPow k H (trivialCocharacter k H) = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    (LaurentPolynomial.toLaurentSeriesAlgHom k).commutes _))

end General

section Loop

variable (k : Type*) [CommRing k]

/-- `t⁻¹ · t = 1`: the variable of `R[t⁻¹]` goes to the inverse of `t ∈ R[[t]]`. -/
theorem ofPolynomialInvAlgHom_X_mul_X (R : Type*) [CommRing R] [Algebra k R] :
    LaurentSeries.ofPolynomialInvAlgHom k R Polynomial.X *
      HahnSeries.ofPowerSeries ℤ R PowerSeries.X = 1 := by
  rw [HahnSeries.ofPowerSeries_X]
  change Polynomial.eval₂ (HahnSeries.C : R →+* LaurentSeries R) (HahnSeries.single (-1) 1)
    Polynomial.X * _ = _
  rw [Polynomial.eval₂_X, HahnSeries.single_mul_single]
  simp

variable {k}

/-- The point of `𝔾_m(R)` given by a unit `u` (`T ↦ u`). -/
def gmPoint {R : Type*} [CommRing R] [Algebra k R] (u : Rˣ) : Points k (LaurentPolynomial k) R :=
  Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u)))

/-- The value of `gmPoint u` at `T` is `u`. -/
theorem gmPoint_T {R : Type*} [CommRing R] [Algebra k R] (u : Rˣ) :
    ((gmPoint (k := k) u : Points k (LaurentPolynomial k) R) :
      WithConv (LaurentPolynomial k →ₐ[k] R)).ofConv (LaurentPolynomial.T 1) = u := by
  change AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u))
    (LaurentPolynomial.T 1) = u
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

/-- Points of `𝔾_m` are determined by their value at `T`. -/
theorem gm_algHom_ext {R : Type*} [CommRing R] [Algebra k R]
    {φ ψ : LaurentPolynomial k →ₐ[k] R}
    (h : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1)) : φ = ψ :=
  (AddMonoidAlgebra.lift k R ℤ).symm.injective (MonoidHom.ext_mint h)

/-- `(e t⁻¹)² = 0` when `e² = 0`. -/
theorem nilSq (e : k) (he : e * e = 0) :
    Polynomial.C e * Polynomial.X * (Polynomial.C e * Polynomial.X) = 0 := by
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, he, Polynomial.C_0, zero_mul]

/-- The unit `1 + e t⁻¹` of `k[t⁻¹]`, `e² = 0`. -/
def nilUnit (e : k) (he : e * e = 0) : (Polynomial k)ˣ where
  val := 1 + Polynomial.C e * Polynomial.X
  inv := 1 - Polynomial.C e * Polynomial.X
  val_inv := by linear_combination (-1 : Polynomial k) * nilSq e he
  inv_val := by linear_combination (-1 : Polynomial k) * nilSq e he

/-- The `t⁻¹`-coefficient of `1 + e t⁻¹ ∈ k((t))` is `e`. -/
theorem coeff_ofPolynomialInv_nilUnit (e : k) (he : e * e = 0) :
    (LaurentSeries.ofPolynomialInvAlgHom k k (nilUnit e he : Polynomial k)).coeff (-1) = e := by
  change (Polynomial.eval₂ (HahnSeries.C : k →+* LaurentSeries k) (HahnSeries.single (-1) 1)
    (1 + Polynomial.C e * Polynomial.X)).coeff (-1) = e
  rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, HahnSeries.C_mul_eq_smul]
  simp

/-- Power series have no `t⁻¹`-coefficient. -/
theorem coeff_neg_one_ofPowerSeries (p : PowerSeries k) :
    (HahnSeries.ofPowerSeries ℤ k p).coeff (-1) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => by
    change ((n : ℕ) : ℤ) = -1 at hn
    omega

/-- Non-instance: `G_O^- ⊄ G_O` in `G_K`. For `𝔾_m` over `k` with `e ≠ 0`, `e² = 0`, the point
`1 + e t⁻¹ ∈ 𝔾_m(k[t⁻¹])` is not in `𝔾_m(k[[t]])`. -/
theorem toLoopGroup_nilUnit_not_mem (e : k) (he : e * e = 0) (he0 : e ≠ 0) :
    OppositeArcGroup.toLoopGroup k _ k (gmPoint (k := k) (nilUnit e he)) ∉
      (ArcGroup.toLoopGroup k (LaurentPolynomial k) k).range := by
  rintro ⟨g, hg⟩
  have h1 := congrArg (fun v : LoopGroup k (LaurentPolynomial k) k =>
    ((v : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv
      (LaurentPolynomial.T 1)).coeff (-1)) hg
  change (HahnSeries.ofPowerSeries ℤ k
      ((g : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv
        (LaurentPolynomial.T 1))).coeff (-1) =
    (LaurentSeries.ofPolynomialInvAlgHom k k (((gmPoint (k := k) (nilUnit e he) :
      Points k (LaurentPolynomial k) (Polynomial k)) :
        WithConv (LaurentPolynomial k →ₐ[k] Polynomial k)).ofConv (LaurentPolynomial.T 1))).coeff
          (-1) at h1
  rw [coeff_neg_one_ofPowerSeries, gmPoint_T, coeff_ofPolynomialInv_nilUnit] at h1
  exact he0 h1.symm

/-- Non-instance: the `G_O^-`-orbit of the base point of `Gr_{𝔾_m}` (over `k` with a nonzero
`e`, `e² = 0`) is not a single point, unlike its `G_O`-orbit. -/
theorem oppositeArcOrbit_trivial_ne (e : k) (he : e * e = 0) (he0 : e ≠ 0) :
    oppositeArcOrbit k (LaurentPolynomial k) (trivialCocharacter k _) ≠
      {(QuotientGroup.mk 1 : AffineGrassmannian k (LaurentPolynomial k) k)} := by
  intro h
  have hmem : (QuotientGroup.mk (OppositeArcGroup.toLoopGroup k _ k
      (gmPoint (k := k) (nilUnit e he))) : AffineGrassmannian k (LaurentPolynomial k) k) ∈
      oppositeArcOrbit k _ (trivialCocharacter k _) :=
    ⟨gmPoint (nilUnit e he), by simp only [tPow_trivial, mul_one]⟩
  rw [h, Set.mem_singleton_iff] at hmem
  have h2 := QuotientGroup.eq.mp hmem
  rw [mul_one] at h2
  exact toLoopGroup_nilUnit_not_mem e he he0 (inv_mem_iff.mp h2)

/-- Non-instance: for `B = G` the Iwahori cell of `t^0` in `Gr_{𝔾_m}` is not a point. -/
theorem iwahoriCell_trivial_ne (e : k) (he : e * e = 0) (he0 : e ≠ 0) :
    iwahoriCell k (LaurentPolynomial k) (BialgHom.id k _) (trivialCocharacter k _) ≠
      {(QuotientGroup.mk 1 : AffineGrassmannian k (LaurentPolynomial k) k)} := by
  rw [iwahoriCell_id]
  exact oppositeArcOrbit_trivial_ne e he he0

/-- `1 + e t⁻¹` has value `1` at `∞`: it lies in `𝒦_-`. -/
theorem gmPoint_nilUnit_mem (e : k) (he : e * e = 0) :
    gmPoint (k := k) (nilUnit e he) ∈ negativeCongruenceSubgroup k (LaurentPolynomial k) k := by
  rw [negativeCongruenceSubgroup, MonoidHom.mem_ker]
  refine Units.ext (WithConv.ofConv_injective (gm_algHom_ext ?_))
  change Polynomial.constantCoeff (((gmPoint (k := k) (nilUnit e he) :
      Points k (LaurentPolynomial k) (Polynomial k)) :
        WithConv (LaurentPolynomial k →ₐ[k] Polynomial k)).ofConv (LaurentPolynomial.T 1)) =
    algebraMap k k (Coalgebra.counit (LaurentPolynomial.T 1 : LaurentPolynomial k))
  rw [gmPoint_T, LaurentPolynomial.T, AddMonoidAlgebra.counit_single]
  simp [nilUnit]

/-- Non-instance: a constant `c ≠ 1` of `𝔾_m(k) ⊆ 𝔾_m(k[t⁻¹])` is not in `𝒦_-`. -/
theorem constPoint_not_mem_negativeCongruenceSubgroup (c : kˣ) (hc : c ≠ 1) :
    gmPoint (k := k) (Units.map (Polynomial.C : k →+* Polynomial k).toMonoidHom c) ∉
      negativeCongruenceSubgroup k (LaurentPolynomial k) k := by
  rw [negativeCongruenceSubgroup, MonoidHom.mem_ker]
  intro h
  have hT := congrArg (fun u : Points k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] k)).ofConv (LaurentPolynomial.T 1)) h
  change Polynomial.constantCoeff (((gmPoint (k := k)
      (Units.map (Polynomial.C : k →+* Polynomial k).toMonoidHom c) :
        Points k (LaurentPolynomial k) (Polynomial k)) :
          WithConv (LaurentPolynomial k →ₐ[k] Polynomial k)).ofConv (LaurentPolynomial.T 1)) =
    algebraMap k k (Coalgebra.counit (LaurentPolynomial.T 1 : LaurentPolynomial k)) at hT
  rw [gmPoint_T, LaurentPolynomial.T, AddMonoidAlgebra.counit_single] at hT
  exact hc (Units.ext (by simpa using hT))

/-- The unit `1 + t` of `k[[t]]`. -/
def onePlusT : (PowerSeries k)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  val_inv := PowerSeries.mul_invOfUnit _ _ (by simp)
  inv_val := by rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)

/-- Non-instance: `ev` has a nontrivial kernel. Over a nontrivial `k`, the point `T ↦ 1 + t` of
`𝔾_m(k[[t]])` lies in `ker (ev : 𝔾_m(k[[t]]) → 𝔾_m(k))` and is not `1`. -/
theorem gmPoint_onePlusT_mem_ker_ne_one [Nontrivial k] :
    gmPoint (k := k) (R := PowerSeries k) onePlusT ∈
        (ArcGroup.evalZero k (LaurentPolynomial k) k).ker ∧
      gmPoint (k := k) (R := PowerSeries k) onePlusT ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [MonoidHom.mem_ker]
    refine Units.ext (WithConv.ofConv_injective (gm_algHom_ext ?_))
    change PowerSeries.constantCoeff (((gmPoint (k := k) (R := PowerSeries k) onePlusT :
        Points k (LaurentPolynomial k) (PowerSeries k)) :
          WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv (LaurentPolynomial.T 1)) =
      algebraMap k k (Coalgebra.counit (LaurentPolynomial.T 1 : LaurentPolynomial k))
    rw [gmPoint_T, LaurentPolynomial.T, AddMonoidAlgebra.counit_single]
    simp [onePlusT]
  · have hT := congrArg (fun u : Points k (LaurentPolynomial k) (PowerSeries k) =>
      (u : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv (LaurentPolynomial.T 1)) h
    change _ = algebraMap k (PowerSeries k)
      (Coalgebra.counit (LaurentPolynomial.T 1 : LaurentPolynomial k)) at hT
    rw [gmPoint_T, LaurentPolynomial.T, AddMonoidAlgebra.counit_single] at hT
    simp [onePlusT] at hT

end Loop

section Cartan

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y} (θ : CartanAntiInvolution k H G)

omit [Module.Finite ℤ X] in
/-- On the split torus `T = Spec k[X]`, `χ ↦ -χ` is inversion of points. -/
theorem comap_negTorus {R : Type*} [CommRing R] [Algebra k R]
    (t : Points k (AddMonoidAlgebra k X) R) :
    Points.comap k (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X)) R t = t⁻¹ := by
  have hU : Points.comap k (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X))
      (AddMonoidAlgebra k X) (universalPoint k (AddMonoidAlgebra k X)) =
      (universalPoint k (AddMonoidAlgebra k X))⁻¹ := by
    refine Units.ext (WithConv.ofConv_injective ?_)
    rw [Units.val_inv_eq_inv_val]
    refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
    change AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X)
        (AddMonoidAlgebra.single x 1) = HopfAlgebra.antipode k (AddMonoidAlgebra.single x (1 : k))
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.antipode_single,
      HopfAlgebra.antipode_one]
    rfl
  have ht : t = pointsMap k (AddMonoidAlgebra k X)
      (t : WithConv (AddMonoidAlgebra k X →ₐ[k] R)).ofConv
      (universalPoint k (AddMonoidAlgebra k X)) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  have hnat : ∀ u, Points.comap k (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X)) R
      (pointsMap k (AddMonoidAlgebra k X) (t : WithConv (AddMonoidAlgebra k X →ₐ[k] R)).ofConv u) =
      pointsMap k (AddMonoidAlgebra k X) (t : WithConv (AddMonoidAlgebra k X →ₐ[k] R)).ofConv
        (Points.comap k (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X)) _ u) :=
    fun u => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  rw [ht, hnat, hU, map_inv]

/-- `θ` fixes `T(R)` pointwise. -/
theorem toPoints_comap_torus (R : Type*) [CommRing R] [Algebra k R]
    (t : Points k (AddMonoidAlgebra k X) R) :
    θ.toPoints R (Points.comap k G.torus R t) = MulOpposite.op (Points.comap k G.torus R t) := by
  have h : Points.comap k (θ.toBialgEquiv : H →ₐc[k] H) R (Points.comap k G.torus R t) =
      Points.comap k G.torus R
        (Points.comap k (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X)) R t) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      congrArg (t : WithConv (AddMonoidAlgebra k X →ₐ[k] R)).ofConv
        (DFunLike.congr_fun θ.isChevalleyInvolution.torus_comp h)))
  rw [CartanAntiInvolution.toPoints, MonoidHom.comp_apply, h, comap_negTorus, map_inv]
  simp

/-- `θ` is an involution: `θ(θ(g)) = g`. -/
theorem toPoints_toPoints (R : Type*) [CommRing R] [Algebra k R] (g : Points k H R) :
    (θ.toPoints R (θ.toPoints R g).unop).unop = g := by
  have hc : Points.comap k (θ.toBialgEquiv : H →ₐc[k] H) R
      (Points.comap k (θ.toBialgEquiv : H →ₐc[k] H) R g) = g :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      congrArg (g : WithConv (H →ₐ[k] R)).ofConv (θ.isChevalleyInvolution.involutive h)))
  simp [CartanAntiInvolution.toPoints, map_inv, hc]

/-- `θ(L⁺G) = L⁺G`: the pointwise `θ` on `G(R((t)))` restricts to `θ` on `G(R[[t]])`. -/
theorem toPoints_toLoopGroup (R : Type*) [CommRing R] [Algebra k R] (g : ArcGroup k H R) :
    θ.toPoints (LaurentSeries R) (ArcGroup.toLoopGroup k H R g) =
      MulOpposite.op (ArcGroup.toLoopGroup k H R (θ.toPoints (PowerSeries R) g).unop) := by
  have hnat : Points.comap k (θ.toBialgEquiv : H →ₐc[k] H) (LaurentSeries R)
      (ArcGroup.toLoopGroup k H R g) = ArcGroup.toLoopGroup k H R
        (Points.comap k (θ.toBialgEquiv : H →ₐc[k] H) (PowerSeries R) g) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  simp [CartanAntiInvolution.toPoints, hnat, map_inv]

variable (k) in
/-- The Cartan anti-involution of the split torus `G = T = 𝔾_m`, `σ` the inversion `χ ↦ -χ`. -/
def splitTorusCartan (k : Type) [CommRing k] :
    CartanAntiInvolution k (AddMonoidAlgebra k ℤ) (ReductivePinningSanity.splitTorus k) where
  toBialgEquiv := ChevalleyInvolutionSanity.invTorus k
  isChevalleyInvolution := ChevalleyInvolutionSanity.isChevalleyInvolution_splitTorus k

/-- Degenerate case `G = T = 𝔾_m`, `σ` the antipode: the structure is inhabited, with `θ = id`. -/
theorem splitTorusCartan_toPoints (k : Type) [CommRing k] (R : Type*) [CommRing R]
    [Algebra k R] (g : Points k (AddMonoidAlgebra k ℤ) R) :
    (splitTorusCartan k).toPoints R g = MulOpposite.op g := by
  rw [CartanAntiInvolution.toPoints, MonoidHom.comp_apply]
  change MulOpposite.op (Points.comap k
    (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ)) R g)⁻¹ = _
  rw [comap_negTorus, inv_inv]

/-- Non-instance: for `G = T = 𝔾_m` over a nontrivial `k`, `σ = id` does not invert `T`
(`T ≠ T⁻¹` in `k[T, T⁻¹]`), so no Cartan anti-involution has `θ(g) = g⁻¹`. -/
theorem toBialgEquiv_ne_refl_splitTorus (k : Type) [CommRing k] [Nontrivial k]
    (θ : CartanAntiInvolution k (AddMonoidAlgebra k ℤ) (ReductivePinningSanity.splitTorus k)) :
    θ.toBialgEquiv ≠ BialgEquiv.refl k (AddMonoidAlgebra k ℤ) := by
  intro h
  have h1 := θ.isChevalleyInvolution.torus_comp
  rw [h] at h1
  have h2 := DFunLike.congr_fun h1 (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
  change AddMonoidAlgebra.single (1 : ℤ) (1 : k) =
    AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id ℤ) (AddMonoidAlgebra.single 1 1) at h2
  rw [AddMonoidAlgebra.mapDomainBialgHom_single] at h2
  have h3 := (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp h2
  simp at h3

end Cartan

section Lie

open scoped TensorProduct
open LieAlgebra

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] (n : LieSubalgebra k L)

/-- The `k`-module structure on `k((t))` from `k → k((t))`, under which `k((t)) ⊗ g` carries
Mathlib's base-change bracket (helper instance). -/
abbrev laurentAlgebraModule : Module k (LaurentSeries k) := Algebra.toModule

attribute [local instance 1100] laurentAlgebraModule

variable (k L) in
/-- `k[[t]] ⊗ g → k((t)) ⊗ g`. -/
def toLoops : PowerSeries k ⊗[k] L →ₗ⁅k⁆ LaurentSeries k ⊗[k] L :=
  ExtendScalars.map ({ HahnSeries.ofPowerSeries ℤ k with commutes' := fun _ => rfl } :
    PowerSeries k →ₐ[k] LaurentSeries k) (LieHom.id : L →ₗ⁅k⁆ L)

variable (k L) in
/-- `k[[t]] ⊗ g → k ⊗ g`, `t ↦ 0`. -/
def evZero : PowerSeries k ⊗[k] L →ₗ⁅k⁆ k ⊗[k] L :=
  ExtendScalars.map ({ PowerSeries.constantCoeff (R := k) with commutes' := fun _ => by simp } :
    PowerSeries k →ₐ[k] k) (LieHom.id : L →ₗ⁅k⁆ L)

/-- `n₊ ⊗ 1 ⊆ n̂₊`. -/
theorem one_tmul_mem_iwahoriNilradical {x : L} (hx : x ∈ n) :
    (1 : LaurentSeries k) ⊗ₜ[k] x ∈ LieAlgebra.iwahoriNilradical k L n :=
  (LieSubalgebra.mem_map _ _ _).mpr ⟨(1 : PowerSeries k) ⊗ₜ[k] x, by
    change TensorProduct.lid k L (PowerSeries.constantCoeff (1 : PowerSeries k) ⊗ₜ[k] x) ∈ n
    simpa using hx, by simp⟩

/-- `g ⊗ t ⊆ n̂₊`: every `t x` lies in `n̂₊`, whatever `n₊`. -/
theorem t_tmul_mem_iwahoriNilradical (x : L) :
    (HahnSeries.single (1 : ℤ) (1 : k)) ⊗ₜ[k] x ∈ LieAlgebra.iwahoriNilradical k L n :=
  (LieSubalgebra.mem_map _ _ _).mpr ⟨PowerSeries.X ⊗ₜ[k] x, by
    change TensorProduct.lid k L
      (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) ⊗ₜ[k] x) ∈ n
    simp, by simp [HahnSeries.ofPowerSeries_X]⟩

/-- The coefficient of `t⁰`, `k((t)) → k`. -/
def coeffZero : LaurentSeries k →ₗ[k] k where
  toFun f := f.coeff 0
  map_add' _ _ := rfl
  map_smul' c f := by
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    simp [HahnSeries.ofPowerSeries_C]

/-- Non-instance: for `x ∉ n₊`, `1 ⊗ x ∉ n̂₊`: the `t⁰`-coefficient of an element of `n̂₊` lies
in `n₊`. -/
theorem one_tmul_notMem_iwahoriNilradical {x : L} (hx : x ∉ n) :
    (1 : LaurentSeries k) ⊗ₜ[k] x ∉ LieAlgebra.iwahoriNilradical k L n := by
  rintro ⟨y, hy, hxy⟩
  have key : ∀ y : PowerSeries k ⊗[k] L, TensorProduct.lid k L
      (coeffZero.rTensor L (toLoops k L y)) = TensorProduct.lid k L (evZero k L y) := fun y => by
    refine y.induction_on (by simp) (fun a w => ?_) (fun _ _ h1 h2 => by simp_all)
    simp only [toLoops, evZero, ExtendScalars.map_apply_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, LieHom.coe_id, id]
    congr 1
    exact (HahnSeries.ofPowerSeries_apply_coeff a 0).trans
      (PowerSeries.coeff_zero_eq_constantCoeff_apply a)
  have h := key y
  rw [show toLoops k L y = 1 ⊗ₜ[k] x from hxy] at h
  have hy' : TensorProduct.lid k L (evZero k L y) ∈ n := hy
  rw [← h] at hy'
  exact hx (by simpa [coeffZero] using hy')

/-- Degenerate case `n₊ = g`: `n̂₊` is all of `g[[t]] = k[[t]] ⊗ g` inside `g((t))`. -/
theorem iwahoriNilradical_top :
    LieAlgebra.iwahoriNilradical k L ⊤ = (toLoops k L).range := by
  rw [LieHom.range_eq_map]
  rfl

/-- The bracket of `n̂₊` is Mathlib's `[a ⊗ x, b ⊗ y] = ab ⊗ [x, y]`: for `x ∈ n₊` and any `y`,
`[1 ⊗ x, t ⊗ y] = t ⊗ [x, y] ∈ n̂₊`. -/
theorem lie_one_tmul_t_tmul_mem {x : L} (hx : x ∈ n) (y : L) :
    ⁅(1 : LaurentSeries k) ⊗ₜ[k] x, HahnSeries.single (1 : ℤ) (1 : k) ⊗ₜ[k] y⁆ =
        HahnSeries.single (1 : ℤ) (1 : k) ⊗ₜ[k] ⁅x, y⁆ ∧
      ⁅(1 : LaurentSeries k) ⊗ₜ[k] x, HahnSeries.single (1 : ℤ) (1 : k) ⊗ₜ[k] y⁆ ∈
        LieAlgebra.iwahoriNilradical k L n := by
  refine ⟨by rw [ExtendScalars.bracket_tmul, one_mul], ?_⟩
  exact LieSubalgebra.lie_mem _ (one_tmul_mem_iwahoriNilradical n hx)
    (t_tmul_mem_iwahoriNilradical n y)

end Lie

section Tame

/-- The sign representation `u ↦ u · id` of `ℤˣ` on `ℚ`. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • (1 : Module.End ℚ ℚ)
  map_one' := by simp
  map_mul' u v := LinearMap.ext fun x => by
    simp only [Units.val_mul, Int.cast_mul, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, smul_eq_mul]
    ring

/-- The trivial representation on a nonzero space is tamely ramified for every `I`. -/
theorem trivial_isTamelyRamified {k Γ V : Type*} [CommRing k] [Group Γ] [AddCommGroup V]
    [Module k V] [Nontrivial V] (I : Subgroup Γ) :
    (Representation.trivial k Γ V).IsTamelyRamified I := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hmem : v ∈ Representation.invariants ((Representation.trivial k Γ V).comp I.subtype) :=
    fun g => by simp
  rw [h] at hmem
  exact hv ((Submodule.mem_bot k).mp hmem)

/-- Tame ramification sees `I`-invariants, not `G`-invariants: the sign representation of `ℤˣ`
has no invariants but is tamely ramified for `I = 1`. -/
theorem signRep_isTamelyRamified_bot :
    signRep.IsTamelyRamified ⊥ ∧ Representation.invariants signRep = ⊥ := by
  refine ⟨fun h => ?_, eq_bot_iff.mpr fun v hv => ?_⟩
  · have hmem : (1 : ℚ) ∈ Representation.invariants (signRep.comp (⊥ : Subgroup ℤˣ).subtype) :=
      fun g => by
        have hg : (g : ℤˣ) = 1 := Subgroup.mem_bot.mp g.2
        simp [signRep, hg]
    rw [h] at hmem
    exact one_ne_zero ((Submodule.mem_bot ℚ).mp hmem)
  · have h1 := hv (-1)
    simp [signRep] at h1
    rw [Submodule.mem_bot]
    linarith

/-- Non-instance: a representation on the zero space is not tamely ramified. -/
theorem not_isTamelyRamified_of_subsingleton {k Γ V : Type*} [CommRing k] [Group Γ]
    [AddCommGroup V] [Module k V] [Subsingleton V] (ρ : Representation k Γ V) (I : Subgroup Γ) :
    ¬ ρ.IsTamelyRamified I := fun h =>
  h (eq_bot_iff.mpr fun v _ => (Submodule.mem_bot k).mpr (Subsingleton.elim v 0))

/-- Every representation is tame for the trivial wild inertia. -/
theorem isTame_bot {k Γ V : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]
    (ρ : Representation k Γ V) : ρ.IsTame ⊥ :=
  bot_le

/-- Non-instance: the sign representation is not tame for `P = ℤˣ`. -/
theorem signRep_not_isTame_top : ¬ signRep.IsTame ⊤ := by
  intro h
  have h1 := LinearMap.congr_fun ((MonoidHom.mem_ker).mp (h (Subgroup.mem_top (-1)))) 1
  norm_num [signRep] at h1

end Tame

end IwahoriSanity
