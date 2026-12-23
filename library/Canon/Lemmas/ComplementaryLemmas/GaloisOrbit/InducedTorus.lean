import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian
import Canon.AlgebraicGeometry.Group.Torus.Induced
import Canon.RingTheory.AdicCompletion.Map
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A point of the affine Grassmannian of an induced torus over a disconnected base

For a finite Galois extension `E'/E` with group `Γ` the torus `Res_{E'/E} 𝔾_m` becomes over `E'` the
product of copies of `𝔾_m` indexed by `Γ`, and the coordinate cocharacters form one `Γ`-orbit. We
take the base with one point for each `σ ∈ Γ` and the point of the affine Grassmannian over it that
at `σ` has the coordinate cocharacter `σ` as its relative position. The completed local ring at each
point is modelled by power series.
-/

open CategoryTheory TensorProduct PeriodSheaf AlgebraicGroup

noncomputable section

namespace ComplementaryLemmas.GaloisOrbit

variable (k : Type) [Field k] (Γ : Type)

/-- `Res_{E'/E} 𝔾_m` over `k = E'`: the product of copies of `𝔾_m` indexed by `Γ`. -/
abbrev torus : CommAlgCat.{0} k ⥤ GrpCat.{0} :=
  AlgebraicTorus.inducedTorus (F := k) (fun _ : Γ => k) ⋙ forget₂ CommGrpCat GrpCat

open Classical in
/-- The coordinate cocharacter `σ` of `torus k Γ`. -/
def coordinate (σ : Γ) :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ torus k Γ where
  app R := GrpCat.ofHom (MonoidHom.mulSingle (fun _ : Γ => (k ⊗[k] R)ˣ) σ)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun t => funext fun τ =>
    (Pi.apply_mulSingle (fun _ : Γ => ((AlgebraicTorus.weilRestrictionGm k).map f).hom)
      (fun _ => map_one _) σ t τ).symm)

/-- The functions at one point: `k⟦T⟧ → k`, `T ↦ 0`. -/
abbrev pointMap : PowerSeries k →+* k := PowerSeries.constantCoeff

/-- The functions on the base with one point for each `σ ∈ Γ`: `k⟦T⟧^Γ → k^Γ`. -/
abbrev baseMap : (Γ → PowerSeries k) →+* (Γ → k) :=
  RingHom.pi fun σ => (pointMap k).comp (Pi.evalRingHom _ σ)

/-- The restriction of the completed ring of the base to the point `σ`. -/
def restrict (σ : Γ) : BdRPlus (baseMap k Γ) →ₐ[k] BdRPlus (pointMap k) :=
  AdicCompletion.mapAlgHom (Pi.evalAlgHom k (fun _ : Γ => PowerSeries k) σ) fun n => ⟨n, by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) n
    exact congrFun (RingHom.mem_ker.1 ha) σ⟩

theorem restrict_algebraMap (σ : Γ) (a : Γ → PowerSeries k) :
    restrict k Γ σ (algebraMap _ _ a) = algebraMap _ _ (a σ) :=
  AdicCompletion.mapAlgHom_of _ _ a

/-- The equation `T` of the point in `k⟦T⟧`, at each point of the base. -/
abbrev equation : Γ → PowerSeries k := fun _ => PowerSeries.X

theorem restrict_equation (σ : Γ) :
    restrict k Γ σ (algebraMap _ _ (equation k Γ)) =
      algebraMap _ _ (PowerSeries.X : PowerSeries k) :=
  restrict_algebraMap k Γ σ _

open Classical in
/-- `T` at the point `τ` and `1` at the other points divides the equation. -/
theorem mulSingle_X_dvd_equation (τ : Γ) :
    (Pi.mulSingle τ PowerSeries.X : Γ → PowerSeries k) ∣ equation k Γ :=
  ⟨fun σ => if σ = τ then 1 else PowerSeries.X, funext fun σ => by
    by_cases h : σ = τ
    · subst h
      simp only [equation, Pi.mul_apply, Pi.mulSingle_eq_same, if_pos, mul_one]
    · simp only [equation, Pi.mul_apply, Pi.mulSingle_eq_of_ne h, if_neg h, one_mul]⟩

open Classical in
/-- The unit of `B_dR` of the base that is `T` at the point `τ` and `1` at the other points. -/
def unitAt (τ : Γ) : (BdR (baseMap k Γ) (equation k Γ))ˣ :=
  (isUnit_of_dvd_unit (map_dvd (algebraMap (BdRPlus (baseMap k Γ)) _)
    (map_dvd (algebraMap (Γ → PowerSeries k) _) (mulSingle_X_dvd_equation k Γ τ)))
      (IsLocalization.Away.algebraMap_isUnit _)).unit

/-- The point of `LG` of the base whose `τ`-th coordinate is `T` at the point `τ` and `1` at the
other points. -/
def diagonalLoop : (torus k Γ).obj (CommAlgCat.of k (BdR (baseMap k Γ) (equation k Γ))) :=
  fun τ => Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
    (B := BdR (baseMap k Γ) (equation k Γ))).toMonoidHom (unitAt k Γ τ)

/-- `B_dR⁺(U) → B_dR(U) → B_dR(U')` is `B_dR⁺(U) → B_dR⁺(U') → B_dR(U')`. -/
theorem bdRMap_algebraMap {A A' C C' : Type} [CommRing A] [CommRing A'] [CommRing C] [CommRing C']
    [Algebra k A] [Algebra k A'] {θ : A →+* C} {θ' : A' →+* C'} {ξ : A} {ξ' : A'}
    (f : BdRPlus θ →ₐ[k] BdRPlus θ') (hf : f (algebraMap A _ ξ) = algebraMap A' _ ξ')
    (y : BdRPlus θ) :
    bdRMap f hf (algebraMap _ (BdR θ ξ) y) = algebraMap _ (BdR θ' ξ') (f y) := by
  have : IsLocalization.Away (f (algebraMap A _ ξ)) (BdR θ' ξ') := by
    rw [hf]; infer_instance
  rw [bdRMap, IsLocalization.Away.mapₐ_apply]
  exact IsLocalization.map_eq _ _

/-- The map `Gr_G(U) → Gr_G(U')` is well defined: loops with the same class have images with the
same class. -/
theorem mk_map_bdRMap_eq (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) {A A' C C' : Type} [CommRing A]
    [CommRing A'] [CommRing C] [CommRing C'] [Algebra k A] [Algebra k A'] {θ : A →+* C}
    {θ' : A' →+* C'} {ξ : A} {ξ' : A'} (f : BdRPlus θ →ₐ[k] BdRPlus θ')
    (hf : f (algebraMap A _ ξ) = algebraMap A' _ ξ') {g g' : G.obj (CommAlgCat.of k (BdR θ ξ))}
    (h : (QuotientGroup.mk g : BdRAffineGrassmannian G θ ξ) = QuotientGroup.mk g') :
    (QuotientGroup.mk ((G.map (CommAlgCat.ofHom (bdRMap f hf))).hom g) :
      BdRAffineGrassmannian G θ' ξ') =
      QuotientGroup.mk ((G.map (CommAlgCat.ofHom (bdRMap f hf))).hom g') := by
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.1 (QuotientGroup.eq.1 h)
  refine QuotientGroup.eq.2 ⟨(G.map (CommAlgCat.ofHom f)).hom b, ?_⟩
  have hsq : bdRPlusToBdR k θ ξ ≫ CommAlgCat.ofHom (bdRMap f hf) =
      CommAlgCat.ofHom f ≫ bdRPlusToBdR k θ' ξ' :=
    CommAlgCat.hom_ext (AlgHom.ext fun y => bdRMap_algebraMap k f hf y)
  rw [← map_inv, ← map_mul, ← hb, ← GrpCat.comp_apply, ← GrpCat.comp_apply, ← G.map_comp,
    ← G.map_comp, hsq]

section Relative

variable {k} (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) {A A' C C' : Type} [CommRing A] [CommRing A']
  [CommRing C] [CommRing C'] [Algebra k A] [Algebra k A'] {θ : A →+* C} {θ' : A' →+* C'} {ξ : A}
  {ξ' : A'} (f : BdRPlus θ →ₐ[k] BdRPlus θ') (hf : f (algebraMap A _ ξ) = algebraMap A' _ ξ')
  (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
  {g : G.obj (CommAlgCat.of k (BdR θ ξ))}
  (h : (G.map (CommAlgCat.ofHom (bdRMap f hf))).hom g =
    (μ.app (CommAlgCat.of k (BdR θ' ξ'))).hom (xiUnit k θ' ξ'))

include h

/-- If `g` is `µ(ξ)` at a point, the class of `g⁻¹` has the relative position `µ` there. -/
theorem mk_inv_mem_schubertLocus_of_map_eq :
    (QuotientGroup.mk g⁻¹ : BdRAffineGrassmannian G θ ξ) ∈
      schubertLocus G μ (fun _ : PUnit => f) fun _ => hf := by
  intro _ g' hg
  rw [mk_map_bdRMap_eq k G f hf hg, map_inv, h]
  exact ⟨1, congrArg QuotientGroup.mk (by rw [map_one, one_mul])⟩

end Relative

/-- If `g` is `µ(ξ)` at the point `x` and the class of `g⁻¹` has the relative position `ν` at every
point, the class of `µ(ξ)⁻¹` lies in the Schubert cell of `ν`. -/
theorem mk_inv_mem_schubertCell_of_map_eq {k : Type} [Field k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    {A A' C C' X : Type} [CommRing A] [CommRing A'] [CommRing C] [CommRing C'] [Algebra k A]
    [Algebra k A'] {θ : A →+* C} {θ' : A' →+* C'} {ξ : A} {ξ' : A'}
    (f : X → BdRPlus θ →ₐ[k] BdRPlus θ') (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap A' _ ξ')
    (μ ν : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    {g : G.obj (CommAlgCat.of k (BdR θ ξ))} (x : X)
    (h : (G.map (CommAlgCat.ofHom (bdRMap (f x) (hf x)))).hom g =
      (μ.app (CommAlgCat.of k (BdR θ' ξ'))).hom (xiUnit k θ' ξ'))
    (hg : (QuotientGroup.mk g⁻¹ : BdRAffineGrassmannian G θ ξ) ∈ schubertLocus G ν f hf) :
    (QuotientGroup.mk ((μ.app (CommAlgCat.of k (BdR θ' ξ'))).hom (xiUnit k θ' ξ'))⁻¹ :
      BdRAffineGrassmannian G θ' ξ') ∈ schubertCell G θ' ξ' ν := by
  rw [← h, ← map_inv]
  exact hg x _ rfl

/-- `Gr_{G,µ}` is tested at each point on its own. -/
theorem mem_schubertLocus_iff_forall_unit {k : Type} [Field k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    {A A' C C' X : Type} [CommRing A] [CommRing A'] [CommRing C] [CommRing C'] [Algebra k A]
    [Algebra k A'] {θ : A →+* C} {θ' : A' →+* C'} {ξ : A} {ξ' : A'}
    (f : X → BdRPlus θ →ₐ[k] BdRPlus θ') (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap A' _ ξ')
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    (y : BdRAffineGrassmannian G θ ξ) :
    y ∈ schubertLocus G μ f hf ↔
      ∀ x, y ∈ schubertLocus G μ (fun _ : PUnit => f x) fun _ => hf x :=
  ⟨fun h x _ => h x, fun h x => h x PUnit.unit⟩

open Classical in
theorem bdRMap_unitAt (σ τ : Γ) :
    bdRMap (restrict k Γ σ) (restrict_equation k Γ σ) (unitAt k Γ τ) =
      algebraMap (BdRPlus (pointMap k)) (BdR (pointMap k) PowerSeries.X)
        (algebraMap _ _ ((Pi.mulSingle τ PowerSeries.X : Γ → PowerSeries k) σ)) :=
  (bdRMap_algebraMap k _ _ _).trans (congrArg _ (restrict_algebraMap k Γ σ _))

/-- At the point `σ` the loop `diagonalLoop` is the coordinate cocharacter `σ` at the equation. -/
theorem map_diagonalLoop (σ : Γ) :
    ((torus k Γ).map (CommAlgCat.ofHom
      (bdRMap (restrict k Γ σ) (restrict_equation k Γ σ)))).hom (diagonalLoop k Γ) =
      ((coordinate k Γ σ).app (CommAlgCat.of k (BdR (pointMap k) PowerSeries.X))).hom
        (xiUnit k (pointMap k) PowerSeries.X) := by
  classical
  refine funext fun τ => Units.ext ?_
  change Algebra.TensorProduct.map (AlgHom.id k k) _ ((1 : k) ⊗ₜ (unitAt k Γ τ).1) =
    ((Pi.mulSingle σ (xiUnit k (pointMap k) PowerSeries.X) : Γ → _) τ).1
  rw [Algebra.TensorProduct.map_tmul, map_one]
  refine (congrArg _ (bdRMap_unitAt k Γ σ τ)).trans ?_
  by_cases h : σ = τ
  · subst h
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    rfl
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne (Ne.symm h), map_one, map_one]
    rfl

/-- The inverse of the equation is not in the image of `B_dR⁺`: `T` has a pole at the point. -/
theorem equation_mul_ne_one (v : BdRPlus (pointMap k)) :
    algebraMap (BdRPlus (pointMap k)) (BdR (pointMap k) PowerSeries.X)
      (algebraMap _ _ (PowerSeries.X : PowerSeries k) * v) ≠ 1 := by
  intro h
  rw [← map_one (algebraMap (BdRPlus (pointMap k)) (BdR (pointMap k) PowerSeries.X)),
    IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap _ (BdRPlus (pointMap k))
      (PowerSeries.X : PowerSeries k)))] at h
  obtain ⟨⟨_, n, rfl⟩, h⟩ := h
  have hX : Ideal.span {(PowerSeries.X : PowerSeries k)} = RingHom.ker (pointMap k) := by
    ext a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (pointMap k)) (n + 1) v)
  have h' := congrArg (AdicCompletion.evalₐ (RingHom.ker (pointMap k)) (n + 1)) h
  simp only [map_mul, map_pow, mul_one, ← hw, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq] at h'
  rw [← map_mul, ← map_pow, ← map_mul, Ideal.Quotient.eq, ← hX, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← mul_assoc, ← pow_succ] at h'
  exact absurd ((dvd_sub_right (dvd_mul_right _ w)).1 h') fun hd => by
    simpa using (PowerSeries.X_pow_dvd_iff.1 hd) n n.lt_succ_self

/-- The points of the coordinate cocharacters `σ ≠ τ` lie in different Schubert cells. -/
theorem coordinate_notMem_schubertCell {σ τ : Γ} (h : σ ≠ τ) :
    (QuotientGroup.mk
      (((coordinate k Γ σ).app (CommAlgCat.of k (BdR (pointMap k) PowerSeries.X))).hom
        (xiUnit k (pointMap k) PowerSeries.X))⁻¹ :
      BdRAffineGrassmannian (torus k Γ) (pointMap k) PowerSeries.X) ∉
      schubertCell (torus k Γ) (pointMap k) PowerSeries.X (coordinate k Γ τ) := by
  classical
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.1 (QuotientGroup.eq.1 ha)
  let B := BdR (pointMap k) PowerSeries.X
  let i : BdRPlus (pointMap k) →ₐ[k] B := IsScalarTower.toAlgHom k _ _
  let ψ : (k ⊗[k] BdRPlus (pointMap k))ˣ →* (k ⊗[k] B)ˣ :=
    Units.map (Algebra.TensorProduct.map (AlgHom.id k k) i : k ⊗[k] BdRPlus (pointMap k) →* _)
  let x : (k ⊗[k] B)ˣ := xiUnit k (pointMap k) PowerSeries.X
  obtain ⟨u, v, key⟩ : ∃ u v : (k ⊗[k] BdRPlus (pointMap k))ˣ,
      ψ v = (ψ u * (Pi.mulSingle (M := fun _ : Γ => (k ⊗[k] B)ˣ) τ x σ)⁻¹)⁻¹ *
        (Pi.mulSingle (M := fun _ : Γ => (k ⊗[k] B)ˣ) σ x σ)⁻¹ := ⟨a σ, b σ, congrFun hb σ⟩
  rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_same, inv_one, mul_one, eq_mul_inv_iff_mul_eq,
    eq_inv_iff_mul_eq_one] at key
  have hlid (w : k ⊗[k] BdRPlus (pointMap k)) :
      Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map (AlgHom.id k k) i w) =
        i (Algebra.TensorProduct.lid k _ w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c y => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lid_tmul, map_smul]
    | add y z hy hz => simp only [map_add, hy, hz]
  have h1 : Algebra.TensorProduct.lid k B (ψ v).1 * Algebra.TensorProduct.lid k B x.1 *
      Algebra.TensorProduct.lid k B (ψ u).1 = 1 := by
    rw [← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, key, Units.val_one, map_one]
  refine equation_mul_ne_one k (Algebra.TensorProduct.lid k _ v.1 *
    Algebra.TensorProduct.lid k _ u.1) (Eq.trans ?_ h1)
  have hx : Algebra.TensorProduct.lid k B x.1 =
      i (algebraMap _ _ (PowerSeries.X : PowerSeries k)) :=
    (Algebra.TensorProduct.lid_tmul ..).trans (one_smul _ _)
  rw [hx]
  change i _ = _ * _ * _
  rw [map_mul, map_mul, ← hlid, ← hlid, ← mul_assoc]
  exact congrArg (· * _) (mul_comm _ _)

/-- At the point `σ` the class of `diagonalLoop⁻¹` has the relative position `σ`. -/
theorem diagonalLoop_mem_schubertLocus (σ : Γ) :
    (QuotientGroup.mk (diagonalLoop k Γ)⁻¹ :
      BdRAffineGrassmannian (torus k Γ) (baseMap k Γ) (equation k Γ)) ∈
      schubertLocus (torus k Γ) (coordinate k Γ σ) (fun _ : PUnit => restrict k Γ σ)
        fun _ => restrict_equation k Γ σ :=
  mk_inv_mem_schubertLocus_of_map_eq _ _ _ _ (map_diagonalLoop k Γ σ)

/-- Over the whole base the class of `diagonalLoop⁻¹` has no constant relative position, unless `Γ`
is trivial. -/
theorem diagonalLoop_notMem_schubertLocus [Nontrivial Γ] (τ : Γ) :
    (QuotientGroup.mk (diagonalLoop k Γ)⁻¹ :
      BdRAffineGrassmannian (torus k Γ) (baseMap k Γ) (equation k Γ)) ∉
      schubertLocus (torus k Γ) (coordinate k Γ τ) (restrict k Γ) (restrict_equation k Γ) := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_ne τ
  exact coordinate_notMem_schubertCell k Γ hσ
    (mk_inv_mem_schubertCell_of_map_eq _ _ _ _ _ σ (map_diagonalLoop k Γ σ) h)

end ComplementaryLemmas.GaloisOrbit
