import Canon.Lemmas.DerivedGeometry.RanContractible.GlobalRoots
import Canon.Lemmas.DerivedGeometry.RanContractible.HorizontalElements
import Canon.Lemmas.DerivedGeometry.RanContractible.Products

/-!
# Constant families on the finite subsets of the reduced points of a connected scheme

Let `X` be geometrically connected, separated and of finite type over a field of characteristic
zero. For an additive functor the natural families over the points of `X` in reduced quotients are
constant: on an affine cover they lie in the kernel of the differences of the two maps to the first
neighbourhoods of the diagonal and of the restrictions to intersections, and this kernel is `k`.
Hence the same holds for non-empty finite subsets of such points, and their derived limit vanishes
in positive degrees.

## Main results

* `DerivedGeometry.RanContractible.hasConstantFamilies_reducedPoints`: single points.
* `DerivedGeometry.RanContractible.hasConstantFamilies_ran`: finite subsets of points.
* `DerivedGeometry.RanContractible.subsingleton_cohomology_ran`: vanishing of the derived limit.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

/-- The reduced quotient as a finitely generated algebra. -/
def reduced (A : Algebras k) : Algebras k :=
  ⟨(reduction k).obj A,
    have : Algebra.FiniteType k A.1 := A.2
    .of_surjective (Ideal.Quotient.mkₐ k (nilradical A.1)) Ideal.Quotient.mk_surjective⟩

/-- The projection to the reduced quotient. -/
def toReduced (A : Algebras k) : A ⟶ reduced A :=
  ObjectProperty.homMk (toReduction A)

/-- The map of reduced quotients. -/
def reducedMap {A B : Algebras k} (f : A ⟶ B) : reduced A ⟶ reduced B :=
  ObjectProperty.homMk ((reduction k).map f)

/-- The projection to the reduced quotient is natural. -/
theorem toReduced_naturality {A B : Algebras k} (f : A ⟶ B) :
    toReduced A ≫ reducedMap f = f ≫ toReduced B :=
  ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

instance (A : Algebras k) : IsReduced (reduced A).1 :=
  ReducedPoints.isReduced_quotient_nilradical

/-- Algebra maps with nilpotent differences act equally on families on reduced points. -/
theorem map_eq_map_of_isNilpotent_sub {H : CommAlgCat.{u} k ⥤ Type u}
    {Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}} {W : ModuleCat.{u + 1} k}
    {q : ∀ a : Points (reduction k ⋙ H), Φ.obj ((coeff.obj W).obj a.1)}
    (hq : ∀ {a a' : Points (reduction k ⋙ H)} (f : a ⟶ a'),
      Φ.map ((coeff.obj W).map f.1) (q a) = q a')
    (a : Points (reduction k ⋙ H)) {B : Algebras k} (f g : a.1 ⟶ B)
    (h : ∀ x, IsNilpotent (f.hom.hom x - g.hom.hom x)) :
    Φ.map ((coeff.obj W).map f) (q a) = Φ.map ((coeff.obj W).map g) (q a) := by
  have e : (reduction k).map f = (reduction k).map g :=
    CommAlgCat.hom_ext (ReducedPoints.comp_mk_injective
      (AlgHom.ext fun x => Ideal.Quotient.eq.2 (mem_nilradical.2 (h x))))
  let b := Functor.elementsMk (reduction k ⋙ H) B ((reduction k ⋙ H).map f a.2)
  let f' : a ⟶ b := ⟨f, rfl⟩
  let g' : a ⟶ b := ⟨g, congr(H.map $e.symm a.2)⟩
  exact (hq f').trans (hq g').symm

/-- Successive maps of algebras act as their composite. -/
theorem map_coeff_map {Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}} {W : ModuleCat.{u + 1} k}
    {A B C : Algebras k} (f : A ⟶ B) (g : B ⟶ C) (x : Φ.obj ((coeff.obj W).obj A)) :
    Φ.map ((coeff.obj W).map g) (Φ.map ((coeff.obj W).map f) x) =
      Φ.map ((coeff.obj W).map (f ≫ g)) x := by
  rw [Functor.map_comp, Φ.map_comp, ConcreteCategory.comp_apply]

/-- The first infinitesimal neighbourhood of the diagonal. -/
def diagonalNbhd (A : Algebras k) : Algebras k :=
  ⟨CommAlgCat.of k ((A.1 ⊗[k] A.1) ⧸ KaehlerDifferential.ideal k A.1 ^ 2),
    have : Algebra.FiniteType k A.1 := A.2
    Algebra.FiniteType.trans (S := A.1) inferInstance inferInstance⟩

/-- The first projection of the neighbourhood of the diagonal. -/
def diagonalLeft (A : Algebras k) : A ⟶ diagonalNbhd A :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    ((Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeLeft))

/-- The second projection of the neighbourhood of the diagonal. -/
def diagonalRight (A : Algebras k) : A ⟶ diagonalNbhd A :=
  ObjectProperty.homMk (CommAlgCat.ofHom
    ((Ideal.Quotient.mkₐ k _).comp Algebra.TensorProduct.includeRight))

/-- A family on reduced points takes one value along the two projections of the neighbourhood of
the diagonal. -/
theorem map_diagonalRight_eq {H : CommAlgCat.{u} k ⥤ Type u}
    {Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}} {W : ModuleCat.{u + 1} k}
    {q : ∀ a : Points (reduction k ⋙ H), Φ.obj ((coeff.obj W).obj a.1)}
    (hq : ∀ {a a' : Points (reduction k ⋙ H)} (f : a ⟶ a'),
      Φ.map ((coeff.obj W).map f.1) (q a) = q a')
    (a : Points (reduction k ⋙ H)) :
    Φ.map ((coeff.obj W).map (diagonalRight (reduced a.1)))
        (Φ.map ((coeff.obj W).map (toReduced a.1)) (q a)) =
      Φ.map ((coeff.obj W).map (diagonalLeft (reduced a.1)))
        (Φ.map ((coeff.obj W).map (toReduced a.1)) (q a)) := by
  refine (map_coeff_map _ _ _).trans (Eq.trans ?_ (map_coeff_map _ _ _).symm)
  refine map_eq_map_of_isNilpotent_sub hq a _ _ fun x => ⟨2, ?_⟩
  let x' : (reduced a.1).1 := (toReduced a.1).hom.hom x
  change (Ideal.Quotient.mk _ ((1 : (reduced a.1).1) ⊗ₜ[k] x') -
    Ideal.Quotient.mk _ (x' ⊗ₜ[k] (1 : (reduced a.1).1))) ^ 2 = 0
  refine ((congrArg (· ^ 2) (map_sub (Ideal.Quotient.mk _) _ _).symm).trans
    (map_pow (Ideal.Quotient.mk _) _ 2).symm).trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
  exact Ideal.pow_mem_pow (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k x') 2

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]

/-- The reduced point of an affine open. -/
def chartPoint {U : X.left.Opens} (hU : IsAffineOpen U) : Points (reducedPoints X) :=
  Functor.elementsMk _ (piece X hU) ((redPoint X).app _ (piecePoint X hU))

/-- A family on reduced points is carried by restriction between affine opens. -/
theorem map_pieceRes_family {Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}}
    {W : ModuleCat.{u + 1} k} {q : ∀ a : Points (reducedPoints X), Φ.obj ((coeff.obj W).obj a.1)}
    (hq : ∀ {a a' : Points (reducedPoints X)} (f : a ⟶ a'),
      Φ.map ((coeff.obj W).map f.1) (q a) = q a')
    {U V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ U) :
    Φ.map ((coeff.obj W).map (pieceRes X hU hV e)) (q (chartPoint X hU)) = q (chartPoint X hV) :=
  hq (⟨pieceRes X hU hV e, (NatTrans.naturality_apply (redPoint X) _ _).symm.trans
    (congrArg _ (map_pieceRes_piecePoint X hU hV e))⟩ : chartPoint X hU ⟶ chartPoint X hV)

variable [CharZero k] [GeometricallyConnected X.hom]

/-- A tuple in the reduced functions of an affine cover which is horizontal and agrees on
intersections is a constant. -/
theorem exists_eq_algebraMap_of_horizontal {ι : Type u} [Finite ι] (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ p, ∃ i, p ∈ U i)
    (hUU : ∀ i j, IsAffineOpen (U i ⊓ U j)) (x : ∀ i, (reduced (piece X (hU i))).1)
    (hD : ∀ i, KaehlerDifferential.D k _ (x i) = 0)
    (hres : ∀ i j, (reducedMap (pieceRes X (hU i) (hUU i j) inf_le_left)).hom.hom (x i) =
      (reducedMap (pieceRes X (hU j) (hUU i j) inf_le_right)).hom.hom (x j)) :
    ∃ c : k, x = algebraMap k _ c := by
  classical
  cases nonempty_fintype ι
  have hint : ∀ i, IsIntegral k (x i) := fun i => by
    have : Algebra.FiniteType k (reduced (piece X (hU i))).1 := (reduced (piece X (hU i))).2
    have := Algebra.FiniteType.isNoetherianRing k (reduced (piece X (hU i))).1
    exact isIntegral_of_D_eq_zero (hD i)
  have hx : IsIntegral k x := by
    refine ⟨∏ i, minpoly k (x i), Polynomial.monic_prod_of_monic _ _ fun i _ =>
      minpoly.monic (hint i), funext fun j => ?_⟩
    refine ((Polynomial.aeval_algHom_apply (Pi.evalAlgHom k _ j) x _).symm).trans ?_
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (minpoly.aeval k (x j))
  obtain ⟨P, hP, hPx⟩ := exists_separable_aeval_eq_zero hx
  choose r hr hr0 using fun i => exists_root_lift (B := (piece X (hU i)).1) hP (x i)
    ((Polynomial.aeval_algHom_apply (Pi.evalAlgHom k _ i) x P).trans
      ((congrArg (Pi.evalAlgHom k _ i) hPx).trans (map_zero _)))
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_roots X U hU hcov P hP r hr0 fun i j => by
    let fi := (pieceRes X (hU i) (hUU i j) inf_le_left).hom.hom
    let fj := (pieceRes X (hU j) (hUU i j) inf_le_right).hom.hom
    refine eq_of_aeval_eq_zero (B := (piece X (hUU i j)).1) (r := fi (r i)) (s := fj (r j)) hP
      ?_ ?_ ?_
    · rw [← mem_nilradical, ← Ideal.Quotient.eq]
      have h := hres i j
      rw [← hr i, ← hr j] at h
      exact h
    · rw [Polynomial.aeval_algHom_apply, hr0, map_zero]
    · rw [Polynomial.aeval_algHom_apply, hr0, map_zero]
  refine ⟨c, funext fun i => ?_⟩
  rw [← hr i, hc i, Pi.algebraMap_apply]
  rfl

/-- A family on reduced points is constant on a finite affine cover. -/
theorem exists_eq_unit_of_cover {ι : Type u} [Finite ι] (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ p, ∃ i, p ∈ U i)
    (hUU : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}) [Φ.Additive] (W : ModuleCat.{u + 1} k)
    (q : ∀ a : Points (reducedPoints X), Φ.obj ((coeff.obj W).obj a.1))
    (hq : ∀ {a a' : Points (reducedPoints X)} (f : a ⟶ a'),
      Φ.map ((coeff.obj W).map f.1) (q a) = q a') :
    ∃ c : Φ.obj W, ∀ i, Φ.map ((coeff.obj W).map (toReduced (piece X (hU i))))
      (q (chartPoint X (hU i))) = Φ.map (unit _ W) c := by
  classical
  cases nonempty_fintype ι
  let F := tensorWith W ⋙ Φ
  let R : ι → Type u := fun i => (reduced (piece X (hU i))).1
  let gR : ∀ i, F.obj (ModuleCat.of k (R i)) := fun i =>
    Φ.map ((coeff.obj W).map (toReduced (piece X (hU i)))) (q (chartPoint X (hU i)))
  let e : F.obj (ModuleCat.of k (∀ i, R i)) :=
    ∑ i, F.map (ModuleCat.ofHom (LinearMap.single k R i)) (gR i)
  have he : ∀ j, F.map (ModuleCat.ofHom (LinearMap.proj (R := k) (φ := R) j)) e = gR j := by
    intro j
    simp only [e, map_sum, ← ConcreteCategory.comp_apply, ← F.map_comp, ← ModuleCat.ofHom_comp]
    rw [Finset.sum_eq_single j]
    · rw [LinearMap.proj_comp_single_same, ModuleCat.ofHom_id, F.map_id, ConcreteCategory.id_apply]
    · intro i _ hij
      rw [LinearMap.proj_comp_single_ne k R j i hij.symm]
      change F.map (0 : ModuleCat.of k (R i) ⟶ ModuleCat.of k (R j)) (gR i) = 0
      simp
    · exact fun h => absurd (Finset.mem_univ j) h
  have hcomp : ∀ {V : Type u} [AddCommGroup V] [Module k V] i (f : R i →ₗ[k] V),
      F.map (ModuleCat.ofHom (f ∘ₗ LinearMap.proj i)) e = F.map (ModuleCat.ofHom f) (gR i) :=
    fun i f => by rw [ModuleCat.ofHom_comp, F.map_comp, ConcreteCategory.comp_apply, he]
  let C : ι → Type u := fun i => (diagonalNbhd (reduced (piece X (hU i)))).1
  let θl : ∀ i, R i →ₐ[k] C i := fun i => (diagonalLeft (reduced (piece X (hU i)))).hom.hom
  let θr : ∀ i, R i →ₐ[k] C i := fun i => (diagonalRight (reduced (piece X (hU i)))).hom.hom
  let S : ι × ι → Type u := fun p => (reduced (piece X (hUU p.1 p.2))).1
  let ρl : ∀ p : ι × ι, R p.1 →ₐ[k] S p := fun p =>
    (reducedMap (pieceRes X (hU p.1) (hUU p.1 p.2) inf_le_left)).hom.hom
  let ρr : ∀ p : ι × ι, R p.2 →ₐ[k] S p := fun p =>
    (reducedMap (pieceRes X (hU p.2) (hUU p.1 p.2) inf_le_right)).hom.hom
  let D₁ : (∀ i, R i) →ₗ[k] ∀ i, C i := LinearMap.pi fun i =>
    ((θr i).toLinearMap - (θl i).toLinearMap) ∘ₗ LinearMap.proj i
  let D₂ : (∀ i, R i) →ₗ[k] ∀ p, S p := LinearMap.pi fun p =>
    (ρl p).toLinearMap ∘ₗ LinearMap.proj p.1 - (ρr p).toLinearMap ∘ₗ LinearMap.proj p.2
  have hθ : ∀ i, F.map (ModuleCat.ofHom (θr i).toLinearMap) (gR i) =
      F.map (ModuleCat.ofHom (θl i).toLinearMap) (gR i) := fun i =>
    map_diagonalRight_eq hq (chartPoint X (hU i))
  have hρ : ∀ p : ι × ι, F.map (ModuleCat.ofHom (ρl p).toLinearMap) (gR p.1) =
      F.map (ModuleCat.ofHom (ρr p).toLinearMap) (gR p.2) := by
    intro p
    have h : ∀ (i : ι) (e : U p.1 ⊓ U p.2 ≤ U i),
        Φ.map ((coeff.obj W).map (reducedMap (pieceRes X (hU i) (hUU p.1 p.2) e)))
          (Φ.map ((coeff.obj W).map (toReduced _)) (q (chartPoint X (hU i)))) =
        Φ.map ((coeff.obj W).map (toReduced _)) (q (chartPoint X (hUU p.1 p.2))) := fun i e =>
      (map_coeff_map _ _ _).trans ((congrArg (fun f => Φ.map ((coeff.obj W).map f) _)
        (toReduced_naturality _)).trans ((map_coeff_map _ _ _).symm.trans
          (congrArg _ (map_pieceRes_family X hq _ _ e))))
    exact (h p.1 inf_le_left).trans (h p.2 inf_le_right).symm
  have h₁ : F.map (ModuleCat.ofHom D₁) e = 0 := by
    refine map_eq_of_forall F (fun i => LinearMap.proj (R := k) (φ := C) i)
      (fun v hv => funext hv) fun i => ?_
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← ModuleCat.ofHom_comp, map_zero,
      LinearMap.proj_pi, hcomp]
    rw [show ModuleCat.ofHom ((θr i).toLinearMap - (θl i).toLinearMap) =
      ModuleCat.ofHom (θr i).toLinearMap - ModuleCat.ofHom (θl i).toLinearMap from rfl, F.map_sub]
    exact sub_eq_zero.2 (hθ i)
  have h₂ : F.map (ModuleCat.ofHom D₂) e = 0 := by
    refine map_eq_of_forall F (fun p => LinearMap.proj (R := k) (φ := S) p)
      (fun v hv => funext hv) fun p => ?_
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← ModuleCat.ofHom_comp, map_zero,
      LinearMap.proj_pi]
    rw [show ModuleCat.ofHom ((ρl p).toLinearMap ∘ₗ LinearMap.proj (R := k) (φ := R) p.1 -
        (ρr p).toLinearMap ∘ₗ LinearMap.proj p.2) =
      ModuleCat.ofHom ((ρl p).toLinearMap ∘ₗ LinearMap.proj p.1) -
        ModuleCat.ofHom ((ρr p).toLinearMap ∘ₗ LinearMap.proj p.2) from rfl, F.map_sub]
    exact sub_eq_zero.2 ((hcomp p.1 _).trans ((hρ p).trans (hcomp p.2 _).symm))
  have hD : F.map (ModuleCat.ofHom (D₁.prod D₂)) e = 0 := by
    have hsum : ModuleCat.ofHom (D₁.prod D₂) =
        ModuleCat.ofHom (LinearMap.inl k _ _ ∘ₗ D₁) + ModuleCat.ofHom (LinearMap.inr k _ _ ∘ₗ D₂) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hsum, F.map_add]
    change F.map _ e + F.map _ e = 0
    rw [ModuleCat.ofHom_comp, ModuleCat.ofHom_comp, F.map_comp, F.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁, h₂, map_zero, map_zero,
      add_zero]
  obtain ⟨c', hc'⟩ := exists_map_kerSubtype_eq F (D₁.prod D₂) hD
  have hker : ∀ v : LinearMap.ker (D₁.prod D₂),
      (v : ∀ i, R i) ∈ LinearMap.range (Algebra.linearMap k (∀ i, R i)) := by
    rintro ⟨v, hv⟩
    obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hv)
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_horizontal X U hU hcov hUU v
      (fun i => D_eq_zero_of_mk_one_tmul_eq (sub_eq_zero.1 (congrFun hv₁ i)))
      (fun i j => sub_eq_zero.1 (congrFun hv₂ (i, j)))
    exact ⟨c, hc.symm⟩
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property
    (Algebra.linearMap k (∀ i, R i)).rangeRestrict
    ((LinearMap.ker (D₁.prod D₂)).subtype.codRestrict _ hker) (LinearMap.surjective_rangeRestrict _)
  have hψ' : (LinearMap.ker (D₁.prod D₂)).subtype = Algebra.linearMap k (∀ i, R i) ∘ₗ ψ :=
    LinearMap.ext fun v => (congrArg Subtype.val (LinearMap.congr_fun hψ v)).symm
  refine ⟨Φ.map (ModuleCat.ofHom (TensorProduct.lid k W).toLinearMap)
    (F.map (ModuleCat.ofHom ψ) c'), fun i => ?_⟩
  change gR i = _
  rw [← he i, ← hc', hψ']
  let L : LinearMap.ker (D₁.prod D₂) →ₗ[k] R i :=
    LinearMap.proj i ∘ₗ (Algebra.linearMap k (∀ i, R i) ∘ₗ ψ)
  have key : (tensorWith W).map (ModuleCat.ofHom L) =
      (tensorWith W).map (ModuleCat.ofHom ψ) ≫
        ModuleCat.ofHom (TensorProduct.lid k W).toLinearMap ≫
          unit (reduced (piece X (hU i))) W := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun v w => ?_)
    change algebraMap k (R i) (ψ v) ⊗ₜ[k] w = (1 : R i) ⊗ₜ[k] (ψ v • w)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have h := congr($(congrArg (fun f => Φ.map f) key) c')
  have h2 : ∀ {P₁ P₂ P₃ P₄ : ModuleCat.{u + 1} k} (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) (g' : P₃ ⟶ P₄) z,
      Φ.map (f ≫ g ≫ g') z = Φ.map g' (Φ.map g (Φ.map f z)) := fun f g g' z => by
    rw [Φ.map_comp, Φ.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  refine Eq.trans ?_ (h.trans (h2 _ _ _ _))
  change _ = F.map (ModuleCat.ofHom (LinearMap.proj i ∘ₗ (Algebra.linearMap k (∀ i, R i) ∘ₗ ψ))) c'
  refine Eq.trans ?_ (congrArg (fun f => F.map f c') (ModuleCat.ofHom_comp _ _).symm)
  exact ((ConcreteCategory.comp_apply _ _ _).symm.trans
    (congr($((F.map_comp _ _).symm) c')))

variable [IsSeparated X.hom] [QuasiCompact X.hom]

/-- Natural families on the points in reduced quotients of a geometrically connected separated
scheme of finite type are constant. -/
theorem hasConstantFamilies_reducedPoints : HasConstantFamilies (reducedPoints X) := by
  intro Φ hΦ W q hq
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  obtain ⟨s, hs, hs'⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.left.Opens))).1
    (by simpa using isCompact_univ)
  have := hs.to_subtype
  let U : s → X.left.Opens := fun i => i.1.1
  have hcov : ∀ p, ∃ i, p ∈ U i := fun p => by
    have hp : p ∈ (⊤ : X.left.Opens) := trivial
    rw [hs'] at hp
    simp only [Opens.mem_iSup] at hp
    obtain ⟨V, hV, hpV⟩ := hp
    exact ⟨⟨V, hV⟩, hpV⟩
  obtain ⟨c, hc⟩ := exists_eq_unit_of_cover X U (fun i => i.1.2) hcov
    (fun i j => i.1.2.inf j.1.2) Φ W q hq
  refine ⟨c, eq_unit_of_forall_isDomain _ Φ W q hq c fun a ha => ?_⟩
  have hbij : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical a.1.1)) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
      (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)).eq_zero,
      Ideal.Quotient.mk_surjective⟩
  let ι' : (reduction k).obj a.1 ⟶ a.1.1 :=
    CommAlgCat.ofHom (AlgEquiv.ofBijective _ hbij).symm.toAlgHom
  let x : (algebraPoints X).obj a.1 := ((Scheme.schemePoints (.of k)).obj X).map ι' a.2
  have hx : (redPoint X).app a.1 x = a.2 := by
    change ((Scheme.schemePoints (.of k)).obj X).map (toReduction a.1)
      (((Scheme.schemePoints (.of k)).obj X).map ι' a.2) = a.2
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have : ι' ≫ toReduction a.1 = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun y => (AlgEquiv.ofBijective _ hbij).apply_symm_apply y)
    rw [this]
    exact Functor.map_id_apply _ _ _
  obtain ⟨B, l, i, θ, hB, hl, hθ⟩ := exists_away_factor X U (fun i => i.1.2) hcov a.1 x
  refine map_injective (tensorWith W ⋙ Φ) (f := l.hom.hom.toLinearMap) hl ?_
  change Φ.map ((coeff.obj W).map l) _ = Φ.map ((coeff.obj W).map l) _
  let b := Functor.elementsMk (reducedPoints X) B ((reducedPoints X).map l a.2)
  have hla : Φ.map ((coeff.obj W).map l) (q a) = q b := hq (⟨l, rfl⟩ : a ⟶ b)
  let g : chartPoint X i.1.2 ⟶ b := ⟨θ, by
    refine ((NatTrans.naturality_apply (redPoint X) θ _).symm.trans (congrArg _ hθ)).trans ?_
    rw [NatTrans.naturality_apply, hx]⟩
  let θ' : reduced (piece X i.1.2) ⟶ B := ObjectProperty.homMk (CommAlgCat.ofHom
    (Ideal.Quotient.liftₐ _ θ.hom.hom fun _ h => ReducedPoints.map_eq_zero_of_mem_nilradical _ h))
  have hθ' : θ = toReduced _ ≫ θ' :=
    ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  rw [hla, ← hq g, ← ConcreteCategory.comp_apply, ← Φ.map_comp, unit_naturality]
  change Φ.map ((coeff.obj W).map θ) _ = _
  refine ((congrArg (fun f => Φ.map ((coeff.obj W).map f) _) hθ').trans
    (map_coeff_map _ _ _).symm).trans ?_
  refine (congrArg (Φ.map ((coeff.obj W).map θ')) (hc i)).trans ?_
  rw [← ConcreteCategory.comp_apply, ← Φ.map_comp, unit_naturality]

omit [CharZero k] [IsSeparated X.hom] [QuasiCompact X.hom] in
/-- A geometrically connected scheme of finite type has a reduced point in a nontrivial algebra. -/
theorem exists_nontrivial_point : ∃ a : Points (reducedPoints X), Nontrivial a.1.1 := by
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  obtain ⟨p⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := p) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  exact ⟨chartPoint X hU, show Nontrivial Γ(X.left, U) from inferInstance⟩

/-- Natural families on the non-empty finite subsets of the points in reduced quotients of a
geometrically connected separated scheme of finite type are constant. -/
theorem hasConstantFamilies_ran : HasConstantFamilies (finiteSubsets (reducedPoints X)) := by
  obtain ⟨p, hp⟩ := exists_nontrivial_point X
  exact hasConstantFamilies_finiteSubsets (hasConstantFamilies_reducedPoints X) p

omit [CharZero k] [IsSeparated X.hom] [QuasiCompact X.hom] in
/-- A finite subset of reduced points in a nontrivial algebra exists. -/
theorem exists_nontrivial_finiteSubset :
    ∃ a : Points (finiteSubsets (reducedPoints X)), Nontrivial a.1.1 := by
  obtain ⟨p, hp⟩ := exists_nontrivial_point X
  exact ⟨Functor.elementsMk _ p.1 ⟨{p.2}, Set.finite_singleton _, ⟨_, rfl⟩⟩, hp⟩

/-- The derived limit of `A ⊗ W` over the finite subsets of reduced points vanishes in positive
degrees. -/
theorem subsingleton_cohomology_ran (W : ModuleCat.{u + 1} k) (d : ℕ) :
    Subsingleton (Cohomology (finiteSubsets (reducedPoints X)) W (d + 1)) := by
  obtain ⟨a, ha⟩ := exists_nontrivial_finiteSubset X
  exact subsingleton_cohomology (hasConstantFamilies_ran X) a (union _) (union_idem _)
    (union_comm _) (union_absorb _) W d

end DerivedGeometry.RanContractible
