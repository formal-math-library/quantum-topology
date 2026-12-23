/-
The simply connected cover of a semisimple group in characteristic zero is unique.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.AffineGroupScheme.Smoothness
import Canon.Lemmas.ComplementaryLemmas.Shimura.IdentityComponent
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups.Representable

/-!
# Uniqueness of the simply connected cover

Let `H → G` and `H' → G` be central isogenies of affine algebraic groups over a field of
characteristic zero, with `H` and `H'` simply connected. The identity component `F` of the fibre
product `H ×_G H'` is smooth and connected, and `F → H` and `F → H'` are central isogenies, so they
are isomorphisms. Hence `H` and `H'` are isomorphic over `G`.

## Main results

* `ComplementaryLemmas.SimplyConnectedCover.isCentralIsogeny`: central isogenies from a subgroup of a fibre
  product.
* `ComplementaryLemmas.SimplyConnectedCover.exists_common`: a common connected cover.
* `ComplementaryLemmas.SimplyConnectedCover.exists_iso`: the simply connected cover is unique.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme Coalgebra
  DerivedGeometry HopfAlgebra TensorProduct WithConv SatakeTheory.DerivedFoundations

universe u

noncomputable section

namespace ComplementaryLemmas.SimplyConnectedCover

variable {K : Type u} [Field K]

/-- The Hopf algebra `D` corepresents the group `Spec D`. -/
def corepresentableBy (D : Type u) [CommRing D] [HopfAlgebra K D] :
    (affineGroupFunctor K D ⋙ forget GrpCat).CorepresentableBy (.of K D) where
  homEquiv :=
    { toFun f := Points.ofAlgHom K D f.hom
      invFun g := CommAlgCat.ofHom g.val.ofConv
      left_inv _ := rfl
      right_inv _ := Units.ext rfl }
  homEquiv_comp _ _ := rfl

instance (D : Type u) [CommRing D] [HopfAlgebra K D] :
    (affineGroupFunctor K D ⋙ forget GrpCat).IsCorepresentable :=
  (corepresentableBy D).isCorepresentable

section Precomp

variable {A D : Type u} [CommRing A] [HopfAlgebra K A] [CommRing D] [HopfAlgebra K D]

/-- The homomorphism of groups of a map of Hopf algebras. -/
def precomp (p : A →ₐc[K] D) : affineGroupFunctor K D ⟶ affineGroupFunctor K A where
  app R := GrpCat.ofHom (pointsPrecomp p R)

open MonObj in
/-- Every homomorphism of affine groups comes from a map of Hopf algebras. -/
theorem exists_precomp_eq (φ : affineGroupFunctor K D ⟶ affineGroupFunctor K A) :
    ∃ p : A →ₐc[K] D, precomp p = φ := by
  let ψ : yonedaGrp.obj (.mk (op (CommAlgCat.of K D))) ⟶
      yonedaGrp.obj (.mk (op (CommAlgCat.of K A))) :=
    Functor.whiskerLeft (unopUnop _) ((affineGroupFunctorIso K D).inv ≫ φ ≫
      (affineGroupFunctorIso K A).hom)
  obtain ⟨f, hf⟩ := yonedaGrp.map_surjective ψ
  refine ⟨((commHopfAlgCatEquivCogrpCommAlgCat K).inverse.map f.op).hom, ?_⟩
  refine NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g =>
    (pointsMulEquiv K A R).injective ?_))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op (op R))) (pointsMulEquiv K D R g)
  exact h.trans (congrArg (fun x => pointsMulEquiv K A R ((φ.app R).hom x))
    ((pointsMulEquiv K D R).left_inv g))

end Precomp

section Properties

variable (D : Type u) [CommRing D] [HopfAlgebra K D]

/-- Affine algebraic groups in characteristic zero are smooth. -/
theorem isSmooth [CharZero K] [Algebra.FiniteType K D] : IsSmooth (affineGroupFunctor K D) := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  exact ⟨(SmoothnessExample.finiteType_ringOfFunctions_iff (corepresentableBy D)).2 inferInstance,
    (SmoothnessExample.isGeometricallyReduced_ringOfFunctions_iff (corepresentableBy D)).2
      (isReduced_of_charZero (k := AlgebraicClosure K))⟩

/-- The group `Spec D` is connected if the space `Spec D` is. -/
theorem isConnected [ConnectedSpace (PrimeSpectrum D)] :
    AffineGroupScheme.IsConnected (affineGroupFunctor K D) :=
  (ConnectedExample.spectrumHomeomorph (corepresentableBy D)).surjective.connectedSpace
    (ConnectedExample.spectrumHomeomorph (corepresentableBy D)).continuous

end Properties

/-- Let `F` be a subgroup of a fibre product `H ×_G H'`. If `H' → G` is a central isogeny and `F`
maps onto the geometric points of `H`, then `F → H` is a central isogeny. -/
theorem isCentralIsogeny {F H H' G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {a : F ⟶ H} {b : F ⟶ H'}
    {φ : H ⟶ G} {φ' : H' ⟶ G} (h : a ≫ φ = b ≫ φ') (hφ' : IsCentralIsogeny φ')
    (hinj : ∀ (R : CommAlgCat.{u} K) (x y : F.obj R), (a.app R).hom x = (a.app R).hom y →
      (b.app R).hom x = (b.app R).hom y → x = y)
    (hsurj : Function.Surjective (a.app (.of K (AlgebraicClosure K))).hom) :
    IsCentralIsogeny a := by
  have hker : ∀ (R : CommAlgCat.{u} K) (x : F.obj R), (a.app R).hom x = 1 →
      (b.app R).hom x ∈ (φ'.app R).hom.ker := fun R x hx => by
    have h' := congrArg (fun ψ => (ψ.app R).hom x) h
    change (φ.app R).hom ((a.app R).hom x) = (φ'.app R).hom ((b.app R).hom x) at h'
    rw [MonoidHom.mem_ker, ← h', hx, map_one]
  refine ⟨hsurj, ?_, fun R x hx => ⟨trivial, fun S f y _ => ?_⟩⟩
  · have := hφ'.2.1
    refine Finite.of_injective (fun x : (a.app (.of K (AlgebraicClosure K))).hom.ker =>
      (⟨_, hker _ x.1 x.2⟩ : (φ'.app (.of K (AlgebraicClosure K))).hom.ker)) fun x y hxy => ?_
    exact Subtype.ext (hinj _ _ _ (x.2.trans y.2.symm) (congrArg Subtype.val hxy))
  · have nat : ∀ {X : CommAlgCat.{u} K ⥤ GrpCat.{u}} (c : F ⟶ X),
        (c.app S).hom ((F.map f).hom x) = (X.map f).hom ((c.app R).hom x) := fun c =>
      congrArg (fun ψ => ψ.hom x) (c.naturality f)
    refine hinj S _ _ ?_ ?_
    · rw [map_mul, map_mul, nat, MonoidHom.mem_ker.1 hx, map_one, one_mul, mul_one]
    · rw [map_mul, map_mul, nat]
      exact (hφ'.2.2 R (hker R x hx)).2 S f _ trivial

section Equalizer

variable {B T : Type u} [CommRing B] [HopfAlgebra K B] [CommRing T] [HopfAlgebra K T]

/-- The ideal of the subgroup on which two homomorphisms agree. -/
def equalizerIdeal (p q : B →ₐc[K] T) : Ideal T :=
  Ideal.span (Set.range fun b => p b - q b)

theorem mk_eq_mk (p q : B →ₐc[K] T) (b : B) :
    Ideal.Quotient.mk (equalizerIdeal p q) (p b) = Ideal.Quotient.mk (equalizerIdeal p q) (q b) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨b, rfl⟩)

/-- The subgroup on which two homomorphisms agree is a closed subgroup. -/
theorem isHopfIdeal_equalizerIdeal (p q : B →ₐc[K] T) : (equalizerIdeal p q).IsHopfIdeal K := by
  set J := equalizerIdeal p q with hJ
  have key : ∀ {R : Type u} [CommRing R] [Algebra K R] (D : T →ₐ[K] R), (∀ b, D (p b) = D (q b)) →
      ∀ x ∈ J, D x = 0 := fun D hD x hx => by
    have : J ≤ RingHom.ker D := Ideal.span_le.2 (by
      rintro _ ⟨b, rfl⟩
      exact RingHom.mem_ker.2 (by rw [map_sub, hD, sub_self]))
    exact this hx
  refine { counit_eq_zero := fun x hx => ?_, map_mkQ_comul_eq_zero := fun x hx => ?_,
           antipode_mem := fun x hx => ?_ }
  · exact key (Bialgebra.counitAlgHom K T) (fun b => by simp) x hx
  · refine key ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K J) (Ideal.Quotient.mkₐ K J)).comp
      (Bialgebra.comulAlgHom K T)) (fun b => ?_) x hx
    change Algebra.TensorProduct.map _ _ (comul (R := K) (p b)) =
      Algebra.TensorProduct.map _ _ (comul (R := K) (q b))
    rw [← CoalgHomClass.map_comp_comul_apply p, ← CoalgHomClass.map_comp_comul_apply q]
    induction comul (R := K) b with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => exact congrArg₂ (· ⊗ₜ ·) (mk_eq_mk p q x) (mk_eq_mk p q y)
  · refine Ideal.Quotient.eq_zero_iff_mem.1 (key ((Ideal.Quotient.mkₐ K J).comp
      (antipodeAlgHom K T)) (fun b => ?_) x hx)
    change Ideal.Quotient.mk J (antipode K (p b)) = Ideal.Quotient.mk J (antipode K (q b))
    rw [← Hopf.bialgHom_antipode, ← Hopf.bialgHom_antipode, mk_eq_mk p q]

end Equalizer

/-- A central isogeny between isomorphic groups. -/
theorem isCentralIsogeny_iso {H H₁ G G₁ : CommAlgCat.{u} K ⥤ GrpCat.{u}} (e : H₁ ≅ H) {φ : H ⟶ G}
    (h : IsCentralIsogeny φ) (d : G ≅ G₁) : IsCentralIsogeny (e.hom ≫ φ ≫ d.hom) :=
  isCentralIsogeny (φ := d.inv) (b := e.hom) (by simp) h
    (fun R _ _ _ hxy => (ConcreteCategory.bijective_of_isIso (e.hom.app R)).1 hxy)
    ((ConcreteCategory.bijective_of_isIso (d.hom.app _)).2.comp
      (h.1.comp (ConcreteCategory.bijective_of_isIso (e.hom.app _)).2))

section Common

variable [CharZero K] {A A' B : Type u} [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A]
  [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra K A'] [Algebra.FiniteType K A']
  [ConnectedSpace (PrimeSpectrum A')] [CommRing B] [HopfAlgebra K B]

/-- Two connected central covers of a group have a common connected central cover. -/
theorem exists_common {f : B →ₐc[K] A} {f' : B →ₐc[K] A'} (hf : IsCentralIsogeny (precomp f))
    (hf' : IsCentralIsogeny (precomp f')) : ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra K D)
      (a : A →ₐc[K] D) (a' : A' →ₐc[K] D), Algebra.FiniteType K D ∧
        ConnectedSpace (PrimeSpectrum D) ∧ precomp a ≫ precomp f = precomp a' ≫ precomp f' ∧
          IsCentralIsogeny (precomp a) ∧ IsCentralIsogeny (precomp a') := by
  let i := FDComod.includeLeftBialgHom K A A'
  let i' := FDComod.includeRightBialgHom K A A'
  let J := equalizerIdeal (i.comp f) (i'.comp f')
  have hJ : J.IsHopfIdeal K := isHopfIdeal_equalizerIdeal _ _
  let C := (A ⊗[K] A') ⧸ J
  let I := generatedIdeal (⊤ : Submodule K (PointDerivation K C))
  have hI : I.IsHopfIdeal K := isHopfIdeal_generatedIdeal _
  let m := Bialgebra.Quotient.mkBialgHom (R := K) J
  let n := Bialgebra.Quotient.mkBialgHom (R := K) I
  have hT : Algebra.FiniteType K (A ⊗[K] A') := .trans (S := A) inferInstance inferInstance
  have hC : Algebra.FiniteType K C :=
    .of_surjective (Ideal.Quotient.mkₐ K J) (Ideal.Quotient.mkₐ_surjective K J)
  have hD : Algebra.FiniteType K (C ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
  have hcomp : precomp ((n.comp m).comp i) ≫ precomp f =
      precomp ((n.comp m).comp i') ≫ precomp f' :=
    NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (WithConv.ext
      (AlgHom.ext fun b => congrArg (fun c => x.val.ofConv (n c)) (mk_eq_mk _ _ b)))))
  have hinj : ∀ (R : CommAlgCat.{u} K) (x y : (affineGroupFunctor K (C ⧸ I)).obj R),
      ((precomp ((n.comp m).comp i)).app R).hom x = ((precomp ((n.comp m).comp i)).app R).hom y →
      ((precomp ((n.comp m).comp i')).app R).hom x = ((precomp ((n.comp m).comp i')).app R).hom y →
        x = y := fun R x y h h' =>
    Units.ext (WithConv.ext (Ideal.Quotient.algHom_ext K (Ideal.Quotient.algHom_ext K
      (Algebra.TensorProduct.ext (congrArg (fun z => z.val.ofConv) h)
        (congrArg (fun z => z.val.ofConv) h')))))
  have surj : ∀ {X : Type u} [CommRing X] [HopfAlgebra K X] [Algebra.FiniteType K X]
      [ConnectedSpace (PrimeSpectrum X)] (j : X →ₐc[K] C),
      (∀ x : X →ₐ[K] AlgebraicClosure K, ∃ g : C →ₐ[K] AlgebraicClosure K,
        x = g.comp (j : X →ₐ[K] C)) →
      Function.Surjective ((precomp (n.comp j)).app (.of K (AlgebraicClosure K))).hom := by
    intro X _ _ _ _ j hj x
    obtain ⟨g, hg, hx⟩ := IdentityComponent.exists_eq_comp_of_generatedIdeal j hj x.val.ofConv
    exact ⟨Points.ofAlgHom K _ (Ideal.Quotient.liftₐ I g hg), Units.ext (WithConv.ext hx.symm)⟩
  have pair : ∀ (x : A →ₐ[K] AlgebraicClosure K) (x' : A' →ₐ[K] AlgebraicClosure K),
      (∀ b, x (f b) = x' (f' b)) → ∃ g : C →ₐ[K] AlgebraicClosure K,
        x = g.comp (m.comp i : A →ₐ[K] C) ∧ x' = g.comp (m.comp i' : A' →ₐ[K] C) := by
    intro x x' h
    have hJ : ∀ t ∈ J, Algebra.TensorProduct.productMap x x' t = 0 := by
      have hle : J ≤ RingHom.ker (Algebra.TensorProduct.productMap x x') := Ideal.span_le.2 (by
        rintro _ ⟨b, rfl⟩
        refine RingHom.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_))
        exact (Algebra.TensorProduct.productMap_left_apply x x' (f b)).trans ((h b).trans
          (Algebra.TensorProduct.productMap_right_apply x x' (f' b)).symm))
      exact hle
    exact ⟨Ideal.Quotient.liftₐ J _ hJ,
      AlgHom.ext fun a => (Algebra.TensorProduct.productMap_left_apply x x' a).symm,
      AlgHom.ext fun a => (Algebra.TensorProduct.productMap_right_apply x x' a).symm⟩
  refine ⟨C ⧸ I, inferInstance, inferInstance, (n.comp m).comp i, (n.comp m).comp i', hD,
    connectedSpace_generatedIdeal _, hcomp, isCentralIsogeny hcomp hf' hinj ?_,
    isCentralIsogeny hcomp.symm hf (fun R x y h h' => hinj R x y h' h) ?_⟩
  · refine surj (m.comp i) fun x => ?_
    obtain ⟨x', h⟩ := hf'.1 (((precomp f).app (.of K (AlgebraicClosure K))).hom
      (Points.ofAlgHom K A x))
    obtain ⟨g, hg, -⟩ := pair x x'.val.ofConv fun b =>
      congrArg (fun z => z.val.ofConv b) h.symm
    exact ⟨g, hg⟩
  · refine surj (m.comp i') fun x' => ?_
    obtain ⟨x, h⟩ := hf.1 (((precomp f').app (.of K (AlgebraicClosure K))).hom
      (Points.ofAlgHom K A' x'))
    obtain ⟨g, -, hg⟩ := pair x.val.ofConv x' fun b => congrArg (fun z => z.val.ofConv b) h
    exact ⟨g, hg⟩

end Common

/-- Every affine group scheme is the spectrum of a Hopf algebra. -/
theorem exists_hopfAlgebra (H : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(H ⋙ forget GrpCat).IsCorepresentable] : ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra K A),
      Nonempty (affineGroupFunctor K A ≅ H) := by
  obtain ⟨h, e⟩ := exists_iso_affineGroupFunctor H (op _) (H ⋙ forget GrpCat).corepresentableBy
  exact ⟨_, _, h, e⟩

section Transport

variable {A : Type u} [CommRing A] [HopfAlgebra K A] {H : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(H ⋙ forget GrpCat).IsCorepresentable] (e : affineGroupFunctor K A ≅ H)

include e

/-- The Hopf algebra of a smooth group is of finite type. -/
theorem finiteType_of_isSmooth (hH : IsSmooth H) : Algebra.FiniteType K A :=
  (SmoothnessExample.finiteType_ringOfFunctions_iff
    ((corepresentableBy A).ofIso (Functor.isoWhiskerRight e (forget GrpCat)))).1 hH.1

/-- The Hopf algebra of a connected group has a connected spectrum. -/
theorem connectedSpace_of_isConnected (hH : AffineGroupScheme.IsConnected H) :
    ConnectedSpace (PrimeSpectrum A) := by
  have h : ConnectedSpace _ := hH
  let E := ConnectedExample.spectrumHomeomorph
    ((corepresentableBy A).ofIso (Functor.isoWhiskerRight e (forget GrpCat)))
  exact E.symm.surjective.connectedSpace E.symm.continuous

end Transport

/-- **The simply connected cover is unique.** Two central isogenies to the same group in
characteristic zero, from simply connected groups, differ by an isomorphism. -/
theorem exists_iso [CharZero K] {H H' G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [hH : (H ⋙ forget GrpCat).IsCorepresentable] [hH' : (H' ⋙ forget GrpCat).IsCorepresentable]
    [hG : (G ⋙ forget GrpCat).IsCorepresentable] (sH : AlgebraicGroup.IsSimplyConnected H)
    (sH' : AlgebraicGroup.IsSimplyConnected H') {φ : H ⟶ G} {φ' : H' ⟶ G}
    (hφ : IsCentralIsogeny φ) (hφ' : IsCentralIsogeny φ') : ∃ α : H ≅ H', α.hom ≫ φ' = φ := by
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_hopfAlgebra H
  obtain ⟨A', _, _, ⟨e'⟩⟩ := exists_hopfAlgebra H'
  obtain ⟨B, _, _, ⟨d⟩⟩ := exists_hopfAlgebra G
  obtain ⟨f, hf⟩ := exists_precomp_eq (e.hom ≫ φ ≫ d.inv)
  obtain ⟨f', hf'⟩ := exists_precomp_eq (e'.hom ≫ φ' ≫ d.inv)
  have := finiteType_of_isSmooth e sH.1.1
  have := finiteType_of_isSmooth e' sH'.1.1
  have := connectedSpace_of_isConnected e sH.2.1
  have := connectedSpace_of_isConnected e' sH'.2.1
  obtain ⟨D, _, _, a, a', hD, hD', h, ha, ha'⟩ := exists_common (f := f) (f' := f')
    (hf ▸ isCentralIsogeny_iso e hφ d.symm) (hf' ▸ isCentralIsogeny_iso e' hφ' d.symm)
  have h1 := sH.2.2 _ inferInstance (precomp a ≫ e.hom) (isSmooth D) (isConnected D)
    (by simpa using isCentralIsogeny_iso (Iso.refl _) ha e)
  have h2 := sH'.2.2 _ inferInstance (precomp a' ≫ e'.hom) (isSmooth D) (isConnected D)
    (by simpa using isCentralIsogeny_iso (Iso.refl _) ha' e')
  refine ⟨(asIso (precomp a ≫ e.hom)).symm ≪≫ asIso (precomp a' ≫ e'.hom), ?_⟩
  have h3 : e.hom ≫ φ = precomp f ≫ d.hom := by simp [hf]
  have h4 : e'.hom ≫ φ' = precomp f' ≫ d.hom := by simp [hf']
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc, h4,
    IsIso.inv_comp_eq, h3]
  rw [← Category.assoc, ← h, Category.assoc]

end ComplementaryLemmas.SimplyConnectedCover
