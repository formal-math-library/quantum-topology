import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairComplex
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# The transport of a pair is the tensor product of its members

For a strongly coCartesian map over the fold map the pairing of the degrees is bijective at every
level, since that of the modules of all degrees is; so the complex of the transport of a pair is
the tensor product of the complexes of its members.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isLevelLift_of_isStronglyCocartesian`.
* `DerivedGeometry.SimplicialModuleTuple.isIso_pairComplexHom`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential TensorProduct Limits DirectSum

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}} (K L : ModuleComplex A)

/-- An element of a level of a tensor product of complexes is a sum of images of the bidegrees. -/
theorem tensorPair_induction (n : SimplexCategoryᵒᵖ) (m : ℤ)
    {P : ((tensorPair K L).X m).obj n → Prop} (zero : P 0) (add : ∀ z w, P z → P w → P (z + w))
    (ι : ∀ (p q : ℤ) (h : p + q = m) (z : (K.X p ⊗ L.X q).obj n),
      P ((tensorPairι K L p q m h).app n z)) (z : ((tensorPair K L).X m).obj n) : P z := by
  let ev := PresheafOfModules.evaluation.{u} (A ⋙ forget₂ CommRingCat RingCat) n
  let I := ↥((fun i : ℤ × ℤ => ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
    (ComplexShape.down ℤ) i) ⁻¹' {m})
  let F := Discrete.functor fun i : I => K.X i.1.1 ⊗ L.X i.1.2
  let W : Submodule _ (((tensorPair K L).X m).obj n) :=
    ⨆ i : I, LinearMap.range ((tensorPairι K L i.1.1 i.1.2 m i.2).app n).hom
  have hW : W = ⊤ := by
    have hq : ModuleCat.ofHom W.mkQ = 0 := (isColimitOfPreserves ev (colimit.isColimit F)).hom_ext
      fun i => ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero W).2
        (le_iSup (fun i : I => LinearMap.range
          ((tensorPairι K L i.1.1 i.1.2 m i.2).app n).hom) i.as ⟨x, rfl⟩))
    exact eq_top_iff.2 fun x _ => (Submodule.Quotient.mk_eq_zero W).1
      (ConcreteCategory.congr_hom hq x)
  refine Submodule.iSup_induction (fun i : I => LinearMap.range
    ((tensorPairι K L i.1.1 i.1.2 m i.2).app n).hom) (motive := P)
    (hW ▸ Submodule.mem_top : z ∈ W) ?_ zero add
  rintro ⟨⟨p, q⟩, h⟩ _ ⟨y, rfl⟩
  exact ι p q h y

/-- Scalars move across a tensor product of simplicial modules. -/
theorem tmul_smul_comm {K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (n : SimplexCategoryᵒᵖ) (r : A.obj n) (x : K.obj n) (y : L.obj n) :
    ((show (A ⋙ forget₂ CommRingCat RingCat).obj n from r) • x) ⊗ₜ[A.obj n] y =
      x ⊗ₜ[A.obj n] ((show (A ⋙ forget₂ CommRingCat RingCat).obj n from r) • y) :=
  TensorProduct.smul_tmul (R := A.obj n) (R' := A.obj n) (M := K.obj n) (N := L.obj n) r x y

/-- The tensor of two elements of a level, in one degree of the tensor product: zero when the
degrees add up to another one. -/
noncomputable def tensorPairMk (n : SimplexCategoryᵒᵖ) (m p q : ℤ) :
    (K.X p).obj n →+ (L.X q).obj n →+ ((tensorPair K L).X m).obj n :=
  if h : p + q = m then
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => (tensorPairι K L p q m h).app n (x ⊗ₜ[A.obj n] y))
      fun _ _ => (congrArg ((tensorPairι K L p q m h).app n) (TensorProduct.tmul_add _ _ _)).trans
        (map_add ((tensorPairι K L p q m h).app n).hom _ _))
      fun _ _ => AddMonoidHom.ext fun _ =>
        (congrArg ((tensorPairι K L p q m h).app n) (TensorProduct.add_tmul _ _ _)).trans
          (map_add ((tensorPairι K L p q m h).app n).hom _ _)
  else 0

variable {K L}

theorem tensorPairMk_apply (n : SimplexCategoryᵒᵖ) {m p q : ℤ} (h : p + q = m)
    (x : (K.X p).obj n) (y : (L.X q).obj n) :
    tensorPairMk K L n m p q x y = (tensorPairι K L p q m h).app n (x ⊗ₜ[A.obj n] y) := by
  rw [tensorPairMk, dif_pos h]
  rfl

theorem tensorPairMk_eq_zero (n : SimplexCategoryᵒᵖ) {m p q : ℤ} (h : ¬p + q = m)
    (x : (K.X p).obj n) (y : (L.X q).obj n) : tensorPairMk K L n m p q x y = 0 := by
  rw [tensorPairMk, dif_neg h]
  rfl

/-- The tensor of elements is balanced. -/
theorem tensorPairMk_smul (n : SimplexCategoryᵒᵖ) (m p q : ℤ) (r : A.obj n) (x : (K.X p).obj n)
    (y : (L.X q).obj n) :
    tensorPairMk K L n m p q ((show (A ⋙ forget₂ CommRingCat RingCat).obj n from r) • x) y =
      tensorPairMk K L n m p q x ((show (A ⋙ forget₂ CommRingCat RingCat).obj n from r) • y) := by
  by_cases h : p + q = m
  · rw [tensorPairMk_apply n h, tensorPairMk_apply n h]
    exact congrArg _ (tmul_smul_comm n r x y)
  · rw [tensorPairMk_eq_zero n h, tensorPairMk_eq_zero n h]

end SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A lift followed by an isomorphism is a lift. -/
theorem ModuleTuple.IsLevelLift.comp_isIso {X Y Y' : ModuleTuple.{u} k} {ε : X ⟶ Y}
    (hε : ModuleTuple.IsLevelLift ε) (e : Y ⟶ Y') [IsIso e] :
    ModuleTuple.IsLevelLift (ε ≫ e) := by
  intro Z ψ β h h₁ h₂
  obtain ⟨χ, ⟨hψ, hβ, hχ⟩, huniq⟩ := hε Z (e.algHom ≫ ψ) (e.indexHom ≫ β) h
    (h₁.trans (Category.assoc _ _ _)) (h₂.trans (Category.assoc _ _ _))
  refine ⟨inv e ≫ χ, ⟨?_, ?_, ?_⟩, fun χ' ⟨hψ', hβ', hχ'⟩ => ?_⟩
  · exact (congrArg ((inv e).algHom ≫ ·) hψ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ) (congrArg (fun t : Y' ⟶ Y' => t.algHom) (IsIso.inv_hom_id e))).trans
        (Category.id_comp _)))
  · exact (congrArg ((inv e).indexHom ≫ ·) hβ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ β) (congrArg (fun t : Y' ⟶ Y' => t.indexHom) (IsIso.inv_hom_id e))).trans
        (Category.id_comp _)))
  · rw [Category.assoc, IsIso.hom_inv_id_assoc, hχ]
  · rw [IsIso.eq_inv_comp]
    exact huniq _ ⟨congrArg (e.algHom ≫ ·) hψ', congrArg (e.indexHom ≫ ·) hβ',
      (Category.assoc _ _ _).symm.trans hχ'⟩

/-- Additive maps on the pieces of two graded modules give a biadditive map on the modules. -/
theorem DGModule.exists_addHom₂ {R S : DGAlgCat.{u} k} (M : DGModule R) (N : DGModule S)
    {G : Type u} [AddCommGroup G] (f : ∀ p q, M.deg p →+ N.deg q →+ G) :
    ∃ B : M.carrier →+ N.carrier →+ G,
      ∀ (p q : ℤ) (u : M.deg p) (v : N.deg q), B u.1 v.1 = f p q u v := by
  let _ := M.isInternal.chooseDecomposition
  let _ := N.isInternal.chooseDecomposition
  refine ⟨(DirectSum.toAddMonoid fun p => ((DirectSum.toAddMonoid fun q => (f p q).flip).comp
    (decomposeAddEquiv N.deg).toAddMonoidHom).flip).comp
      (decomposeAddEquiv M.deg).toAddMonoidHom, fun p q u v => ?_⟩
  show DirectSum.toAddMonoid (fun p => ((DirectSum.toAddMonoid fun q => (f p q).flip).comp
    (decomposeAddEquiv N.deg).toAddMonoidHom).flip) (decompose M.deg u.1) v.1 = _
  rw [decompose_coe, DirectSum.toAddMonoid_of]
  show DirectSum.toAddMonoid (fun q => (f p q).flip) (decompose N.deg v.1) u = _
  rw [decompose_coe, DirectSum.toAddMonoid_of]
  rfl

namespace SimplicialModuleTuple

variable {A : SimplicialObject (CommAlgCat.{u} k)}

/-- A strongly coCartesian map of tuples is a lift at every level. -/
theorem isLevelLift_of_isStronglyCocartesian {X Y : SimplicialModuleTuple k}
    {i i' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (f : i ⟶ i') (η : X ⟶ Y)
    [(base k).IsStronglyCocartesian f η] (n : SimplexCategoryᵒᵖ) :
    ModuleTuple.IsLevelLift (η.hom.app n) := by
  obtain ⟨Y', ε, hε, hεc⟩ :=
    exists_levelwise_cocartesian X (IsHomLift.domain_eq (base k) f η) f
  let e := Functor.IsCocartesian.codomainUniqueUpToIso (base k) f ε η
  have he : ε ≫ e.hom = η := Functor.IsCocartesian.fac (base k) f ε η
  have : IsIso (e.hom.hom.app n) :=
    inferInstanceAs (IsIso (((ObjectProperty.ι _).map e.hom).app n))
  rw [← he]
  exact (hε n).comp_isIso (e.hom.hom.app n)

variable (T : (base k).Fiber (A, FinPtd.of.{u + 1} 2))

/-- The members of a pair have the same rings. -/
theorem toFibreAlgebra_member_eq (i j : Fin 2) (n : SimplexCategoryᵒᵖ) (r : A.obj n) :
    toFibreAlgebra (fibreMember T i) n r = toFibreAlgebra (fibreMember T j) n r :=
  ConcreteCategory.congr_hom ((eqToHom_app (fibre_algebra (fibreMember T i)).symm n).trans
    (eqToHom_app (fibre_algebra (fibreMember T j)).symm n).symm) r

/-- A ring element of a pair is one of the algebra. -/
theorem surjective_toFibreAlgebra_member (i : Fin 2) (n : SimplexCategoryᵒᵖ)
    (r : T.1.simplicialRing.obj n) : ∃ r₀, toFibreAlgebra (fibreMember T i) n r₀ = r :=
  (ConcreteCategory.bijective_of_isIso
    ((eqToHom (fibre_algebra (fibreMember T i)).symm).app n)).2 r

/-- A homogeneous element at a position, as one of the degree of the member. -/
noncomputable def toMemberTerm (i : Fin 2) (n : SimplexCategoryᵒᵖ) (p : ℤ) :
    (pairLevel T i n).deg p →+ (degreeTerm (fibreMember T i) p).obj n :=
  AddMonoidHom.mk' (fun u => ⟨u.1, u.2⟩) fun _ _ => rfl

theorem memberValue_toMemberTerm (i : Fin 2) (n : SimplexCategoryᵒᵖ) (p : ℤ)
    (u : (pairLevel T i n).deg p) : memberValue T i p n (toMemberTerm T i n p u) = u.1 :=
  rfl

/-- Elements of one degree of a member are those of the position. -/
theorem toMemberTerm_memberValue (i : Fin 2) (n : SimplexCategoryᵒᵖ) (p : ℤ)
    (x : (degreeTerm (fibreMember T i) p).obj n) :
    toMemberTerm T i n p ⟨memberValue T i p n x, memberValue_mem T i p n x⟩ = x :=
  memberValue_injective T i p n (memberValue_toMemberTerm T i n p _)

/-- The tensor of two homogeneous elements of a pair, in the tensor product of the complexes. -/
noncomputable def pairMk (i j : Fin 2) (n : SimplexCategoryᵒᵖ) (m p q : ℤ) :
    (degreeTerm (fibreMember T i) p).obj n →+ (degreeTerm (fibreMember T j) q).obj n →+
      ((tensorPair (degreeComplex (fibreMember T i))
        (degreeComplex (fibreMember T j))).X m).obj n :=
  tensorPairMk (degreeComplex (fibreMember T i)) (degreeComplex (fibreMember T j)) n m p q

/-- The tensor of homogeneous elements is balanced over the algebra. -/
theorem pairMk_smul (n : SimplexCategoryᵒᵖ) (m p q : ℤ) (r₀ : (algebraRing A).obj n)
    (x : (degreeTerm (fibreMember T (0 : Fin 2)) p).obj n)
    (y : (degreeTerm (fibreMember T (1 : Fin 2)) q).obj n) :
    pairMk T 0 1 n m p q
        ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r₀) • x) y =
      pairMk T 0 1 n m p q x
        ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r₀) • y) :=
  tensorPairMk_smul (K := degreeComplex (fibreMember T (0 : Fin 2)))
    (L := degreeComplex (fibreMember T (1 : Fin 2))) n m p q r₀ x y

/-- A biadditive map that is balanced over the algebra on homogeneous elements is balanced. -/
theorem balanced_of_homogeneous (n : SimplexCategoryᵒᵖ) {G : Type u} [AddCommGroup G]
    (B : (pairLevel T 0 n).carrier →+ (pairLevel T 1 n).carrier →+ G)
    (hB : ∀ (p q : ℤ) (r₀ : A.obj n) (x : (degreeTerm (fibreMember T (0 : Fin 2)) p).obj n)
      (y : (degreeTerm (fibreMember T (1 : Fin 2)) q).obj n),
      B (memberValue T 0 p n
          ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r₀) • x))
          (memberValue T 1 q n y) =
        B (memberValue T 0 p n x) (memberValue T 1 q n
          ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r₀) • y)))
    (r : (T.1.obj.obj n).alg.obj.carrier) (u : (pairLevel T 0 n).carrier)
    (v : (pairLevel T 1 n).carrier) : B (r • u) v = B u (r • v) := by
  obtain ⟨r₀, hr⟩ := surjective_toFibreAlgebra_member T 0 n r
  have hr' : toFibreAlgebra (fibreMember T (1 : Fin 2)) n r₀ = r :=
    (toFibreAlgebra_member_eq T 1 0 n r₀).trans hr
  induction u using DGModule.induction_on with
  | h₀ => rw [smul_zero, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
  | hadd u u' hu hu' => rw [smul_add, map_add, map_add, AddMonoidHom.add_apply,
      AddMonoidHom.add_apply, hu, hu']
  | hmem p u hu =>
    induction v using DGModule.induction_on with
    | h₀ => rw [smul_zero, map_zero, map_zero]
    | hadd v v' hv hv' => rw [smul_add, map_add, map_add, hv, hv']
    | hmem q v hv =>
      let r₁ : (T.1.obj.obj n).alg.obj.carrier := toFibreAlgebra (fibreMember T (0 : Fin 2)) n r₀
      let r₂ : (T.1.obj.obj n).alg.obj.carrier := toFibreAlgebra (fibreMember T (1 : Fin 2)) n r₀
      have h₁ : r₁ = r := hr
      have h₂ : r₂ = r := hr'
      refine (congrArg (fun s => B (s • u) v) h₁).symm.trans (Eq.trans ?_
        (congrArg (fun s => B u (s • v)) h₂))
      exact hB p q r₀ ⟨u, hu⟩ ⟨v, hv⟩

/-- A map out of all elements of a pair into the tensor product of the complexes, on the
homogeneous ones. -/
theorem exists_pairSplitting (n : SimplexCategoryᵒᵖ) (m : ℤ) :
    ∃ Ψ : (T.1.moduleAt (fibrePos T 0) ⊗ T.1.moduleAt (fibrePos T 1)).obj n →+
        ((tensorPair (degreeComplex (fibreMember T (0 : Fin 2)))
          (degreeComplex (fibreMember T (1 : Fin 2)))).X m).obj n,
      ∀ (p q : ℤ) (u : (pairLevel T 0 n).deg p) (v : (pairLevel T 1 n).deg q),
        Ψ ((show (T.1.moduleAt (fibrePos T 0)).obj n from u.1) ⊗ₜ[T.1.simplicialRing.obj n]
          (show (T.1.moduleAt (fibrePos T 1)).obj n from v.1)) =
          pairMk T 0 1 n m p q (toMemberTerm T 0 n p u) (toMemberTerm T 1 n q v) := by
  obtain ⟨B, hB⟩ := DGModule.exists_addHom₂ (pairLevel T 0 n) (pairLevel T 1 n) fun p q =>
    AddMonoidHom.mk' (fun u => (pairMk T 0 1 n m p q (toMemberTerm T 0 n p u)).comp
      (toMemberTerm T 1 n q)) fun u u' => AddMonoidHom.ext fun v => by simp
  have hB' : ∀ p q x y, B (memberValue T 0 p n x) (memberValue T 1 q n y) =
      pairMk T 0 1 n m p q x y := fun p q x y =>
    (hB p q ⟨_, memberValue_mem T 0 p n x⟩ ⟨_, memberValue_mem T 1 q n y⟩).trans
      (congrArg₂ (fun a b => pairMk T 0 1 n m p q a b) (toMemberTerm_memberValue T 0 n p x)
        (toMemberTerm_memberValue T 1 n q y))
  refine ⟨TensorProduct.liftAddHom (R := T.1.simplicialRing.obj n)
    (M := (T.1.moduleAt (fibrePos T 0)).obj n) (N := (T.1.moduleAt (fibrePos T 1)).obj n) B
    (fun r u v => balanced_of_homogeneous T n B (fun p q r₀ x y => ?_) r u v),
    fun p q u v => hB p q u v⟩
  exact (hB' p q _ y).trans ((pairMk_smul T n m p q r₀ x y).trans (hB' p q x _).symm)

/-- Additive maps out of the tensor product of the modules of a pair agree when they agree on
homogeneous elements. -/
theorem pair_addHom_ext (n : SimplexCategoryᵒᵖ) {G : Type u} [AddCommGroup G]
    {f g : (T.1.moduleAt (fibrePos T 0) ⊗ T.1.moduleAt (fibrePos T 1)).obj n →+ G}
    (h : ∀ (p q : ℤ) (u : (pairLevel T 0 n).deg p) (v : (pairLevel T 1 n).deg q),
      f ((show (T.1.moduleAt (fibrePos T 0)).obj n from u.1) ⊗ₜ[T.1.simplicialRing.obj n]
          (show (T.1.moduleAt (fibrePos T 1)).obj n from v.1)) =
        g ((show (T.1.moduleAt (fibrePos T 0)).obj n from u.1) ⊗ₜ[T.1.simplicialRing.obj n]
          (show (T.1.moduleAt (fibrePos T 1)).obj n from v.1))) : f = g := by
  let μ : (pairLevel T 0 n).carrier →+ (pairLevel T 1 n).carrier →+
      (T.1.moduleAt (fibrePos T 0) ⊗ T.1.moduleAt (fibrePos T 1)).obj n :=
    AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun v => (show (T.1.moduleAt (fibrePos T 0)).obj n from u) ⊗ₜ[T.1.simplicialRing.obj n]
        (show (T.1.moduleAt (fibrePos T 1)).obj n from v))
      fun v v' => TensorProduct.tmul_add _ _ _) fun u u' =>
        AddMonoidHom.ext fun v => TensorProduct.add_tmul _ _ _
  have hμ : ∀ u v, f (μ u v) = g (μ u v) := fun u v => by
    induction u using DGModule.induction_on with
    | h₀ => rw [map_zero, AddMonoidHom.zero_apply, map_zero, map_zero]
    | hadd u u' hu hu' => rw [map_add, AddMonoidHom.add_apply, map_add, map_add, hu, hu']
    | hmem p u hu =>
      induction v using DGModule.induction_on with
      | h₀ => rw [map_zero, map_zero, map_zero]
      | hadd v v' hv hv' => rw [map_add, map_add, map_add, hv, hv']
      | hmem q v hv => exact h p q ⟨u, hu⟩ ⟨v, hv⟩
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add a b ha hb =>
    exact (map_add f a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g a b).symm)
  | tmul u v => exact hμ u v

variable {T} {Y : (base k).Fiber (singleBase A)} (η : T.1 ⟶ Y.1)
  [(base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) η]

/-- **The pairing of the degrees is bijective.** -/
theorem bijective_pairComplexHom (n : SimplexCategoryᵒᵖ) (m : ℤ) :
    Function.Bijective (((pairComplexHom η).f m).app n) := by
  have : IsIso ((toSimplicialAlgebra k).map η) := by
    have e := congrArg Prod.fst
      (IsHomLift.fac' (base k) (positionBase A (FinPtd.fold 2)) η)
    simp only [Functor.prod'_map, prod_comp_fst, eqToHom_fst] at e
    rw [e]
    infer_instance
  let P := ((pairHom η (fibre_fold_position η) (fibrePos_zero_lt_one T)).app n).hom.toAddMonoidHom
  have hb : Function.Bijective P := pairHom_bijective (φ := η) (fibre_fold_position η)
    (fibrePos_zero_lt_one T)
    (isLevelLift_of_isStronglyCocartesian (positionBase A (FinPtd.fold 2)) η)
    ringMap_bijective_of_isIso n
  let e := AddEquiv.ofBijective P hb
  obtain ⟨Ψ, hΨ⟩ := exists_pairSplitting T n m
  let val : (degreeTerm Y m).obj n →+ (fibreLevel Y n).carrier := degreeValue Y m n
  let t := (((pairComplexHom η).f m).app n).hom.toAddMonoidHom
  let Φ := e.symm.toAddMonoidHom.comp (val.comp t)
  let inc (p q : ℤ) (h : p + q = m) :=
    (tensorPairι (degreeComplex (fibreMember T 0)) (degreeComplex (fibreMember T 1)) p q m h).app n
  have hval : ∀ (p q : ℤ) (h : p + q = m)
      (x : (degreeTerm (fibreMember T (0 : Fin 2)) p).obj n)
      (y : (degreeTerm (fibreMember T (1 : Fin 2)) q).obj n),
      val (t (inc p q h (x ⊗ₜ[(algebraRing A).obj n] y))) =
        pairValue η (fibre_fold_position η) (fibrePos_zero_lt_one T) n
          (memberValue T 0 p n x) (memberValue T 1 q n y) := fun p q h x y =>
    (congrArg val (ConcreteCategory.congr_hom
      (congrArg (fun f : degreeTerm (fibreMember T (0 : Fin 2)) p ⊗
          degreeTerm (fibreMember T (1 : Fin 2)) q ⟶ degreeTerm Y m => f.app n)
        (tensorPairι_pairComplexHom η p q m h)) (x ⊗ₜ[(algebraRing A).obj n] y))).trans
        (degreeValue_pairDegree η p q m h n x y)
  have hleft : ∀ z, Ψ (Φ z) = z := fun z => by
    induction z using tensorPair_induction with
    | zero => exact (congrArg Ψ (map_zero Φ)).trans (map_zero Ψ)
    | add z z' hz hz' =>
      exact (congrArg Ψ (map_add Φ z z')).trans ((map_add Ψ _ _).trans (congrArg₂ (· + ·) hz hz'))
    | ι p q h z =>
      let i := (inc p q h).hom.toAddMonoidHom
      change (Ψ.comp (Φ.comp i)) z = i z
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero (Ψ.comp (Φ.comp i))).trans (map_zero i).symm
      | add a b ha hb =>
        exact (map_add (Ψ.comp (Φ.comp i)) a b).trans
          ((congrArg₂ (· + ·) ha hb).trans (map_add i a b).symm)
      | tmul x y =>
        refine (congrArg Ψ (?_ : Φ (i (x ⊗ₜ[(algebraRing A).obj n] y)) =
          (show (T.1.moduleAt (fibrePos T 0)).obj n from memberValue T 0 p n x)
            ⊗ₜ[T.1.simplicialRing.obj n]
              (show (T.1.moduleAt (fibrePos T 1)).obj n from memberValue T 1 q n y))).trans
          ((hΨ p q ⟨_, memberValue_mem T 0 p n x⟩ ⟨_, memberValue_mem T 1 q n y⟩).trans
            ((congrArg₂ (fun a b => pairMk T 0 1 n m p q a b) (toMemberTerm_memberValue T 0 n p x)
              (toMemberTerm_memberValue T 1 n q y)).trans (tensorPairMk_apply n h x y)))
        exact e.symm_apply_eq.2 (hval p q h x y)
  have hright : (val.comp t).comp Ψ =
      ((fibreLevel Y n).degreeScale fun i => if i = m then 1 else 0).comp P := by
    refine pair_addHom_ext T n fun p q u v => ?_
    have hm : pairValue η (fibre_fold_position η) (fibrePos_zero_lt_one T) n u.1 v.1 ∈
        (fibreLevel Y n).deg (p + q) :=
      MultilinearMap.extend₂_mem _ _ _ (fibre_app_eq_pair η _ n (fibre_fold_position η)) u.2 v.2
    refine (congrArg (val.comp t) (hΨ p q u v)).trans
      (Eq.trans ?_ (DGModule.degreeScale_of_mem _ _ hm).symm)
    by_cases h : p + q = m
    · rw [if_pos h, one_smul]
      exact (congrArg (val.comp t) (tensorPairMk_apply n h _ _)).trans
        (hval p q h (toMemberTerm T 0 n p u) (toMemberTerm T 1 n q v))
    · exact ((congrArg (val.comp t) (tensorPairMk_eq_zero n h _ _)).trans
        (map_zero (val.comp t))).trans ((congrArg (fun c : ℤ =>
          c • pairValue η (fibre_fold_position η) (fibrePos_zero_lt_one T) n u.1 v.1)
            (if_neg h)).trans (zero_zsmul _)).symm
  refine ⟨fun z z' h => ((hleft z).symm.trans
    (congrArg (fun w => Ψ (e.symm (val w))) h)).trans (hleft z'), fun y => ?_⟩
  obtain ⟨w, hw⟩ := hb.2 (val y)
  refine ⟨Ψ w, degreeValue_injective Y m n ((DFunLike.congr_fun hright w).trans ?_)⟩
  refine (congrArg ((fibreLevel Y n).degreeScale fun i => if i = m then 1 else 0) hw).trans
    ((DGModule.degreeScale_of_mem _ _ y.2).trans ?_)
  rw [if_pos rfl, one_smul]
  rfl

/-- **The tensor product of the complexes of the members is the complex of the transport.** -/
theorem isIso_pairComplexHom : IsIso (pairComplexHom η) := by
  have (m : ℤ) : IsIso ((pairComplexHom η).f m) := by
    have : IsIso ((PresheafOfModules.toPresheaf _).map ((pairComplexHom η).f m)) := by
      have (n : SimplexCategoryᵒᵖ) :
          IsIso (((PresheafOfModules.toPresheaf _).map ((pairComplexHom η).f m)).app n) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (bijective_pairComplexHom η n m)
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso ((pairComplexHom η).f m) (PresheafOfModules.toPresheaf _)
  exact HomologicalComplex.Hom.isIso_of_components _

end SimplicialModuleTuple

end DerivedGeometry
