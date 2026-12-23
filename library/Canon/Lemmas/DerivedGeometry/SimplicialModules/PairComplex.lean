import Canon.Lemmas.Algebra.SimplicialModules.TensorPair
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairHom
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TupleSlots

/-!
# The complex of the transport of a pair

A lift of a tuple with two positions over the fold map pairs the degrees of the members into those
of the transport, so gives a map from the tensor product of the complexes of the members, natural
in the tuple.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.pairComplexHom`, natural by `commSq_pairComplexHom`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential TensorProduct

namespace DerivedGeometry

/-- A map between members has the additive map of the map of tuples it commutes with. -/
theorem ModuleTuple.extend_member {k : Type u} [CommRing k] {Z W : ModuleTuple.{u} k}
    (i : Fin Z.index.card) (j : Fin W.index.card) (g : Z ⟶ W) (μ : Z.member i ⟶ W.member j)
    (hμ : μ.indexHom = 𝟙 _) (h : Z.projHom i ≫ μ = g ≫ W.projHom j) (c d : Fin 1)
    (hc : c ∈ fibre μ.indexHom d) (hi : i ∈ fibre g.indexHom j) (x : (Z.obj i).carrier) :
    (μ.maps d).extend hc x = (g.maps j).extend hi x := by
  induction x using DGModule.induction_on with
  | h₀ => exact (map_zero _).trans (map_zero _).symm
  | hadd u v hu hv =>
    exact (map_add _ u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ u v).symm)
  | hmem n u hu =>
    exact ((μ.maps d).extend_apply_mem hc n u hu).trans ((ModuleTuple.single_member i j g μ hμ h
      c d n u hu).trans ((g.maps j).extend_apply_mem hi n u hu).symm)

namespace SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A : SimplicialObject (CommAlgCat.{u} k)}

/-- A member has the simplicial maps of its position. -/
theorem levelMap_member (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) (c : Fin ((X.member a).obj.obj (op ⦋0⦌)).index.card)
    {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    (X.member a).levelMap c θ x = X.levelMap a θ x :=
  ModuleTuple.extend_member (X.posAt a n) (X.posAt a l) (X.obj.map θ) (X.memberMap a θ)
    (X.memberMap_spec a θ).2.1 (X.memberMap_spec a θ).2.2 _ _ _ _ x

/-- An integer multiple of a map of simplicial modules, on elements. -/
theorem zsmul_app_apply {R : SimplexCategoryᵒᵖ ⥤ RingCat.{u}} {K L : PresheafOfModules.{u} R}
    (c : ℤ) (f : K ⟶ L) (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (c • f).app n x = c • f.app n x :=
  ConcreteCategory.congr_hom ((PresheafOfModules.evaluation R n).map_zsmul (f := f) (r := c)) x

variable (T : (base k).Fiber (A, FinPtd.of.{u + 1} 2))

/-- The complex of modules at a position and a level of a tuple over `A`. -/
abbrev pairLevel (i : Fin 2) (n : SimplexCategoryᵒᵖ) : DGModule (T.1.obj.obj n).alg.obj :=
  (T.1.obj.obj n).obj (T.1.positionAt (fibrePos T i) n)

/-- An element of one degree of a member, at its position. -/
noncomputable def memberValue (i : Fin 2) (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    (degreeTerm (fibreMember T i) m).obj n →+ (pairLevel T i n).carrier :=
  degreeValue (fibreMember T i) m n

theorem memberValue_injective (i : Fin 2) (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (memberValue T i m n) :=
  degreeValue_injective (fibreMember T i) m n

theorem memberValue_mem (i : Fin 2) (m : ℤ) (n : SimplexCategoryᵒᵖ)
    (x : (degreeTerm (fibreMember T i) m).obj n) :
    memberValue T i m n x ∈ (pairLevel T i n).deg m :=
  x.2

theorem memberValue_map (i : Fin 2) (m : ℤ) {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (x : (degreeTerm (fibreMember T i) m).obj n) :
    memberValue T i m l ((degreeTerm (fibreMember T i) m).map θ x) =
      T.1.levelMap (fibrePos T i) θ (memberValue T i m n x) :=
  levelMap_member T.1 (fibrePos T i) _ θ _

theorem memberValue_d (i : Fin 2) (p p' : ℤ) (h : p' + 1 = p) (n : SimplexCategoryᵒᵖ)
    (x : (degreeTerm (fibreMember T i) p).obj n) :
    memberValue T i p' n (((degreeComplex (fibreMember T i)).d p p').app n x) =
      (pairLevel T i n).d (memberValue T i p n x) :=
  degreeValue_d (fibreMember T i) p p' h n x

/-- The positions of a pair are in order. -/
theorem fibrePos_zero_lt_one : fibrePos T (0 : Fin 2) < fibrePos T 1 :=
  Nat.zero_lt_one

variable {T} {Y : (base k).Fiber (singleBase A)} (η : T.1 ⟶ Y.1)
  [(base k).IsHomLift (positionBase A (FinPtd.fold 2)) η]

/-- A map over the fold map takes both positions to the position. -/
theorem fibre_fold_position :
    fibre (η.hom.app (op ⦋0⦌)).indexHom (onlyPosition Y) =
      {fibrePos T (0 : Fin 2), fibrePos T 1} := by
  have key : ∀ {Z Z' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
      (hZ : Z = (A, FinPtd.of.{u + 1} 2)) (hZ' : Z' = singleBase A) (g : Z ⟶ Z')
      (_ : g = eqToHom hZ ≫ positionBase A (FinPtd.fold 2) ≫ eqToHom hZ'.symm)
      (a : Fin Z.2.card),
      g.2 a = some (Fin.cast (congrArg (fun z => z.2.card) hZ'.symm) (0 : Fin 1)) := by
    rintro Z Z' rfl rfl g rfl a
    rfl
  ext a
  have h₂ : (a : ℕ) < 2 := a.isLt.trans_eq (congrArg (fun z => z.2.card) T.2)
  rw [mem_fibre, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun _ => ?_, fun _ => key T.2 Y.2 ((base k).map η)
    (IsHomLift.fac' (base k) (positionBase A (FinPtd.fold 2)) η) a⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h | h
  · exact Or.inl (Fin.ext (Nat.lt_one_iff.1 h))
  · exact Or.inr (Fin.ext h)

/-- The components of conjugate identities compose to that of an equality. -/
theorem eqToHom_app_comp_conj {C D : Type*} [Category C] [Category D] {F M G G' H : C ⥤ D}
    (p : F = M) (f : G ⟶ H) (q : G = G') (r : G' = H) (e : f = eqToHom q ≫ 𝟙 G' ≫ eqToHom r)
    (s : F = H) (n : C) (hn : M.obj n = G.obj n) :
    (eqToHom p).app n ≫ eqToHom hn ≫ f.app n = (eqToHom s).app n := by
  subst p q r e
  simp

/-- A map over the fold map respects the rings. -/
theorem algHom_toFibreAlgebra_pair (i : Fin 2) (n : SimplexCategoryᵒᵖ) (r : A.obj n) :
    (η.hom.app n).algHom.hom.toAlgHom (toFibreAlgebra (fibreMember T i) n r) =
      toFibreAlgebra Y n r := by
  have e := congrArg Prod.fst
    (IsHomLift.fac' (base k) (positionBase A (FinPtd.fold 2)) η)
  simp only [Functor.prod'_map, prod_comp_fst, eqToHom_fst] at e
  exact ConcreteCategory.congr_hom (eqToHom_app_comp_conj (fibre_algebra (fibreMember T i)).symm
    ((toSimplicialAlgebra k).map η) _ _ e (fibre_algebra Y).symm n rfl) r

/-- The pairing of two degrees, as a map into the degree of their sum. -/
noncomputable def pairDegree (p q m : ℤ) (h : p + q = m) :
    (degreeComplex (fibreMember T (0 : Fin 2))).X p ⊗
      (degreeComplex (fibreMember T (1 : Fin 2))).X q ⟶ (degreeComplex Y).X m :=
  bilinearHom
    (fun n x y => ⟨pairValue η (fibre_fold_position η) (fibrePos_zero_lt_one T) n
        (memberValue T 0 p n x) (memberValue T 1 q n y),
      h ▸ MultilinearMap.extend₂_mem _ _ _ (fibre_app_eq_pair η _ n (fibre_fold_position η))
        (memberValue_mem T 0 p n x) (memberValue_mem T 1 q n y)⟩)
    (fun n x x' _ => Subtype.ext ((congrArg (pairValue η _ _ n · _) (map_add _ x x')).trans
      (DFunLike.congr_fun (map_add (pairValue η _ _ n) _ _) _)))
    (fun n r _ _ => Subtype.ext ((pairValue_smul_left η _ _ n
        (toFibreAlgebra (fibreMember T (0 : Fin 2)) n r) _ _).trans
      (congrArg (· • _) (algHom_toFibreAlgebra_pair η 0 n r))))
    (fun n _ y y' => Subtype.ext ((congrArg (pairValue η _ _ n _) (map_add _ y y')).trans
      (map_add (pairValue η _ _ n _) _ _)))
    (fun n r _ _ => Subtype.ext ((pairValue_smul_right η _ _ n
        (toFibreAlgebra (fibreMember T (1 : Fin 2)) n r) _ _).trans
      (congrArg (· • _) (algHom_toFibreAlgebra_pair η 1 n r))))
    (fun {_ l} f x y => Subtype.ext ((pairValue_naturality η _ _ f _ _).symm.trans
      (congrArg₂ (fun u v => pairValue η _ _ l u v) (memberValue_map T 0 p f x).symm
        (memberValue_map T 1 q f y).symm)))

/-- The values of the pairing of two degrees. -/
theorem degreeValue_pairDegree (p q m : ℤ) (h : p + q = m) (n : SimplexCategoryᵒᵖ)
    (x : (degreeTerm (fibreMember T (0 : Fin 2)) p).obj n)
    (y : (degreeTerm (fibreMember T (1 : Fin 2)) q).obj n) :
    degreeValue Y m n ((pairDegree η p q m h).app n (x ⊗ₜ[A.obj n] y)) =
      pairValue η (fibre_fold_position η) (fibrePos_zero_lt_one T) n
        (memberValue T 0 p n x) (memberValue T 1 q n y) :=
  rfl

/-- The pairing commutes with the differentials. -/
theorem pairDegree_d (p q m m' : ℤ) (h : p + q = m) (hp : p - 1 + q = m') (hq : p + (q - 1) = m') :
    pairDegree η p q m h ≫ (degreeComplex Y).d m m' =
      (degreeComplex (fibreMember T (0 : Fin 2))).d p (p - 1) ▷
          (degreeComplex (fibreMember T (1 : Fin 2))).X q ≫ pairDegree η (p - 1) q m' hp +
        (p.negOnePow : ℤ) • ((degreeComplex (fibreMember T (0 : Fin 2))).X p ◁
          (degreeComplex (fibreMember T (1 : Fin 2))).d q (q - 1) ≫
            pairDegree η p (q - 1) m' hq) := by
  refine tensor_hom_ext fun n x y => degreeValue_injective Y m' n ?_
  refine (degreeValue_d Y m m' (by omega) n _).trans ((pairValue_d η (fibre_fold_position η)
    (fibrePos_zero_lt_one T) n (memberValue T 0 p n x) (memberValue T 1 q n y)).trans ?_)
  refine Eq.trans ?_ (map_add (degreeValue Y m' n) _ _).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (congrArg (pairValue η _ _ n · _)
      (memberValue_d T 0 p (p - 1) (sub_add_cancel p 1) n x)).symm
  · refine Eq.trans ?_ ((congrArg (degreeValue Y m' n) (zsmul_app_apply (p.negOnePow : ℤ)
      ((degreeComplex (fibreMember T (0 : Fin 2))).X p ◁
        (degreeComplex (fibreMember T (1 : Fin 2))).d q (q - 1) ≫ pairDegree η p (q - 1) m' hq) n
      (x ⊗ₜ[A.obj n] y))).trans (map_zsmul (degreeValue Y m' n) (p.negOnePow : ℤ) _)).symm
    rw [DGModule.signMap_of_mem _ (memberValue_mem T 0 p n x), map_zsmul,
      AddMonoidHom.smul_apply]
    exact congrArg ((p.negOnePow : ℤ) • ·) (congrArg (pairValue η _ _ n _)
      (memberValue_d T 1 q (q - 1) (sub_add_cancel q 1) n y)).symm

/-- **The tensor product of the complexes of the members maps to the complex of the
transport.** -/
noncomputable def pairComplexHom :
    tensorPair (degreeComplex (fibreMember T (0 : Fin 2)))
      (degreeComplex (fibreMember T (1 : Fin 2))) ⟶ degreeComplex Y :=
  tensorPairHom (pairDegree η) (pairDegree_d η)

theorem tensorPairι_pairComplexHom (p q m : ℤ) (h : p + q = m) :
    tensorPairι (degreeComplex (fibreMember T (0 : Fin 2)))
      (degreeComplex (fibreMember T (1 : Fin 2))) p q m h ≫ (pairComplexHom η).f m =
        pairDegree η p q m h :=
  tensorPairι_hom (pairDegree η) (pairDegree_d η) p q m h

omit η in
/-- The values of a map of members are those of the map at the position. -/
theorem memberValue_fibreTermMap {T' : (base k).Fiber (A, FinPtd.of.{u + 1} 2)} (g : T ⟶ T')
    (i : Fin 2) (hg : fibre (g.1.hom.app (op ⦋0⦌)).indexHom (fibrePos T' i) = {fibrePos T i})
    (m : ℤ) (n : SimplexCategoryᵒᵖ) (x : (degreeTerm (fibreMember T i) m).obj n) :
    memberValue T' i m n ((fibreTermMap ((membersFunctor A 2 i).map g) m).app n x) =
      levelHom g.1 hg n (memberValue T i m n x) := by
  refine ModuleTuple.extend_member _ _ (g.1.hom.app n) ((fibreMemberHom g i).1.hom.app n) ?_
    (congrArg (fun t : T.1 ⟶ T'.1.member (fibrePos T' i) => t.hom.app n)
      (projMember_fibreMemberHom g i)) _ _ _ _ _
  rw [(T.1.member (fibrePos T i)).indexHom_app (fibreMemberHom g i).1,
    indexHom_fibre_hom (fibreMemberHom g i) rfl]
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- **The map of complexes of the pairing is natural.** -/
theorem commSq_pairComplexHom {T' : (base k).Fiber (A, FinPtd.of.{u + 1} 2)}
    {Y' : (base k).Fiber (singleBase A)} (η' : T'.1 ⟶ Y'.1)
    [(base k).IsHomLift (positionBase A (FinPtd.fold 2)) η'] (g : T ⟶ T') (g' : Y ⟶ Y')
    (hc : η ≫ g'.1 = g.1 ≫ η') :
    CommSq (tensorPairMap (K := degreeComplex (fibreMember T (0 : Fin 2)))
        (K' := degreeComplex (fibreMember T' (0 : Fin 2)))
        (L := degreeComplex (fibreMember T (1 : Fin 2)))
        (L' := degreeComplex (fibreMember T' (1 : Fin 2)))
        ((fibreComplex A).map ((membersFunctor A 2 0).map g))
        ((fibreComplex A).map ((membersFunctor A 2 1).map g)))
      (pairComplexHom η) (pairComplexHom η') ((fibreComplex A).map g') := by
  refine commSq_tensorPairMap (tensorPairι_pairComplexHom η) (tensorPairι_pairComplexHom η')
    fun p q m hpq => tensor_hom_ext fun n x y => degreeValue_injective Y' m n ?_
  let j (i : Fin 2) := fibre_fibrePosition (A, FinPtd.of.{u + 1} 2) i g
  refine (congrArg₂ (fun a b => pairValue η' (fibre_fold_position η') (fibrePos_zero_lt_one T') n
    a b) (memberValue_fibreTermMap g 0 (j 0) p n x)
    (memberValue_fibreTermMap g 1 (j 1) q n y)).trans ?_
  exact (levelHom_pairValue (φ := η) (φ' := η') hc (fibre_onlyPosition g'.1 (𝟙 A)
    (isHomLift_fibre g')) (fibrePos_zero_lt_one T) (fibrePos_zero_lt_one T') (j 0) (j 1)
    (fibre_fold_position η) (fibre_fold_position η') n _ _).symm

end SimplicialModuleTuple

end DerivedGeometry
