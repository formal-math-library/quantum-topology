import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.Chains

/-!
# Maps from chains to an abelian group in one degree

The maps of complexes from the chains of a simplicial set `X` to an abelian group `A` in
cohomological degree `-d` are the `d`-cocycles of `X` with values in `A`, functions on the
`d`-simplices whose alternating sum over the faces of a `(d + 1)`-simplex vanishes.  Homotopic maps
have cohomologous cocycles.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.cocycle`: the cocycle of a map of complexes.
* `ComplementaryLemmas.EilenbergMacLane.exists_cocycle_eq`: every cocycle is that of a map.
* `ComplementaryLemmas.EilenbergMacLane.exists_cocycle_eq_add`: homotopic maps.
-/

open CategoryTheory Limits Simplicial

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {A B : AddCommGrpCat.{0}} {X Y : SSet.{0}} {d : ℕ}

/-- The chains in cohomological degree `-d` are those on the `d`-simplices. -/
def chainsXIso (X : SSet.{0}) (d : ℕ) :
    (chains.obj X).X (-(d : ℤ)) ≅ (X.chainComplex (AddCommGrpCat.of ℤ)).X d :=
  (X.chainComplex (AddCommGrpCat.of ℤ)).extendXIso
    ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f d)

/-- The map on chains in one degree. -/
theorem chains_map_f (h : X ⟶ Y) (d : ℕ) :
    (chains.map h).f (-(d : ℤ)) = (chainsXIso X d).hom ≫
      (SSet.chainComplexMap h (AddCommGrpCat.of ℤ)).f d ≫ (chainsXIso Y d).inv :=
  HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNat_f d)

/-- The boundary of chains in one degree. -/
theorem chains_d (X : SSet.{0}) (d : ℕ) :
    (chains.obj X).d (-((d + 1 : ℕ) : ℤ)) (-(d : ℤ)) = (chainsXIso X (d + 1)).hom ≫
      (X.chainComplex (AddCommGrpCat.of ℤ)).d (d + 1) d ≫ (chainsXIso X d).inv :=
  HomologicalComplex.extend_d_eq _ _
    (ComplexShape.embeddingDownNat_f (d + 1)) (ComplexShape.embeddingDownNat_f d)

/-- The chain of a simplex. -/
def simplexChain (x : X _⦋d⦌) : AddCommGrpCat.of ℤ ⟶ (chains.obj X).X (-(d : ℤ)) :=
  X.ιChainComplex x ≫ (chainsXIso X d).inv

/-- Maps out of the chains in one degree are equal when they agree on simplices. -/
theorem chains_hom_ext {T : AddCommGrpCat.{0}} {f g : (chains.obj X).X (-(d : ℤ)) ⟶ T}
    (h : ∀ x : X _⦋d⦌, simplexChain x ≫ f = simplexChain x ≫ g) : f = g := by
  refine (cancel_epi (chainsXIso X d).inv).1 ?_
  exact SSet.chainComplex_hom_ext fun x =>
    (Category.assoc _ _ _).symm.trans ((h x).trans (Category.assoc _ _ _))

/-- The image of the chain of a simplex is the chain of its image. -/
theorem simplexChain_map (h : X ⟶ Y) (x : X _⦋d⦌) :
    simplexChain x ≫ (chains.map h).f (-(d : ℤ)) = simplexChain (h.app _ x) := by
  rw [chains_map_f, simplexChain, Category.assoc, Iso.inv_hom_id_assoc,
    SSet.ι_chainComplexMap_f_assoc, simplexChain]

/-- The boundary of the chain of a simplex. -/
theorem simplexChain_d (x : X _⦋d + 1⦌) :
    simplexChain x ≫ (chains.obj X).d (-((d + 1 : ℕ) : ℤ)) (-(d : ℤ)) =
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain (X.δ i x) := by
  rw [chains_d, simplexChain, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => Preadditive.zsmul_comp _ _ _

/-- The complex with the abelian group `A` in cohomological degree `-d`. -/
abbrev shifted (A : AddCommGrpCat.{0}) (d : ℕ) : CochainComplex AddCommGrpCat.{0} ℤ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (.up ℤ) (-(d : ℤ))).obj A

/-- The value at `1` of a map out of the integers. -/
def evalOne (A : AddCommGrpCat.{0}) : (AddCommGrpCat.of ℤ ⟶ A) →+ A where
  toFun f := f (1 : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The cocycle of a map of complexes from the chains of `X` to `A` in degree `-d`. -/
def cocycle (f : chains.obj X ⟶ shifted A d) (x : X _⦋d⦌) : A :=
  evalOne A (simplexChain x ≫ f.f (-(d : ℤ)) ≫ (HomologicalComplex.singleObjXSelf _ _ A).hom)

/-- Maps of complexes with the same cocycle are equal. -/
theorem cocycle_injective {f g : chains.obj X ⟶ shifted A d} (h : cocycle f = cocycle g) :
    f = g := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [← cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) (-(d : ℤ)) A).hom]
  refine chains_hom_ext fun x => ?_
  ext
  exact congrFun h x

/-- The cocycle of a composite with a map of simplicial sets. -/
theorem cocycle_comp_left (h : X ⟶ Y) (f : chains.obj Y ⟶ shifted A d) (x : X _⦋d⦌) :
    cocycle (chains.map h ≫ f) x = cocycle f (h.app _ x) := by
  unfold cocycle
  rw [← simplexChain_map]
  simp

/-- The cocycle of a composite with a map of abelian groups. -/
theorem cocycle_comp_right (f : chains.obj X ⟶ shifted A d) (a : A ⟶ B) (x : X _⦋d⦌) :
    cocycle (f ≫ (HomologicalComplex.single AddCommGrpCat.{0} (.up ℤ) (-(d : ℤ))).map a) x =
      a (cocycle f x) := by
  have h : (f ≫ (HomologicalComplex.single AddCommGrpCat.{0} (.up ℤ) (-(d : ℤ))).map a).f
      (-(d : ℤ)) ≫ (HomologicalComplex.singleObjXSelf _ _ B).hom =
      (f.f (-(d : ℤ)) ≫ (HomologicalComplex.singleObjXSelf _ _ A).hom) ≫ a := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self]
    simp
  unfold cocycle
  rw [h, ← Category.assoc]
  rfl

/-- The alternating sum of a cocycle over the faces of a simplex vanishes. -/
theorem sum_cocycle (f : chains.obj X ⟶ shifted A d) (x : X _⦋d + 1⦌) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • cocycle f (X.δ i x) = 0 := by
  have h : (simplexChain x ≫ (chains.obj X).d (-((d + 1 : ℕ) : ℤ)) (-(d : ℤ))) ≫
      f.f (-(d : ℤ)) ≫ (HomologicalComplex.singleObjXSelf _ _ A).hom = 0 := by
    rw [Category.assoc, ← f.comm_assoc, HomologicalComplex.single_obj_d]
    simp
  rw [simplexChain_d, Preadditive.sum_comp] at h
  refine Eq.trans ?_ ((map_sum (evalOne A) _ _).symm.trans (congrArg (evalOne A) h))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, map_zsmul, cocycle]

/-- Every cocycle is that of a map of complexes. -/
theorem exists_cocycle_eq (u : X _⦋d⦌ → A)
    (hu : ∀ x : X _⦋d + 1⦌, ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • u (X.δ i x) = 0) :
    ∃ f : chains.obj X ⟶ shifted A d, cocycle f = u := by
  let φ : (chains.obj X).X (-(d : ℤ)) ⟶ A :=
    (chainsXIso X d).hom ≫ Sigma.desc fun x => AddCommGrpCat.ofHom (zmultiplesHom A (u x))
  have hφ : ∀ x : X _⦋d⦌, simplexChain x ≫ φ = AddCommGrpCat.ofHom (zmultiplesHom A (u x)) :=
    fun x => (Category.assoc _ _ _).trans
      ((congrArg (X.ιChainComplex x ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans (Sigma.ι_desc _ _))
  have hd : (chains.obj X).d (-((d + 1 : ℕ) : ℤ)) (-(d : ℤ)) ≫ φ = 0 := by
    refine chains_hom_ext fun x => ?_
    rw [← Category.assoc, simplexChain_d, Preadditive.sum_comp]
    ext
    refine (map_sum (evalOne A) _ _).trans (Eq.trans ?_ (hu x))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, map_zsmul, hφ]
    exact congrArg _ (one_zsmul _)
  refine ⟨HomologicalComplex.mkHomToSingle φ fun i hi => ?_, ?_⟩
  · obtain rfl : i = -((d + 1 : ℕ) : ℤ) := by
      have hi' : i + 1 = -(d : ℤ) := hi
      push_cast
      omega
    exact hd
  · funext x
    unfold cocycle
    rw [HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id, hφ]
    exact one_zsmul _

/-- The differential of the target does not contribute to a homotopy of maps to an abelian group in
one degree. -/
theorem f_eq_of_homotopy {f g : chains.obj X ⟶ shifted A d} (h : Homotopy f g) :
    f.f (-(d : ℤ)) = dNext (-(d : ℤ)) h.hom + g.f (-(d : ℤ)) := by
  have hp : prevD (-(d : ℤ)) h.hom = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-(d : ℤ) - 1) (-(d : ℤ)) from
      sub_add_cancel _ _), HomologicalComplex.single_obj_d, comp_zero]
  rw [h.comm, hp, add_zero]

/-- Homotopic maps of complexes have cohomologous cocycles. -/
theorem exists_cocycle_eq_add {f g : chains.obj X ⟶ shifted A (d + 1)} (h : Homotopy f g) :
    ∃ t : X _⦋d⦌ → A, ∀ x, cocycle f x =
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • t (X.δ i x) + cocycle g x := by
  refine ⟨fun y => evalOne A (simplexChain y ≫ h.hom (-(d : ℤ)) (-((d + 1 : ℕ) : ℤ)) ≫
    (HomologicalComplex.singleObjXSelf _ _ A).hom), fun x => ?_⟩
  have hd : (ComplexShape.up ℤ).Rel (-((d + 1 : ℕ) : ℤ)) (-(d : ℤ)) := by
    show -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ)
    push_cast
    omega
  rw [cocycle, f_eq_of_homotopy h, Preadditive.add_comp, Preadditive.comp_add, map_add]
  refine congrArg (· + _) ?_
  rw [dNext_eq h.hom hd, Category.assoc, ← Category.assoc, simplexChain_d, Preadditive.sum_comp,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, map_zsmul]

/-- Homotopic maps of complexes to an abelian group in degree zero have the same cocycle. -/
theorem cocycle_eq_of_homotopy {f g : chains.obj X ⟶ shifted A 0} (h : Homotopy f g) :
    cocycle f = cocycle g := by
  funext x
  have hd : dNext (-((0 : ℕ) : ℤ)) h.hom = 0 := by
    have h0 : IsZero ((chains.obj X).X 1) :=
      (X.chainComplex (AddCommGrpCat.of ℤ)).isZero_extend_X ComplexShape.embeddingDownNat 1
        fun n hn => by
          rw [ComplexShape.embeddingDownNat_f] at hn
          omega
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (-((0 : ℕ) : ℤ)) 1 from rfl)]
    rw [h0.eq_of_src (h.hom 1 _) 0, comp_zero]
  rw [cocycle, f_eq_of_homotopy h, hd, zero_add, cocycle]

end ComplementaryLemmas.EilenbergMacLane
