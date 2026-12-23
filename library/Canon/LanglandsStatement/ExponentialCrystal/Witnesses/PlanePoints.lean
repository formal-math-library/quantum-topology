import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Filling

/-!
# Points of the plane and pairs of exponentials of their displacements

The points of the affine plane over semifree algebras form a simplicial category: a simplex of maps
is one of maps of algebras with paths of exponentials of the displacements of both coordinates.
The coordinates and their sum are simplicial functors to the points of the line.

## Main definitions and results

* `LanglandsStatement.PlanePoint k`: the simplicial category.
* `LanglandsStatement.PlanePoint.toLeft`, `toRight`, `toSum`: the coordinates and their sum.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement

variable (k : Type u) [CommRing k]

section Commute

variable {k} {R : CommDGAlgCat.{u} k}

/-- Elements of degree zero commute with the homogeneous ones. -/
theorem mul_comm_of_mem_zero {a b : R.obj.carrier} {n : ℤ} (ha : a ∈ R.obj.deg 0)
    (hb : b ∈ R.obj.deg n) : a * b = b * a := by
  have h := R.property ha hb
  rwa [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h

/-- Polynomials whose coefficients commute commute. -/
theorem polynomial_mul_comm {S : Type*} [Ring S] {p q : Polynomial S}
    (h : ∀ i j, p.coeff i * q.coeff j = q.coeff j * p.coeff i) : p * q = q * p := by
  ext n
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun i _ => h _ _

/-- Paths of exponentials commute. -/
theorem IsExpPath.mul_comm {z w : zeroCycles R} {p q : PathRing R} (hp : IsExpPath z p)
    (hq : IsExpPath w q) : p * q = q * p := by
  have hs {v : zeroCycles R} {r : PathRing R} (hr : IsExpPath v r) :
      Polynomial.map (PathRing.signHom R) r.fst = r.fst := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map]
    have h := (hr.fst_mem i).1
    change R.degreeSign (r.fst.coeff i) = r.fst.coeff i
    first
    | (simpa using degreeSign_of_mem h; done)
    | (simpa using degreeSign_of_mem R h; done)
    | (simpa using degreeSign_apply h; done)
    | (simpa using degreeSign_apply R h; done)
    | (simpa using degreeSign_apply_of_mem h; done)
    | (simpa using degreeSign_apply_of_mem R h; done)
    | (simpa using degreeSign_of_mem_deg h; done)
    | (simpa using degreeSign_of_mem_deg R h; done)
    | (simpa using degreeSign_eq h; done)
    | (simpa using degreeSign_eq R h; done)
    | (simpa using degreeSign_mem h; done)
    | (simpa using degreeSign_of_deg h; done)
    | exact degreeSign_of_mem_zero h
    | exact degreeSign_zero h
    | (simp [degreeSign, DirectSum.decompose_of_mem _ h]; done)
    | (simp [degreeSign, DirectSum.decompose_of_mem _ h, ← DirectSum.lof_eq_of k]; done)
    | (simp [degreeSign, h]; done)
    | unfold CommDGAlgCat.degreeSign
  have h₁ : p.fst * q.fst = q.fst * p.fst :=
    polynomial_mul_comm fun i j => mul_comm_of_mem_zero (hp.fst_mem i).1 (hq.fst_mem j).1
  have h₂ : Polynomial.map (PathRing.signHom R) p.fst * q.snd + p.snd * q.fst =
      Polynomial.map (PathRing.signHom R) q.fst * p.snd + q.snd * p.fst := by
    rw [hs hp, hs hq,
      polynomial_mul_comm fun i j => mul_comm_of_mem_zero (hp.fst_mem i).1 (hq.snd_mem j),
      ← polynomial_mul_comm fun i j => mul_comm_of_mem_zero (hq.fst_mem i).1 (hp.snd_mem j),
      add_comm]
  first
  | exact PathRing.ext h₁ h₂
  | exact congrArg₂ (fun a b => (⟨a, b⟩ : PathRing R)) h₁ h₂

/-- The product of two composites of paths is the composite of the products. -/
theorem IsExpPath.comp_mul {S : CommDGAlgCat.{u} k} {z : zeroCycles R} {w : zeroCycles S}
    {p : PathRing R} {q : PathRing S} (hp : IsExpPath z p) (φ : R ⟶ S) (hq : IsExpPath w q)
    (p' : PathRing R) (q' : PathRing S) :
    pathMap φ p' * q * (pathMap φ p * q') = pathMap φ (p' * p) * (q * q') := by
  have h : q * pathMap φ p = pathMap φ p * q := hq.mul_comm (hp.map φ)
  rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc q, h, mul_assoc]

end Commute

/-- A semifree algebra with two cycles of degree zero. -/
structure PlanePoint : Type (u + 1) where
  /-- The algebra. -/
  alg : (semifreeAlgebras k).Obj
  /-- The first coordinate. -/
  fst : zeroCycles alg.1
  /-- The second coordinate. -/
  snd : zeroCycles alg.1

variable {k}

namespace PlanePoint

variable {X Y Z : PlanePoint k} {d d' : SimplexCategoryᵒᵖ}

/-- The first coordinate, as a point of the line. -/
abbrev left (X : PlanePoint k) : CyclePoint k := ⟨X.alg, X.fst⟩

/-- The second coordinate, as a point of the line. -/
abbrev right (X : PlanePoint k) : CyclePoint k := ⟨X.alg, X.snd⟩

/-- The sum of the coordinates, as a point of the line. -/
abbrev sum (X : PlanePoint k) : CyclePoint k := ⟨X.alg, X.fst + X.snd⟩

/-- The pairs of paths over one simplex of maps of algebras. -/
def paths (X Y : PlanePoint k) :
    (CyclePoint.paths X.left Y.left ⊗ CyclePoint.paths X.right Y.right : SSet.{u}).Subcomplex where
  obj _ := {q | q.1.1.1 = q.2.1.1}
  map θ _ hq := congrArg ((sHom X.alg Y.alg).map θ) hq

/-- The constant paths. -/
def idPaths (X : PlanePoint k) (d : SimplexCategoryᵒᵖ) : (paths X X : SSet.{u}).obj d :=
  ⟨(CyclePoint.idPath X.left d, CyclePoint.idPath X.right d), rfl⟩

/-- The composites of pairs of paths. -/
def compPaths (p : (paths X Y : SSet.{u}).obj d) (q : (paths Y Z : SSet.{u}).obj d) :
    (paths X Z : SSet.{u}).obj d :=
  ⟨(CyclePoint.compPath p.1.1 q.1.1, CyclePoint.compPath p.1.2 q.1.2), congrArg₂ sComp p.2 q.2⟩

/-- The points of the plane with the pairs of paths over simplices of maps of algebras. -/
instance : EnrichedCategory SSet.{u} (PlanePoint k) where
  Hom X Y := paths X Y
  id X :=
    { app := fun d => ↾fun _ => idPaths X d
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Prod.ext ?_ ?_)
        · exact NatTrans.naturality_apply (eId SSet X.left) θ PUnit.unit
        · exact NatTrans.naturality_apply (eId SSet X.right) θ PUnit.unit }
  comp X Y Z :=
    { app := fun d => ↾fun p => compPaths p.1 p.2
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
        · exact (CyclePoint.compPath_map θ p.1.1.1 p.2.1.1).symm
        · exact (CyclePoint.compPath_map θ p.1.1.2 p.2.1.2).symm }
  id_comp X Y := by
    ext d p
    exact Subtype.ext (Prod.ext (CyclePoint.idPath_comp _) (CyclePoint.idPath_comp _))
  comp_id X Y := by
    ext d p
    exact Subtype.ext (Prod.ext (CyclePoint.comp_idPath _) (CyclePoint.comp_idPath _))
  assoc W X Y Z := by
    ext d ⟨p, q, r⟩
    exact Subtype.ext (Prod.ext (CyclePoint.compPath_assoc _ _ _) (CyclePoint.compPath_assoc _ _ _))

variable (k) in
/-- The first coordinate. -/
def toLeft : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (PlanePoint k))
    (ForgetEnrichment SSet.{u} (CyclePoint k)) where
  obj X := ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} X).left
  map _ _ := (paths _ _).ι ≫ CartesianMonoidalCategory.fst _ _
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable (k) in
/-- The second coordinate. -/
def toRight : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (PlanePoint k))
    (ForgetEnrichment SSet.{u} (CyclePoint k)) where
  obj X := ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} X).right
  map _ _ := (paths _ _).ι ≫ CartesianMonoidalCategory.snd _ _
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The displacement of the sum is the sum of the displacements. -/
theorem shift_sum (F : (sHom X.alg Y.alg).obj d) : CyclePoint.shift X.sum Y.sum F =
    CyclePoint.shift X.left Y.left F + CyclePoint.shift X.right Y.right F :=
  (congrArg₂ (· - ·) (map_add _ _ _) (map_add _ _ _)).trans (add_sub_add_comm _ _ _ _)

/-- The product of two paths over one simplex of maps. -/
def sumPath (q : (paths X Y : SSet.{u}).obj d) : (CyclePoint.paths X.sum Y.sum).obj d :=
  ⟨(q.1.1.1.1, q.1.1.1.2 * q.1.2.1.2), by
    have h : IsExpPath (CyclePoint.shift X.right Y.right q.1.1.1.1) q.1.2.1.2 :=
      q.2 ▸ q.1.2.2
    exact shift_sum q.1.1.1.1 ▸ q.1.1.2.mul h⟩

/-- Products of paths commute with restriction. -/
theorem sumPath_map (θ : d ⟶ d') (q : (paths X Y : SSet.{u}).obj d) :
    sumPath ((paths X Y : SSet.{u}).map θ q) = (CyclePoint.paths X.sum Y.sum).map θ (sumPath q) :=
  Subtype.ext (Prod.ext rfl (map_mul (pathMap ((tensorForms Y.alg.1).map θ)) _ _).symm)

/-- The product of constant paths is constant. -/
theorem sumPath_id (X : PlanePoint k) (d : SimplexCategoryᵒᵖ) :
    sumPath (idPaths X d) = CyclePoint.idPath X.sum d := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change (1 : PathRing ((tensorForms X.alg.1).obj d)) * 1 = 1
  exact one_mul 1

/-- Products of composites are composites of products. -/
theorem sumPath_comp (p : (paths X Y : SSet.{u}).obj d) (q : (paths Y Z : SSet.{u}).obj d) :
    sumPath (compPaths p q) = CyclePoint.compPath (sumPath p) (sumPath q) := by
  let φ (G : (sHom Y.alg Z.alg).obj d) : (tensorForms Y.alg.1).obj d ⟶ (tensorForms Z.alg.1).obj d
    :=
    G.1.app d (𝟙 d)
  let a : PathRing ((tensorForms Y.alg.1).obj d) := p.1.1.1.2
  let a' : PathRing ((tensorForms Y.alg.1).obj d) := p.1.2.1.2
  let b : PathRing ((tensorForms Z.alg.1).obj d) := q.1.1.1.2
  let b' : PathRing ((tensorForms Z.alg.1).obj d) := q.1.2.1.2
  have h₁ : (sumPath (compPaths p q)).1.1 = (CyclePoint.compPath (sumPath p) (sumPath q)).1.1 :=
    Eq.refl (sComp (X := X.alg) (Y := Y.alg) (Z := Z.alg) p.1.1.1.1 q.1.1.1.1)
  have h₂ : (sumPath (compPaths p q)).1.2 =
      pathMap (φ q.1.1.1.1) a * b * (pathMap (φ q.1.2.1.1) a' * b') := rfl
  have h₃ : (CyclePoint.compPath (sumPath p) (sumPath q)).1.2 =
      pathMap (φ q.1.1.1.1) (a * a') * (b * b') := rfl
  have h₄ : φ q.1.2.1.1 = φ q.1.1.1.1 := congrArg φ q.2.symm
  have h₅ : pathMap (φ q.1.1.1.1) a * b * (pathMap (φ q.1.1.1.1) a' * b') =
      pathMap (φ q.1.1.1.1) (a * a') * (b * b') := p.1.2.2.comp_mul (φ q.1.1.1.1) q.1.1.2 a b'
  exact Subtype.ext (Prod.ext h₁ (h₂.trans ((congrArg (fun ψ => pathMap (φ q.1.1.1.1) a * b *
    (pathMap ψ a' * b')) h₄).trans (h₅.trans h₃.symm))))

variable (k) in
/-- The sum of the coordinates. -/
def toSum : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (PlanePoint k))
    (ForgetEnrichment SSet.{u} (CyclePoint k)) where
  obj X := ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} X).sum
  map X Y :=
    { app := fun d => ↾fun q => sumPath q
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ (sumPath_map θ) }
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact sumPath_id (ForgetEnrichment.to SSet.{u} X) d
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact sumPath_comp p.1 p.2

end PlanePoint

end LanglandsStatement
