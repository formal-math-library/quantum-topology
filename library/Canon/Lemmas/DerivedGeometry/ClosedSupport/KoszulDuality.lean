import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Duality

/-!
# Self-duality of Koszul algebras

For every semifree module `x` over `R[e_1, …, e_r]` there are a semifree `R`-module `D`, the
shifted restriction, and a matrix from the generators of `x` to those of `D` that are dual over
`R → R[e]` and over every square to `R' ⊗ T → R'[e] ⊗ T`.

* `DerivedGeometry.exists_koszulDual`: the dual pair.
* `DerivedGeometry.exists_koszulDual_isTorsionAt`: its module is torsion at every function.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open SemifreeModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- Tensoring with an identity keeps composites. -/
theorem tensorMap_comp_id {A B C : CommDGAlgCat.{u} k} (T : CommDGAlgCat.{u} k) (i : A ⟶ B)
    (j : B ⟶ C) :
    (tensorMap i (𝟙 T)).hom ≫ (tensorMap j (𝟙 T)).hom = (tensorMap (i ≫ j) (𝟙 T)).hom := by
  have h := tensorMap_comp i (𝟙 T) j (𝟙 T)
  rw [Category.comp_id] at h
  exact (congrArg (fun F : tensor A T ⟶ tensor C T => F.hom) h).symm

omit [Algebra ℚ k] in
/-- A square followed by the constants is a square to the tensor products. -/
theorem comp_tensorLeft_square {A B A' B' : CommDGAlgCat.{u} k} (T : CommDGAlgCat.{u} k)
    {i : A ⟶ B} {i' : A' ⟶ B'} {ψ : A ⟶ A'} {χ : B ⟶ B'} (h : i ≫ χ = ψ ≫ i') :
    i.hom ≫ (χ ≫ tensorLeft B' T).hom =
      (ψ ≫ tensorLeft A' T).hom ≫ (tensorMap i' (𝟙 T)).hom := by
  have h' : i ≫ χ ≫ tensorLeft B' T = (ψ ≫ tensorLeft A' T) ≫ tensorMap i' (𝟙 T) := by
    rw [← Category.assoc, h, Category.assoc, Category.assoc, tensorLeft_tensorMap]
  exact congrArg (fun F : A ⟶ tensor B' T => F.hom) h'

omit [Algebra ℚ k] in
/-- One more odd cell keeps a dual pair. -/
theorem isDualOver_cell_comp {R' B A S B' C : DGAlgCat.{u} k} {φ : B ⟶ A} {f : B.carrier}
    {e : A.carrier} {φ₂ : B' ⟶ C} {f' : B'.carrier} {e' : C.carrier} (hc : IsOddCell φ f e)
    (hc' : IsOddCell φ₂ f' e') {χ₁ : B ⟶ B'} {χ : A ⟶ C} (hsq : φ ≫ χ = χ₁ ≫ φ₂)
    (he : χ.toAlgHom e = e') {x : SemifreeModule A} {D : SemifreeModule R'}
    {b : (hc.restriction x).basis → D.basis →₀ B.carrier} {ψ : R' ⟶ S} {φ₁ : S ⟶ B'}
    (hb : IsDualOver (hc.restriction x) D b ψ φ₁ χ₁) :
    IsDualOver x D (compMatrix φ (IsOddCell.unitMatrix e x.basis) b) ψ (φ₁ ≫ φ₂) χ :=
  IsDualOver.comp (x := x) (M := hc.restriction x) (D := D)
    (a := IsOddCell.unitMatrix e x.basis) (b := b) hsq hb (hc.isDualOver hc' hsq he x)

/-- One more cell keeps duality over all the squares to tensor products. -/
theorem isDualOver_oneCell_comp {B R' B' T : CommDGAlgCat.{u} k} {b₀ : B.obj.carrier}
    {hb₀ : b₀ ∈ B.obj.deg 0} {hdb₀ : B.obj.d b₀ = 0} {b₁ : B'.obj.carrier}
    {hb₁ : b₁ ∈ B'.obj.deg 0} {hdb₁ : B'.obj.d b₁ = 0} (χ₀ : B ⟶ B')
    (hχ : χ₀.hom.toAlgHom b₀ = b₁) {x : SemifreeModule (oneCell hb₀ hdb₀).total.obj}
    {D : SemifreeModule R.obj} (i' : R' ⟶ B')
    {b : ((oneCell_isOddCell hb₀ hdb₀).restriction x).basis → D.basis →₀ B.obj.carrier}
    {ψ : R.obj ⟶ (tensor R' T).obj}
    (hb : IsDualOver ((oneCell_isOddCell hb₀ hdb₀).restriction x) D b ψ
      (tensorMap i' (𝟙 T)).hom (χ₀ ≫ tensorLeft B' T).hom) :
    IsDualOver x D (compMatrix (oneCell hb₀ hdb₀).incl.hom
        (IsOddCell.unitMatrix (oneCellGen hb₀ hdb₀) x.basis) b) ψ
      (tensorMap (i' ≫ (oneCell hb₁ hdb₁).incl) (𝟙 T)).hom
      (oneCellMap χ₀ hb₀ hdb₀ hb₁ hdb₁ hχ ≫ tensorLeft (oneCell hb₁ hdb₁).total T).hom := by
  rw [← tensorMap_comp_id]
  exact isDualOver_cell_comp (oneCell_isOddCell hb₀ hdb₀) ((oneCell_isOddCell hb₁ hdb₁).tensor T)
    (comp_tensorLeft_square T (incl_oneCellMap χ₀ hb₀ hdb₀ hb₁ hdb₁ hχ))
    (congrArg (fun c => tm c (1 : T.obj.carrier)) (oneCellMap_gen χ₀ hb₀ hdb₀ hb₁ hdb₁ hχ)) hb

omit [Algebra ℚ k] in
/-- One more cell keeps duality over the identity square. -/
theorem isDualOver_cell_id {B A R' : DGAlgCat.{u} k} {φ : B ⟶ A} {f : B.carrier} {e : A.carrier}
    (hc : IsOddCell φ f e) {x : SemifreeModule A} {D : SemifreeModule R'}
    {b : (hc.restriction x).basis → D.basis →₀ B.carrier} {i : R' ⟶ B}
    (hb : IsDualOver (hc.restriction x) D b (𝟙 R') i (𝟙 B)) :
    IsDualOver x D (compMatrix φ (IsOddCell.unitMatrix e x.basis) b) (𝟙 R') (i ≫ φ) (𝟙 A) :=
  isDualOver_cell_comp hc hc ((Category.comp_id φ).trans (Category.id_comp φ).symm) rfl hb

namespace IsOddCell

variable {A : CommDGAlgCat.{u} k} {f : A.obj.carrier} {B : DGAlgCat.{u} k} {φ : A.obj ⟶ B}
  {e : B.carrier} (hc : IsOddCell φ f e)

omit [Algebra ℚ k] in
/-- The restriction along an odd cell of a module torsion at the image of a function is torsion
at the function. -/
theorem isTorsionAt_restriction {x : SemifreeModule B} {c : A.obj.carrier}
    (hc₀ : c ∈ A.obj.deg 0) (hdc : A.obj.d c = 0)
    (hx : x.toDGModule.IsTorsionAt (φ.toAlgHom c)) :
    (hc.restriction x).toDGModule.IsTorsionAt c := by
  rw [SemifreeModule.isTorsionAt_iff] at hx ⊢
  intro n (z : x.basis ⊕ x.basis →₀ A.obj.carrier) hz hdz
  let zl : x.basis →₀ A.obj.carrier := z.comapDomain Sum.inl Sum.inl_injective.injOn
  let zr : x.basis →₀ A.obj.carrier :=
    twistMap A.obj x.basis (z.comapDomain Sum.inr Sum.inr_injective.injOn)
  let w : x.basis →₀ B.carrier := combine (φ := φ) (e := e) zr zl
  have hw : hc.shiftedPair w = z := by
    rw [shiftedPair_apply, hc.sndMap_combine, hc.fstMap_combine]
    refine Finsupp.ext fun s => ?_
    rcases s with i | i
    · rfl
    · exact twist_involutive _
  have hwm : w ∈ x.degSubgroup (n + 1) := fun i => hc.combine_mem x.degree
    (fun i => by
      rw [show n + 1 - x.degree i = n - (x.degree i - 1) by ring]
      exact Twist.twist_mem (hz (.inr i)))
    (fun i => by rw [add_sub_cancel_right]; exact hz (.inl i)) i
  have hinj : ∀ v v' : x.basis →₀ B.carrier, hc.shiftedPair v = hc.shiftedPair v' → v = v' := by
    intro v v' hv
    refine hc.finsupp_ext (Finsupp.ext fun i => ?_)
      (Finsupp.ext fun i => DFunLike.congr_fun hv (Sum.inl i))
    rw [← twist_involutive (hc.fstMap v i), ← twist_involutive (hc.fstMap v' i)]
    exact congrArg (Twist.twist A.obj) (DFunLike.congr_fun hv (Sum.inr i))
  obtain ⟨j, v, hv, hdv⟩ := hx (n + 1) w hwm (hinj _ _ (by
    rw [map_zero, ← neg_eq_zero, ← hc.extendD_shiftedPair, hw]
    exact hdz))
  refine ⟨j, -hc.shiftedPair v, neg_mem fun s => ?_, ?_⟩
  · rcases s with i | i
    · show hc.snd (v i) ∈ A.obj.deg (n + 1 - x.degree i)
      have := hc.snd_mem (show v i ∈ B.deg (n + 1 + 1 - x.degree i) from hv i)
      rwa [show n + 1 + 1 - x.degree i - 1 = n + 1 - x.degree i by ring] at this
    · show Twist.twist A.obj (hc.fst (v i)) ∈ A.obj.deg (n + 1 - (x.degree i - 1))
      rw [show n + 1 - (x.degree i - 1) = n + 1 + 1 - x.degree i by ring]
      exact Twist.twist_mem (hc.fst_mem (hv i))
  · show extendD A.obj (hc.restrictionD x.differential) (-hc.shiftedPair v) = c ^ j • z
    rw [map_neg, hc.extendD_shiftedPair, neg_neg, hdv, ← map_pow, ← hw]
    refine Finsupp.ext fun s => ?_
    rcases s with i | i
    · show hc.snd (φ.toAlgHom (c ^ j) * w i) = c ^ j * hc.snd (w i)
      rw [hc.snd_mul, hc.snd_map, hc.fst_map, zero_mul, zero_add,
        Twist.twist_apply (pow_mem_zero hc₀ hdc j).1, Int.negOnePow_zero, Units.val_one, one_smul]
    · show Twist.twist A.obj (hc.fst (φ.toAlgHom (c ^ j) * w i)) =
        c ^ j * Twist.twist A.obj (hc.fst (w i))
      rw [hc.fst_mul, hc.fst_map, Twist.twist_mul,
        Twist.twist_apply (pow_mem_zero hc₀ hdc j).1, Int.negOnePow_zero, Units.val_one, one_smul]

end IsOddCell

/-- The dual pair, with the module torsion where the given one is. -/
theorem exists_koszulDual_torsion : ∀ {r : ℕ} (f : Fin r → zeroCycles R)
    (x : SemifreeModule (koszulAlgebra f).obj),
    ∃ (D : SemifreeModule R.obj) (a : x.basis → D.basis →₀ (koszulAlgebra f).obj.carrier),
      (∀ c : zeroCycles R, x.toDGModule.IsTorsionAt (zeroCyclesMap (koszulIncl f) c).1 →
        D.toDGModule.IsTorsionAt c.1) ∧
      IsDualOver x D a (𝟙 R.obj) (koszulIncl f).hom (𝟙 (koszulAlgebra f).obj) ∧
      ∀ (R' : CommDGAlgCat.{u} k) (ψ : R ⟶ R') (f' : Fin r → zeroCycles R')
        (h : ∀ a, zeroCyclesMap ψ (f a) = f' a) (T : CommDGAlgCat.{u} k),
        IsDualOver x D a (ψ ≫ tensorLeft R' T).hom (tensorMap (koszulIncl f') (𝟙 T)).hom
          (koszulMap ψ h ≫ tensorLeft (koszulAlgebra f') T).hom
  | 0, f, x => by
    refine ⟨x, fun i => Finsupp.single i 1, fun c hc => hc, isDualOver_id x (𝟙 R.obj),
      fun R' ψ f' h T => ?_⟩
    show IsDualOver x x _ (ψ ≫ tensorLeft R' T).hom (tensorMap (𝟙 R') (𝟙 T)).hom
      (ψ ≫ tensorLeft R' T).hom
    rw [tensorMap_id]
    exact isDualOver_id x _
  | r + 1, f, x => by
    let hc := oneCell_isOddCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2
    obtain ⟨D, b, htor, hb₀, hb⟩ := exists_koszulDual_torsion (Fin.init f) (hc.restriction x)
    refine ⟨D, _, fun c hx => htor c (IsOddCell.isTorsionAt_restriction hc
        (zeroCyclesMap (koszulIncl (Fin.init f)) c).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) c).2.2 hx),
      isDualOver_cell_id hc hb₀, fun R' ψ f' h T => ?_⟩
    exact isDualOver_oneCell_comp (R := R)
      (hb₁ := (zeroCyclesMap (koszulIncl (Fin.init f')) (f' (Fin.last r))).2.1)
      (hdb₁ := (zeroCyclesMap (koszulIncl (Fin.init f')) (f' (Fin.last r))).2.2)
      (koszulMap ψ fun a => h a.castSucc)
      (map_last_cycle ψ (koszulIncl_koszulMap ψ fun a => h a.castSucc) (h (Fin.last r)))
      (koszulIncl (Fin.init f')) (hb R' ψ (Fin.init f') (fun a => h a.castSucc) T)

/-- **Koszul algebras are self-dual, and the dual module is torsion at every function.** -/
theorem exists_koszulDual_isTorsionAt {r : ℕ} (f : Fin r → zeroCycles R)
    (x : SemifreeModule (koszulAlgebra f).obj) :
    ∃ (D : SemifreeModule R.obj) (a : x.basis → D.basis →₀ (koszulAlgebra f).obj.carrier),
      (∀ b, D.toDGModule.IsTorsionAt (f b).1) ∧
      IsDualOver x D a (𝟙 R.obj) (koszulIncl f).hom (𝟙 (koszulAlgebra f).obj) ∧
      ∀ (R' : CommDGAlgCat.{u} k) (ψ : R ⟶ R') (f' : Fin r → zeroCycles R')
        (h : ∀ a, zeroCyclesMap ψ (f a) = f' a) (T : CommDGAlgCat.{u} k),
        IsDualOver x D a (ψ ≫ tensorLeft R' T).hom (tensorMap (koszulIncl f') (𝟙 T)).hom
          (koszulMap ψ h ≫ tensorLeft (koszulAlgebra f') T).hom := by
  obtain ⟨D, a, htor, h⟩ := exists_koszulDual_torsion f x
  refine ⟨D, a, fun b => htor (f b) ?_, h⟩
  obtain ⟨e, he, hde⟩ := exists_koszulGen f b
  exact DGModule.isTorsionAt_of_d_eq he hde

/-- **Koszul algebras are self-dual.** -/
theorem exists_koszulDual {r : ℕ} (f : Fin r → zeroCycles R)
    (x : SemifreeModule (koszulAlgebra f).obj) :
    ∃ (D : SemifreeModule R.obj) (a : x.basis → D.basis →₀ (koszulAlgebra f).obj.carrier),
      IsDualOver x D a (𝟙 R.obj) (koszulIncl f).hom (𝟙 (koszulAlgebra f).obj) ∧
      ∀ (R' : CommDGAlgCat.{u} k) (ψ : R ⟶ R') (f' : Fin r → zeroCycles R')
        (h : ∀ a, zeroCyclesMap ψ (f a) = f' a) (T : CommDGAlgCat.{u} k),
        IsDualOver x D a (ψ ≫ tensorLeft R' T).hom (tensorMap (koszulIncl f') (𝟙 T)).hom
          (koszulMap ψ h ≫ tensorLeft (koszulAlgebra f') T).hom := by
  obtain ⟨D, a, -, h⟩ := exists_koszulDual_torsion f x
  exact ⟨D, a, h⟩

end DerivedGeometry
