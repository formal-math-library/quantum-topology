import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellularStep

/-!
# Lifting strict families along a cellular family

Let `c` be a cellular family of points in a semifree algebra `R`, and let a strict family of
dimension `m` in `S` restrict to the lower dimensions as the images of `c` under given maps out of
`R`. Then these maps extend to `Δᵐ`, and there is a strict family of dimension `m + 1` whose face
`0` is the image of `c` and whose other faces are those of the degenerate family.

* `DerivedGeometry.CellularPoints.exists_filler`: the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum MvPolynomial
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  {p : K ⟶ nerve (PolynomialAlgebraCat k)} {R S : CommDGAlgCat.{u} k} {m : ℕ}
  {c : PointsFamily p (cycleAlgebra R)}

namespace CellularPoints

/-- **Strict families with prescribed boundary lift along a cellular family.** -/
theorem exists_filler (hc : CellularPoints c) (c' : (strictPoints p S).obj (op ⦋m⦌))
    (g : ∀ (r : ℕ) (_ : op ⦋m⦌ ⟶ op ⦋r⦌), r < m → (R ⟶ (tensorForms S).obj (op ⦋r⦌)))
    (hg : ∀ (r r' : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (φ : op ⦋r⦌ ⟶ op ⦋r'⦌) (hr : r < m) (hr' : r' < m),
      g r θ hr ≫ (tensorForms S).map φ = g r' (θ ≫ φ) hr')
    (hgc : ∀ (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m),
      (strictPoints p S).map θ c' = c.postcomp (cycleAlgebraMap (g r θ hr))) :
    ∃ a : R ⟶ (tensorForms S).obj (op ⦋m⦌),
      (∀ (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m), a ≫ (tensorForms S).map θ = g r θ hr) ∧
      ∃ h : (strictPoints p S).obj (op ⦋m + 1⦌),
        (strictPoints p S).map (SimplexCategory.δ (0 : Fin (m + 2))).op h =
            c.postcomp (cycleAlgebraMap a) ∧
          ∀ j, j ≠ 0 → (strictPoints p S).map (SimplexCategory.δ j).op h =
            (strictPoints p S).map (SimplexCategory.δ j).op
              ((strictPoints p S).map (SimplexCategory.σ (0 : Fin (m + 1))).op c') := by
  classical
  let T' := (tensorForms S).obj (op ⦋m + 1⦌)
  let s := (strictPoints p S).map (SimplexCategory.σ (0 : Fin (m + 1))).op c'
  have hs₀ : familyFaces s 0 = c' := by
    show (strictPoints p S).map _ ((strictPoints p S).map _ c') = c'
    rw [← Functor.map_comp_apply, ← op_comp, ← Fin.castSucc_zero,
      SimplexCategory.δ_comp_σ_self, op_id, Functor.map_id_apply]
  obtain ⟨y₀, hy₀, hbd₀⟩ := exists_values hc g hg
  have hempty : ∀ {l : SimplexCategoryᵒᵖ} (σ : ((K.skeleton 0 : K.Subcomplex) : SSet).obj l),
      False := fun {l} σ => show σ.1 ∈ (⊥ : K.Subcomplex).obj l from
    SSet.skeleton_zero (X := K) ▸ σ.2
  let A₀ : PartialLift hc g (familyFaces s) 0 :=
    { y := y₀
      y_mem := hy₀
      y_map := hbd₀
      d_y := fun _ hi => absurd hi (Nat.not_lt_zero _)
      family := { point := fun σ => (hempty σ).elim, map_point := fun _ σ => (hempty σ).elim }
      horn := fun _ _ => PointsFamily.ext (funext fun _ => funext fun σ => (hempty σ).elim)
      top := fun n hn => absurd hn (Nat.not_lt_zero n) }
  choose next hstable hmono using fun N (A : PartialLift hc g (familyFaces s) N) =>
    exists_succ (fun r θ hr => (congrArg _ hs₀).trans (hgc r θ hr)) A
  let seq : ∀ N, PartialLift hc g (familyFaces s) N := Nat.rec A₀ next
  obtain ⟨h, hh⟩ := PointsFamily.exists_of_skeleta (p := p) (B := cycleAlgebra T')
    (P := fun N f => f = (seq N).family)
    (fun f => PointsFamily.ext (funext fun _ => funext fun σ => (hempty σ).elim))
    (fun N f hf => ⟨_, by rw [hf]; exact hmono N (seq N), rfl⟩)
  have hstab : ∀ x M, hc.gens.degree x < M →
      (seq M).y x = (seq (hc.gens.degree x + 1)).y x := by
    intro x M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => exact (hstable M (seq M) x hM).trans ih
  let y : hc.gens.Index → ((tensorForms S).obj (op ⦋m⦌)).obj.carrier :=
    fun x => (seq (hc.gens.degree x + 1)).y x
  have hy : ∀ x, y x ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (hc.gens.degree x : ℤ) :=
    fun x => (seq (hc.gens.degree x + 1)).y_mem x
  have hd : ∀ x, ((tensorForms S).obj (op ⦋m⦌)).obj.d (y x) =
      hc.gens.extend y (R.obj.d (hc.gens.gen x)) := fun x => by
    rw [hc.gens.extend_congr hy (seq (hc.gens.degree x + 1)).y_mem
      (fun l hl => (hstab l (hc.gens.degree x + 1) (by omega)).symm)
      (R.obj.d_mem (hc.gens.gen_mem x))]
    exact (seq (hc.gens.degree x + 1)).d_y x (Nat.lt_succ_self _)
  refine ⟨hc.gens.lift hy hd, fun r θ hr => hc.gens.hom_ext fun x => ?_, h,
    PointsFamily.ext (funext fun l => funext fun σ => AlgHom.ext fun z => Subtype.ext ?_),
    fun j hj => PointsFamily.ext (funext fun l => funext fun σ => ?_)⟩
  · show ((tensorForms S).map θ).hom.toAlgHom (hc.gens.extend y (hc.gens.gen x)) = _
    rw [hc.gens.extend_gen hy]
    exact (seq (hc.gens.degree x + 1)).y_map r θ hr x
  · have hA : ∀ {n : ℕ} (w : ((tensorForms R).obj (op ⦋n⦌)).obj.carrier),
        ((tensorFormsHom (hc.gens.lift hy hd)).app (op ⦋n⦌)).hom.toAlgHom w =
          hc.gens.valuesHom hy (op ⦋n⦌) w := fun {n} w => by
      apply (formsCoefficients _ n).injective
      rw [formsCoefficients_tensorFormsHom, hc.gens.formsCoefficients_valuesHom]
      rfl
    induction l using Opposite.rec with
    | op l =>
    induction l using SimplexCategory.rec with
    | _ l =>
    let N := l + 1
    refine Eq.trans ?_ (hA (c.point σ z).1).symm
    refine Eq.trans ?_ (hc.agree_of_variables hy (seq N).family (fun n hn τ i =>
      ((seq N).top n hn τ i).trans
        (hc.gens.valuesHom_congr _ hy (fun x hx => hstab x N (by omega))
          (hc.point_X_mem_below n τ i))) σ (SSet.mem_skeleton _ _ (Nat.lt_succ_self l)) z)
    rw [← hh N]
    rfl
  · have hN := hh (l.unop.len + 1)
    have e := congrArg (fun d => PointsFamilyOn.value d σ
      (SSet.mem_skeleton (X := K) (i := l.unop.len) σ (Nat.lt_succ_self _)))
      ((seq (l.unop.len + 1)).horn j hj)
    rw [← hN] at e
    exact e

end CellularPoints

end DerivedGeometry
