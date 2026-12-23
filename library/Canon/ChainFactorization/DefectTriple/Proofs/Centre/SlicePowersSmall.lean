import Canon.Bridge.Proofs.FactorizationHomology.Properties.Singles
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.MarkedPowers
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.SectionsSmall.Algebras

/-!
# Small fillers of powers along the slice over a cube

The ∞-operad of framed manifolds has small sets of simplices, the pieces lying in some
`ℝ^r × ℝ^n`, so a slice of the families of single cubes under a cube has small sets of
simplices.  A power of a symmetric monoidal ∞-category with small fillers along such a slice has
fibres with small fillers, and so have its parts on the diagrams that send marked edges to
coCartesian edges.

## Main results

* `FieldTheoryResults.DefectTriple.small_frOp_obj`
* `FieldTheoryResults.DefectTriple.small_altSlice_singleCubes`
* `FieldTheoryResults.DefectTriple.hasSmallFillers_fibre_markedPowers`
* `FieldTheoryResults.DefectTriple.hasSmallFillers_fibre_slicePowers`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The ∞-operad of framed manifolds has small sets of simplices. -/
theorem small_frOp_obj (n : ℕ) (d : SimplexCategoryᵒᵖ) : Small.{0} ((FrOp.{w} n).obj d) := by
  let J := SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))
  have : Small.{0} (FrFam.{w} n) :=
    inferInstanceAs (Small.{0} (Σ k : ULift.{w} ℕ, (Fin k.down → Piece n)))
  refine small_of_injective (α := EnrichedFunctor SSet J (FrFam.{w} n))
    (β := Σ o : J → FrFam.{w} n, ∀ i j : J, (i ⟶[SSet] j) ⟶ (o i ⟶[SSet] o j))
    (f := fun S => ⟨S.obj, S.map⟩) ?_
  rintro ⟨o, m, _, _⟩ ⟨o', m', _, _⟩ h
  cases h
  rfl

/-- A slice of a simplicial set with small sets of simplices under a small diagram has small sets
of simplices. -/
theorem small_altSlice_obj {K C : SSet.{u}} (hK : ∀ d, Small.{w} (K.obj d))
    (hC : ∀ d, Small.{w} (C.obj d)) (p : K ⟶ C) (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((altSlice p).obj d) := by
  have : Small.{w} ((K ⊗ stdSimplex.obj d.unop) ⊗ Δ[1] ⟶ C) :=
    small_hom (small_obj_tensor (small_obj_tensor hK fun _ => Countable.toSmall _)
      fun _ => Countable.toSmall _) hC
  have : Small.{w} (stdSimplex.obj d.unop ⟶ C) := small_hom (fun _ => Countable.toSmall _) hC
  exact small_of_injective (f := fun x : (altSlice p).obj d => x.1) Subtype.val_injective

/-- The slice of the families of single cubes under a cube has small sets of simplices. -/
theorem small_altSlice_singleCubes (d : ℕ)
    (s : (Δ[0] : SSet.{w}) ⟶ (singleCubes.{w} d : SSet.{w})) (m : SimplexCategoryᵒᵖ) :
    Small.{0} ((altSlice s).obj m) :=
  small_altSlice_obj (fun _ => Countable.toSmall _) (fun k =>
    have := small_frOp_obj.{w} d k
    have : Small.{0} ((cubeFamilies.{w} d : SSet.{w}).obj k) :=
      small_of_injective (f := Subtype.val) Subtype.val_injective
    small_of_injective (f := Subtype.val) Subtype.val_injective) s m

variable {O V : SSet.{u}} {q : V ⟶ NFin.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}}

/-- The fibres of the marked powers along a small family have small fillers. -/
theorem hasSmallFillers_fibre_markedPowers (hq : IsSymmetricMonoidal q)
    (h : HasSmallFillers.{w} (underlying q : SSet.{u})) (hO : ∀ d, Small.{w} (O.obj d))
    (M : Set (O _⦋1⦌)) (x : NFin.{u} _⦋0⦌) :
    HasSmallFillers.{w} (InfinityCat.fibre (markedPowers.proj q β M) x : SSet.{u}) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hY : HasSmallFillers.{w} (InfinityCat.fibre (powers.proj q β) x : SSet.{u}) :=
    (hasSmallFillers_functorFibre q (hasSmallFillers_symmetricMonoidal_total h)
      (hasSmallFillers_of_small small_NFin_obj) hO _).of_iso
        (fibreIsoOfIsPullback (isPullback_powers q β) x)
  let P : (powers q β).Subcomplex := markedPowers q β M
  let i : (InfinityCat.fibre (markedPowers.proj q β M) x : SSet.{u}) ⟶
      (InfinityCat.fibre (powers.proj q β) x : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fibre (markedPowers.proj q β M) x).ι ≫ P.ι)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc]
        exact fibre_ι_comp (markedPowers.proj q β M) x))
  have : Mono i := mono_of_mono_fac (Subcomplex.lift_ι _ _)
  refine hY.of_full_mono i fun d z hz => ?_
  have hzP : z.1 ∈ P.obj d := fun v => by
    obtain ⟨y, hy⟩ := hz v
    exact Set.mem_of_eq_of_mem (congrArg Subtype.val hy).symm
      ((vertex_mem_fullSubcomplex_iff _).1 y.1.2)
  exact ⟨⟨⟨z.1, hzP⟩, z.2⟩, rfl⟩

/-- **The fibres of the marked powers along the slice over a cube have small fillers**, in a
tensor presentable symmetric monoidal ∞-category. -/
theorem hasSmallFillers_fibre_slicePowers {d : ℕ} {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    (s : (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1}))
    {β : altSlice s ⊗ NFin.{1} ⟶ NFin.{1}} (M : Set ((altSlice s) _⦋1⦌)) (x : NFin.{1} _⦋0⦌) :
    HasSmallFillers.{0} (InfinityCat.fibre (markedPowers.proj C.proj β M) x : SSet.{1}) := by
  have := C.isSymmetricMonoidal
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := C.proj)).1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have : Quasicategory (underlying C.proj : SSet.{1}) := quasicategory_fibre C.proj _
  exact hasSmallFillers_fibre_markedPowers C.isSymmetricMonoidal
    (hasSmallFillers_of_locallySmall hC.2.2.1.2.1) (small_altSlice_singleCubes d s) M x

end FieldTheoryResults.DefectTriple

end
