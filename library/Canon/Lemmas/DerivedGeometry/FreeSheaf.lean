import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.DerivedGeometry.StructureSheaf

/-!
# The shifts of the structure sheaf

On every prestack the free modules on one generator of degree `l` form a quasi-coherent sheaf
`O[l]`, whose module at a dg point is free on one generator of degree `l` over the algebra of the
point; `O[0]` is the structure sheaf.

## Main definitions and results

* `DerivedGeometry.Prestack.freeSheaf Y l`: the sheaf `O[l]`, with
  `DerivedGeometry.Prestack.valueTuple_freeSheaf`.
* `DerivedGeometry.DGModule.homologyVanishes_of_d_eq_one`: modules over an algebra in which `1`
  bounds have no homology.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The differential of a free module acts on the coefficients. -/
theorem extendD_zero_single (A : DGAlgCat.{u} k) {ι : Type u} (δ : ι → (ι →₀ A.carrier))
    (hδ : ∀ i, δ i = 0) (i : ι) (c : A.carrier) :
    SemifreeModule.extendD A δ (Finsupp.single i c) = Finsupp.single i (A.d c) := by
  rw [SemifreeModule.extendD_single, hδ, smul_zero, add_zero]

section Homology

variable {A : DGAlgCat.{u} k} {l n : ℤ}

/-- A free module on one generator of degree `l` has no homology in degree `n` if the algebra has
nothing in degree `n - l`. -/
theorem homologyVanishes_free (h : ∀ r ∈ A.deg (n - l), r = 0) :
    (SemifreeModule.free A fun _ : PUnit.{u + 1} => l).toDGModule.HomologyVanishes n :=
  fun x hx => by
  have h0 : x = 0 := Finsupp.ext fun i => h _ (hx.1 i)
  exact h0 ▸ zero_mem _

/-- If `1` does not bound, the generator is a nonzero class in degree `l`. -/
theorem not_homologyVanishes_free (h : ∀ e ∈ A.deg 1, A.d e ≠ 1) :
    ¬ (SemifreeModule.free A fun _ : PUnit.{u + 1} => l).toDGModule.HomologyVanishes l := by
  intro hv
  let M := SemifreeModule.free A fun _ : PUnit.{u + 1} => l
  have hd : M.toDGModule.d (M.gen PUnit.unit).val = 0 :=
    (extendD_zero_single A M.differential (fun _ => rfl) PUnit.unit 1).trans
      ((congrArg _ (DGAlgCat.d_unit A)).trans (Finsupp.single_zero _))
  obtain ⟨y, hy, hdy⟩ := hv ⟨(M.gen PUnit.unit).mem, hd⟩
  let z : PUnit.{u + 1} →₀ A.carrier := y
  have hz : z = Finsupp.single PUnit.unit (z PUnit.unit) := Finsupp.unique_ext
    (Finsupp.single_eq_same).symm
  have hdz : Finsupp.single PUnit.unit (A.d (z PUnit.unit)) = Finsupp.single PUnit.unit 1 :=
    ((extendD_zero_single A M.differential (fun _ => rfl) PUnit.unit _).symm.trans
      (congrArg _ hz.symm)).trans hdy
  refine h (z PUnit.unit) ?_ (Finsupp.single_injective PUnit.unit hdz)
  have h1 : z PUnit.unit ∈ A.deg (l + 1 - l) := hy PUnit.unit
  rwa [add_sub_cancel_left] at h1

/-- If `1` bounds, every module is acyclic. -/
theorem DGModule.homologyVanishes_of_d_eq_one {e : A.carrier} (he : e ∈ A.deg 1) (hde : A.d e = 1)
    (M : DGModule A) (j : ℤ) : M.HomologyVanishes j := fun x ⟨hx, hdx⟩ => by
  refine ⟨e • x, add_comm (1 : ℤ) j ▸ M.smul_mem he hx, ?_⟩
  rw [M.d_smul x he, hde, show M.d x = 0 from hdx, smul_zero, smul_zero, add_zero, one_smul]

end Homology

namespace Prestack

variable [Algebra ℚ k] (Y : Prestack k) (l : ℤ)

theorem freeFamily_mem :
    ((homVertexEquiv _ _ (dgPoints.algebra Y ≫ freeSection fun _ : PUnit.{u + 1} => l),
      NFin.pt.{u + 1} 1) :
      ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (QCohTensor Y).obj (op ⦋0⦌) :=
  vertex_mem_QCohTensor Y _ _
    (by rw [Category.assoc, freeSection_toAlgebra, Category.comp_id])
    (by rw [Category.assoc, freeSection_toNFin, SSet.comp_const])
    (fun _ => isCoCartesianEdge_freeSection _ _)

/-- The sheaf `O[l]`: at every dg point the free module on one generator of degree `l`. -/
def freeSheaf : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, freeFamily_mem Y l⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The module of `O[l]` at a dg point is free on one generator of degree `l`. -/
theorem valueTuple_freeSheaf (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    valueTuple Y (freeSheaf Y l) y =
      freeSectionTuple (fun _ : PUnit.{u + 1} => l) (algebraOf ((dgPoints.algebra Y).app _ y)) :=
  congrArg tupleOf ((evaluation_eq_section Y y (freeSheaf Y l).1).trans
    (congrArg (fun φ : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k => φ.app _ y)
      ((homVertexEquiv _ _).symm_apply_apply
        (dgPoints.algebra Y ≫ freeSection fun _ : PUnit.{u + 1} => l))))

/-- `O[l]` has no homology below degree `l`, semifree algebras being connective. -/
theorem homologyVanishes_freeSheaf_of_lt (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) {n : ℤ}
    (hn : n < l) (a : Fin (valueTuple Y (freeSheaf Y l) y).index.card) :
    ((valueTuple Y (freeSheaf Y l) y).obj a).toDGModule.HomologyVanishes n := by
  revert a
  rw [valueTuple_freeSheaf]
  intro a
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ y)).2
  exact homologyVanishes_free fun _ hr => G.eq_zero_of_neg (by omega) hr

/-- If `1` does not bound in the algebra of a dg point, `O[l]` has homology in degree `l` there. -/
theorem not_homologyVanishes_freeSheaf (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ e ∈ (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj.deg 1,
      (algebraOf ((dgPoints.algebra Y).app _ y)).1.obj.d e ≠ 1) :
    ¬ ∀ a, ((valueTuple Y (freeSheaf Y l) y).obj a).toDGModule.HomologyVanishes l := by
  rw [valueTuple_freeSheaf]
  exact fun ha => not_homologyVanishes_free h (ha (0 : Fin 1))

end Prestack

end DerivedGeometry
