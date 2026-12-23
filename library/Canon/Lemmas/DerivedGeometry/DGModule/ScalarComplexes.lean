import Canon.Lemmas.ComplementaryLemmas.DGModuleCategory
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# The complexes of modules over the ground ring beneath dg modules

The scalars act on a dg module over any dg algebra, and the differential is linear for them.  So
the pieces of a dg module form a complex of modules over the ground ring.

## Main definitions and results

* `DerivedGeometry.DGModule.scalarComplex A`: dg modules over `A` as complexes over the ground ring;
* `DerivedGeometry.DGModule.quasiIso_scalarComplex_map`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A) {N : DGModule A}

attribute [local instance] ComplementaryLemmas.DGModules.groundModule

/-- A piece of a dg module, as a module over the ground ring. -/
def scalarPiece (n : ℤ) : Submodule k M.carrier where
  toAddSubmonoid := (M.deg n).toAddSubmonoid
  smul_mem' c _ hx := ComplementaryLemmas.DGModules.smul_mem M c hx

/-- The differential between two pieces. -/
def scalarDifferential (n : ℤ) :
    ModuleCat.of k (scalarPiece M (n + 1)) ⟶ ModuleCat.of k (scalarPiece M n) :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨M.d x.1, by
        have h : M.d x.1 ∈ M.deg (n + 1 - 1) := M.d_mem x.2
        rwa [add_sub_cancel_right] at h⟩
      map_add' := fun x y => Subtype.ext (map_add M.d x.1 y.1)
      map_smul' := fun c x => Subtype.ext (ComplementaryLemmas.DGModules.d_smul M c x.1) }

theorem scalarDifferential_comp (n : ℤ) :
    scalarDifferential M (n + 1) ≫ scalarDifferential M n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (M.d_d x.1))

/-- The complex of the pieces of a dg module, over the ground ring. -/
def pieces : ChainComplex (ModuleCat.{u} k) ℤ :=
  ChainComplex.of (fun n => ModuleCat.of k (scalarPiece M n)) (scalarDifferential M)
    (scalarDifferential_comp M)

/-- An element of the complex of pieces, in the module. -/
def pieceVal (n : ℤ) (x : (pieces M).X n) : M.carrier :=
  (show scalarPiece M n from x).1

theorem pieceVal_mem (n : ℤ) (x : (pieces M).X n) : pieceVal M n x ∈ M.deg n :=
  (show scalarPiece M n from x).2

theorem pieceVal_injective (n : ℤ) : Function.Injective (pieceVal M n) :=
  Subtype.val_injective

theorem exists_pieceVal {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) : ∃ y, pieceVal M n y = x :=
  ⟨(⟨x, hx⟩ : scalarPiece M n), rfl⟩

theorem pieceVal_d {i j : ℤ} (h : j + 1 = i) (x : (pieces M).X i) :
    pieceVal M j ((pieces M).d i j x) = M.d (pieceVal M i x) := by
  subst h
  exact congrArg (fun φ : (pieces M).X (j + 1) ⟶ (pieces M).X j => pieceVal M j (φ x))
    (ChainComplex.of_d (fun n => ModuleCat.of k (scalarPiece M n)) (scalarDifferential M) j)

variable {M}

/-- The map of complexes of pieces of a map of dg modules. -/
def piecesMap (f : M ⟶ N) : pieces M ⟶ pieces N where
  f n := ModuleCat.ofHom (X := scalarPiece M n) (Y := scalarPiece N n)
    { toFun := fun x => ⟨f.toLinearMap x.1, f.map_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add f.toLinearMap x.1 y.1)
      map_smul' := fun c x => Subtype.ext (f.toLinearMap.map_smul (algebraMap k A.carrier c) x.1) }
  comm' i j h := ModuleCat.hom_ext (LinearMap.ext fun x => pieceVal_injective N j
    ((pieceVal_d N h _).trans ((f.map_d (pieceVal M i x)).symm.trans
      (congrArg f.toLinearMap (pieceVal_d M h x)).symm)))

variable (A) in
/-- Dg modules as complexes of modules over the ground ring. -/
def scalarComplex : DGModule A ⥤ ChainComplex (ModuleCat.{u} k) ℤ where
  obj := pieces
  map := piecesMap

/-- A quasi-isomorphism of dg modules is one of complexes. -/
theorem quasiIso_scalarComplex_map {f : M ⟶ N} (hf : quasiIsomorphisms A f) :
    QuasiIso ((scalarComplex A).map f) := by
  refine (quasiIso_iff _).2 fun n => ?_
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1) (by simp) (by simp)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [add_sub_cancel_right]
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨x, hx, w, hw, e⟩ := (hf (m + 1)).1 (pieceVal N _ z) ⟨pieceVal_mem N _ z,
      (pieceVal_d N rfl z).symm.trans (congrArg (pieceVal N m) hz)⟩
    obtain ⟨x, rfl⟩ := exists_pieceVal M hx.1
    obtain ⟨w, rfl⟩ := exists_pieceVal N hw
    refine ⟨x, -w, pieceVal_injective M m ((pieceVal_d M rfl x).trans hx.2),
      pieceVal_injective N (m + 1) ?_⟩
    show pieceVal N (m + 1) z = f.toLinearMap (pieceVal M (m + 1) x) +
      pieceVal N (m + 1) ((pieces N).d (m + 1 + 1) (m + 1) (-w))
    rw [map_neg]
    show _ = _ + -pieceVal N (m + 1) ((pieces N).d (m + 1 + 1) (m + 1) w)
    rw [pieceVal_d N rfl, e]
    abel
  · obtain ⟨y, hy, e⟩ := (hf (m + 1)).2 (pieceVal M _ x) ⟨pieceVal_mem M _ x,
      (pieceVal_d M rfl x).symm.trans (congrArg (pieceVal M m) hx)⟩
      ⟨pieceVal N _ w, pieceVal_mem N _ w,
        ((congrArg (pieceVal N _) hw).trans (pieceVal_d N rfl w)).symm⟩
    obtain ⟨y, rfl⟩ := exists_pieceVal M hy
    exact ⟨y, pieceVal_injective M _ ((pieceVal_d M rfl y).trans e).symm⟩

end DerivedGeometry.DGModule

end
