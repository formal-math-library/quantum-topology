import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.AmpleSheaf.Sanity.Witnesses
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.QuotientStack.Sanity
import Canon.InfinityCat.Models.TensorObject
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.NotAmple
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.CopiesOfPoint
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.FreeFamilySheaf
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ZeroHomologyIso
import Canon.Lemmas.DerivedGeometry.LoopAxes
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Existence
import Canon.Lemmas.DerivedGeometry.ShiftInverse
import Canon.Lemmas.DerivedGeometry.UnitLocusQuotient
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit
import Canon.Lemmas.InfinityCat.Operators.InvertibleEnd
import Canon.Lemmas.InfinityCat.Operators.SectionColour
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Example
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Unit
import Canon.Lemmas.DerivedGeometry.AffineTruncation

/-!
# Tests for line bundles and ampleness

* In the families of elements of a join-semilattice the tensor product of a family is its join
  and nothing else (`isTensorOf_iff_eq_sup`), so in `{0 < 1}` the product of two `0` is not `1`.
  In the sets with the cartesian product it is the product of the family (`isTensorOf_types_iff`).
* A tensor product of the empty family is a unit vertex and conversely
  (`isTensorOf_empty_iff`), and one of a pair is a tensor product of two objects
  (`isTensorOf_pair_iff`).
* The structure sheaf is a line bundle and all its powers are itself; on the point a negative
  shift of it is no line bundle, not being connective, and neither is the zero sheaf, which is
  connective and has no inverse.  Over a field of characteristic zero no positive shift is
  one either: it is connective with inverse the opposite shift, which is not.
* On the point the line bundles are the invertible modules over the ground ring
  (`isLineBundle_point_iff`), so a sum of two structure sheaves is none, and over the ring of two
  planes glued along a hyperbola there is one that is not trivial, nor is its square.
* The structure sheaf of the point is ample and gives an ample linearisation for the identity; on
  infinitely many copies of the point it is a line bundle that is not ample, as a section locus
  that is affine lies in one copy.
* Sections are taken on the classical truncation: the structure sheaf is ample on a prestack that
  has the point as classical truncation but is not affine (`isAmpleOnClassicalPoints_loopAxes`).
* On the spectrum of a ring the ample sheaves are all line bundles and nothing else
  (`isAmpleOnClassicalPoints_point_iff`), and their restrictions to quasi-compact open subschemes
  are ample.
* On the derived stack of a scheme the line bundle of an invertible sheaf is ample exactly if the
  sheaf is ample on the scheme (`exists_isAmpleOnClassicalPoints_iff_isAmple`).  So on the
  projective line `𝒪(1)` is ample, and `𝒪(-1)` and the structure sheaf are not.
* For a trivial action of `G` on `Y` a line bundle with the trivial linearisation is ample exactly
  if it is ample on `Y`, so `𝒪(1)` gives one on the projective line, and for the projection of the
  point to `pt/G` every line bundle is an ample linearisation.  There is a quotient stack without
  any, and over a field the structure sheaf of `pt/G` itself, with the trivial action of the trivial
  group, is a line bundle that is not ample.
* For a group that acts on itself by translations the quotient is the point, and the structure sheaf
  of the point is an ample linearisation (`exists_isQuotientStack_translation`).
-/

namespace DerivedGeometry.AmpleSheafSanity

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

/-- A tensor product of the empty family is a unit vertex and conversely. -/
theorem isTensorOf_empty_iff {V : SSet.{u}} (q : V ⟶ NFin.{u}) (t : V _⦋0⦌) :
    InfinityCat.IsTensorOf q ![] t ↔ InfinityCat.IsUnitVertex q t := by
  constructor
  · rintro ⟨w, -, e, hc, he⟩
    exact ⟨e.edge, he, hc, e.tgt_eq⟩
  · rintro ⟨e, he, hc, h0⟩
    exact ⟨V.δ 1 e, fun i => i.elim0, SSet.Edge.mk e rfl h0, hc, he⟩

/-- A tensor product of a pair is a tensor product of two objects and conversely. -/
theorem isTensorOf_pair_iff {V : SSet.{u}} (q : V ⟶ NFin.{u}) (x y t : V _⦋0⦌) :
    InfinityCat.IsTensorOf q ![x, y] t ↔ InfinityCat.IsTensorProductOf q x y t := by
  constructor
  · rintro ⟨w, hρ, e, hc, he⟩
    obtain ⟨e₁, hc₁, he₁⟩ := hρ 0
    obtain ⟨e₂, hc₂, he₂⟩ := hρ 1
    exact ⟨e.edge, e₁.edge, e₂.edge, hc, hc₁, hc₂, e₁.src_eq.trans e.src_eq.symm,
      e₂.src_eq.trans e.src_eq.symm, he, he₁, he₂, e.tgt_eq, e₁.tgt_eq, e₂.tgt_eq⟩
  · rintro ⟨e, e₁, e₂, hc, hc₁, hc₂, h₁, h₂, he, he₁, he₂, ht, hx, hy⟩
    refine ⟨V.δ 1 e, fun i => ?_, SSet.Edge.mk e rfl ht, hc, he⟩
    fin_cases i
    · exact ⟨SSet.Edge.mk e₁ h₁ hx, hc₁, he₁⟩
    · exact ⟨SSet.Edge.mk e₂ h₂ hy, hc₂, he₂⟩

variable {L : Type w} [SemilatticeSup L] [OrderBot L]

/-- The member of a one-member family. -/
def vertexOf (a : L) : (nerve (JoinFam L)) _⦋0⦌ :=
  ComposableArrows.mk₀ (JoinFam.point a)

/-- The join of a family is a tensor product of it. -/
theorem isTensorOf_sup {n : ℕ} (x : Fin n → L) :
    InfinityCat.IsTensorOf (JoinFam.proj L) (fun i => vertexOf (x i))
      (vertexOf (Finset.univ.sup x)) := by
  have hf : JoinFam.push (FinPtd.fold.{w} n) x = fun _ => Finset.univ.sup x := funext fun b => by
    refine le_antisymm (JoinFam.push_le _ _ fun a _ => Finset.le_sup (Finset.mem_univ a))
      (Finset.sup_le fun a _ => JoinFam.le_push _ _
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  refine ⟨ComposableArrows.mk₀ (⟨n, x⟩ : JoinFam L), fun i => ?_, ?_⟩
  · exact ⟨SSet.Edge.mk (ComposableArrows.mk₁ (JoinFam.toPush (FinPtd.rho.{w} n i) x))
      (JoinFam.δ_one_mk₁ _) ((JoinFam.δ_zero_mk₁ _).trans (congrArg (fun y => ComposableArrows.mk₀
        (⟨1, y⟩ : JoinFam L)) (funext fun b => JoinFam.push_rho i x b))),
      JoinFam.isCoCartesianEdge_toPush _ _, nerveMap_app_mk₁ _ _⟩
  · exact ⟨SSet.Edge.mk (ComposableArrows.mk₁ (JoinFam.toPush (FinPtd.fold.{w} n) x))
      (JoinFam.δ_one_mk₁ _) ((JoinFam.δ_zero_mk₁ _).trans (congrArg (fun y => ComposableArrows.mk₀
        (⟨1, y⟩ : JoinFam L)) hf)),
      JoinFam.isCoCartesianEdge_toPush _ _, nerveMap_app_mk₁ _ _⟩

/-- A coCartesian edge from a family to a one-member family takes it to its pushforward. -/
theorem eq_push_of_edge {n : ℕ} (y : Fin n → L) (a : L) (α : FinPtd.of.{w} n ⟶ FinPtd.of 1)
    (e : SSet.Edge (ComposableArrows.mk₀ (⟨n, y⟩ : JoinFam L) : (nerve (JoinFam L)) _⦋0⦌)
      (vertexOf a)) (hc : IsCoCartesianEdge (JoinFam.proj L) e.edge)
    (he : (JoinFam.proj L).app _ e.edge = ComposableArrows.mk₁ α) :
    a = JoinFam.push α y 0 := by
  obtain ⟨X, Y, f, hg⟩ := ComposableArrows.mk₁_surjective e.edge
  obtain rfl : X = (⟨n, y⟩ : JoinFam L) := congrArg
    (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0)
    ((JoinFam.δ_one_mk₁ f).symm.trans ((congrArg _ hg.symm).trans e.src_eq))
  obtain rfl : Y = JoinFam.point a := congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0)
    ((JoinFam.δ_zero_mk₁ f).symm.trans ((congrArg _ hg.symm).trans e.tgt_eq))
  rw [hg] at hc he
  have hp : ComposableArrows.mk₁ ((JoinFam.index L).map f) = ComposableArrows.mk₁ α :=
    (nerveMap_app_mk₁ (JoinFam.index L) f).symm.trans he
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  have hα : f.1 = α := by
    exact hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨h, ⟨hh, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (JoinFam.index L) f).1 hc
    (JoinFam.toPush f.1 y) (𝟙 (FinPtd.of.{w} 1)) (Category.comp_id _)
  refine le_antisymm ?_ (JoinFam.push_le _ _ fun b hb => f.2 b (show Fin 1 from 0) (hα ▸ hb))
  exact (h.2 (show Fin 1 from 0) (show Fin 1 from 0) (congrFun hh (show Fin 1 from 0))).trans
    (le_of_eq (by rw [← hα]; rfl))

/-- In the families of elements of a join-semilattice the join is the only tensor product. -/
theorem isTensorOf_iff_eq_sup {n : ℕ} (x : Fin n → L) (a : L) :
    InfinityCat.IsTensorOf (JoinFam.proj L) (fun i => vertexOf (x i)) (vertexOf a) ↔
      a = Finset.univ.sup x := by
  refine ⟨fun ⟨w, hw, e, hc, he⟩ => ?_, fun h => h ▸ isTensorOf_sup x⟩
  obtain ⟨⟨m, y⟩, rfl⟩ := ComposableArrows.mk₀_surjective w
  obtain rfl : m = n := by
    have h := congrArg (fun s => (nerve FinPtd.{w}).δ 1 s) he
    have h' := ((congrArg ((JoinFam.proj L).app (op ⦋0⦌)) e.src_eq).symm.trans
      (δ_naturality_apply _ _ _)).trans (h.trans (NFin.fold n).src_eq)
    exact congrArg (fun s : ComposableArrows FinPtd.{w} 0 => (s.obj 0).down) h'
  have hy : y = x := funext fun i => by
    obtain ⟨e', hc', he'⟩ := hw i
    exact ((eq_push_of_edge y (x i) _ e' hc' he').trans (JoinFam.push_rho i y 0)).symm
  subst hy
  refine (eq_push_of_edge y a _ e hc he).trans (le_antisymm
    (JoinFam.push_le _ _ fun b _ => Finset.le_sup (Finset.mem_univ b))
    (Finset.sup_le fun b _ => JoinFam.le_push _ _
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))))

/-- Non-example: in `{0 < 1}` with the maximum the product of `0` and `0` is not `1`. -/
theorem not_isTensorOf_zero_zero :
    ¬ InfinityCat.IsTensorOf (JoinFam.proj (Fin 2))
      (fun i => vertexOf ((![0, 0] : Fin 2 → Fin 2) i)) (vertexOf 1) := fun h =>
  absurd ((isTensorOf_iff_eq_sup _ _).1 h) (by decide)

/-- The product of `0` and `1` is `1`: the product is of all members. -/
theorem isTensorOf_zero_one :
    InfinityCat.IsTensorOf (JoinFam.proj (Fin 2))
      (fun i => vertexOf ((![0, 1] : Fin 2 → Fin 2) i)) (vertexOf 1) :=
  (isTensorOf_iff_eq_sup _ _).2 (by decide)

/-- In the sets with the cartesian product the tensor products of a family are the sets in bijection
with its product, in which repeated members count as often as they occur. -/
theorem isTensorOf_types_iff {n : ℕ} (X : Fin n → Type) (T : Type) :
    InfinityCat.IsTensorOf TypeProd.proj (fun i => nerveEquiv.symm (TypeProd.single.obj (X i)))
      (nerveEquiv.symm (TypeProd.single.obj T)) ↔ Nonempty ((∀ i, X i) ≃ T) := by
  constructor
  · rintro ⟨w, hw, e, hc, he⟩
    have hs : TypeProd.proj.app _ w = NFin.pt n :=
      (congrArg (TypeProd.proj.app _) e.src_eq).symm.trans ((δ_naturality_apply _ 1 _).trans
        ((congrArg (NFin.δ 1) he).trans (NFin.fold n).src_eq))
    have key : ∀ {Z : Type} (e : Edge w (nerveEquiv.symm (TypeProd.single.obj Z))),
        ∃ (M : Fin n → Type) (f : (TypeProd.fam n).obj M ⟶ TypeProd.single.obj Z),
          w = nerveEquiv.symm ((TypeProd.fam n).obj M) ∧ e.edge = ComposableArrows.mk₁ f := fun e => by
      obtain ⟨M, f, h⟩ := TypeProd.exists_eq_mk₁_of_δ e.edge
        ((congrArg (TypeProd.proj.app _) e.src_eq).trans hs) e.tgt_eq
      exact ⟨M, f, e.src_eq.symm.trans ((congrArg ((nerve TypeProd).δ 1) h).trans
        (nerve.edgeMk f).src_eq), h⟩
    obtain ⟨M, f, hM, hf⟩ := key e
    have hX : ∀ i, Nonempty (X i ≃ M i) := fun i => by
      obtain ⟨e', hc', he'⟩ := hw i
      obtain ⟨M', f', hM', hf'⟩ := key e'
      obtain rfl : M' = M := TypeProd.fam_obj_injective n (nerveEquiv.symm.injective (hM'.symm.trans hM))
      rw [hf'] at hc' he'
      exact TypeProd.nonempty_equiv_of_isCoCartesianEdge f' (TypeProd.evalHom i M') hc'
        (TypeProd.isCoCartesianEdge_evalHom i M') (TypeProd.index_eq_of_proj_app_mk₁ f' _ he')
    rw [hf] at hc he
    obtain ⟨c⟩ := TypeProd.nonempty_equiv_of_isCoCartesianEdge (TypeProd.foldHom M) f
      (TypeProd.isCoCartesianEdge_foldHom M) hc (TypeProd.index_eq_of_proj_app_mk₁ f _ he).symm
    exact ⟨(Equiv.piCongrRight fun i => (hX i).some).trans c⟩
  · rintro ⟨t⟩
    let f : (TypeProd.fam n).obj X ⟶ TypeProd.single.obj T :=
      ⟨FinPtd.fold.{1} n, fun j x => t ((TypeProd.foldHom X).map j x)⟩
    exact ⟨nerveEquiv.symm ((TypeProd.fam n).obj X), fun i => ⟨nerve.edgeMk (TypeProd.evalHom i X),
      TypeProd.isCoCartesianEdge_evalHom i X, nerveMap_app_mk₁ _ _⟩, nerve.edgeMk f,
      TypeProd.isCoCartesianEdge_of_bijective f fun j => t.bijective.comp
        ((TypeProd.isCoCartesianEdge_mk₁_iff _).1 (TypeProd.isCoCartesianEdge_foldHom X) j),
      nerveMap_app_mk₁ _ _⟩

open MonoidalCategory CartesianMonoidalCategory Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- Connectivity of a sheaf here is membership in the connective sheaves. -/
theorem isConnectiveSheaf_iff (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsConnectiveSheaf Y L ↔ L ∈ connectiveSheaves Y :=
  Iff.rfl

/-- The structure sheaf is connective. -/
theorem isConnectiveSheaf_structureSheaf : IsConnectiveSheaf Y (structureSheaf Y) := by
  intro y a i hi
  obtain ⟨R, hR⟩ := tupleOf_evaluation_structureSheaf Y y
  revert a
  rw [hR]
  intro a
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  exact homologyVanishes_free fun _ hr => G.eq_zero_of_neg (by omega) hr

/-- The sheaves are a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_qcohProj : IsCoCartesianFibration (qcohProj Y) := by
  have := quasicategory_dgAlgebra k
  exact (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    Y).isCoCartesianFibration

/-- All powers of the structure sheaf are itself. -/
theorem isPowerOf_structureSheaf (n : ℕ) :
    InfinityCat.IsPowerOf (qcohProj Y) n (structureSheaf Y).1 (structureSheaf Y).1 :=
  (isUnitVertex_structureSheaf Y).isTensorOf_const (isCoCartesianFibration_qcohProj Y) n

/-- Example: the structure sheaf is a line bundle. -/
theorem isLineBundle_structureSheaf : IsLineBundle Y (structureSheaf Y) := by
  refine ⟨isConnectiveSheaf_structureSheaf Y, _, isConnectiveSheaf_structureSheaf Y, _, ?_,
    (isTensorOf_empty_iff _ _).2 (isUnitVertex_structureSheaf Y)⟩
  refine (congrArg (fun x => InfinityCat.IsTensorOf (qcohProj Y) x (structureSheaf Y).1) ?_).mp
    (isPowerOf_structureSheaf Y 2)
  funext i
  fin_cases i <;> rfl

variable (k) in
/-- The point of the ground ring. -/
abbrev groundDGPoint : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
    rfl⟩

/-- Non-example: on the point no shift `O[l]` with `l < 0` is a line bundle. -/
theorem not_isLineBundle_freeSheaf [Nontrivial k] {l : ℤ} (hl : l < 0) :
    ¬ IsLineBundle (Prestack.point k) (freeSheaf (Prestack.point k) l) := fun h =>
  not_homologyVanishes_freeSheaf _ l (groundDGPoint k)
    (d_ne_one_of_iso_ground ⟨Iso.refl _⟩) fun a => h.1 (groundDGPoint k) a l hl

/-- Over a field of characteristic zero `O[l]` and `O[-l]` are inverse to each other on the
point. -/
theorem isTensorOf_freeSheaf_neg {k : Type u} [Field k] [CharZero k] (l : ℤ) :
    InfinityCat.IsTensorOf (qcohProj (Prestack.point k))
      ![(freeSheaf (Prestack.point k) l).1, (freeSheaf (Prestack.point k) (-l)).1]
      (structureSheaf (Prestack.point k)).1 :=
  exists_pair_freeSheaf_neg k l

open InfinityCat.Operators in
/-- Non-example: nor is a shift `O[l]` with `l > 0` a line bundle, although it is connective and
invertible: every inverse of it is isomorphic to `O[-l]`, so is not connective. -/
theorem not_isLineBundle_freeSheaf_of_pos {k : Type u} [Field k] [CharZero k] {l : ℤ}
    (hl : 0 < l) : ¬ IsLineBundle (Prestack.point k) (freeSheaf (Prestack.point k) l) := by
  rintro ⟨-, L', hL', t, ht, ht₀⟩
  have := quasicategory_dgAlgebra k
  let Y := Prestack.point k
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  let x : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := freeSheaf Y l
  let x' : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := freeSheaf Y (-l)
  let o : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := structureSheaf Y
  obtain ⟨w, -, e, he, hpe⟩ := id ht₀
  have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
  have hT := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0) (edgeClass C e)
  obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := x) (y := L') ht hT
  obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf (C := C) ht₀ hT
  obtain ⟨c⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := x) (y := x')
    (t := o.1) (isTensorOf_freeSheaf_neg l) (underlyingColour o).2
  obtain ⟨d⟩ := nonempty_iso_unit_of_isTensorOf (C := C)
    ((isTensorOf_empty_iff _ _).2 (isUnitVertex_structureSheaf Y)) (underlyingColour o).2
  let X := underlyingColour (C := C) x
  let X' := underlyingColour (C := C) x'
  let Z := underlyingColour (C := C) L'
  let i : Z ≅ X' := (λ_ Z).symm ≪≫ whiskerRightIso ((c.symm ≪≫ d).symm ≪≫ β_ X X') Z ≪≫
    α_ X' X Z ≪≫ whiskerLeftIso X' (a.symm ≪≫ b) ≪≫ ρ_ X'
  have := isEquivalence_underlyingToColours C
  let j : SSet.hoObj (show (underlying C.proj : SSet.{u + 1}) _⦋0⦌ from L') ≅ SSet.hoObj x' :=
    (Functor.FullyFaithful.ofFullyFaithful (underlyingToColours C)).preimageIso i
  let y := groundDGPoint k
  let j' := (SSet.hoFunctor.map (underlyingEvaluation Y y)).toFunctor.mapIso j
  refine not_homologyVanishes_freeSheaf _ (-l) y (d_ne_one_of_iso_ground ⟨Iso.refl _⟩) ?_
  exact forall_tupleOf_of_retract (x := (underlyingEvaluation Y y).app _ (freeSheaf Y (-l)))
    (y := (underlyingEvaluation Y y).app _ L') ⟨j'.inv, j'.hom, j'.inv_hom_id⟩
    (fun M => M.HomologyVanishes (-l)) (fun g h hgh hN => hN.of_maps g h hgh)
    fun a => hL' y a (-l) (by omega)

/-- The zero sheaf is connective. -/
theorem isConnectiveSheaf_zeroSheaf : IsConnectiveSheaf Y (zeroSheaf Y) := by
  intro y a i _
  have h : tupleOf ((evaluation Y y ≫ (Mod _).ι).app _ (zeroSheaf Y).1) =
      zeroSemifreeTuple (algebraOf ((dgPoints.algebra Y).app _ y)) :=
    congrArg tupleOf (evaluation_zeroSheaf Y y)
  revert a
  rw [h]
  intro a x _
  rw [show x = 0 from Finsupp.ext fun i : PEmpty.{u + 1} => i.elim]
  exact zero_mem _

/-- Non-example: the zero sheaf of the point is connective and has no inverse, so it is no line
bundle. -/
theorem not_isLineBundle_zeroSheaf [Nontrivial k] :
    ¬ IsLineBundle (Prestack.point k) (zeroSheaf (Prestack.point k)) := by
  rintro ⟨-, L', -, t, ht, ht₀⟩
  have := quasicategory_dgAlgebra k
  let R := groundSemifree k
  let y := groundDGPoint k
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨Mod (algebraVertex R), modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have hF : IsSymMonFunctor (qcohProj (Prestack.point k)) C.proj (evaluation _ y) :=
    isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) _ y
  let z : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := moduleObject R (zeroSemifree R)
  let o : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ :=
    moduleObject R (SemifreeModule.unit R.1.obj)
  let b : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ := (underlyingEvaluation _ y).app _ L'
  have hz : (evaluation _ y).app _ (zeroSheaf (Prestack.point k)).1 = z.1 := by
    refine Subtype.ext ((evaluation_zeroSheaf _ y).trans ?_)
    exact (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
      (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) z.1.1).symm
  have h₁ : InfinityCat.IsTensorOf C.proj ![z.1, b.1] ((evaluation _ y).app _ t) := by
    refine (congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) ?_).mp (ht.map hF)
    funext i
    fin_cases i
    · exact hz
    · rfl
  have h₀ : InfinityCat.IsTensorOf C.proj ![] ((evaluation _ y).app _ t) :=
    (congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) (funext fun i => i.elim0)).mp
      (ht₀.map hF)
  have : Subsingleton (SSet.hoObj z ⟶ SSet.hoObj z) := ⟨fun f g => by
    obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge f
    obtain ⟨d, rfl⟩ := exists_homMk_chainMapEdge g
    rw [show c = d from Subtype.ext (AddMonoidHom.ext fun x =>
      Finsupp.ext fun i : PEmpty.{u + 1} => i.elim)]⟩
  have := Operators.subsingleton_end_of_isTensorOf (C := C) (o := o) h₁ h₀
    ((isTensorOf_empty_iff _ _).2 (isUnitVertex_unitObject R))
  let c : DGModule.homCycles (SemifreeModule.unit R.1.obj).toDGModule
      (SemifreeModule.unit R.1.obj).toDGModule 0 := DGModule.homCycleOfHom (𝟙 _)
  have hc : DGModule.homClass c = 0 :=
    homMk_chainMapEdge_eq_iff.1 (Subsingleton.elim (α := SSet.hoObj o ⟶ SSet.hoObj o)
      (SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) c).toTruncated)
      (SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) 0).toTruncated))
  obtain ⟨g, hg, hgc⟩ := (DGModule.homClass_eq_zero_iff c).1 hc
  have key := DFunLike.congr_fun hgc ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val
  rw [DGModule.homD_apply, (SemifreeModule.unit R.1.obj).d_gen PUnit.unit] at key
  have h1 : g ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val = 0 :=
    Finsupp.ext fun i => eq_zero_of_mem_groundDeg k
      (show (0 + (0 + 1) - 0 : ℤ) ≠ 0 by norm_num)
      (hg.1 ((SemifreeModule.unit R.1.obj).gen PUnit.unit).mem i)
  have h2 : ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val = 0 := by
    refine key.symm.trans ?_
    rw [h1, map_zero]
    exact sub_eq_zero.2 ((congrArg _ (map_zero g)).trans (smul_zero _)).symm
  exact one_ne_zero (α := k) (Finsupp.single_eq_zero.1 h2)

/-! ### Line bundles on the point -/

section Point

open LanglandsTheory.RankOne.CyclicPicard Operators

/-- The line bundles on the point are the complexes of modules over the ground ring with homology
in degree zero only, where it is an invertible module. -/
theorem isLineBundle_point_iff {L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    {P : SemifreeModule (groundSemifree k).1.obj}
    (hP : (underlyingEvaluation _ (groundPoint k)).app _ L = moduleObject (groundSemifree k) P) :
    IsLineBundle (Prestack.point k) L ↔ (∀ n ≠ 0, P.toDGModule.HomologyVanishes n) ∧
      Module.Invertible (groundSemifree k).1.zeroHomology (P.toDGModule.homology 0) := by
  have hR := deg_groundSemifree_eq_bot k
  let i : value L ≅ moduleColour (groundSemifree k) P :=
    eqToIso ((congrArg (fun z => underlyingColour (C := modTensorCategory (groundSemifree k)) z)
      hP).trans (colour_moduleObject P))
  constructor
  · rintro ⟨hL, M, hM, t, ht, ht₀⟩
    obtain ⟨Q, ⟨j⟩, hQ⟩ := exists_module M
    obtain ⟨φ⟩ := hasUnitTensor_iff.1 ⟨t, ht, ht₀⟩
    obtain ⟨u⟩ := nonempty_unit_iso (R := groundSemifree k)
    have hP₀ : ∀ m < 0, P.toDGModule.HomologyVanishes m := fun m hm => by
      have h := hL (groundPoint k)
      rw [show (evaluation _ (groundPoint k) ≫ (Mod _).ι).app _ L.1 =
        (moduleCategoryIncl (groundSemifree k)).app _ (moduleObject (groundSemifree k) P) from
          congrArg ((moduleCategoryIncl (groundSemifree k)).app (op ⦋0⦌)) hP] at h
      exact h (0 : Fin 1) m hm
    have h := isLocallyUnit_of_iso_tensor hR hP₀ (hQ hM) (tensorIso i.symm j.symm ≪≫ φ ≪≫ u.symm)
    exact ⟨fun n hn => h.homologyVanishes hR hn, h.invertible_homology hR⟩
  · rintro ⟨h, _⟩
    have hc : HasClass (value L)
        (CommRing.Pic.mk (groundSemifree k).1.zeroHomology (P.toDGModule.homology 0)) :=
      ⟨P, ⟨i⟩, isLocallyUnit_of_invertible hR h, ⟨(CommRing.Pic.mk.linearEquiv _ _).symm⟩⟩
    obtain ⟨M, hM, hMc⟩ := exists_connective_hasClass k
      (CommRing.Pic.mk (groundSemifree k).1.zeroHomology (P.toDGModule.homology 0))⁻¹
    exact ⟨isConnectiveSheaf_of_value i fun m hm => h m hm.ne, M, hM,
      (hasUnitTensor_iff_mul_eq_one k hc hMc).2 (mul_inv_cancel _)⟩

/-- Non-example: the sum of two copies of the structure sheaf of the point is no line bundle. -/
theorem not_isLineBundle_freeFamilySheaf_two [Nontrivial k] :
    ¬ IsLineBundle (Prestack.point k)
      (freeFamilySheaf (fun _ : ULift.{u} Bool => 0) (Prestack.point k)) := by
  intro hL
  let R := groundSemifree k
  let M : SemifreeModule R.1.obj := SemifreeModule.free R.1.obj fun _ : ULift.{u} Bool => 0
  have hM : (underlyingEvaluation _ (groundPoint k)).app _
      (freeFamilySheaf (fun _ : ULift.{u} Bool => 0) (Prestack.point k)) = moduleObject R M := by
    refine Subtype.ext (Subtype.ext (((evaluation_eq_section _ (groundPoint k) _).trans (congrArg
      (fun s : (dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶ moduleFamily k =>
        s.app (op ⦋0⦌) (groundPoint k)) ((homVertexEquiv _ _).symm_apply_apply
          (dgPoints.algebra _ ≫ freeSection fun _ : ULift.{u} Bool => 0)))).trans ?_))
    exact (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans
      (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) (moduleObject R M).1.1).symm
  obtain ⟨-, _⟩ := (isLineBundle_point_iff hM).1 hL
  have hR := deg_groundSemifree_eq_bot k
  let U : SemifreeModule R.1.obj := SemifreeModule.unit R.1.obj
  -- the projections to the two coordinates, and the classes of the two generators
  let v (b : Bool) (i : M.basis) : U.toDGModule.carrier :=
    if (show ULift.{u} Bool from i).down = b then (U.gen PUnit.unit).val else 0
  have hv (b : Bool) (i : M.basis) : v b i ∈ U.toDGModule.deg (M.degree i) := by
    dsimp only [v]
    split_ifs
    exacts [(U.gen _).mem, zero_mem _]
  have hd (b : Bool) (i : M.basis) :
      U.toDGModule.d (v b i) = M.extend U.toDGModule (v b) (M.differential i) := by
    refine Eq.trans ?_ (map_zero _).symm
    dsimp only [v]
    split_ifs
    exacts [U.d_gen _, map_zero _]
  let φ (b : Bool) : Module.Dual R.1.zeroHomology (M.toDGModule.homology 0) :=
    (unitValue hR).symm.toLinearMap.comp (homologyHom (M.lift (v b) (hv b) (hd b)))
  let e (b : Bool) : M.toDGModule.homology 0 := QuotientAddGroup.mk
    (⟨(M.gen (⟨b⟩ : ULift.{u} Bool)).val, (M.gen _).mem, M.d_gen _⟩ : M.toDGModule.cycles 0)
  have he (b c : Bool) {x : U.toDGModule.cycles 0} (hx : v b (⟨c⟩ : ULift.{u} Bool) = x.1) :
      homologyHom (M.lift (v b) (hv b) (hd b)) (e c) = QuotientAddGroup.mk x :=
    congrArg QuotientAddGroup.mk (Subtype.ext ((M.lift_gen _ (hv b) (hd b) _).trans hx))
  have h₁ (b : Bool) : φ b (e b) = 1 := (LinearEquiv.symm_apply_eq _).2
    ((he b b (x := ⟨_, unit_gen_mem_cycles⟩) (if_pos rfl)).trans
      ((unitValue_apply hR 1).trans (one_smul _ _)).symm)
  have h₀ : φ true (e false) = 0 :=
    (congrArg (unitValue hR).symm (he true false (x := 0) rfl)).trans (map_zero _)
  have h : φ true (e true) • e false = φ true (e false) • e true :=
    congrArg (TensorProduct.lift ((LinearMap.lsmul R.1.zeroHomology _).comp (φ true)))
      (Module.Invertible.tmul_comm (m₁ := e true) (m₂ := e false))
  rw [h₁, h₀, one_smul] at h
  have := (groundHomologyEquiv k).injective.nontrivial
  exact one_ne_zero ((h₁ false).symm.trans
    ((congrArg (φ false) h).trans ((map_smul (φ false) _ _).trans (zero_mul _))))

/-- Example: over the ring of two planes glued along a hyperbola there is a line bundle on the
point that is not trivial, and neither is its square. -/
theorem exists_isLineBundle_not_isTensorOf_empty :
    ∃ L : (QCoh (Prestack.point GluedPlanes) : SSet.{1}) _⦋0⦌,
      IsLineBundle (Prestack.point GluedPlanes) L ∧
        ¬ InfinityCat.IsTensorOf (qcohProj (Prestack.point GluedPlanes)) ![] L.1 ∧
        ∀ t, InfinityCat.IsTensorOf (qcohProj (Prestack.point GluedPlanes)) ![L.1, L.1] t →
          ¬ InfinityCat.IsTensorOf (qcohProj (Prestack.point GluedPlanes)) ![] t := by
  obtain ⟨g₀, hg₀⟩ := exists_generator_pic
  obtain ⟨g, -, hg⟩ := exists_generator_zeroHomology GluedPlanes hg₀
  obtain ⟨L, hL, hLc⟩ := exists_lineBundle_hasClass GluedPlanes g
  refine ⟨L, hL, fun h => ?_, fun t ht ht₀ => ?_⟩
  · obtain ⟨a⟩ := nonempty_iso_unit_of_isTensorOf
      (C := modTensorCategory (groundSemifree GluedPlanes))
      ((congrArg (fun v => InfinityCat.IsTensorOf _ v _) (funext fun i => i.elim0)).mp
        (h.map isSymMonFunctor_point))
      (underlyingColour (C := modTensorCategory (groundSemifree GluedPlanes))
        (groundValueMap.app _ L)).2
    have := (hLc.nonempty_iso_iff (deg_groundSemifree_eq_bot GluedPlanes)
      (hasClass_unit (deg_groundSemifree_eq_bot _))).1 ⟨a⟩
    exact one_ne_zero (hg 1 (by rw [zpow_one, this]))
  · have := (hasUnitTensor_iff_mul_eq_one GluedPlanes hLc hLc).1 ⟨t, ht, ht₀⟩
    exact two_ne_zero (hg 2 (by rw [zpow_two, this]))

end Point

/-- Pullback keeps connectivity. -/
theorem isConnectiveSheaf_pullback {X : Prestack k} (f : X ⟶ Y)
    {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsConnectiveSheaf Y L) :
    IsConnectiveSheaf X ((underlyingPullback f).app _ L) := fun x a i hi => by
  have h₀ : ((underlyingPullback f).app (op ⦋0⦌) L).1 = (pullback f).app (op ⦋0⦌) L.1 := rfl
  have h : (evaluation X x ≫ (Mod _).ι).app _ ((underlyingPullback f).app _ L).1 =
      (evaluation Y ((dgPointsMap f).app _ x) ≫ (Mod _).ι).app _ L.1 := by
    rw [h₀, ← NatTrans.comp_app_apply, pullback_evaluation_ι f x]
  revert a
  rw [h]
  exact fun a => hL _ a i hi

/-- A line bundle pulls back to a line bundle. -/
theorem isLineBundle_pullback {X : Prestack k} (f : X ⟶ Y)
    {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Y L) :
    IsLineBundle X ((underlyingPullback f).app _ L) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hc, L', hc', t, ht, ht₀⟩ := hL
  have hF := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
  refine ⟨isConnectiveSheaf_pullback Y f hc, (underlyingPullback f).app _ L',
    isConnectiveSheaf_pullback Y f hc', (pullback f).app _ t, ?_, ?_⟩
  · refine (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj X) z _) ?_).mp (ht.map hF)
    funext i
    fin_cases i <;> rfl
  · exact (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj X) z _)
      (funext fun i => i.elim0)).mp (ht₀.map hF)

/-- A line bundle is dualisable. -/
theorem isDualisable_of_isLineBundle {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Y L) :
    InfinityCat.IsDualisable (qcohProj Y) L := by
  have := quasicategory_dgAlgebra k
  exact hL.isDualisable
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y)

/-! ### Ampleness -/

/-- Restriction to the classical truncation preserves coCartesian edges. -/
theorem isSymMonFunctor_classicalRestriction :
    IsSymMonFunctor (qcohProj Y) (coCartesianSectionsProj (moduleFamilyProj k)
      ((classicalDGPoints Y).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}))
      (classicalRestriction Y) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact ⟨coCartesianSectionsRestrict_proj _ _ _, fun e he =>
    isCoCartesianEdge_coCartesianSectionsRestrict (isCoCartesianFibration_moduleFamilyProj k) e he⟩

/-- Example: if the classical truncation is affine the structure sheaf is ample on it. -/
theorem isAmpleOnClassicalPoints_structureSheaf
    (h : IsAffineSubprestack (X := (classicalDGPoints Y : SSet.{u + 1})) Set.univ) :
    IsAmpleOnClassicalPoints Y (structureSheaf Y) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hu := (isUnitVertex_structureSheaf Y).map (isSymMonFunctor_classicalRestriction Y)
  have h₁ := hu.isTensorOf_const
    (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianFibration_familiesProj 1
  obtain ⟨e, he, hc, h0⟩ := hu
  have hev : ∀ y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k)
        ((classicalDGPoints Y).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) y).app _ e) :=
    fun y => by
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
      (((isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj_iff e).1 hc y)
    exact congrArg (fun z => (familiesMap (moduleFamilyProj k) _).app _ (z, e))
      (InfinityCat.const_app_one y e)
  refine ⟨isLineBundle_structureSheaf Y, 1, fun _ => 1, fun _ => e, fun j => ⟨one_pos, ?_, he⟩,
    fun j => ?_, fun y _ => ⟨0, hev y⟩⟩
  · rw [h0]
    exact h₁
  · exact (congrArg IsAffineSubprestack (Set.eq_univ_of_forall fun y => hev y)).mpr h

/-- A strongly initial vertex stays so in a full part that contains it. -/
theorem isStronglyInitial_fullSubcomplex {X : SSet.{w}} {P : Set (X _⦋0⦌)} {x : X _⦋0⦌}
    (hx : IsStronglyInitial x) (hP : x ∈ P) :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{w}))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hP⟩ := fun n σ hσ => by
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ (InfinityCat.fullSubcomplex X P).ι) (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift τ (range_le_fullSubcomplex τ fun v => ?_), ?_⟩
  · have hv : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{w}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      trivial
    rw [show τ.app _ v = ((σ ≫ (InfinityCat.fullSubcomplex X P).ι).app _ ⟨v, hv⟩) from
      (ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) ⟨v, hv⟩)]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨v, hv⟩).2
  · rw [← cancel_mono (InfinityCat.fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι]
    exact hτ

variable (k) in
omit [Algebra ℚ k] in
/-- The classical truncation of the point is affine: it has the ground ring. -/
theorem isAffineSubprestack_classical_point :
    IsAffineSubprestack (X := (classicalDGPoints (Prestack.point k) : SSet.{u + 1})) Set.univ := by
  have hy : groundDGPoint k ∈ {y : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ |
      ∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf ((dgPoints.algebra
        (Prestack.point k)).app _ y)).1.obj).HomologyVanishes i} := fun i hi x hx => by
    rw [show x = 0 from eq_zero_of_mem_groundDeg k hi hx.1]
    exact zero_mem _
  exact ⟨_, isStronglyInitial_fullSubcomplex (isStronglyInitial_fullSubcomplex
    ((isStronglyInitial_dgPoint_iff (Prestack.point k) trivialFibrations_point (groundDGPoint k)).1
      (isStronglyInitial_groundSemifree k)) hy) (Set.mem_univ _)⟩

/-- Example: the structure sheaf of the point is ample. -/
theorem isAmpleOnClassicalPoints_point :
    IsAmpleOnClassicalPoints (Prestack.point k) (structureSheaf (Prestack.point k)) :=
  isAmpleOnClassicalPoints_structureSheaf _ (isAffineSubprestack_classical_point k)

/-- Example: sections are taken on the classical truncation and not on the prestack itself.  For the
pairs of loops of which one is constant this truncation is the point, so the structure sheaf is
ample, although the prestack is not affine. -/
theorem isAmpleOnClassicalPoints_loopAxes :
    IsAmpleOnClassicalPoints (LoopAxes.loopAxes ℚ) (structureSheaf (LoopAxes.loopAxes ℚ)) ∧
      ¬ IsAffineSubprestack (X := (dgPoints (LoopAxes.loopAxes ℚ) : SSet.{1})) Set.univ := by
  obtain ⟨y, -, hy⟩ := LoopAxes.exists_isStronglyInitial ℚ
  refine ⟨isAmpleOnClassicalPoints_structureSheaf _
    ⟨_, isStronglyInitial_fullSubcomplex hy (Set.mem_univ y)⟩, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨z, hz⟩ := LoopAxes.exists_isEmpty_edge x.1
  obtain ⟨e⟩ := hx.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 (Set.mem_univ z)⟩
  exact hz.false (e.map (InfinityCat.fullSubcomplex _ _).ι)

/-- An ample linearisation for the identity is an ample line bundle. -/
theorem isAmpleLinearisation_id_iff (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsAmpleLinearisation (𝟙 Y) L ↔ IsAmpleOnClassicalPoints Y L := by
  rw [IsAmpleLinearisation, underlyingPullback_refl]
  exact and_iff_right_of_imp fun h => h.1

/-- Example: the structure sheaf of the point is an ample linearisation for the identity. -/
theorem isAmpleLinearisation_point :
    IsAmpleLinearisation (𝟙 (Prestack.point k)) (structureSheaf (Prestack.point k)) :=
  (isAmpleLinearisation_id_iff _ _).2 isAmpleOnClassicalPoints_point

variable (k) in
/-- The ground ring in the `N`th copy of the point. -/
def copyDGPoint (N : ℕ) : (dgPoints (CopiesOfPoint.copies k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(CopiesOfPoint.copyPoint N ((toAnimated k).app _ (algebraVertex (groundSemifree k))),
    algebraVertex (groundSemifree k)), rfl⟩

omit [Algebra ℚ k] in
/-- Over a field the ground algebra has a field as homology in degree zero. -/
theorem isField_zeroHomology_ground (hk : IsField k) :
    IsField (groundAlgebra k).zeroHomology := by
  have : Nontrivial k := ⟨hk.exists_pair_ne⟩
  refine ⟨⟨1, 0, fun h => ?_⟩, mul_comm, fun {a} ha => ?_⟩
  · obtain ⟨y, -, hy⟩ := (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_one (CommDGAlgCat.toZeroHomology (groundAlgebra k))).trans h) :
      (1 : CommDGAlgCat.zeroCycles (groundAlgebra k)) ∈
        CommDGAlgCat.zeroBoundaries (groundAlgebra k))
    exact one_ne_zero (α := k) hy.symm
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hc : (show k from c.1) ≠ 0 := fun h =>
    ha ((congrArg _ (Subtype.ext h : c = 0)).trans (map_zero _))
  obtain ⟨b, hb⟩ := hk.mul_inv_cancel hc
  refine ⟨CommDGAlgCat.toZeroHomology (groundAlgebra k) ⟨b, by simp [groundDeg], rfl⟩, ?_⟩
  refine (map_mul (CommDGAlgCat.toZeroHomology (groundAlgebra k)) c _).symm.trans ?_
  rw [← map_one (CommDGAlgCat.toZeroHomology (groundAlgebra k))]
  exact congrArg _ (Subtype.ext hb)

/-- Non-example: over a field no sheaf is ample on infinitely many copies of the point, as an
affine locus lies in one copy. -/
theorem not_isAmpleOnClassicalPoints_copies (hk : IsField k)
    (L : (QCoh (CopiesOfPoint.copies k) : SSet.{u + 1}) _⦋0⦌) :
    ¬ IsAmpleOnClassicalPoints (CopiesOfPoint.copies k) L := by
  intro hL
  let Y := CopiesOfPoint.copies k
  let f : (classicalDGPoints Y : SSet.{u + 1}) ⟶ CopiesOfPoint.copiesSpace k :=
    (classicalDGPoints Y).ι ≫ (dgPoints Y).ι ≫ fst _ _
  obtain ⟨-, m, n, s, -, haff, hcov⟩ := hL
  choose v hv using haff
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun j =>
    CopiesOfPoint.copyOf k (f.app _ (v j).1))
  let y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨copyDGPoint k N,
    (vertex_mem_fullSubcomplex_iff _).2 fun i hi x hx => by
      rw [show x = 0 from eq_zero_of_mem_groundDeg k hi hx.1]
      exact zero_mem _⟩
  obtain ⟨j, hj⟩ := hcov y (isField_zeroHomology_ground hk)
  obtain ⟨e⟩ := (hv j).nonempty_edge ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hj⟩
  refine hN (Finset.mem_image.2 ⟨j, Finset.mem_univ j,
    (CopiesOfPoint.copyOf_eq
      ((e.map (InfinityCat.fullSubcomplex _ _).ι).map f)).trans ?_⟩)
  exact CopiesOfPoint.copyOf_copyPoint N _

/-- Non-example: the structure sheaf of the copies is a line bundle and no ample linearisation. -/
theorem not_isAmpleLinearisation_copies (hk : IsField k) :
    IsLineBundle (CopiesOfPoint.copies k) (structureSheaf _) ∧
      ¬ IsAmpleLinearisation (𝟙 (CopiesOfPoint.copies k)) (structureSheaf _) :=
  ⟨isLineBundle_structureSheaf _, fun h => not_isAmpleOnClassicalPoints_copies hk _
    ((isAmpleLinearisation_id_iff _ _).1 h)⟩

/-! ### Ample sheaves -/

variable {Y}

/-- Ampleness depends only on the class of a sheaf up to equivalence. -/
theorem isAmpleOnClassicalPoints_of_iso {L M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj L ≅ hoObj M) (hL : IsAmpleOnClassicalPoints Y L) :
    IsAmpleOnClassicalPoints Y M := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  obtain ⟨g, hg⟩ := Operators.exists_isInvertibleEdge_of_iso (C := C) (x := L) (y := M) i
  obtain ⟨hL, m, n, s, hs, h⟩ := hL
  have hF := isSymMonFunctor_classicalRestriction Y
  let F := InfinityCat.underlyingMap (classicalRestriction Y) hF.1
  exact ⟨hL.of_iso i.symm, m, n, s, fun j => ⟨(hs j).1, isTensorOf_of_edges
    (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianFibration_familiesProj.1
    (x := fun _ => F.app _ L) (y := fun _ => F.app _ M) (hs j).2.1 (fun _ => g.map F)
    fun _ => hg.map F, (hs j).2.2⟩, h⟩

/-- An ample sheaf is dualisable on `Y` itself, and not only its restriction to the classical
truncation. -/
theorem isDualisable_of_isAmpleOnClassicalPoints {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hL : IsAmpleOnClassicalPoints Y L) : InfinityCat.IsDualisable (qcohProj Y) L :=
  isDualisable_of_isLineBundle Y hL.1

/-- A line bundle `L` on `Y` is ample if there are finitely many maps from the structure sheaf to
positive powers of `L` such that the points of the classical truncation at which each is invertible
form an affine part, and these parts cover. -/
theorem isAmpleOnClassicalPoints_of_edges {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle Y L) {m : ℕ} {n : Fin m → ℕ} {M : Fin m → (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hn : ∀ j, 0 < n j) (hM : ∀ j, InfinityCat.IsPowerOf (qcohProj Y) (n j) L.1 (M j).1)
    (g : ∀ j, SSet.Edge (structureSheaf Y) (M j))
    (haff : ∀ j, IsAffineSubprestack {y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌ |
      IsInvertibleEdge ((g j).map (underlyingEvaluation Y y.1))})
    (hcov : ∀ y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsField (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology →
        ∃ j, IsInvertibleEdge ((g j).map (underlyingEvaluation Y y.1))) :
    IsAmpleOnClassicalPoints Y L := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := (isCoCartesianFibration_qcohProj Y).1
  have hq := (isCoCartesianFibration_moduleFamilyProj k).1
  have hF := isSymMonFunctor_classicalRestriction Y
  obtain ⟨e, he, hc, h0⟩ := isUnitVertex_structureSheaf Y
  -- the composites with the unit
  have hσ : ∀ j, ∃ σ : (QCohTensor Y : SSet.{u + 1}) _⦋2⦌,
      (QCohTensor Y : SSet.{u + 1}).δ 2 σ = e ∧
        (QCohTensor Y : SSet.{u + 1}).δ 0 σ = (g j).edge.1 ∧
        (qcohProj Y).app _ σ = NFin.σ 1 (NFin.fold.{u + 1} 0).edge := fun j => by
    let g' : SSet.Edge (structureSheaf Y).1 (M j).1 := (g j).map (underlying (qcohProj Y)).ι
    have hg : (qcohProj Y).app _ g'.edge = NFin.σ 0 (NFin.pt.{u + 1} 1) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ (NFin.pt.{u + 1} 1)) _)
        (g j).edge).trans (InfinityCat.const_app_one _ _)
    exact exists_triangle_over (q := qcohProj Y) e g'.edge
      (h0.trans g'.src_eq.symm) (NFin.σ 1 (NFin.fold.{u + 1} 0).edge)
      ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he.symm)
      (by
        refine Eq.trans ?_ hg.symm
        exact (ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_le NFin (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
            _).trans (congrArg (NFin.σ 0) (NFin.fold.{u + 1} 0).tgt_eq))
  choose σ hσ₂ hσ₀ hσp using hσ
  -- the composite is coCartesian at a point exactly if the map is invertible there
  have hev : ∀ j (y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌),
      IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k)
        ((classicalDGPoints Y).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) y).app _
          ((classicalRestriction Y).app _ ((QCohTensor Y : SSet.{u + 1}).δ 1 (σ j)))) ↔
        IsInvertibleEdge ((g j).map (underlyingEvaluation Y y.1)) := fun j y => by
    let E := coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y.1
    have hE : (coCartesianSectionsEval (moduleFamilyProj k)
        ((classicalDGPoints Y).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) y).app (op ⦋1⦌)
          ((classicalRestriction Y).app _ ((QCohTensor Y : SSet.{u + 1}).δ 1 (σ j))) =
        (moduleFamily k).δ 1 (E.app _ (σ j)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (coCartesianSectionsRestrict_comp_eval
        (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) (classicalDGPoints Y).ι y) _)
          _).trans (SSet.δ_naturality_apply E 1 (σ j))
    have h₂ : IsCoCartesianEdge (moduleFamilyProj k) ((moduleFamily k).δ 2 (E.app _ (σ j))) := by
      refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
        (((isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj_iff e).1 hc
          y.1)
      exact ((SSet.δ_naturality_apply E 2 (σ j)).symm.trans
        (congrArg (E.app (op ⦋1⦌)) (hσ₂ j))).trans
          (congrArg (fun z => (familiesMap (moduleFamilyProj k) _).app (op ⦋1⦌) (z, e))
            (InfinityCat.const_app_one y.1 e))
    have h₀ : (moduleFamily k).δ 0 (E.app _ (σ j)) =
        ((g j).map (underlyingEvaluation Y y.1)).edge.1.1 :=
      (SSet.δ_naturality_apply E 0 (σ j)).symm.trans (congrArg (E.app (op ⦋1⦌)) (hσ₀ j))
    have hm : IsCoCartesianFibration (modProj ((dgPoints.algebra Y).app _ y.1)) :=
      (isCoCartesianFibration_moduleFamilyProj k).of_isPullback (isPullback_mod _)
    have hm' := hm.1
    rw [hE]
    constructor
    · intro h
      obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre
        (p := modProj ((dgPoints.algebra Y).app _ y.1)) ((g j).map (underlyingEvaluation Y y.1))
        (IsCoCartesianEdge.of_isPullback (isPullback_mod _)
          ((congrArg (IsCoCartesianEdge (moduleFamilyProj k)) h₀).mp
            (IsCoCartesianEdge.second_of_triangle hq (E.app _ (σ j)) h₂ h)))
      exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    · intro h
      have : (underlying (modProj ((dgPoints.algebra Y).app _ y.1)) : SSet.{u + 1}).Quasicategory :=
        quasicategory_fibre _ _
      obtain ⟨I⟩ := h.nonempty_invStruct
      refine IsCoCartesianEdge.long_of_triangle hq (E.app _ (σ j)) h₂
        ((congrArg (IsCoCartesianEdge (moduleFamilyProj k)) h₀).mpr ?_)
      let ι := (underlying (modProj ((dgPoints.algebra Y).app _ y.1))).ι ≫ (Mod _).ι
      exact isCoCartesianEdge_of_isInvertibleEdge hq
        (((g j).map (underlyingEvaluation Y y.1)).map ι) ⟨(I.map ι).ofEq rfl⟩
  refine ⟨hL, m, n, fun j =>
    (classicalRestriction Y).app _ ((QCohTensor Y : SSet.{u + 1}).δ 1 (σ j)),
    fun j => ⟨hn j, ?_, ?_⟩, fun j => ?_, fun y hy => ?_⟩
  · rw [← SSet.δ_naturality_apply]
    refine (congrArg (InfinityCat.IsTensorOf _ _) (congrArg _ ?_)).mp ((hM j).map hF)
    exact ((g j).map (underlying (qcohProj Y)).ι).tgt_eq.symm.trans
      ((congrArg (fun z => (QCohTensor Y : SSet.{u + 1}).δ 0 z) (hσ₀ j)).symm.trans
        (δ_comp_δ_self_apply (i := (0 : Fin 2)) (σ j)).symm)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans ?_
    exact (SSet.δ_naturality_apply (qcohProj Y) 1 (σ j)).trans
      ((congrArg (NFin.δ 1) (hσp j)).trans (δ_comp_σ_self_apply (1 : Fin 2) _))
  · exact (congrArg IsAffineSubprestack (Set.ext fun y => hev j y)).mpr (haff j)
  · exact (hcov y hy).imp fun j hj => (hev j y).2 hj

/-- Let `f` be a map from `Y` to the spectrum of the ground ring, and let finitely many functions on
it have affine loci in the classical truncation of `Y` that cover.  Then every line bundle pulls
back to an ample one. -/
theorem isAmpleOnClassicalPoints_pullback (f : Y ⟶ Prestack.point k) {n : ℕ} (c : Fin n → k)
    (haff : ∀ j (a : k), IsAffineSubprestack {y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌ |
      IsUnit (algebraMap k
        (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology (a * c j))})
    (hcov : ∀ y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsField (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology →
        ∃ j, IsUnit (algebraMap k
          (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology (c j)))
    {L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle (Prestack.point k) L) :
    IsAmpleOnClassicalPoints Y ((underlyingPullback f).app _ L) := by
  obtain ⟨m, a, ha, hg⟩ := exists_edges_isInvertibleEdge_iff hL
  choose g hg using hg
  choose s hs using fun i c => exists_edge_pullback f (g i c)
  have hs' : ∀ i b (y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌),
      IsInvertibleEdge ((s i b).map (underlyingEvaluation Y y.1)) ↔ IsUnit (algebraMap k
        (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology (a i * b)) :=
    fun i b y => by
    refine (hs i b y.1).trans ((hg i b _).trans ?_)
    have h : (dgPoints.algebra _).app _ ((dgPointsMap f).app _ y.1) =
      (classicalDGPoints.algebra Y).app _ y := rfl
    rw [h]
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  have := quasicategory_dgAlgebra k
  refine isAmpleOnClassicalPoints_of_edges (hL.pullback f) (n := fun _ => 1)
    (M := fun _ => (underlyingPullback f).app _ L)
    (fun _ => one_pos) (fun _ => isPowerOf_one (isCoCartesianFibration_qcohProj Y).1 _)
    (fun l : Fin (m * n) => s (e l).1 (c (e l).2)) (fun l => ?_) fun y hy => ?_
  · exact (congrArg IsAffineSubprestack (Set.ext fun y => hs' _ _ y)).mpr (haff _ _)
  · obtain ⟨j, hj⟩ := hcov y hy
    let A := (algebraOf ((classicalDGPoints.algebra Y).app _ y)).1.zeroHomology
    obtain ⟨i, hi⟩ : ∃ i, algebraMap k A (a i) ≠ 0 := by
      by_contra! h
      have : Nontrivial A := ⟨hy.exists_pair_ne⟩
      refine RingHom.ker_ne_top (algebraMap k A) (top_le_iff.1 (ha ▸ Ideal.span_le.2 ?_))
      rintro _ ⟨i, rfl⟩
      exact h i
    obtain ⟨b, hb⟩ := hy.mul_inv_cancel hi
    refine ⟨e.symm (i, j), (hs' _ _ y).2 ?_⟩
    rw [Equiv.apply_symm_apply, map_mul]
    exact (IsUnit.of_mul_eq_one b hb).mul hj

/-- **Example: on the spectrum of a ring the ample sheaves are all line bundles.** -/
theorem isAmpleOnClassicalPoints_point_iff (L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    IsAmpleOnClassicalPoints (Prestack.point k) L ↔ IsLineBundle (Prestack.point k) L := by
  refine ⟨fun h => h.1, fun hL => ?_⟩
  have h := isAmpleOnClassicalPoints_pullback (𝟙 (Prestack.point k)) (n := 1) (fun _ => 1)
    (fun _ a => isAffineSubprestack_classical_isUnit (a * 1))
    (fun _ _ => ⟨0, isUnit_one.map (algebraMap k _)⟩) hL
  rwa [underlyingPullback_refl] at h

/-- **Example: a line bundle on the spectrum of a ring is ample on each quasi-compact open
subscheme**, such as a plane without its origin. -/
theorem isAmpleOnClassicalPoints_openLocus {U : TopologicalSpace.Opens (PrimeSpectrum k)}
    (hU : IsCompact (U : Set (PrimeSpectrum k)))
    {L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle (Prestack.point k) L) :
    IsAmpleOnClassicalPoints (FurtherNotions.openLocus U)
      ((underlyingPullback (toPoint (FurtherNotions.openLocus U))).app _ L) := by
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨hU, U.isOpen⟩
  refine isAmpleOnClassicalPoints_pullback _ (fun j => (t.equivFin.symm j : k)) (fun j a =>
    isAffineSubprestack_classical_openLocus fun q hq => ht.subset fun h => hq
      (q.1.mul_mem_left a (h (t.equivFin.symm j).2))) (fun y hy => ?_) hL
  have hR : IsField (pointRing (animatedAlgebras.piZero k) (FurtherNotions.openLocus U).proj y.1.1.1) :=
    (congrArg (fun A : (animatedAlgebras k) _⦋0⦌ =>
      IsField ((animatedAlgebras.piZeroChain A).obj 0)) y.1.2.symm).mp
        ((zeroHomologyEquiv y.1.1.2 0).symm.toMulEquiv.isField hy)
  obtain ⟨f, hf, hu⟩ := FurtherNotions.exists_isUnit_algebraMap_of_isField hR
    (((vertex_mem_fullSubcomplex_iff _).1 y.1.1.1.2).trans ht.superset)
  refine ⟨t.equivFin ⟨f, hf⟩, (isUnit_zeroHomology_iff y.1 _).2 ?_⟩
  rwa [Equiv.symm_apply_apply]

/-- Example: over the ring of two planes glued along a hyperbola there is a line bundle on the
point that is ample and not trivial. -/
theorem exists_isAmpleOnClassicalPoints_not_isTensorOf_empty :
    ∃ L : (QCoh (Prestack.point LanglandsTheory.RankOne.CyclicPicard.GluedPlanes) : SSet.{1}) _⦋0⦌,
      IsAmpleOnClassicalPoints _ L ∧ ¬ InfinityCat.IsTensorOf (qcohProj _) ![] L.1 := by
  obtain ⟨L, hL, h, -⟩ := exists_isLineBundle_not_isTensorOf_empty
  exact ⟨L, (isAmpleOnClassicalPoints_point_iff L).2 hL, h⟩

/-! ### Ample sheaves on schemes -/

section Schemes

open AlgebraicGeometry

variable {k : Type u} [Field k] [CharZero k] {S : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (hS : qcsSchemes k S) {Z : Prestack k} {η : (schemeAnimatedPoints k).obj S ⟶ Z.obj}
  (hη : IsUniversalMapTo IsDerivedStack η)

include hS hη

/-- **Schemes.**  The invertible sheaves on a quasi-compact separated scheme over a field of
characteristic zero give line bundles on its derived stack, with their tensor products, and such a
line bundle is ample exactly if the sheaf is ample on the scheme. -/
theorem exists_isAmpleOnClassicalPoints_iff_isAmple :
    ∃ L : {M : S.left.Modules // M.IsInvertible} → (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (∀ M, IsLineBundle Z (L M) ∧
        (IsAmpleOnClassicalPoints Z (L M) ↔ StatementNotions.IsAmple M.1)) ∧
      (∀ M N T, Nonempty (Scheme.Modules.tensorObj M.1 N.1 ≅ T.1) →
        InfinityCat.IsTensorOf (qcohProj Z) ![(L M).1, (L N).1] (L T).1) ∧
      ∀ hO, InfinityCat.IsTensorOf (qcohProj Z) ![]
        (L ⟨Scheme.Modules.structureModule S.left, hO⟩).1 :=
  let ⟨_, hu⟩ := exists_toSchemeAnimatedPoints k
  exists_lineBundles hS ((hu S).comp hη)

/-- The structure sheaf of the derived stack of a scheme is ample exactly if that of the scheme
is. -/
theorem isAmpleOnClassicalPoints_structureSheaf_iff_isAmple :
    IsAmpleOnClassicalPoints Z (structureSheaf Z) ↔
      StatementNotions.IsAmple (Scheme.Modules.structureModule S.left) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨L, hL, -, hO⟩ := exists_isAmpleOnClassicalPoints_iff_isAmple hS hη
  have h := Scheme.Modules.isInvertible_unit S.left
  obtain ⟨i⟩ := ((isTensorOf_empty_iff _ _).1 (hO h)).nonempty_iso
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z)
    (isUnitVertex_structureSheaf Z)
  exact ⟨fun h' => (hL _).2.1 (isAmpleOnClassicalPoints_of_iso i.symm h'),
    fun h' => isAmpleOnClassicalPoints_of_iso i ((hL ⟨_, h⟩).2.2 h')⟩

omit hS hη

/-- Non-example: on the derived stack of the projective line the structure sheaf is not ample. -/
theorem not_isAmpleOnClassicalPoints_projectiveLine {k : Type} [Field k] [CharZero k]
    {Z : Prestack k} {η : (schemeAnimatedPoints k).obj (projectiveLine k) ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) : ¬ IsAmpleOnClassicalPoints Z (structureSheaf Z) :=
  fun h => StatementNotions.not_isAmple_structureModule k
    ((isAmpleOnClassicalPoints_structureSheaf_iff_isAmple ⟨inferInstance, inferInstance⟩ hη).1 h)

/-- **The projective line.**  On its derived stack `𝒪(1)` is ample, and its inverse `𝒪(-1)` is a
line bundle that is not ample. -/
theorem exists_isAmpleOnClassicalPoints_projectiveLine {k : Type} [Field k] [CharZero k]
    {Z : Prestack k} {η : (schemeAnimatedPoints k).obj (projectiveLine k) ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ L L' : (QCoh Z : SSet.{1}) _⦋0⦌, IsAmpleOnClassicalPoints Z L ∧
      IsLineBundle Z L' ∧ ¬ IsAmpleOnClassicalPoints Z L' ∧
        ∃ t, InfinityCat.IsTensorOf (qcohProj Z) ![L.1, L'.1] t ∧
          InfinityCat.IsTensorOf (qcohProj Z) ![] t := by
  obtain ⟨L, hL, hT, hO⟩ := exists_isAmpleOnClassicalPoints_iff_isAmple
    (S := projectiveLine k) ⟨inferInstance, inferInstance⟩ hη
  have h := StatementNotions.isAmple_twist (projectiveSpaceChartData 1 k) one_pos
  exact ⟨L ⟨_, h.1⟩, L ⟨_, h.1.dual⟩, (hL _).2.2 h, (hL _).1,
    fun h' => StatementNotions.not_isAmple_dual_twist k one_pos ((hL _).2.1 h'), _,
    hT _ _ ⟨_, Scheme.Modules.isInvertible_unit _⟩
      ⟨@asIso _ _ _ _ _ (Scheme.Modules.isIso_dualEval h.1.exists_frame)⟩, hO _⟩

end Schemes

/-! ### Ample linearisations -/

/-- The structure sheaf is an ample linearisation exactly if it is ample on the source. -/
theorem isAmpleLinearisation_structureSheaf_iff {X Y : Prestack k} (q : X ⟶ Y) :
    IsAmpleLinearisation q (structureSheaf Y) ↔ IsAmpleOnClassicalPoints X (structureSheaf X) := by
  have e : (underlyingPullback q).app _ (structureSheaf Y) = structureSheaf X :=
    Subtype.ext (pullback_structureSheaf q)
  rw [IsAmpleLinearisation, e]
  exact and_iff_right (isLineBundle_structureSheaf Y)

/-- For a map from the spectrum of the ground ring every line bundle is an ample linearisation. -/
theorem isAmpleLinearisation_iff_of_point (q : Prestack.point k ⟶ Y)
    (L : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : IsAmpleLinearisation q L ↔ IsLineBundle Y L :=
  and_iff_left_of_imp fun h => (isAmpleOnClassicalPoints_point_iff _).2 (h.pullback q)

/-- For a quasi-compact open subscheme of the spectrum of the ground ring every line bundle on the
spectrum is an ample linearisation. -/
theorem isAmpleLinearisation_openLocus_iff {U : TopologicalSpace.Opens (PrimeSpectrum k)}
    (hU : IsCompact (U : Set (PrimeSpectrum k)))
    (L : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    IsAmpleLinearisation (toPoint (FurtherNotions.openLocus U)) L ↔
      IsLineBundle (Prestack.point k) L :=
  ⟨fun h => h.1, fun h => ⟨h, isAmpleOnClassicalPoints_openLocus hU h⟩⟩

/-- Let `q : X ⟶ Y` have a retraction `r`.  A line bundle on `X` pulled back along `r` is an ample
linearisation along `q` exactly if it is ample on `X`. -/
theorem isAmpleLinearisation_pullback_iff {X Y : Prestack k} {q : X ⟶ Y} {r : Y ⟶ X}
    (h : q ≫ r = 𝟙 X) (L : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    IsAmpleLinearisation q ((underlyingPullback r).app _ L) ↔ IsAmpleOnClassicalPoints X L := by
  have e : (underlyingPullback q).app _ ((underlyingPullback r).app (op ⦋0⦌) L) = L := by
    rw [← NatTrans.comp_app_apply, underlyingPullback_trans, h, underlyingPullback_refl]
    rfl
  rw [IsAmpleLinearisation, e]
  exact and_iff_right_of_imp fun h => h.1.pullback r

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- **Trivial actions.**  A derived stack `Y` has for the trivial action of `G` a quotient that
retracts to `Y`.  A line bundle on `Y` with the trivial linearisation is ample there exactly if it
is ample. -/
theorem exists_isQuotientStack_trivialAction {Y : Prestack k} (hY : IsDerivedStack Y.obj) :
    ∃ (Z : Prestack k) (q : Y ⟶ Z) (r : Z ⟶ Y), IsQuotientStack k H q ∧ q ≫ r = 𝟙 Y ∧
      ∀ L : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
        IsAmpleLinearisation q ((underlyingPullback r).app _ L) ↔
          IsAmpleOnClassicalPoints Y L := by
  obtain ⟨BG, η, π, hη, hπ⟩ := exists_classifyingStack_point k H
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  have h : Prestack.prod.lift (𝟙 Y) (Y.toPoint ≫ π) ≫ Prestack.prod.fst Y BG = 𝟙 Y :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  exact ⟨_, _, _, QuotientStackSanity.isQuotientStack_trivialAction hη hπ hY, h,
    isAmpleLinearisation_pullback_iff h⟩

/-- **The projective line.**  Over a field of characteristic zero `𝒪(1)` gives an ample
linearisation of the trivial action of any group on the derived stack of the projective line. -/
theorem exists_isAmpleLinearisation_projectiveLine (k : Type) [Field k] [CharZero k] (H : Type)
    [CommRing H] [HopfAlgebra k H] :
    ∃ (X Z : Prestack k)
      (η : (schemeAnimatedPoints k).obj (AlgebraicGeometry.projectiveLine k) ⟶ X.obj) (q : X ⟶ Z),
      IsUniversalMapTo IsDerivedStack η ∧ IsQuotientStack k H q ∧
        ∃ L, IsAmpleLinearisation q L := by
  obtain ⟨X, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack
    ((schemeAnimatedPoints k).obj (AlgebraicGeometry.projectiveLine k))
  obtain ⟨Z, q, r, hq, -, h⟩ := exists_isQuotientStack_trivialAction k H (Y := ⟨X, hη.1⟩) hη.2.1
  obtain ⟨L, -, hL, -⟩ := exists_isAmpleOnClassicalPoints_projectiveLine (Z := ⟨X, hη.1⟩) hη
  exact ⟨⟨X, hη.1⟩, Z, η, q, hη, hq, _, (h L).2 hL⟩

variable (k H) in
/-- **The classifying stack.**  The quotient of the point by `G` is `pt/G`, and the ample
linearisations are all line bundles on it. -/
theorem exists_isQuotientStack_isAmpleLinearisation_iff :
    ∃ (BG : Prestack k) (π : Prestack.point k ⟶ BG), IsQuotientStack k H π ∧
      ∀ L : (QCoh BG : SSet.{u + 1}) _⦋0⦌, IsAmpleLinearisation π L ↔ IsLineBundle BG L := by
  obtain ⟨BG, η, π, hη, hπ⟩ := exists_classifyingStack_point k H
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  exact ⟨BG, π, QuotientStackSanity.isQuotientStack_of_isTrivialTorsorPoint hη hπ,
    isAmpleLinearisation_iff_of_point π⟩

/-- **Translations.**  A group `Spec H` acts on itself by translations with the point as quotient,
and the structure sheaf of the point is an ample linearisation. -/
theorem exists_isQuotientStack_translation (k : Type u) [Field k] [CharZero k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    ∃ q : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k H))) ⟶ Prestack.point k,
      IsQuotientStack k H q ∧ IsAmpleLinearisation q (structureSheaf (Prestack.point k)) :=
  ⟨toPoint _, QuotientStackSanity.isQuotientStack_translation _,
    (isAmpleLinearisation_structureSheaf_iff _).2 (isAmpleOnClassicalPoints_structureSheaf _
      (isAffineSubprestack_classical_of_isStronglyInitial _
        (HomInitial.isStronglyInitial_identity _) (Prestack.Spec.proj_identityPoint _)))⟩

/-- Non-example: over the complement of the origin in infinite-dimensional affine space there is a
quotient stack for which no sheaf is an ample linearisation. -/
theorem exists_isQuotientStack_not_isAmpleLinearisation (H : Type) [CommRing H]
    [HopfAlgebra (MvPolynomial ℕ ℚ) H] :
    ∃ (X Z : Prestack (MvPolynomial ℕ ℚ)) (q : X ⟶ Z), IsQuotientStack (MvPolynomial ℕ ℚ) H q ∧
      ∀ L, ¬ IsAmpleLinearisation q L := by
  obtain ⟨W, η, -, hη, -⟩ := exists_classifyingStack_point (MvPolynomial ℕ ℚ) H
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated _)
  obtain ⟨q, hq⟩ := UnitLocusQuotient.isQuotientStack MvPolynomial.X η hη
  exact ⟨_, _, q, hq, fun _ h => UnitLocusQuotient.not_isAmpleOnClassicalPoints η _ h.2⟩

/-- Non-example: over a field the structure sheaf of the classifying stack of a group with a
nontrivial point is a line bundle that is not ample, nor is any other sheaf, although this stack is
covered by a point. -/
theorem exists_isQuotientStack_id_not_isAmpleLinearisation {k : Type u} [Field k] [Algebra ℚ k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) :
    ∃ BG : Prestack k, IsQuotientStack k k (𝟙 BG) ∧ IsLineBundle BG (structureSheaf BG) ∧
      ∀ L, ¬ IsAmpleLinearisation (𝟙 BG) L := by
  obtain ⟨BG, η, -, hη, -⟩ := exists_classifyingStack_point k H
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  exact ⟨BG, (QuotientStackSanity.isQuotientStack_trivialGroup_iff (𝟙 BG)).2
    ⟨hη.2.1, isEquivalence_of_isIso_map (𝟙 BG.obj.left)⟩, isLineBundle_structureSheaf BG,
      fun _ h => not_isAmpleOnClassicalPoints_classifyingStack hη hg _ h.2⟩

end

end DerivedGeometry.AmpleSheafSanity
