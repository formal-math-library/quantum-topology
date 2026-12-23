import Canon.Lemmas.ChainFactorization.CubesInDisks
import Canon.Lemmas.ChainFactorization.FramedDisks
import Canon.Lemmas.FactorizationHomology.Properties.SingleFamilies
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Algebras over framed disks

The unions of cubes with their rectilinear embeddings are equivalent to the unions of framed disks
with all their framed embeddings, and so algebras over framed disks are algebras over the little
cubes.  Hence a left adjoint of restriction to the one is a left adjoint of restriction to the
other.

## Main results

* `RefinedNotions.isEquivalence_cubeFamilies_framedDisks`: the inclusion of the cubes in the framed
  disks is an equivalence.
* `RefinedNotions.isSymMonFunctor_framedDisks_ι`: the inclusion of the framed disks in the framed
  manifolds is symmetric monoidal.
* `RefinedNotions.isEquivalence_framedDisks_restriction`: algebras over framed disks are algebras over
  the little cubes.
* `RefinedNotions.nonempty_adjunction_comp_iff`: adjunctions and an equivalence of their sources.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat FactorizationHomology

noncomputable section

namespace RefinedNotions

section Adjunctions

attribute [local instance] TwoCells.homCategoryQCat

/-- An equivalence before a left adjoint can be put after its right adjoint. -/
theorem nonempty_adjunction_comp_iff {C D M : SSet.{u}} (hC : Quasicategory C)
    (hD : Quasicategory D) (hM : Quasicategory M) {E : C ⟶ D} (h : IsEquivalence E) (G : D ⟶ M)
    (R : M ⟶ C) :
    Nonempty (InfinityCat.Adjunction (C := ⟨C, hC⟩) (D := ⟨M, hM⟩) (ObjectProperty.homMk (E ≫ G))
        (ObjectProperty.homMk R)) ↔
      Nonempty (InfinityCat.Adjunction (C := ⟨D, hD⟩) (D := ⟨M, hM⟩) (ObjectProperty.homMk G)
        (ObjectProperty.homMk (R ≫ E))) := by
  let Φ : (⟨C, hC⟩ : SSet.QCat.{u}) ⟶ ⟨D, hD⟩ := ObjectProperty.homMk E
  let G' : (⟨D, hD⟩ : SSet.QCat.{u}) ⟶ ⟨M, hM⟩ := ObjectProperty.homMk G
  let R' : (⟨M, hM⟩ : SSet.QCat.{u}) ⟶ ⟨C, hC⟩ := ObjectProperty.homMk R
  obtain ⟨Ψ, ⟨a⟩, ⟨b⟩, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (Φ := Φ) h
  refine (Adjunction.nonempty_iff_bicategory (Φ ≫ G') R').trans
    (Iff.trans ⟨fun ⟨c⟩ => (b.comp c).nonempty_of_isoLeft ?_,
      fun ⟨c⟩ => (a.comp c).nonempty_of_isoRight ?_⟩
        (Adjunction.nonempty_iff_bicategory G' (R' ≫ Φ)).symm)
  · exact (Bicategory.associator Ψ Φ G').symm ≪≫ Bicategory.whiskerRightIso ε G' ≪≫
      Bicategory.leftUnitor G'
  · exact Bicategory.associator R' Φ Ψ ≪≫ Bicategory.whiskerLeftIso R' η.symm ≪≫
      Bicategory.rightUnitor R'

end Adjunctions

variable {n : ℕ}

/-- An isomorphism of families of framed manifolds gives an invertible edge. -/
theorem nonempty_invStruct_of_iso {X Y : FrFam.{1} n} (i : X ≅ Y) :
    Nonempty ((nerve.edgeMk i.hom).map (FrOp.ofNerve.{1} n)).InvStruct := by
  obtain ⟨a⟩ := (nerve.nonempty_compStruct_iff i.hom i.inv _).2 i.hom_inv_id
  obtain ⟨b⟩ := (nerve.nonempty_compStruct_iff i.inv i.hom _).2 i.inv_hom_id
  let I : (nerve.edgeMk i.hom).InvStruct :=
    ⟨nerve.edgeMk i.inv, nerve.edgeMk_id X ▸ a, nerve.edgeMk_id Y ▸ b⟩
  exact ⟨I.map (FrOp.ofNerve n)⟩

/-- An isomorphism followed by an exact morphism gives a coCartesian edge. -/
theorem isCoCartesianEdge_iso_comp {X Y Z : FrFam.{1} n} (i : X ≅ Y) {u : Y ⟶ Z}
    (hu : FrFam.Hom.IsExact u) : IsCoCartesianEdge (FrOp.proj.{1} n)
      ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (i.hom ≫ u))) := by
  have := kanComplex_frFam_sHom.{1} (n := n)
  have : Quasicategory (FrOp.{1} n) := CoherentNerve.quasicategory_simplicialNerve
  have hp : InnerFibration (FrOp.proj.{1} n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff i.hom u (i.hom ≫ u)).2 rfl
  obtain ⟨I⟩ := nonempty_invStruct_of_iso i
  have h := IsCoCartesianEdge.long_of_triangle hp (c.map (FrOp.ofNerve n)).simplex
  rw [(c.map _).d₂, (c.map _).d₁, (c.map _).d₀] at h
  exact h (isCoCartesianEdge_of_isInvertibleEdge hp _ ⟨I.ofEq rfl⟩)
    (FrOp.isCoCartesianEdge_of_isExact hu)

/-- The disjoint union of framed disks is their tensor product in the framed manifolds. -/
theorem isSymMonFunctor_framedDisks_ι (n : ℕ) :
    IsSymMonFunctor (framedDisks.proj n) (FrOp.proj.{1} n) (framedDisks n).ι := by
  have := kanComplex_frFam_sHom.{1} (n := n)
  have : Quasicategory (FrOp.{1} n) := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory (framedDisks n : SSet.{1}) := quasicategory_fullSubcomplex _
  refine ⟨rfl, fun ε hε => isCoCartesianEdge_map_of_exists_lift (D := FinPtd.{1})
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) (framedDisks.proj n))
      (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) (FrOp.proj.{1} n)) _
        (fun x f hf => ?_) hε⟩
  obtain ⟨v, hv⟩ := x
  obtain ⟨m, k, ⟨i⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 hv
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{1} n, v = FrOp.vertex X := ⟨_, (FrOp.vertex_family v).symm⟩
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (hf.trans (FrOp.proj_vertex _))
  obtain ⟨N, u, hu, hex, -⟩ := RectFam.exists_isExact_rect (RectFam.cubes.{1} (n := n) k)
    ((FrFam.indexFunctor n).map i.inv ≫ α)
  have he : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (i.hom ≫ u.1)) ∈
      (framedDisks n).obj (op ⦋1⦌) :=
    edge_mem_fullSubcomplex_of_mem ((nerve.edgeMk (i.hom ≫ u.1)).map (FrOp.ofNerve n))
      ⟨m, k, ⟨i⟩⟩ ⟨l, N, ⟨Iso.refl _⟩⟩
  refine ⟨⟨_, he⟩, Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ _), ?_,
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ (isCoCartesianEdge_iso_comp i hex),
      isCoCartesianEdge_iso_comp i hex⟩
  exact (FrOp.proj_app_edge _).trans (congrArg (fun φ : FinPtd.of X.card ⟶ FinPtd.of l =>
    ComposableArrows.mk₁ φ) (((FrFam.indexFunctor n).map_comp i.hom u.1).trans
      ((congrArg ((FrFam.indexFunctor n).map i.hom ≫ ·) hu).trans
        (((FrFam.indexFunctor n).mapIso i).hom_inv_id_assoc _))))

/-- Unions of cubes are unions of framed disks. -/
theorem mem_framedDisks_of_mem_cubeFamilies {x : (FrOp.{1} n) _⦋0⦌}
    (hx : x ∈ (cubeFamilies.{1} n).obj (op ⦋0⦌)) :
    ∃ (m : ℕ) (k : Fin m → ℕ), Nonempty (FrOp.family x ≅ .of fun i => Sum.inl (k i)) :=
  (vertex_mem_fullSubcomplex_iff _).1 (cubeFamilies_le_framedDisks n _ hx)

/-- Every family of unions of framed disks is equivalent to one of unions of cubes. -/
theorem exists_isInvertibleEdge_cubeFamilies {x : (FrOp.{1} n) _⦋0⦌}
    (hx : ∃ (m : ℕ) (k : Fin m → ℕ), Nonempty (FrOp.family x ≅ .of fun i => Sum.inl (k i))) :
    ∃ y ∈ (cubeFamilies.{1} n).obj (op ⦋0⦌), ∃ e : Edge y x, IsInvertibleEdge e := by
  obtain ⟨m, k, ⟨i⟩⟩ := hx
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{1} n, x = FrOp.vertex X := ⟨_, (FrOp.vertex_family x).symm⟩
  obtain ⟨I⟩ := nonempty_invStruct_of_iso i.symm
  exact ⟨_, (vertex_mem_cubeFamilies_iff _).2 fun j => ⟨k j, rfl⟩, _,
    I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Framed disks are cubes**: the inclusion of the unions of cubes, with their rectilinear
embeddings, in the unions of framed disks, with all their framed embeddings, is an equivalence. -/
theorem isEquivalence_cubeFamilies_framedDisks (n : ℕ) :
    IsEquivalence (Subcomplex.homOfLE (cubeFamilies_le_framedDisks n)) :=
  isEquivalence_homOfLE_cubeFamilies (fun _ => mem_framedDisks_of_mem_cubeFamilies)
    fun _ => exists_isInvertibleEdge_cubeFamilies

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- Symmetric monoidal functors on framed manifolds restrict to framed disks, and those on framed
disks restrict to the unions of cubes. -/
theorem exists_framedDisks_restrictions (n : ℕ) (q : V ⟶ NFin.{1}) :
    ∃ (toCubes : (FunTensor (framedDisks.proj n) q : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}))
      (res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
        (FunTensor (framedDisks.proj n) q : SSet.{1})),
      toCubes ≫ (FunTensor (cubeFamilies.proj n) q).ι = (FunTensor (framedDisks.proj n) q).ι ≫
        (MonoidalClosed.pre (Subcomplex.homOfLE (cubeFamilies_le_framedDisks n))).app V ∧
      res ≫ (FunTensor (framedDisks.proj n) q).ι =
        (FunTensor (FrOp.proj n) q).ι ≫ (MonoidalClosed.pre (framedDisks n).ι).app V :=
  ⟨_, _, Subcomplex.lift_ι _ (range_pre_le_funTensor
      (isSymMonFunctor_of_isEquivalence (isEquivalence_cubeFamilies_framedDisks n) rfl) q),
    Subcomplex.lift_ι _ (range_pre_le_funTensor (isSymMonFunctor_framedDisks_ι n) q)⟩

variable {toCubes : (FunTensor (framedDisks.proj n) q : SSet.{1}) ⟶
    (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
  (hc : toCubes ≫ (FunTensor (cubeFamilies.proj n) q).ι = (FunTensor (framedDisks.proj n) q).ι ≫
    (MonoidalClosed.pre (Subcomplex.homOfLE (cubeFamilies_le_framedDisks n))).app V)
include hc

/-- **Algebras over framed disks are algebras over the little cubes**: restriction to the unions of
cubes is an equivalence. -/
theorem isEquivalence_framedDisks_restriction [InnerFibration q] : IsEquivalence toCubes :=
  isEquivalence_restriction_cubeFamilies (fun _ => mem_framedDisks_of_mem_cubeFamilies)
    (fun _ => exists_isInvertibleEdge_cubeFamilies) hc

/-- Restriction to framed disks and then to the unions of cubes is restriction to these. -/
theorem framedDisks_restriction_comp {res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (framedDisks.proj n) q : SSet.{1})}
    (hr : res ≫ (FunTensor (framedDisks.proj n) q).ι =
      (FunTensor (FrOp.proj n) q).ι ≫ (MonoidalClosed.pre (framedDisks n).ι).app V) :
    (res ≫ toCubes) ≫ (FunTensor (cubeFamilies.proj n) q).ι =
      (FunTensor (FrOp.proj n) q).ι ≫ (MonoidalClosed.pre (cubeFamilies n).ι).app V := by
  rw [Category.assoc, hc, ← Category.assoc, hr, Category.assoc,
    ← Subcomplex.homOfLE_ι (cubeFamilies_le_framedDisks n), MonoidalClosed.pre_map,
    NatTrans.comp_app]

end RefinedNotions
