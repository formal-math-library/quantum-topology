/-
The tensor product with a fixed category as a left adjoint.
-/
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.PseudofunctorArrow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.FirstRow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.Transport
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.PairTransformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The tensor product with a fixed category as a left adjoint

In the first row of the category of operators of finitely cocomplete linear categories, the pairs
with second member `V` form a functor to the fibre over `{*, 1, 2}`.  Its members are the first
member and `V`, and its tensor product is left adjoint to the right exact functors from `V`.

* `ComparisonTheorems.TCPresentation.toFirstRow`: the isomorphism between the Duskin nerve of finitely
  cocomplete linear categories and the infinity-category underlying the first row.
* `ComparisonTheorems.TCPresentation.pairRow`: the pairs with second member `V`, with members
  `areNaturallyEquivalent_pairRow_fst` and `areNaturallyEquivalent_pairRow_snd`.
* `ComparisonTheorems.TCPresentation.exists_isLeftAdjoint_pairRow`: the tensor product with `V` is a left
  adjoint.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HigherCat TensorCat Published2.DuskinNerve

noncomputable section

namespace ComparisonTheorems.TCPresentation

/-- A 1-cell to a family with a single member that uses all variables has universal coordinates if
its functor of several variables is universal. -/
theorem RexOp.isUniversalHom_of_multi {k : Type w} [CommRing k] {X : RexOp.{w} k}
    {D : RexCat.{w, w, w + 1} k} {e : X ⟶ one D} (h : ∀ i, e.index i = some (0 : Fin 1))
    (he : IsUniversalMultilinear k (Hom.multi e)) : IsUniversalHom e := by
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  obtain ⟨G, hG, hGeq⟩ := exists_coord e rfl (0 : Fin 1)
  refine ⟨G, ?_, hGeq⟩
  let ε : {i : Fin X.size // e.index i = some (0 : Fin 1)} ≃ Fin X.size :=
    Equiv.subtypeUnivEquiv h
  let E := Pi.equivalenceOfEquiv (fun i => (X.cat i : Type (w + 1))) ε
  have hE : IsUniversal (piTests fun i => idTests (X.cat (ε i)))
      (piTests fun i => idTests (X.cat i)) E.functor := by
    refine IsUniversal.of_equivalence E fun D G => ?_
    rw [isTested_comap_iff ε (𝔸 := fun i => (X.cat i : Type (w + 1))) fun i => idTests (X.cat i)]
    exact ⟨fun h => h.of_iso (E.invFunIdAssoc G).symm, fun h => h.of_iso (E.invFunIdAssoc G)⟩
  exact isUniversal_iff.1 ((hE.comp (isUniversal_iff.2 he)).of_iso
    (Functor.isoWhiskerLeft E.functor (eqToIso hGeq) ≪≫ E.funInvIdAssoc G))

variable (k : Type w) [CommRing k]

/-- Families of a fixed size, with maps over the identity, lie in a fibre of the first row. -/
theorem duskinMap_comp_rowProj
    {F : StrictlyUnitaryPseudofunctor (RexCat.{w, w, w + 1} k) (RexOp.{w} k)} {n : ℕ}
    (h : ∀ {C D : RexCat.{w, w, w + 1} k} (f : C ⟶ D), ComposableArrows.mk₁
      (baseMap (RexOp.proj k) (F.map f)) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w + 2} n))) :
    (duskinMap F ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt n) := by
  have : IsStrictSegal NFin.{w + 2} := inferInstanceAs (nerve FinPtd.{w + 2}).IsStrictSegal
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨C, D, f, rfl⟩ : ∃ (C D : RexCat.{w, w, w + 1} k) (f : C ⟶ D), cellEdge f = e :=
    ⟨_, _, _, cellEdge_map e⟩
  refine (congrArg (fun e => (rowProj k ⦋0⦌).app _ ((firstRow _).app _ e))
    (duskinMap_cellEdge F f)).trans ((congrArg ((rowProj k ⦋0⦌).app _) (firstRow_cellEdge _)).trans
      ((rowsProj_app_cellEdge _ _ _).trans ((h f).trans ?_)))
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- The isomorphism between the Duskin nerve of finitely cocomplete linear categories and the
infinity-category underlying the first row. -/
def toFirstRow : duskinNerve (RexCat.{w, w, w + 1} k) ⟶ underlying (rowProj k ⦋0⦌) :=
  firstRow _ ≫ toUnderlying k ⦋0⦌

/-- The infinity-category underlying the first row is the Duskin nerve of the bicategory of finitely
cocomplete linear categories. -/
instance isIso_toFirstRow : IsIso (toFirstRow k) :=
  inferInstanceAs (IsIso (firstRow _ ≫ toUnderlying k ⦋0⦌))

/-- A category in the first row is the family with this category as its only member. -/
theorem toFirstRow_comp_ι : toFirstRow k ≫ (underlying (rowProj k ⦋0⦌)).ι =
    duskinMap onePseudofunctor ≫ firstRow _ := by
  ext n X
  refine Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => heq_of_eq (Iso.ext
    (NatTrans.ext (funext fun _ => ?_)))
  exact (Category.id_comp _).symm

variable {k}

/-! ### Homotopies over a map of indices -/

section

variable {K : SSet.{w + 2}} {X Y : Diagrams K (RexOp.{w} k)} {F : X ⟶ Y}
  {c : K ⊗ Δ[1] ⟶ duskinNerve (RexOp.{w} k)} {m n : ℕ}

/-- The homotopy of a transformation lies over a map of indices if its ends and its 1-cells do. -/
theorem IsReadAs.comp_rowProj_eq_snd (hc : IsReadAs c F)
    (f : Edge (NFin.pt.{w + 2} m) (NFin.pt n))
    (h₀ : (ι₀ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt m))
    (h₁ : (ι₁ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt n))
    (h : ∀ x, ComposableArrows.mk₁ (baseMap (RexOp.proj k) (F.app x)) = f.edge) :
    (c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
  refine eq_snd_comp_of_edges (D := FinPtd.{w + 2}) f h₀ h₁ fun x => ?_
  exact (SSet.yonedaEquiv_comp _ (rowProj k ⦋0⦌)).trans ((congrArg ((rowProj k ⦋0⦌).app _)
    (hc.component_firstRow x)).trans ((rowsProj_app_cellEdge _ _ _).trans (h x)))

/-- The homotopy of a transformation whose 1-cells have universal coordinates is coCartesian. -/
theorem IsReadAs.isCoCartesianTransformation (hc : IsReadAs c F)
    (f : Edge (NFin.pt.{w + 2} m) (NFin.pt n))
    (h₀ : (ι₀ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt m))
    (h₁ : (ι₁ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt n))
    (h : ∀ x, ComposableArrows.mk₁ (baseMap (RexOp.proj k) (F.app x)) = f.edge)
    (hF : ∀ x, RexOp.IsUniversalHom (F.app x)) :
    IsCoCartesianTransformation (rowProj k ⦋0⦌) f.edge (c ≫ firstRow _) := by
  refine ⟨hc.comp_rowProj_eq_snd f h₀ h₁ h, fun x => ?_⟩
  rw [hc.component_firstRow]
  exact (hF x).isCoCartesianEdge (op fun _ => ⦋0⦌)

end

/-! ### The pairs with a fixed second member -/

variable (V : RexCat.{w, w, w + 1} k)

/-- The pairs with second member `V`, as a functor to the fibre over `{*, 1, 2}`. -/
def pairRow : duskinNerve (RexCat.{w, w, w + 1} k) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 2) :=
  Subcomplex.lift (duskinMap (pairPseudofunctor V) ≫ firstRow _)
    (range_le_fibre _ _ _ (duskinMap_comp_rowProj k fun _ => rfl))

/-- The first member of the pair `(C, V)` is `C`. -/
theorem areNaturallyEquivalent_pairRow_fst
    {G : (fibre (rowProj k ⦋0⦌) (NFin.pt 2) : SSet.{w + 2}) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 1)}
    (hG : IsAssociatedFunctor (rowProj k ⦋0⦌) (NFin.rho 2 0) G) :
    AreNaturallyEquivalent (pairRow V ≫ G) (toFirstRow k) := by
  have hp := (RexOp.isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)).isCoCartesianFibration
  obtain ⟨c, h₀, h₁, hc⟩ := exists_homotopy (fstTrans V)
  refine hG.areNaturallyEquivalent_comp_of_transformation hp (h := c ≫ firstRow _)
    (hc.isCoCartesianTransformation _ ?_ ?_ (fun _ => rfl) fun _ => RexOp.isUniversalHom_proj _ _)
      ((congrArg (· ≫ firstRow _) h₀).trans (Subcomplex.lift_ι _ _).symm)
      ((congrArg (· ≫ firstRow _) h₁).trans (toFirstRow_comp_ι k).symm)
  · exact (congrArg (fun φ => (φ ≫ firstRow _) ≫ rowProj k ⦋0⦌) h₀).trans
      (duskinMap_comp_rowProj k fun _ => rfl)
  · exact (congrArg (fun φ => (φ ≫ firstRow _) ≫ rowProj k ⦋0⦌) h₁).trans
      (duskinMap_comp_rowProj k fun _ => rfl)

/-- The vertex of a category in the first row. -/
theorem toFirstRow_cellVertex : ((toFirstRow k).app _ (cellVertex V)).1 =
    (firstRow _).app _ (cellVertex (RexOp.one V)) :=
  (congrArg (fun φ => φ.app _ (cellVertex V)) (toFirstRow_comp_ι k)).trans
    (congrArg ((firstRow _).app _) (duskinMap_cellVertex _ _))

/-- The second member of the pair `(C, V)` is `V`. -/
theorem areNaturallyEquivalent_pairRow_snd
    {G : (fibre (rowProj k ⦋0⦌) (NFin.pt 2) : SSet.{w + 2}) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 1)}
    (hG : IsAssociatedFunctor (rowProj k ⦋0⦌) (NFin.rho 2 1) G) :
    AreNaturallyEquivalent (pairRow V ≫ G) (SSet.const ((toFirstRow k).app _ (cellVertex V))) := by
  have hp := (RexOp.isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)).isCoCartesianFibration
  obtain ⟨c, h₀, h₁, hc⟩ := exists_isReadAs (sndTrans V (universalDiagram _))
  rw [homEquiv_mapDiagram_universalDiagram] at h₀
  have hy : ι₁ ≫ c ≫ firstRow _ = (SSet.const ((toFirstRow k).app _ (cellVertex V)) :
      duskinNerve (RexCat.{w, w, w + 1} k) ⟶ _) ≫ (underlying (rowProj k ⦋0⦌)).ι :=
    (congrArg (· ≫ firstRow _) (h₁.trans (homEquiv_const _))).trans ((const_comp _ _).trans
      ((congrArg SSet.const (toFirstRow_cellVertex V).symm).trans
        (const_comp ((toFirstRow k).app _ (cellVertex V)) (underlying (rowProj k ⦋0⦌)).ι).symm))
  refine hG.areNaturallyEquivalent_comp_of_transformation hp (h := c ≫ firstRow _)
    (hc.isCoCartesianTransformation _ ?_ ?_ (fun _ => rfl) fun _ => RexOp.isUniversalHom_proj _ _)
      ((congrArg (· ≫ firstRow _) h₀).trans (Subcomplex.lift_ι _ _).symm) hy
  · exact (congrArg (fun φ => (φ ≫ firstRow _) ≫ rowProj k ⦋0⦌) h₀).trans
      (duskinMap_comp_rowProj k fun _ => rfl)
  · rw [hy, Category.assoc, fibre_ι_comp, comp_const]

/-! ### The tensor product with a fixed category -/

/-- A universal functor of two variables is a universal arrow to the right exact functors. -/
theorem isUniversalFor_homPseudofunctor {A P : RexCat.{w, w, w + 1} k} {u : A ⟶ homCat V P}
    (hu : IsUniversalMultilinear k ((homMulti A V P).obj u)) :
    IsUniversalFor (homPseudofunctor V).toPseudofunctor u where
  exists_iso {D} b :=
    have := isEquivalence_homMap_precomp hu D
    ⟨_, ⟨(homMap V P D ⋙ Bicategory.precomp (homCat V D) u).objObjPreimageIso b⟩⟩
  bijective {D} g g' :=
    have := isEquivalence_homMap_precomp hu D
    ((Functor.FullyFaithful.ofFullyFaithful (homMap V P D ⋙
      Bicategory.precomp (homCat V D) u)).isoEquiv (X := g) (Y := g')).bijective

/-- **The tensor product with a fixed category is a left adjoint.** -/
theorem exists_isLeftAdjoint_pairRow : ∃ L : duskinNerve (RexCat.{w, w, w + 1} k) ⟶
    duskinNerve (RexCat.{w, w, w + 1} k), IsLeftAdjoint L (duskinMap (homPseudofunctor V)) ∧
      ∀ T, IsAssociatedFunctor (rowProj k ⦋0⦌) (NFin.fold 2) T →
        AreNaturallyEquivalent (pairRow V ≫ T) (L ≫ toFirstRow k) := by
  have hp := (RexOp.isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)).isCoCartesianFibration
  obtain ⟨c, h₀, h₁, hc⟩ := exists_homotopy (evalTrans V)
  have e₀ : ι₀ ≫ c ≫ firstRow _ = duskinMap (homPseudofunctor V) ≫ pairRow V ≫
      (fibre (rowProj k ⦋0⦌) (NFin.pt 2)).ι :=
    congrArg (· ≫ firstRow _) (h₀.trans (duskinMap_comp _ _))
  have e₁ : ι₁ ≫ c ≫ firstRow _ = toFirstRow k ≫ (fibre (rowProj k ⦋0⦌) (NFin.pt 1)).ι :=
    (congrArg (· ≫ firstRow _) h₁).trans (toFirstRow_comp_ι k).symm
  refine exists_isLeftAdjoint_transport (D := FinPtd.{w + 2}) hp (NFin.fold 2) (pairRow V)
    (toFirstRow k) (duskinMap (homPseudofunctor V)) (c ≫ firstRow _) e₀ e₁
      (hc.comp_rowProj_eq_snd (NFin.fold 2) ?_ ?_ fun _ => rfl) fun x => ?_
  · rw [e₀, Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  · rw [e₁, Category.assoc, fibre_ι_comp, comp_const]
  · obtain ⟨A, rfl⟩ := exists_cellVertex_eq x
    obtain ⟨P, T, hT⟩ := exists_isUniversalMultilinear (k := k) (RexOp.pair A V).cat
    obtain ⟨u, ⟨i⟩⟩ := exists_homMulti_iso hT.isRightExactMultilinear
    have hu : IsUniversalMultilinear k ((homMulti A V P).obj u) := hT.of_iso i.symm
    let e : RexOp.pair A V ⟶ RexOp.one P := (RexOp.pairLeft V _ _).obj u ≫ evalCell V P
    have he : RexOp.IsUniversalHom e := RexOp.isUniversalHom_of_multi (fun _ => rfl) hu
    obtain ⟨t₂, t₀, t₁⟩ := δ_cellTriangle (Iso.refl e)
    let ε : Edge (cellVertex A) ((duskinMap (homPseudofunctor V)).app _ (cellVertex P)) :=
      .mk (cellEdge u) (δ_one_cellEdge u)
        ((δ_zero_cellEdge u).trans (duskinMap_cellVertex (homPseudofunctor V) P).symm)
    refine ⟨cellVertex P, ε, (firstRow _).app _ (cellTriangle (Iso.refl e)), ?_, ?_, ?_, ?_⟩
    · exact ((isUniversalFor_homPseudofunctor V hu).isUniversalOnSimplices
        (isOnCells_duskinMap (homPseudofunctor V))).isUniversalArrow (e := ε)
          (fillsBoundaries_duskinNerve _) (fillsBoundaries_duskinNerve _)
    · exact (SSet.δ_naturality_apply (firstRow _) 2 _).symm.trans (congrArg ((firstRow _).app _)
        (t₂.trans (duskinMap_cellEdge (pairPseudofunctor V) u).symm))
    · exact (SSet.δ_naturality_apply (firstRow _) 0 _).symm.trans ((congrArg ((firstRow _).app _)
        t₀).trans ((firstRow_cellEdge _).trans (hc.component_firstRow (cellVertex P)).symm))
    · exact (congrArg (IsCoCartesianEdge (rowProj k ⦋0⦌)) ((SSet.δ_naturality_apply (firstRow _) 1
        _).symm.trans ((congrArg ((firstRow _).app _) t₁).trans (firstRow_cellEdge _)))).mpr
          (he.isCoCartesianEdge (op fun _ => ⦋0⦌))

end ComparisonTheorems.TCPresentation

end
