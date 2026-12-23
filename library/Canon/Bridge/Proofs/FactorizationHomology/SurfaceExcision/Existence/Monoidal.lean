/-
The extension of a disk algebra is a symmetric monoidal functor.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceTerminal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.DiscCylinder
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.UnionDiscs
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.Lemmas.InfinityCat.CoCartesianCancel

/-!
# The extension of a disk algebra is symmetric monoidal

A coCartesian edge of families of surfaces is a push followed by an equivalence.  The section of
the extension inverts a push: the open disks of the target with those of the discarded members
give cofinal families of disks over both ends, and the pushes of these families, which the
algebra sends to coCartesian edges, form a cylinder between them.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main results

* `FactorizationHomology.Mfld2Op.isEquivalenceEdge_val_pushHom`
* `FactorizationHomology.Mfld2Op.isSymMonFunctor_of_extension`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection sliceCocone vertexValue vertexObj baseChain slice
  toSlice vertexMap)

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The edge of a morphism between families of disks is an edge of disks. -/
theorem edge_mem_disks {A B : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (f : A ⟶ B) (hA : ∀ i, Surface.IsDiskUnion false (A.2 i))
    (hB : ∀ i, Surface.IsDiskUnion false (B.2 i)) :
    edge f ∈ (Disk2Op.{u} s false).obj (op ⦋1⦌) := fun v => by
  have key : ∀ Z, Z = A ∨ Z = B → ∀ i, Surface.IsDiskUnion false (Z.2 i) := by
    rintro Z (rfl | rfl)
    exacts [hA, hB]
  exact key _ (family_map_edge f v)

theorem map_vertexMap_zero {Z : SSet.{u + 1}} (e : Z _⦋1⦌) :
    Z.map (vertexMap (0 : Fin 2)).op e = Z.δ 1 e := by
  refine congrArg (fun g => Z.map (Quiver.Hom.op g) e) ?_
  ext i
  fin_cases i
  rfl

theorem map_vertexMap_one {Z : SSet.{u + 1}} (e : Z _⦋1⦌) :
    Z.map (vertexMap (1 : Fin 2)).op e = Z.δ 0 e := by
  refine congrArg (fun g => Z.map (Quiver.Hom.op g) e) ?_
  ext i
  fin_cases i
  rfl

variable (Φ : PartialSection ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
    (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)

/-- A section with colimit cocones on the disks over every family which inverts the coCartesian
edges of disks inverts the pushes of families. -/
theorem isEquivalenceEdge_val_pushHom (hq : IsSymmetricMonoidal q)
    (hcol : ∀ (x : (Mfld2Op.{u} s).1 _⦋0⦌) (c : SegalGamma)
      (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := IsDisksVertex s) Φ x h) (vertexValue _ Φ x h))
    (hdisks : ∀ e ∈ (Disk2Op.{u} s false).obj (op ⦋1⦌), IsCoCartesianEdge (Mfld2Op.{u} s).2 e →
      ∀ (c : SegalGamma)
        (k : (baseChain ((Mfld2Op.{u} s).2 ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
          (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) e k) trivial)))
    (X : Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) (Y : Fin l → Surface.{u} s)
    (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
    (hY : ∀ j, IsDisjointUnion (Surface.forget.{u} s)
      (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (inc j)) {c : SegalGamma}
    (h : (baseChain ((Mfld2Op.{u} s).2 ≫ toSegalNerve)
      (edge (Fam.pushHom X α Y inc hY))).obj (Fin.last 1) ⟶ c) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) (edge (Fam.pushHom X α Y inc hY)) h)
        trivial)) := by
  obtain ⟨η, hη, hηcc⟩ := exists_pushDiscsTransformation X α Y inc hY
  let M₂ := CategoryTheory.nerveMap (doubleTopToCylinder (T := PushDiscs X α Y)) ≫ cylinderNerve η
  have he : M₂.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (le_top :
      ((⊤ : WithTop (PushDiscs X α Y)) : WithTop (WithTop (PushDiscs X α Y))) ≤ ⊤))) =
      edge (Fam.pushHom X α Y inc hY) :=
    (cylinderNerve_app_mk₁ η (a := ⊤) rfl rfl).trans (congrArg edge hη)
  have hP : ∀ t : PushDiscs X α Y, IsDisksVertex s (M₂.app (op ⦋0⦌) (ComposableArrows.mk₀
      ((t : WithTop (PushDiscs X α Y)) : WithTop (WithTop (PushDiscs X α Y))))) := fun t => by
    have e : M₂.app (op ⦋0⦌) (ComposableArrows.mk₀
        ((t : WithTop (PushDiscs X α Y)) : WithTop (WithTop (PushDiscs X α Y)))) =
        OperadicNerve.vertex ((sourceDiagram X α Y inc hY).obj (t : WithTop (PushDiscs X α Y))) :=
      (congrArg ((cylinderNerve η).app (op ⦋0⦌)) (ComposableArrows.ext₀
        (rfl : _ = ((0 : Fin 2), (t : WithTop (PushDiscs X α Y)))) :
          _ = ComposableArrows.mk₀ ((0 : Fin 2), (t : WithTop (PushDiscs X α Y))))).trans
        (cylinderNerve_app_mk₀ η _)
    rw [e]
    exact fun _ => isDiskUnion_discSurface _
  have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  let τ := Canon.RelativeExtension.ofDoubleTopChains M₂ he hP
  have hv₀ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve (PushDiscs X α Y)).obj m),
      ((τ ≫ toSlice (IsDisksVertex s) _ 0).app m t).1.1 =
        (discsFamilyNerve X (sourceDiscs X α Y inc hY)).app (op ⦋m.unop.len + 1⦌)
          (SSet.topChain t) := fun m t =>
    (Canon.RelativeExtension.ofDoubleTopChains_toSlice M₂ he hP 0 WithTop.coe_mono
      (fun _ => rfl) rfl t).trans ((congrArg ((cylinderNerve η).app _)
        (SSet.cylinderChain_ext fun _ => rfl)).trans
        (cylinderNerve_app_end_zero η (SSet.topChain t)))
  have hv₁ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve (PushDiscs X α Y)).obj m),
      ((τ ≫ toSlice (IsDisksVertex s) _ 1).app m t).1.1 =
        (cylinderNerve η).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ topToCylinder) := fun m t =>
    (Canon.RelativeExtension.ofDoubleTopChains_toSlice M₂ he hP 1
      (WithTop.coe_mono (α := PushDiscs X α Y)).withTop_map (fun _ => rfl) rfl t).trans
      (congrArg ((cylinderNerve η).app _) (SSet.cylinderChain_ext fun j => by
        show doubleTopToCylinder.obj (WithTop.map WithTop.some ((SSet.topChain t).obj j)) =
          topToCylinder.obj ((SSet.topChain t).obj j)
        generalize (SSet.topChain t).obj j = a
        induction a using WithTop.recTopCoe <;> rfl))
  refine Canon.RelativeExtension.isEquivalenceEdge_val (IsDisksVertex s) Φ _ h τ ?_ ?_
  · exact isColimitCylinder_of_val Φ hcol hq X (sourceDiscs X α Y inc hY)
      (isCofinal_sourceDiscs X α Y inc hY)
      ((map_vertexMap_zero _).trans (δ_one_edge _)) _ hv₀ _
  · refine isColimitCylinder_of_cylinder Φ hcol hq
      (Fam.ofFn (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) Y)
      (targetDiscs X α Y) (isCofinal_targetDiscs X α Y) η (fun t _ => isDiskUnion_discSurface _)
      (fun t c k => hdisks _ ?_ (hηcc _) c k)
      ((map_vertexMap_one _).trans (δ_zero_edge _)) _ hv₁ _
    exact edge_mem_disks _ (fun _ => isDiskUnion_discSurface _)
      fun _ => isDiskUnion_discSurface _

variable {Φ}

/-- The extension of a disk algebra to all families of surfaces is a symmetric monoidal
functor. -/
theorem isSymMonFunctor_of_extension (hq : IsSymmetricMonoidal q)
    {A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V} (hA : IsDiskAlgebra s false q A)
    (hΦc : ∀ x, ¬ IsDisksVertex s x → ∀ (c : SegalGamma)
      (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := IsDisksVertex s) Φ x h) (vertexValue _ Φ x h))
    {g : (Mfld2Op.{u} s).1 ⟶ elements q}
    (hgq : (g ≫ elementsToTotal q) ≫ q = (Mfld2Op.{u} s).2)
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom))
    (hgA : AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ g ≫ elementsToTotal q) A) :
    IsSymMonFunctor (Mfld2Op.{u} s).2 q (g ≫ elementsToTotal q) := by
  have hin := hq.isCoCartesianFibration.1
  have := hin
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hcol : ∀ (x : (Mfld2Op.{u} s).1 _⦋0⦌) (c : SegalGamma)
      (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone _ (P := IsDisksVertex s) Φ x h)
        (vertexValue _ Φ x h) := fun x c h => by
    by_cases hx : IsDisksVertex s x
    · have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
        quasicategory_straightenObj hq.isCoCartesianFibration _
      exact Canon.RelativeExtension.isColimitCylinder_sliceCocone_of_prop Φ hx h
    · exact hΦc x hx c h
  have hdisks : ∀ e ∈ (Disk2Op.{u} s false).obj (op ⦋1⦌),
      IsCoCartesianEdge (Mfld2Op.{u} s).2 e → ∀ (c : SegalGamma)
        (k : (baseChain ((Mfld2Op.{u} s).2 ≫ toSegalNerve) e).obj (Fin.last 1) ⟶ c),
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
          (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) e k) trivial)) := fun e he hcc c k =>
    isEquivalenceEdge_val_of_isCoCartesianEdge hq hg
      (AreNaturallyEquivalentOver.isCoCartesianEdge hin hgA.symm_of_nerve (e := ⟨e, he⟩)
        (hA.2.2 _ (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ ⟨e, he⟩ hcc))) k
  refine ⟨hgq, fun e he => ?_⟩
  obtain ⟨X, Z, f, rfl⟩ := exists_edge_eq e
  let α := Fam.Hom.index f
  choose Y inc _ hY using fun j : Fin Z.1 => InfinityCat.exists_isDisjointUnion
    (U := Surface.forget.{u} s) (Surface.continuous_comp.{u} s) (fun _ => True)
    (let ⟨S₀, _, h, hu⟩ := Surface.exists_empty.{u} s false; ⟨S₀, trivial, h, hu⟩)
    (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
      ⟨S, inl, inr, trivial, h⟩) {i : Fin X.1 // α i = some j} (fun i => X.2 i) fun _ => trivial
  obtain ⟨y, -, hyβ, hy⟩ := Fam.exists_pushHom_comp_eq X α Y inc hY (T := PUnit.{u + 1})
    (fun _ => f) continuous_const some fun _ i => (Option.bind_fun_some (α i)).symm
  let t := triangle (Fam.pushHom X α Y inc hY) (y PUnit.unit)
    ((Path.refl f).cast rfl (hy PUnit.unit))
  have ht₂ : (Mfld2Op.{u} s).1.δ 2 t = edge (Fam.pushHom X α Y inc hY) := δ_two_triangle _ _ _
  have ht₁ : (Mfld2Op.{u} s).1.δ 1 t = edge f := δ_one_triangle _ _ _
  have ht₀ : (Mfld2Op.{u} s).1.δ 0 t = edge (y PUnit.unit) := δ_zero_triangle _ _ _
  have hy₀ : IsCoCartesianEdge (Mfld2Op.{u} s).2 ((Mfld2Op.{u} s).1.δ 0 t) :=
    IsCoCartesianEdge.of_triangle (isCoCartesianFibration s).1 t
      (ht₂.symm ▸ isCoCartesianEdge_edge_pushHom X α Y inc hY) (ht₁.symm ▸ he)
  rw [ht₀] at hy₀
  have : SSet.Quasicategory (Mfld2Op.{u} s).1 := quasicategory s
  have hy₁ : IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ (edge (y PUnit.unit))) := by
    refine isCoCartesianEdge_of_isEquivalenceEdge hin (SSet.isEquivalenceEdge_mk'_app
      (hy₀.isEquivalenceEdge (isCoCartesianFibration s).1 (v := NFin.pt Z.1) ?_) _)
    refine (proj_app_edge _).trans (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (hyβ PUnit.unit).trans rfl
  have hpush := isCoCartesianEdge_of_isEquivalenceEdge_val hq hg (edge (Fam.pushHom X α Y inc hY))
    fun c k => isEquivalenceEdge_val_pushHom Φ hq hcol hdisks X α Y inc hY k
  let F := g ≫ elementsToTotal q
  have h := IsCoCartesianEdge.comp_triangle hin (F.app _ t)
    ((congrArg (IsCoCartesianEdge q) ((SSet.δ_naturality_apply F 2 t).symm.trans
      (congrArg (F.app _) ht₂))).mpr hpush)
    ((congrArg (IsCoCartesianEdge q) ((SSet.δ_naturality_apply F 0 t).symm.trans
      (congrArg (F.app _) ht₀))).mpr hy₁)
  exact (congrArg (IsCoCartesianEdge q) ((SSet.δ_naturality_apply F 1 t).symm.trans
    (congrArg (F.app _) ht₁))).mp h

end FactorizationHomology.Mfld2Op
