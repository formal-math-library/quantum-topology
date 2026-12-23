import Canon.Lemmas.DerivedGeometry.AffineDescent.TupleCopowers
import Canon.Lemmas.DerivedGeometry.SmoothDescent.TupleSection

/-!
# Sections of tuples along an affine slice

Let `b` be an object of a quasicategory `L` whose slice is affine over `L`.  A cosimplicial family
of tuples of arrows out of `b` gives a diagram `D` in `L` and an arrow from `b` to its value at
`⦋0⦌`.  For a left fibration `p : T ⟶ L` with a strongly initial vertex `ζ` and a lift of `D` to
`T`, the tuples over the lift are strongly initial if and only if the value of `D` at `⦋0⦌` is the
coproduct of `b` and the image of `ζ` and the one at `⦋n + 1⦌` that of `b` and the one at `⦋n⦌`.
When the base change of `T` to the slice has a strongly initial vertex such a family exists.

## Main definitions and results

* `DerivedGeometry.AffineDescent.tupleBase`: the arrow from `b`.
* `DerivedGeometry.AffineDescent.exists_section_of_lift`: the tuples over a lift.
* `DerivedGeometry.AffineDescent.exists_copowerSection`: the family.
* `DerivedGeometry.AffineDescent.isStronglyInitial_tuples`: the criterion.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open InfinityCat.MappingFamily (family toBase toFamily)

noncomputable section

namespace DerivedGeometry.AffineDescent

variable {T L : SSet.{u}} (p : T ⟶ L) (b : L _⦋0⦌)

/-- The tuples of arrows out of `b`, over the simplices. -/
abbrev sliceTuples : (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  fibreTuples (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) AsSmall.down

/-- Their images in `L`. -/
abbrev sliceTuplesDesc : relativeContravariantNerve (sliceTuples b) ⟶ L :=
  relativeContravariantNerve.desc
    (fibreTuplesImage (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) AsSmall.down)

/-- The images of the tuples of the base change. -/
abbrev coverTuplesDesc :
    relativeContravariantNerve (fibreTuples (coverMap p b) AsSmall.down) ⟶ T :=
  relativeContravariantNerve.desc (fibreTuplesImage (coverMap p b) AsSmall.down)

/-- Tuples of the base change give tuples of arrows out of `b`. -/
def toSliceTuples :
    fibreTuples (coverMap p b) (AsSmall.down : AsSmall.{u} SimplexCategory ⥤ SimplexCategory) ⟶
      sliceTuples b where
  app _ :=
    { app := fun n => ↾fun t => ⟨(p.app n t.1.1,
          fun a => (pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p).app n (t.1.2 a)),
          fun a => (congrArg (fun φ : cover p b ⟶ L => φ.app n (t.1.2 a)) pullback.condition).trans
            (congrArg (p.app n) (t.2 a))⟩
      naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (Prod.ext
        (NatTrans.naturality_apply p φ t.1.1)
        (funext fun a => NatTrans.naturality_apply
          (pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p) φ (t.1.2 a))) }
  naturality _ _ _ := rfl

/-- The map of their nerves. -/
abbrev toSliceNerve : relativeContravariantNerve (fibreTuples (coverMap p b) AsSmall.down) ⟶
    relativeContravariantNerve (sliceTuples b) :=
  relativeContravariantNerve.map (𝟭 _) (toSliceTuples p b)

/-- It is over `p`. -/
theorem toSliceNerve_desc :
    toSliceNerve p b ≫ sliceTuplesDesc b = coverTuplesDesc p b ≫ p := by
  ext n s
  rfl

variable {p b}

/-- A tuple of the base change is known from its image and its tuple of arrows out of `b`. -/
theorem toSliceTuples_injective (i : (AsSmall.{u} SimplexCategory)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (x y : ((fibreTuples (coverMap p b) AsSmall.down).obj i).obj n)
    (h : ((toSliceTuples p b).app i).app n x = ((toSliceTuples p b).app i).app n y)
    (hb : x.1.1 = y.1.1) : x = y := by
  refine Subtype.ext (Prod.ext hb (funext fun a => ?_))
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with
  | _ n =>
    exact pullback_app_ext (congrFun (congrArg (fun t => t.1.2) h) a)
      ((x.2 a).trans (hb.trans (y.2 a).symm))

/-- A tuple of arrows out of `b` over the image of a simplex is one of the base change over it. -/
theorem exists_toSliceTuples_eq (i : (AsSmall.{u} SimplexCategory)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (x : ((sliceTuples b).obj i).obj n) (z : T.obj n) (h : x.1.1 = p.app n z) :
    ∃ y, ((toSliceTuples p b).app i).app n y = x ∧ y.1.1 = z := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with
  | _ n =>
    choose m hm₁ hm₂ using fun a => exists_pullback_app
      (r₁ := altSlice.forget (SSet.const b : Δ[0] ⟶ L)) (r₂ := p) (x.1.2 a) z ((x.2 a).trans h)
    exact ⟨⟨(z, m), hm₂⟩, Subtype.ext (Prod.ext h.symm (funext hm₁)), rfl⟩

/-- **A lift of the diagram of a family of tuples gives tuples of the base change.** -/
theorem exists_section_of_lift
    {ψ : nerve (AsSmall.{u} SimplexCategory) ⟶ relativeContravariantNerve (sliceTuples b)}
    (hψ : ψ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    {d : nerve (AsSmall.{u} SimplexCategory) ⟶ T} (hd : d ≫ p = ψ ≫ sliceTuplesDesc b) :
    ∃ φ : nerve (AsSmall.{u} SimplexCategory) ⟶
        relativeContravariantNerve (fibreTuples (coverMap p b) AsSmall.down),
      φ ≫ relativeContravariantNerve.proj _ = 𝟙 _ ∧ φ ≫ coverTuplesDesc p b = d ∧
        φ ≫ toSliceNerve p b = ψ := by
  obtain ⟨w, hw, h₁, h₂⟩ := relativeContravariantNerve.exists_isIso_family
    (P := sliceTuples b) (P' := fibreTuples (coverMap p b) AsSmall.down) p
    (ε := fibreTuplesImage (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) AsSmall.down)
    (ε' := fibreTuplesImage (coverMap p b) AsSmall.down) (toSliceTuples p b) (fun i => rfl)
    (fun i n x y => toSliceTuples_injective i n x y)
    (fun i n x z => exists_toSliceTuples_eq i n x z)
  let s : nerve (AsSmall.{u} SimplexCategory) ⟶
      (family (sliceTuplesDesc b) p : SSet.{u}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift ψ d) (by
      rintro n _ ⟨z, rfl⟩
      have h : (sliceTuplesDesc b).app n (ψ.app n z) = p.app n (d.app n z) :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hd n) z).symm
      exact h)
  have hm : (s ≫ inv w) ≫ toSliceNerve p b = ψ := by
    rw [Category.assoc]
    refine (congrArg (fun t => s ≫ inv w ≫ t) h₁.symm).trans ?_
    rw [IsIso.inv_hom_id_assoc]
    rfl
  refine ⟨s ≫ inv w, ?_, ?_, hm⟩
  · refine Eq.trans ?_ ((congrArg (· ≫ _) hm).trans hψ)
    rfl
  · rw [Category.assoc]
    refine (congrArg (fun t => s ≫ inv w ≫ t) h₂.symm).trans ?_
    rw [IsIso.inv_hom_id_assoc]
    rfl

/-- The first member of a vertex of the nerve of tuples over `⦋0⦌`. -/
def tupleVertex (ψ : nerve (AsSmall.{u} SimplexCategory) ⟶
      relativeContravariantNerve (sliceTuples b)) :
    (altSlice (SSet.const b : Δ[0] ⟶ L)) _⦋0⦌ :=
  ((show ContravariantNerveSimplex (sliceTuples b) ⦋0⦌ from
    ψ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))).family ⦋0⦌ (𝟙 _)).1.2 0

theorem forget_tupleVertex (ψ : nerve (AsSmall.{u} SimplexCategory) ⟶
      relativeContravariantNerve (sliceTuples b)) :
    (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _ (tupleVertex ψ) =
      (ψ ≫ sliceTuplesDesc b).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)) :=
  ((show ContravariantNerveSimplex (sliceTuples b) ⦋0⦌ from
    ψ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))).family ⦋0⦌ (𝟙 _)).2 0

variable [Quasicategory L]

/-- The arrow from `b` to the value at `⦋0⦌` of the diagram of a family of tuples. -/
def tupleBase (ψ : nerve (AsSmall.{u} SimplexCategory) ⟶
      relativeContravariantNerve (sliceTuples b)) :
    hoObj b ⟶ (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋0⦌) :=
  eqToHom (congrArg hoObj (SSet.yonedaEquiv_const b).symm) ≫
    imageClass (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) (edgeClass
      ((HomInitial.isStronglyInitial_identity b).nonempty_edge (tupleVertex ψ)).some) ≫
    eqToHom (congrArg hoObj (forget_tupleVertex ψ))

/-- It is the image of any arrow from the identity to the first member. -/
theorem tupleBase_eq {ψ : nerve (AsSmall.{u} SimplexCategory) ⟶
      relativeContravariantNerve (sliceTuples b)} {v : (altSlice (SSet.const b : Δ[0] ⟶ L)) _⦋0⦌}
    (hv : tupleVertex ψ = v)
    (j : hoObj (altSlice.coconeVertexOf (SSet.const b) b (comp_const _ _) (comp_const _ _) :
        (altSlice (SSet.const b : (Δ[0] : SSet.{u}) ⟶ L)) _⦋0⦌) ⟶ hoObj v)
    (e : (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _ v =
      (ψ ≫ sliceTuplesDesc b).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))) :
    tupleBase ψ = eqToHom (congrArg hoObj (SSet.yonedaEquiv_const b).symm) ≫
      imageClass (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) j ≫
        eqToHom (congrArg hoObj e) := by
  subst hv
  rw [(HomInitial.isStronglyInitial_identity b).hom_eq j (edgeClass
    ((HomInitial.isStronglyInitial_identity b).nonempty_edge (tupleVertex ψ)).some)]
  rfl

section Legs

variable {φ : nerve (AsSmall.{u} SimplexCategory) ⟶
    relativeContravariantNerve (fibreTuples (coverMap p b) AsSmall.down)}
  {x : ∀ i : AsSmall.{u} SimplexCategory,
    (fibrePowerObj (coverMap p b) (AsSmall.down.obj i)) _⦋0⦌}

omit [Quasicategory L] in
/-- The vertices of the diagram of a section are the images of its values. -/
theorem app_coverTuplesDesc (hx : ∀ i, φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion _ i).app _ (x i)) (i : AsSmall.{u} SimplexCategory) :
    (φ ≫ coverTuplesDesc p b).app (op ⦋0⦌) (nerveEquiv.symm i) = (x i).1.1 :=
  (congrArg ((coverTuplesDesc p b).app _) (hx i)).trans
    (congrArg (fun z => z.1.1)
      (Functor.map_id_apply (fibrePowerObj (coverMap p b) (AsSmall.down.obj i)) _ (x i)))

/-- **The legs of a longer tuple** have as images the arrow from `b` and the first coface. -/
theorem exists_legs (hp : leftFibrations p)
    (hφ : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    (hx : ∀ i, φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion _ i).app _ (x i))
    {ψ : nerve (AsSmall.{u} SimplexCategory) ⟶ relativeContravariantNerve (sliceTuples b)}
    (hψ : φ ≫ toSliceNerve p b = ψ) (n : ℕ) :
    ∃ (k₁ : hoObj (altSlice.coconeVertexOf (SSet.const b) b (comp_const _ _) (comp_const _ _) :
          (altSlice (SSet.const b : (Δ[0] : SSet.{u}) ⟶ L)) _⦋0⦌) ⟶
        hoObj ((head p b ⦋n + 1⦌).app _ (x (AsSmall.up.obj ⦋n + 1⦌))))
      (k₂ : hoObj (x (AsSmall.up.obj ⦋n⦌)) ⟶
        hoObj ((tail p b n).app _ (x (AsSmall.up.obj ⦋n + 1⦌))))
      (H : (fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p).app _
          ((tail p b n).app _ (x (AsSmall.up.obj ⦋n + 1⦌))) =
        (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _
          ((head p b ⦋n + 1⦌).app _ (x (AsSmall.up.obj ⦋n + 1⦌)))),
      ∀ z, (Function.Bijective
          fun t : hoObj ((altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _
              ((head p b ⦋n + 1⦌).app _ (x (AsSmall.up.obj ⦋n + 1⦌)))) ⟶ z =>
            (imageClass (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) k₁ ≫ t,
              (imageClass (fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p) k₂ ≫
                eqToHom (congrArg hoObj H)) ≫ t)) ↔
        Function.Bijective fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj
            (AsSmall.up.obj ⦋n + 1⦌) ⟶ z =>
          ((diagramHo (ψ ≫ sliceTuplesDesc b)).map
              (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
            tupleBase ψ ≫ (diagramHo (ψ ≫ sliceTuplesDesc b)).map
              (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t) := by
  let π := altSlice.forget (SSet.const b : Δ[0] ⟶ L)
  let D := ψ ≫ sliceTuplesDesc b
  have hD : D = (φ ≫ coverTuplesDesc p b) ≫ p := by
    simp only [D]
    rw [← hψ, Category.assoc, toSliceNerve_desc, Category.assoc]
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  have := hπ.innerFibration
  have : Quasicategory (altSlice (SSet.const b : Δ[0] ⟶ L)) := quasicategory_of_innerFibration π
  have := hp.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration p
  let i₀ : AsSmall.{u} SimplexCategory := AsSmall.up.obj ⦋0⦌
  let i : AsSmall.{u} SimplexCategory := AsSmall.up.obj ⦋n⦌
  let j : AsSmall.{u} SimplexCategory := AsSmall.up.obj ⦋n + 1⦌
  let θ₀ : i₀ ⟶ j := AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
  let θ : i ⟶ j := AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))
  have hv : ∀ i, D.app (op ⦋0⦌) (nerveEquiv.symm i) = p.app _ (x i).1.1 := fun i =>
    (congrArg (fun F : nerve (AsSmall.{u} SimplexCategory) ⟶ L => F.app (op ⦋0⦌) (nerveEquiv.symm i))
      hD).trans (congrArg (p.app _) (app_coverTuplesDesc hx i))
  have he : ∀ {i j : AsSmall.{u} SimplexCategory} (θ : i ⟶ j),
      ∃ w : SSet.Edge (x i) (((fibreTuples (coverMap p b) AsSmall.down).map θ.op).app _ (x j)),
        (fibrePowerObj.image (coverMap p b) (AsSmall.down.obj i) ≫ p).app _ w.edge =
          D.app (op ⦋1⦌) (nerve.edgeMk θ).edge := fun {i j} θ => by
    obtain ⟨w, hw⟩ := relativeContravariantNerve.exists_edge_of_section hφ x hx
      (fibreTuplesImage (coverMap p b) AsSmall.down) θ
    exact ⟨w, (congrArg (p.app _) hw).trans (congrArg
      (fun F : nerve (AsSmall.{u} SimplexCategory) ⟶ L => F.app (op ⦋1⦌) (nerve.edgeMk θ).edge) hD).symm⟩
  obtain ⟨w₀, hw₀⟩ := he θ₀
  obtain ⟨w, hw⟩ := he θ
  have hhead : ∀ (m : SimplexCategory) (t : (fibrePowerObj (coverMap p b) m) _⦋0⦌),
      π.app _ ((head p b m).app _ t) = p.app _ t.1.1 := fun m t =>
    (congrArg (fun φ : cover p b ⟶ L => φ.app _ (t.1.2 0)) pullback.condition).trans
      (congrArg (p.app _) (t.2 0))
  let w₁ : SSet.Edge ((head p b ⦋0⦌).app _ (x i₀)) ((head p b ⦋n + 1⦌).app _ (x j)) :=
    (w₀.map (head p b ⦋0⦌)).ofEq rfl rfl
  let w₂ : SSet.Edge (x i) ((tail p b n).app _ (x j)) := w.ofEq rfl rfl
  let r := fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p
  have hr : leftFibrations r := leftFibrations_image_comp hp n
  have := hr.innerFibration
  have : Quasicategory (fibrePowerObj (coverMap p b) ⦋n⦌) := quasicategory_of_innerFibration r
  have ha₀ : π.app _ ((head p b ⦋0⦌).app _ (x i₀)) = D.app (op ⦋0⦌) (nerveEquiv.symm i₀) :=
    (hhead _ _).trans (hv i₀).symm
  have hc : π.app _ ((head p b ⦋n + 1⦌).app _ (x j)) = D.app (op ⦋0⦌) (nerveEquiv.symm j) :=
    (hhead _ _).trans (hv j).symm
  have H : r.app _ ((tail p b n).app _ (x j)) =
      π.app _ ((head p b ⦋n + 1⦌).app _ (x j)) := (hhead ⦋n + 1⦌ (x j)).symm
  have he₁ : π.app _ w₁.edge = D.app (op ⦋1⦌) (nerve.edgeMk θ₀).edge := by
    refine Eq.trans ?_ hw₀
    exact (congrArg (fun φ : cover p b ⟶ L => φ.app _ (w₀.edge.1.2 0)) pullback.condition).trans
      (congrArg (p.app _) (w₀.edge.2 0))
  have hvert : tupleVertex ψ = (head p b ⦋0⦌).app _ (x i₀) := by
    refine (congrArg tupleVertex hψ.symm).trans ?_
    refine (congrArg (fun s : ContravariantNerveSimplex (fibreTuples (coverMap p b) AsSmall.down)
        ⦋0⦌ => (pullback.fst π p).app _ ((s.family ⦋0⦌ (𝟙 _)).1.2 0)) (hx i₀)).trans ?_
    exact congrArg (fun t => (pullback.fst π p).app _ (t.1.2 0))
      (Functor.map_id_apply (fibrePowerObj (coverMap p b) ⦋0⦌) _ (x i₀))
  obtain ⟨j₁⟩ := (HomInitial.isStronglyInitial_identity b).nonempty_edge
    ((head p b ⦋0⦌).app _ (x i₀))
  refine ⟨edgeClass j₁ ≫ edgeClass w₁, edgeClass w₂, H, fun z =>
    (bijective_comp_iff_of_eqToHom
      (v₁ := tupleBase ψ ≫ (diagramHo D).map θ₀) (v₂ := (diagramHo D).map θ)
      (congrArg hoObj hc) (congrArg hoObj (SSet.yonedaEquiv_const b)) (congrArg hoObj
        (hv i).symm) ?_ ?_).trans (Iff.of_eq (congrArg Function.Bijective (funext fun t =>
          Prod.ext rfl (Category.assoc _ _ _))))⟩
  · refine (congrArg (· ≫ _) (imageClass_comp π (edgeClass j₁) (edgeClass w₁))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (imageClass_edgeClass_eq_diagramHo (G := D) π θ₀ w₁ he₁ ha₀ hc)).trans ?_)
    rw [tupleBase_eq hvert (edgeClass j₁) ha₀]
    exact (eqToHom_comp_symm_comp (congrArg hoObj (SSet.yonedaEquiv_const b)) _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans ?_)
    exact imageClass_edgeClass_eq_diagramHo (G := D) r θ w₂ hw (hv i).symm (H.trans hc)

end Legs

/-- Every simplex is that of a number. -/
theorem forall_simplex {P : AsSmall.{u} SimplexCategory → Prop}
    (h : ∀ n : ℕ, P (AsSmall.up.obj ⦋n⦌)) (i : AsSmall.{u} SimplexCategory) : P i := by
  obtain ⟨Δ⟩ := i
  induction Δ using SimplexCategory.rec with
  | _ n => exact h n

variable (hb : IsAffineMorphism (altSlice.forget (SSet.const b : Δ[0] ⟶ L)))
include hb

/-- Longer tuples have initial ones. -/
theorem exists_isStronglyInitial_succ (hp : leftFibrations p) {n : ℕ}
    {y : (fibrePowerObj (coverMap p b) ⦋n⦌) _⦋0⦌} (hy : IsStronglyInitial y) :
    ∃ y' : (fibrePowerObj (coverMap p b) ⦋n + 1⦌) _⦋0⦌, IsStronglyInitial y' := by
  have := hp.innerFibration
  obtain ⟨v, hv⟩ := hb.exists_isStronglyInitial_pullback (leftFibrations_image_comp hp n) hy
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (isPullback_head p b n).flip.isoPullback.inv v).2
    hv⟩

/-- **The family of initial tuples along an affine slice.** -/
theorem exists_copowerSection (hp : leftFibrations p) {u₀ : (cover p b) _⦋0⦌}
    (hu₀ : IsStronglyInitial u₀) :
    ∃ (d : nerve (AsSmall.{u} SimplexCategory) ⟶ T)
      (ψ : nerve (AsSmall.{u} SimplexCategory) ⟶ relativeContravariantNerve (sliceTuples b)),
      ψ ≫ relativeContravariantNerve.proj _ = 𝟙 _ ∧ d ≫ p = ψ ≫ sliceTuplesDesc b ∧
      d.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)) = (coverMap p b).app _ u₀ ∧
      tupleVertex ψ = (pullback.fst _ p).app _ u₀ ∧
      ∀ n z, Function.Bijective
        fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ z =>
          ((diagramHo (ψ ≫ sliceTuplesDesc b)).map
              (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
            tupleBase ψ ≫ (diagramHo (ψ ≫ sliceTuplesDesc b)).map
              (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t) := by
  have := hp.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration p
  have hπ : leftFibrations (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) :=
    altSlice.leftFibrations_forget _
  have := hπ.innerFibration
  have : Quasicategory (altSlice (SSet.const b : Δ[0] ⟶ L)) :=
    quasicategory_of_innerFibration (altSlice.forget (SSet.const b : Δ[0] ⟶ L))
  have hex : ∀ n, ∃ x : (fibrePowerObj (coverMap p b) ⦋n⦌) _⦋0⦌,
      IsStronglyInitial x ∧ (n = 0 → x.1.1 = (coverMap p b).app _ u₀ ∧ ∀ a, x.1.2 a = u₀) := by
    intro n
    induction n with
    | zero => exact ⟨single.app _ u₀, (isStronglyInitial_app_iff_of_isIso single u₀).2 hu₀,
        fun _ => ⟨rfl, fun _ => rfl⟩⟩
    | succ n ih =>
      obtain ⟨x, hx, -⟩ := ih
      obtain ⟨y, hy⟩ := exists_isStronglyInitial_succ hb hp hx
      exact ⟨y, hy, fun h => absurd h (Nat.succ_ne_zero n)⟩
  choose x hx hx₀ using hex
  obtain ⟨φ, hφ, hφx, -, -⟩ := relativeContravariantNerve.exists_section_descends
    (P := fibreTuples (coverMap p b) AsSmall.down) (isCoCartesianFibration_id T)
    (coverTuplesDesc p b) (fun i => x (AsSmall.down.obj i).len) fun i => hx _
  refine ⟨φ ≫ coverTuplesDesc p b, φ ≫ toSliceNerve p b, ?_, ?_, ?_, ?_, fun n z => ?_⟩
  · refine Eq.trans ?_ hφ
    rfl
  · rw [Category.assoc, Category.assoc, toSliceNerve_desc]
  · exact (app_coverTuplesDesc hφx _).trans (hx₀ 0 rfl).1
  · refine (congrArg (fun s : ContravariantNerveSimplex (fibreTuples (coverMap p b) AsSmall.down)
        ⦋0⦌ => (pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p).app _
          ((s.family ⦋0⦌ (𝟙 _)).1.2 0)) (hφx (AsSmall.up.obj ⦋0⦌))).trans ?_
    exact (congrArg (fun t => (pullback.fst _ p).app _ (t.1.2 0))
      (Functor.map_id_apply (fibrePowerObj (coverMap p b) ⦋0⦌) _ (x 0))).trans
        (congrArg ((pullback.fst _ p).app _) ((hx₀ 0 rfl).2 0))
  · obtain ⟨k₁, k₂, H, hiff⟩ := exists_legs hp hφ hφx rfl n
    have hr := leftFibrations_image_comp (b := b) hp n
    have := hr.innerFibration
    have : Quasicategory (fibrePowerObj (coverMap p b) ⦋n⦌) :=
      quasicategory_of_innerFibration (fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p)
    refine (hiff z).1 ?_
    obtain ⟨z, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective z
    refine ⟨fun t t' htt => ?_, fun y => ?_⟩
    · simp only [Prod.mk.injEq] at htt
      exact (existsUnique_of_isPullback (isPullback_head p b n) hπ hr
        (HomInitial.isStronglyInitial_identity b) (hx n) (hx (n + 1)) k₁ k₂ H z _ _).unique
        ⟨htt.1, htt.2⟩ ⟨rfl, rfl⟩
    · obtain ⟨t, ht, -⟩ := existsUnique_of_isPullback (isPullback_head p b n) hπ hr
        (HomInitial.isStronglyInitial_identity b) (hx n) (hx (n + 1)) k₁ k₂ H z y.1 y.2
      exact ⟨t, Prod.ext ht.1 ht.2⟩

/-- **Tuples over a lift of copowers are initial.** -/
theorem isStronglyInitial_tuples (hp : leftFibrations p) {ζ : T _⦋0⦌} (hζ : IsStronglyInitial ζ)
    {φ : nerve (AsSmall.{u} SimplexCategory) ⟶
      relativeContravariantNerve (fibreTuples (coverMap p b) AsSmall.down)}
    (hφ : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _)
    {x : ∀ i : AsSmall.{u} SimplexCategory,
      (fibrePowerObj (coverMap p b) (AsSmall.down.obj i)) _⦋0⦌}
    (hx : ∀ i, φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion _ i).app _ (x i))
    {ψ : nerve (AsSmall.{u} SimplexCategory) ⟶ relativeContravariantNerve (sliceTuples b)}
    (hψ : φ ≫ toSliceNerve p b = ψ)
    (κ : hoObj ζ ⟶ hoObj ((φ ≫ coverTuplesDesc p b).app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))))
    (e : p.app _ ((φ ≫ coverTuplesDesc p b).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌))) =
      (ψ ≫ sliceTuplesDesc b).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))
    (hbase : ∀ z, Function.Bijective
      fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋0⦌) ⟶ z =>
        ((imageClass p κ ≫ eqToHom (congrArg hoObj e)) ≫ t, tupleBase ψ ≫ t))
    (hcop : ∀ n z, Function.Bijective
      fun t : (diagramHo (ψ ≫ sliceTuplesDesc b)).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ z =>
        ((diagramHo (ψ ≫ sliceTuplesDesc b)).map
            (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          tupleBase ψ ≫ (diagramHo (ψ ≫ sliceTuplesDesc b)).map
            (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t))
    (i : AsSmall.{u} SimplexCategory) : IsStronglyInitial (x i) := by
  have := hp.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration p
  have hπ : leftFibrations (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) :=
    altSlice.leftFibrations_forget _
  have := hπ.innerFibration
  have : Quasicategory (altSlice (SSet.const b : Δ[0] ⟶ L)) :=
    quasicategory_of_innerFibration (altSlice.forget (SSet.const b : Δ[0] ⟶ L))
  refine forall_simplex (P := fun i => IsStronglyInitial (x i)) (fun n => ?_) i
  induction n with
  | zero =>
    let t := x (AsSmall.up.obj ⦋0⦌)
    let y : (cover p b) _⦋0⦌ := t.1.2 0
    have hy : single.app _ y = t := Subtype.ext (Prod.ext (t.2 0) (funext fun a =>
      congrArg t.1.2 (Subsingleton.elim (α := Fin 1) _ _)))
    have hd : (φ ≫ coverTuplesDesc p b).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)) =
        (coverMap p b).app _ y := (app_coverTuplesDesc hx _).trans (t.2 0).symm
    have hvert : tupleVertex ψ = (pullback.fst _ p).app _ y := by
      refine (congrArg tupleVertex hψ.symm).trans ?_
      refine (congrArg (fun s : ContravariantNerveSimplex (fibreTuples (coverMap p b) AsSmall.down)
          ⦋0⦌ => (pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p).app _
            ((s.family ⦋0⦌ (𝟙 _)).1.2 0)) (hx (AsSmall.up.obj ⦋0⦌))).trans ?_
      exact congrArg (fun t => (pullback.fst _ p).app _ (t.1.2 0))
        (Functor.map_id_apply (fibrePowerObj (coverMap p b) ⦋0⦌) _ t)
    obtain ⟨j₁⟩ := (HomInitial.isStronglyInitial_identity b).nonempty_edge
      ((pullback.fst _ p).app _ y)
    have H : p.app _ ((coverMap p b).app _ y) =
        (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _ ((pullback.fst _ p).app _ y) :=
      snd_app_pullback y
    obtain ⟨v, hv⟩ := hb.exists_isStronglyInitial_pullback hp hζ
    have hP : ∃ w : (cover p b) _⦋0⦌, IsStronglyInitial w :=
      ⟨_, (isStronglyInitial_app_iff_of_isIso
        (pullbackSymmetry p (altSlice.forget (SSet.const b : Δ[0] ⟶ L))).hom v).2 hv⟩
    rw [show x (AsSmall.up.obj ⦋0⦌) = single.app _ y from hy.symm]
    refine (isStronglyInitial_app_iff_of_isIso single y).2 ?_
    refine isStronglyInitial_of_isPullback_of_bijective (IsPullback.of_hasPullback _ p) hπ hp
      (HomInitial.isStronglyInitial_identity b) hζ hP (edgeClass j₁)
      (κ ≫ eqToHom (congrArg hoObj hd)) H fun z => ?_
    refine (bijective_comp_iff_of_eqToHom (v₁ := tupleBase ψ)
      (v₂ := imageClass p κ ≫ eqToHom (congrArg hoObj e))
      (congrArg hoObj ((H.symm.trans (congrArg (p.app _) hd.symm)).trans e))
      (congrArg hoObj (SSet.yonedaEquiv_const b)) rfl ?_ ?_).2 (hbase z)
    · rw [tupleBase_eq hvert (edgeClass j₁) ((H.symm.trans (congrArg (p.app _) hd.symm)).trans e)]
      exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
    · have key : ∀ {c c' : T _⦋0⦌} (κ : hoObj ζ ⟶ hoObj c) (h : c = c') {z z' : L _⦋0⦌}
          (H : p.app _ c' = z) (H' : z = z'),
          (imageClass p (κ ≫ eqToHom (congrArg hoObj h)) ≫ eqToHom (congrArg hoObj H)) ≫
            eqToHom (congrArg hoObj H') =
          imageClass p κ ≫ eqToHom (congrArg hoObj
            (((congrArg (p.app _) h).trans H).trans H')) := by
        intro c c' κ h z z' H H'
        subst h H H'
        simp only [eqToHom_refl, Category.comp_id]
      exact (key κ hd H ((H.symm.trans (congrArg (p.app _) hd.symm)).trans e)).trans
        (Category.id_comp _).symm
  | succ n ih =>
    obtain ⟨k₁, k₂, H, hiff⟩ := exists_legs hp hφ hx hψ n
    have hr := leftFibrations_image_comp (b := b) hp n
    have := hr.innerFibration
    have : Quasicategory (fibrePowerObj (coverMap p b) ⦋n⦌) :=
      quasicategory_of_innerFibration (fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p)
    exact isStronglyInitial_of_isPullback_of_bijective (isPullback_head p b n) hπ hr
      (HomInitial.isStronglyInitial_identity b) ih (exists_isStronglyInitial_succ hb hp ih)
      k₁ k₂ H fun z => (hiff z).2 (hcop n z)

end DerivedGeometry.AffineDescent

end
