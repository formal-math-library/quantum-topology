/-
The prescriptions at the edges without marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardReadings
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Algebra
import Canon.Bridge.Proofs.FactorizationHomology.Existence.UnmarkedReadings
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.MarkedFusing
import Canon.Bridge.Proofs.FactorizationHomology.Families.StrictifyReplace
import Canon.Bridge.Proofs.FactorizationHomology.Nerve.GaugeAlong
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAlgebraProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBeside
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPrescriptions
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells

/-!
# Prescriptions without marks

The data of a braided square-zero extension on unions of planes without marks agree with those of
its first summand on families of planes.  The standard readings of these give prescriptions at the
edges of families of unions of planes without marks; with any larger consistent set the gauged map
of the extension restricts to the disks as the algebra of the summand, and the prescription at the
multiplication of two planes is the tensor product.

* `PiecesPseudo.isFusing_unmarkedDisks`: the data without marks are fusing.
* `exists_unmarkedPrescription`: the prescriptions.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
  InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

section General

variable {k : Type w} [CommRing k]

/-! ### Replacements as parallel morphisms with an isomorphism -/

/-- Two parallel morphisms with an isomorphism from the second to the first. -/
abbrev CellDatum (k : Type w) [CommRing k] : Type (w + 2) :=
  Σ X Y : PrOp.Fam.{w} k, Σ u v : X ⟶ Y, v ⟶ u

/-- Parallel morphisms with an isomorphism. -/
abbrev cellDatum {X Y : PrOp.Fam.{w} k} {u v : X ⟶ Y} (a : v ⟶ u) : CellDatum k :=
  ⟨X, Y, u, v, a⟩

/-- An identification with a morphism between powers, read between the families. -/
def readPower {A : Pr.{w, w, w + 1} k} {m n : ℕ} {c : Fin m → Pr.{w, w, w + 1} k}
    {d : Fin n → Pr.{w, w, w + 1} k} (hc : c = fun _ => A) (hd : d = fun _ => A)
    {v : planesPower A m ⟶ planesPower A n} {R : PrOp.Fam.of c ⟶ PrOp.Fam.of d}
    (a : v ⟶ castPower hc hd R) :
    (CellMap.readHom (congrArg PrOp.Fam.of hc.symm) (congrArg PrOp.Fam.of hd.symm)).obj v ⟶ R :=
  match c, d, hc, hd, R, a with
  | _, _, rfl, rfl, _, a => a

theorem cellDatum_readPower {A : Pr.{w, w, w + 1} k} {m n : ℕ} {c : Fin m → Pr.{w, w, w + 1} k}
    {d : Fin n → Pr.{w, w, w + 1} k} (hc : c = fun _ => A) (hd : d = fun _ => A)
    {u v : planesPower A m ⟶ planesPower A n} {R : PrOp.Fam.of c ⟶ PrOp.Fam.of d} (s : u ⟶ v)
    (a : v ⟶ castPower hc hd R) (hX : PrOp.Fam.of c = planesPower A m)
    (hY : PrOp.Fam.of d = planesPower A n)
    (hR : castPower hc hd R = (CellMap.readHom hX hY).obj R) :
    cellDatum (Groupoid.inv ((CellMap.readHom (congrArg PrOp.Fam.of hc.symm)
        (congrArg PrOp.Fam.of hd.symm)).map s ≫ readPower hc hd a)) =
      cellDatum (Groupoid.inv (s ≫ a ≫ eqToHom hR)) := by
  subst hc hd
  exact congrArg (fun t => cellDatum (Groupoid.inv (s ≫ t))) (Category.comp_id a).symm

namespace CellMap

variable {K L : SSet.{w + 2}} {D : CellMap k L}

theorem replacement_ext {a b : L _⦋0⦌} {e : SSet.Edge a b} {r r' : D.Replacement e}
    (h : cellDatum r.2 = cellDatum r'.2) : r = r' := by
  obtain ⟨v, θ⟩ := r
  obtain ⟨v', θ'⟩ := r'
  simp only [cellDatum, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

theorem prescription_ext {p q : D.Prescription} (he : p.2.2.1.edge = q.2.2.1.edge)
    (h : cellDatum p.2.2.2.2 = cellDatum q.2.2.2.2) : p = q := by
  obtain ⟨a, b, e, r⟩ := p
  obtain ⟨a', b', e', r'⟩ := q
  cases sigma_edge_ext he
  obtain rfl := replacement_ext (e := e) h
  rfl

theorem cellDatum_castRead {A B A' B' X Y : PrOp.Fam.{w} k} {u : A ⟶ B} {v : A' ⟶ B'}
    {u₀ v₀ : X ⟶ Y} (hA : A' = A) (hB : B' = B) (hu : (⟨A, B, u⟩ : Arr k) = ⟨X, Y, u₀⟩)
    (hv : (⟨A', B', v⟩ : Arr k) = ⟨X, Y, v₀⟩) (a : v₀ ⟶ u₀) :
    cellDatum (castRead hA hB hu hv a) = cellDatum a := by
  cases hu
  cases hv
  rfl

theorem cellDatum_replacementOfArr {a b : L _⦋0⦌} {e : SSet.Edge a b}
    {X Y X' Y' : PrOp.Fam.{w} k} {u : X ⟶ Y}
    (h : (⟨D.obj a, D.obj b, D.map e⟩ : Arr k) = ⟨X, Y, u⟩) (hX : X = X') (hY : Y = Y')
    (R : X' ⟶ Y') (θ : R ⟶ (readHom hX hY).obj u) :
    cellDatum (replacementOfArr h hX hY R θ).2 = cellDatum θ := by
  cases h
  subst hX hY
  rfl

/-- Replacements of restricted data are prescriptions at the images of the edges, and every larger
consistent set gives the replaced data on the source. -/
theorem exists_along {D' : CellMap k K} (f : K ⟶ L) (h : D.comap f = D')
    (hf : Function.Injective (f.app (op ⦋1⦌)))
    (r : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), D'.Replacement e)
    (hr : ∀ a : K _⦋0⦌, (r (SSet.Edge.id a)).IsTrivial) :
    ∃ Std : Set D.Prescription, D.IsConsistent Std ∧
      (∀ p ∈ Std, ∃ a b : K _⦋0⦌, p.1 = f.app _ a ∧ p.2.1 = f.app _ b) ∧
      (∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), ∃ p ∈ Std,
        p.2.2.1.edge = f.app _ e.edge ∧ cellDatum p.2.2.2.2 = cellDatum (r e).2) ∧
      ∀ (Std' : Set D.Prescription) (h' : D.IsConsistent Std'), Std ⊆ Std' →
        f ≫ (D.gauged h').toHom = (D'.replace (fun e => (r e).1) (fun e => (r e).2)
          (fun a => (hr a).choose.trans (D'.map_id a)) fun a => (hr a).choose_spec).toHom := by
  subst h
  refine ⟨D.along f (fun e => (r e).1) (fun e => (r e).2),
    isConsistent_along hf (fun a => (hr a).choose.trans ((D.comap f).map_id a))
      (fun a => (hr a).choose_spec), ?_, fun e => ⟨_, ⟨⟨_, _, e⟩, rfl⟩, rfl, rfl⟩,
    fun Std' h' hsub => comp_toHom_gauged (fun a => (hr a).choose.trans ((D.comap f).map_id a))
      (fun a => (hr a).choose_spec) h' hsub⟩
  rintro _ ⟨⟨a, b, e⟩, rfl⟩
  exact ⟨a, b, rfl, rfl⟩

end CellMap

namespace FamPseudo

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {P : C → Prop} {V : FamPseudo k U hC P}

theorem Gauge.cellDatum_edgeReplacement (G : V.Gauge) {K : SSet.{w + 2}}
    (j : K ⟶ OperadicNerve U hC)
    (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
      P ((OperadicNerve.family (j.app _ v)).2 l))
    {a b : K _⦋0⦌} (e : SSet.Edge a b) {X Y : FamIn U hC P} {f : X.1 ⟶ Y.1}
    (he : edgePresentation j hj e.edge = ⟨X, Y, f⟩) :
    cellDatum (G.edgeReplacement j hj e).2 = cellDatum (Groupoid.inv (G.iso f)) :=
  (CellMap.cellDatum_castRead _ _ _ _ _).trans
    (congrArg (fun p : Presentation P hC U => cellDatum (Groupoid.inv (G.iso p.2.2))) he)

theorem Gauge.cellDatum_readingAt (G : V.Gauge) : ∀ {F F' : V.Frame} (f : F.fam.1 ⟶ F'.fam.1)
    (r : F ⟶ F'), r.hom = f → G.readingAt F F' f = r →
      cellDatum (Groupoid.inv (G.iso f)) = cellDatum (Groupoid.inv r.iso) := by
  rintro ⟨n, a, ha, c, hc⟩ ⟨m, b, hb, d, hd⟩ f r - rfl
  obtain rfl := funext hc
  obtain rfl := funext hd
  rfl

/-- The isomorphism of a reading in data that agree with data on planes through given cells. -/
theorem cellDatum_readingOf {P : Surface.{w + 1} false → Prop}
    {W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
    {A : Pr.{w, w, w + 1} k} {Vp : PlanesPseudo A}
    {hA : W.HasValue (Surface.plane.{w + 1} false) A} (K : W.PlanesAgreement Vp hA) {m n : ℕ}
    {c : Fin m → Pr.{w, w, w + 1} k} {d : Fin n → Pr.{w, w, w + 1} k} (hc : c = fun _ => A)
    (hd : d = fun _ => A) (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d) (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R)
    {u : planesPower A m ⟶ planesPower A n} (s : u ⟶ (Vp.val m n).obj ⟨f⟩)
    (e : (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩ = u)
    (hs : K.cell f = eqToHom e ≫ s) :
    cellDatum (Groupoid.inv (K.readingOf hc hd f R a).iso) =
      cellDatum (Groupoid.inv
        ((CellMap.readHom (congrArg PrOp.Fam.of hc.symm) (congrArg PrOp.Fam.of hd.symm)).map s ≫
          readPower hc hd a)) := by
  subst hc hd e
  refine congrArg (fun t => cellDatum (Groupoid.inv t)) ?_
  exact congrArg (· ≫ a) (hs.trans (Category.id_comp s))

end FamPseudo

/-! ### Edges of families without marks -/

/-- The map of the unions of planes into marked surfaces. -/
abbrev unmarkedInto : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ (Mkd2Op.{w + 1}).1 :=
  (Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked

theorem unmarkedNerveMap_edge
    {X Y : OperadicNerve.Fam (unmarkedFunctor.{w + 1} ⋙ MarkedPointSurface.forget.{w + 1})
      (Surface.continuous_comp.{w + 1} false)}
    (F : X ⟶ Y) :
    (OperadicNerve.nerveMap (U' := MarkedPointSurface.forget.{w + 1})
      (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor
        continuous_unmarkedFunctor_map).app (op ⦋1⦌) (OperadicNerve.edge F) =
      OperadicNerve.edge ((famFunctor (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        unmarkedFunctor).map F) :=
  OperadicNerve.nerveMap_edge (U' := MarkedPointSurface.forget.{w + 1})
    (hC' := MarkedPointSurface.continuous_comp.{w + 1})
    (hC := Surface.continuous_comp.{w + 1} false) (G := unmarkedFunctor.{w + 1})
    continuous_unmarkedFunctor_map F

theorem unmarkedInto_edge
    {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)}
    (F : X ⟶ Y) (h : OperadicNerve.edge F ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌)) :
    (unmarkedInto.{w}.app (op ⦋1⦌) ⟨OperadicNerve.edge F, h⟩).1 =
      OperadicNerve.edge (unmarkFam.map F) :=
  unmarkedNerveMap_edge F

theorem injective_unmarkedInto_edge : Function.Injective (unmarkedInto.{w}.app (op ⦋1⦌)) := by
  rintro ⟨e, he⟩ ⟨e', he'⟩ h
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  obtain ⟨X', Y', F', rfl⟩ := OperadicNerve.exists_edge_eq e'
  have h₁ : OperadicNerve.edge (unmarkFam.map F) = OperadicNerve.edge (unmarkFam.map F') :=
    (unmarkedInto_edge F he).symm.trans ((congrArg Subtype.val h).trans (unmarkedInto_edge F' he'))
  have hobj : ∀ {Z Z' : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)}, unmarkFam.obj Z = unmarkFam.obj Z' → Z = Z' :=
    fun h => congrArg (famFunctor (hC := MarkedPointSurface.continuous_comp.{w + 1})
      (hC' := Surface.continuous_comp.{w + 1} false) forgetMarksFunctor).obj h
  obtain rfl := hobj (OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge _).symm.trans
    ((congrArg _ h₁).trans (OperadicNerve.δ_one_edge _))))
  obtain rfl := hobj (OperadicNerve.vertex_injective ((OperadicNerve.δ_zero_edge _).symm.trans
    ((congrArg _ h₁).trans (OperadicNerve.δ_zero_edge _))))
  refine Subtype.ext (congrArg OperadicNerve.edge ?_)
  exact (forget_unmarkFam F).symm.trans
    ((congrArg _ (OperadicNerve.edge_injective h₁)).trans (forget_unmarkFam F'))

/-- The families under the map have no marks. -/
theorem marks_unmarkedInto (a : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋0⦌)
    (i : Fin (OperadicNerve.family (unmarkedInto.{w}.app _ a).1).1) :
    ((OperadicNerve.family (unmarkedInto.{w}.app _ a).1).2 i).marks = ∅ :=
  rfl

/-- The morphism of families at an edge of families of surfaces. -/
theorem edgePresentation_edge {K : SSet.{w + 2}}
    {j : K ⟶ OperadicNerve (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)}
    {hj : ∀ (v : K _⦋0⦌) (_ : Fin (OperadicNerve.family (j.app _ v)).1), True}
    {e : K _⦋1⦌} {X Y : FamIn (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) fun _ => True} {f : X.1 ⟶ Y.1}
    (he : j.app _ e = OperadicNerve.edge f) :
    FamPseudo.edgePresentation j hj e = ⟨X, Y, f⟩ := by
  have key : ∀ (S : EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2)))
      (OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)))
      (hS : ∀ (i : SimplicialThickening (ULift.{w + 1} (Fin 2))) (_ : Fin (S.obj i).1), True),
      S = OperadicNerve.edge f →
        FamPseudo.presentation S hS (show (⟨0⟩ : ULift.{w + 1} (Fin 2)) ≤ ⟨1⟩ from
          Fin.zero_le (1 : Fin 2)) = ⟨X, Y, f⟩ := by
    rintro S hS rfl
    exact congrArg (fun t => (⟨X, Y, t⟩ : FamPseudo.Presentation (fun _ => True) _ _))
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)
  exact key _ _ he

namespace PiecesPseudo

variable {Av : Bool → Pr.{w, w, w + 1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} Av)

/-- The data on unions of planes without marks are fusing when the marked data are. -/
theorem isFusing_unmarkedDisks (hF : P.toMarkedPseudo.IsMarkedFusing) :
    P.unmarkedDisks.IsFusing := by
  intro D K u hu hc
  let i₀ := FamPseudoOn.imageMap (Q := coveringClass.{w + 1}) unmarkedFunctor
    continuous_unmarkedFunctor_map mem_coveringClass_unmarked isDiskUnion_unmarked D
      (diskSingle K) u
  have hi : ∀ i, OperadicNerve.Fam.Hom.index i₀.1 i = some (0 : Fin 1) := fun i =>
    (congrFun (FamPseudoOn.index_imageMap (Q := coveringClass.{w + 1}) unmarkedFunctor
      continuous_unmarkedFunctor_map mem_coveringClass_unmarked isDiskUnion_unmarked u) i).trans
        (hu i)
  refine hF i₀ ⟨fun i => ⟨(0 : Fin 1), hi i⟩, fun j y => ?_⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨i, x, hx⟩ := hc.exists_eq y
  refine ⟨i, hi i, x, ?_⟩
  rw [slot_eq _ (hi i) (congrArg (mapComponent (hC := Surface.continuous_comp.{w + 1} false)
    (U' := MarkedPointSurface.forget) (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      unmarkedFunctor) (slot_spec _ (hu i)))]
  exact hx

theorem cellDatum_agreeTheta {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    {X Y : PrOp.Fam.{w} k} (hX : piecesValue Av c = X) (hY : piecesValue Av d = Y)
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    {R : X ⟶ Y} (a : (CellMap.readHom hX hY).obj ((P.val c d).obj ⟨f⟩) ⟶ R) :
    cellDatum (P.agreeTheta hX hY f a) = cellDatum (Groupoid.inv ((CellMap.readHom hX hY).map
      (P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting f) ≫ a)) := by
  subst hX hY
  rfl

end PiecesPseudo

end General

/-! ### The square-zero extension -/

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
  [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hB : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (SquareZero.pr A M).carrier)))

include hB in
/-- The prescriptions at the edges of families of unions of planes without marks: with any larger
consistent set the gauged map restricts to the disks as the algebra of the first summand, and at
the multiplication of two planes it is the tensor product. -/
theorem exists_unmarkedPrescription {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
    (hβ : ∀ a b : A.carrier, (β_ ((SquareZero.inlFunctor A M).obj a)
      ((SquareZero.inlFunctor A M).obj b)).hom.fst = (β_ a b).hom)
    (hθB : ∀ a : A.carrier, (BalancedBraided.twist ((SquareZero.inlFunctor A M).obj a)).hom.fst =
      θ.hom.app a) :
    ∃ Std : Set (FamPseudoOn.markedMap (hasMarkedProjections_markedAlgebra V)).Prescription,
      (FamPseudoOn.markedMap (hasMarkedProjections_markedAlgebra V)).IsConsistent Std ∧
      (∀ p ∈ Std, (∀ i, ((OperadicNerve.family p.1.1).2 i).marks = ∅) ∧
        ∀ i, ((OperadicNerve.family p.2.1.1).2 i).marks = ∅) ∧
      (markedPlanes (isStable_planesPseudo V)).prescription (hasMarkedProjections_markedAlgebra V)
        mulPieces _ (mulPiecesCell hA V ≫ eqToHom (mulTarget_eq_readHom A M hA)) ∈ Std ∧
      ∀ (Std' : Set (FamPseudoOn.markedMap (hasMarkedProjections_markedAlgebra V)).Prescription)
        (h' : (FamPseudoOn.markedMap (hasMarkedProjections_markedAlgebra V)).IsConsistent Std'),
        Std ⊆ Std' → IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫
          ((FamPseudoOn.markedMap (hasMarkedProjections_markedAlgebra V)).gauged h').toHom)
            A θ := by
  let P := markedPlanes (isStable_planesPseudo V)
  have hP := P.hasProjections_unmarkedDisks (hasMarkedProjections_markedAlgebra V)
  have hF := P.isFusing_unmarkedDisks P.toMarkedPseudo_isMarkedFusing
  let θB : 𝟭 (SquareZero.pr A M).carrier ≅ 𝟭 (SquareZero.pr A M).carrier :=
    NatIso.ofComponents (fun X => BalancedBraided.twist X) fun f =>
      BalancedBraided.twist_naturality f
  let R := sideReadings hA hB (isStable_planesPseudo V)
    (V.standardReadings hB (θ := θB) fun _ => Iso.ext rfl) hβ hθB
  let K := P.unmarkedAgreement.extend hP
  obtain ⟨ι₀, hK⟩ := P.unmarkedAgreement.exists_isInert_extend (hV := hP)
    (sidePick (isStable_planesPseudo V) V.planesPick)
  let Γ := K.planeMul R
  let G := FamPseudo.standardGauge Γ ι₀
    (FamPseudo.hasValue_moduleValue hP (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id
  let j := (Disk2Op.{w + 1} false false).ι
  have hj : ∀ (v : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋0⦌)
      (l : Fin (OperadicNerve.family (j.app _ v)).1),
      ((OperadicNerve.family (j.app _ v)).2 l).IsDiskUnion false :=
    fun v l => (vertex_mem_fullSubcomplex_iff _).1 v.2 l
  have hT : unmarkedInto.{w} ≫ (FamPseudoOn.markedExtension
      (hasMarkedProjections_markedAlgebra V)).toMkd2Map (fun _ => trivial) =
        (FamPseudo.extendedData hP).toMap j fun _ _ => trivial := by
    refine Eq.trans (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
      ((FamPseudoOn.markedExtension_toMap (hasMarkedProjections_markedAlgebra V)
        (j ≫ Mkd2Op.unmarkedNerveMap) (fun v l => isDiskUnion_unmarked _ (hj v l))
          (fun e => coveringClass_mem_edge (unmarkedInto.app _ e))).trans ?_)
    refine (P.toMarkedPseudo.comapFunctor_toMap unmarkedFunctor continuous_unmarkedFunctor_map
      mem_coveringClass_unmarked isDiskUnion_unmarked j hj _).symm.trans ?_
    exact (FamPseudo.extension_toMap hP j hj).symm.trans
      (FamPseudoOn.toFamPseudo_toMap _ j fun _ _ => trivial).symm
  have hcomap : (FamPseudoOn.markedMap (hasMarkedProjections_markedAlgebra V)).comap
      unmarkedInto.{w} = CellMap.ofHom ((FamPseudo.extendedData hP).toMap j fun _ _ => trivial) :=
    (CellMap.ofHom_comp _ _).symm.trans (congrArg CellMap.ofHom hT)
  obtain ⟨Std, hStd, hends, hedges, hmap⟩ := CellMap.exists_along unmarkedInto.{w} hcomap
    injective_unmarkedInto_edge (fun e => G.edgeReplacement j (fun _ _ => trivial) e)
    (G.isTrivial_edgeReplacement_id j fun _ _ => trivial)
  refine ⟨Std, hStd, fun p hp => ?_, ?_, fun Std' h' hsub => ?_⟩
  · obtain ⟨a, b, h₁, h₂⟩ := hends p hp
    exact ⟨h₁ ▸ marks_unmarkedInto a, h₂ ▸ marks_unmarkedInto b⟩
  · let f := Disk2Op.mulMap.toHom.{w + 1}
    have hmem : OperadicNerve.edge f ∈ (Disk2Op.{w + 1} false false).obj (op ⦋1⦌) := fun v => by
      have key : ∀ F : OperadicNerve.Fam (Surface.forget.{w + 1} false)
          (Surface.continuous_comp.{w + 1} false),
          F = Disk2Op.planes.{w + 1} 2 ∨ F = Disk2Op.planes.{w + 1} 1 →
            ∀ i, (F.2 i).IsDiskUnion false := by
        rintro F (rfl | rfl) i <;> exact Disk2Op.isDiskUnion_plane
      exact key _ (OperadicNerve.family_map_edge f v)
    obtain ⟨p, hp, he, hc⟩ := hedges (SSet.Edge.mk' (⟨_, hmem⟩ :
      (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌))
    refine Eq.mpr (congrArg (· ∈ Std) ?_) hp
    refine CellMap.prescription_ext ?_ ?_
    · exact (Subtype.ext (unmarkedInto_edge f hmem).symm).trans he.symm
    · refine Eq.trans ?_ hc.symm
      refine Eq.trans ?_ ((G.cellDatum_edgeReplacement j _ _
        (edgePresentation_edge (X := ⟨Disk2Op.planes 2, fun _ => trivial⟩)
          (Y := ⟨Disk2Op.planes 1, fun _ => trivial⟩) (f := f) rfl)).trans
        (G.cellDatum_readingAt (F := FamPseudo.Frame.planesWith Γ.hasValue planesTwo_cats)
          (F' := FamPseudo.Frame.planesWith Γ.hasValue rfl) f Γ.mul rfl
          (FamPseudo.standardGauge_reads Γ ι₀ _ _ .mul Γ.mul rfl))).symm
      refine Eq.trans ?_ (FamPseudo.cellDatum_readingOf K planesTwo_cats rfl f (tensorHom A hA)
        R.mul (P.selfCell cutsBySelf_markedCutting isSeparated_markedCutting
          (unmarkPieces 2 1 f)) _ (by exact (eqToHom_trans_assoc _ _ _))).symm
      refine ((CellMap.cellDatum_replacementOfArr _ _ _ _ _).trans
        (P.cellDatum_agreeTheta _ _ _ _)).trans ?_
      rw [mulPiecesCell_eq_reflect hA V hB]
      exact (cellDatum_readPower planesTwo_cats rfl _ _ _ _
        (mulTarget_eq_readHom A M hA)).symm
  · have hd := (hmap Std' h' hsub).trans ((congrArg CellMap.toHom
      (G.replace_edgeReplacement j fun _ _ => trivial)).trans (CellMap.toHom_ofHom _))
    have hm : (FamPseudo.strictify G).toMap j (fun _ _ => trivial) =
        j ≫ FamPseudo.moduleMap hP Γ ι₀ Surface.isProperAtEnd_id :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    exact (Category.assoc _ _ _).symm.trans (hd.trans hm) ▸
      FamPseudo.isDiskAlgebraOf_moduleMap hP hF hθ Γ ι₀ (FamPseudo.isAlgebra_planeMul R K hK)
        (FamPseudo.isBalanced_planeMul R K hK) Surface.isProperAtEnd_id

end FactorizationHomology.Bridge

end
