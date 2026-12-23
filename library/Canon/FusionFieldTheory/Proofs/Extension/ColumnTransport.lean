/-
The transport of boundaries along pinned columns and squares of rows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.Retractions
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation

/-!
# Transport along columns

A space of columns whose degeneracy is a weak equivalence has one transport of edges from the
lower to the upper ends: it is natural along paths and trivial on degenerate columns. A square
joined by a path to a degenerate one is the comparison of the paths of its two rows, and the
transports of its two columns are those of the paths of their ends. So values natural along paths
of rows commute with squares.

## Main results

* `FusionFieldTheory.Extension.exists_columnTransport`: **the transport of columns**.
* `FusionFieldTheory.Extension.comp_edgeHom_of_degenerate`: squares along paths.
* `FusionFieldTheory.Extension.exists_boundaryMap`: boundaries form a simplicial map.
* `FusionFieldTheory.Extension.value_square_of_paths`: values commute with squares.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex lineMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Transport

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {A B S Q : SSet.{0}}
  [SSet.KanComplex A] [SSet.KanComplex B] {hA : IsSegalSpace (constSimplicialSpace A)}
  {hB : IsSegalSpace (constSimplicialSpace B)} {hS : IsSegalSpace (constSimplicialSpace S)}
  {hQ : IsSegalSpace (constSimplicialSpace Q)}

variable (hZ) in
/-- A family of objects as a functor of paths. -/
abbrev pathMap (hA : IsSegalSpace (constSimplicialSpace A)) (E : A ⟶ Z _⦋0⦌) :
    HoPoint hA ⥤ HoPoint hZ :=
  HoPoint.map (constSpaceMap E ≫ constMap Z)

omit [SSet.KanComplex A] [SSet.KanComplex B] in
/-- The functor of paths of a composite. -/
theorem pathMap_comp (f : B ⟶ A) (E : A ⟶ Z _⦋0⦌) :
    pathMap hZ hB (f ≫ E) =
      HoPoint.map (hZ' := hA) (constSpaceMap f) ⋙ pathMap hZ hA E := by
  rw [← HoPoint.map_comp, ← Category.assoc, ← Functor.map_comp]

omit [SSet.KanComplex A] in
/-- The point of a value of a functor of paths. -/
theorem point_pathMap_obj (E : A ⟶ Z _⦋0⦌) (x : HoPoint hA) :
    ((pathMap hZ hA E).obj x).point = E.app (op ⦋0⦌) x.point :=
  constMap_app_zero_apply Z _

omit [SSet.KanComplex A] in
/-- The arrow of the image of a path. -/
theorem arrow_pathMap_map (E : A ⟶ Z _⦋0⦌) {x y : HoPoint hA} (t : x ⟶ y) {P : Δ[1] ⟶ A}
    (ht : HoPoint.arrow t = pathArrow P) :
    HoPoint.arrow ((pathMap hZ hA E).map t) = (pathArrow (P ≫ E)).map (constMap Z) := by
  rw [HoPoint.arrow_map, ht, ← HoArrow.map_map, pathArrow_map]

omit [SSet.KanComplex B] in
/-- **The transport of columns.** Where the degeneracy of columns is a weak equivalence, edges at
their two ends are isomorphic naturally along paths, by identities on degenerate columns. -/
theorem exists_columnTransport {s : A ⟶ B} (hs : IsWeakEquivalence s) {l u : B ⟶ A}
    (hl : s ≫ l = 𝟙 A) (hu : s ≫ u = 𝟙 A) (E : A ⟶ Z _⦋0⦌) :
    ∃ ω : pathMap hZ hB (l ≫ E) ≅ pathMap hZ hB (u ≫ E),
      ∀ x, ∃ e, ω.hom.app ((HoPoint.map (hZ := hA) (hZ' := hB) (constSpaceMap s)).obj x) =
        eqToHom e := by
  obtain ⟨θ, hθ⟩ := exists_iso_of_retractions (hA := hA) (hB := hB) hs hl hu
  refine ⟨eqToIso (pathMap_comp l E) ≪≫ Functor.isoWhiskerRight θ (pathMap hZ hA E) ≪≫
    eqToIso (pathMap_comp u E).symm, fun x => ?_⟩
  obtain ⟨e, he⟩ := hθ x
  refine ⟨(Functor.congr_obj (pathMap_comp (hA := hA) l E) _).trans
    ((congrArg (pathMap hZ hA E).obj e).trans
      (Functor.congr_obj (pathMap_comp (hA := hA) u E) _).symm), ?_⟩
  simp only [Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  rw [he, eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- **Squares along paths.** A square joined to a degenerate one carries the path of its first
row to that of its second. -/
theorem comp_edgeHom_of_degenerate [SSet.KanComplex S] [SSet.KanComplex Q] {deg : Q ⟶ S}
    {K : S ⟶ Z _⦋1⦌} {R : Q ⟶ Z _⦋0⦌} {f g : S ⟶ Z _⦋0⦌}
    (hf : K ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f)
    (hg : K ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = g) (hK : deg ≫ K = R ≫ Z.σ (0 : Fin 1))
    {x : HoPoint hQ} {c : HoPoint hS}
    (t : (HoPoint.map (hZ' := hS) (constSpaceMap deg)).obj x ⟶ c) :
    ∃ e,
      (pathMap hZ hS f).map t ≫ HoPoint.edgeHom (p := (pathMap hZ hS f).obj c)
          (q := (pathMap hZ hS g).obj c) (K.app (op ⦋0⦌) c.point)
          ((congrArg (fun k => k.app (op ⦋0⦌) c.point) hf).trans (point_pathMap_obj f c).symm)
          ((congrArg (fun k => k.app (op ⦋0⦌) c.point) hg).trans (point_pathMap_obj g c).symm) =
        eqToHom e ≫ (pathMap hZ hS g).map t := by
  let d := (HoPoint.map (hZ := hQ) (hZ' := hS) (constSpaceMap deg)).obj x
  have hd : K.app (op ⦋0⦌) d.point = (Z.σ (0 : Fin 1)).app (op ⦋0⦌) (R.app (op ⦋0⦌) x.point) :=
    congrArg (fun k => k.app (op ⦋0⦌) x.point) hK
  have hend : ∀ {k : S ⟶ Z _⦋0⦌} (j : Fin 2),
      K ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = k →
      ((pathMap hZ hS k).obj d).point = R.app (op ⦋0⦌) x.point := by
    intro k j hk
    subst hk
    refine (point_pathMap_obj _ d).trans ((congrArg _ hd).trans ?_)
    refine (congrArg (fun τ => τ.app (op ⦋0⦌) (R.app (op ⦋0⦌) x.point))
      (Z.map_comp (SimplexCategory.σ (0 : Fin 1)).op
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)).symm.trans ?_
    rw [← op_comp, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, Z.map_id]
    rfl
  have e : (pathMap hZ hS f).obj d = (pathMap hZ hS g).obj d :=
    congrArg HoPoint.mk ((hend 0 hf).trans (hend 1 hg).symm)
  refine ⟨e, (HoPoint.comp_map_comm_of_edgeMap K f g hf hg t (eqToHom e) ?_ _
    (HoPoint.arrow_edgeHom _ _ _)).symm⟩
  rw [HoPoint.arrow_eqToHom, hd, HoArrow.id_eq_ofEdge, hend 0 hf]

end Transport

section Algebra

variable {B : Type*} [Bicategory B] {e a b : B} {Fa F₀ F₁ : e ⟶ a} {Fb G₀ G₁ : e ⟶ b}
  {r r₀ r₁ : a ⟶ b}

/-- **Values natural along paths commute with squares**: let a row be joined to two rows by
isomorphisms along which values are natural, the second family being the first followed by cells.
Then the values on the two rows commute with these cells. -/
theorem value_square_of_paths {V : Fa ≫ r ⟶ Fb} {V₀ : F₀ ≫ r₀ ⟶ G₀} {V₁ : F₁ ≫ r₁ ⟶ G₁}
    {wa₀ : Fa ⟶ F₀} {wb₀ : Fb ⟶ G₀} {η₀ : r ⟶ r₀} [IsIso wa₀] [IsIso η₀]
    {wa₁ : Fa ⟶ F₁} {wb₁ : Fb ⟶ G₁} {η₁ : r ⟶ r₁}
    (h₀ : V ≫ wb₀ = wa₀ ▷ r ≫ F₀ ◁ η₀ ≫ V₀) (h₁ : V ≫ wb₁ = wa₁ ▷ r ≫ F₁ ◁ η₁ ≫ V₁)
    {ωa : F₀ ⟶ F₁} {ωb : G₀ ⟶ G₁} {K : r₀ ⟶ r₁} (ha : wa₀ ≫ ωa = wa₁) (hb : wb₀ ≫ ωb = wb₁)
    (hK : η₀ ≫ K = η₁) : V₀ ≫ ωb = ωa ▷ r₀ ≫ F₁ ◁ K ≫ V₁ := by
  subst ha hb hK
  rw [reassoc_of% h₀, Bicategory.comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp,
    Category.assoc, (Bicategory.whisker_exchange_assoc ωa η₀ _).symm] at h₁
  exact (cancel_epi (F₀ ◁ η₀)).1 ((cancel_epi (wa₀ ▷ r)).1 h₁)

end Algebra

section Boundary

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- The boundaries at the cuts of a family form a family. -/
theorem exists_boundaryMap (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {T : SSet.{0}}
    (κ : T ⟶ F.obj (lineIndex m ⦋0⦌)) (x : T ⟶ (pinned (labelCells M m) _⦋0⦌) _⦋0⦌)
    (hx : x ≫ ((pinnedι (labelCells M m)).app (op ⦋0⦌)).app (op ⦋0⦌) =
      κ ≫ curveCells φ m 0 0) :
    ∃ E : T ⟶ (pinned (labelCells M m) _⦋1⦌) _⦋0⦌, ∀ (n : ℕ) (t : T _⦋n⦌),
      IsPinnedBox W (a := 0) (b := 0) (n := n) (E.app (op ⦋n⦌) t)
        (cutsAt (SimplexCategory.σ (0 : Fin 1)) (κ.app (op ⦋n⦌) t))
        ![(SSet.const u : T ⟶ _).app (op ⦋n⦌) t, x.app (op ⦋n⦌) t] := by
  have head : ∀ (n : ℕ) (t : T _⦋n⦌),
      imageAt (pinnedι _) ((SSet.const u : T ⟶ _).app (op ⦋n⦌) t) = headValue h₀ n := fun n t => by
    refine Eq.trans (congrArg (fun k : T ⟶ (labelCells M m _⦋0⦌) _⦋0⦌ => k.app (op ⦋n⦌) t)
      (SSet.const_comp (X := T) u
        (((pinnedι (labelCells M m)).app (op ⦋0⦌)).app (op ⦋0⦌)))) ?_
    have hpt : (toUnit Δ[0] ≫ h₀) = SSet.const (headValue h₀ 0) := by
      refine (eq_const_yonedaEquiv _).trans (congrArg SSet.const ?_)
      exact congrArg ((toUnit Δ[0] ≫ h₀).app (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    exact (congrArg (fun y => (SSet.const y : T ⟶ _).app (op ⦋n⦌) t) hu).trans
      (congrArg (fun k => k.app (op ⦋n⦌) (SSet.stdSimplex.objMk (OrderHom.const _ 0))) hpt).symm
  have pins : ∀ (n : ℕ) (t : T _⦋n⦌), ∃ K, IsPinnedBox W (a := 0) (b := 0) (n := n) K
      (cutsAt (SimplexCategory.σ (0 : Fin 1)) (κ.app (op ⦋n⦌) t))
      ![(SSet.const u : T ⟶ _).app (op ⦋n⦌) t, x.app (op ⦋n⦌) t] := fun n t => by
    refine exists_isPinnedBox hW _ _ (head n t) (Fin.forall_fin_one.2 ?_)
    refine (congrArg (fun k => k.app (op ⦋n⦌) t) hx).trans (congrArg ((curveCells φ m 0 0).app
      (op ⦋n⦌)) ?_)
    exact ((cutsAt_cutsAt _ _ _).trans ((congrArg (cutsAt · (κ.app (op ⦋n⦌) t))
      (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id _))).symm
  obtain ⟨E, hE, hv⟩ := exists_pinned_lift (Y := labelCells M m) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (κ ≫ F.map (lineMap m (SimplexCategory.σ (0 : Fin 1))) ≫ boxValue W m 0 0)
    ![SSet.const u, x] fun v => by
      ext ⟨n⟩ t
      induction n using SimplexCategory.rec with
      | mk n =>
        obtain ⟨K, hK⟩ := pins n t
        refine Eq.trans ?_ (congrArg (columnAt v) hK.image)
        refine Eq.trans ?_ (congrArg (fun k => k.app (op ⦋n⦌) K)
          (pinnedι_vertexApp (Y := labelCells M m) (op ⦋1⦌) (op ⦋0⦌) v))
        refine Eq.trans ?_ (congrArg (imageAt (pinnedι _))
          ((hK.column v).trans (degenerateColumn_zero _))).symm
        fin_cases v <;> rfl
  refine ⟨E, fun n t => ⟨congrArg (fun k => k.app (op ⦋n⦌) t) hE, fun v => ?_⟩⟩
  refine (congrArg (fun k => k.app (op ⦋n⦌) t) (hv v)).trans (Eq.trans ?_
    (degenerateColumn_zero _).symm)
  fin_cases v <;> rfl

end Boundary

end FusionFieldTheory.Extension
