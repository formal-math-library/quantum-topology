/-
Composable pairs of edges with squares on their second vertices.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.TriangleChains
import Canon.FusionFieldTheory.Proofs.Extension.PinnedMembers
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LaxSpan

/-!
# Pairs in the shifted cells

A point of a diagram over the indices of shifted cells may be an edge with a square at its second
vertex, and two of these are composable when the top of the first square is the first vertex of
the second edge. Families of shifted cells carry such pairs to composable pairs of triangles with
squares on their long sides. Where operators with sections act by fibrations, the pairs are
invariant under levelwise weak equivalences; so maps which agree up to a path in an injective
replacement carry a pair to one component.

## Main definitions

* `FusionFieldTheory.EdgePairs.pairs`: the composable pairs, with `map` and `toLax`.
* `FusionFieldTheory.EdgePairs.joinPairs`: the pairs of the two intervals of a simplex.

## Main results

* `FusionFieldTheory.EdgePairs.π₀_mk_toLax_eq`: **images of a pair under homotopic maps.**
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra CobordismLow
open scoped SSet.modelCategoryQuillen
open HigherCat (SegalGamma NUpleSimplicialSpace shiftUp)
open CobordismLow.Local (Index)
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap shiftedCell map_shiftedCell squareIndex)

noncomputable section

namespace FusionFieldTheory.EdgePairs

variable (Z : Index 2 ⥤ SSet.{0}) (r : ℕ)

/-- A vertex of an edge. -/
abbrev vertex (i : Fin 2) :
    Z.obj (Index.mk r (cellIndex 1 0)) ⟶ Z.obj (Index.mk r (cellIndex 0 0)) :=
  Z.map (cellMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌))

/-- A row of a square. -/
abbrev row (j : Fin 2) :
    Z.obj (Index.mk r (cellIndex 0 1)) ⟶ Z.obj (Index.mk r (cellIndex 0 0)) :=
  Z.map (cellMap r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))

/-- Edges with squares at their second vertices. -/
def span : SSet.{0} :=
  pullback (vertex Z r 1) (row Z r 0)

/-- The top of the square. -/
abbrev top : span Z r ⟶ Z.obj (Index.mk r (cellIndex 0 0)) :=
  pullback.snd (vertex Z r 1) (row Z r 0) ≫ row Z r 1

/-- The first vertex of the edge. -/
abbrev first : span Z r ⟶ Z.obj (Index.mk r (cellIndex 0 0)) :=
  pullback.fst (vertex Z r 1) (row Z r 0) ≫ vertex Z r 0

/-- Composable pairs of these. -/
def pairs : SSet.{0} :=
  pullback (top Z r) (first Z r)

/-- The edge of one of the two halves. -/
def edge (k : Fin 2) : pairs Z r ⟶ Z.obj (Index.mk r (cellIndex 1 0)) :=
  ![pullback.fst (top Z r) (first Z r), pullback.snd (top Z r) (first Z r)] k ≫ pullback.fst _ _

/-- The square of one of the two halves. -/
def square (k : Fin 2) : pairs Z r ⟶ Z.obj (Index.mk r (cellIndex 0 1)) :=
  ![pullback.fst (top Z r) (first Z r), pullback.snd (top Z r) (first Z r)] k ≫ pullback.snd _ _

variable {Z r}

/-- A map into pairs is given by its edges and squares. -/
theorem hom_ext {K : SSet.{0}} {a b : K ⟶ pairs Z r} (he : ∀ k, a ≫ edge Z r k = b ≫ edge Z r k)
    (hs : ∀ k, a ≫ square Z r k = b ≫ square Z r k) : a = b := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((he 0).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((hs 0).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((he 1).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((hs 1).trans (Category.assoc _ _ _).symm)

/-- A point of pairs is given by its edges and squares. -/
theorem point_ext {a b : (pairs Z r) _⦋0⦌}
    (he : ∀ k, (edge Z r k).app (op ⦋0⦌) a = (edge Z r k).app (op ⦋0⦌) b)
    (hs : ∀ k, (square Z r k).app (op ⦋0⦌) a = (square Z r k).app (op ⦋0⦌) b) : a = b :=
  HigherCat.eq_of_const_eq (hom_ext
    (fun k ↦ (SSet.const_comp _ _).trans ((congrArg SSet.const (he k)).trans
      (SSet.const_comp _ _).symm))
    fun k ↦ (SSet.const_comp _ _).trans ((congrArg SSet.const (hs k)).trans
      (SSet.const_comp _ _).symm))

section Lift

variable {K : SSet.{0}} (e : Fin 2 → (K ⟶ Z.obj (Index.mk r (cellIndex 1 0))))
  (q : Fin 2 → (K ⟶ Z.obj (Index.mk r (cellIndex 0 1))))
  (h : ∀ k, e k ≫ vertex Z r 1 = q k ≫ row Z r 0) (hm : q 0 ≫ row Z r 1 = e 1 ≫ vertex Z r 0)

/-- The pair of given edges and squares. -/
def mk : K ⟶ pairs Z r :=
  pullback.lift (pullback.lift (e 0) (q 0) (h 0)) (pullback.lift (e 1) (q 1) (h 1))
    ((pullback.lift_snd_assoc _ _ _ _).trans (hm.trans (pullback.lift_fst_assoc _ _ _ _).symm))

@[reassoc]
theorem mk_edge (k : Fin 2) : mk e q h hm ≫ edge Z r k = e k := by
  fin_cases k
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

@[reassoc]
theorem mk_square (k : Fin 2) : mk e q h hm ≫ square Z r k = q k := by
  fin_cases k
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

end Lift

/-- In a pair an edge ends where its square begins. -/
theorem edge_vertex (k : Fin 2) : edge Z r k ≫ vertex Z r 1 = square Z r k ≫ row Z r 0 :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)

/-- In a pair the first square ends where the second edge begins. -/
theorem square_row : square Z r 0 ≫ row Z r 1 = edge Z r 1 ≫ vertex Z r 0 :=
  (Category.assoc _ _ _).trans (pullback.condition.trans (Category.assoc _ _ _).symm)

variable {Z' Z'' : Index 2 ⥤ SSet.{0}} (φ : Z ⟶ Z')

/-- The map of edges with squares of a map. -/
def spanMap : span Z r ⟶ span Z' r :=
  pullback.map _ _ _ _ (φ.app _) (φ.app _) (φ.app _) (φ.naturality _) (φ.naturality _)

theorem spanMap_fst :
    spanMap φ (r := r) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.app _ :=
  pullback.lift_fst _ _ _

theorem spanMap_snd :
    spanMap φ (r := r) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ φ.app _ :=
  pullback.lift_snd _ _ _

theorem top_spanMap : top Z r ≫ φ.app _ = spanMap φ ≫ top Z' r :=
  (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) (φ.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ row Z' r 1) (spanMap_snd φ).symm).trans
      (Category.assoc _ _ _))))

theorem first_spanMap : first Z r ≫ φ.app _ = spanMap φ ≫ first Z' r :=
  (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) (φ.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ vertex Z' r 0) (spanMap_fst φ).symm).trans
      (Category.assoc _ _ _))))

variable (r) in
/-- The map of pairs of a map. -/
def map : pairs Z r ⟶ pairs Z' r :=
  pullback.map _ _ _ _ (spanMap φ) (spanMap φ) (φ.app _) (top_spanMap φ) (first_spanMap φ)

@[reassoc]
theorem map_edge (k : Fin 2) : map r φ ≫ edge Z' r k = edge Z r k ≫ φ.app _ := by
  fin_cases k
  · exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (spanMap_fst φ)).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (spanMap_fst φ)).trans (Category.assoc _ _ _).symm))

@[reassoc]
theorem map_square (k : Fin 2) : map r φ ≫ square Z' r k = square Z r k ≫ φ.app _ := by
  fin_cases k
  · exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (spanMap_snd φ)).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (spanMap_snd φ)).trans (Category.assoc _ _ _).symm))

/-- The maps of pairs compose. -/
theorem map_comp (ψ : Z' ⟶ Z'') : map r φ ≫ map r ψ = map r (φ ≫ ψ) :=
  hom_ext (fun k ↦ by simp [map_edge, map_edge_assoc])
    fun k ↦ by simp [map_square, map_square_assoc]

section Invariance

/-- Operators with sections act by fibrations. -/
def HasSectionFibrations (Z : Index 2 ⥤ SSet.{0}) : Prop :=
  ∀ {x y : Index 2} (f : x ⟶ y) (s : y ⟶ x), s ≫ f = 𝟙 y → Fibration (Z.map f)

/-- An injectively fibrant diagram has fibrations at operators with sections. -/
theorem hasSectionFibrations_of_isInjectivelyFibrant {Z : Index 2 ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) : HasSectionFibrations Z := fun {x y} f s hs ↦ by
  have : IsSplitMono (Canon.mapSpace.corepMap f) :=
    ⟨⟨⟨Canon.mapSpace.corepMap s, by
      ext e l w
      exact (Category.assoc s f _).symm.trans
        ((congrArg (· ≫ _) hs).trans (Category.id_comp _))⟩⟩⟩
  have := Canon.mapSpace.fibration_precomp (Canon.mapSpace.corepMap f) hZ
  have e : Z.map f = (Canon.mapSpace.evalCorep _ Z).inv ≫
      Canon.mapSpace.precomp (Canon.mapSpace.corepMap f) Z ≫
        (Canon.mapSpace.evalCorep _ Z).hom := by
    rw [Canon.mapSpace.precomp_corepMap, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- The shifted cells of an injectively fibrant diagram have them too. -/
theorem hasSectionFibrations_shift {M : Local.Diagram 2} (hM : Canon.IsInjectivelyFibrant M) :
    HasSectionFibrations (onLevels shiftLevels ⋙ M) := fun f s hs ↦
  hasSectionFibrations_of_isInjectivelyFibrant hM _ ((onLevels shiftLevels).map s)
    (by rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id])

theorem cellMap_comp_eq_id {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    (σ : ⦋a⦌ ⟶ ⦋a'⦌) (σ' : ⦋b⦌ ⟶ ⦋b'⦌) (h : θ ≫ σ = 𝟙 _) (h' : θ' ≫ σ' = 𝟙 _) :
    cellMap r σ σ' ≫ cellMap r θ θ' = 𝟙 _ := by
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  exacts [h, h']

variable (hZ : HasSectionFibrations Z)

include hZ in
theorem fibration_vertex (i : Fin 2) : Fibration (vertex Z r i) :=
  hZ _ (cellMap r (SimplexCategory.σ 0) (𝟙 _)) (cellMap_comp_eq_id _ _ _ _
    (SimplexCategory.isTerminalZero.hom_ext _ _) (Category.comp_id _))

include hZ in
theorem fibration_row (j : Fin 2) : Fibration (row Z r j) :=
  hZ _ (cellMap r (𝟙 _) (SimplexCategory.σ 0)) (cellMap_comp_eq_id _ _ _ _
    (Category.comp_id _) (SimplexCategory.isTerminalZero.hom_ext _ _))

include hZ in
theorem fibration_top : Fibration (top Z r) := by
  have := fibration_vertex (r := r) hZ 1
  have := fibration_row (r := r) hZ 1
  have : Fibration (pullback.snd (vertex Z r 1) (row Z r 0)) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact inferInstanceAs (Fibration (pullback.snd (vertex Z r 1) (row Z r 0) ≫ row Z r 1))

variable [∀ x, SSet.KanComplex (Z.obj x)]

include hZ in
theorem kanComplex_span : SSet.KanComplex (span Z r) :=
  have := fibration_vertex (r := r) hZ 1
  Extension.kanComplex_pullback

variable {φ} (hZ' : HasSectionFibrations Z') [∀ x, SSet.KanComplex (Z'.obj x)]

include hZ hZ' in
/-- **Pairs are invariant under levelwise weak equivalences.** -/
theorem isWeakEquivalence_map (hφ : ∀ x, HigherCat.IsWeakEquivalence (φ.app x)) :
    HigherCat.IsWeakEquivalence (map r φ) := by
  have := fibration_vertex (r := r) hZ 1
  have := fibration_vertex (r := r) hZ' 1
  have h : HigherCat.IsWeakEquivalence (spanMap φ (r := r)) :=
    Extension.isWeakEquivalence_pullback_map (hφ _) (hφ _) (hφ _) (φ.naturality _) (φ.naturality _)
  have := fibration_top (r := r) hZ
  have := fibration_top (r := r) hZ'
  have := kanComplex_span (r := r) hZ
  have := kanComplex_span (r := r) hZ'
  exact Extension.isWeakEquivalence_pullback_map h (hφ _) h (top_spanMap φ) (first_spanMap φ)

end Invariance

/-- The family of pairs along a homotopy of maps. -/
def pairsCylinder : pairs Z r ⊗ Δ[1] ⟶ pairs (Z ⋙ tensorRight (Δ[1] : SSet.{0})) r :=
  mk (fun k ↦ edge Z r k ▷ _) (fun k ↦ square Z r k ▷ _)
    (fun k ↦ (comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ _) (edge_vertex k)).trans (comp_whiskerRight _ _ _)))
    ((comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ _) square_row).trans (comp_whiskerRight _ _ _)))

theorem pairsCylinder_edge (k : Fin 2) :
    pairsCylinder ≫ edge (Z ⋙ tensorRight (Δ[1] : SSet.{0})) r k = edge Z r k ▷ _ :=
  mk_edge _ _ _ _ k

theorem pairsCylinder_square (k : Fin 2) :
    pairsCylinder ≫ square (Z ⋙ tensorRight (Δ[1] : SSet.{0})) r k = square Z r k ▷ _ :=
  mk_square _ _ _ _ k

/-- The end of the cylinder of pairs at an end of a homotopy. -/
theorem cylinder_map_end {Z₁ : Index 2 ⥤ SSet.{0}}
    (H : Z ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Z₁) (a : Z ⟶ Z₁)
    (ι : ∀ A : SSet.{0}, A ⟶ A ⊗ Δ[1]) (hι : ∀ {A B : SSet.{0}} (f : A ⟶ B),
      ι A ≫ f ▷ _ = f ≫ ι B) (ha : ∀ x, ι _ ≫ H.app x = a.app x) :
    ι (pairs Z r) ≫ pairsCylinder ≫ map r H = map r a :=
  hom_ext
    (fun k ↦ by
      rw [Category.assoc, Category.assoc, map_edge, reassoc_of% (pairsCylinder_edge k), map_edge,
        ← ha, reassoc_of% hι])
    fun k ↦ by
      rw [Category.assoc, Category.assoc, map_square, reassoc_of% (pairsCylinder_square k),
        map_square, ← ha, reassoc_of% hι]

variable {X : Index 2 ⥤ SSet.{0}} {G S : X ⟶ Z}

/-- Maps which agree up to a path in an injective replacement carry pairs to one component. -/
theorem π₀_mk_map_eq (hk : ∀ x, SSet.KanComplex (Z.obj x)) (hZ : HasSectionFibrations Z)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (G ≫ Canon.InjectiveReplacement.unit Z)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (S ≫ Canon.InjectiveReplacement.unit Z)))
    (pt : (pairs X r) _⦋0⦌) :
    SSet.π₀.mk ((map r G).app (op ⦋0⦌) pt) = SSet.π₀.mk ((map r S).app (op ⦋0⦌) pt) := by
  let u := Canon.InjectiveReplacement.unit Z
  have hR : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj Z) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant hk
  have : ∀ x, SSet.KanComplex ((Canon.InjectiveReplacement.obj Z).obj x) :=
    fun x ↦ hR.kanComplex_obj x
  have hw : HigherCat.IsWeakEquivalence (map r u) :=
    isWeakEquivalence_map hZ (hasSectionFibrations_of_isInjectivelyFibrant hR) fun x ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ x)
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hR h
  have e := (Canon.IsHomotopic.of_homotopy (pairsCylinder ≫ map r H)
    (cylinder_map_end H (G ≫ u) (fun _ ↦ SSet.ι₀) (fun f ↦ SSet.ι₀_comp f) h₀)
    (cylinder_map_end H (S ≫ u) (fun _ ↦ SSet.ι₁) (fun f ↦ SSet.ι₁_comp f) h₁)).π₀_mk_eq pt
  refine ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hw).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  rw [← map_comp, ← map_comp] at e
  exact e

/-- The map to composable pairs of triangles with squares. -/
def toLax (M : Local.Diagram 2) (r : ℕ) :
    pairs (onLevels shiftLevels ⋙ M) r ⟶ LaxSpan.pairs (labelCells M r) :=
  let c := fun a b ↦ M.map (shiftedCell r a b)
  have e : ∀ {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) (θs : ⦋a' + 1⦌ ⟶ ⦋a + 1⦌),
      shiftUp.map θ = θs → (onLevels shiftLevels ⋙ M).map (cellMap r θ θ') ≫ c a' b' =
        c a b ≫ M.map (cellMap r θs θ') := fun θ θ' θs hθ ↦ by
    subst hθ
    exact (M.map_comp _ _).symm.trans ((congrArg M.map (map_shiftedCell r θ θ')).trans
      (M.map_comp _ _))
  have h₁ : shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = SimplexCategory.δ (1 : Fin 3) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
    fin_cases k <;> rfl
  have h₀ : shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = SimplexCategory.δ (2 : Fin 3) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
    fin_cases k <;> rfl
  have hid : shiftUp.map (𝟙 ⦋0⦌) = 𝟙 ⦋1⦌ := shiftUp.map_id _
  let σ : span (onLevels shiftLevels ⋙ M) r ⟶ LaxSpan.span (labelCells M r) :=
    pullback.map _ _ _ _ (c 1 0) (c 0 1) (c 0 0) (e _ _ _ h₁) (e _ _ _ hid)
  pullback.map _ _ _ _ σ σ (c 0 0)
    ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) (e _ _ _ hid)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _).symm).trans
        (Category.assoc _ _ _)))))
    ((Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) (e _ _ _ h₀)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _).symm).trans
        (Category.assoc _ _ _)))))

/-- Maps of simplicial sets respect components. -/
theorem π₀_mk_app_eq {A B : SSet.{0}} (f : A ⟶ B) {x y : A _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (f.app (op ⦋0⦌) x) = SSet.π₀.mk (f.app (op ⦋0⦌) y) :=
  (SSet.mapπ₀_mk f x).symm.trans ((congrArg (SSet.mapπ₀ f) h).trans (SSet.mapπ₀_mk f y))

/-- **Images of a pair under homotopic maps.** -/
theorem π₀_mk_toLax_eq {M : Local.Diagram 2} (hM : Canon.IsInjectivelyFibrant M)
    {G S : X ⟶ onLevels shiftLevels ⋙ M}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (G ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (S ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))))
    (pt : (pairs X r) _⦋0⦌) :
    SSet.π₀.mk ((toLax M r).app (op ⦋0⦌) ((map r G).app (op ⦋0⦌) pt)) =
      SSet.π₀.mk ((toLax M r).app (op ⦋0⦌) ((map r S).app (op ⦋0⦌) pt)) :=
  @π₀_mk_app_eq _ _ (toLax M r) _ _ (π₀_mk_map_eq (Z := onLevels shiftLevels ⋙ M) (G := G)
    (S := S) (r := r) (fun x ↦ hM.kanComplex_obj ((onLevels shiftLevels).obj x))
    (hasSectionFibrations_shift hM) h pt)

/-! ### The two intervals of a simplex -/

/-- The interval before or after the middle vertex. -/
def piece (r : ℕ) (k : Fin 2) : lineIndex r ⦋2⦌ ⟶ lineIndex r ⦋1⦌ :=
  lineMap r (SimplexCategory.δ (![2, 0] k : Fin 3))

/-- The join of an interval with its first end. -/
def edgeIndex (r : ℕ) : lineIndex r ⦋1⦌ ⟶ joinIndex.obj (Index.mk r (cellIndex 1 0)) :=
  lineMap r (SimplexCategory.σ (0 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌)

/-- The indices of the operators of cells are lines of the maps of joins. -/
theorem joinIndex_cellMap {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    joinIndex.map (cellMap r θ θ') = lineMap r (Codiagonal.joinMap θ θ') :=
  rfl

/-- The maps of lines compose. -/
theorem lineMap_lineMap {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n) :
    lineMap r β ≫ lineMap r α = lineMap r (α ≫ β) :=
  Prod.ext (Category.id_comp _)
    (Quiver.Hom.unop_inj (Codiagonal.lineFunctor.map_comp α β).symm)

/-- At an interval the edge ends where the square begins. -/
theorem edgeIndex_corner :
    edgeIndex r ≫ joinIndex.map (cellMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) =
      squareIndex r ≫ joinIndex.map (cellMap r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
  rw [joinIndex_cellMap, joinIndex_cellMap]
  refine (lineMap_lineMap _ _).trans ((congrArg (lineMap r) ?_).trans (lineMap_lineMap _ _).symm)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ ?_))
  fin_cases p <;> rfl

/-- The first interval ends where the second begins. -/
theorem piece_corner :
    piece r 0 ≫ squareIndex r ≫
        joinIndex.map (cellMap r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) =
      piece r 1 ≫ edgeIndex r ≫
        joinIndex.map (cellMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) := by
  rw [joinIndex_cellMap, joinIndex_cellMap]
  refine (congrArg (piece r 0 ≫ ·) (lineMap_lineMap _ _)).trans ((lineMap_lineMap _ _).trans ?_)
  refine Eq.trans ?_ ((lineMap_lineMap _ _).symm.trans
    (congrArg (piece r 1 ≫ ·) (lineMap_lineMap _ _).symm))
  refine congrArg (lineMap r) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ ?_)))
  fin_cases p <;> rfl

variable (F : Local.Diagram 1)

/-- The pairs of the two intervals. -/
def joinPairs (r : ℕ) : F.obj (lineIndex r ⦋2⦌) ⟶ pairs (joinIndex ⋙ F) r :=
  mk (fun k ↦ F.map (piece r k ≫ edgeIndex r)) (fun k ↦ F.map (piece r k ≫ squareIndex r))
    (fun k ↦ (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map
      ((Category.assoc _ _ _).trans ((congrArg (piece r k ≫ ·) edgeIndex_corner).trans
        (Category.assoc _ _ _).symm))) (F.map_comp _ _)))
    ((F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map ((Category.assoc _ _ _).trans
      (piece_corner.trans (Category.assoc _ _ _).symm))) (F.map_comp _ _)))

@[reassoc]
theorem joinPairs_edge (k : Fin 2) :
    joinPairs F r ≫ edge (joinIndex ⋙ F) r k = F.map (piece r k ≫ edgeIndex r) :=
  mk_edge _ _ _ _ k

@[reassoc]
theorem joinPairs_square (k : Fin 2) :
    joinPairs F r ≫ square (joinIndex ⋙ F) r k = F.map (piece r k ≫ squareIndex r) :=
  mk_square _ _ _ _ k

end FusionFieldTheory.EdgePairs
