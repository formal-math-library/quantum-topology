/-
Triangles of a Segal space whose outer sides lie in a union of components with labelled cells.
-/
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Triangles over labelled edges

Let `D` be a union of path components of a Segal space `X` whose objects and edges are labelled up
to paths.  If the labelled edges have composites in `D`, then every triangle of `X` whose two outer
sides lie in `D` lies in `D`: its sides are joined, as a pair of composable edges, to a pair of
labelled edges, and in a Segal space the triangles are the pairs of composable edges.

## Main results

* `ComparisonTheorems.TCPresentation.exists_labelled_pair`: every pair of composable edges lies in the
  component of a pair of labelled edges.
* `ComparisonTheorems.TCPresentation.mem_range_of_faces`: the triangles over labelled edges.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen

universe u v

namespace ComparisonTheorems.TCPresentation

section Squares

variable {W X Y Z S : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Two points of a homotopy pullback square whose images come from one path component of a
commutative square lie in one component. -/
theorem π₀_mk_eq_of_isHomotopyPullback [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    (h : IsHomotopyPullback a b f g) {p : S ⟶ X} {q : S ⟶ Y} (w : p ≫ f = q ≫ g) {s s' : S _⦋0⦌}
    (hs : SSet.π₀.mk s = SSet.π₀.mk s') {t t' : W _⦋0⦌} (ha : a.app _ t = p.app _ s)
    (hb : b.app _ t = q.app _ s) (ha' : a.app _ t' = p.app _ s') (hb' : b.app _ t' = q.app _ s') :
    SSet.π₀.mk t = SSet.π₀.mk t' := by
  have key : ∀ {t : W _⦋0⦌} {s : S _⦋0⦌}, a.app _ t = p.app _ s → b.app _ t = q.app _ s →
      (hoPullback.lift h.w).app _ t = (hoPullback.lift w).app _ s := fun {t s} ha hb => by
    have e : (SSet.const t : Δ[0] ⟶ W) ≫ hoPullback.lift h.w =
        SSet.const s ≫ hoPullback.lift w := by
      rw [hoPullback.comp_lift, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ (by rw [SSet.const_comp, SSet.const_comp, ha])
        (by rw [SSet.const_comp, SSet.const_comp, hb])
    have e := congrArg SSet.yonedaEquiv e
    rwa [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  refine h.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key ha hb, key ha' hb', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hs]

/-- The pairs of simplices with the same image. -/
def samePairs (f : X ⟶ Z) (g : Y ⟶ Z) : (X ⊗ Y).Subcomplex where
  obj k := {p | f.app k p.1 = g.app k p.2}
  map u p h := by
    have h : f.app _ p.1 = g.app _ p.2 := h
    change f.app _ (X.map u p.1) = g.app _ (Y.map u p.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- The ends of an edge lie in one component. -/
theorem π₀_mk_δ_eq (e : X _⦋1⦌) : SSet.π₀.mk (X.δ 1 e) = SSet.π₀.mk (X.δ 0 e) :=
  SSet.π₀.sound (SSet.Edge.mk e rfl rfl)

end Squares

section

variable {E B : SSet.{u}} {s t : E ⟶ B} [SSet.KanComplex B] [Fibration (lift s t)]

/-- Every pair of composable edges lies in the component of a pair of given edges, when every point
lies in the component of a given one and every edge between two of these can be moved to a given
edge with its ends fixed. -/
theorem exists_samePairs_eq {O : Type v} {o : O → B _⦋0⦌}
    (ho : Function.Surjective fun i => SSet.π₀.mk (o i)) {L : O → O → Set (E _⦋0⦌)}
    (hL : ∀ i j (m : E _⦋0⦌), s.app _ m = o i → t.app _ m = o j → ∃ e : E _⦋1⦌, E.δ 1 e = m ∧
      E.δ 0 e ∈ L i j ∧ s.app _ e = B.σ 0 (o i) ∧ t.app _ e = B.σ 0 (o j))
    (x : (samePairs t s : SSet.{u}) _⦋0⦌) :
    ∃ (i j k : O) (y : (samePairs t s : SSet.{u}) _⦋0⦌), y.1.1 ∈ L i j ∧ y.1.2 ∈ L j k ∧
      SSet.π₀.mk x = SSet.π₀.mk y := by
  have hp : ∀ b : B _⦋0⦌, ∃ (i : O) (e : B _⦋1⦌), B.δ 1 e = b ∧ B.δ 0 e = o i := fun b => by
    obtain ⟨i, hi⟩ := ho (SSet.π₀.mk b)
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq B hi.symm
    exact ⟨i, e.edge, e.src_eq, e.tgt_eq⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := x
  have hxy : t.app _ x = s.app _ y := hxy
  obtain ⟨i, e₀, h₀, h₀'⟩ := hp (s.app _ x)
  obtain ⟨j, e₁, h₁, h₁'⟩ := hp (t.app _ x)
  obtain ⟨k, e₂, h₂, h₂'⟩ := hp (t.app _ y)
  obtain ⟨a, rfl, ha⟩ := FusionFieldTheory.exists_edge_lift (lift s t) (e₀, e₁) x
    (Prod.ext h₀.symm h₁.symm)
  obtain ⟨b, rfl, hb⟩ := FusionFieldTheory.exists_edge_lift (lift s t) (e₁, e₂) y
    (Prod.ext (hxy.symm.trans h₁.symm) h₂.symm)
  have ha₀ : s.app _ a = e₀ := congrArg Prod.fst ha
  have ha₁ : t.app _ a = e₁ := congrArg Prod.snd ha
  have hb₀ : s.app _ b = e₁ := congrArg Prod.fst hb
  have hb₁ : t.app _ b = e₂ := congrArg Prod.snd hb
  obtain ⟨a', ha', hi, ha₀', ha₁'⟩ := hL i j (E.δ 0 a)
    (by rw [SSet.δ_naturality_apply, ha₀, h₀']) (by rw [SSet.δ_naturality_apply, ha₁, h₁'])
  obtain ⟨b', hb', hj, hb₀', hb₁'⟩ := hL j k (E.δ 0 b)
    (by rw [SSet.δ_naturality_apply, hb₀, h₁']) (by rw [SSet.δ_naturality_apply, hb₁, h₂'])
  let P : SSet.{u} := samePairs t s
  let c : P _⦋1⦌ := ⟨(a, b), ha₁.trans hb₀.symm⟩
  let c' : P _⦋1⦌ := ⟨(a', b'), ha₁'.trans hb₀'.symm⟩
  have hc : P.δ 0 c = P.δ 1 c' := Subtype.ext (Prod.ext ha'.symm hb'.symm)
  exact ⟨i, j, k, P.δ 0 c', hi, hj,
    (π₀_mk_δ_eq c).trans ((congrArg SSet.π₀.mk hc).trans (π₀_mk_δ_eq c'))⟩

end

open Canon Canon.MultiSimplicialSpace

section Hom

variable {n : ℕ} {D : MultiSimplicialSpace.{u} (n + 1)}

/-- Every object of the first slice is the degenerate image of an object. -/
theorem exists_objectSimplex_eq (x : D.Simplices 0) :
    ∃ z : D.Object, objectSimplex z (MultiSimplex.zero n) = x := by
  let g : MultiSimplex.zero (n + 1) ⟶ (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n) :=
    fun i => SimplexCategory.const _ _ 0
  have hg : MultiSimplex.toZero _ ≫ g = 𝟙 _ := funext fun i => by
    cases i using Fin.cases <;> exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  refine ⟨(D.map g.op).app _ x, ?_⟩
  change (D.map g.op ≫ D.map (MultiSimplex.toZero _).op).app _ x = x
  rw [← Functor.map_comp, ← op_comp]
  exact (congrArg (fun u => (D.map (Quiver.Hom.op u)).app _ x) hg).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (D.map_id _) _) x)

/-- The simplices of the point on a vertex are degenerate. -/
theorem mem_ofSimplex_one {S : SSet.{u}} {a : S _⦋0⦌} {e : S _⦋1⦌}
    (h : e ∈ (SSet.Subcomplex.ofSimplex a).obj (op ⦋1⦌)) : e = S.σ 0 a := by
  obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => S.map g.op a) (Subsingleton.elim _ _)

variable (hD : MultiSimplicialSpace.HasFibrantEnds D) (kD : ∀ k, SSet.KanComplex (D.obj k))
  {O : Type v} {o : O → D.Object} (ho : Function.Surjective fun i => SSet.π₀.mk (o i))
  {M : O → O → Type v} {β : ∀ {i j}, M i j → (Hom (o i) (o j)).Object}
  (hβ : ∀ i j, Function.Surjective fun m : M i j => SSet.π₀.mk (β m))

include hD kD ho hβ

/-- Every pair of composable edges lies in the component of a pair of labelled edges. -/
theorem exists_labelled_pair (x : (samePairs (D.targetMap.app (op (MultiSimplex.zero n)))
      (D.sourceMap.app (op (MultiSimplex.zero n))) : SSet.{u}) _⦋0⦌) :
    ∃ (i j k : O) (l : M i j) (l' : M j k) (y : (samePairs (D.targetMap.app _)
      (D.sourceMap.app _) : SSet.{u}) _⦋0⦌), y.1.1 = (β l).1 ∧ y.1.2 = (β l').1 ∧
      SSet.π₀.mk x = SSet.π₀.mk y := by
  have := hD (op (MultiSimplex.zero n))
  have : SSet.KanComplex ((D.slice.obj (op ⦋0⦌)).obj (op (MultiSimplex.zero n))) := kD _
  have ho' : Function.Surjective fun i => SSet.π₀.mk (objectSimplex (o i) (MultiSimplex.zero n)) :=
    fun z => by
      obtain ⟨z, rfl⟩ := z.mk_surjective
      obtain ⟨z, rfl⟩ := exists_objectSimplex_eq z
      obtain ⟨i, hi⟩ := ho (SSet.π₀.mk z)
      exact ⟨i, congrArg (SSet.mapπ₀ (D.map (MultiSimplex.toZero _).op)) hi⟩
  obtain ⟨i, j, k, y, ⟨l, hl⟩, ⟨l', hl'⟩, h⟩ := exists_samePairs_eq
    (s := D.sourceMap.app (op (MultiSimplex.zero n))) (t := D.targetMap.app _) ho'
    (L := fun i j => Set.range fun l : M i j => (β l).1) (fun i j m hs ht => by
      let m' : (Hom (o i) (o j)).Object := ⟨m, hs ▸ SSet.Subcomplex.mem_ofSimplex_obj _,
        ht ▸ SSet.Subcomplex.mem_ofSimplex_obj _⟩
      obtain ⟨l, hl⟩ := hβ i j (SSet.π₀.mk m')
      have := kanComplex_hom hD (o i) (o j) (op (MultiSimplex.zero n))
      obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hl.symm
      exact ⟨e.edge.1, congrArg Subtype.val e.src_eq, ⟨l, (congrArg Subtype.val e.tgt_eq).symm⟩,
        mem_ofSimplex_one e.edge.2.1, mem_ofSimplex_one e.edge.2.2⟩) x
  exact ⟨i, j, k, l, l', y, hl.symm, hl'.symm, h⟩

end Hom

section Segal

variable {n : ℕ} {X D : MultiSimplicialSpace.{u} (n + 1)}

/-- In a Segal space the triangles are the pairs of composable edges. -/
theorem isHomotopyPullback_faces (hX : IsNUpleSegal X) : IsHomotopyPullback
    ((X.slice.map (SimplexCategory.δ (2 : Fin 3)).op).app (op (MultiSimplex.zero n)))
    ((X.slice.map (SimplexCategory.δ (0 : Fin 3)).op).app (op (MultiSimplex.zero n)))
    (X.targetMap.app _) (X.sourceMap.app _) := by
  have h := hX 0 (zeroIndex (n + 1))
  have e : sliceFunctor (0 : Fin (n + 1)) (zeroIndex (n + 1)) =
      Prod.sectL SimplexCategory (MultiSimplex.zero n) ⋙ MultiSimplex.cons n :=
    Functor.pi_ext _ _ fun i => by cases i using Fin.cases <;> rfl
  have h : IsSegalSpace ((Prod.sectL SimplexCategory (MultiSimplex.zero n) ⋙
      MultiSimplex.cons n).op ⋙ X) := e ▸ h
  have h := h.2 1 1
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    decide
  have e₀ : SimplexCategory.subinterval (n := 1 + 1) 1 1 (by omega) = SimplexCategory.δ 0 := by
    decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 := by decide
  have e₁' : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  rw [e₂, e₀, e₁, e₁'] at h
  exact h

open CobordismLow.DualLink

/-- A triangle of a Segal space whose outer sides lie in a union of components with labelled cells
lies in it. -/
theorem mem_range_of_faces (hX : IsNUpleSegal X) {i : D ⟶ X}
    (hi : ∀ K, IsComponentInclusion (i.app K)) (hD : MultiSimplicialSpace.HasFibrantEnds D)
    {O : Type v} {o : O → D.Object} (ho : Function.Surjective fun i => SSet.π₀.mk (o i))
    {M : O → O → Type v} {β : ∀ {i j}, M i j → (Hom (o i) (o j)).Object}
    (hβ : ∀ i j, Function.Surjective fun m : M i j => SSet.π₀.mk (β m))
    (hM : ∀ {i j k} (l : M i j) (l' : M j k), ∃ w : D.Simplices 2,
      face 2 w = (β l).1 ∧ face 0 w = (β l').1) {t : X.Simplices 2} {x y : D.Simplices 1}
    (hx : Object.map (sliceMap i _) x = face 2 t) (hy : Object.map (sliceMap i _) y = face 0 t) :
    t ∈ Set.range (Object.map (sliceMap i (op ⦋2⦌))) := by
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.kanComplex_obj 0 K.unop
  have kD : ∀ K, SSet.KanComplex (D.obj K) := fun K => have := kX K; (hi K).kanComplex
  have h := isHomotopyPullback_faces hX
  have nat : ∀ {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (w : D.Simplices b),
      Object.map (X.slice.map f.op) (Object.map (sliceMap i _) w) =
        Object.map (sliceMap i _) (Object.map (D.slice.map f.op) w) := fun f w =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality _) (op ⦋0⦌)) w).symm
  have hxy : (D.targetMap.app (op (MultiSimplex.zero n))).app _ x =
      (D.sourceMap.app (op (MultiSimplex.zero n))).app _ y := by
    refine (hi _).injective _ ?_
    refine (nat (SimplexCategory.δ 0) x).symm.trans (Eq.trans ?_ (nat (SimplexCategory.δ 1) y))
    rw [hx, hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) t
  obtain ⟨j, k, l, m, m', z, hz, hz', hxz⟩ := exists_labelled_pair hD kD ho hβ ⟨(x, y), hxy⟩
  obtain ⟨w, hw, hw'⟩ := hM m m'
  let S : SSet.{u} := samePairs (D.targetMap.app (op (MultiSimplex.zero n))) (D.sourceMap.app _)
  let i₁ := (sliceMap i (op ⦋1⦌)).app (op (MultiSimplex.zero n))
  have hS : ((samePairs (D.targetMap.app (op (MultiSimplex.zero n))) (D.sourceMap.app _)).ι ≫
      fst _ _ ≫ i₁) ≫ X.targetMap.app _ =
        ((samePairs (D.targetMap.app (op (MultiSimplex.zero n))) (D.sourceMap.app _)).ι ≫
          snd _ _ ≫ i₁) ≫ X.sourceMap.app _ := by
    ext k s
    have hn : ∀ f : ⦋0⦌ ⟶ ⦋1⦌, i₁ ≫ (X.slice.map f.op).app _ =
        (D.slice.map f.op).app _ ≫ (sliceMap i (op ⦋0⦌)).app _ := fun f => (i.naturality _).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hn (SimplexCategory.δ 0)) k) s.1.1).trans
      ((congrArg (((sliceMap i (op ⦋0⦌)).app _).app k) s.2).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hn (SimplexCategory.δ 1)) k) s.1.2).symm)
  have : SSet.KanComplex ((X.slice.obj (op ⦋1⦌)).obj (op (MultiSimplex.zero n))) := kX _
  have : SSet.KanComplex ((X.slice.obj (op ⦋0⦌)).obj (op (MultiSimplex.zero n))) := kX _
  have key := π₀_mk_eq_of_isHomotopyPullback h hS hxz (t := t) (t' := Object.map (sliceMap i _) w)
    hx.symm hy.symm ((nat _ w).trans (congrArg _ (hw.trans hz.symm)))
    ((nat _ w).trans (congrArg _ (hw'.trans hz'.symm)))
  exact ((hi _).mem_range_of_π₀_eq key).2 ⟨w, rfl⟩

end Segal

end ComparisonTheorems.TCPresentation
