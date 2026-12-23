/-
The entries that a planar arc diagram induces from the entries of a chain map in one of its
holes commute with the differentials of the Khovanov brackets.
-/
import Canon.Lemmas.BarNatan.WireActEntry
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.MovieOfRel
import Canon.Lemmas.BarNatan.MovieSameCurve
import Canon.Lemmas.BarNatan.MovieSameCurveNat
import Canon.Lemmas.BarNatan.WireAct

/-!
# The entries of a step of a movie commute with the differentials

An elementary string interaction takes place in the hole `0` of a planar arc diagram `D` whose
other holes contain the rest of the diagram.  If the entries `m` of the interaction commute with
the differentials of the brackets of the two local diagrams `L` and `L'`, then the entries
`BarNatan.wireActEntry` that `D` induces commute with the differentials of the brackets of the two
composite diagrams.

The proof conjugates both sides by the product cobordisms along `SameCurve`, which are
isomorphisms and carry the maps of the cube of a composite diagram to the morphisms that `D`
composes from the maps of the cubes of the pieces.  Between the composed smoothings, an edge of
the cube of the composite diagram changes one crossing of one piece.  For a crossing in the
hole `0` the two sides agree because `m` commutes with the differentials and `D` is additive in
the hole `0`.  For a crossing in another hole the two composites agree, the edge signs of the
two composite diagrams differ by the parity of the difference of the heights in the hole `0`,
which is the difference of the numbers of negative crossings of `L'` and `L`, and the sign
`(-1)^(n * h)` of the entries makes up for it.

## Main results

* `BarNatan.ArcDiagram.sameCurveIso`: the smoothing of a composite diagram and the smoothing
  composed from the smoothings of the pieces are isomorphic in `Cob3l`.
* `BarNatan.ArcDiagram.cubeSign_actOrder`: the sign of an edge of the cube of a composite
  diagram in terms of the cube of the piece that contains the crossing.
* `BarNatan.sum_leftTerm_eq_sum_rightTerm`: the two sides agree between the composed
  smoothings.
* `BarNatan.isChainMap_wireActEntry`: the entries induced by `D` commute with the differentials.
-/

open CategoryTheory

namespace BarNatan

/-! ### Sums over the edges at a vertex of a cube -/

section CubeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]

/-- The edges into a vertex `v` come from the vertices `v` with one coordinate changed from `1`
to `0`. -/
theorem isCubeEdge_iff_exists_update_false (b v : ι → Bool) :
    IsCubeEdge b v ↔ ∃ c, v c = true ∧ b = Function.update v c false := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    refine ⟨c, by simp, ?_⟩
    funext i
    by_cases hi : i = c
    · subst hi
      simp [hc]
    · simp [Function.update_of_ne hi]
  · rintro ⟨c, hc, rfl⟩
    have h1 : Function.update v c false c = false := by simp
    have h2 := isCubeEdge_update h1
    have h3 : Function.update (Function.update v c false) c true = v := by
      funext i
      by_cases hi : i = c
      · subst hi
        simp [hc]
      · simp [Function.update_of_ne hi]
    rwa [h3] at h2

/-- A sum over the edges out of a vertex `v` of a cube is a sum over the coordinates in which
`v` has `0`. -/
theorem sum_isCubeEdge_succ (v : ι → Bool) (Φ : (ι → Bool) → M) :
    ∑ b, (if IsCubeEdge v b then Φ b else 0) =
      ∑ c, if v c = false then Φ (Function.update v c true) else 0 := by
  have h1 : ∀ c, (if v c = false then Φ (Function.update v c true) else 0) =
      ∑ b, if v c = false ∧ b = Function.update v c true then Φ b else 0 := by
    intro c
    by_cases hc : v c = false
    · simp [hc]
    · simp [hc]
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : IsCubeEdge v b
  · rw [if_pos hb]
    obtain ⟨c₀, hc₀, rfl⟩ := hb.exists_update
    rw [Finset.sum_eq_single c₀]
    · rw [if_pos ⟨hc₀, rfl⟩]
    · intro c _ hc
      rw [if_neg]
      rintro ⟨hvc, h⟩
      have := congrFun h c
      rw [Function.update_of_ne hc, Function.update_self, hvc] at this
      exact Bool.noConfusion this
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hb]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [if_neg]
    rintro ⟨hvc, rfl⟩
    exact hb (isCubeEdge_update hvc)

/-- A sum over the edges into a vertex `v` of a cube is a sum over the coordinates in which
`v` has `1`. -/
theorem sum_isCubeEdge_pred (v : ι → Bool) (Φ : (ι → Bool) → M) :
    ∑ b, (if IsCubeEdge b v then Φ b else 0) =
      ∑ c, if v c = true then Φ (Function.update v c false) else 0 := by
  have h1 : ∀ c, (if v c = true then Φ (Function.update v c false) else 0) =
      ∑ b, if v c = true ∧ b = Function.update v c false then Φ b else 0 := by
    intro c
    by_cases hc : v c = true
    · simp [hc]
    · simp [hc]
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : IsCubeEdge b v
  · rw [if_pos hb]
    obtain ⟨c₀, hc₀, rfl⟩ := (isCubeEdge_iff_exists_update_false b v).1 hb
    rw [Finset.sum_eq_single c₀]
    · rw [if_pos ⟨hc₀, rfl⟩]
    · intro c _ hc
      rw [if_neg]
      rintro ⟨hvc, h⟩
      have := congrFun h c
      rw [Function.update_of_ne hc, Function.update_self, hvc] at this
      exact Bool.noConfusion this
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hb]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [if_neg]
    rintro ⟨hvc, rfl⟩
    exact hb ((isCubeEdge_iff_exists_update_false _ v).2 ⟨c, hvc, rfl⟩)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : κ → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)]

/-- The vertices of the cube over a disjoint union are the families of vertices. -/
def cubeJoinEquiv : (∀ i, I i → Bool) ≃ ((Σ i, I i) → Bool) where
  toFun := cubeJoin
  invFun := cubeSlice
  left_inv := cubeSlice_cubeJoin
  right_inv := cubeJoin_cubeSlice

/-- A sum over the edges out of an assembled vertex is a sum over the coordinates of the
components in which the vertex has `0`. -/
theorem sum_isCubeEdge_cubeJoin_succ (u : ∀ i, I i → Bool) (Φ : (∀ i, I i → Bool) → M) :
    ∑ t, (if IsCubeEdge (cubeJoin u) (cubeJoin t) then Φ t else 0) =
      ∑ i, ∑ c, if u i c = false then
        Φ (Function.update u i (Function.update (u i) c true)) else 0 := by
  rw [← Equiv.sum_comp (cubeJoinEquiv (I := I)).symm
    (fun t => if IsCubeEdge (cubeJoin u) (cubeJoin t) then Φ t else 0)]
  have h := sum_isCubeEdge_succ (cubeJoin u) (fun s => Φ (cubeSlice s))
  refine Eq.trans h ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← cubeJoin_update]
  rfl

/-- A sum over the edges into an assembled vertex is a sum over the coordinates of the
components in which the vertex has `1`. -/
theorem sum_isCubeEdge_cubeJoin_pred (u : ∀ i, I i → Bool) (Φ : (∀ i, I i → Bool) → M) :
    ∑ t, (if IsCubeEdge (cubeJoin t) (cubeJoin u) then Φ t else 0) =
      ∑ i, ∑ c, if u i c = true then
        Φ (Function.update u i (Function.update (u i) c false)) else 0 := by
  rw [← Equiv.sum_comp (cubeJoinEquiv (I := I)).symm
    (fun t => if IsCubeEdge (cubeJoin t) (cubeJoin u) then Φ t else 0)]
  have h := sum_isCubeEdge_pred (cubeJoin u) (fun s => Φ (cubeSlice s))
  refine Eq.trans h ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  rw [← cubeJoin_update]
  rfl

end CubeSum

/-! ### The states of a composite diagram -/

section State

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))

/-- The state of a composite diagram whose pieces are in given states. -/
def ArcDiagram.joinState (t : ∀ i, (P i).State) : (D.wireAct hD P).State :=
  cubeReindex (D.actCrossingEquiv hD P) (cubeJoin t)

/-- A state of a composite diagram is assembled from the states of its pieces. -/
theorem ArcDiagram.joinState_pieceState (a : (D.wireAct hD P).State) :
    D.joinState hD P (D.pieceState P a) = a := by
  funext c
  exact congrArg a ((D.actCrossingEquiv hD P).apply_symm_apply c)

/-- The states of the pieces in an assembled state. -/
theorem ArcDiagram.pieceState_joinState (t : ∀ i, (P i).State) :
    D.pieceState P (D.joinState hD P t) = t := by
  funext i c
  exact congrArg (cubeJoin t) ((D.actCrossingEquiv hD P).symm_apply_apply ⟨i, c⟩)

/-- The states of a composite diagram are the families of states of its pieces. -/
def ArcDiagram.pieceStateEquiv : (D.wireAct hD P).State ≃ ∀ i, (P i).State where
  toFun := D.pieceState P
  invFun := D.joinState hD P
  left_inv := D.joinState_pieceState hD P
  right_inv := D.pieceState_joinState hD P

/-- A sum over the states of a composite diagram is a sum over the families of states of its
pieces. -/
theorem ArcDiagram.sum_pieceState {M : Type*} [AddCommMonoid M] (F : (∀ i, (P i).State) → M) :
    ∑ a : (D.wireAct hD P).State, F (D.pieceState P a) = ∑ t, F t :=
  Equiv.sum_comp (D.pieceStateEquiv hD P) F

/-- The order of the crossings of the pieces of a composite diagram by their numbers in the
composite diagram. -/
@[instance_reducible]
noncomputable def ArcDiagram.actOrder : LinearOrder (Σ i, Fin (P i).numCrossings) :=
  LinearOrder.lift' (D.actCrossingEquiv hD P) (D.actCrossingEquiv hD P).injective

/-- The edges of the cube of a composite diagram, in terms of the states of the pieces. -/
theorem ArcDiagram.isCubeEdge_iff_pieceState (a b : (D.wireAct hD P).State) :
    IsCubeEdge a b ↔ IsCubeEdge (cubeJoin (D.pieceState P a)) (cubeJoin (D.pieceState P b)) := by
  conv_lhs => rw [← D.joinState_pieceState hD P a, ← D.joinState_pieceState hD P b]
  exact isCubeEdge_cubeReindex _

/-- The signs of the edges of the cube of a composite diagram, in terms of the states of the
pieces. -/
theorem ArcDiagram.cubeSign_eq_pieceState (a b : (D.wireAct hD P).State) :
    cubeSign inferInstance a b =
      cubeSign (D.actOrder hD P) (cubeJoin (D.pieceState P a)) (cubeJoin (D.pieceState P b)) := by
  conv_lhs => rw [← D.joinState_pieceState hD P a, ← D.joinState_pieceState hD P b]
  exact cubeSign_cubeReindex (D.actCrossingEquiv hD P) (D.actOrder hD P) inferInstance
    (fun _ _ => Iff.rfl) _ _

/-- The height of a state of a composite diagram is the sum of the heights of the states of the
pieces. -/
theorem ArcDiagram.cubeHeight_eq_sum_pieceState (a : (D.wireAct hD P).State) :
    cubeHeight a = ∑ i, cubeHeight (D.pieceState P a i) := by
  conv_lhs => rw [← D.joinState_pieceState hD P a]
  exact (cubeHeight_cubeReindex _ _).trans (cubeHeight_cubeJoin _)

/-- The sign of the edge of the cube of a composite diagram that changes a crossing of the
piece `i`: the sign of the edge in the cube of this piece, times `(-1)` to the number of
crossings of the earlier pieces with their `1`-smoothing. -/
theorem ArcDiagram.cubeSign_actOrder (t : ∀ i, (P i).State) (i : Fin d) (c : (P i).Crossing)
    (hc : t i c = false) :
    cubeSign (D.actOrder hD P) (cubeJoin t)
        (cubeJoin (Function.update t i (Function.update (t i) c true))) =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
        cubeSign inferInstance (t i) (Function.update (t i) c true) :=
  cubeSign_cubeJoin (D.actOrder hD P) (fun _ => inferInstance)
    (fun i i' c c' h => show D.actCrossingEquiv hD P ⟨i, c⟩ < D.actCrossingEquiv hD P ⟨i', c'⟩ from
      finSigmaFinEquiv_lt_of_fst_lt (n := fun i => (P i).numCrossings) i i' c c' h)
    (fun i c c' =>
      show D.actCrossingEquiv hD P ⟨i, c⟩ < D.actCrossingEquiv hD P ⟨i, c'⟩ ↔ c < c' from
      (show StrictMono fun c : Fin (P i).numCrossings =>
          finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (P i).numCrossings) from
        fun c c' h => finSigmaFinEquiv_lt_of_snd_lt (n := fun i => (P i).numCrossings)
          i c c' h).lt_iff_lt) t i c hc

end State

/-! ### Auxiliary identities -/

section Aux

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Two signed composites, the last map of the first one being carried across the second
one. -/
theorem zsmul_comp_zsmul_of_comm {W X Y Z Y' Z' : C} (s σ : ℤ) (f : W ⟶ X) (g : X ⟶ Y)
    (i : Y ⟶ Z) (e : Z ⟶ Z') (g' : Y ⟶ Y') (i' : Y' ⟶ Z') (h : i ≫ e = g' ≫ i') :
    (s • (f ≫ g ≫ i)) ≫ (σ • e) = f ≫ ((s * σ) • (g ≫ g')) ≫ i' := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Category.assoc, h]
  rw [mul_comm]

/-- Two signed composites, the first one being carried across the first map of the second
one. -/
theorem zsmul_comp_zsmul_of_comm' {W W' X X' Y Z : C} (σ s : ℤ) (e : W ⟶ W') (f : W' ⟶ X')
    (g : X' ⟶ Y) (i : Y ⟶ Z) (f₀ : W ⟶ X) (g₀ : X ⟶ X') (h : e ≫ f = f₀ ≫ g₀) :
    (σ • e) ≫ (s • (f ≫ g ≫ i)) = f₀ ≫ ((σ * s) • (g₀ ≫ g)) ≫ i := by
  have h' : e ≫ f ≫ g ≫ i = f₀ ≫ g₀ ≫ g ≫ i := by
    rw [← Category.assoc, h, Category.assoc]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Category.assoc, h']
  rw [mul_comm]

/-- An entry of the identity matrix of a cube followed by a map of the cube. -/
theorem cubeDelta_comp_of_eq {ι : Type} [Fintype ι] (X : (ι → Bool) → C) {s t : ι → Bool}
    (h : s = t) {W : C} (e : ∀ r, X r ⟶ W) : cubeDelta X s t ≫ e t = e s := by
  subst h
  rw [cubeDelta_self, Category.id_comp]

/-- A map of a cube followed by an entry of the identity matrix of the cube. -/
theorem comp_cubeDelta_of_eq {ι : Type} [Fintype ι] (X : (ι → Bool) → C) {s t : ι → Bool}
    (h : s = t) {W : C} (e : ∀ r, W ⟶ X r) : e s ≫ cubeDelta X s t = e t := by
  subst h
  rw [cubeDelta_self, Category.comp_id]

end Aux

section Update

/-- A sum over the indices before `j + 1` is the term of `0` plus the sum over the indices
before `j`. -/
theorem sum_filter_lt_succ {d : ℕ} {A : Type*} [AddCommMonoid A] (f : Fin (d + 1) → A)
    (j : Fin d) :
    ∑ l ∈ Finset.univ.filter (· < j.succ), f l =
      f 0 + ∑ l ∈ Finset.univ.filter (· < j), f l.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos, Fin.succ_lt_succ_iff]

/-- Changing a coordinate of a vertex, and then changing it to the value that it had, does
nothing. -/
theorem update_update_of_eq {ι : Type} [DecidableEq ι] (y : ι → Bool) (c : ι) (b b' : Bool)
    (h : y c = b) : Function.update (Function.update y c b') c b = y := by
  rw [Function.update_idem, ← h, Function.update_eq_self]

variable {κ : Type} [DecidableEq κ] {I : κ → Type} [∀ i, DecidableEq (I i)]

/-- Changing a coordinate of a component of a family of vertices to the value that it has does
nothing. -/
theorem update_update_eq_self (w : ∀ i, I i → Bool) (i : κ) (c : I i) (b : Bool)
    (h : w i c = b) : Function.update w i (Function.update (w i) c b) = w := by
  rw [← h, Function.update_eq_self, Function.update_eq_self]

/-- Changing a coordinate of a component of a family of vertices back and forth. -/
theorem update_update_flip (w : ∀ i, I i → Bool) (i : κ) (c : I i) (b b' : Bool)
    (h : w i c = b) :
    Function.update (Function.update w i (Function.update (w i) c b')) i
      (Function.update (Function.update w i (Function.update (w i) c b') i) c b) = w := by
  rw [Function.update_self, Function.update_idem, Function.update_idem]
  exact update_update_eq_self w i c b h

/-- The family `v` is the family `w` with a coordinate changed from `1` to `0` exactly when `w`
is `v` with this coordinate changed from `0` to `1`. -/
theorem update_false_iff_update_true (v w : ∀ i, I i → Bool) (i : κ) (c : I i) :
    (w i c = true ∧ v = Function.update w i (Function.update (w i) c false)) ↔
      (v i c = false ∧ Function.update v i (Function.update (v i) c true) = w) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨by simp, update_update_flip w i c true false h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨by simp, (update_update_flip v i c false true h).symm⟩

/-- Changing a coordinate of a component of a family of vertices from `0` to `1` raises the sum
of the heights of the components by one. -/
theorem sum_cubeHeight_update_true [Fintype κ] [∀ i, Fintype (I i)] (w : ∀ i, I i → Bool)
    (i : κ) (c : I i) (h : w i c = false) :
    ∑ k, cubeHeight (Function.update w i (Function.update (w i) c true) k) =
      ∑ k, cubeHeight (w k) + 1 := by
  rw [← cubeHeight_cubeJoin, ← cubeHeight_cubeJoin, cubeJoin_update]
  exact cubeHeight_update_true h

end Update

/-! ### The product cobordisms along `SameCurve` -/

section SameCurve

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- The smoothing of a composite diagram in a state is isomorphic, in `Cob3l`, to the smoothing
that the arc diagram composes from the smoothings of the pieces: the product cobordisms along
`SameCurve`, in the two directions, are inverse to each other. -/
noncomputable def ArcDiagram.sameCurveIso (s : (D.wireAct hD P).State) :
    Cob3l.of ((D.wireAct hD P).smoothing s) ≅
      Cob3l.of (D.smoothing fun i =>
        (Cob3l.of ((P i).smoothing (D.pieceState P s i))).smoothing) where
  hom := Cob3l.homMk (Cobordism.ofRel (D.SameCurve P ν s))
  inv := Cob3l.homMk (Cobordism.ofRel fun y x => D.SameCurve P ν s x y)
  hom_inv_id := Cobordism.homMk_ofRel_comp_flip _ (D.existsUnique_sameCurve P ν s).1
    (D.existsUnique_sameCurve P ν s).2
  inv_hom_id := Cobordism.homMk_ofRel_flip_comp _ (D.existsUnique_sameCurve P ν s).1
    (D.existsUnique_sameCurve P ν s).2

/-- The product cobordisms along `SameCurve` carry the map of the cube of the composite diagram
between two states to the morphism that the arc diagram composes from the maps of the cubes of
the pieces. -/
theorem ArcDiagram.cubeEdgeMap_comp_sameCurveIso_hom (s t : (D.wireAct hD P).State) :
    (D.wireAct hD P).cubeEdgeMap s t ≫ (D.sameCurveIso hD P ν t).hom =
      (D.sameCurveIso hD P ν s).hom ≫ D.coblMap hD
        (fun i => (P i).cubeEdgeMap (D.pieceState P s i) (D.pieceState P t i)) :=
  D.homMk_cubeCob_comp_sameCurve hD P ν s t

/-- The product cobordisms back along `SameCurve` carry the morphism that the arc diagram
composes from the maps of the cubes of the pieces to the map of the cube of the composite
diagram. -/
theorem ArcDiagram.sameCurveIso_inv_comp_cubeEdgeMap (s t : (D.wireAct hD P).State) :
    (D.sameCurveIso hD P ν s).inv ≫ (D.wireAct hD P).cubeEdgeMap s t =
      D.coblMap hD (fun i => (P i).cubeEdgeMap (D.pieceState P s i) (D.pieceState P t i)) ≫
        (D.sameCurveIso hD P ν t).inv :=
  (comp_inv_eq_inv_comp (D.sameCurveIso hD P ν s) (D.sameCurveIso hD P ν t)
    (D.cubeEdgeMap_comp_sameCurveIso_hom hD P ν s t)).symm

end SameCurve

/-! ### The entries induced by an arc diagram -/

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable) (hO : D.IsOrientedBy (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-! #### The states of the pieces: the hole `0` and the other holes -/

/-- The state of the diagram in the hole `0`, in a family of states of the pieces. -/
def headState (u : ∀ j, (pieces L T j).State) : L.State := u 0

/-- The states of the diagrams in the other holes, in a family of states of the pieces. -/
def tailState (u : ∀ j, (pieces L T j).State) (l : Fin d) : (T l).State := u l.succ

/-- A family of states of the pieces with a new state in the hole `0`. -/
def updateHead (u : ∀ j, (pieces L T j).State) (y : L.State) : ∀ j, (pieces L T j).State :=
  Function.update u 0 y

/-- A family of states of the pieces with a new state in the hole `l + 1`. -/
def updateTail (u : ∀ j, (pieces L T j).State) (l : Fin d) (y : (T l).State) :
    ∀ j, (pieces L T j).State :=
  Function.update u l.succ y

/-- The new state in the hole `0`. -/
theorem headState_updateHead (u : ∀ j, (pieces L T j).State) (y : L.State) :
    headState T (updateHead T u y) = y :=
  Function.update_self (β := fun j => (pieces L T j).State) 0 y u

/-- A new state in the hole `0` does not change the states in the other holes. -/
theorem tailState_updateHead (u : ∀ j, (pieces L T j).State) (y : L.State) :
    tailState T (updateHead T u y) = tailState T u :=
  funext fun l => Function.update_of_ne (β := fun j => (pieces L T j).State)
    (Fin.succ_ne_zero l) y u

/-- A new state in another hole does not change the state in the hole `0`. -/
theorem headState_updateTail (u : ∀ j, (pieces L T j).State) (l : Fin d) (y : (T l).State) :
    headState T (updateTail T u l y) = headState T u :=
  Function.update_of_ne (β := fun j => (pieces L T j).State) (Fin.succ_ne_zero l).symm y u

/-- The states in the other holes, with a new state in one of them. -/
theorem tailState_updateTail (u : ∀ j, (pieces L T j).State) (l : Fin d) (y : (T l).State) :
    tailState T (updateTail T u l y) = Function.update (tailState T u) l y := by
  funext l₂
  by_cases h : l₂ = l
  · subst h
    exact (Function.update_self (β := fun j => (pieces L T j).State) l₂.succ y u).trans
      (Function.update_self (β := fun l => (T l).State) l₂ y (tailState T u)).symm
  · exact (Function.update_of_ne (β := fun j => (pieces L T j).State)
      (fun h' => h (Fin.succ_injective _ h')) y u).trans
      (Function.update_of_ne (β := fun l => (T l).State) h y (tailState T u)).symm

/-- A second new state in the hole `0` replaces the first one. -/
theorem updateHead_updateHead (u : ∀ j, (pieces L T j).State) (y y₂ : L.State) :
    updateHead T (updateHead T u y) y₂ = updateHead T u y₂ :=
  Function.update_idem (β := fun j => (pieces L T j).State) (a := 0) y y₂ u

/-- The state of the hole `0`, put in the hole `0`, changes nothing. -/
theorem updateHead_headState (u : ∀ j, (pieces L T j).State) :
    updateHead T u (headState T u) = u :=
  Function.update_eq_self (β := fun j => (pieces L T j).State) 0 u

/-- A second new state in the hole `l + 1` replaces the first one. -/
theorem updateTail_updateTail (u : ∀ j, (pieces L T j).State) (l : Fin d)
    (y y₂ : (T l).State) : updateTail T (updateTail T u l y) l y₂ = updateTail T u l y₂ :=
  Function.update_idem (β := fun j => (pieces L T j).State) (a := l.succ) y y₂ u

/-- The state of the hole `l + 1`, put in the hole `l + 1`, changes nothing. -/
theorem updateTail_tailState (u : ∀ j, (pieces L T j).State) (l : Fin d) :
    updateTail T u l (tailState T u l) = u :=
  Function.update_eq_self (β := fun j => (pieces L T j).State) l.succ u

/-- The heights of the states of the pieces: the hole `0` and the other holes. -/
theorem sum_cubeHeight_pieces (u : ∀ j, (pieces L T j).State) :
    ∑ j, cubeHeight (u j) = cubeHeight (headState T u) + ∑ l, cubeHeight (tailState T u l) :=
  Fin.sum_univ_succ (fun j => cubeHeight (u j))

/-- A sum over the edges into an assembled vertex of the cube of the pieces. -/
theorem sum_isCubeEdge_pieces_pred {M : Type*} [AddCommMonoid M]
    (u : ∀ j, (pieces L T j).State) (Φ : (∀ j, (pieces L T j).State) → M) :
    ∑ t, (if IsCubeEdge (cubeJoin t) (cubeJoin u) then Φ t else 0) =
      (∑ c, if headState T u c = true then
          Φ (updateHead T u (Function.update (headState T u) c false)) else 0) +
        ∑ l, ∑ c, if tailState T u l c = true then
          Φ (updateTail T u l (Function.update (tailState T u l) c false)) else 0 :=
  (sum_isCubeEdge_cubeJoin_pred u Φ).trans
    (Fin.sum_univ_succ (fun i => ∑ c, if u i c = true then
      Φ (Function.update u i (Function.update (u i) c false)) else 0))

/-- A sum over the edges out of an assembled vertex of the cube of the pieces. -/
theorem sum_isCubeEdge_pieces_succ {M : Type*} [AddCommMonoid M]
    (u : ∀ j, (pieces L T j).State) (Φ : (∀ j, (pieces L T j).State) → M) :
    ∑ t, (if IsCubeEdge (cubeJoin u) (cubeJoin t) then Φ t else 0) =
      (∑ c, if headState T u c = false then
          Φ (updateHead T u (Function.update (headState T u) c true)) else 0) +
        ∑ l, ∑ c, if tailState T u l c = false then
          Φ (updateTail T u l (Function.update (tailState T u l) c true)) else 0 :=
  (sum_isCubeEdge_cubeJoin_succ u Φ).trans
    (Fin.sum_univ_succ (fun i => ∑ c, if u i c = false then
      Φ (Function.update u i (Function.update (u i) c true)) else 0))

/-- The sign of an edge of the cube of the composite diagram that changes a crossing in the
hole `0`. -/
theorem cubeSign_updateHead (u : ∀ j, (pieces L T j).State) (c : L.Crossing)
    (hc : headState T u c = false) :
    cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u)
        (cubeJoin (updateHead T u (Function.update (headState T u) c true))) =
      cubeSign inferInstance (headState T u) (Function.update (headState T u) c true) := by
  have h := D.cubeSign_actOrder hD (pieces L T) u 0 c hc
  have h0 : (Finset.univ.filter (· < (0 : Fin (d + 1)))) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ => Fin.not_lt_zero x
  rw [h0, Finset.sum_empty, pow_zero, one_mul] at h
  exact h

/-- The sign of an edge of the cube of the composite diagram that changes a crossing in the
hole `l + 1`. -/
theorem cubeSign_updateTail (u : ∀ j, (pieces L T j).State) (l : Fin d) (c : (T l).Crossing)
    (hc : tailState T u l c = false) :
    cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u)
        (cubeJoin (updateTail T u l (Function.update (tailState T u l) c true))) =
      (-1) ^ (cubeHeight (headState T u) +
          ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) *
        cubeSign inferInstance (tailState T u l) (Function.update (tailState T u l) c true) := by
  have h := D.cubeSign_actOrder hD (pieces L T) u l.succ c hc
  rw [sum_filter_lt_succ] at h
  exact h

/-! #### The morphisms in the holes -/

/-- The family of morphisms, one in each hole, of an entry of `wireActEntry`: the entry of `m` in
the hole `0` and, in every other hole, the identity if the two states agree there and zero if
not. -/
noncomputable def actFamily (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State) :
    ∀ j, Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L' T j).smoothing (u' j)) :=
  Fin.cases
    (motive := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L' T j).smoothing (u' j)))
    (m (u 0) (u' 0))
    (fun j => cubeDelta (fun v => Cob3l.of ((T j).smoothing v)) (u j.succ) (u' j.succ))

/-- The family of morphisms with a given morphism in the hole `0` and the maps of the cubes of
the other pieces in the other holes. -/
noncomputable def coreFamily (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (f : Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L'.smoothing (headState T u'))) :
    ∀ j, Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L' T j).smoothing (u' j)) :=
  Fin.cases
    (motive := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L' T j).smoothing (u' j)))
    f (fun l => (T l).cubeEdgeMap (tailState T u l) (tailState T u' l))

/-- The family `coreFamily` is its value at the zero morphism with the hole `0` changed. -/
theorem coreFamily_eq_update (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (f : Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L'.smoothing (headState T u'))) :
    coreFamily T u u' f =
      Function.update (β := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
        Cob3l.of ((pieces L' T j).smoothing (u' j))) (coreFamily T u u' 0) 0 f := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact (Function.update_self (β := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L' T j).smoothing (u' j))) 0 f (coreFamily T u u' 0)).symm
  · exact (Function.update_of_ne (β := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L' T j).smoothing (u' j))) (Fin.succ_ne_zero l) f
      (coreFamily T u u' 0)).symm

/-- The morphism that the arc diagram composes from a morphism in the hole `0` and the maps of
the cubes of the other pieces, as an additive map of the morphism in the hole `0`. -/
noncomputable def coreHom (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State) :
    (Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L'.smoothing (headState T u'))) →+
      (Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
        Cob3l.of (D.smoothing fun j =>
          (Cob3l.of ((pieces L' T j).smoothing (u' j))).smoothing)) where
  toFun f := D.coblMap hD (coreFamily T u u' f)
  map_zero' :=
    (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' 0)).trans
      ((D.isSlotAdditive_coblOp hD).map_update_zero (coreFamily T u u' 0) 0)
  map_add' f g :=
    (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' (f + g))).trans
      (((D.isSlotAdditive_coblOp hD) _ _ (coreFamily T u u' 0) 0 f g).trans
        (congrArg₂ (· + ·) (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' f)).symm
          (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' g)).symm))

/-- The morphism composed from an entry of `wireActEntry` followed, hole by hole, by the maps of
the cubes of the pieces: the two states have to agree outside the hole `0`. -/
theorem coblMap_actFamily_comp (u : ∀ j, (pieces L T j).State)
    (t' u' : ∀ j, (pieces L' T j).State) :
    D.coblMap hD (fun j => actFamily m T u t' j ≫ (pieces L' T j).cubeEdgeMap (t' j) (u' j)) =
      if tailState T u = tailState T t' then
        coreHom D hD T u u' (m (headState T u) (headState T t') ≫
          L'.cubeEdgeMap (headState T t') (headState T u'))
      else 0 := by
  by_cases h : tailState T u = tailState T t'
  · rw [if_pos h]
    refine congrArg (D.coblMap hD) (funext fun j => ?_)
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · exact cubeDelta_comp_of_eq (fun v => Cob3l.of ((T l).smoothing v)) (congrFun h l)
        (fun r => (T l).cubeEdgeMap r (tailState T u' l))
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (tailState T u l)
      (tailState T t' l) ≫ (T l).cubeEdgeMap (tailState T t' l) (tailState T u' l) = 0
    rw [cubeDelta_of_ne _ hl, Limits.zero_comp]

/-- The morphism composed from the maps of the cubes of the pieces followed, hole by hole, by
an entry of `wireActEntry`: the two states have to agree outside the hole `0`. -/
theorem coblMap_comp_actFamily (u t : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) :
    D.coblMap hD (fun j => (pieces L T j).cubeEdgeMap (u j) (t j) ≫ actFamily m T t u' j) =
      if tailState T t = tailState T u' then
        coreHom D hD T u u' (L.cubeEdgeMap (headState T u) (headState T t) ≫
          m (headState T t) (headState T u'))
      else 0 := by
  by_cases h : tailState T t = tailState T u'
  · rw [if_pos h]
    refine congrArg (D.coblMap hD) (funext fun j => ?_)
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · exact comp_cubeDelta_of_eq (fun v => Cob3l.of ((T l).smoothing v)) (congrFun h l)
        (fun r => (T l).cubeEdgeMap (tailState T u l) r)
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show (T l).cubeEdgeMap (tailState T u l) (tailState T t l) ≫
      cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (tailState T t l)
        (tailState T u' l) = 0
    rw [cubeDelta_of_ne _ hl, Limits.comp_zero]

/-- The sign `(-1)^(n * h)` of an entry, where `h` is the number of crossings outside the hole
`0` with their `1`-smoothing. -/
def entrySign (n : ℕ) (u : ∀ j, (pieces L T j).State) : ℤ :=
  (-1) ^ (n * ∑ l, cubeHeight (tailState T u l))

/-- The sign of an entry does not depend on the state in the hole `0`. -/
theorem entrySign_updateHead (n : ℕ) (u : ∀ j, (pieces L T j).State) (y : L.State) :
    entrySign T n (updateHead T u y) = entrySign T n u := by
  unfold entrySign
  rw [tailState_updateHead]

/-- The term of the state `t'` in an entry followed by the differential, between the smoothings
composed from the smoothings of the pieces. -/
noncomputable def leftTerm (u : ∀ j, (pieces L T j).State)
    (u' t' : ∀ j, (pieces L' T j).State) :
    Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
      Cob3l.of (D.smoothing fun j =>
        (Cob3l.of ((pieces L' T j).smoothing (u' j))).smoothing) :=
  (entrySign T (L.numNegative + L'.numNegative) u *
      cubeSign (D.actOrder hD (pieces L' T)) (cubeJoin t') (cubeJoin u')) •
    D.coblMap hD (fun j => actFamily m T u t' j ≫ (pieces L' T j).cubeEdgeMap (t' j) (u' j))

/-- The term of the state `t` in the differential followed by an entry, between the smoothings
composed from the smoothings of the pieces. -/
noncomputable def rightTerm (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (t : ∀ j, (pieces L T j).State) :
    Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
      Cob3l.of (D.smoothing fun j =>
        (Cob3l.of ((pieces L' T j).smoothing (u' j))).smoothing) :=
  (cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u) (cubeJoin t) *
      entrySign T (L.numNegative + L'.numNegative) t) •
    D.coblMap hD (fun j => (pieces L T j).cubeEdgeMap (u j) (t j) ≫ actFamily m T t u' j)

/-- A term of the entries followed by the differential vanishes unless the two states agree
outside the hole `0`, and is composed from a morphism in the hole `0`. -/
theorem leftTerm_eq (u : ∀ j, (pieces L T j).State) (u' t' : ∀ j, (pieces L' T j).State) :
    leftTerm D hD m T u u' t' =
      (entrySign T (L.numNegative + L'.numNegative) u *
          cubeSign (D.actOrder hD (pieces L' T)) (cubeJoin t') (cubeJoin u')) •
        if tailState T u = tailState T t' then
          coreHom D hD T u u' (m (headState T u) (headState T t') ≫
            L'.cubeEdgeMap (headState T t') (headState T u'))
        else 0 :=
  congrArg _ (coblMap_actFamily_comp D hD m T u t' u')

/-- A term of the differential followed by the entries vanishes unless the two states agree
outside the hole `0`, and is composed from a morphism in the hole `0`. -/
theorem rightTerm_eq (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (t : ∀ j, (pieces L T j).State) :
    rightTerm D hD m T u u' t =
      (cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u) (cubeJoin t) *
          entrySign T (L.numNegative + L'.numNegative) t) •
        if tailState T t = tailState T u' then
          coreHom D hD T u u' (L.cubeEdgeMap (headState T u) (headState T t) ≫
            m (headState T t) (headState T u'))
        else 0 :=
  congrArg _ (coblMap_comp_actFamily D hD m T u t u')

/-! #### The two sides between the composed smoothings -/

/-- The terms of the states that differ from `u'` at a crossing in the hole `0` add up to the
morphism composed from the entries of `m` followed by the differential of `L'`. -/
theorem sum_leftTerm_updateHead (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (h : tailState T u = tailState T u') :
    ∑ c, (if headState T u' c = true then
        leftTerm D hD m T u u' (updateHead T u' (Function.update (headState T u') c false))
      else 0) =
      entrySign T (L.numNegative + L'.numNegative) u •
        coreHom D hD T u u' (∑ b', m (headState T u) b' ≫
          cubeEdge L'.cubeEdgeMap inferInstance b' (headState T u')) := by
  have h1 : ∑ b', m (headState T u) b' ≫
        cubeEdge L'.cubeEdgeMap inferInstance b' (headState T u') =
      ∑ c, if headState T u' c = true then
        cubeSign inferInstance (Function.update (headState T u') c false) (headState T u') •
          (m (headState T u) (Function.update (headState T u') c false) ≫
            L'.cubeEdgeMap (Function.update (headState T u') c false) (headState T u'))
      else 0 := by
    rw [← sum_isCubeEdge_pred (headState T u') (fun b' =>
      cubeSign inferInstance b' (headState T u') •
        (m (headState T u) b' ≫ L'.cubeEdgeMap b' (headState T u')))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb : IsCubeEdge b' (headState T u')
    · rw [cubeEdge_eq _ _ hb, if_pos hb, Preadditive.comp_zsmul]
    · rw [cubeEdge_eq_zero _ _ hb, if_neg hb, Limits.comp_zero]
  rw [h1, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : headState T u' c = true
  · rw [if_pos hc, if_pos hc, leftTerm_eq, headState_updateHead, tailState_updateHead, if_pos h,
      map_zsmul, smul_smul]
    have hy : headState T (updateHead T u' (Function.update (headState T u') c false)) c =
        false := by
      rw [headState_updateHead, Function.update_self]
    have hs := cubeSign_updateHead D hD T _ c hy
    rw [headState_updateHead, updateHead_updateHead, update_update_of_eq _ c true false hc,
      updateHead_headState] at hs
    rw [hs]
  · rw [if_neg hc, if_neg hc, map_zero, smul_zero]

/-- The terms of the states that differ from `u` at a crossing in the hole `0` add up to the
morphism composed from the differential of `L` followed by the entries of `m`. -/
theorem sum_rightTerm_updateHead (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (h : tailState T u = tailState T u') :
    ∑ c, (if headState T u c = false then
        rightTerm D hD m T u u' (updateHead T u (Function.update (headState T u) c true))
      else 0) =
      entrySign T (L.numNegative + L'.numNegative) u •
        coreHom D hD T u u' (∑ b, cubeEdge L.cubeEdgeMap inferInstance (headState T u) b ≫
          m b (headState T u')) := by
  have h1 : ∑ b, cubeEdge L.cubeEdgeMap inferInstance (headState T u) b ≫
        m b (headState T u') =
      ∑ c, if headState T u c = false then
        cubeSign inferInstance (headState T u) (Function.update (headState T u) c true) •
          (L.cubeEdgeMap (headState T u) (Function.update (headState T u) c true) ≫
            m (Function.update (headState T u) c true) (headState T u'))
      else 0 := by
    rw [← sum_isCubeEdge_succ (headState T u) (fun b =>
      cubeSign inferInstance (headState T u) b •
        (L.cubeEdgeMap (headState T u) b ≫ m b (headState T u')))]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : IsCubeEdge (headState T u) b
    · rw [cubeEdge_eq _ _ hb, if_pos hb, Preadditive.zsmul_comp]
    · rw [cubeEdge_eq_zero _ _ hb, if_neg hb, Limits.zero_comp]
  rw [h1, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : headState T u c = false
  · rw [if_pos hc, if_pos hc, rightTerm_eq, headState_updateHead, tailState_updateHead,
      if_pos h, map_zsmul, smul_smul, entrySign_updateHead, cubeSign_updateHead D hD T u c hc,
      mul_comm]
  · rw [if_neg hc, if_neg hc, map_zero, smul_zero]

/-- The terms of the two sides that change a crossing in the hole `0` have the same sum: there
the entries `m` commute with the differentials. -/
theorem sum_leftTerm_updateHead_eq (hm : IsChainMap L L' m) (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative =
      ∑ j, cubeHeight (u j) + 1 + L'.numNegative) :
    ∑ c, (if headState T u' c = true then
        leftTerm D hD m T u u' (updateHead T u' (Function.update (headState T u') c false))
      else 0) =
      ∑ c, (if headState T u c = false then
        rightTerm D hD m T u u' (updateHead T u (Function.update (headState T u) c true))
      else 0) := by
  by_cases h : tailState T u = tailState T u'
  · rw [sum_leftTerm_updateHead D hD m T u u' h, sum_rightTerm_updateHead D hD m T u u' h]
    rw [sum_cubeHeight_pieces T u', sum_cubeHeight_pieces T u, h] at hh
    refine congrArg _ (congrArg _ ?_)
    have hh' := congrArg (Nat.cast : ℕ → ℤ) hh
    push_cast at hh'
    refine hm ((cubeHeight (headState T u) : ℤ) - L.numNegative) (headState T u) ?_
      (headState T u') ?_
    · rw [cubeLayer, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, le_antisymm (sub_le_iff_le_add.1 le_rfl)
          (le_sub_iff_add_le.1 le_rfl)⟩
    · rw [cubeLayer, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by linarith⟩
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro c _
      rw [rightTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]
    · intro c _
      rw [leftTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]

/-- The terms of the two sides that change a given crossing outside the hole `0` agree. -/
theorem leftTerm_updateTail_eq (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative =
      ∑ j, cubeHeight (u j) + 1 + L'.numNegative) (l : Fin d) (c : (T l).Crossing) :
    (if tailState T u' l c = true then
        leftTerm D hD m T u u' (updateTail T u' l (Function.update (tailState T u' l) c false))
      else 0) =
      if tailState T u l c = false then
        rightTerm D hD m T u u' (updateTail T u l (Function.update (tailState T u l) c true))
      else 0 := by
  have hO : L.HasComposedArcs := fun s q => L.planar.smoothing_pair _ q
  have hO' : L'.HasComposedArcs := fun s q => L'.planar.smoothing_pair _ q
  have key := update_false_iff_update_true (tailState T u) (tailState T u') l c
  have eL : leftTerm D hD m T u u'
        (updateTail T u' l (Function.update (tailState T u' l) c false)) =
      (entrySign T (L.numNegative + L'.numNegative) u *
        cubeSign (D.actOrder hD (pieces L' T))
          (cubeJoin (updateTail T u' l (Function.update (tailState T u' l) c false)))
          (cubeJoin u')) •
        if tailState T u =
            Function.update (tailState T u') l (Function.update (tailState T u' l) c false) then
          coreHom D hD T u u' (m (headState T u) (headState T u')) else 0 := by
    rw [leftTerm_eq, tailState_updateTail, headState_updateTail, L'.cubeEdgeMap_self hO',
      Category.comp_id]
  have eR : rightTerm D hD m T u u'
        (updateTail T u l (Function.update (tailState T u l) c true)) =
      (cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u)
          (cubeJoin (updateTail T u l (Function.update (tailState T u l) c true))) *
        entrySign T (L.numNegative + L'.numNegative)
          (updateTail T u l (Function.update (tailState T u l) c true))) •
        if Function.update (tailState T u) l (Function.update (tailState T u l) c true) =
            tailState T u' then
          coreHom D hD T u u' (m (headState T u) (headState T u')) else 0 := by
    rw [rightTerm_eq, tailState_updateTail, headState_updateTail, L.cubeEdgeMap_self hO,
      Category.id_comp]
  by_cases hA : tailState T u' l c = true ∧ tailState T u =
      Function.update (tailState T u') l (Function.update (tailState T u' l) c false)
  · have hB := key.1 hA
    rw [if_pos hA.1, if_pos hB.1, eL, eR, if_pos hA.2, if_pos hB.2]
    congr 1
    have hsR := cubeSign_updateTail D hD T u l c hB.1
    have htail : tailState T (updateTail T u' l
        (Function.update (tailState T u' l) c false)) = tailState T u := by
      rw [tailState_updateTail]
      exact hA.2.symm
    have hc' : tailState T (updateTail T u' l
        (Function.update (tailState T u' l) c false)) l c = false := by
      rw [htail]
      exact hB.1
    have hsL := cubeSign_updateTail D hD T _ l c hc'
    have hv' : Function.update (tailState T u l) c true = tailState T u' l := by
      have := congrFun hB.2 l
      rwa [Function.update_self] at this
    have hfam : updateTail T (updateTail T u' l (Function.update (tailState T u' l) c false)) l
        (Function.update (tailState T u l) c true) = u' := by
      rw [updateTail_updateTail, hv', updateTail_tailState]
    rw [htail, headState_updateTail, hfam] at hsL
    have hS : ∑ k, cubeHeight (tailState T u' k) = ∑ k, cubeHeight (tailState T u k) + 1 := by
      rw [← hB.2]
      exact sum_cubeHeight_update_true (tailState T u) l c hB.1
    have hsgn : entrySign T (L.numNegative + L'.numNegative)
          (updateTail T u l (Function.update (tailState T u l) c true)) =
        entrySign T (L.numNegative + L'.numNegative) u *
          (-1) ^ (L.numNegative + L'.numNegative) := by
      unfold entrySign
      rw [tailState_updateTail, hB.2, hS, mul_add, pow_add, mul_one]
    rw [sum_cubeHeight_pieces T u', sum_cubeHeight_pieces T u, hS] at hh
    have hpar : (-1 : ℤ) ^ (cubeHeight (headState T u') +
          ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) =
        (-1) ^ (cubeHeight (headState T u) +
          ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) *
          (-1) ^ (L.numNegative + L'.numNegative) := by
      rw [← pow_add]
      have e : cubeHeight (headState T u) +
            ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂) +
            (L.numNegative + L'.numNegative) =
          cubeHeight (headState T u') +
            ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂) +
            2 * L.numNegative := by
        omega
      rw [e, pow_add _ _ (2 * L.numNegative), pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hsL, hsR, hsgn, hpar]
    ring
  · have zL : (if tailState T u' l c = true then
          leftTerm D hD m T u u'
            (updateTail T u' l (Function.update (tailState T u' l) c false))
        else 0) = 0 := by
      by_cases h1 : tailState T u' l c = true
      · rw [if_pos h1, eL, if_neg (fun h2 => hA ⟨h1, h2⟩), smul_zero]
      · rw [if_neg h1]
    have zR : (if tailState T u l c = false then
          rightTerm D hD m T u u'
            (updateTail T u l (Function.update (tailState T u l) c true))
        else 0) = 0 := by
      by_cases h1 : tailState T u l c = false
      · rw [if_pos h1, eR, if_neg (fun h2 => hA (key.2 ⟨h1, h2⟩)), smul_zero]
      · rw [if_neg h1]
    rw [zL, zR]

/-- Between the smoothings composed from the smoothings of the pieces, the entries followed by
the differential and the differential followed by the entries have the same sum. -/
theorem sum_leftTerm_eq_sum_rightTerm (hm : IsChainMap L L' m)
    (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative =
      ∑ j, cubeHeight (u j) + 1 + L'.numNegative) :
    ∑ t', (if IsCubeEdge (cubeJoin t') (cubeJoin u') then leftTerm D hD m T u u' t' else 0) =
      ∑ t, (if IsCubeEdge (cubeJoin u) (cubeJoin t) then rightTerm D hD m T u u' t else 0) := by
  rw [sum_isCubeEdge_pieces_pred T u' (leftTerm D hD m T u u'),
    sum_isCubeEdge_pieces_succ T u (rightTerm D hD m T u u')]
  exact congrArg₂ (· + ·) (sum_leftTerm_updateHead_eq D hD m T hm u u' hh)
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ =>
      leftTerm_updateTail_eq D hD m T u u' hh l c)

/-! #### The entries and the differentials -/

variable
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- An entry of `wireActEntry`: the morphism composed from the entry in the hole `0`, between the
isomorphisms along `SameCurve`, with its sign. -/
theorem wireActEntry_eq (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State) :
    wireActEntry D hD m T ν ν' a a' =
      entrySign T (L.numNegative + L'.numNegative) (D.pieceState (pieces L T) a) •
        ((D.sameCurveIso hD (pieces L T) ν a).hom ≫
          D.coblMap hD (actFamily m T (D.pieceState (pieces L T) a)
            (D.pieceState (pieces L' T) a')) ≫
          (D.sameCurveIso hD (pieces L' T) ν' a').inv) :=
  rfl

/-- An entry followed by a signed edge map of the cube of the second composite diagram, between
the smoothings composed from the smoothings of the pieces. -/
theorem wireActEntry_comp_cubeEdge (a : (D.wireAct hD (pieces L T)).State)
    (b' a' : (D.wireAct hD (pieces L' T)).State) :
    wireActEntry D hD m T ν ν' a b' ≫
        cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a' =
      (D.sameCurveIso hD (pieces L T) ν a).hom ≫
        (if IsCubeEdge (cubeJoin (D.pieceState (pieces L' T) b'))
            (cubeJoin (D.pieceState (pieces L' T) a')) then
          leftTerm D hD m T (D.pieceState (pieces L T) a) (D.pieceState (pieces L' T) a')
            (D.pieceState (pieces L' T) b')
        else 0) ≫
        (D.sameCurveIso hD (pieces L' T) ν' a').inv := by
  by_cases h : IsCubeEdge b' a'
  · rw [cubeEdge_eq _ _ h, if_pos ((D.isCubeEdge_iff_pieceState hD (pieces L' T) b' a').1 h),
      wireActEntry_eq D hD m T, D.cubeSign_eq_pieceState hD (pieces L' T) b' a']
    refine (zsmul_comp_zsmul_of_comm _ _ _ _ _ _ _ _
      (D.sameCurveIso_inv_comp_cubeEdgeMap hD (pieces L' T) ν'
        b' a')).trans ?_
    rw [← D.coblMap_comp hD]
    rfl
  · rw [cubeEdge_eq_zero _ _ h,
      if_neg (fun h' => h ((D.isCubeEdge_iff_pieceState hD (pieces L' T) b' a').2 h')),
      Limits.comp_zero, Limits.zero_comp, Limits.comp_zero]

/-- A signed edge map of the cube of the first composite diagram followed by an entry, between
the smoothings composed from the smoothings of the pieces. -/
theorem cubeEdge_comp_wireActEntry (a b : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State) :
    cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
        wireActEntry D hD m T ν ν' b a' =
      (D.sameCurveIso hD (pieces L T) ν a).hom ≫
        (if IsCubeEdge (cubeJoin (D.pieceState (pieces L T) a))
            (cubeJoin (D.pieceState (pieces L T) b)) then
          rightTerm D hD m T (D.pieceState (pieces L T) a) (D.pieceState (pieces L' T) a')
            (D.pieceState (pieces L T) b)
        else 0) ≫
        (D.sameCurveIso hD (pieces L' T) ν' a').inv := by
  by_cases h : IsCubeEdge a b
  · rw [cubeEdge_eq _ _ h, if_pos ((D.isCubeEdge_iff_pieceState hD (pieces L T) a b).1 h),
      wireActEntry_eq D hD m T, D.cubeSign_eq_pieceState hD (pieces L T) a b]
    refine (zsmul_comp_zsmul_of_comm' _ _ _ _ _ _ _ _
      (D.cubeEdgeMap_comp_sameCurveIso_hom hD (pieces L T) ν
        a b)).trans ?_
    rw [← D.coblMap_comp hD]
    rfl
  · rw [cubeEdge_eq_zero _ _ h,
      if_neg (fun h' => h ((D.isCubeEdge_iff_pieceState hD (pieces L T) a b).2 h')),
      Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]

/-- The entries commute with the differentials, between two states of which the second is one
degree higher. -/
theorem sum_wireActEntry_comp_cubeEdge (hm : IsChainMap L L' m)
    (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (hh : cubeHeight a' + L.numNegative = cubeHeight a + 1 + L'.numNegative) :
    ∑ b', wireActEntry D hD m T ν ν' a b' ≫
        cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a' =
      ∑ b, cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
        wireActEntry D hD m T ν ν' b a' := by
  rw [Finset.sum_congr rfl fun b' _ => wireActEntry_comp_cubeEdge D hD m T ν ν' a b' a',
    Finset.sum_congr rfl fun b _ => cubeEdge_comp_wireActEntry D hD m T ν ν' a b a',
    ← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Preadditive.sum_comp]
  rw [D.cubeHeight_eq_sum_pieceState, D.cubeHeight_eq_sum_pieceState] at hh
  have h := sum_leftTerm_eq_sum_rightTerm D hD m T hm (D.pieceState (pieces L T) a)
    (D.pieceState (pieces L' T) a') hh
  rw [← D.sum_pieceState hD (pieces L' T), ← D.sum_pieceState hD (pieces L T)] at h
  exact congrArg _ (congrArg (· ≫ _) h)

include hO in
/-- If the entries `m` between the smoothings of `L` and `L'` commute with the differentials,
so do the entries that `D` induces between the composite diagrams. -/
theorem isChainMap_wireActEntry (hm : IsChainMap L L' m) :
    IsChainMap (D.wireActOriented hD hO (withActive L T))
      (D.wireActOriented hD hO (withActive L' T)) (wireActEntry D hD m T ν ν') := by
  intro j a ha a' ha'
  have n1 : (D.wireActOriented hD hO (withActive L T)).numNegative =
      L.numNegative + ∑ l, (T l).numNegative :=
    (D.numNegative_wireActOriented hD hO (withActive L T)).trans
      (Fin.sum_univ_succ (fun i => (withActive L T i).numNegative))
  have n2 : (D.wireActOriented hD hO (withActive L' T)).numNegative =
      L'.numNegative + ∑ l, (T l).numNegative :=
    (D.numNegative_wireActOriented hD hO (withActive L' T)).trans
      (Fin.sum_univ_succ (fun i => (withActive L' T i).numNegative))
  have h1 : ((cubeHeight (ι := (D.wireAct hD (pieces L T)).Crossing) a : ℕ) : ℤ) =
      j + (D.wireActOriented hD hO (withActive L T)).numNegative := (Finset.mem_filter.1 ha).2
  have h2 : ((cubeHeight (ι := (D.wireAct hD (pieces L' T)).Crossing) a' : ℕ) : ℤ) =
      j + 1 + (D.wireActOriented hD hO (withActive L' T)).numNegative := (Finset.mem_filter.1 ha').2
  rw [n1] at h1
  rw [n2] at h2
  push_cast at h1 h2
  refine sum_wireActEntry_comp_cubeEdge D hD m T ν ν' hm a a' ?_
  omega

end Act

end BarNatan
