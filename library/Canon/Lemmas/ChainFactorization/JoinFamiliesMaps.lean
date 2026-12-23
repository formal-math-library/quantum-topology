import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.ChainFactorization.NerveMapsOver

/-!
# Maps to families in a join-semilattice

A map to the nerve of finite families of elements of a preorder is determined by its image in
pointed finite sets and its values on vertices, and a map exists as soon as the values are
monotone.  So the simplicial sets of maps over a fixed map to pointed finite sets are
ordered sets, and their final objects are their greatest elements.

## Main results

* `ChainFactorization.JoinFam.hom_ext`, `ChainFactorization.JoinFam.liftMap`.
* `ChainFactorization.JoinFam.isHomTerminal_iff_forall_le`: the final objects of the simplicial sets
  of such maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat
  InfinityCat.JoinFam

noncomputable section

namespace ChainFactorization

namespace JoinFam

variable {L : Type u} [Preorder L] {A T : SSet.{u}}

/-- The family at a vertex of the nerve. -/
def vertexFam (x : (nerve (JoinFam L)) _⦋0⦌) : JoinFam L :=
  (x : ComposableArrows (JoinFam L) 0).obj 0

/-- The `i`-th vertex of a simplex of the nerve. -/
theorem vertexFam_app (F : A ⟶ nerve (JoinFam L)) {Δ : SimplexCategoryᵒᵖ} (p : A.obj Δ)
    (i : Fin (Δ.unop.len + 1)) :
    vertexFam (F.app _ (A.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op p)) =
      (F.app _ p : ComposableArrows (JoinFam L) Δ.unop.len).obj i := by
  unfold vertexFam
  rw [NatTrans.naturality_apply F]
  rfl

/-- Two maps over the same map to pointed finite sets that agree on vertices are equal. -/
theorem hom_ext {F G : A ⟶ nerve (JoinFam L)} (h : F ≫ proj L = G ≫ proj L)
    (hv : ∀ a, F.app (op ⦋0⦌) a = G.app _ a) : F = G :=
  NerveOver.hom_ext (index L) h hv

/-- A simplex of pointed finite sets with monotone values at its vertices, as a simplex of
families. -/
def liftSimplex {m : ℕ} (α : ComposableArrows FinPtd.{u} m) (mem : Fin (m + 1) → ℕ → L)
    (h : ∀ (i j : Fin (m + 1)) (f : i ⟶ j) (a : Fin (α.obj i).card) (b : Fin (α.obj j).card),
      α.map f a = some b → mem i a ≤ mem j b) :
    ComposableArrows (JoinFam L) m where
  obj i := ⟨(α.obj i).card, fun a => mem i a⟩
  map {i j} f := ⟨α.map f, fun a b hab => h i j f a b hab⟩
  map_id i := Subtype.ext (α.map_id i)
  map_comp f g := Subtype.ext (α.map_comp f g)

/-- The values at the vertices of a simplex. -/
def vertexValues (mem : A _⦋0⦌ → ℕ → L) {Δ : SimplexCategoryᵒᵖ} (p : A.obj Δ) :
    Fin (Δ.unop.len + 1) → ℕ → L :=
  fun i => mem (A.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op p)

omit [Preorder L] in
/-- The values at the vertices of a face. -/
theorem vertexValues_map (mem : A _⦋0⦌ → ℕ → L) {Δ Δ' : SimplexCategoryᵒᵖ} (g : Δ ⟶ Δ')
    (p : A.obj Δ) (i : Fin (Δ'.unop.len + 1)) :
    vertexValues mem (A.map g p) i = vertexValues mem p (g.unop.toOrderHom i) := by
  unfold vertexValues
  rw [← Functor.map_comp_apply]
  rfl

/-- The map of families with given values on vertices, over a map to pointed finite sets along
which the values are monotone. -/
def liftMap (π : A ⟶ NFin.{u}) (mem : A _⦋0⦌ → ℕ → L)
    (h : ∀ {Δ : SimplexCategoryᵒᵖ} (p : A.obj Δ) (i j : Fin (Δ.unop.len + 1)) (f : i ⟶ j)
      (a : Fin ((π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card)
      (b : Fin ((π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).obj j).card),
      (π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).map f a = some b →
        vertexValues mem p i a ≤ vertexValues mem p j b) : A ⟶ nerve (JoinFam L) where
  app Δ := ↾fun p => liftSimplex (π.app Δ p) (vertexValues mem p) (h p)
  naturality Δ Δ' g := by
    ext p
    have key : ∀ {α β : ComposableArrows FinPtd.{u} Δ'.unop.len}
        {v v' : Fin (Δ'.unop.len + 1) → ℕ → L} (hv) (hv'),
        α = β → v = v' → liftSimplex α v hv = liftSimplex β v' hv' := by
      rintro α β v v' hv hv' rfl rfl
      rfl
    exact key (α := π.app Δ' (A.map g p))
      (β := ((π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).whiskerLeft
        (SimplexCategory.toCat.map g.unop).toFunctor))
      (v' := fun i => vertexValues mem p (g.unop.toOrderHom i))
      (h (A.map g p)) (fun i j f => h p _ _ _)
      (NatTrans.naturality_apply π g p) (funext (vertexValues_map mem g p))

/-- The lift lies over the given map. -/
theorem liftMap_comp_proj (π : A ⟶ NFin.{u}) (mem : A _⦋0⦌ → ℕ → L) (h) :
    liftMap π mem h ≫ proj L = π :=
  rfl

/-- The value of the lift at a vertex. -/
theorem vertexFam_liftMap (π : A ⟶ NFin.{u}) (mem : A _⦋0⦌ → ℕ → L) (h) (a : A _⦋0⦌) :
    vertexFam ((liftMap π mem h).app _ a) =
      ⟨((π.app _ a : ComposableArrows FinPtd.{u} 0).obj 0).card, fun i => mem a i⟩ := by
  change (⟨_, fun i => vertexValues mem a 0 i⟩ : JoinFam L) = _
  unfold vertexValues
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  simp only [unop_op, h0, op_id, Functor.map_id_apply]

/-- The values of a family, extended by a default. -/
def memOr (X : JoinFam L) (c : L) (n : ℕ) : L :=
  if h : n < X.card then X.mem ⟨n, h⟩ else c

omit [Preorder L] in
/-- Families of the same size with the same values are equal. -/
theorem ext_memOr {P Q : JoinFam L} {m : ℕ} (hP : P.card = m) (hQ : Q.card = m) (c : L)
    (h : ∀ j : Fin m, memOr P c j = memOr Q c j) : P = Q := by
  obtain ⟨n, x⟩ := P
  obtain ⟨n', y⟩ := Q
  obtain rfl : n = m := hP
  obtain rfl : n' = n := hQ
  exact congrArg (JoinFam.mk _) (funext fun j =>
    (dif_pos j.2).symm.trans ((h j).trans (dif_pos j.2)))

/-- A vertex of a simplicial set of maps is the map that it stands for. -/
theorem symm_injective {V : SSet.{u}} {v w : ((ihom A).obj V) _⦋0⦌}
    (h : (homVertexEquiv A V).symm v = (homVertexEquiv A V).symm w) : v = w :=
  (homVertexEquiv A V).symm.injective h

/-- The map that a constant map to a simplicial set of maps stands for. -/
theorem uncurry_const {V : SSet.{u}} (G : A ⟶ V) :
    MonoidalClosed.uncurry (SSet.const (homVertexEquiv A V G) : T ⟶ (ihom A).obj V) =
      fst A T ≫ G := by
  have h : (SSet.const (homVertexEquiv A V G) : T ⟶ (ihom A).obj V) =
      toUnit T ≫ (unitHomEquiv _).symm (homVertexEquiv A V G) := by
    ext Δ t
    rfl
  rw [h, MonoidalClosed.uncurry_natural_left]
  have h' : MonoidalClosed.uncurry' ((unitHomEquiv _).symm (homVertexEquiv A V G)) = G :=
    (homVertexEquiv A V).symm_apply_apply G
  conv_rhs => rw [← h']
  rw [MonoidalClosed.uncurry', ← Category.assoc (fst A T)]
  refine congrArg (· ≫ _) ?_
  ext Δ x <;> rfl

section Over

variable {π : A ⟶ NFin.{u}} {Q : ((ihom A).obj (nerve (JoinFam L))).Subcomplex}
  (hQ : Q ≤ fibre ((ihom A).map (proj L)) (homVertexEquiv A NFin.{u} π))

include hQ

/-- The vertices of such a simplicial set stand for maps over the given one. -/
theorem symm_comp_proj (v : (Q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv A _).symm v.1 ≫ proj L = π := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (hQ _ v.2)
  have h0 : φ = 𝟙 _ := Subsingleton.elim _ _
  rw [h0, op_id, Functor.map_id_apply] at hφ
  exact (congrArg (homVertexEquiv A NFin.{u}).symm hφ).symm.trans
    ((homVertexEquiv A NFin.{u}).symm_apply_apply π)

/-- Maps to such a simplicial set lie over the given map. -/
theorem uncurry_comp_proj (F : T ⟶ (Q : SSet.{u})) :
    MonoidalClosed.uncurry (F ≫ Q.ι) ≫ proj L =
      MonoidalClosed.uncurry (SSet.const (homVertexEquiv A NFin.{u} π) :
        T ⟶ (ihom A).obj NFin.{u}) :=
  NerveOver.uncurry_comp_proj (index L) hQ F

/-- A simplicial set of maps over a fixed map is separated by its vertices. -/
theorem vertexSeparated : SSet.NerveLimit.VertexSeparated (Q : SSet.{u}) :=
  NerveOver.vertexSeparated (index L) hQ

/-- The values of the vertices along an edge increase. -/
theorem le_of_edge (E : Δ[1] ⟶ (Q : SSet.{u})) (a : A _⦋0⦌) (m : ℕ) (c : L)
    (hm : m < (vertexFam (((homVertexEquiv A _).symm
      (E.app _ (SSet.InitialVertex.V 0)).1).app _ a)).card) :
    memOr (vertexFam (((homVertexEquiv A _).symm
        (E.app _ (SSet.InitialVertex.V 0)).1).app _ a)) c m ≤
      memOr (vertexFam (((homVertexEquiv A _).symm
        (E.app _ (SSet.InitialVertex.V 1)).1).app _ a)) c m := by
  let p : (A ⊗ (Δ[1] : SSet.{u})) _⦋1⦌ :=
    (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, stdSimplex.objEquiv.symm (𝟙 _))
  let x : ComposableArrows (JoinFam L) 1 := (MonoidalClosed.uncurry (E ≫ Q.ι)).app _ p
  have hv : ∀ i : Fin 2, (A ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op p =
      (a, SSet.InitialVertex.V i) := fun i => by
    refine Prod.ext ?_ ?_
    · change A.map _ (A.map _ a) = a
      rw [← Functor.map_comp_apply, ← op_comp]
      have : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ :=
        Subsingleton.elim _ _
      rw [this, op_id, Functor.map_id_apply]
    · exact stdSimplex.objEquiv.injective (by ext; rfl)
  have hx : ∀ i : Fin 2, vertexFam (((homVertexEquiv A _).symm
      (E.app _ (SSet.InitialVertex.V i)).1).app _ a) = x.obj i := fun i => by
    rw [show (E.app _ (SSet.InitialVertex.V i)).1 = (E ≫ Q.ι).app _ (SSet.InitialVertex.V i)
      from rfl, symm_app_apply, ← hv i]
    exact vertexFam_app _ p i
  have hp : x ⋙ index L = (NFin.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (π.app _ a) :=
    ((congrArg (fun φ => φ.app _ p) (uncurry_comp_proj hQ E)).trans
      (congrArg (fun φ => φ.app _ p) (uncurry_const π))).trans
      (NatTrans.naturality_apply π _ a)
  have h01 : (0 : Fin 2) ≤ 1 := Fin.zero_le _
  have hm0 : m < (x.obj 0).card := (congrArg JoinFam.card (hx 0)) ▸ hm
  have hcard : (x.obj 0).card = (x.obj 1).card :=
    (congrArg (fun y : ComposableArrows FinPtd.{u} 1 => (y.obj 0).card) hp).trans
      (congrArg (fun y : ComposableArrows FinPtd.{u} 1 => (y.obj 1).card) hp).symm
  have gen : ∀ (v : NFin.{u} _⦋0⦌) (y : ComposableArrows FinPtd.{u} 1),
      y = (NFin.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v →
      ∀ (i : Fin (y.obj 0).card) (h : (y.obj 0).card = (y.obj 1).card),
        y.map (homOfLE h01) i = some (Fin.cast h i) := by
    rintro v y rfl i h
    exact (congrFun ((v : ComposableArrows FinPtd.{u} 0).map_id 0) i).trans rfl
  have key : (x.map (homOfLE h01)).1 ⟨m, hm0⟩ = some ⟨m, hcard ▸ hm0⟩ :=
    gen _ (x ⋙ index L) hp ⟨m, hm0⟩ hcard
  rw [hx 0, hx 1, memOr, memOr, dif_pos hm0, dif_pos (hcard ▸ hm0 : m < (x.obj 1).card)]
  exact (x.map (homOfLE h01)).2 _ _ key

omit hQ

/-- The values on vertices of a map over `π` increase along the pointed maps under a simplex. -/
theorem memOr_le (F : A ⟶ nerve (JoinFam L)) (hF : F ≫ proj L = π) (c : L)
    {Δ : SimplexCategoryᵒᵖ} (p : A.obj Δ) (i j : Fin (Δ.unop.len + 1)) (f : i ⟶ j)
    (a : Fin ((π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card)
    (b : Fin ((π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).obj j).card)
    (h : (π.app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).map f a = some b) :
    vertexValues (fun v => memOr (vertexFam (F.app _ v)) c) p i a ≤
      vertexValues (fun v => memOr (vertexFam (F.app _ v)) c) p j b := by
  subst hF
  unfold vertexValues
  simp only [vertexFam_app]
  let x : ComposableArrows (JoinFam L) Δ.unop.len := F.app Δ p
  have e1 : memOr (x.obj i) c a = (x.obj i).mem a := dif_pos a.2
  have e2 : memOr (x.obj j) c b = (x.obj j).mem b := dif_pos b.2
  exact le_of_eq_of_le e1 (le_of_le_of_eq ((x.map f).2 _ _ h) e2.symm)

/-- The values of the map of a vertex. -/
def valueAt (v : ((ihom A).obj (nerve (JoinFam L))) _⦋0⦌) (a : A _⦋0⦌) : JoinFam L :=
  vertexFam (((homVertexEquiv A _).symm v).app _ a)

/-- A map over `π` and one of at least its values give an edge of maps over `π`. -/
theorem exists_edgeMap (v w : ((ihom A).obj (nerve (JoinFam L))) _⦋0⦌)
    (hv : (homVertexEquiv A _).symm v ≫ proj L = π) (hw : (homVertexEquiv A _).symm w ≫ proj L = π)
    (c : L) (hle : ∀ a (m : ℕ), m < (valueAt v a).card →
      memOr (valueAt v a) c m ≤ memOr (valueAt w a) c m) :
    ∃ E : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj (nerve (JoinFam L)),
      E.app _ (SSet.InitialVertex.V 0) = v ∧ E.app _ (SSet.InitialVertex.V 1) = w ∧
        E ≫ (ihom A).map (proj L) = SSet.const (homVertexEquiv A NFin.{u} π) := by
  let mem : (A ⊗ (Δ[1] : SSet.{u})) _⦋0⦌ → ℕ → L := fun z =>
    if stdSimplex.obj₀Equiv z.2 = 0 then memOr (valueAt v z.1) c else memOr (valueAt w z.1) c
  have hmono : ∀ {Δ : SimplexCategoryᵒᵖ} (p : (A ⊗ (Δ[1] : SSet.{u})).obj Δ)
      (i j : Fin (Δ.unop.len + 1)) (f : i ⟶ j)
      (a : Fin (((fst A _ ≫ π).app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card)
      (b : Fin (((fst A _ ≫ π).app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).obj j).card),
      ((fst A _ ≫ π).app Δ p : ComposableArrows FinPtd.{u} Δ.unop.len).map f a = some b →
        vertexValues mem p i a ≤ vertexValues mem p j b := by
    intro Δ p i j f a b hab
    have hv' := memOr_le _ hv c p.1 i j f a b hab
    have hw' := memOr_le _ hw c p.1 i j f a b hab
    have ha : (a : ℕ) < (valueAt v (A.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op p.1)).card := by
      refine lt_of_lt_of_eq a.2 ?_
      have h1 := congrArg (fun φ => φ.app _ p.1) hv
      exact (congrArg (fun y : ComposableArrows FinPtd.{u} Δ.unop.len =>
          (y.obj i).card) h1).symm.trans
        (congrArg JoinFam.card (vertexFam_app _ p.1 i)).symm
    have hij : (stdSimplex.objEquiv p.2).toOrderHom i ≤
        (stdSimplex.objEquiv p.2).toOrderHom j := OrderHom.monotone _ (leOfHom f)
    change (if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then _ else _ : ℕ → L) a ≤
      (if (stdSimplex.objEquiv p.2).toOrderHom j = 0 then _ else _ : ℕ → L) b
    split_ifs with h1 h2 h2
    · exact hv'
    · exact (hle _ _ ha).trans hw'
    · exact absurd (le_antisymm (h2 ▸ hij) (Fin.zero_le _)) h1
    · exact hw'
  let H := liftMap (fst A _ ≫ π) mem hmono
  have hend : ∀ (i : Fin 2) (u' : ((ihom A).obj (nerve (JoinFam L))) _⦋0⦌),
      (homVertexEquiv A _).symm u' ≫ proj L = π →
      (∀ a, mem (a, SSet.InitialVertex.V i) = memOr (valueAt u' a) c) →
      (MonoidalClosed.curry H).app _ (SSet.InitialVertex.V i) = u' := fun i u' hu hmem => by
    refine symm_injective (hom_ext ?_ fun a => ?_)
    · refine Eq.trans ?_ hu.symm
      change (homVertexEquiv A NFin.{u}).symm
        ((MonoidalClosed.curry H ≫ (ihom A).map (proj L)).app _ _) = _
      rw [← MonoidalClosed.curry_natural_right, liftMap_comp_proj, ← uncurry_const π,
        MonoidalClosed.curry_uncurry]
      exact (homVertexEquiv A NFin.{u}).symm_apply_apply π
    · rw [symm_app_apply, MonoidalClosed.uncurry_curry]
      refine ComposableArrows.ext₀ ?_
      change vertexFam _ = valueAt u' a
      refine (vertexFam_liftMap (fst A _ ≫ π) mem hmono (a, SSet.InitialVertex.V i)).trans ?_
      rw [hmem]
      have hc : ((π.app _ a : ComposableArrows FinPtd.{u} 0).obj 0).card = (valueAt u' a).card :=
        (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
          (congrArg (fun φ => φ.app _ a) hu)).symm
      have gen : ∀ (X : JoinFam L) (n : ℕ), n = X.card →
          (⟨n, fun i => memOr X c i⟩ : JoinFam L) = X := by
        rintro ⟨k, x⟩ n rfl
        exact congrArg (JoinFam.mk _) (funext fun j => dif_pos j.2)
      exact gen (valueAt u' a) _ hc
  refine ⟨MonoidalClosed.curry H, hend 0 v hv fun a => ?_, hend 1 w hw fun a => ?_, ?_⟩
  · exact if_pos (Equiv.apply_symm_apply _ _)
  · refine if_neg ?_
    rw [Equiv.apply_symm_apply]
    decide
  · rw [← MonoidalClosed.curry_natural_right, liftMap_comp_proj, ← uncurry_const π,
      MonoidalClosed.curry_uncurry]

include hQ

/-- The final vertices of a simplicial set of maps over `π` that is full among them are those
with the greatest values. -/
theorem isHomTerminal_iff_forall_le
    (hfull : ∀ {Δ : SimplexCategoryᵒᵖ} (x : ((ihom A).obj (nerve (JoinFam L))).obj Δ),
      x ∈ (fibre ((ihom A).map (proj L)) (homVertexEquiv A NFin.{u} π)).obj Δ →
      (∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom A).obj _).map v.op x ∈ Q.obj _) → x ∈ Q.obj Δ)
    (c : L) (z : (Q : SSet.{u}) _⦋0⦌) :
    IsHomTerminal (Q : SSet.{u}) z ↔ ∀ (v : (Q : SSet.{u}) _⦋0⦌) a (m : ℕ),
      m < (valueAt v.1 a).card → memOr (valueAt v.1 a) c m ≤ memOr (valueAt z.1 a) c m := by
  constructor
  · intro h v a m hm
    obtain ⟨x⟩ := nonempty_hom_of_trivialFibrations_toUnit (h v)
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ x
    have h0 : (yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 0) = v := by
      refine Eq.trans ?_ e.src_eq
      exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (Q : SSet.{u}).map θ.op e.edge)
        (by ext i; fin_cases i; rfl)
    have h1 : (yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 1) = z := by
      refine Eq.trans ?_ e.tgt_eq
      exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (Q : SSet.{u}).map θ.op e.edge)
        (by ext i; fin_cases i; rfl)
    have := le_of_edge hQ (yonedaEquiv.symm e.edge) a m c
    rw [h0, h1] at this
    exact this hm
  · intro h v
    obtain ⟨E, h0, h1, hE⟩ := exists_edgeMap v.1 z.1 (symm_comp_proj hQ v) (symm_comp_proj hQ z)
      c (h v)
    have hr : Subcomplex.range E ≤ Q := by
      rintro Δ _ ⟨t, rfl⟩
      refine hfull _ ?_ fun θ => ?_
      · refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const Δ.unop ⦋0⦌ 0, ?_⟩
        exact (congrArg (fun φ => φ.app Δ t) hE).symm
      · rw [← NatTrans.naturality_apply E]
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).map θ.op t)
        rw [← hi]
        fin_cases i
        · exact h0 ▸ v.2
        · exact h1 ▸ z.2
    exact (vertexSeparated hQ).trivialFibrations_toUnit_homSpace (Subcomplex.lift E hr)
      (Subtype.ext h0) (Subtype.ext h1)

end Over

section Edge

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {π : A ⟶ NFin.{u}}

/-- Along an edge the values increase, and it is coCartesian if and only if the target is the
push-forward of the source. -/
theorem memOr_edge_iff (G : A ⟶ nerve (JoinFam L)) (hG : G ≫ proj L = π) (e : A _⦋1⦌)
    {B B' : FinPtd.{u}} (φ : B ⟶ B') (hφ : π.app _ e = ComposableArrows.mk₁ φ) :
    (∀ (x : Fin B.card) (y : Fin B'.card), φ x = some y →
        memOr (vertexFam (G.app _ (A.δ 1 e))) ⊥ x ≤ memOr (vertexFam (G.app _ (A.δ 0 e))) ⊥ y) ∧
      (IsCoCartesianEdge (proj L) (G.app _ e) ↔ ∀ (y : Fin B'.card) (l : L),
        (∀ x, φ x = some y → memOr (vertexFam (G.app _ (A.δ 1 e))) ⊥ x ≤ l) →
          memOr (vertexFam (G.app _ (A.δ 0 e))) ⊥ y ≤ l) := by
  obtain ⟨P, Q, g, hg⟩ :=
    ComposableArrows.mk₁_surjective (G.app _ e : ComposableArrows (JoinFam L) 1)
  have hP : vertexFam (G.app _ (A.δ 1 e)) = P := by
    rw [δ_naturality_apply, hg]
    exact congrArg vertexFam (ComposableArrows.ext₀ rfl : _ = ComposableArrows.mk₀ P)
  have hQ : vertexFam (G.app _ (A.δ 0 e)) = Q := by
    rw [δ_naturality_apply, hg]
    exact congrArg vertexFam (ComposableArrows.ext₀ rfl : _ = ComposableArrows.mk₀ Q)
  have h : ComposableArrows.mk₁ g ⋙ index L = ComposableArrows.mk₁ φ := by
    rw [← hg]
    exact (congrArg (fun ψ => ψ.app _ e) hG).trans hφ
  rw [hP, hQ, hg]
  obtain rfl : FinPtd.of P.card = B :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 1 => y.obj 0) h
  obtain rfl : FinPtd.of Q.card = B' :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 1 => y.obj 1) h
  obtain rfl : g.1 = φ := by
    have h' : ComposableArrows.mk₁ ((index L).map g) = ComposableArrows.mk₁ g ⋙ index L :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((mk₁_eq_mk₁_iff ((index L).map g) φ).1 (h'.trans h)).2.2.trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have memP : ∀ x : Fin P.card, memOr P ⊥ x = P.mem x := fun x => dif_pos x.2
  have memQ : ∀ y : Fin Q.card, memOr Q ⊥ y = Q.mem y := fun y => dif_pos y.2
  refine ⟨fun x y hxy => ?_, fun hc y l hl => ?_,
    fun hc => isCoCartesianEdge_of_le_sup g fun y => ?_⟩
  · rw [memP x, memQ y]
    exact g.2 x y hxy
  · rw [memQ y]
    exact (le_push_of_isCoCartesianEdge g hc y).trans
      (push_le _ _ fun x hx => memP x ▸ hl x hx)
  · rw [← memQ y]
    exact hc y _ fun x hx => le_of_eq_of_le (memP x) (le_push _ _ hx)

/-- Along an edge the values increase, and the target of a coCartesian one is the
push-forward of the source. -/
theorem memOr_edge (G : A ⟶ nerve (JoinFam L)) (hG : G ≫ proj L = π) (e : A _⦋1⦌)
    {B B' : FinPtd.{u}} (φ : B ⟶ B') (hφ : π.app _ e = ComposableArrows.mk₁ φ) :
    (∀ (x : Fin B.card) (y : Fin B'.card), φ x = some y →
        memOr (vertexFam (G.app _ (A.δ 1 e))) ⊥ x ≤ memOr (vertexFam (G.app _ (A.δ 0 e))) ⊥ y) ∧
      (IsCoCartesianEdge (proj L) (G.app _ e) → ∀ (y : Fin B'.card) (l : L),
        (∀ x, φ x = some y → memOr (vertexFam (G.app _ (A.δ 1 e))) ⊥ x ≤ l) →
          memOr (vertexFam (G.app _ (A.δ 0 e))) ⊥ y ≤ l) :=
  ⟨(memOr_edge_iff G hG e φ hφ).1, (memOr_edge_iff G hG e φ hφ).2.1⟩

end Edge

end JoinFam

end ChainFactorization
