import Canon.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FactorizationHomology.CubeInvariant
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.InfinityCat.TruthValuesBarColimit
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Lemmas on the families of disjoint unions of cubes

Edges of the families of unions of cubes, the coCartesian edge that makes the empty union the
unit, and two symmetric monoidal functors to truth values.
-/

namespace FactorizationHomology

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

variable {n : ℕ}

/-- The identity of a piece is rectilinear exactly when the piece is a union of cubes. -/
theorem isRect_id_iff (P : Piece n) : (Emb1.id P).IsRect ↔ ∃ k : ℕ, P = Sum.inl k := by
  rcases P with k | M
  · exact ⟨fun _ => ⟨k, rfl⟩, fun _ => IsRectPair.id k⟩
  · exact ⟨fun h => h.elim, fun ⟨k, hk⟩ => (Sum.inr_ne_inl hk).elim⟩

/-- The identity of a family is rectilinear exactly when all members are unions of cubes. -/
theorem isRectilinear_id_iff (X : FrFam.{w} n) :
    FrFam.Hom.IsRectilinear (𝟙 X) ↔ ∀ i, ∃ k : ℕ, X.piece i = Sum.inl k :=
  forall_congr' fun i => isRect_id_iff (X.piece i)

/-- A vertex of `FrOp n` is a family of unions of cubes exactly when all members are unions of
cubes. -/
theorem vertex_mem_cubeFamilies_iff (X : FrFam.{w} n) :
    FrOp.vertex X ∈ (cubeFamilies.{w} n).obj (op ⦋0⦌) ↔
      ∀ i, ∃ k : ℕ, X.piece i = Sum.inl k := by
  rw [← isRectilinear_id_iff]
  refine (FrOp.ofNerve_app_mem_rectilinearPart_iff _).trans ⟨fun h => h 0 0 le_rfl, ?_⟩
  intro h a b hab
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
  exact h

/-- All vertices of a simplex of families of unions of cubes are families of unions of cubes. -/
theorem piece_obj_of_mem_cubeFamilies {d : ℕ} {T : (FrOp.{w} n) _⦋d⦌}
    (hT : T ∈ (cubeFamilies.{w} n).obj (op ⦋d⦌)) (x : Fin (d + 1)) :
    ∀ k, ∃ l : ℕ, (T.obj ⟨⟨x⟩⟩).piece k = Sum.inl l :=
  (vertex_mem_cubeFamilies_iff (FrOp.family ((FrOp.{w} n).map
    (SimplexCategory.const ⦋0⦌ ⦋d⦌ x).op T))).1
    ((FrOp.vertex_family _).symm ▸ (cubeFamilies n).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ x).op hT)

/-- The value of a map out of a standard simplex at a simplex of it. -/
theorem map_yonedaEquiv {X : SSet.{w}} {a : SimplexCategory} (σ : SSet.stdSimplex.obj a ⟶ X)
    {Δ : SimplexCategoryᵒᵖ} (y : (SSet.stdSimplex.obj a : SSet.{w}).obj Δ) :
    X.map (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv σ) = σ.app Δ y :=
  congrArg (fun φ => φ.app Δ y) (SSet.yonedaEquiv.symm_apply_apply σ)

/-- A map out of a standard simplex lands in a subcomplex when its top simplex does. -/
theorem range_le_of_yonedaEquiv_mem {X : SSet.{w}} {a : SimplexCategory}
    {σ : SSet.stdSimplex.obj a ⟶ X} {A : X.Subcomplex}
    (h : SSet.yonedaEquiv σ ∈ A.obj (op a)) : Subcomplex.range σ ≤ A := by
  rintro Δ _ ⟨y, rfl⟩
  rw [← map_yonedaEquiv σ y]
  exact A.map _ h

/-- An edge of `FrOp n` lies in the families of unions of cubes exactly when its two ends do
and its morphism is rectilinear. -/
theorem edge_mem_cubeFamilies_iff {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈ (cubeFamilies.{w} n).obj (op ⦋1⦌) ↔
      (∀ i, ∃ k : ℕ, X.piece i = Sum.inl k) ∧ (∀ i, ∃ k : ℕ, Y.piece i = Sum.inl k) ∧
        FrFam.Hom.IsRectilinear f := by
  rw [← isRectilinear_id_iff, ← isRectilinear_id_iff]
  refine (FrOp.ofNerve_app_mem_rectilinearPart_iff _).trans
    ⟨fun h => ⟨h 0 0 le_rfl, h 1 1 le_rfl, h 0 1 (Fin.zero_le _)⟩, ?_⟩
  rintro ⟨hX, hY, hf⟩ a b hab
  fin_cases a <;> fin_cases b
  · exact hX
  · exact hf
  · exact absurd hab (by decide)
  · exact hY

/-- An edge of `FrOp n` lies in the families of unions of cubes as soon as its two ends do and
its morphism is rectilinear. -/
theorem edge_mem_cubeFamilies {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hX : ∀ i, ∃ k : ℕ, X.piece i = Sum.inl k) (hY : ∀ i, ∃ k : ℕ, Y.piece i = Sum.inl k)
    (hf : FrFam.Hom.IsRectilinear f) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌) :=
  (edge_mem_cubeFamilies_iff f).2 ⟨hX, hY, hf⟩

/-- A simplex of dimension at least two is a simplex of families of unions of cubes as soon as
its face opposite to the vertex `1` is one and all morphisms out of its vertices `0` and `1`
are rectilinear. -/
theorem mem_cubeFamilies_of_face {m : ℕ} (S : (FrOp.{w} n) _⦋m + 2⦌)
    (hsrc : ∀ i, i.as.down ≤ (1 : Fin (m + 3)) → ∀ j, ∀ g : S.obj i ⟶ S.obj j,
      FrFam.Hom.IsRectilinear g)
    (hface : (FrOp.{w} n).map (SimplexCategory.δ (1 : Fin (m + 3))).op S ∈
      (cubeFamilies.{w} n).obj (op ⦋m + 1⦌)) :
    S ∈ (cubeFamilies.{w} n).obj (op ⦋m + 2⦌) := by
  intro i j d' e t
  rcases le_or_gt i.as.down (1 : Fin (m + 3)) with hi | hi
  · exact hsrc i hi j _
  let r : (⦋m + 2⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ :=
    SimplexCategory.σ (0 : Fin (m + 2)) ≫ SimplexCategory.δ (1 : Fin (m + 3))
  have hr : (FrOp.{w} n).map r.op S ∈ (cubeFamilies.{w} n).obj (op ⦋m + 2⦌) := by
    rw [op_comp, Functor.map_comp_apply]
    exact (cubeFamilies n).map (SimplexCategory.σ (0 : Fin (m + 2))).op hface
  have hfix : ∀ x : Fin (m + 3), (1 : Fin (m + 3)) < x → r.toOrderHom x = x := fun x hx => by
    have hx' : 2 ≤ (x : ℕ) := hx
    have h0 : x ≠ 0 := fun h => by simp [h] at hx'
    obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.2 h0
    have hy : 1 ≤ (y : ℕ) := by simpa [Nat.succ_le_succ_iff] using hx'
    change (1 : Fin (m + 3)).succAbove ((0 : Fin (m + 2)).predAbove y.succ) = y.succ
    rw [Fin.predAbove_zero_succ]
    exact Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hy)
  have hpath : i.as ≤ j.as := SimplicialThickening.Path.le
    ((e : ComposableArrows (i ⟶ j) d'.unop.len).obj 0)
  have h := hr i j d' e t
  let f := r.toOrderHom.uliftMap
  change (FrFam.simplexMap ((S.map ⟨f i.as⟩ ⟨f j.as⟩).app d' (CoherentNerve.Chains.push f e)) t).IsRectilinear at h
  have key : ∀ (i' j' : SimplicialThickening (ULift (Fin (m + 3))))
      (e' : (i' ⟶[SSet] j').obj d'), i' = i → j' = j →
      (∀ k, ((e' : ComposableArrows (i' ⟶ j') d'.unop.len).obj k).I =
        ((e : ComposableArrows (i ⟶ j) d'.unop.len).obj k).I) →
      (FrFam.simplexMap ((S.map i' j').app d' e') t).IsRectilinear →
      (FrFam.simplexMap ((S.map i j).app d' e) t).IsRectilinear := by
    rintro i' j' e' rfl rfl hI hrect
    obtain rfl : e' = e := CoherentNerve.Chains.ext hI
    exact hrect
  refine key ⟨f i.as⟩ ⟨f j.as⟩ (CoherentNerve.Chains.push f e) ?_ ?_ (fun k => ?_) h
  · exact congrArg SimplicialThickening.mk (ULift.ext _ _ (hfix _ hi))
  · exact congrArg SimplicialThickening.mk (ULift.ext _ _ (hfix _ (hi.trans_le hpath)))
  · rw [CoherentNerve.Chains.push_obj]
    refine (Set.image_congr (g := _root_.id) fun x hx => ULift.ext _ _ (hfix _ (hi.trans_le
      (((e : ComposableArrows (i ⟶ j) d'.unop.len).obj k).left_le x hx)))).trans
      (Set.image_id _)

/-- The members of the ends of an edge of families of unions of cubes are unions of cubes and
its morphism is rectilinear. -/
theorem pieces_of_edge_mem_cubeFamilies {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (h : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) :
    (∀ i, ∃ k : ℕ, X.piece i = Sum.inl k) ∧ (∀ i, ∃ k : ℕ, Y.piece i = Sum.inl k) ∧
      FrFam.Hom.IsRectilinear f :=
  (edge_mem_cubeFamilies_iff f).1 h

/-- An embedding of the empty union of cubes in a union of cubes is rectilinear. -/
theorem isRect_of_zero {Q : Piece n} (hQ : ∃ l : ℕ, Q = Sum.inl l)
    (e : Emb1 (Sum.inl 0 : Piece n) Q) : e.IsRect := by
  obtain ⟨l, rfl⟩ := hQ
  exact isRectPair_iff.2 ⟨fun p => p.1.elim0, fun c => c.elim0⟩

/-- In a coCartesian edge of families of unions of cubes a member of the target with a cube
receives a member of the source with a cube: the tensor product of unions of cubes is their
disjoint union. -/
theorem exists_cube_of_isCoCartesianEdge_cubeFamilies {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hX : ∀ i, ∃ k : ℕ, X.piece i = Sum.inl k) (hY : ∀ i, ∃ k : ℕ, Y.piece i = Sum.inl k)
    (hr : FrFam.Hom.IsRectilinear f)
    (hf : IsCoCartesianEdge (cubeFamilies.proj n)
      ⟨_, edge_mem_cubeFamilies f hX hY hr⟩)
    (j : Fin Y.card) (hj : Nonempty (Emb1 (Sum.inl 1 : Piece n) (Y.piece j))) :
    ∃ i, FrFam.Hom.index f i = some j ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) (X.piece i)) := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∀ i, FrFam.Hom.index f i = some j →
      ∃ e : Emb1 (X.piece i) (Sum.inl 0 : Piece n), e.IsRect := by
    intro i hi
    obtain ⟨k, hk⟩ := hX i
    rcases k with _ | k
    · rw [hk]
      exact ⟨Emb1.id _, IsRectPair.id 0⟩
    · refine absurd ?_ (not_nonempty_iff.2 (hcon i hi))
      rw [hk]
      exact ⟨Emb1.inclCube 0⟩
  let Z : FrFam.{w} n := FrFam.single (Sum.inl 0)
  let g : X ⟶ Z := (⟨fun i => if hi : FrFam.Hom.index f i = some j then
      Sum.inr ⟨(0 : Fin 1), (hex i hi).choose⟩ else Sum.inl PUnit.unit, by
    intro i i' m e e' _ _ _
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ -
    exact (e.map p).1.elim0⟩ : FrFam.Hom X Z)
  let β : (FrFam.indexFunctor n).obj Y ⟶ (FrFam.indexFunctor n).obj Z :=
    fun j' : Fin Y.card => if j' = j then some (0 : Fin 1) else none
  have hβ : (FrFam.indexFunctor n).map f ≫ β = (FrFam.indexFunctor n).map g := by
    funext i
    change (FrFam.Hom.index f i).bind β = (g.1 i).index
    by_cases hi : FrFam.Hom.index f i = some j
    · have h1 : g.1 i = Sum.inr ⟨(0 : Fin 1), (hex i hi).choose⟩ := dif_pos hi
      rw [h1, hi]
      exact if_pos rfl
    · have h1 : g.1 i = Sum.inl PUnit.unit := dif_neg hi
      rw [h1]
      rcases hfi : FrFam.Hom.index f i with _ | j'
      · rfl
      · exact if_neg fun hj' => hi (hfi.trans (congrArg some hj'))
  have hZ : ∀ i, ∃ k : ℕ, Z.piece i = Sum.inl k := fun _ => ⟨0, rfl⟩
  have hg : FrFam.Hom.IsRectilinear g := fun i => by
    change FrFam.Slot.IsRect (Y := Z) (if hi : FrFam.Hom.index f i = some j then
      Sum.inr ⟨(0 : Fin 1), (hex i hi).choose⟩ else Sum.inl PUnit.unit)
    split
    case isTrue hi => exact (hex i hi).choose_spec
    case isFalse => exact trivial
  obtain ⟨σ, h2, h1, hσ⟩ := hf.exists_two_simplex ⟨_, edge_mem_cubeFamilies g hX hZ hg⟩
    (Subtype.ext ((FrOp.δ_one_ofNerve_app_mk₁ g).trans (FrOp.δ_one_ofNerve_app_mk₁ f).symm))
    (ComposableArrows.mk₂ ((FrFam.indexFunctor n).map f) β)
    ((nerve.δ₂_mk₂_eq _ _).trans (FrOp.proj_app_edge f).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ hβ).trans (FrOp.proj_app_edge g).symm))
  have hd1 : (FrOp.{w} n).δ 1 ((FrOp.{w} n).δ 0 σ.1) = FrOp.vertex Y := by
    have h := SSet.δ_comp_δ_apply (S := FrOp.{w} n) (i := (0 : Fin 2)) (j := 1)
      (Fin.zero_le _) σ.1
    exact h.symm.trans ((congrArg _ (congrArg Subtype.val h2)).trans
      (FrOp.δ_zero_ofNerve_app_mk₁ f))
  have hd0 : (FrOp.{w} n).δ 0 ((FrOp.{w} n).δ 0 σ.1) = FrOp.vertex Z := by
    have h := SSet.δ_comp_δ_apply (S := FrOp.{w} n) (i := (0 : Fin 2)) (j := 0) le_rfl σ.1
    exact h.symm.trans ((congrArg _ (congrArg Subtype.val h1)).trans
      (FrOp.δ_zero_ofNerve_app_mk₁ g))
  obtain ⟨h, hh⟩ := FrOp.exists_eq_ofNerve_app_mk₁_of_δ _ hd1 hd0
  have hσ' : (FrOp.proj n).app _ σ.1 =
      ComposableArrows.mk₂ ((FrFam.indexFunctor n).map f) β := hσ
  have h0 : (FrOp.proj n).app _ ((FrOp.{w} n).δ 0 σ.1) = ComposableArrows.mk₁ β := by
    rw [SSet.δ_naturality_apply, hσ']
    exact nerve.δ₀_mk₂_eq _ _
  rw [hh, FrOp.proj_app_edge] at h0
  have hidx : FrFam.Hom.index h j = some (0 : Fin 1) := by
    have := congrArg ComposableArrows.arrowEquiv h0
    have := (Arrow.mk_inj _ _).1 this
    exact (congrFun this j).trans (if_pos rfl)
  obtain ⟨e⟩ := FrFam.nonempty_emb1_of_index h hidx
  obtain ⟨κ⟩ := hj
  exact ((e.comp κ).map ((0 : Fin 1), ⟨0, fun i => by simp⟩)).1.elim0

/-- The empty union of cubes has an embedding in every piece. -/
theorem nonempty_emb1_zero (Q : Piece n) : Nonempty (Emb1 (Sum.inl 0 : Piece n) Q) :=
  ⟨⟨(⟨fun p => p.1.elim0, continuous_of_const fun p => p.1.elim0⟩, 1), isEmb1_inl_iff.2
    ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_of_const fun p => p.1.elim0) (fun p => p.1.elim0)
      (isOpenMap_prod_of_discrete_left.2 fun c => c.elim0), fun _ => rfl, fun c => c.elim0⟩⟩⟩

/-- The morphism from the empty family to the family of the empty union of cubes. -/
def unitHom (n : ℕ) :
    FrFam.of (fun i : Fin 0 => (Sum.inl i.1 : Piece n)) ⟶ FrFam.single.{w} (Sum.inl 0) :=
  (⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ : FrFam.Hom _ _)

/-- The empty union of cubes is the unit of the disjoint union: the edge from the empty family
to it is coCartesian among the families of unions of cubes. -/
theorem isCoCartesianEdge_unitHom :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n)
      ⟨_, edge_mem_cubeFamilies (unitHom n) (fun i => i.elim0) (fun _ => ⟨0, rfl⟩)
        fun i => i.elim0⟩ := by
  classical
  have : ∀ X Y : FrFam.{w} n, KanComplex (SimplicialCategory.sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  suffices hs : CoherentNerve.IsStrictlyCoCartesian (FrFam.indexFunctor n) (unitHom n) by
    intro m σ₀ τ hτ hedge
    obtain ⟨σ, hσ, hσp⟩ := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (FrFam.indexFunctor n)
      (FrFam.isConstantOnEdges_indexFunctor n) (FrOp.proj n) (fun _ _ => rfl) _ hs m
      (σ₀ ≫ (cubeFamilies n).ι) τ ((Category.assoc _ _ _).trans hτ) (congrArg Subtype.val hedge)
    let S : (FrOp.{w} n) _⦋m + 2⦌ := yonedaEquiv σ
    have hz : (0 : Fin (m + 3)) < Fin.last (m + 2) := Fin.pos_iff_ne_zero.2 (by simp)
    have hne : (1 : Fin (m + 3)) ≠ 0 := one_ne_zero
    have hface : (FrOp.{w} n).map (SimplexCategory.δ (1 : Fin (m + 3))).op S =
        (σ₀.app _ (horn.face 0 1 hne)).1 := by
      have h := congrArg (fun φ => φ.app _ (horn.face 0 1 hne)) hσ
      exact (NatTrans.naturality_apply σ _ _).symm.trans h
    obtain ⟨h0, h1⟩ : S.obj ⟨⟨0⟩⟩ = FrFam.of (fun i : Fin 0 => (Sum.inl i.1 : Piece n)) ∧
        S.obj ⟨⟨1⟩⟩ = FrFam.single (Sum.inl 0) := by
      have h : σ.app _ (hornInitialEdge m).1 =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom n)) :=
        (congrArg (fun φ => φ.app _ (hornInitialEdge m)) hσ).trans (congrArg Subtype.val hedge)
      have h' : (FrOp.{w} n).map ((stdSimplex.objEquiv (hornInitialEdge m).1).op) S =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom n)) :=
        (map_yonedaEquiv σ _).trans h
      exact ⟨congrArg (fun T : (FrOp.{w} n) _⦋1⦌ => T.obj ⟨⟨0⟩⟩) h',
        congrArg (fun T : (FrOp.{w} n) _⦋1⦌ => T.obj ⟨⟨1⟩⟩) h'⟩
    have hS : S ∈ (cubeFamilies.{w} n).obj (op ⦋m + 2⦌) := by
      refine mem_cubeFamilies_of_face S (fun i hi j g => ?_)
        (hface ▸ (σ₀.app _ (horn.face 0 1 hne)).2)
      have hcube : ∀ k, ∃ l : ℕ, (S.obj j).piece k = Sum.inl l := by
        obtain ⟨⟨x⟩⟩ := j
        rcases eq_or_ne x (1 : Fin (m + 3)) with rfl | hx
        · rw [h1]
          exact fun _ => ⟨0, rfl⟩
        · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
          exact piece_obj_of_mem_cubeFamilies (hface ▸ (σ₀.app _ (horn.face 0 1 hne)).2) y
      rcases hi.lt_or_eq with hlt | heq
      · obtain rfl : i = ⟨⟨0⟩⟩ := congrArg SimplicialThickening.mk
          (ULift.ext _ _ (Fin.lt_one_iff _ |>.1 hlt))
        revert g
        rw [h0]
        exact fun g k => k.elim0
      · obtain rfl : i = ⟨⟨1⟩⟩ := congrArg SimplicialThickening.mk (ULift.ext _ _ heq)
        revert g
        rw [h1]
        intro g k
        rcases hg : g.1 k with u | ⟨l, e⟩
        · exact trivial
        · exact isRect_of_zero (hcube l) e
    refine ⟨Subcomplex.lift σ (range_le_of_yonedaEquiv_mem hS), ?_, ?_⟩
    · refine (cancel_mono (cubeFamilies n).ι).1 ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (Λ[m + 2, 0].ι ≫ ·) (Subcomplex.lift_ι σ _)).trans hσ
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ FrOp.proj n)
        (Subcomplex.lift_ι _ _))).trans hσp
  intro Z β d x _
  let Y : FrFam.{w} n := FrFam.single (Sum.inl 0)
  have hsub : ∀ a b : Y ⟶ Z, FrFam.Hom.index a = FrFam.Hom.index b → a = b := by
    intro a b hab
    refine Subtype.ext (funext fun i => ?_)
    have hi := congrFun hab i
    change (a.1 i).index = (b.1 i).index at hi
    rcases ha : a.1 i with u | ⟨j, e⟩ <;> rcases hb : b.1 i with u' | ⟨j', e'⟩ <;>
      rw [ha, hb] at hi
    · exact (Option.some_ne_none _ hi.symm).elim
    · exact (Option.some_ne_none _ hi).elim
    · obtain rfl : j = j' := Option.some_injective _ hi
      have : e = e' := Subtype.ext (Prod.ext
        (ContinuousMap.ext fun p : Fin 0 × Cube n => p.1.elim0)
        (ContinuousMap.ext fun p : (Fin 0 × Cube n) × unitInterval => p.1.1.elim0))
      rw [this]
  obtain ⟨h, hidx⟩ : ∃ h : Y ⟶ Z, FrFam.Hom.index h = β := by
    refine ⟨(⟨fun i => FrFam.Slot.ofOption (β i) fun j => some ((show Emb1 (Sum.inl 0 : Piece n) (Z.piece j) from Classical.choice (nonempty_emb1_zero _))),
      ?_⟩ : FrFam.Hom _ _), funext fun i => ?_⟩
    · intro i i' _ _ _ h
      exact (h (Subsingleton.elim (α := Fin 1) i i')).elim
    · exact FrFam.Slot.index_ofOption _ _ fun _ _ => Option.some_ne_none _
  have hconst : CoherentNerve.Over (FrFam.indexFunctor n) β (CoherentNerve.constSimplex h d) := by
    intro i
    rw [CoherentNerve.map_constSimplex, CoherentNerve.constSimplex_zero, Equiv.symm_apply_apply]
    exact hidx
  have hX : ∀ a b : FrFam.of.{w} (fun i : Fin 0 => (Sum.inl i.1 : Piece n)) ⟶ Z, a = b :=
    fun a b => Subtype.ext (funext fun i => Fin.elim0 i)
  have hsubX : ∀ a b : (SimplicialCategory.sHom
      (FrFam.of.{w} (fun i : Fin 0 => (Sum.inl i.1 : Piece n))) Z).obj d, a = b := fun a b =>
    (TopCat.toSSetObjEquiv (TopCat.of _) d).injective (ContinuousMap.ext fun t => hX _ _)
  have hidxt : ∀ y : (SimplicialCategory.sHom Y Z).obj d,
      CoherentNerve.Over (FrFam.indexFunctor n) β y →
      ∀ t, FrFam.Hom.index (TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d y t) = β := by
    intro y hy t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hloc : IsLocallyConstant fun t =>
        FrFam.Hom.index (TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d y t) :=
      (FrFam.isLocallyConstant_hom_index Y Z).comp_continuous
        (TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d y).continuous
    have hv := hy 0
    rw [FrFam.homEquiv'_symm_eq] at hv
    exact (hloc.apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default)).trans hv
  refine ⟨CoherentNerve.constSimplex h d, ⟨hconst, hsubX _ _⟩, fun y hy => ?_⟩
  exact (TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d).injective (ContinuousMap.ext fun t =>
    hsub _ _ ((hidxt y hy.1 t).trans (hidxt _ hconst t).symm))

/-- The invariant of containing a cube is symmetric monoidal on the families of unions of
cubes. -/
theorem isSymMonFunctor_cubeFamilies_cube :
    IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj.{w} ((cubeFamilies n).ι ≫
      FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) := by
  refine ⟨by rw [Category.assoc, FrOp.ofInvariant_comp_proj], ?_⟩
  rintro ⟨e, hm⟩ he
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  obtain ⟨hX, hY, hr⟩ := pieces_of_edge_mem_cubeFamilies f hm
  change IsCoCartesianEdge _ ((FrOp.ofInvariant _ _).app _
    ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
  rw [FrOp.ofInvariant_app_edge]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj =>
    exists_cube_of_isCoCartesianEdge_cubeFamilies f hX hY hr he j hj

/-- The invariant with the constant value `False` is symmetric monoidal on the families of
unions of cubes. -/
theorem isSymMonFunctor_cubeFamilies_false :
    IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj.{w} ((cubeFamilies n).ι ≫
      FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h) := by
  refine ⟨by rw [Category.assoc, FrOp.ofInvariant_comp_proj], ?_⟩
  rintro ⟨e, hm⟩ -
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  change IsCoCartesianEdge _ ((FrOp.ofInvariant _ _).app _
    ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
  rw [FrOp.ofInvariant_app_edge]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun _ hj => hj.elim

/-! ### Colimits of invariants over a part of the slice -/

namespace FrOp

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)
  (D : (FrOp.{w} n).Subcomplex) (hU : D ≤ underlying (proj n)) (R : Piece n → Prop)
  (hD : ∀ N : Piece n, vertex (FrFam.single N) ∈ D.obj (op ⦋0⦌) ↔ R N) (M : Piece n)
  (m : (underlying (proj.{w} n) : SSet.{w}) _⦋0⦌) (hm : m.1 = vertex (FrFam.single M))

include hU hD hm in
/-- The diagram of an invariant on the objects of `D` over a piece takes values in the truth
values, and its disjunction is the disjunction of the invariant over the pieces of `D` that
embed in the piece. -/
theorem exists_diagram_preimage_ofInvariant :
    ∃ d : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) ⟶ (underlying PropFam.proj.{w} : SSet.{w}),
      d ≫ (underlying PropFam.proj.{w}).ι = D.fromPreimage _ ≫ D.ι ≫ ofInvariant P hP ∧
        ((∃ k, PropFam.val (d.app _ k)) ↔
          ∃ N : Piece n, R N ∧ Nonempty (Emb1 N M) ∧ P N) := by
  have hDproj : D.ι ≫ proj n = const (NFin.pt 1) := by
    rw [← Subcomplex.homOfLE_ι hU, Category.assoc, fibre_ι_comp, comp_const]
  have hR : (D.fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying (proj.{w} n)).ι) ≫ D.ι ≫ ofInvariant P hP) ≫ PropFam.proj =
        const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, ofInvariant_comp_proj, hDproj, comp_const]
  let d := Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  refine ⟨d, Subcomplex.lift_ι _ _, ?_⟩
  exact (exists_congr fun k => val_ofInvariant_app P hP
    ((D.fromPreimage _ ≫ D.ι).app _ k) (d.app _ k).2).trans
    (exists_vertex_preimage_iff P D R hD M m hm)

include hU hD hm in
/-- In truth values the diagram of an invariant on the objects of `D` over a piece has a
colimit cocone with vertex `x` exactly when the value of `x` says that a piece of `D` with the
invariant embeds in the piece. -/
theorem exists_isColimitCocone_start_iff (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    (∃ h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{w} : SSet.{w}),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{w}).ι = D.fromPreimage _ ≫ D.ι ≫ ofInvariant P hP ∧
        IsColimitCocone h x) ↔
      (PropFam.val x ↔ ∃ N : Piece n, R N ∧ Nonempty (Emb1 N M) ∧ P N) := by
  obtain ⟨d, hd, hsup⟩ := exists_diagram_preimage_ofInvariant P hP D hU R hD M m hm
  rw [← hsup]
  refine ⟨fun ⟨h, he, hc⟩ => (PropFam.exists_isColimitCocone_iff d x).1 ⟨h, ?_, hc⟩, fun hx => ?_⟩
  · rw [← cancel_mono (underlying PropFam.proj.{w}).ι, Category.assoc]
    exact he.trans hd.symm
  · obtain ⟨h, he, hc⟩ := (PropFam.exists_isColimitCocone_iff d x).2 hx
    exact ⟨h, ((Category.assoc _ _ _).symm.trans
      (congrArg (fun φ => φ ≫ (underlying PropFam.proj.{w}).ι) he)).trans hd, hc⟩

include hU hD hm in
/-- In truth values the diagram of an invariant on the objects of `D` over a piece has a
cocone with vertex `x` as soon as the value of `x` holds. -/
theorem exists_cocone_start_of_val (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌)
    (hx : PropFam.val x) :
    ∃ h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj.{w} n)).ι) : SSet.{w}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{w} : SSet.{w}),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{w}).ι = D.fromPreimage _ ≫ D.ι ≫ ofInvariant P hP ∧
        ι₁ ≫ h = const x := by
  obtain ⟨d, hd, -⟩ := exists_diagram_preimage_ofInvariant P hP D hU R hD M m hm
  obtain ⟨h, he, h1⟩ := PropFam.isThin.exists_cocone d x fun _ _ => hx
  exact ⟨h, ((Category.assoc _ _ _).symm.trans
    (congrArg (fun φ => φ ≫ (underlying PropFam.proj.{w}).ι) he)).trans hd, h1⟩

/-- The unions of cubes lie in the underlying ∞-category. -/
theorem cubeUnions_le_underlying : CubeUnions.{w} n ≤ underlying (proj n) :=
  inf_le_left

end FrOp

open CartesianMonoidalCategory in
/-- A map on the families of unions of cubes is naturally equivalent to itself over any inner
fibration. -/
theorem areNaturallyEquivalentOver_self_cubeFamilies {D S : SSet.{w}} (q : D ⟶ S)
    [InnerFibration q] (F : (cubeFamilies.{w} n : SSet.{w}) ⟶ D) :
    AreNaturallyEquivalentOver q F F :=
  areNaturallyEquivalentOver_of_transformation (fst _ Δ[1] ≫ F) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc]) (Category.assoc _ _ _)
    fun k => isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k))
      (component_fst_comp F k).symm (isInvertibleEdge_id _)

end FactorizationHomology
