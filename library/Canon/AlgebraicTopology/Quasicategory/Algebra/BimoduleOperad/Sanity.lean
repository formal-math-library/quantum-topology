import Canon.AlgebraicTopology.Quasicategory.Algebra.BimoduleOperad
import Canon.Published3.SimplicialSet.InvertiblePathSpace.Sanity

section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace CategoryTheory

/-- The intervals of `LM`'s colours read in `BM` (`a ↦ (0, 0)`, `m ↦ (0, 1)`). -/
def lmBounds (c : LM.Color) : Fin 2 × Fin 2 :=
  match c with
  | .a => (0, 0)
  | .m => (0, 1)

/-- From `1`, a chain of `LM`-intervals stops at once. -/
theorem chain_one_lmBounds (L : List LM.Color) (b : Fin 2) :
    BM.chain 1 (L.map lmBounds) = some b ↔ L = [] ∧ b = 1 := by
  cases L with
  | nil => simp [BM.chain, eq_comm]
  | cons x L => cases x <;> simp +decide [BM.chain, lmBounds]

/-- From `0`, a chain of `LM`-intervals reads `a⋯a` (ending at `0`) or `a⋯am` (at `1`). -/
theorem chain_zero_lmBounds (L : List LM.Color) (b : Fin 2) :
    BM.chain 0 (L.map lmBounds) = some b ↔
      (b = 0 ∧ ∃ k, L = List.replicate k .a) ∨ (b = 1 ∧ ∃ k, L = List.replicate k .a ++ [.m]) := by
  induction L with
  | nil =>
    simp only [BM.chain, List.map_nil, List.foldlM_nil, Option.pure_def, Option.some.injEq]
    constructor
    · rintro rfl; exact Or.inl ⟨rfl, 0, rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨-, k, hk⟩)
      · rfl
      · simp at hk
  | cons x L ih =>
    cases x with
    | a =>
      have h : BM.chain 0 ((LM.Color.a :: L).map lmBounds) = BM.chain 0 (L.map lmBounds) := by
        simp [BM.chain, lmBounds]
      rw [h, ih]
      have e1 : (∃ k, L = List.replicate k LM.Color.a) ↔
          ∃ k, LM.Color.a :: L = List.replicate k .a :=
        ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [hk, List.replicate_succ]⟩, fun ⟨k, hk⟩ => by
          cases k with
          | zero => simp at hk
          | succ k => exact ⟨k, (List.cons.inj (hk.trans List.replicate_succ)).2⟩⟩
      have e2 : (∃ k, L = List.replicate k LM.Color.a ++ [.m]) ↔
          ∃ k, LM.Color.a :: L = List.replicate k .a ++ [.m] :=
        ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [hk, List.replicate_succ, List.cons_append]⟩,
          fun ⟨k, hk⟩ => by
            cases k with
            | zero => simp at hk
            | succ k =>
              rw [List.replicate_succ, List.cons_append] at hk
              exact ⟨k, (List.cons.inj hk).2⟩⟩
      rw [e1, e2]
    | m =>
      have h : BM.chain 0 ((LM.Color.m :: L).map lmBounds) = BM.chain 1 (L.map lmBounds) := by
        simp [BM.chain, lmBounds]
      rw [h, chain_one_lmBounds]
      constructor
      · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, 0, rfl⟩
      · rintro (⟨-, k, hk⟩ | ⟨rfl, k, hk⟩)
        · cases k <;> simp [List.replicate_succ] at hk
        · cases k with
          | zero => exact ⟨(List.cons.inj hk).2, rfl⟩
          | succ k => simp [List.replicate_succ] at hk

/-- A chain of copies of `(0, 0)` from `0` ends at `0`. -/
theorem chain_zero_zeros {α : Type} (L : List α) :
    BM.chain 0 (L.map fun _ => ((0 : Fin 2), (0 : Fin 2))) = some 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => simpa [BM.chain] using ih

/-- `LM`'s colours `a`, `m` as the colours `a₋`, `m` of `BM`. -/
def lmColorToBM (c : LM.Color) : BM.Color :=
  match c with
  | .a => .aMinus
  | .m => .m

/-- The colours read as intervals, `a₋ = (0, 0)` and `a₊ = (1, 1)`. Catches the two
algebra colours swapped (orderings read backwards). Catalogue: ht-def-the-colored-operad-bm. -/
theorem BM.Color.bounds_aMinus_aPlus :
    BM.Color.bounds .aMinus = (0, 0) ∧ BM.Color.bounds .aPlus = (1, 1) := ⟨rfl, rfl⟩

/-- Test (HA Remark 4.3.1.2): on the colours `a₋, m` the operations of `BM` are those of `LM`.
Catches `a₋`, `a₊` swapped. Catalogue: ht-def-the-colored-operad-bm. -/
theorem BM.isColoring_lm_iff {I : Type} (X : I → LM.Color) (Y : LM.Color) (l : List I) :
    BM.IsColoring (fun i => lmColorToBM (X i)) (lmColorToBM Y) l ↔ LM.IsColoring X Y l := by
  have hb : ∀ c, (lmColorToBM c).bounds = lmBounds c := fun c => by cases c <;> rfl
  unfold BM.IsColoring LM.IsColoring
  simp only [hb]
  rw [show (l.map fun i => lmBounds (X i)) = (l.map X).map lmBounds by rw [List.map_map]; rfl]
  generalize l.map X = L
  cases Y with
  | a =>
    change BM.chain 0 (L.map lmBounds) = some 0 ↔ _
    rw [chain_zero_lmBounds]
    simp +decide
  | m =>
    change BM.chain 0 (L.map lmBounds) = some 1 ↔ _
    rw [chain_zero_lmBounds]
    simp +decide

/-- `a₋ m a₊` in the order `0 < 1 < 2` is an operation into `m`; read backwards it is not.
Catches the orientation reversed. Catalogue: ht-def-the-colored-operad-bm. -/
theorem BM.isColoring_aMinus_m_aPlus :
    BM.IsColoring ![BM.Color.aMinus, .m, .aPlus] .m [0, 1, 2] ∧
      ¬ BM.IsColoring ![BM.Color.aMinus, .m, .aPlus] .m [2, 1, 0] := by
  unfold BM.IsColoring; decide

/-- Degenerate case: `Mul_BM(∅, a₋)` has the unit and `Mul_BM(∅, m)` is empty (no unit for the
module). Catalogue: ht-def-the-colored-operad-bm. -/
theorem BM.mul_empty : Nonempty (BM.Mul Empty Empty.elim .aMinus) ∧
    IsEmpty (BM.Mul Empty Empty.elim .m) :=
  ⟨⟨⟨[], List.nodup_nil, fun i => i.elim, rfl⟩⟩, ⟨fun ⟨l, _, _, h⟩ => by
    cases l with
    | nil => exact absurd h (by unfold BM.IsColoring; decide)
    | cons x _ => exact x.elim⟩⟩

/-- Non-instance: no operation of `BM` takes two module inputs, `Mul_BM({m, m}, m) = ∅`.
Catalogue: ht-def-the-colored-operad-bm. -/
theorem BM.operad_isEmpty_mul_m_m : IsEmpty (BM.operad.Mul (Fin 2) ![.m, .m] .m) :=
  ⟨fun ⟨l, _, hl, h⟩ => by
    have h' : BM.chain 0 (l.map fun _ => ((0 : Fin 2), (1 : Fin 2))) = some 1 := by
      refine Eq.trans ?_ h
      exact congrArg (BM.chain 0) (List.map_congr_left fun i _ => by fin_cases i <;> rfl)
    match l, hl, h' with
    | [], hl, _ => exact absurd (hl 0) (by simp)
    | [x], hl, _ =>
      have h0 := hl 0
      have h1 := hl 1
      simp only [List.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    | _ :: _ :: _, _, h => simp +decide [BM.chain] at h⟩

/-- Test (HA Remark 4.3.1.4): `BM → Assoc` sends the `a₋ m a₊` operation to the ordering
`0 < 1 < 2`. Catches the ordering reversed.
Catalogue: ht-con-forgetful-map-of-operads-from-bm-to-assoc-and-an-algebra-as. -/
theorem BM.Mul.toAssoc_aMinus_m_aPlus :
    (BM.Mul.toAssoc (⟨[0, 1, 2], by decide, by decide, BM.isColoring_aMinus_m_aPlus.1⟩ :
      BM.Mul (Fin 3) ![.aMinus, .m, .aPlus] .m)).1 = [0, 1, 2] := by
  decide

/-- Test (HA Remark 4.3.1.4), with no fixture in the statement: an `a₋ m a₊` operation of `BM`
ordered `0 < 1 < 2` goes to the ordering `0 < 1 < 2` of `Assoc`. Catches the ordering reversed. Catalogue: ht-con-forgetful-map-of-operads-from-bm-to-assoc-and-an-algebra-as. -/
theorem BM.Mul.toAssoc_fin3 (φ : BM.Mul (Fin 3) ![.aMinus, .m, .aPlus] .m)
    (h : φ.1 = [0, 1, 2]) : (BM.Mul.toAssoc φ).1 = [0, 1, 2] := h

/-- The object `m` is `(⟨1⟩, 0, 1)`. Catches `c₊` dropped (`m` collapsed onto `a₋`).
Catalogue: ht-not-the-category-bm-and-the-objects-a-a-m. -/
theorem BM.ofColor_m : (BM.ofColor .m).lo (0 : Fin 1) = 0 ∧ (BM.ofColor .m).hi (0 : Fin 1) = 1 :=
  ⟨rfl, rfl⟩

/-- The underlying category of `BM^⊗` has no map `a₋ → m` (HA Lemma 4.3.1.9: it is discrete).
Catches `m` collapsed onto `a₋`. Catalogue: ht-not-the-category-bm-and-the-objects-a-a-m. -/
theorem BM.isEmpty_hom_aMinus_m : IsEmpty (BM.ofColor .aMinus ⟶ BM.ofColor .m) :=
  ⟨fun f => by
    have h := BM.Hom.chain f (0 : Fin 1)
    change BM.chain 0 (((BM.Hom.toAss f).fibre (0 : Fin 1)).map
      fun _ => ((0 : Fin 2), (0 : Fin 2))) = some 1 at h
    rw [chain_zero_zeros] at h
    exact absurd h (by decide)⟩

/-- The embeddings `Assoc^⊗_∓` send `⟨1⟩` to `a₋`, `a₊` (HA Remark 4.3.1.10). Catches the algebra
colours swapped. Catalogue: ht-def-the-two-embeddings-assoc-tensor-minus-and-assoc-tensor-plus. -/
theorem BM.bmOp_algColour_obj_one :
    (BM.algColour 0).obj (show Assoc from (1 : ℕ)) = BM.ofColor .aMinus ∧
      (BM.algColour 1).obj (show Assoc from (1 : ℕ)) = BM.ofColor .aPlus := ⟨rfl, rfl⟩

/-- A helper object `(a₋, m, a₊)` of `BM^⊗`. -/
def BM.bmOpTriple : BM := ⟨3, ![0, 0, 1], ![0, 1, 1], by decide⟩

/-- The active map `(a₋, m, a₊) → m` of the ordering `0 < 1 < 2`. -/
def BM.actTriple : BM.bmOpTriple ⟶ BM.ofColor .m :=
  ⟨Ass.ofOrdering (m := 3) [0, 1, 2] (by decide), fun j => by revert j; decide⟩

end CategoryTheory

namespace SSet

/-- The vertex of `Fun_S(A, C)` named by `F : A → C` over `S`. -/
def vertexOfHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C) (hF : F ≫ p = f) :
    (relativeFunctorSpace f p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The vertex named by `F` names `F`. -/
theorem toHom_vertexOfHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C)
    (hF : F ≫ p = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A constant map takes the value `y` at a vertex. -/
theorem bmOp_const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- Restriction along `g` precomposes the named functor with `g`. -/
theorem toHom_precomp' {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst ((ihom A').map q) _).app _
        ((relativeFunctorSpace.precomp g h q).app _ v) =
      ((MonoidalClosed.pre g).app C).app _ ((pullback.fst ((ihom A).map q) _).app _ v) :=
    congrArg (fun φ : relativeFunctorSpace f q ⟶ (ihom A').obj C => φ.app (op ⦋0⦌) v)
      (pullback.lift_fst _ _ _)
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_pre_app, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- The edge of `BM^⊗` at a morphism. -/
abbrev bmEdge {x y : BM} (f : x ⟶ y) : bmNerve.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- The source of `bmEdge f`. -/
theorem bmNerve_δ_one_bmEdge {x y : BM} (f : x ⟶ y) : bmNerve.{u}.δ 1 (bmEdge f) = bmVertex x :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- Test (HA Definition 4.3.1.6): every colour of `BM^⊗` lies over `⟨1⟩` of `N(Fin∗)`; the
vertex is the nerve's `ULift.up (mk₀ c)`. Catalogue: ht-def-the-infinity-operad-bm-tensor. -/
theorem bmProj_bmVertex_ofColor (c : BM.Color) :
    bmProj.{u}.app _ (bmVertex (BM.ofColor c)) = finStarVertex 1 ∧
      bmVertex.{u} (BM.ofColor c) = ULift.up (ComposableArrows.mk₀ (BM.ofColor c)) :=
  ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), rfl⟩

/-- `bmProj` sends the edge `(a₋, m, a₊) → m` to an active map `⟨3⟩ → ⟨1⟩` of `N(Fin∗)` that is
not inert. Catches `BM^⊗` read over the inert maps only.
Catalogue: ht-def-the-infinity-operad-bm-tensor. -/
theorem bmProj_bmEdge_actTriple :
    FinPointed.IsActive (bmProj.{u}.app _ (bmEdge BM.actTriple)).down.hom ∧
      ¬ FinPointed.inert (bmProj.{u}.app _ (bmEdge BM.actTriple)).down.hom := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · revert i; decide
  · obtain ⟨i, -, hu⟩ := h (0 : Fin 1)
    exact absurd ((hu (some (0 : Fin 3)) (by decide)).trans
      (hu (some (1 : Fin 3)) (by decide)).symm) (by decide)

/-- `Assoc^⊗_∓` are sections of `BM^⊗ → Assoc^⊗` (HA Remark 4.3.1.10: `a₋`, `a₊` lie over the
identity of `Assoc^⊗`).
Catalogue: ht-def-the-two-embeddings-assoc-tensor-minus-and-assoc-tensor-plus. -/
theorem bmOp_bmAlgColour_comp_bmToAss (c : Fin 2) : bmAlgColour.{u} c ≫ bmToAss = 𝟙 _ := rfl

/-- Test (HA Remark 4.3.1.4): the self-bimodule `A-A-A = s(A)` restricted along
`a∓ : Assoc^⊗ → BM^⊗` is `A`.
Catalogue: ht-con-forgetful-map-of-operads-from-bm-to-assoc-and-an-algebra-as. -/
theorem bmOp_toHom_precomp_bmAlgColour_selfBimoduleOf {C : SSet.{u}} (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) (c : Fin 2) :
    relativeFunctorSpace.toHom
        ((relativeFunctorSpace.precomp (bmAlgColour c) rfl q).app _ (selfBimoduleOf q A)) =
      relativeFunctorSpace.toHom ((assocAlgebras q).ι.app _ A) := by
  change relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp (bmAlgColour c) rfl q).app _
    ((relativeFunctorSpace.precomp bmToAss (Category.comp_id _) q).app _
      ((assocAlgebras q).ι.app _ A))) = _
  rw [toHom_precomp', toHom_precomp', ← Category.assoc, bmOp_bmAlgColour_comp_bmToAss,
    Category.id_comp]

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- Every vertex of `C_c` lies over the colour `c`. Catches the fibre taken over `⟨1⟩` of
`N(Fin∗)` instead of over `c`.
Catalogue: ht-not-fibers-c-minus-c-plus-c-m-of-a-fibration-over-bm-tensor. -/
theorem bmColorFiber_over (c : BM.Color) (v : (bmColorFiber q c) _⦋0⦌) :
    q.app _ ((pullback.fst _ _ : bmColorFiber q c ⟶ C).app _ v) = bmVertex (BM.ofColor c) := by
  change ((pullback.fst _ _ : bmColorFiber q c ⟶ C) ≫ q).app _ v = _
  rw [pullback.condition, comp_const, bmOp_const_app_zero]

/-- A vertex of `C^⊗_+` over `⟨1⟩` lies over `a₊`; `C^⊗_+ → Assoc^⊗` is the pullback's second
projection. Catches `C^⊗_+` taken along `Assoc^⊗_-`.
Catalogue: ht-not-fibers-c-minus-c-plus-c-m-of-a-fibration-over-bm-tensor. -/
theorem bmAlgebraPart_over_aPlus (v : (bmAlgebraPart q 1) _⦋0⦌)
    (hv : (bmAlgebraProj q 1).app _ v =
      ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ)))) :
    q.app _ ((pullback.fst _ _ : bmAlgebraPart q 1 ⟶ C).app _ v) = bmVertex (BM.ofColor .aPlus) ∧
      (pullback.snd _ _ : bmAlgebraPart q 1 ⟶ assNerve.{u}) = bmAlgebraProj q 1 := by
  refine ⟨?_, rfl⟩
  change ((pullback.fst _ _ : bmAlgebraPart q 1 ⟶ C) ≫ q).app _ v = _
  rw [pullback.condition]
  change (bmAlgColour 1).app _ ((bmAlgebraProj q 1).app _ v) = _
  rw [hv]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The tautological bimodule: the identity section of `𝟙 : BM^⊗ → BM^⊗` is a bimodule object.
Catches the inert clause asked of every edge. Catalogue: ht-def-bimodule-3. -/
theorem idSection_mem_bmBimoduleObjects :
    vertexOfHom (𝟙 bmNerve.{u}) (p := 𝟙 bmNerve.{u}) (Category.id_comp _) ∈
      (bmBimoduleObjects (𝟙 bmNerve.{u})).obj (op ⦋0⦌) := by
  have hv := toHom_vertexOfHom (𝟙 bmNerve.{u}) (p := 𝟙 bmNerve.{u}) (Category.id_comp _)
  have hle : Subcomplex.ofSimplex (vertexOfHom (𝟙 bmNerve.{u}) (p := 𝟙 bmNerve.{u})
      (Category.id_comp _)) ≤
      Subcomplex.largestWith _ 0 fun v => ∀ e, IsInertOver bmProj e →
        IsInertOver (𝟙 bmNerve.{u} ≫ bmProj) ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    exact fun e he => by rw [Category.id_comp]; exact he
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- The tautological algebra: `𝟙 : Assoc^⊗ → Assoc^⊗` over `a∓` is in `Alg(C_∓)` for
`C^⊗ = Assoc^⊗_∓`. Catches the inert clause asked of every edge. Catalogue: ht-def-bimodule-3. -/
theorem idSection_mem_bmSideAlgebras (c : Fin 2) :
    vertexOfHom (𝟙 assNerve.{u}) (p := bmAlgColour c) (Category.id_comp _) ∈
      (bmSideAlgebras (bmAlgColour c) c).obj (op ⦋0⦌) := by
  have hv := toHom_vertexOfHom (𝟙 assNerve.{u}) (p := bmAlgColour c) (Category.id_comp _)
  have hle : Subcomplex.ofSimplex (vertexOfHom (𝟙 assNerve.{u}) (p := bmAlgColour c)
      (Category.id_comp _)) ≤ Subcomplex.largestWith _ 0 fun v => ∀ e, IsInertOver assProj e →
        IsInertOver (bmAlgColour c ≫ bmProj) ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    intro e he
    rw [show bmAlgColour c ≫ bmProj = assProj from rfl]
    exact he
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- Every vertex of `Fun_{BM^⊗}(BM^⊗, BM^⊗)` naming the
identity is a bimodule object. Catches the inert clause asked of every edge.
Catalogue: ht-def-bimodule-3. -/
theorem mem_bmBimoduleObjects_of_toHom_eq_id
    (v : (relativeFunctorSpace (𝟙 bmNerve.{u}) (𝟙 bmNerve.{u})) _⦋0⦌)
    (hv : relativeFunctorSpace.toHom v = 𝟙 bmNerve.{u}) :
    v ∈ (bmBimoduleObjects (𝟙 bmNerve.{u})).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex v ≤
      Subcomplex.largestWith _ 0 fun v => ∀ e, IsInertOver bmProj e →
        IsInertOver (𝟙 bmNerve.{u} ≫ bmProj) ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    exact fun e he => by rw [Category.id_comp]; exact he
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- Every vertex of `Fun_{BM^⊗}(Assoc^⊗, Assoc^⊗_∓)` naming the
identity is in `Alg(C_∓)`. Catches the inert clause asked of every edge.
Catalogue: ht-def-bimodule-3. -/
theorem mem_bmSideAlgebras_of_toHom_eq_id (c : Fin 2)
    (v : (relativeFunctorSpace (bmAlgColour.{u} c) (bmAlgColour.{u} c)) _⦋0⦌)
    (hv : relativeFunctorSpace.toHom v = 𝟙 assNerve.{u}) :
    v ∈ (bmSideAlgebras (bmAlgColour.{u} c) c).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex v ≤ Subcomplex.largestWith _ 0 fun v => ∀ e,
      IsInertOver assProj e →
        IsInertOver (bmAlgColour c ≫ bmProj) ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    intro e he
    rw [show bmAlgColour c ≫ bmProj = assProj from rfl]
    exact he
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- The tautological bimodule restricts to the tautological algebras `a₋`, `a₊`.
Catalogue: ht-def-bimodule-3. -/
theorem bmBimoduleRestrict_idSection :
    relativeFunctorSpace.toHom ((bmBimoduleRestrict (𝟙 bmNerve.{u})).app _
      ⟨_, idSection_mem_bmBimoduleObjects⟩).1 = bmAlgColour 0 ∧
    relativeFunctorSpace.toHom ((bmBimoduleRestrict (𝟙 bmNerve.{u})).app _
      ⟨_, idSection_mem_bmBimoduleObjects⟩).2 = bmAlgColour 1 := by
  refine ⟨?_, ?_⟩
  · change relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp (bmAlgColour 0)
      (Category.comp_id _) (𝟙 bmNerve.{u})).app _ (vertexOfHom (𝟙 bmNerve.{u})
        (p := 𝟙 bmNerve.{u}) (Category.id_comp _))) = _
    rw [toHom_precomp', toHom_vertexOfHom, Category.comp_id]
  · change relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp (bmAlgColour 1)
      (Category.comp_id _) (𝟙 bmNerve.{u})).app _ (vertexOfHom (𝟙 bmNerve.{u})
        (p := 𝟙 bmNerve.{u}) (Category.id_comp _))) = _
    rw [toHom_precomp', toHom_vertexOfHom, Category.comp_id]

/-- A fibre has a vertex exactly if the map reaches its point. -/
theorem nonempty_fiber_iff {X Y : SSet.{u}} (p : X ⟶ Y) (y : Y _⦋0⦌) :
    Nonempty ((fiber p y) _⦋0⦌) ↔ y ∈ Set.range (p.app (op ⦋0⦌)) :=
  ⟨fun ⟨v⟩ => ⟨(pullback.fst _ _ : fiber p y ⟶ X).app _ v,
      (congrArg (fun φ : fiber p y ⟶ Y => φ.app _ v) pullback.condition).trans
        (bmOp_const_app_zero _ _)⟩,
    fun ⟨x, hx⟩ => ⟨ArrowVertex.pullbackMk x (yonedaEquiv (𝟙 Δ[0]))
      (hx.trans (bmOp_const_app_zero _ _).symm)⟩⟩

/-- `_ABMod_B(M)` has an object exactly if the pair of algebras of some bimodule is equivalent to
`(A, B)`, so it depends on `A` and `B` up to equivalence alone.  Catches `B` forgotten, and the
algebras asked to be equal to `A` and `B`.  Catalogue: ht-def-bimodule-3. -/
theorem nonempty_bmBimodulesOver_iff (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) :
    Nonempty ((bmBimodulesOver q A B) _⦋0⦌) ↔
      ∃ (M : (bmBimoduleObjects q : SSet.{u}) _⦋0⦌) (e : Edge ((bmBimoduleRestrict q).app _ M)
        ((bmSideAlgebras q 0).ι.app _ A, (bmSideAlgebras q 1).ι.app _ B)),
        IsInvertibleEdge _ e.edge :=
  (nonempty_fiber_iff _ _).trans ((Published3.InvertiblePathSpaceSanity.mem_range_finish_iff _
    _).trans (exists_congr fun _ => ⟨fun ⟨e, he, h₁, h₀⟩ => ⟨⟨e, h₁, h₀⟩, he⟩,
      fun ⟨e, he⟩ => ⟨e.edge, he, e.src_eq, e.tgt_eq⟩⟩))

/-- Non-instance: a `C^⊗` with no vertices is not bitensored (an ∞-operad has an object over
`⟨0⟩`). Catches the fibration-of-∞-operads clause dropped.
Catalogue: ht-def-bitensored-infinity-category. -/
theorem not_isBitensored_of_isEmpty [IsEmpty (C _⦋0⦌)] : ¬ IsBitensored q := fun h =>
  (h.1.2.1.2.2.2 0 Fin.elim0 fun i => i.elim0).elim fun x _ => isEmptyElim x

/-- In a bitensored `C^⊗`, every `(A, M, B)` over `(a₋, m, a₊)` has a coCartesian lift
`(A, M, B) → A ⊗ M ⊗ B` of the active map to `m`. Catches coCartesianness asked over `N(Fin∗)`
instead of over `BM^⊗`. Catalogue: ht-def-bitensored-infinity-category. -/
theorem IsBitensored.exists_act {q : C ⟶ bmNerve.{u}} (h : IsBitensored q) (x : C _⦋0⦌)
    (hx : q.app _ x = bmVertex BM.bmOpTriple) :
    ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ q.app _ e = bmEdge BM.actTriple ∧ IsCocartesianEdge q e :=
  h.2.2 x (bmEdge BM.actTriple) (by rw [bmNerve_δ_one_bmEdge, hx])

end SSet

/-- Agreement (HA §4.3, EGNO 7.8.25): Mathlib's regular bimodule is `A` with both actions the
multiplication of `A`. Catalogue: ht-def-bimodule-4. -/
theorem Bimod.regular_agreement {C : Type u} [Category.{u} C] [MonoidalCategory C]
    (A : Mon C) : (Bimod.regular A).X = A.X ∧ (Bimod.regular A).actLeft = MonObj.mul (X := A.X) ∧
      (Bimod.regular A).actRight = MonObj.mul (X := A.X) := ⟨rfl, rfl, rfl⟩

/-- Degenerate case: the regular bimodule of the trivial monoid `𝟙_ C` is `𝟙_ C` with left action
the unitor `λ_ (𝟙_ C)`. Catalogue: ht-def-bimodule-4. -/
theorem Bimod.regular_trivial {C : Type u} [Category.{u} C] [MonoidalCategory C] :
    (Bimod.regular (Mon.trivial C)).X = 𝟙_ C ∧
      (Bimod.regular (Mon.trivial C)).actLeft = (λ_ (𝟙_ C)).hom := ⟨rfl, rfl⟩

end

end
