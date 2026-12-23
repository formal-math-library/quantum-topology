import Canon.AlgebraicTopology.Theta.KMorphisms
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction

/-!
# Identities, mapping spaces and loopings of a presheaf of spaces on `Θ_n`

The identities maps of a presheaf of spaces `C` on `Θ_n`, its source-target map into the space
of boundaries of `k`-cells, the mapping spaces, and the mapping presheaves `Map_C(x, y)` with
the iterated looping `Ω^k`. The spaces of endomorphisms are in `EndSpace`, the E_k-monoidal
structures recorded by deloopings in `EkMonoidal`.

For the spaces of `k`-morphisms and of objects and the source and target maps see `KMorphisms`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial unitInterval

namespace CategoryTheory.Theta

variable {n : ℕ}

/-- The canonical map `c_k → c_i` for `i ≤ k`, composed of the degeneracies `c_{j+1} → c_j`.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-identity-morphisms-map. -/
def cellDegeneracies (n i k : ℕ) (h : k ≤ n) (hik : i ≤ k) :
    cell n k h ⟶ cell n i (hik.trans h) :=
  match k, h, hik with
  | 0, _, hik => eqToHom (by obtain rfl := Nat.le_zero.mp hik; rfl)
  | k + 1, h, hik => if hk : i = k + 1 then eqToHom (by subst hk; rfl) else
      cellDegeneracy n k h ≫ cellDegeneracies n i k (Nat.le_of_succ_le h) (by omega)

/-- The identities map `id : C(c_i) → C(c_k)`, `C` evaluated on `c_k → c_i`.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-identity-morphisms-map. -/
def identities (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (i k : ℕ) (hik : i ≤ k) (h : k ≤ n) :
    C.obj (op (cell n i (hik.trans h))) ⟶ C.obj (op (cell n k h)) :=
  C.map (cellDegeneracies n i k h hik).op

/-- The source-target map `(s, t)` from `C(c_k)` to the model `cellBoundarySpace` of `C(∂c_k)`:
the component at `C` of `(cellBoundarySpace n k h).restrict`.
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-source-target-map. -/
def sourceTarget (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n) :
    C.obj (op (cell n k h)) ⟶ (cellBoundarySpace n k h).obj.obj C :=
  (cellBoundarySpace n k h).restrict.app C

/-- The mapping space `Map_C(x, y)` of k-morphisms from `x` to `y`, for a point `b` of the
model `cellBoundarySpace` of `C(∂c_k)`: the homotopy pullback of `sourceTarget` and the point
`b` (for `k = 0`, all of
`C(c_0)`).
The print has (x, y) : ∂c_{k−1} → C and ⸢i-morphisms⸣; read ∂c_k and k-morphisms, by its
bottom arrow ∗ → C(∂c_k). For k ≥ 1 a point of C(∂c_k) is a pair of (k−1)-morphisms with a
path joining their (s, t) (`cellBoundarySpace_succ_obj`). Pullback rendered as the path-space
homotopy pullback. Any presheaf; the print's C is a Segal sheaf (Theorem 2.21).
See more: Ayala–Francis, The cobordism hypothesis, Terminology 2.23, p. 13.
Catalogue: qt-def-mapping-space. -/
abbrev mappingSpace (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n)
    (b : (cellBoundarySpace n k h).obj.obj C) : TopCat.{u} :=
  TopCat.of (ContinuousMap.HomotopyPullback (sourceTarget C k h).hom
    (ContinuousMap.const PUnit.{u + 1} b))

/-- The vertices `0` (`b = false`) and `1` (`b = true`) of the suspension: `c_0 → [1](T)`.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def suspendVertex (n : ℕ) (T : Theta n) (b : Bool) :
    cell (n + 1) 0 (Nat.zero_le _) ⟶ (suspend n).obj T :=
  Quiver.Hom.op ⟨(SimplexCategory.const ⦋0⦌ ⦋1⦌ (cond b 1 0)).op, fun _ j _ => by
    rcases j with ⟨x, hj⟩
    rcases x with _ | ⟨g, hg⟩
    exacts [absurd rfl hj, absurd (Fintype.card_le_of_surjective _ hg) (by
      simp only [Nat.reduceAdd, Fintype.card_fin, zero_add, Fintype.card_unique,
        Nat.not_ofNat_le_one, not_false_eq_true])]⟩

/-- The mapping (∞,n)-category `Map_C(x, y)` of objects `x, y`: at `T`, the homotopy fibre of
`C([1](T)) → C(c_0) × C(c_0)` (the two vertices) over `(x, y)`.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def homPresheaf (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (x y : objects C) :
    (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  have hE : IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase :=
    ⟨fun ⟨x, hx⟩ => by
      rcases x with _ | ⟨g, hg⟩
      exacts [hx rfl, absurd (Fintype.card_le_of_surjective _ hg) (by
        simp only [Nat.reduceAdd, Fintype.card_fin, zero_add, Fintype.card_unique,
          Nat.not_ofNat_le_one, not_false_eq_true])]⟩
  have hv : ∀ {T T' : Theta n} (g : T ⟶ T') (b : Bool),
      suspendVertex n T b ≫ (suspend n).map g = suspendVertex n T' b := fun _ _ =>
    Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ j _ _ => (hE.false j).elim)
  let ends (T : Theta n) : C(C.obj (op ((suspend n).obj T)), objects C × objects C) :=
    ⟨fun z => (C.map (suspendVertex n T false).op z, C.map (suspendVertex n T true).op z),
      (C.map _).hom.continuous.prodMk (C.map _).hom.continuous⟩
  { obj T := TopCat.of (ContinuousMap.HomotopyPullback (ends T.unop)
      (ContinuousMap.const PUnit.{u + 1} (x, y)))
    map {T T'} g := TopCat.ofHom
      { toFun p := ⟨(p.1.1, C.map ((suspend n).map g.unop).op p.1.2.1, p.1.2.2), by
          refine p.2.1.trans (Prod.ext ?_ ?_) <;>
          · change _ = (C.map _ ≫ C.map _) _
            rw [← C.map_comp, ← op_comp, hv]; rfl, p.2.2⟩
        continuous_toFun := .subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
          (((C.map _).hom.continuous.comp (continuous_fst.comp (continuous_snd.comp
            continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_snd.comp
              continuous_subtype_val)))) _ }
    map_id T := TopCat.hom_ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (Prod.ext
      (by
        change C.map ((suspend n).map (𝟙 T.unop)).op p.1.2.1 = p.1.2.1
        simp only [Functor.map_id, op_id, TopCat.hom_id, ContinuousMap.const_apply,
          ContinuousMap.id_apply]) rfl)))
    map_comp g g' := TopCat.hom_ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl
      (Prod.ext (by
        change C.map ((suspend n).map (g ≫ g').unop).op p.1.2.1 =
          C.map ((suspend n).map g'.unop).op (C.map ((suspend n).map g.unop).op p.1.2.1)
        simp only [unop_comp, Functor.map_comp, op_comp, TopCat.hom_comp,
          ContinuousMap.const_apply, ContinuousMap.comp_apply]) rfl))) }

/-- The identity loop `1_x ∈ Map_C(x, x)(c_0)`: the degenerate edge on `x`, constant paths.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def idLoop (C : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}) (x : objects C) :
    objects (homPresheaf C x x) :=
  have hE : IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase :=
    ⟨fun ⟨x, hx⟩ => by
      rcases x with _ | ⟨g, hg⟩
      exacts [hx rfl, absurd (Fintype.card_le_of_surjective _ hg) (by
        simp only [Nat.reduceAdd, Fintype.card_fin, zero_add, Fintype.card_unique,
          Nat.not_ofNat_le_one, not_false_eq_true])]⟩
  let v (b : Bool) : cell (n + 1) 0 (by omega) ⟶ cell (n + 1) (0 + 1) (by omega) :=
    suspendVertex n (cell n 0 n.zero_le) b
  have hs : ∀ b, v b ≫ cellDegeneracy (n + 1) 0 (by omega) = 𝟙 _ := fun _ =>
    Quiver.Hom.unop_inj
      (Wreath.Hom.ext' (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
        fun _ j _ _ => (hE.false j).elim)
  have e : ∀ b, C.map (v b).op (C.map (cellDegeneracy (n + 1) 0 (by omega)).op x) = x :=
    fun b => by
      rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp, hs]
      simp only [op_id, Functor.map_id, TopCat.hom_id, ContinuousMap.id_apply]
  ⟨(ContinuousMap.const I (x, x), C.map (cellDegeneracy (n + 1) 0 (by omega)).op x, PUnit.unit),
    Prod.ext (e false).symm (e true).symm, rfl⟩

/-- The k-fold looping `Ω^k_x C` of a pointed (∞,n+k)-category, an (∞,n)-category:
`Ω^0_x C = C` and `Ω^{k+1}_x C = Ω^k_{1_x}(Map_C(x, x))`.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def iteratedLooping (k : ℕ) {n : ℕ} (C : (Theta (n + k))ᵒᵖ ⥤ TopCat.{u}) (x : objects C) :
    (Theta n)ᵒᵖ ⥤ TopCat.{u} :=
  match k, C, x with
  | 0, C, _ => C
  | k + 1, C, x => iteratedLooping k (homPresheaf C x x) (idLoop C x)

/-- The action `Map_C(x, y) → Map_D(x', y')` of `α : C ⟶ D` with `α x = x'`, `α y = y'`: `α` on
the 1-morphism and on the path (for `x' = α x`, `y' = α y`: `Map_C(x, y) → Map_D(α x, α y)`).
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def homPresheafMap {C D : (Theta (n + 1))ᵒᵖ ⥤ TopCat.{u}} (α : C ⟶ D) {x y : objects C}
    {x' y' : objects D} (hx : α.app (op (cell (n + 1) 0 n.succ.zero_le)) x = x')
    (hy : α.app (op (cell (n + 1) 0 n.succ.zero_le)) y = y') :
    homPresheaf C x y ⟶ homPresheaf D x' y' where
  app _ := TopCat.ofHom
    { toFun p := ⟨((ContinuousMap.prodMap (α.app _).hom (α.app _).hom).comp p.1.1,
          α.app _ p.1.2.1, PUnit.unit),
        Prod.ext ((congrArg (fun q : objects C × objects C => α.app _ q.1) p.2.1).trans
            (NatTrans.naturality_apply α _ _))
          ((congrArg (fun q : objects C × objects C => α.app _ q.2) p.2.1).trans
            (NatTrans.naturality_apply α _ _)),
        Prod.ext ((congrArg (fun q : objects C × objects C => α.app _ q.1) p.2.2).trans hx)
          ((congrArg (fun q : objects C × objects C => α.app _ q.2) p.2.2).trans hy)⟩
      continuous_toFun := .subtype_mk (((ContinuousMap.continuous_postcomp _).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk (((α.app _).hom.continuous.comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
            continuous_const)) _ }
  naturality _ _ g := TopCat.hom_ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl
    (Prod.ext (NatTrans.naturality_apply α ((suspend n).map g.unop).op p.1.2.1) rfl)))

variable (n) in
/-- Pointed presheaves on `Θ_n` (`Cat_{∗/n}` without the univalence condition): pairs `(C, x)`,
`x ∈ C(c_0)`, with the maps `α` such that `α x = y`; the category of elements of `C ↦ C(c_0)`.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
abbrev PointedPresheaf :=
  ((evaluation (Theta n)ᵒᵖ TopCat.{u}).obj (op (cell n 0 (Nat.zero_le n))) ⋙ forget TopCat).Elements

variable (n) in
/-- The looping `(C, x) ↦ (Map_C(x, x), 1_x)` of pointed presheaves, on a pointed map `α` the map
`Map_C(x, x) → Map_D(α x, α x)`, which preserves the identity loop.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def loopFunctor : PointedPresheaf.{u} (n + 1) ⥤ PointedPresheaf.{u} n where
  obj P := ⟨homPresheaf P.1 P.2 P.2, idLoop P.1 P.2⟩
  map {P Q} f := ⟨homPresheafMap f.1 f.2 f.2, by
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Prod.ext f.2 f.2) (Prod.ext ?_ rfl))
    exact (NatTrans.naturality_apply f.1 _ P.2).trans (congrArg (Q.1.map _) f.2)⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The action `Ω^k_x C → Ω^k_y D` of a pointed map `α : (C, x) → (D, y)` on k-fold loopings:
`α` for `k = 0`, and the action of `Map_C(x, x) → Map_D(y, y)`, which sends `1_x` to `1_y`, on
`Ω^k` for `k + 1`.
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def iteratedLoopingMap (k : ℕ) {n : ℕ} {P Q : PointedPresheaf.{u} (n + k)} (f : P ⟶ Q) :
    iteratedLooping k P.1 P.2 ⟶ iteratedLooping k Q.1 Q.2 :=
  match k, P, Q, f with
  | 0, _, _, f => f.1
  | k + 1, _, _, f => iteratedLoopingMap k ((loopFunctor (n + k)).map f)

/-- The functor `Ω^k` from pointed presheaves on `Θ_{n+k}` to presheaves on `Θ_n`,
`(C, x) ↦ Ω^k_x C`, on pointed maps `iteratedLoopingMap` (without the E_k-structure).
See more: Ayala–Francis, The cobordism hypothesis, §1.1, notation list, items 'Bk' and 'Ωk', p. 5.
Catalogue: qt-con-delooping-and-looping-of-monoidal-categories. -/
def iteratedLoopingFunctor (k : ℕ) {n : ℕ} :
    PointedPresheaf.{u} (n + k) ⥤ (Theta n)ᵒᵖ ⥤ TopCat.{u} where
  obj P := iteratedLooping k P.1 P.2
  map f := iteratedLoopingMap k f
  map_id P := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (congrArg (iteratedLoopingMap k) ((loopFunctor (n + k)).map_id P)).trans (ih _)
  map_comp f g := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (congrArg (iteratedLoopingMap k) ((loopFunctor (n + k)).map_comp f g)).trans
        (ih _ _)

end CategoryTheory.Theta
