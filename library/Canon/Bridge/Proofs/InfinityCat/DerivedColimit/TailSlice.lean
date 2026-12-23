import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Colimit
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialHorn
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Colimit cocones in a full subcategory of a differential graded nerve

Let `T` be the apex of a cocone on a diagram of objects in `P` that is universal for `P`.  A
simplex of the slim slice under the diagram is the same as a simplex of one dimension more whose
first vertex is `T` and whose others lie in `P`.  So an edge from `T` to an object `R` of `P` along
which morphisms into `P` extend gives a colimit cocone with apex `R`.

## Main results

* `InfinityCat.DGNerve.exists_isTail`, `InfinityCat.DGNerve.IsTail.eq_left`,
  `InfinityCat.DGNerve.IsTail.eq_right`: the correspondence.
* `InfinityCat.DGNerve.exists_isColimitCocone_of_topCocone`: the colimit cocone.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex Canon.RelativeJoin

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The full subcategory of the differential graded nerve on a set of objects. -/
abbrev objectsIn (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] (P : Set C) :
    (dgNerve k C).Subcomplex :=
  fullSubcomplex (dgNerve k C) {x | Simplex.obj x 0 ∈ P}

/-- A simplex lies in the full subcategory when all its vertices lie in the set. -/
theorem mem_objectsIn_iff {P : Set C} {n : ℕ} (x : Simplex k C n) :
    x ∈ (objectsIn k P).obj (op ⦋n⦌) ↔ ∀ w, x.obj w ∈ P :=
  ⟨fun h w => h (SimplexCategory.const ⦋0⦌ ⦋n⦌ w), fun h _ => h _⟩

/-- Simplices of dimension zero with the same vertex are equal. -/
theorem simplex_zero_ext {x y : Simplex k C 0} (h : x.obj 0 = y.obj 0) : x = y := by
  have hobj : x.obj = y.obj := funext fun i => by rwa [Fin.fin_one_eq_zero i]
  refine Simplex.ext_rawValue hobj fun m i j c hc => ?_
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  rw [rawValue_eq _ hc, rawValue_eq _ hc]
  cases m with
  | zero =>
    rw [x.f_self, y.f_self]
    exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X) h
  | succ m =>
    rw [x.f_eq_zero _ _ _ _ _ fun hs => hs.lt.false, y.f_eq_zero _ _ _ _ _ fun hs => hs.lt.false]
    exact zero_heq h h rfl

/-- Edges of extension correspond along equal vertices. -/
theorem IsExtensionEdge.congr {X₀ X₁ Y₀ Y₁ V V' : C} (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁) (hV : V = V')
    {e : (hom (k := k) X₀ X₁).X 0} {e' : (hom (k := k) Y₀ Y₁).X 0} (he : HEq e e')
    (h : IsExtensionEdge e V) : IsExtensionEdge e' V' := by
  subst h₀ h₁ hV
  obtain rfl := eq_of_heq he
  exact h

/-- The faces of a boundary agree on their common faces. -/
theorem map_boundaryFace_comm {X : SSet.{t}} {n : ℕ}
    (σ : (∂Δ[n + 2] : SSet.{t}) ⟶ X) {j l : Fin (n + 2)} (h : j ≤ l) :
    X.map (SimplexCategory.δ l).op (SSet.yonedaEquiv (boundary.ι j.castSucc ≫ σ)) =
      X.map (SimplexCategory.δ j).op (SSet.yonedaEquiv (boundary.ι l.succ ≫ σ)) := by
  have e : stdSimplex.δ l ≫ boundary.ι.{t} j.castSucc =
      stdSimplex.δ j ≫ boundary.ι.{t} l.succ := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
      boundary.ι_ι]
    exact (stdSimplex.δ_comp_δ h).symm
  refine (SSet.yonedaEquiv_naturality _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_naturality _ _).symm)
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun u => SSet.yonedaEquiv (u ≫ σ)) e

variable {P : Set C} {K : SSet.{max u v}} {p : K ⟶ (objectsIn k P : SSet.{max u v})} {T : C}
  (c : TopCocone (p ≫ (objectsIn k P).ι) T) {n m : ℕ}

/-- The simplex of one dimension more through which a simplex of the slim slice is read. -/
def IsTail (z : (slimSlice p) _⦋n⦌) (y : Simplex k C (n + 1)) : Prop :=
  y.obj 0 = T ∧ y.map (Fin.succOrderEmb _).toOrderHom = (slimSlice.apex z).1 ∧
    ∀ (a : ℕ) (κ : K _⦋a⦌),
      IsThrough (c.simplex κ) y ((slimSlice.family z).app (op ⦋a⦌) κ).1

variable {c}

/-- The further vertices of a tail lie in the set. -/
theorem IsTail.obj_succ_mem {z : (slimSlice p) _⦋n⦌} {y : Simplex k C (n + 1)} (h : IsTail c z y)
    (j : Fin (n + 1)) : y.obj j.succ ∈ P := by
  rw [show y.obj j.succ = ((slimSlice.apex z).1 : Simplex k C n).obj j from
    congrFun (congrArg Simplex.obj h.2.1) j]
  exact (mem_objectsIn_iff _).1 (slimSlice.apex z).2 j

/-- The family of a simplex of the slim slice is natural, on joins. -/
theorem family_natural (z : (slimSlice p) _⦋n⦌) {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1))
    (κ : K _⦋a⦌) :
    ((slimSlice.family z).app (op ⦋b⦌)
        (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ)).1 =
      Simplex.map ((slimSlice.family z).app (op ⦋a⦌) κ).1 (joinHom f OrderHom.id) := by
  rw [NatTrans.naturality_apply (slimSlice.family z)]
  exact congrArg (Simplex.map ((slimSlice.family z).app (op ⦋a⦌) κ).1)
    (OrderHom.ext _ _ (funext fun w => rfl))

/-- Every simplex of the slim slice has a tail. -/
theorem exists_isTail (hc : c.IsUniversal P) (z : (slimSlice p) _⦋n⦌) : ∃ y, IsTail c z y := by
  have hr : ∀ a κ, Simplex.map ((slimSlice.family z).app (op ⦋a⦌) κ).1 (joinRight a n) =
      ((slimSlice.apex z).1 : Simplex k C n) := fun a κ =>
    (congrArg (Simplex.map _) (OrderHom.ext _ _ (funext fun w => rfl))).trans
      (congrArg Subtype.val (slimSlice.family_right z (op ⦋a⦌) κ))
  have hl : ∀ a κ, Simplex.map ((slimSlice.family z).app (op ⦋a⦌) κ).1 (joinLeft a n) =
      (p ≫ (objectsIn k P).ι).app (op ⦋a⦌) κ := fun a κ =>
    (congrArg (Simplex.map _) (OrderHom.ext _ _ (funext fun w => rfl))).trans
      (congrArg Subtype.val (slimSlice.family_left z (op ⦋a⦌) κ))
  obtain ⟨y, hy₀, hy₁, hy⟩ := hc.exists_tail ((slimSlice.apex z).1 : Simplex k C n)
    (fun j => (mem_objectsIn_iff _).1 (slimSlice.apex z).2 j)
    (fun a κ => ((slimSlice.family z).app (op ⦋a⦌) κ).1) hl hr
    (fun f κ => family_natural z f κ)
  exact ⟨y, hy₀, hy₁, hy⟩

/-- A simplex of the slim slice has one tail. -/
theorem IsTail.eq_right (hc : c.IsUniversal P) {z : (slimSlice p) _⦋n⦌}
    {y y' : Simplex k C (n + 1)} (h : IsTail c z y) (h' : IsTail c z y') : y = y' :=
  hc.eq_of_isThrough h.1 h'.1 (h.2.1.trans h'.2.1.symm) h.obj_succ_mem _ h.2.2 h'.2.2

/-- A tail determines the simplex of the slim slice. -/
theorem IsTail.eq_left {z z' : (slimSlice p) _⦋n⦌} {y : Simplex k C (n + 1)} (h : IsTail c z y)
    (h' : IsTail c z' y) : z = z' := by
  refine Subtype.ext (Prod.ext (SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun κ => ?_)
    (Subtype.ext (h.2.1.symm.trans h'.2.1)))
  exact Subtype.ext ((h.2.2 a.unop.len κ).unique (h'.2.2 a.unop.len κ))

/-- The identity extended by a first vertex is the identity. -/
theorem extendFirst_id : extendFirst (OrderHom.id (α := Fin (n + 1))) = OrderHom.id :=
  OrderHom.ext _ _ (funext (Fin.cases rfl fun _ => rfl))

/-- The identity extended by a last vertex is the identity. -/
theorem extendLast_id : extendLast (OrderHom.id (α := Fin (n + 1))) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun w => ?_)
  obtain rfl | ⟨w, rfl⟩ : w = Fin.last _ ∨ ∃ w' : Fin (n + 1), w = w'.castSucc :=
    (eq_or_ne w (Fin.last _)).imp_right fun h =>
      (Fin.exists_castSucc_eq.2 h).imp fun _ e => e.symm
  · exact extendLast_last _
  · exact extendLast_castSucc _ w

/-- Restriction of a simplex of the slim slice restricts its tail. -/
theorem IsTail.map {z : (slimSlice p) _⦋n⦌} {y : Simplex k C (n + 1)} (h : IsTail c z y)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    IsTail c ((slimSlice p).map θ.op z) (y.map (extendFirst θ.toOrderHom)) := by
  refine ⟨h.1, ?_, fun a κ => ?_⟩
  · exact congrArg (fun x : Simplex k C n => x.map θ.toOrderHom) h.2.1
  · have h' := (h.2.2 a κ).map OrderHom.id θ.toOrderHom
    rw [extendLast_id] at h'
    have e : (((slimSlice.family ((slimSlice p).map θ.op z)).app (op ⦋a⦌) κ).1 :
        Simplex k C (a + m + 1)) = Simplex.map ((slimSlice.family z).app (op ⦋a⦌) κ).1
          (joinHom OrderHom.id θ.toOrderHom) :=
      congrArg (Simplex.map ((slimSlice.family z).app (op ⦋a⦌) κ).1)
        (OrderHom.ext _ _ (funext fun w => rfl))
    rw [e]
    exact h'

/-- Simplices with first vertex the apex and the others in the set are tails. -/
theorem exists_of_tail (y : Simplex k C (n + 1)) (hy₀ : y.obj 0 = T)
    (hyP : ∀ j : Fin (n + 1), y.obj j.succ ∈ P) : ∃ z : (slimSlice p) _⦋n⦌, IsTail c z y := by
  choose z hz using fun (a : ℕ) (κ : K _⦋a⦌) =>
    exists_isThrough (c.simplex κ) y ((c.last κ).trans hy₀.symm)
  have hmem : ∀ a κ, z a κ ∈ (objectsIn k P).obj (op ⦋a + n + 1⦌) := fun a κ => by
    refine (mem_objectsIn_iff _).2 fun w => ?_
    rcases Nat.lt_or_ge (w : ℕ) (a + 1) with hw | hw
    · rw [show (z a κ).obj w = ((p ≫ (objectsIn k P).ι).app (op ⦋a⦌) κ).obj ⟨w, hw⟩ from
        congrFun (congrArg Simplex.obj ((hz a κ).map_left.trans (c.map_castSucc κ))) ⟨w, hw⟩]
      exact (mem_objectsIn_iff _).1 (p.app (op ⦋a⦌) κ).2 _
    · obtain ⟨j, rfl⟩ : ∃ j, joinRight a n j = w :=
        ⟨⟨w - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hw)⟩
      rw [show (z a κ).obj (joinRight a n j) = y.obj j.succ from
        congrFun (congrArg Simplex.obj (hz a κ).map_right) j]
      exact hyP j
  let v : (objectsIn k P : SSet.{max u v}) _⦋n⦌ :=
    ⟨y.map (Fin.succOrderEmb _).toOrderHom, (mem_objectsIn_iff _).2 hyP⟩
  let h : K ⟶ joinShift n (objectsIn k P : SSet.{max u v}) :=
    { app := fun a => ↾fun κ => ⟨z a.unop.len κ, hmem a.unop.len κ⟩
      naturality := fun a b g => ConcreteCategory.hom_ext _ _ fun κ => Subtype.ext (by
        show z b.unop.len (K.map g κ) = Simplex.map (z a.unop.len κ) (joinMap n g.unop).toOrderHom
        have e : (joinMap n g.unop).toOrderHom = joinHom g.unop.toOrderHom OrderHom.id :=
          OrderHom.ext _ _ (funext fun w => rfl)
        have h' := (hz a.unop.len κ).map g.unop.toOrderHom OrderHom.id
        rw [extendFirst_id, c.map_extendLast] at h'
        rw [e]
        exact (hz _ _).unique h') }
  refine ⟨⟨(h, v), fun a κ => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩, hy₀, rfl, hz⟩
  · show Simplex.map (z a.unop.len κ) (leftIncl n a.unop).toOrderHom = _
    rw [show (leftIncl n a.unop).toOrderHom = joinLeft a.unop.len n from
      OrderHom.ext _ _ (funext fun w => rfl), (hz _ κ).map_left, c.map_castSucc]
    rfl
  · show Simplex.map (z a.unop.len κ) (rightIncl n a.unop).toOrderHom = _
    rw [show (rightIncl n a.unop).toOrderHom = joinRight a.unop.len n from
      OrderHom.ext _ _ (funext fun w => rfl), (hz _ κ).map_right]

/-- An extension at the start of a face is a face. -/
theorem extendFirst_δ (j : Fin (n + 2)) :
    extendFirst (SimplexCategory.δ j).toOrderHom = (SimplexCategory.δ j.succ).toOrderHom := by
  refine OrderHom.ext _ _ (funext fun w => ?_)
  induction w using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero j).symm
  | succ w => exact (Fin.succ_succAbove_succ j w).symm

/-- The tails of a boundary in the slim slice form an initial horn, and a filler of that horn is
the tail of a filler of the boundary. -/
theorem isStronglyInitial_of_isExtensionEdge [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : c.IsUniversal P) {R : C} {e : (hom (k := k) T R).X 0}
    (hext : ∀ V ∈ P, IsExtensionEdge e V) {y₀ : Simplex k C 1} {s : (slimSlice p) _⦋0⦌}
    (hs : IsTail c s y₀) (hR : y₀.obj 1 = R) (he : HEq (y₀.rawValue 0 0 1 Fin.elim0) e) :
    IsStronglyInitial s := by
  intro n σ hσ
  let z : Fin (n + 2) → (slimSlice p) _⦋n⦌ := fun j =>
    SSet.yonedaEquiv (boundary.ι j ≫ σ)
  choose y hy using fun j => exists_isTail hc (z j)
  let f : ∀ (j : Fin (n + 3)) (_ : j ≠ 0), (Δ[n + 1] : SSet.{max u v}) ⟶ dgNerve k C :=
    fun j hj => SSet.yonedaEquiv.symm (y (j.pred hj))
  have hcompat : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hl
    have hjl' : j < l := Fin.succ_lt_succ_iff.1 hjl
    simp only [f, Fin.pred_succ]
    refine (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ l) _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ _) _).symm)
    refine congrArg SSet.yonedaEquiv.symm ?_
    show (y j).map (SimplexCategory.δ l).toOrderHom =
      (y l).map (SimplexCategory.δ _).toOrderHom
    obtain _ | n := n
    · refine simplex_zero_ext ?_
      have h1 : (j : ℕ) < l := hjl'
      obtain rfl : j = 0 := Fin.ext (show (j : ℕ) = 0 by omega)
      obtain rfl : l = 1 := Fin.ext (show (l : ℕ) = 1 by omega)
      exact (hy 0).1.trans (hy 1).1.symm
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjl')
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hjl')
    rw [show (j.castSucc.succ).castPred (Fin.ne_last_of_lt hjl) = j.succ from Fin.ext rfl,
      ← extendFirst_δ, ← extendFirst_δ]
    refine ((hy j.castSucc).map (SimplexCategory.δ l)).eq_right hc ?_
    have key : (slimSlice p).map (SimplexCategory.δ l).op (z j.castSucc) =
        (slimSlice p).map (SimplexCategory.δ j).op (z l.succ) :=
      map_boundaryFace_comm σ (Fin.le_def.2 (Nat.lt_succ_iff.1 hjl'))
    exact key ▸ (hy l.succ).map (SimplexCategory.δ j)
  obtain ⟨σ', hσ'⟩ := hcompat.exists_desc
  have hcov : ∀ j : Fin (n + 2), Horn.Covered (0 : Fin (n + 3))
      (SimplexCategory.δ j.succ).toOrderHom := fun j =>
    ⟨j.succ, Fin.succ_ne_zero j, fun a => Fin.succAbove_ne _ a⟩
  have hval : ∀ j : Fin (n + 2),
      Horn.value σ' (SimplexCategory.δ j.succ).toOrderHom (hcov j) = y j := fun j => by
    have h := congrArg SSet.yonedaEquiv (hσ' j.succ (Fin.succ_ne_zero j))
    simp only [f, Fin.pred_succ, Equiv.apply_symm_apply] at h
    refine Eq.trans ?_ h
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (σ'.app (op ⦋n + 1⦌)) (Subtype.ext ?_)
    rfl
  let pair : Fin (1 + 1) →o Fin (n + 1 + 1) :=
    extendFirst (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).toOrderHom
  have hpair : (y (Fin.last (n + 1))).map pair = y₀ := by
    refine ((hy (Fin.last (n + 1))).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).eq_right hc ?_
    have key : (slimSlice p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (z (Fin.last (n + 1))) =
        s := by
      rw [← hσ]
      simp only [z]
      rw [SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply σ]
      refine congrArg (σ.app (op ⦋0⦌)) (Subtype.ext ?_)
      exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun w => Fin.succAbove_last_apply 0)))
    exact key ▸ hs
  have hcov₀ : Horn.Covered (0 : Fin (n + 3))
      ((SimplexCategory.δ (Fin.last (n + 1)).succ).toOrderHom.comp pair) :=
    ⟨(Fin.last (n + 1)).succ, Fin.succ_ne_zero _, fun a => Fin.succAbove_ne _ _⟩
  have hedge : Horn.value σ' _ hcov₀ = y₀ := by
    rw [← hpair, ← hval (Fin.last (n + 1)), Horn.value_map]
  let α₀ := (SimplexCategory.δ (Fin.last (n + 1)).succ).toOrderHom.comp pair
  have hα0 : α₀ 0 = 0 := Fin.succ_succAbove_zero (Fin.last (n + 1))
  have hα1 : α₀ 1 = Horn.innerVertices n 0 := by
    show (Fin.last (n + 1)).succ.succAbove (Fin.succ (0 : Fin (n + 1))) = _
    rw [Fin.succ_succAbove_succ, Fin.succAbove_last_apply]
    rfl
  have hobj₀ : Horn.vertex σ' 0 = T := by
    refine (congrArg (Horn.vertex σ') hα0).symm.trans ?_
    rw [← hs.1, ← hedge, Horn.value_obj]
    rfl
  have hobj₁ : Horn.vertex σ' (Horn.innerVertices n 0) = R := by
    rw [← hα1, ← hR, ← hedge, Horn.value_obj]
    rfl
  have hV : Horn.vertex σ' (Fin.last (n + 2)) ∈ P := by
    have e : (SimplexCategory.δ (0 : Fin (n + 2)).succ).toOrderHom (Fin.last n).succ =
        Fin.last (n + 2) := by
      show (0 : Fin (n + 2)).succ.succAbove (Fin.last n).succ = _
      rw [Fin.succ_succAbove_succ, Fin.succAbove_zero_apply]
      rfl
    rw [← e, show Horn.vertex σ' ((SimplexCategory.δ (0 : Fin (n + 2)).succ).toOrderHom
      (Fin.last n).succ) = (y 0).obj (Fin.last n).succ from
        (congrFun ((Horn.value_obj σ' _ (hcov 0)).symm.trans (congrArg Simplex.obj (hval 0))) _)]
    exact (hy 0).obj_succ_mem _
  have hv : IsExtensionEdge (Horn.initialEdge σ') (Horn.vertex σ' (Fin.last (n + 2))) := by
    refine (hext _ hV).congr hobj₀.symm hobj₁.symm rfl (he.symm.trans ?_)
    refine (rawValue_heq hedge.symm rfl rfl rfl fun _ => rfl).trans ?_
    have hch : IsChain (0 : Fin (1 + 1)) 1 Fin.elim0 :=
      ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    have hvv : Horn.simplex σ' α₀ hcov₀ = Horn.value σ' α₀ hcov₀ := Simplex.castObj_eq _ _ _
    refine (rawValue_heq hvv.symm rfl rfl rfl fun _ => rfl).trans
      ((heq_of_eq ((rawValue_eq _ hch).trans (Horn.chainValue_map σ' α₀ hcov₀ 0 1 _ hch).symm)).trans ?_)
    have hcv : ∀ (a a' b b' : Fin (n + 3)) (c c' : Fin 0 → Fin (n + 3)), a = a' → b = b' →
        HEq (Horn.chainValue σ' 0 a b c) (Horn.chainValue σ' 0 a' b' c') := by
      rintro a _ b _ c c' rfl rfl
      obtain rfl : c = c' := funext fun t => t.elim0
      rfl
    exact hcv _ _ _ _ _ _ hα0 hα1
  obtain ⟨w, hw⟩ := Horn.exists_initial_filler σ' hv
  have hface : ∀ j : Fin (n + 2), w.map (extendFirst (SimplexCategory.δ j).toOrderHom) = y j :=
    fun j => by rw [extendFirst_δ, hw _ (hcov j), hval]
  have hw₀ : w.obj 0 = T :=
    (congrArg w.obj (extendFirst_zero _).symm).trans
      ((congrFun (congrArg Simplex.obj (hface 0)) 0).trans (hy 0).1)
  have hwP : ∀ j : Fin (n + 1 + 1), w.obj j.succ ∈ P := fun j => by
    obtain ⟨i, j', hj⟩ : ∃ (i : Fin (n + 2)) (j' : Fin (n + 1)),
        i.succAbove j' = j := by
      obtain ⟨i, hi⟩ := exists_ne j
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hi.symm
      exact ⟨i, j', hj'⟩
    subst hj
    rw [show w.obj (i.succAbove j').succ = (y i).obj j'.succ from
      (congrArg w.obj (extendFirst_succ (SimplexCategory.δ i).toOrderHom j').symm).trans
        (congrFun (congrArg Simplex.obj (hface i)) _)]
    exact (hy i).obj_succ_mem _
  obtain ⟨Z, hZ⟩ := exists_of_tail (p := p) (c := c) w hw₀ hwP
  refine ⟨SSet.yonedaEquiv.symm Z, boundary.hom_ext fun j => ?_⟩
  rw [← Category.assoc, boundary.ι_ι]
  refine (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ j) Z).trans
    (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
  have h := hZ.map (SimplexCategory.δ j)
  rw [hface j] at h
  exact h.eq_left (hy j)

/-- An edge of extension out of a universal apex gives a colimit cocone on the diagram, with
apex the end of the edge. -/
theorem exists_isColimitCocone_of_topCocone [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : c.IsUniversal P) {R : C} (hR : R ∈ P) (y₀ : Simplex k C 1) (h₀ : y₀.obj 0 = T)
    (h₁ : y₀.obj 1 = R) {e : (hom (k := k) T R).X 0} (he : HEq (y₀.rawValue 0 0 1 Fin.elim0) e)
    (hext : ∀ V ∈ P, IsExtensionEdge e V) :
    ∃ (h : K ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v}))
      (x : (objectsIn k P : SSet.{max u v}) _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x.1.obj 0 = R := by
  obtain ⟨s, hs⟩ := exists_of_tail (p := p) (c := c) y₀ h₀ fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact (congrArg (· ∈ P) h₁).mpr hR
  obtain ⟨h, hp, hh, -⟩ := slimSlice.exists_isColimitCocone
    (isStronglyInitial_of_isExtensionEdge hc hext hs h₁ he)
  exact ⟨h, slimSlice.apex s, hp, hh,
    (congrFun (congrArg Simplex.obj hs.2.1) 0).symm.trans h₁⟩

end InfinityCat.DGNerve
