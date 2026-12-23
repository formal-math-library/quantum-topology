/-
The pointed finite sets under the algebras of strings.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Inert
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.StringAlgebra
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The pointed finite sets under the algebras of strings

The projection of `Rex_k` to the category of pointed finite sets sends the algebra of strings to
the cut functor on ordinals: over an ordinal `[n]` lies the pointed set of its `n` steps.
-/

universe w u

open CategoryTheory Bicategory Simplicial SSet Opposite

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve

/-- The steps of the ordinals over `[N]` are their cells. -/
theorem steps_eq (I : Fin 1 → SimplexCategory) :
    steps.{u} I = (Over.forget (DeltaN.of I)).op ⋙ DeltaN.cut 1 :=
  CategoryTheory.Functor.ext (fun X => congrArg FinPtd.of (numCells_one X.unop.left).symm)
    fun _ _ _ => rfl

/-- The composite of a string over an interval with one member is this member. -/
theorem Str.restrict_comp_eval_heq {E : Type*} [Bicategory E] {n m : ℕ} {a : Fin (n + 1) → E}
    {b : Fin (m + 1) → E} {γ : Fin (m + 1) →o Fin (n + 1)} (h : a ∘ γ = b) {s : Fin m} {t : Fin n}
    (h₀ : γ s.castSucc = t.castSucc) (h₁ : γ s.succ = t.succ) :
    Str.restrict γ h ⋙ Pi.eval (fun s : Fin m => (b s.castSucc ⟶ b s.succ)) s ≍
      Pi.eval (fun t : Fin n => (a t.castSucc ⟶ a t.succ)) t := by
  subst h
  have key : ∀ {i j : Fin (n + 1)} (h : i ≤ j), i = t.castSucc → j = t.succ →
      Str.compose a (Chain.word h) ≍ Pi.eval (fun t : Fin n => (a t.castSucc ⟶ a t.succ)) t := by
    rintro _ _ h rfl rfl
    exact heq_of_eq (congrArg (Str.compose a) (Chain.word_step t))
  exact key _ h₀ h₁

namespace HasRightExactComposition

variable {k : Type w} [CommRing k] {E : Type u} [Bicategory.{w, w + 1} E]
  [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)] {I : Fin 1 → SimplexCategory}
  {x : Fin ((I 0).len + 1) → E} (hx : HasRightExactComposition k x)
  {p : duskinNerve (RexOp.{w} k) ⟶ NFin.{w + 2}}

/-- The projection of the algebra of strings to the category of pointed finite sets is the cut
functor on ordinals. -/
theorem strings_toHom_comp
    (hp : ∀ {X Y : RexOp.{w} k} (f : X ⟶ Y), p.app _ (cellEdge f) = ComposableArrows.mk₁ f.index) :
    hx.strings.toHom ≫ p = NDelta.overProj I ≫ NDelta.cut 1 := by
  refine Eq.trans (b := nerveMap (steps I)) ?_ (congrArg nerveMap (steps_eq I))
  have key : ∀ e : (NDelta.over I) _⦋1⦌,
      (hx.strings.toHom ≫ p).app _ e = (nerveMap (steps I)).app _ e := by
    intro e
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (p.app _) (toHom_app_edge hx.strings (nerve.edgeMk f))).trans ((hp _).trans ?_)
    refine Eq.trans ?_ (nerveMap_app_mk₁ (steps I) f).symm
    exact congrArg (fun f => ComposableArrows.mk₁ ((steps I).map f))
      (nerve.homEquiv_edgeMk f)
  refine nerve.hom_ext_of_edges (fun v => ?_) key
  rw [← SSet.δ_comp_σ_self_apply (0 : Fin 1) v]
  exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ (key _)).trans
    (SSet.δ_naturality_apply _ _ _).symm)

/-- The 1-cell of an inert map of ordinals sends a string to some of its members. -/
theorem isCoCartesianCell_cell {X Y : Over (DeltaN.of.{w + 2} I)} (f : Y ⟶ X)
    (hf : DeltaN.IsInert f.left) :
    IsCoCartesianCell (D := FinPtd.{w + 2}) (fun {_ _} f => RexOp.Hom.index f) (hx.cell f) := by
  have hγ := hf 0
  have hlt : ∀ s : Fin (Y.left.shape 0).len, Fin.val ((f.left 0).toOrderHom 0) + s <
      (X.left.shape 0).len := fun s => by
    have h := (hγ s.succ).symm.trans_lt (Fin.isLt _)
    rw [Fin.val_succ, ← add_assoc] at h
    exact Nat.lt_of_succ_lt_succ h
  have h₀ : ∀ s : Fin (Y.left.shape 0).len, (f.left 0).toOrderHom s.castSucc =
      (⟨_, hlt s⟩ : Fin (X.left.shape 0).len).castSucc := fun s => Fin.ext (hγ _)
  have h₁ : ∀ s : Fin (Y.left.shape 0).len, (f.left 0).toOrderHom s.succ =
      (⟨_, hlt s⟩ : Fin (X.left.shape 0).len).succ := fun s => Fin.ext (hγ _)
  have hw : ∀ i, (X.hom 0).toOrderHom ((f.left 0).toOrderHom i) = (Y.hom 0).toOrderHom i :=
    fun i => congrArg (fun g : Y.left ⟶ DeltaN.of I => (g 0).toOrderHom i) (Over.w f)
  have hc : ∀ {i j i' j' : Fin ((I 0).len + 1)} (h : i ≤ j) (h' : i' ≤ j'), i = i' → j = j' →
      hx.homCat h = hx.homCat h' := by
    rintro _ _ _ _ h h' rfl rfl
    rfl
  refine RexOp.isCoCartesianCell_of_heq (e := fun s => ⟨_, hlt s⟩) (fun s s' h => ?_)
    (fun i s => ?_) (fun s => ?_) fun s => ?_
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  · refine (steps_map_eq_some_iff f i s).trans ?_
    have h := congrArg Fin.val (h₀ s)
    have h' := congrArg Fin.val (h₁ s)
    rw [Fin.val_castSucc] at h
    rw [Fin.val_succ] at h'
    change Fin.val ((f.left 0).toOrderHom s.castSucc) ≤ Fin.val i ∧
      Fin.val i < Fin.val ((f.left 0).toOrderHom s.succ) ↔ _
    rw [h, h', Nat.lt_succ_iff, Fin.ext_iff]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  · exact hc ((Y.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ s))
      ((X.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ _))
        ((hw _).symm.trans (congrArg _ (h₀ s))) ((hw _).symm.trans (congrArg _ (h₁ s)))
  · exact Str.restrict_comp_eval_heq (comp_left f) (h₀ s) (h₁ s)

/-- The algebra of strings is an algebra of shape `[N]` in `Rex_k`: it lies over the cut functor,
and it sends the inert maps to coCartesian edges. -/
theorem exists_isDeltaAlg
    (hp : ∀ {X Y : RexOp.{w} k} (f : X ⟶ Y), p.app _ (cellEdge f) = ComposableArrows.mk₁ f.index)
    {C : SSet.{w + 2}} {t : C ⟶ duskinNerve (RexOp.{w} k)} {r : C ⟶ NDelta.{w + 2} 1}
    (sq : IsPullback t r p (NDelta.cut 1)) :
    ∃ A : NDelta.over I ⟶ C, A ≫ t = hx.strings.toHom ∧ IsDeltaAlg (NDelta.overProj I) r A := by
  refine ⟨sq.lift _ _ (hx.strings_toHom_comp hp), sq.lift_fst _ _ _, sq.lift_snd _ _ _,
    fun e _ he => IsCoCartesianEdge.of_isPullback sq ?_⟩
  rw [← NatTrans.comp_app_apply, sq.lift_fst]
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (toHom_app_edge hx.strings (nerve.edgeMk f)).symm ▸ ?_
  refine IsCoCartesianCell.isCoCartesianEdge hp ?_
  change IsCoCartesianCell _ (hx.cell (nerve.homEquiv (nerve.edgeMk f)).unop)
  rw [nerve.homEquiv_edgeMk]
  exact hx.isCoCartesianCell_cell f.unop he

end HasRightExactComposition

end ComparisonTheorems.TCPresentation
