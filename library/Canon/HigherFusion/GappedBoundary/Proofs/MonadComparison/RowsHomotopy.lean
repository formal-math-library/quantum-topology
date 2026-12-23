import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowGenerators
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.SimplexFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits

/-!
# Modules with equal rows

Two strict maps out of the cells of the walking right module into an injectively fibrant Segal
space are given, with paths between their values at the objects and at the letters. The paths
extend to all rows, as objects and letters generate these, and a homotopy on the rows extends to
all cells: so the second map is homotopic to one with the rows of the first.

## Main results

* `HigherFusion.exists_rowNerve_extension`: paths at objects and letters extend to the rows.
* `HigherFusion.exists_homotopic_of_rows`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace HigherFusion

open Canon (MultiSimplex IsInjectivelyFibrant mapSpace)

/-- A trivial fibration lifts an edge with both ends given. -/
theorem exists_edge_lift_of_rlp {P Q : SSet.{0}} {p : P ⟶ Q}
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) (x y : P _⦋0⦌) (e : Q _⦋1⦌)
    (hx : Q.δ 1 e = p.app _ x) (hy : Q.δ 0 e = p.app _ y) :
    ∃ f : P _⦋1⦌, P.δ 1 f = x ∧ P.δ 0 f = y ∧ p.app _ f = e := by
  obtain ⟨φ, hφ⟩ := Canon.BoundaryColimit.exists_desc_one
    ![SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.symm x]
  have := hp (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{0})).ι (inferInstanceAs (Mono _))
  have sq : CommSq φ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{0})).ι p
      (SSet.yonedaEquiv.symm e) := ⟨SSet.boundary.hom_ext fun j => by
    rw [← Category.assoc, hφ, SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases j
    · exact (SSet.yonedaEquiv_symm_comp y p).trans (congrArg SSet.yonedaEquiv.symm hy.symm)
    · exact (SSet.yonedaEquiv_symm_comp x p).trans (congrArg SSet.yonedaEquiv.symm hx.symm)⟩
  have hj : ∀ j : Fin 2, P.δ j (SSet.yonedaEquiv sq.lift) = ![y, x] j := fun j => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
      hφ]
    fin_cases j <;> exact Equiv.apply_symm_apply _ _
  exact ⟨SSet.yonedaEquiv sq.lift, hj 1, hj 0, by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]⟩

/-- **Paths at the objects and letters extend to the rows.** -/
theorem exists_rowNerve_extension {Y : Canon.SimplicialSpace.{0}} (hY : Y.IsDiscretelyFibrant)
    (hYS : Y.IsSegalSpace) (r n : rowNerve ⋙ discrete ⟶ Y)
    (e : (rowLetters : SSet.{0}) ⟶ Y ⋙ (evaluation _ _).obj (op ⦋1⦌))
    (he₁ : ∀ a s, (Y.obj a).δ 1 (e.app a s) = (r.app a).app _ s.1)
    (he₀ : ∀ a s, (Y.obj a).δ 0 (e.app a s) = (n.app a).app _ s.1) :
    ∃ f : rowNerve ⟶ Y ⋙ (evaluation _ _).obj (op ⦋1⦌), rowLetters.ι ≫ f = e ∧
      (∀ a s, (Y.obj a).δ 1 (f.app a s) = (r.app a).app _ s) ∧
      ∀ a s, (Y.obj a).δ 0 (f.app a s) = (n.app a).app _ s := by
  have hq := Canon.SimplicialSpace.restrictionEquivalences_of_innerAnodyne hY hYS
    innerAnodyneExtensions_rowLetters
  let E : (mapSpace ((rowLetters : SSet.{0}) ⋙ discrete) Y) _⦋1⦌ :=
    (simplexFamilyEquiv _).symm e
  have ends : ∀ (i : Fin 2) (g : rowNerve ⋙ discrete ⟶ Y),
      (∀ a s, (Y.obj a).δ i (e.app a s) = (g.app a).app _ s.1) →
      (mapSpace ((rowLetters : SSet.{0}) ⋙ discrete) Y).δ i E =
        (mapSpace.precomp (Functor.whiskerRight rowLetters.ι discrete) Y).app _
          (mapSpace.ofHom g) := fun i g hg => by
    rw [mapSpace.precomp_ofHom]
    refine eq_ofHom_of_forall fun a s => (simplexFamilyEquiv_map _ E a s).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hg a s
  obtain ⟨F, h₁, h₀, hF⟩ := exists_edge_lift_of_rlp hq (mapSpace.ofHom r) (mapSpace.ofHom n) E
    (ends 1 r he₁) (ends 0 n he₀)
  refine ⟨simplexFamilyEquiv _ F, ?_, fun a s => ?_, fun a s => ?_⟩
  · rw [← simplexFamilyEquiv_precomp]
    exact (congrArg _ hF).trans (Equiv.apply_symm_apply _ e)
  · exact (simplexFamilyEquiv_map _ F a s).symm.trans
      ((congrArg (fun φ => (simplexFamilyEquiv _ φ).app a s) h₁).trans
        (simplexFamilyEquiv_ofHom r a s))
  · exact (simplexFamilyEquiv_map _ F a s).symm.trans
      ((congrArg (fun φ => (simplexFamilyEquiv _ φ).app a s) h₀).trans
        (simplexFamilyEquiv_ofHom n a s))

/-- An index projects to that of its rows. -/
def toRowIndex (K : MultiSimplex 2) : K ⟶ (lineFst 0).obj (K 0) := fun c => match c with
  | 0 => 𝟙 (K 0)
  | 1 => SimplexCategory.const (K 1) ⦋0⦌ 0

theorem toRowIndex_naturality {K K' : MultiSimplex 2} (u : K' ⟶ K) :
    u ≫ toRowIndex K = toRowIndex K' ≫ (lineFst 0).map (u 0) :=
  funext fun c => match c with
    | 0 => (Category.comp_id (u 0)).trans (Category.id_comp (u 0)).symm
    | 1 => SimplexCategory.isTerminalZero.hom_ext _ _

/-- The rows, repeated, as cells. -/
def rowCellsIncl : (Pi.eval _ (0 : Fin 2)).op ⋙ rowNerve ⟶ rightModuleCells₂ where
  app K := rightModuleCells₂.map (toRowIndex K.unop).op
  naturality K K' u := by
    change rightModuleCells₂.map ((lineFst 0).map (u.unop 0)).op ≫
      rightModuleCells₂.map (toRowIndex K'.unop).op =
        rightModuleCells₂.map (toRowIndex K.unop).op ≫ rightModuleCells₂.map u
    rw [← rightModuleCells₂.map_comp, ← rightModuleCells₂.map_comp, ← op_comp,
      ← toRowIndex_naturality]
    rfl

instance mono_rowCellsIncl : Mono (Functor.whiskerRight rowCellsIncl discrete) := by
  have : ∀ K, Mono ((Functor.whiskerRight rowCellsIncl discrete).app K) := fun K => by
    let s : (lineFst 0).obj (K.unop 0) ⟶ K.unop := fun c => match c with
      | 0 => 𝟙 (K.unop 0)
      | 1 => SimplexCategory.const ⦋0⦌ (K.unop 1) 0
    have e : s ≫ toRowIndex K.unop = 𝟙 _ := funext fun c => match c with
      | 0 => Category.comp_id (𝟙 (K.unop 0))
      | 1 => SimplexCategory.isTerminalZero.hom_ext _ _
    have : IsSplitMono (rowCellsIncl.app K) := ⟨⟨⟨rightModuleCells₂.map s.op, by
      change rightModuleCells₂.map (toRowIndex K.unop).op ≫ rightModuleCells₂.map s.op = _
      rw [← rightModuleCells₂.map_comp, ← op_comp, e]
      exact rightModuleCells₂.map_id _⟩⟩⟩
    exact inferInstanceAs (Mono (discrete.map (rowCellsIncl.app K)))
  exact NatTrans.mono_of_mono_app _

/-- A cell where the first index is `0` is its object. -/
theorem cell_eq_of_obj_eq {K : (MultiSimplex 2)ᵒᵖ} (hK : K.unop 0 = ⦋0⦌)
    {w w' : rightModuleCells₂.obj K} (ho : w.1.obj = w'.1.obj) : w = w' :=
  have : IsEmpty (Fin (K.unop 0).len) := by rw [hK]; exact Fin.isEmpty
  Subtype.ext (grid_eq_of_successive ho (fun _ i => isEmptyElim i) fun i _ => isEmptyElim i)

variable {X : NUpleSimplicialSpace.{0} 2}

/-- Maps that agree on the rows agree on the cells with an index `0`. -/
theorem app_eq_of_rows (μ μ' : rightModuleCells₂ ⋙ discrete ⟶ X)
    (h : ∀ a : SimplexCategory, ∀ w : rowNerve.obj (op a),
      (μ.app (op ((lineFst 0).obj a))).app (op ⦋0⦌) w =
        (μ'.app (op ((lineFst 0).obj a))).app (op ⦋0⦌) w)
    (k : (MultiSimplex 2)ᵒᵖ) (hk : k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌) : μ.app k = μ'.app k := by
  -- a cell with an index `0` is a repeated row
  have hw : ∀ w : rightModuleCells₂.obj k, ∃ v, rowCellsIncl.app k v = w := fun w => by
    let s : (lineFst 0).obj (k.unop 0) ⟶ k.unop := fun c => match c with
      | 0 => 𝟙 (k.unop 0)
      | 1 => SimplexCategory.const ⦋0⦌ (k.unop 1) 0
    refine ⟨rightModuleCells₂.map s.op w, ?_⟩
    rcases hk with hk | hk
    · exact cell_eq_of_obj_eq hk rfl
    · have e : toRowIndex k.unop ≫ s = 𝟙 k.unop := funext fun c => match c with
        | 0 => Category.comp_id (𝟙 (k.unop 0))
        | 1 => by
          have : Subsingleton (k.unop 1 ⟶ k.unop 1) := by
            rw [hk]; exact ⟨SimplexCategory.isTerminalZero.hom_ext⟩
          exact Subsingleton.elim _ _
      refine (rightModuleCells₂.map_comp_apply s.op (toRowIndex k.unop).op w).symm.trans ?_
      rw [← op_comp, e]
      exact rightModuleCells₂.map_id_apply _ w
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun w => ?_
  obtain ⟨v, rfl⟩ := hw w
  let c : op ⦋0⦌ ⟶ l := (SimplexCategory.const l.unop ⦋0⦌ 0).op
  refine (NatTrans.naturality_apply (μ.app k) c (rowCellsIncl.app k v)).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (μ'.app k) c (rowCellsIncl.app k v)).symm
  refine congrArg ((X.obj k).map c) ?_
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (μ.naturality (toRowIndex k.unop).op) (op ⦋0⦌)) v).trans ?_
  refine Eq.trans (congrArg ((X.map (toRowIndex k.unop).op).app (op ⦋0⦌)) (h _ v)) ?_
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (μ'.naturality (toRowIndex k.unop).op) (op ⦋0⦌)) v).symm

/-- Paths at the objects and compatible paths at the letters form a family on both. -/
theorem exists_rowLetters_family {Y : Canon.SimplicialSpace.{0}}
    (r n : rowNerve ⋙ discrete ⟶ Y) (q₀ : rowNerve _⦋0⦌ → (Y _⦋0⦌) _⦋1⦌)
    (q₁ : ∀ w : rowNerve _⦋1⦌, rowNerve.pos w 1 = 1 → (Y _⦋1⦌) _⦋1⦌)
    (hq : ∀ w hw (v : ⦋0⦌ ⟶ ⦋1⦌),
      (Y.map v.op).app _ (q₁ w hw) = q₀ (rowNerve.map v.op w))
    (hr₀ : ∀ w, (Y _⦋0⦌).δ 1 (q₀ w) = (r.app _).app _ w)
    (hn₀ : ∀ w, (Y _⦋0⦌).δ 0 (q₀ w) = (n.app _).app _ w)
    (hr₁ : ∀ w hw, (Y _⦋1⦌).δ 1 (q₁ w hw) = (r.app _).app _ w)
    (hn₁ : ∀ w hw, (Y _⦋1⦌).δ 0 (q₁ w hw) = (n.app _).app _ w) :
    ∃ e : (rowLetters : SSet.{0}) ⟶ Y ⋙ (evaluation _ _).obj (op ⦋1⦌),
      (∀ w hw, e.app (op ⦋0⦌) ⟨w, hw⟩ = q₀ w) ∧ (∀ w hw h, e.app (op ⦋1⦌) ⟨w, hw⟩ = q₁ w h) ∧
      (∀ a s, (Y.obj a).δ 1 (e.app a s) = (r.app a).app _ s.1) ∧
      ∀ a s, (Y.obj a).δ 0 (e.app a s) = (n.app a).app _ s.1 := by
  open rowNerve in
  let whole {m : ℕ} (w : rowNerve _⦋m⦌) : rowNerve _⦋1⦌ :=
    rowNerve.map (SimplexCategory.mkOfLe 0 (Fin.last m) (Fin.zero_le _)).op w
  have hwhole : ∀ {m : ℕ} (w : rowNerve _⦋m⦌), pos w (Fin.last m) = 1 → pos (whole w) 1 = 1 :=
    fun {m} w h => by
      have e := pos_map w (SimplexCategory.mkOfLe 0 (Fin.last m) (Fin.zero_le _)) 1
      change pos (whole w) 1 + pos w 0 = pos w (Fin.last m) at e
      rwa [pos_zero, h] at e
  let θ {m : ℕ} (w : rowLetters.obj (op ⦋m⦌)) : ⦋m⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun i => ⟨pos w.1 i, Nat.lt_succ_of_le ((pos_mono w.1 (Fin.le_last i)).trans w.2)⟩,
      fun _ _ h => pos_mono w.1 h⟩
  let val {m : ℕ} (w : rowLetters.obj (op ⦋m⦌)) : (Y _⦋m⦌) _⦋1⦌ :=
    if h : pos w.1 (Fin.last m) = 1 then (Y.map (θ w).op).app _ (q₁ (whole w.1) (hwhole _ h))
    else (Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op).app _
      (q₀ (rowNerve.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op w.1))
  -- the decomposition of a chain with at most one letter
  have hdec : ∀ {m : ℕ} (w : rowLetters.obj (op ⦋m⦌)),
      (∀ h : pos w.1 (Fin.last m) = 1, rowNerve.map (θ w).op (whole w.1) = w.1) ∧
      (pos w.1 (Fin.last m) ≠ 1 → rowNerve.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
        (rowNerve.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op w.1) = w.1) := fun {m} w => by
    constructor
    · intro h
      refine rowNerve.ext (fun i => ?_) fun i => ?_
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((pos_mono w.1 (Fin.le_last i)).trans w.2)
          with e | e
        · have hi : (θ w).toOrderHom i = (0 : Fin 2) := Fin.ext e
          rw [objAt_map, hi]
          exact objAt_eq_of_pos_eq w.1 (Fin.zero_le i) ((pos_zero w.1).trans e.symm)
        · have hi : (θ w).toOrderHom i = (1 : Fin 2) := Fin.ext e
          rw [objAt_map, hi]
          exact (objAt_eq_of_pos_eq w.1 (Fin.le_last i) (e.trans h.symm)).symm
      · have e₁ := pos_map (whole w.1) (θ w) i
        have e₂ := hwhole w.1 h
        have e₃ := pos_zero (whole w.1)
        have hle : pos w.1 i ≤ 1 := (pos_mono w.1 (Fin.le_last i)).trans w.2
        have h₀ : (θ w).toOrderHom 0 = (0 : Fin 2) := Fin.ext (pos_zero w.1)
        rw [h₀, e₃] at e₁
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with e | e
        · rw [show (θ w).toOrderHom i = (0 : Fin 2) from Fin.ext e, e₃] at e₁
          omega
        · rw [show (θ w).toOrderHom i = (1 : Fin 2) from Fin.ext e, e₂] at e₁
          omega
    · intro h
      have hz : ∀ i, pos w.1 i = 0 := fun i => by
        have h₁ : pos w.1 (Fin.last m) ≤ 1 := w.2
        have := pos_mono w.1 (Fin.le_last i)
        omega
      refine rowNerve.ext (fun i => ?_) fun i => ?_
      · exact objAt_eq_of_pos_eq w.1 (Fin.zero_le i) ((hz _).trans (hz i).symm)
      · let c : rowNerve _⦋0⦌ := rowNerve.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op w.1
        have e := pos_map c (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) i
        have e₀ : pos c 0 = 0 := pos_zero c
        change pos (rowNerve.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op c) i = pos w.1 i
        change _ + pos c 0 = pos c 0 at e
        have := hz i
        omega
  refine ⟨{ app := fun a => ↾fun w => val (m := a.unop.len) w, naturality := ?_ }, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨m⟩⟩ ⟨⟨m'⟩⟩ f
    obtain ⟨φ, rfl⟩ : ∃ φ : ⦋m'⦌ ⟶ ⦋m⦌, φ.op = f := ⟨f.unop, rfl⟩
    refine ConcreteCategory.hom_ext _ _ fun (w : rowLetters.obj (op ⦋m⦌)) => ?_
    let w' : rowLetters.obj (op ⦋m'⦌) := ⟨rowNerve.map φ.op w.1, rowLetters.map φ.op w.2⟩
    change val w' = (Y.map φ.op).app _ (val w)
    have hl : pos w.1 (Fin.last m) ≤ 1 := w.2
    have hp : ∀ i, pos w'.1 i + pos w.1 (φ.toOrderHom 0) = pos w.1 (φ.toOrderHom i) :=
      pos_map w.1 φ
    have hle : ∀ i, pos w.1 (φ.toOrderHom i) ≤ pos w.1 (Fin.last m) := fun i =>
      pos_mono w.1 (Fin.le_last _)
    have hmap : ∀ {a b c : SimplexCategory} (u : a ⟶ b) (u' : b ⟶ c) (y : (Y.obj (op c)) _⦋1⦌),
        (Y.map u.op).app _ ((Y.map u'.op).app _ y) = (Y.map (u ≫ u').op).app _ y :=
      fun u u' y => by
        rw [op_comp, Y.map_comp]
        rfl
    simp only [val]
    by_cases h' : pos w'.1 (Fin.last m') = 1
    · have e := hp (Fin.last m')
      have := hle (Fin.last m')
      have h : pos w.1 (Fin.last m) = 1 := by omega
      have e₀ : pos w.1 (φ.toOrderHom 0) = 0 := by omega
      rw [dif_pos h', dif_pos h, hmap]
      have ew : whole w'.1 = whole w.1 := rowNerve.ext (fun i => by
          fin_cases i
          · exact (objAt_eq_of_pos_eq w.1 (Fin.zero_le _) ((pos_zero w.1).trans e₀.symm)).symm
          · exact objAt_eq_of_pos_eq w.1 (Fin.le_last _)
              (show pos w.1 (φ.toOrderHom (Fin.last m')) = pos w.1 (Fin.last m) by omega))
        fun i => by
          fin_cases i
          · exact (pos_zero _).trans (pos_zero _).symm
          · exact (hwhole _ h').trans (hwhole _ h).symm
      have eθ : θ w' = φ ≫ θ w := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
        Fin.ext (by have := hp i; change pos w'.1 i = pos w.1 (φ.toOrderHom i); omega)))
      rw [eθ]
      exact congrArg _ (by simp only [ew])
    · rw [dif_neg h']
      have hc : ∀ i, pos w.1 (φ.toOrderHom i) = pos w.1 (φ.toOrderHom 0) := fun i => by
        have h₁ : pos w'.1 (Fin.last m') ≤ 1 := w'.2
        have : pos w'.1 i ≤ pos w'.1 (Fin.last m') := pos_mono w'.1 (Fin.le_last i)
        have := hp i
        omega
      have hv : rowNerve.map (SimplexCategory.const ⦋0⦌ ⦋m'⦌ 0).op w'.1 =
          rowNerve.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (φ.toOrderHom 0)).op w.1 :=
        (rowNerve.map_comp_apply φ.op (SimplexCategory.const ⦋0⦌ ⦋m'⦌ 0).op w.1).symm.trans (by
          rw [← op_comp, SimplexCategory.const_comp])
      by_cases h : pos w.1 (Fin.last m) = 1
      · let v : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ ((θ w).toOrderHom (φ.toOrderHom 0))
        rw [dif_pos h, hmap, show φ ≫ θ w = SimplexCategory.const ⦋m'⦌ ⦋0⦌ 0 ≫ v from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (hc i))),
          ← hmap, hq]
        refine congrArg ((Y.map _).app _) (congrArg q₀ ?_)
        rw [hv]
        refine (congrArg (rowNerve.map _) ((hdec w).1 h).symm).trans ?_
        refine (rowNerve.map_comp_apply _ _ _).symm.trans ?_
        rw [← op_comp, SimplexCategory.const_comp]
      · rw [dif_neg h, hmap, show φ ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 =
          SimplexCategory.const ⦋m'⦌ ⦋0⦌ 0 from SimplexCategory.isTerminalZero.hom_ext _ _, hv]
        refine congrArg ((Y.map _).app _) (congrArg q₀ ?_)
        refine (congrArg (rowNerve.map _) ((hdec w).2 h).symm).trans ?_
        refine (rowNerve.map_comp_apply _ _ _).symm.trans ?_
        rw [← op_comp, SimplexCategory.isTerminalZero.hom_ext
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ _ ≫ SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) (𝟙 _)]
        rw [op_id]
        exact rowNerve.map_id_apply _ _
  · intro w hw
    change val (m := 0) ⟨w, hw⟩ = q₀ w
    have h0 : ¬ pos w (Fin.last 0) = 1 := by rw [show Fin.last 0 = 0 from rfl, pos_zero]; omega
    simp only [val, dif_neg h0]
    rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    simp
  · intro w hw h
    change val (m := 1) ⟨w, hw⟩ = q₁ w h
    simp only [val]
    rw [dif_pos (show pos w (Fin.last 1) = 1 from h)]
    have ew : whole w = w := by
      change rowNerve.map (SimplexCategory.mkOfLe (0 : Fin 2) (Fin.last 1) (Fin.zero_le _)).op w = w
      rw [SimplexCategory.Hom.ext_one_left
        (SimplexCategory.mkOfLe (0 : Fin 2) (Fin.last 1) (Fin.zero_le _)) (𝟙 _) rfl rfl, op_id]
      exact rowNerve.map_id_apply _ w
    have eθ : θ ⟨w, hw⟩ = 𝟙 _ := SimplexCategory.Hom.ext_one_left _ _
      (Fin.ext (pos_zero w)) (Fin.ext h)
    rw [eθ]
    simp [ew]
  · intro ⟨⟨m⟩⟩ w
    change (Y _⦋m⦌).δ 1 (val w) = _
    simp only [val]
    split_ifs with h
    · refine (NatTrans.naturality_apply (Y.map (θ w).op) (SimplexCategory.δ (1 : Fin 2)).op
        _).symm.trans ((congrArg _ (hr₁ _ _)).trans ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (r.naturality (θ w).op) _)
        _).symm.trans ?_
      exact congrArg ((r.app _).app _) ((hdec w).1 h)
    · refine (NatTrans.naturality_apply (Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op)
        (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans ((congrArg _ (hr₀ _)).trans ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (r.naturality (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) _) _).symm.trans ?_
      exact congrArg ((r.app _).app _) ((hdec w).2 h)
  · intro ⟨⟨m⟩⟩ w
    change (Y _⦋m⦌).δ 0 (val w) = _
    simp only [val]
    split_ifs with h
    · refine (NatTrans.naturality_apply (Y.map (θ w).op) (SimplexCategory.δ (0 : Fin 2)).op
        _).symm.trans ((congrArg _ (hn₁ _ _)).trans ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (n.naturality (θ w).op) _)
        _).symm.trans ?_
      exact congrArg ((n.app _).app _) ((hdec w).1 h)
    · refine (NatTrans.naturality_apply (Y.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op)
        (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans ((congrArg _ (hn₀ _)).trans ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (n.naturality (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) _) _).symm.trans ?_
      exact congrArg ((n.app _).app _) ((hdec w).2 h)

/-- **A module is homotopic to one with given rows.** Given edges from the values of `ρ` to those
of `ν` at the objects and, compatibly, at the letters, `ν` is homotopic to a map with the values
of `ρ` where an index is `0`, by a homotopy with the given edges at the objects and letters. -/
theorem exists_homotopic_of_rows (hX : IsInjectivelyFibrant X) (hS : IsNUpleSegal X)
    (ρ ν : rightModuleCells₂ ⋙ discrete ⟶ X)
    (q₀ : rightModuleCells₂.obj (op (biIndex 0 0)) → (X.obj (op (biIndex 0 0))) _⦋1⦌)
    (q₁ : ∀ w : rightModuleCells₂.obj (op (biIndex 1 0)),
      w.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 → (X.obj (op (biIndex 1 0))) _⦋1⦌)
    (hq : ∀ w hw (v : biIndex 0 0 ⟶ biIndex 1 0),
      (X.map v.op).app _ (q₁ w hw) = q₀ (rightModuleCells₂.map v.op w))
    (hρ₀ : ∀ w, (X.obj (op (biIndex 0 0))).δ 1 (q₀ w) = (ρ.app _).app _ w)
    (hν₀ : ∀ w, (X.obj (op (biIndex 0 0))).δ 0 (q₀ w) = (ν.app _).app _ w)
    (hρ₁ : ∀ w hw, (X.obj (op (biIndex 1 0))).δ 1 (q₁ w hw) = (ρ.app _).app _ w)
    (hν₁ : ∀ w hw, (X.obj (op (biIndex 1 0))).δ 0 (q₁ w hw) = (ν.app _).app _ w) :
    ∃ (ν' : rightModuleCells₂ ⋙ discrete ⟶ X)
      (H : rightModuleCells₂ ⟶ X ⋙ (evaluation _ _).obj (op ⦋1⦌)),
      (∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ρ.app k = ν'.app k) ∧
      (∀ k w, (X.obj k).δ 1 (H.app k w) = (ν'.app k).app _ w) ∧
      (∀ k w, (X.obj k).δ 0 (H.app k w) = (ν.app k).app _ w) ∧
      (∀ w, H.app (op (biIndex 0 0)) w = q₀ w) ∧
      (∀ w hw, H.app (op (biIndex 1 0)) w = q₁ w hw) ∧
      SSet.π₀.mk (coherentNat.ofNatTrans ν') = SSet.π₀.mk (coherentNat.ofNatTrans ν) := by
  let Y : Canon.SimplicialSpace.{0} := (lineFst 0).op ⋙ X
  have hYS : Y.IsSegalSpace := HigherCat.Bridge.canon_isSegalSpace (by
    rw [show Y = (lineFst 0).op ⋙ X from rfl, lineFst_eq]; exact hS 0 _)
  have hYD : Y.IsDiscretelyFibrant := by
    rw [show Y = (lineFst 0).op ⋙ X from rfl, lineFst_eq]
    exact Canon.MultiSimplicialSpace.isDiscretelyFibrant_direction hX 0 _
  let r : rowNerve ⋙ discrete ⟶ Y := Functor.whiskerLeft (lineFst 0).op ρ
  let n : rowNerve ⋙ discrete ⟶ Y := Functor.whiskerLeft (lineFst 0).op ν
  obtain ⟨e, he₀', he₁', her, hen⟩ := exists_rowLetters_family r n q₀ q₁
    (fun w hw v => by
      have := hq w hw ((lineFst 0).map v)
      exact this)
    hρ₀ hν₀ hρ₁ hν₁
  obtain ⟨f, hfe, hf₁, hf₀⟩ := exists_rowNerve_extension hYD hYS r n e her hen
  -- the homotopy on the repeated rows
  let S₀ : (MultiSimplex 2)ᵒᵖ ⥤ Type := (Pi.eval _ (0 : Fin 2)).op ⋙ rowNerve
  let h₀ : S₀ ⟶ X ⋙ (evaluation _ _).obj (op ⦋1⦌) :=
    { app := fun K => ↾fun w => (X.map (toRowIndex K.unop).op).app _ (f.app (op (K.unop 0)) w)
      naturality := fun K K' u => ConcreteCategory.hom_ext _ _ fun w => by
        refine (congrArg ((X.map (toRowIndex K'.unop).op).app _)
          (NatTrans.naturality_apply f (u.unop 0).op w)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((X.map_comp ((lineFst 0).map (u.unop 0)).op (toRowIndex K'.unop).op).symm.trans
            ((congrArg X.map (congrArg Quiver.Hom.op (toRowIndex_naturality u.unop).symm)).trans
              (X.map_comp (toRowIndex K.unop).op u))) (op ⦋1⦌)) _) }
  let p := mapSpace.precomp (Functor.whiskerRight rowCellsIncl discrete) X
  have : Fibration p := mapSpace.fibration_precomp _ hX
  have hend : (mapSpace (S₀ ⋙ discrete) X).δ 0 ((simplexFamilyEquiv _).symm h₀) =
      p.app _ (mapSpace.ofHom ν) := by
    rw [mapSpace.precomp_ofHom]
    refine eq_ofHom_of_forall fun K w => (simplexFamilyEquiv_map _ _ K w).trans ?_
    rw [Equiv.apply_symm_apply]
    refine (NatTrans.naturality_apply (X.map (toRowIndex K.unop).op)
      (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans ((congrArg _ (hf₀ _ w)).trans ?_)
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ν.naturality (toRowIndex K.unop).op) _) w).symm
  obtain ⟨G, hG₀, hG⟩ := Canon.exists_lift_edge p (mapSpace.ofHom ν) 0
    ((simplexFamilyEquiv _).symm h₀) hend
  obtain ⟨ν', hν'⟩ := mapSpace.ofHom_surjective ((mapSpace _ X).δ 1 G)
  let H := simplexFamilyEquiv _ G
  have hH : rowCellsIncl ≫ H = h₀ :=
    (simplexFamilyEquiv_precomp rowCellsIncl G).symm.trans
      ((congrArg _ hG).trans (Equiv.apply_symm_apply _ h₀))
  have H₁ : ∀ k w, (X.obj k).δ 1 (H.app k w) = (ν'.app k).app _ w := fun k w =>
    (simplexFamilyEquiv_map _ G k w).symm.trans
      ((congrArg (fun φ => (simplexFamilyEquiv _ φ).app k w) hν'.symm).trans
        (simplexFamilyEquiv_ofHom ν' k w))
  have H₀ : ∀ k w, (X.obj k).δ 0 (H.app k w) = (ν.app k).app _ w := fun k w =>
    (simplexFamilyEquiv_map _ G k w).symm.trans
      ((congrArg (fun φ => (simplexFamilyEquiv _ φ).app k w) hG₀).trans
        (simplexFamilyEquiv_ofHom ν k w))
  have Hrow : ∀ (a : SimplexCategory) (w : rowNerve.obj (op a)),
      H.app (op ((lineFst 0).obj a)) w = f.app (op a) w := fun a w => by
    have e : toRowIndex ((lineFst 0).obj a) = 𝟙 _ := funext fun c => match c with
      | 0 => rfl
      | 1 => SimplexCategory.isTerminalZero.hom_ext _ _
    have hw : rowCellsIncl.app (op ((lineFst 0).obj a)) w = w := by
      change rightModuleCells₂.map (toRowIndex ((lineFst 0).obj a)).op w = w
      rw [e]
      exact rightModuleCells₂.map_id_apply _ w
    refine (congrArg (fun t => H.app (op ((lineFst 0).obj a)) t) hw.symm).trans
      ((ConcreteCategory.congr_hom
      (NatTrans.congr_app hH (op ((lineFst 0).obj a))) w).trans ?_)
    change (X.map (toRowIndex ((lineFst 0).obj a)).op).app _ (f.app (op a) w) = f.app (op a) w
    rw [e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) (op ⦋1⦌)) _
  refine ⟨ν', H, ?_, H₁, H₀, fun w => ?_, fun w hw => ?_, ?_⟩
  · refine app_eq_of_rows ρ ν' fun a w => ?_
    exact ((hf₁ (op a) w).symm.trans (congrArg ((X.obj (op ((lineFst 0).obj a))).δ 1)
      (Hrow a w).symm)).trans (H₁ _ w)
  · exact (Hrow ⦋0⦌ w).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hfe (op ⦋0⦌))
      ⟨w, mem_rowLetters.2 ((rowNerve.pos_zero w).trans_le zero_le_one)⟩).trans (he₀' w _))
  · exact (Hrow ⦋1⦌ w).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hfe (op ⦋1⦌))
      ⟨w, mem_rowLetters.2 hw.le⟩).trans (he₁' w _ hw))
  · have E : SSet.π₀.mk (mapSpace.ofHom ν') = SSet.π₀.mk (mapSpace.ofHom ν) :=
      SSet.π₀.sound (SSet.Edge.mk G hν'.symm hG₀)
    have := congrArg (SSet.mapπ₀ (Condensation.ofMapSpace (rightModuleCells₂ ⋙ discrete) X)) E
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Condensation.ofMapSpace_ofHom,
      Condensation.ofMapSpace_ofHom] at this

end HigherFusion
