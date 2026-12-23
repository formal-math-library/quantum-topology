import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Bendings

/-!
# Pins of the members of an exchange

A column in the component of a degenerate one has a pin with that mark.  So three rows of a member
have pins with any given pins of the columns of the handle and of the two outer columns.

## Main results

* `CobordismGeneral.Exchange.exists_pinned_column_of_π₀`: pins with a given mark.
* `CobordismGeneral.Exchange.RawRows.exists_pinnedRows_of_columns`: pins of three rows.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Column

variable {Y : SimplicialObject (SimplicialObject SSet.{w})} {b : ℕ}

/-- The degenerate column on a point has a pin with that mark, by the constant path. -/
theorem exists_pinned_constant (x : levelPoint Y 0) :
    ∃ c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌,
      imageAt (pinnedι Y) c = rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) x ∧ columnMark c = x := by
  let k : Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj (op ⦋b⦌) := SSet.const x
  let m : Δ[0] ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((discreteSpace (levelPoint Y 0)).obj (op ⦋b⦌)) :=
    vertexPower.lift _ fun _ => k
  let z : Δ[0] ⟶ (Y _⦋0⦌) _⦋b⦌ := k ≫ (pointsMap (Y _⦋0⦌)).app (op ⦋b⦌)
  have hz : z = SSet.const (rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) x) := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    change ((discreteVertexMap id ≫ (Y _⦋0⦌).map _).app (op ⦋0⦌)) x = _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [discreteVertexMap_app_zero]
    rfl
  have e : z ≫ ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) =
      m ≫ ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) := vertexPower.hom_ext fun v => by
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change z ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋b⦌) = _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (m ≫ ·) (vertexPower.map_π _ _)).trans
      (Category.assoc _ _ _).symm).symm
    exact (congrArg (· ≫ (pointsMap (Y _⦋0⦌)).app (op ⦋b⦌))
      (vertexPower.lift_π (a := op ⦋0⦌) (fun _ => k) (0 : Fin 1))).symm
  refine ⟨SSet.yonedaEquiv (hoPullback.lift e), ?_, ?_⟩
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst e)).trans
      ((congrArg SSet.yonedaEquiv hz).trans (SSet.yonedaEquiv_const _))
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((hoPullback.lift_snd_assoc e _).trans
      (vertexPower.lift_π _ _))).trans ?_
    exact SSet.yonedaEquiv_const _

/-- A column in the component of a degenerate one has a pin with that mark. -/
theorem exists_pinned_column_of_π₀ (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (v : ((Y _⦋0⦌) _⦋b⦌) _⦋0⦌) (x : levelPoint Y 0)
    (h : SSet.π₀.mk v = SSet.π₀.mk (rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) x)) :
    ∃ c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌, imageAt (pinnedι Y) c = v ∧ columnMark c = x := by
  obtain ⟨c, hc, hm⟩ := exists_pinned_constant (Y := Y) (b := b) x
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋b⦌) := (hrows _).kanComplex_obj _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ (hc ▸ h.symm :
    SSet.π₀.mk (imageAt (pinnedι Y) c) = SSet.π₀.mk v)
  obtain ⟨γ', hγ', -, -, hmark⟩ := exists_path_lift hrows 1 γ.edge c γ.src_eq
  refine ⟨((pinned Y _⦋0⦌) _⦋b⦌).δ 0 γ', ?_, (hmark 0).trans hm⟩
  exact (SSet.δ_naturality_apply _ 0 γ').trans ((congrArg _ hγ').trans γ.tgt_eq)

end Column

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y}

/-- The values of three consecutive rows: the middle one a composite, the outer ones in the
components of idle ones. -/
structure RawRows {A B D : K} {s : ShapePair Y A B D} {a : ShapeBicat hY A}
    {b : ShapeBicat hY B} {d : ShapeBicat hY D} (w : CompObj hY s a b d) where
  /-- The three rows. -/
  member : (((Y.obj D) _⦋3⦌) _⦋1⦌) _⦋0⦌
  /-- The middle row as a pair. -/
  handle : (((Y.obj s.shape) _⦋1⦌) _⦋1⦌) _⦋0⦌
  middle : faceAt (between (m := 3) 1 2) member = imageAt (Y.map s.compMap) handle
  regular : ∀ i ∈ ({0, 2} : Finset (Fin 3)), ∃ u : levelPoint (Y.obj D) 1,
    SSet.π₀.mk (faceAt (between i.castSucc i.succ (Fin.castSucc_le_succ i)) member) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u)

namespace RawRows

variable {A B D : K} {s : ShapePair Y A B D} {a : ShapeBicat hY A} {b : ShapeBicat hY B}
  {d : ShapeBicat hY D} {w : CompObj hY s a b d} (R : RawRows w) {d₀ d₃ : ShapeBicat hY D}

/-- Three rows have pins with given pins of their outer columns and of the columns of the
handle. -/
theorem exists_pinnedRows_of_columns (c : Fin 2 → ((pinned (Y.obj s.shape) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hc : ∀ i, imageAt (pinnedι _) (c i) = columnAt i R.handle)
    (hcm : ∀ i, columnMark (c i) = w.pair.mark) (c₀ c₃ : ((pinned (Y.obj D) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : imageAt (pinnedι _) c₀ = columnAt 0 R.member) (hm₀ : columnMark c₀ = d₀.mark)
    (h₃ : imageAt (pinnedι _) c₃ = columnAt 3 R.member) (hm₃ : columnMark c₃ = d₃.mark) :
    ∃ M : PinnedRows w d₀ d₃, imageAt (pinnedι _) M.member = R.member ∧
      imageAt (pinnedι _) M.handle = R.handle ∧
      columnAt 0 M.member = c₀ ∧ columnAt 3 M.member = c₃ ∧
      ∀ i, columnAt i M.handle = c i := by
  obtain ⟨T, hT, hTc⟩ := exists_pinned_columns (a := op ⦋1⦌) (b := op ⦋1⦌) R.handle c hc
  let f := fun x : ((pinned (Y.obj s.shape) _⦋0⦌) _⦋1⦌) _⦋0⦌ =>
    imageAt (pinnedMap (Y.map s.compMap)) x
  have hf : ∀ v : Fin 2, imageAt (pinnedι _) (f (c v)) =
      columnAt v.succ.castSucc R.member := fun v => by
    refine ((congrArg (fun φ => imageAt φ (c v))
      (pinnedMap_comp_pinnedι (Y.map s.compMap))).trans
        (congrArg (imageAt (Y.map s.compMap)) (hc v))).trans ?_
    rw [← columnAt_imageAt, ← R.middle, columnAt_faceAt]
    exact congrArg (fun t => columnAt t R.member) (by fin_cases v <;> rfl)
  obtain ⟨Q, hQ, hQc⟩ := exists_pinned_columns (a := op ⦋3⦌) (b := op ⦋1⦌) R.member
    ![c₀, f (c 0), f (c 1), c₃] fun v => by
      fin_cases v
      exacts [h₀, hf 0, hf 1, h₃]
  refine ⟨⟨Q, T, ?_, fun i => ?_, (congrArg columnMark (hQc 0)).trans hm₀,
    (congrArg columnMark (hQc 3)).trans hm₃, fun i hi => ?_⟩, hQ, hT, hQc 0, hQc 3, hTc⟩
  · refine pinned_columns_ext ?_ fun v => ?_
    · refine (faceAt_imageAt _ _ Q).symm.trans ((congrArg (faceAt _) hQ).trans (R.middle.trans ?_))
      exact (congrArg (imageAt _) hT).symm.trans
        (congrArg (fun φ => imageAt φ T) (pinnedMap_comp_pinnedι (Y.map s.compMap))).symm
    · refine (columnAt_faceAt _ v Q).trans ((hQc _).trans
        (Eq.trans ?_ ((columnAt_imageAt _ v T).trans (congrArg f (hTc v))).symm))
      fin_cases v <;> rfl
  · exact (congrArg columnMark (hTc i)).trans (hcm i)
  · obtain ⟨u, hu⟩ := R.regular i hi
    exact ⟨u, (congrArg SSet.π₀.mk ((faceAt_imageAt _ _ Q).symm.trans
      (congrArg (faceAt _) hQ))).trans hu⟩

/-- The three rows as one. -/
abbrev whole : (((Y.obj D) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  faceAt (between (m := 3) 0 3) R.member

/-- The column at an end of the whole. -/
theorem columnAt_whole (v : Fin 2) :
    columnAt v R.whole = columnAt (![0, 3] v) R.member :=
  (columnAt_faceAt _ v R.member).trans
    (congrArg (fun t => columnAt t R.member) (by fin_cases v <;> rfl))

end RawRows

end CobordismGeneral.Exchange
