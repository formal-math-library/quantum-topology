import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal

noncomputable section

namespace PlanarInertEdgeWidening

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

/-- The constant simplicial set on a type `S`. -/
abbrev discrete (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_yonedaEquiv {S : Type} {m : ℕ} (g : Δ[m] ⟶ discrete S)
    (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_discrete (S : Type) : KanComplex (discrete S) := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_yonedaEquiv, app_eq_yonedaEquiv] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : S := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := discrete S) (n := ⦋n + 1⦌)).symm x, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv (stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv, Equiv.apply_symm_apply, key]

/-- The simplices of `N(Δᵒᵖ)` all of whose vertices are `[1]`. -/
def overOne : (deltaOpNerve.{0}).Subcomplex where
  obj _ := {σ | ∀ i, σ.down.obj i = op ⦋1⦌}
  map _ _ hσ _ := hσ _

/-- The total space `O`: the simplices `(b, σ)` of `Bool × N(Δᵒᵖ)` with `b = true` or `σ` over
`[1]` alone. -/
def sheet : (discrete Bool ⊗ deltaOpNerve.{0}).Subcomplex where
  obj m := {x | x.1 = true ∨ x.2 ∈ overOne.obj m}
  map f _ hx := hx.imp id (fun h => overOne.map f h)

/-- The projection `q : O ⟶ N(Δᵒᵖ)`. -/
abbrev q : (sheet : SSet.{0}) ⟶ deltaOpNerve.{0} := sheet.ι ≫ snd _ _

/-- The vertex `[n]` of `N(Δᵒᵖ)`. -/
abbrev vertexAt (n : ℕ) : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋n⦌))

/-- The edge `ρⁱ : [n] → [1]` of `N(Δᵒᵖ)`, opposite to `{i, i + 1} ⊆ [n]`. -/
abbrev rho (n : ℕ) (i : Fin n) : deltaOpNerve.{0} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.subinterval (n := n) i 1 (by omega)).op)

/-- The inert edge `[1] → [0]` of `N(Δᵒᵖ)`, opposite to `δ⁰ : [0] → [1]` (image `{1}`). -/
abbrev inertEdge : deltaOpNerve.{0} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (X₀ := op ⦋1⦌) (X₁ := op ⦋0⦌) (SimplexCategory.δ (n := 0) 0).op)

/-- The edge `(true, [1] → [0])` of `O`. -/
abbrev trueInertEdge : (sheet : SSet.{0}) _⦋1⦌ := ⟨(true, inertEdge), Or.inl rfl⟩

/-- The vertex `(false, [1])` of `O`. -/
abbrev falseVertex : (sheet : SSet.{0}) _⦋0⦌ := ⟨(false, vertexAt 1), Or.inr fun _ => rfl⟩

/-- The map `[1] → [0]` of `Δᵒᵖ` named by `inertEdge` is inert. -/
theorem isInertDeltaOpEdge_inertEdge : IsInertDeltaOpEdge inertEdge :=
  ⟨1, le_rfl, by ext i; fin_cases i; rfl⟩

/-- A map into `O` built from its two components has those components. -/
theorem lift_sheet_fst {X : SSet.{0}} (a : X ⟶ discrete Bool) (b : X ⟶ deltaOpNerve.{0})
    (h : Subcomplex.range (lift a b) ≤ sheet) :
    Subcomplex.lift (lift a b) h ≫ sheet.ι ≫ fst _ _ = a := by
  rw [Subcomplex.lift_ι_assoc, lift_fst]

/-- A map into `O` built from its two components has those components. -/
theorem lift_sheet_snd {X : SSet.{0}} (a : X ⟶ discrete Bool) (b : X ⟶ deltaOpNerve.{0})
    (h : Subcomplex.range (lift a b) ≤ sheet) :
    Subcomplex.lift (lift a b) h ≫ sheet.ι ≫ snd _ _ = b := by
  rw [Subcomplex.lift_ι_assoc, lift_snd]

/-- Every edge of the true sheet is `q`-coCartesian: a horn `Λ[n+2, 0] ⟶ O` whose first edge is
in the true sheet lies in the true sheet, and fills over any simplex of `N(Δᵒᵖ)`. -/
theorem isCocartesianEdge_of_true (e : (sheet : SSet.{0}) _⦋1⦌) (he : e.1.1 = true) :
    IsCocartesianEdge q e := by
  intro n σ τ hσ sq
  have := kanComplex_discrete Bool
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Δ[n + 2] ⟶ discrete Bool,
      σ ≫ sheet.ι ≫ fst _ _ = Λ[n + 2, 0].ι ≫ ρ :=
    KanComplex.hornFilling _
  have hc : SSet.yonedaEquiv ρ = true := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hρ _)
      (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)))
    simp only [NatTrans.comp_app_apply] at h
    rw [app_eq_yonedaEquiv] at h
    rw [← h, hσ]
    exact he
  refine ⟨⟨{ l := Subcomplex.lift (lift ρ τ) ?_, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rintro m _ ⟨y, rfl⟩
    left
    change ρ.app m y = true
    rw [app_eq_yonedaEquiv, hc]
  · rw [← cancel_mono sheet.ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact (congrArg (Λ[n + 2, 0].ι ≫ ·) (lift_sheet_fst _ _ _)).trans
        (hρ.symm.trans (Category.assoc _ _ _).symm)
    · rw [Category.assoc, Category.assoc]
      exact (congrArg (Λ[n + 2, 0].ι ≫ ·) (lift_sheet_snd _ _ _)).trans
        (sq.w.symm.trans (Category.assoc _ _ _).symm)
  · exact lift_sheet_snd _ _ _

/-- The edge `(true, [1] → [0])` is inert for `q`, and it is not an identity. -/
theorem isPlanarInertEdge_trueInertEdge :
    IsPlanarInertEdge q trueInertEdge ∧
      (q.app _ trueInertEdge).down.obj 0 ≠ (q.app _ trueInertEdge).down.obj 1 :=
  ⟨⟨isInertDeltaOpEdge_inertEdge, isCocartesianEdge_of_true _ rfl⟩,
    fun h => Nat.zero_ne_one (congrArg (fun x : SimplexCategoryᵒᵖ => x.unop.len) h).symm⟩

/-- The inert-lift clause of a planar ∞-operad fails of `q`: the inert map `[1] → [0]` has no lift
at all from the vertex `(false, [1])`. -/
theorem not_inertLifts :
    ¬ (∀ (x : (sheet : SSet.{0}) _⦋0⦌) (g : deltaOpNerve.{0} _⦋1⦌), IsInertDeltaOpEdge g →
      deltaOpNerve.δ 1 g = q.app _ x →
        ∃ e : (sheet : SSet.{0}) _⦋1⦌, (sheet : SSet.{0}).δ 1 e = x ∧ q.app _ e = g ∧
          IsCocartesianEdge q e) := by
  intro h
  obtain ⟨f, hf₁, hf₂, -⟩ := h falseVertex inertEdge isInertDeltaOpEdge_inertEdge
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have hb : f.1.1 = false := congrArg (fun x => x.1.1) hf₁
  rcases f.2 with h' | h'
  · rw [hb] at h'
    exact Bool.false_ne_true h'
  · have h₁ := h' 1
    have h₂ : f.1.2 = inertEdge := hf₂
    rw [h₂] at h₁
    exact Nat.zero_ne_one (congrArg (fun x : SimplexCategoryᵒᵖ => x.unop.len) h₁)

/-- `q` is not a planar ∞-operad (Lurie, Higher Algebra, Definition 4.1.3.12, written out clause
by clause as `SSet.IsPlanarInfinityOperad` states it in a module above this one): the inert map
`[1] → [0]` has no lift at all from the vertex `(false, [1])`. -/
theorem not_isPlanarInfinityOperad : ¬ (innerFibrations q ∧
    (∀ (x : (sheet : SSet.{0}) _⦋0⦌) (g : deltaOpNerve.{0} _⦋1⦌), IsInertDeltaOpEdge g →
      deltaOpNerve.δ 1 g = q.app _ x →
        ∃ e : (sheet : SSet.{0}) _⦋1⦌, (sheet : SSet.{0}).δ 1 e = x ∧ q.app _ e = g ∧
          IsCocartesianEdge q e) ∧
    (∀ (n : ℕ) (x : (sheet : SSet.{0}) _⦋0⦌) (e : Fin n → (sheet : SSet.{0}) _⦋1⦌),
      q.app _ x = vertexAt n →
      (∀ i, (sheet : SSet.{0}).δ 1 (e i) = x ∧ q.app _ (e i) = rho n i ∧
        IsCocartesianEdge q (e i)) →
        IsDiscreteRelativeLimit q x e) ∧
    ∀ (n : ℕ) (c : Fin n → (sheet : SSet.{0}) _⦋0⦌), (∀ i, q.app _ (c i) = vertexAt 1) →
      ∃ (x : (sheet : SSet.{0}) _⦋0⦌) (e : Fin n → (sheet : SSet.{0}) _⦋1⦌),
        q.app _ x = vertexAt n ∧ ∀ i, (sheet : SSet.{0}).δ 1 (e i) = x ∧
          (sheet : SSet.{0}).δ 0 (e i) = c i ∧ q.app _ (e i) = rho n i ∧
            IsCocartesianEdge q (e i)) :=
  fun h => not_inertLifts h.2.1

/-- The width of `IsPlanarInertEdge`: the edge `(true, [1] → [0])`, not an identity, is inert for
`q`, and `q` is not a planar ∞-operad (its inert-lift clause fails at `(false, [1])`). -/
theorem planarInertEdge_not_planar :
    IsPlanarInertEdge q trueInertEdge ∧ ¬ (innerFibrations q ∧
    (∀ (x : (sheet : SSet.{0}) _⦋0⦌) (g : deltaOpNerve.{0} _⦋1⦌), IsInertDeltaOpEdge g →
      deltaOpNerve.δ 1 g = q.app _ x →
        ∃ e : (sheet : SSet.{0}) _⦋1⦌, (sheet : SSet.{0}).δ 1 e = x ∧ q.app _ e = g ∧
          IsCocartesianEdge q e) ∧
    (∀ (n : ℕ) (x : (sheet : SSet.{0}) _⦋0⦌) (e : Fin n → (sheet : SSet.{0}) _⦋1⦌),
      q.app _ x = vertexAt n →
      (∀ i, (sheet : SSet.{0}).δ 1 (e i) = x ∧ q.app _ (e i) = rho n i ∧
        IsCocartesianEdge q (e i)) →
        IsDiscreteRelativeLimit q x e) ∧
    ∀ (n : ℕ) (c : Fin n → (sheet : SSet.{0}) _⦋0⦌), (∀ i, q.app _ (c i) = vertexAt 1) →
      ∃ (x : (sheet : SSet.{0}) _⦋0⦌) (e : Fin n → (sheet : SSet.{0}) _⦋1⦌),
        q.app _ x = vertexAt n ∧ ∀ i, (sheet : SSet.{0}).δ 1 (e i) = x ∧
          (sheet : SSet.{0}).δ 0 (e i) = c i ∧ q.app _ (e i) = rho n i ∧
            IsCocartesianEdge q (e i)) :=
  ⟨isPlanarInertEdge_trueInertEdge.1, not_isPlanarInfinityOperad⟩

end PlanarInertEdgeWidening
