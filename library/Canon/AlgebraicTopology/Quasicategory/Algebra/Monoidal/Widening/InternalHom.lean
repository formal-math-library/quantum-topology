import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal

noncomputable section

namespace InternalHomWidening

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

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

/-- The simplices of `N(Assoc^⊗)` all of whose vertices are `⟨0⟩`. -/
def overZero : (assNerve.{0}).Subcomplex where
  obj _ := {σ | ∀ i, σ.down.obj i = (show Assoc from (0 : ℕ))}
  map _ _ hσ _ := hσ _

/-- The total space `C^⊗`: the simplices `(b, σ)` of `Bool × N(Assoc^⊗)` with `b = true` or `σ`
over `⟨0⟩` alone. -/
def sheet : (discrete Bool ⊗ assNerve.{0}).Subcomplex where
  obj m := {x | x.1 = true ∨ x.2 ∈ overZero.obj m}
  map f _ hx := hx.imp id (fun h => overZero.map f h)

/-- The projection `q : C^⊗ ⟶ N(Assoc^⊗)`. -/
abbrev q : (sheet : SSet.{0}) ⟶ assNerve.{0} := sheet.ι ≫ snd _ _

/-- The vertex `(true, x)` of `C^⊗`. -/
abbrev trueVertex (x : assNerve.{0} _⦋0⦌) : (sheet : SSet.{0}) _⦋0⦌ := ⟨(true, x), Or.inl rfl⟩

/-- The edge `(true, g)` of `C^⊗`. -/
abbrev trueEdge (g : assNerve.{0} _⦋1⦌) : (sheet : SSet.{0}) _⦋1⦌ := ⟨(true, g), Or.inl rfl⟩

/-- The vertex `(false, ⟨0⟩)` of `C^⊗`. -/
abbrev falseVertex : (sheet : SSet.{0}) _⦋0⦌ := ⟨(false, assVertex 0), Or.inr fun _ => rfl⟩

/-- Vertices of `N(Assoc^⊗)` are determined by their object. -/
theorem assNerve_vertex_ext {a b : assNerve.{0} _⦋0⦌} (h : a.down.obj 0 = b.down.obj 0) :
    a = b :=
  ULift.ext _ _ (ComposableArrows.ext₀ h)

/-- Vertices of `C^⊗` are determined by their sheet and their object. -/
theorem sheet_vertex_ext {a b : (sheet : SSet.{0}) _⦋0⦌} (h₁ : a.1.1 = b.1.1)
    (h₂ : a.1.2.down.obj 0 = b.1.2.down.obj 0) : a = b :=
  Subtype.ext (Prod.ext h₁ (assNerve_vertex_ext h₂))

/-- A map into `C^⊗` built from its two components has those components. -/
theorem lift_sheet_fst {X : SSet.{0}} (a : X ⟶ discrete Bool) (b : X ⟶ assNerve.{0})
    (h : Subcomplex.range (lift a b) ≤ sheet) :
    Subcomplex.lift (lift a b) h ≫ sheet.ι ≫ fst _ _ = a := by
  rw [Subcomplex.lift_ι_assoc, lift_fst]

/-- A map into `C^⊗` built from its two components has those components. -/
theorem lift_sheet_snd {X : SSet.{0}} (a : X ⟶ discrete Bool) (b : X ⟶ assNerve.{0})
    (h : Subcomplex.range (lift a b) ≤ sheet) :
    Subcomplex.lift (lift a b) h ≫ sheet.ι ≫ snd _ _ = b := by
  rw [Subcomplex.lift_ι_assoc, lift_snd]

/-- Every edge of the true sheet is `q`-coCartesian: a horn `Λ[n+2, 0] ⟶ C^⊗` whose first edge is
in the true sheet lies in the true sheet, and fills over any simplex of `N(Assoc^⊗)`. -/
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

/-- `q` is not a coCartesian fibration, hence not a monoidal ∞-category: the edge
`[] : ⟨0⟩ → ⟨1⟩` has no lift at all from the vertex `(false, ⟨0⟩)`. -/
theorem not_isMonoidalInfinityCategory : ¬ IsMonoidalInfinityCategory q := by
  rintro ⟨⟨-, h⟩, -, -⟩
  obtain ⟨f, hf₁, hf₂, -⟩ := h falseVertex (assEdge (Ass.ofOrdering (m := 0) [] List.nodup_nil))
    (assNerve_vertex_ext rfl)
  have hb : f.1.1 = false := congrArg (fun x => x.1.1) hf₁
  rcases f.2 with h' | h'
  · rw [hb] at h'
    exact Bool.false_ne_true h'
  · have h₁ := h' 1
    have h₂ : f.1.2 = assEdge (Ass.ofOrdering (m := 0) [] List.nodup_nil) := hf₂
    rw [h₂] at h₁
    exact Nat.one_ne_zero h₁

/-- The fibre inclusion of `q` lands in the true sheet. -/
theorem monoidalι_sheet : monoidalι q ≫ sheet.ι ≫ fst _ _ = const true := by
  ext m u
  have hq : ((monoidalι q).app m u).1.2 = (const (assVertex.{0} 1)).app m
      ((pullback.snd q (const (X := Δ[0]) (assVertex 1))).app m u) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := q) (g := const (X := Δ[0]) (assVertex 1))) m) u
    exact h
  rcases ((monoidalι q).app m u).2 with h | h
  · exact h
  · exfalso
    have h₀ := h 0
    rw [hq] at h₀
    exact Nat.one_ne_zero h₀

/-- The fibre inclusion of `q` is constant at `(true, ⟨1⟩)`. -/
theorem monoidalι_eq : monoidalι q = const (trueVertex (assVertex 1)) := by
  rw [← cancel_mono sheet.ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, monoidalι_sheet, const_comp]
    rfl
  · rw [Category.assoc, Category.assoc, const_comp]
    exact (pullback.condition (f := q) (g := const (X := Δ[0]) (assVertex 1))).trans
      (comp_const _ _)

/-- The fibre `C = C^⊗_⟨1⟩` of `q` is terminal (a point). -/
def isTerminalFibre : IsTerminal (monoidalUnderlying q) :=
  IsTerminal.ofUniqueHom
    (fun X => pullback.lift (const (trueVertex (assVertex 1))) (stdSimplex.isTerminalObj₀.from X)
      (by rw [const_comp, comp_const]; rfl))
    (fun _ f => pullback.hom_ext
      (by rw [pullback.lift_fst]; exact (congrArg (f ≫ ·) monoidalι_eq).trans (comp_const _ _))
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Over `q`, `snd ≫ (true, g)` is a coCartesian transport over `g` between the constant maps at
`(true, ⟨m⟩)` and `(true, ⟨1⟩)`. -/
theorem exists_cocartesianTransportOver {A : SSet.{0}} {m : ℕ} (g : Ass.Hom m 1)
    (F₀ F₁ : A ⟶ (sheet : SSet.{0})) (h₀ : F₀ = const (trueVertex (assVertex m)))
    (h₁ : F₁ = const (trueVertex (assVertex 1))) :
    ∃ H, IsCocartesianTransportOver q (assEdge g) F₀ F₁ H := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm (trueEdge (assEdge g)), ?_, ?_, ?_, fun a => ?_⟩
  · rw [lift_snd_assoc, const_comp, h₀]
    exact congrArg _ (sheet_vertex_ext rfl rfl)
  · rw [lift_snd_assoc, const_comp, h₁]
    exact congrArg _ (sheet_vertex_ext rfl rfl)
  · rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  · refine isCocartesianEdge_of_true _ ?_
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- The unit and tensor product of `q`: the unit is the one vertex of the fibre, `pair` is constant
at `(true, ⟨2⟩)`, the tensor is `fst`, and every transport is `snd ≫ (true, g)`. -/
def tensorUnit : MonoidalTensorUnit q where
  unit := SSet.yonedaEquiv (isTerminalFibre.from Δ[0])
  unit_transport := ⟨trueEdge (assEdge (Ass.ofOrdering (m := 0) [] List.nodup_nil)),
    assNerve_vertex_ext rfl, by rw [monoidalι_eq, const_app]; exact sheet_vertex_ext rfl rfl, rfl,
    isCocartesianEdge_of_true _ rfl⟩
  pair := const (trueVertex (assVertex 2))
  tensor := fst _ _
  transport_fst := exists_cocartesianTransportOver _ _ _ rfl (by rw [monoidalι_eq, comp_const])
  transport_snd := exists_cocartesianTransportOver _ _ _ rfl (by rw [monoidalι_eq, comp_const])
  transport_tensor :=
    exists_cocartesianTransportOver _ _ _ rfl (by rw [monoidalι_eq, comp_const])

/-- The fibre of `q` over `⟨1⟩` has one vertex. -/
instance : Subsingleton ((monoidalUnderlying q) _⦋0⦌) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (isTerminalFibre.hom_ext _ _)⟩

/-- `(- ⊗ c)_*` commutes with the constant-diagram functor on vertices. -/
theorem hK_holds (c h : (monoidalUnderlying q) _⦋0⦌) (K : SSet.{0}) :
    (hoFunctor.map ((ihom K).map (tensorRight tensorUnit c))).toFunctor.obj
        (hoObj ((curry (snd K (monoidalUnderlying q))).app _ h)) =
      hoObj ((curry (snd K (monoidalUnderlying q))).app _
        ((tensorRight tensorUnit c).app _ h)) := by
  have : curry (snd K (monoidalUnderlying q)) ≫ (ihom K).map (tensorRight tensorUnit c) =
      tensorRight tensorUnit c ≫ curry (snd K (monoidalUnderlying q)) := by
    rw [← curry_natural_right, ← curry_natural_left]; rfl
  exact congrArg hoObj (congrArg (fun g => g.app (op ⦋0⦌) h) this)

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Over `tensorUnit` every `(c, d, h, ev)` is an internal hom: every `h(C^K)` is the terminal
category, the fibre being a point. -/
theorem isInternalHom_tensorUnit (c d h : (monoidalUnderlying q) _⦋0⦌)
    (ev : Edge ((tensorRight tensorUnit c).app _ h) d) :
    IsInternalHom tensorUnit c d h ev := by
  intro K
  refine ⟨hK_holds c h K, fun E => ?_⟩
  let Y := (ihom K).obj (monoidalUnderlying q)
  have hT : IsTerminal Y := isTerminalFibre.isTerminalObj (ihom K) _
  have h₀ : Unique (Y _⦋0⦌) :=
    { default := SSet.yonedaEquiv (hT.from _)
      uniq := fun _ => SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _) }
  have h₁ : Subsingleton (Y _⦋1⦌) :=
    ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  have : Unique (((SSet.truncation 2).obj Y) _⦋0⦌₂) := h₀
  have : Subsingleton (((SSet.truncation 2).obj Y) _⦋1⦌₂) := h₁
  have so : Subsingleton (hoFunctor.obj ((ihom K).obj (monoidalUnderlying q))) :=
    inferInstanceAs (Subsingleton ((SSet.truncation 2).obj Y).HomotopyCategory)
  have sh : ∀ x y : hoFunctor.obj ((ihom K).obj (monoidalUnderlying q)), Subsingleton (x ⟶ y) :=
    fun x y => Truncated.HomotopyCategory.subsingleton_hom _ x y
  exact ⟨fun a b _ => (sh _ _).elim a b, fun _ =>
    ⟨eqToHom (so.elim _ _), (sh _ _).elim _ _⟩⟩

/-- The width of `IsInternalHom` (and of `tensorRight`): at the unit `1` of `tensorUnit` there is
an edge `ev : 1 ⊗ 1 → 1`, every such `(1, 1, 1, ev)` is an internal hom `1 = 1^1`, and `q` is not
a monoidal ∞-category. The witness is degenerate in its fibre over `⟨1⟩`, which is a point. -/
theorem internalHom_not_monoidal :
    (∃ ev : Edge ((tensorRight tensorUnit tensorUnit.unit).app _ tensorUnit.unit)
        tensorUnit.unit,
      IsInternalHom tensorUnit tensorUnit.unit tensorUnit.unit tensorUnit.unit ev) ∧
      ¬ IsMonoidalInfinityCategory q :=
  ⟨⟨(Subsingleton.elim tensorUnit.unit
      ((tensorRight tensorUnit tensorUnit.unit).app _ tensorUnit.unit)) ▸ Edge.id _,
    isInternalHom_tensorUnit _ _ _ _⟩, not_isMonoidalInfinityCategory⟩

end InternalHomWidening
