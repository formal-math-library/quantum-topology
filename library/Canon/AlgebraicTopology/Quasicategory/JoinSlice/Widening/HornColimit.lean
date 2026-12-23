import Canon.AlgebraicTopology.Quasicategory.JoinSlice

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.WideningHornColimit

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The map out of the empty simplicial set. -/
def fromEmpty (T : SSet.{u}) : emptySSet.{u} ⟶ T where
  app _ := ↾fun x ↦ PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- The empty simplicial set is a Kan complex: every horn has a face, so no horn maps to it. -/
instance kanComplex_emptySSet : KanComplex emptySSet.{u} :=
  KanComplex.iff.2 fun _ i f _ ↦
    PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The vertex of the point `𝟙_ SSet`. -/
noncomputable def pt : (𝟙_ SSet.{u}) _⦋0⦌ := yonedaEquiv (toUnit Δ[0])

/-- A map from a simplicial set without vertices to one with a vertex is not a weak
equivalence. -/
lemma not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsEmpty (X _⦋0⦌))
    (y : Y _⦋0⦌) : ¬ IsWeakEquivalence f := by
  intro h
  let g : X ⟶ emptySSet :=
    { app n := ↾fun x ↦ (hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
      naturality m _ _ := by
        ext x; exact (hX.false (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim }
  obtain ⟨k, -⟩ := (h emptySSet).1 g
  exact PEmpty.elim (k.app _ y)

/-- A simplicial set weakly equivalent to the point has a vertex. -/
lemma nonempty_of_isWeakEquivalence_toUnit {E : SSet.{u}} (h : IsWeakEquivalence (toUnit E)) :
    Nonempty (E _⦋0⦌) := by
  by_contra hE
  exact not_isWeakEquivalence_of_isEmpty _ (not_nonempty_iff.1 hE) pt h

instance subsingleton_terminal_type : Subsingleton (⊤_ (Type u)) :=
  Types.terminalIso.{u}.toEquiv.injective.subsingleton

/-- The point of `⊤_ Type`. -/
noncomputable def termPt : ⊤_ (Type u) := Types.terminalIso.{u}.inv PUnit.unit

/-- The `n`-simplices of `C_{∅/}` are those of `C`. -/
noncomputable def sliceUnderEmptyEquiv (C : SSet.{u}) (n : SimplexCategory) :
    (sliceUnder (fromEmpty C)).obj (op n) ≃ C.obj (op n) where
  toFun s := s.1.app (op WithInitial.star) termPt
  invFun c := ⟨{ app b := ↾fun σ ↦ (match b, σ with
                   | ⟨.star⟩, _ => c
                   | ⟨.of _⟩, σ => (show PEmpty from σ).elim)
                 naturality := by
                   rintro ⟨b | b⟩ ⟨b' | b'⟩ f <;> ext σ
                   · exact (show PEmpty from σ).elim
                   · exact (show PEmpty from σ).elim
                   · exact (show PEmpty from f.unop).elim
                   · obtain rfl : f = 𝟙 _ := rfl
                     simp only [CategoryTheory.Functor.map_id]
                     rfl }, by
    rintro ⟨b | b⟩ σ
    · exact (show PEmpty from σ).elim
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _⟩
  left_inv s := by
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
    ext σ
    rcases b with ⟨b | b⟩
    · exact (show PEmpty from σ).elim
    · exact congrArg (s.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
  right_inv _ := rfl

/-- `C_{∅/} ≅ C`. -/
noncomputable def sliceUnderEmptyIso (C : SSet.{u}) : sliceUnder (fromEmpty C) ≅ C :=
  NatIso.ofComponents (fun n ↦ (sliceUnderEmptyEquiv C n.unop).toIso) (fun _ ↦ rfl)

/-- A constant map takes every vertex to its value. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Y.map_id]
  rfl

/-- The projection of `homSpace X x y` to `X^{Δ¹}`. -/
noncomputable def homSpaceFst (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst _ _

lemma homSpaceFst_condition (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpaceFst X x y ≫ lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X) =
      (pullback.snd _ _ : homSpace X x y ⟶ Δ[0]) ≫ lift (const (X := Δ[0]) x) (const y) :=
  pullback.condition

/-- A vertex of `homSpace X x y` is a map `Δ¹ ⟶ X` (a vertex of `X^{Δ¹}`) from `x` to `y`. -/
lemma homSpace_ev {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌) :
    ((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
        (stdSimplex.obj₀Equiv.symm 0, (homSpaceFst X x y).app _ v)) = x ∧
      ((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
        (stdSimplex.obj₀Equiv.symm 1, (homSpaceFst X x y).app _ v)) = y := by
  have h := congrArg (fun k ↦ k.app (op ⦋0⦌) v) (homSpaceFst_condition X x y)
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg Prod.fst h).trans
      (const_app_zero (X := Δ[0]) x (stdSimplex.obj₀Equiv.symm 0)))
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm 0) ((homSpaceFst X x y).app _ v)]
    rfl
  · refine Eq.trans ?_ ((congrArg Prod.snd h).trans
      (const_app_zero (X := Δ[0]) y (stdSimplex.obj₀Equiv.symm 0)))
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm 1) ((homSpaceFst X x y).app _ v)]
    rfl

/-- A vertex of `homSpace X x y` gives an edge of `X` from `x` to `y`. -/
lemma homSpace_edge {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌) :
    ∃ E : X _⦋1⦌, X.δ 1 E = x ∧ X.δ 0 E = y := by
  obtain ⟨hx, hy⟩ := homSpace_ev v
  let w := (homSpaceFst X x y).app (op ⦋0⦌) v
  let F := (ihom.ev Δ[1]).app X
  let z : Δ[1] _⦋1⦌ × ((ihom Δ[1]).obj X) _⦋1⦌ :=
    (stdSimplex.objEquiv.symm (𝟙 _), ((ihom Δ[1]).obj X).σ 0 w)
  have h0 : Δ[1].δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
    ext i; fin_cases i; rfl
  have h1 : Δ[1].δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
    ext i; fin_cases i; rfl
  have e1 : (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
      (Δ[1].δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), ((ihom Δ[1]).obj X).δ 1
        (((ihom Δ[1]).obj X).σ 0 w))) = (stdSimplex.obj₀Equiv.symm 0, w) :=
    Prod.ext h1 (δ_comp_σ_succ_apply (S := (ihom Δ[1]).obj X) 0 w)
  have e0 : (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
      (Δ[1].δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), ((ihom Δ[1]).obj X).δ 0
        (((ihom Δ[1]).obj X).σ 0 w))) = (stdSimplex.obj₀Equiv.symm 1, w) :=
    Prod.ext h0 (δ_comp_σ_self_apply (S := (ihom Δ[1]).obj X) 0 w)
  refine ⟨F.app _ z, ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (F.app (op ⦋0⦌)) e1).trans hx)
    exact (NatTrans.naturality_apply F (SimplexCategory.δ 1).op z).symm
  · refine Eq.trans ?_ ((congrArg (F.app (op ⦋0⦌)) e0).trans hy)
    exact (NatTrans.naturality_apply F (SimplexCategory.δ 0).op z).symm

/-- The vertex `k` of the inner horn `Λ[2, 1]`. -/
def hornVertex (k : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ := horn.const 0 1 k (op ⦋0⦌)

/-- The index in `Fin 3` of a vertex of `Λ[2, 1]`. -/
def idx (a : (Λ[2, 1] : SSet.{u}) _⦋0⦌) : Fin 3 := (a.1 : Δ[2] _⦋0⦌) 0

lemma idx_hornVertex (k : Fin 3) : idx (hornVertex.{u} k) = k := rfl

lemma idx_δ_one (e : (Λ[2, 1] : SSet.{u}) _⦋1⦌) :
    idx ((Λ[2, 1] : SSet.{u}).δ 1 e) = (e.1 : Δ[2] _⦋1⦌) 0 := rfl

lemma idx_δ_zero (e : (Λ[2, 1] : SSet.{u}) _⦋1⦌) :
    idx ((Λ[2, 1] : SSet.{u}).δ 0 e) = (e.1 : Δ[2] _⦋1⦌) 1 := rfl

/-- An edge of `Λ[2, 1]` goes up: its source is at most its target. -/
lemma hornEdge_ends_le (E : (Λ[2, 1] : SSet.{u}) _⦋1⦌) :
    idx ((Λ[2, 1] : SSet.{u}).δ 1 E) ≤ idx ((Λ[2, 1] : SSet.{u}).δ 0 E) :=
  stdSimplex.monotone_apply E.1 (show (0 : Fin 2) ≤ 1 by decide)

/-- `Λ[2, 1]` has no edge from `0` to `2`. -/
lemma not_hornEdge_zero_two (E : (Λ[2, 1] : SSet.{u}) _⦋1⦌)
    (h1 : idx ((Λ[2, 1] : SSet.{u}).δ 1 E) = 0) (h0 : idx ((Λ[2, 1] : SSet.{u}).δ 0 E) = 2) :
    False := by
  obtain ⟨j, hj1, hjr⟩ := (mem_horn_iff_notMem_range E.1 1).1 E.2
  fin_cases j
  · exact hjr ⟨0, (idx_δ_one E).symm.trans h1⟩
  · exact hj1 rfl
  · exact hjr ⟨1, (idx_δ_zero E).symm.trans h0⟩

/-- No vertex of `Λ[2, 1]` has an edge to every vertex. -/
lemma horn_no_initial (a : (Λ[2, 1] : SSet.{u}) _⦋0⦌)
    (hall : ∀ b : (Λ[2, 1] : SSet.{u}) _⦋0⦌, ∃ E : (Λ[2, 1] : SSet.{u}) _⦋1⦌,
      (Λ[2, 1] : SSet.{u}).δ 1 E = a ∧ (Λ[2, 1] : SSet.{u}).δ 0 E = b) : False := by
  by_cases hk : idx a = 0
  · obtain ⟨E, h1, h0⟩ := hall (hornVertex 2)
    refine not_hornEdge_zero_two E ?_ ?_
    · rw [h1]; exact hk
    · rw [h0]; exact idx_hornVertex 2
  · obtain ⟨E, h1, h0⟩ := hall (hornVertex 0)
    have h := hornEdge_ends_le E
    rw [h1, h0, idx_hornVertex] at h
    exact hk (le_antisymm h (Fin.zero_le _))

/-- Widening, the instance evaluated: in `C = Λ[2, 1]` (not a quasi-category) the empty diagram
`p : ∅ ⟶ C` has no colimit vertex: `SSet.IsColimitVertex c` is false at every vertex `c` of
`C_{p/}` (`SSet.sliceUnder p`).
Catalogue: ht-def-colimit. -/
theorem not_isColimitVertex_horn (c : (sliceUnder (fromEmpty (Λ[2, 1] : SSet.{u}))) _⦋0⦌) :
    ¬ IsColimitVertex c := by
  intro hc
  refine horn_no_initial ((sliceUnderEmptyIso (Λ[2, 1] : SSet.{u})).hom.app _ c) fun b ↦ ?_
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence_toUnit
    (hc ((sliceUnderEmptyIso (Λ[2, 1] : SSet.{u})).inv.app (op ⦋0⦌) b))
  obtain ⟨E, h1, h0⟩ := homSpace_edge v
  refine ⟨(sliceUnderEmptyIso (Λ[2, 1] : SSet.{u})).hom.app _ E, ?_, ?_⟩
  · exact (NatTrans.naturality_apply (sliceUnderEmptyIso (Λ[2, 1] : SSet.{u})).hom
      (SimplexCategory.δ 1).op E).symm.trans (congrArg _ h1)
  · exact ((NatTrans.naturality_apply (sliceUnderEmptyIso (Λ[2, 1] : SSet.{u})).hom
      (SimplexCategory.δ 0).op E).symm.trans (congrArg _ h0)).trans
        (congrArg (fun f ↦ f.app (op ⦋0⦌) b) (sliceUnderEmptyIso (Λ[2, 1] : SSet.{u})).inv_hom_id)

/-- The source's assumption fails at the instance: the inner horn `Λ[2, 1]` is not a
quasi-category. A filler of the identity `Λ[2, 1] ⟶ Λ[2, 1]` over `Δ[2]` would send the top
simplex of `Δ[2]` to a `2`-simplex of `Λ[2, 1]` with all three vertices, and `Λ[2, 1]` has none. -/
theorem not_quasicategory_horn₂₁ : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let top : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ top).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f top ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f top) = ⟨_, hm⟩ :=
      (congr_arg (fun t ↦ t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f top).symm.trans h1)
  refine (σ.app _ top).2 (Set.eq_univ_of_forall fun j ↦ Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The witness whole: at the one instance `C = Λ[2, 1]`, `p : ∅ ⟶ C`, `SSet.IsColimitVertex` is
evaluated (false at every vertex of `C_{p/}`), and `C` is not a quasi-category.
Catalogue: ht-def-colimit. -/
theorem widening_witness :
    (∀ c : (sliceUnder (fromEmpty (Λ[2, 1] : SSet.{u}))) _⦋0⦌, ¬ IsColimitVertex c) ∧
    ¬ (Λ[2, 1] : SSet.{u}).Quasicategory :=
  ⟨not_isColimitVertex_horn, not_quasicategory_horn₂₁⟩

end SSet.WideningHornColimit
