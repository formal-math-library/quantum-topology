import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.Components
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FinPointedArrows
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Inert projections detect invertible edges

An object of an infinity-operad is a product, relative to finite pointed sets, of its images under
the inert maps to `⟨1⟩`.  So an edge over an identity that is compatible with such projections is
invertible.  For an object over `⟨m + k⟩` it is enough to look at the two inert maps that collapse
the last `k` and the first `m` points.

## Main results

* `ComplementaryLemmas.UnitObject.isInvertibleEdge_of_components`: edges between relative products.
* `ComplementaryLemmas.UnitObject.isInvertibleEdge_of_collapse`: the two collapse maps.
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat FurtherTheory.InertLifts FoundationalLemmas.InfinityOperad
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.UnitObject

variable {O S : SSet.{u}} {p : O ⟶ S} {n : ℕ}

/-- Let `x` be a relative product with projections `e i`.  Edges `r` from `x` and `h` to `x` over
identities, compatible with the projections and edges `O.δ 1 (T i)` of the middle object, have a
composite that is the identity. -/
theorem exists_triangle_of_components {x : O _⦋0⦌} {e : Fin n → O _⦋1⦌}
    (hP : IsRelativeProduct p x e) (he : ∀ i, O.δ 1 (e i) = x) {h r : O _⦋1⦌} (hh : O.δ 0 h = x)
    (hr : O.δ 1 r = x) (hrh : O.δ 0 r = O.δ 1 h) (hph : p.app _ h = S.σ 0 (p.app _ x))
    (hpr : p.app _ r = S.σ 0 (p.app _ x)) (T T' : Fin n → O _⦋2⦌) (hT₂ : ∀ i, O.δ 2 (T i) = h)
    (hT₀ : ∀ i, O.δ 0 (T i) = e i) (hT'₂ : ∀ i, O.δ 2 (T' i) = r)
    (hT'₁ : ∀ i, O.δ 1 (T' i) = e i) (hTT' : ∀ i, O.δ 0 (T' i) = O.δ 1 (T i))
    (hpT : ∀ i, p.app _ (T i) = S.σ 0 (p.app _ (e i)))
    (hpT' : ∀ i, p.app _ (T' i) = S.σ 0 (p.app _ (e i))) :
    ∃ W : O _⦋2⦌, O.δ 2 W = r ∧ O.δ 0 W = h ∧ O.δ 1 W = O.σ 0 x := by
  let b : Fin 3 → O _⦋1⦌ := ![h, O.σ 0 x, r]
  obtain ⟨ω₀, hω₀⟩ := boundary.exists_desc (n := 0) (fun a => SSet.yonedaEquiv.symm (b a)) (by
    intro a c hac
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg SSet.yonedaEquiv.symm ?_
    fin_cases a <;> fin_cases c <;> first
      | exact absurd hac (by decide)
      | skip
    · exact hh.trans (SSet.δ_comp_σ_self_apply (S := O) 0 x).symm
    · exact hrh.symm
    · exact (SSet.δ_comp_σ_succ_apply (S := O) 0 x).trans hr.symm)
  refine (exists_filler hP (k := 1) ω₀ b hω₀ ?_
    (fun i => ![T i, O.σ 0 (e i), T' i, T' i]) ?_ ?_ ?_ (S.σ 0 (S.σ 0 (p.app _ x))) ?_
    (fun i => S.σ 0 (S.σ 0 (p.app _ (e i)))) ?_ ?_).elim ?_
  rotate_left 7
  · rintro W ⟨hW, -, -⟩
    exact ⟨W, hW 2, hW 0, hW 1⟩
  · refine Eq.trans (map_op_congr (fun a => ?_) _) hh
    fin_cases a
    rfl
  · intro i a c hac ha hc
    fin_cases a <;> fin_cases c <;> first
      | exact absurd hac (by decide)
      | exact absurd rfl hc
      | skip
    · exact (SSet.δ_comp_σ_self_apply (S := O) 0 (e i)).trans (hT₀ i).symm
    · exact hTT' i
    · exact (hT'₁ i).trans (SSet.δ_comp_σ_succ_apply (S := O) 0 (e i)).symm
  · intro i
    refine Eq.trans (map_op_congr (fun a => ?_) _) (hT₀ i)
    fin_cases a <;> rfl
  · intro i a
    fin_cases a
    · exact hT₂ i
    · exact (SSet.δ_comp_σ_of_gt_apply (S := O) (i := 1) (j := 0) (by decide) (e i)).trans
        (congrArg _ (he i))
    · exact hT'₂ i
  · intro a
    fin_cases a
    · exact (SSet.δ_comp_σ_self_apply (S := S) 0 _).trans hph.symm
    · exact (SSet.δ_comp_σ_succ_apply (S := S) 0 _).trans (SSet.σ_naturality_apply p 0 x).symm
    · refine (SSet.δ_comp_σ_of_gt_apply (S := S) (i := 1) (j := 0) (by decide) _).trans
        ((congrArg _ (SSet.δ_comp_σ_succ_apply (S := S) 0 _)).trans hpr.symm)
  · intro i j hj
    fin_cases j
    · exact (SSet.δ_comp_σ_self_apply (S := S) 0 _).trans (hpT i).symm
    · exact (SSet.δ_comp_σ_succ_apply (S := S) 0 _).trans (SSet.σ_naturality_apply p 0 (e i)).symm
    · exact (SSet.δ_comp_σ_of_gt_apply (S := S) (i := 1) (j := 0) (by decide) _).trans
        ((congrArg _ (SSet.δ_comp_σ_succ_apply (S := S) 0 _)).trans (hpT' i).symm)
    · exact absurd rfl hj
  · intro i
    refine (SSet.δ_comp_σ_of_gt_apply (S := S) (i := 2) (j := 0) (by decide) _).trans
      (congrArg _ ((SSet.δ_comp_σ_of_gt_apply (S := S) (i := 1) (j := 0) (by decide) _).trans
        (congrArg _ ?_)))
    rw [← SSet.δ_naturality_apply, he]

/-- **An edge between relative products that is compatible with the projections is invertible.** -/
theorem isInvertibleEdge_of_components {h : O _⦋1⦌} {e d : Fin n → O _⦋1⦌}
    (hP : IsRelativeProduct p (O.δ 0 h) e) (hP' : IsRelativeProduct p (O.δ 1 h) d)
    (he : ∀ i, O.δ 1 (e i) = O.δ 0 h) (hph : p.app _ h = S.σ 0 (p.app _ (O.δ 0 h)))
    (T : Fin n → O _⦋2⦌) (hT₂ : ∀ i, O.δ 2 (T i) = h) (hT₀ : ∀ i, O.δ 0 (T i) = e i)
    (hT₁ : ∀ i, O.δ 1 (T i) = d i) (hpT : ∀ i, p.app _ (T i) = S.σ 0 (p.app _ (e i))) :
    O.IsInvertibleEdge h := by
  have hd : ∀ i, O.δ 1 (d i) = O.δ 1 h := fun i => by
    rw [← hT₁, ← hT₂ i]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) (T i)
  have hpd : ∀ i, p.app _ (d i) = p.app _ (e i) := fun i => by
    rw [← hT₁, SSet.δ_naturality_apply, hpT]
    exact SSet.δ_comp_σ_succ_apply (S := S) 0 _
  have hpw : p.app _ (O.δ 1 h) = p.app _ (O.δ 0 h) := by
    rw [SSet.δ_naturality_apply, hph]
    exact SSet.δ_comp_σ_succ_apply (S := S) 0 _
  obtain ⟨r, hr₁, hr₀, hpr, hT'⟩ := exists_edge_of_components hP' hd
    (S.σ 0 (p.app _ (O.δ 0 h))) (SSet.δ_comp_σ_succ_apply (S := S) 0 _)
    ((SSet.δ_comp_σ_self_apply (S := S) 0 _).trans hpw.symm) e he (fun i => by
      rw [← hT₁, ← hT₀ i]
      exact δ_comp_δ_self_apply (i := (0 : Fin 2)) (T i))
    (fun i => S.σ 0 (p.app _ (e i)))
    (fun i => (SSet.δ_comp_σ_of_gt_apply (S := S) (i := 1) (j := 0) (by decide) _).trans
      (congrArg _ (by rw [← SSet.δ_naturality_apply, he])))
    (fun i => (SSet.δ_comp_σ_self_apply (S := S) 0 _).trans (hpd i).symm)
    fun i => SSet.δ_comp_σ_succ_apply (S := S) 0 _
  choose T' hT'₂ hT'₀ hT'₁ hpT' using hT'
  obtain ⟨W, hW₂, hW₀, hW₁⟩ := exists_triangle_of_components hP he rfl hr₁ hr₀ hph hpr T T' hT₂ hT₀
    hT'₂ hT'₁ (fun i => (hT'₀ i).trans (hT₁ i).symm) hpT hpT'
  obtain ⟨V, hV₂, hV₀, hV₁⟩ := exists_triangle_of_components hP' hd hr₀ rfl hr₁.symm
    (by rw [hpr, hpw]) (by rw [hph, hpw]) T' T hT'₂ hT'₀ hT₂ hT₁
    (fun i => (hT₀ i).trans (hT'₁ i).symm) (fun i => by rw [hpT', hpd])
    fun i => by rw [hpT, hpd]
  exact ⟨{ inv := Edge.mk r hr₁ hr₀
           homInvId := Edge.CompStruct.mk V hV₂ hV₀ hV₁
           invHomId := Edge.CompStruct.mk W hW₂ hW₀ hW₁ }⟩

/-- The class of an edge in the homotopy category. -/
abbrev edgeClass {C : SSet.{u}} {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk e.toTruncated

section Factor

variable {C S : SSet.{u}} [Quasicategory C] [Quasicategory S] {p : C ⟶ S} (hp : InnerFibration p)
  {x y z : C _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z} {k : SSet.Edge x z}
  (h : edgeClass f ≫ edgeClass g = edgeClass k)

include hp h

/-- A composite of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge_comp (hf : IsCoCartesianEdge p f.edge) (hg : IsCoCartesianEdge p g.edge) :
    IsCoCartesianEdge p k.edge := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff f g k).2 h
  have := IsCoCartesianEdge.long_of_triangle hp t.simplex (t.d₂.symm ▸ hf) (t.d₀.symm ▸ hg)
  rwa [t.d₁] at this

/-- A coCartesian edge can be cancelled at the start. -/
theorem isCoCartesianEdge_of_comp (hf : IsCoCartesianEdge p f.edge)
    (hk : IsCoCartesianEdge p k.edge) : IsCoCartesianEdge p g.edge := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff f g k).2 h
  have := IsCoCartesianEdge.second_of_triangle hp t.simplex (t.d₂.symm ▸ hf) (t.d₁.symm ▸ hk)
  rwa [t.d₀] at this

end Factor

section Collapse

variable {m k : ℕ}

/-- The components of the left summand. -/
theorem collapseLeft_proj (i : Fin m) : FinPointed.collapseLeft m k ≫ FinPointed.proj m i =
    FinPointed.proj (m + k) (Fin.castAdd k i) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => ?_))
  rcases a with _ | a
  · rfl
  change (Fin.addCases some (fun _ => none) a : Option (Fin m)).bind
    (fun j => if j = i then some (0 : Fin 1) else none) =
      if a = Fin.castAdd k i then some 0 else none
  induction a using Fin.addCases with
  | left a => simp
  | right a =>
    rw [Fin.addCases_right, if_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]
    rfl

/-- The components of the right summand. -/
theorem collapseRight_proj (i : Fin k) : FinPointed.collapseRight m k ≫ FinPointed.proj k i =
    FinPointed.proj (m + k) (Fin.natAdd m i) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun a => ?_))
  rcases a with _ | a
  · rfl
  change (Fin.addCases (fun _ => none) some a : Option (Fin k)).bind
    (fun j => if j = i then some (0 : Fin 1) else none) =
      if a = Fin.natAdd m i then some 0 else none
  induction a using Fin.addCases with
  | left a =>
    rw [Fin.addCases_left, if_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]
    rfl
  | right a => simp

variable {C : SSet.{u}} {q : C ⟶ finPointedNerve.{u}}

/-- Let `e` and `a` be coCartesian edges from `x`, where the map under `e` factors through that
under `a`.  If the composite of an edge `h` to `x` with `a` is coCartesian, so is that with `e`. -/
theorem isCoCartesianEdge_comp_of_factor [Quasicategory C] (hq : InnerFibration q)
    {w x y c : C _⦋0⦌} {h : SSet.Edge w x} {a : SSet.Edge x y} {a' : SSet.Edge w y}
    {e : SSet.Edge x c} {d : SSet.Edge w c} {n₁ n₂ n₃ : FinPointed} {φ : n₁ ⟶ n₂} {ψ : n₂ ⟶ n₃}
    (ha : IsCoCartesianEdge q a.edge) (he : IsCoCartesianEdge q e.edge)
    (ha' : IsCoCartesianEdge q a'.edge) (hqa : q.app _ a.edge = ULift.up (ComposableArrows.mk₁ φ))
    (hqe : q.app _ e.edge = ULift.up (ComposableArrows.mk₁ (φ ≫ ψ)))
    (h₁ : edgeClass h ≫ edgeClass a = edgeClass a') (h₂ : edgeClass h ≫ edgeClass e = edgeClass d) :
    IsCoCartesianEdge q d.edge := by
  have hF : Quasicategory finPointedNerve.{u} :=
    SSet.quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  obtain ⟨E, hE₂, hE₁, -⟩ := ha.exists_two_simplex e.edge (e.src_eq.trans a.src_eq.symm)
    (ULift.up (ComposableArrows.mk₂ φ ψ))
    ((congrArg ULift.up (nerve.δ₂_mk₂_eq φ ψ)).trans hqa.symm)
    ((congrArg ULift.up (nerve.δ₁_mk₂_eq φ ψ)).trans hqe.symm)
  let r : SSet.Edge y c := SSet.Edge.mk (C.δ 0 E)
    ((δ_comp_δ_apply (S := C) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) E).symm.trans
      ((congrArg (C.δ 0) hE₂).trans a.tgt_eq))
    ((δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) E).trans
      ((congrArg (C.δ 0) hE₁).trans e.tgt_eq))
  have h₃ : edgeClass a ≫ edgeClass r = edgeClass e :=
    (TwoCells.nonempty_compStruct_iff a r e).1 ⟨SSet.Edge.CompStruct.mk E hE₂ rfl hE₁⟩
  exact isCoCartesianEdge_comp hq (by rw [← h₁, Category.assoc, h₃, h₂]) ha'
    (isCoCartesianEdge_of_comp hq h₃ ha he)

/-- An edge over an identity can be composed with an edge over any base edge, over that edge. -/
theorem exists_triangle_over {C S : SSet.{u}} {p : C ⟶ S} [InnerFibration p] {h e : C _⦋1⦌}
    (he : C.δ 1 e = C.δ 0 h) (hph : p.app _ h = S.σ 0 (p.app _ (C.δ 0 h))) :
    ∃ T : C _⦋2⦌, C.δ 2 T = h ∧ C.δ 0 T = e ∧ p.app _ T = S.σ 0 (p.app _ e) := by
  obtain ⟨T, hT, hqT⟩ := exists_simplex_of_innerFibration (m := 0) p 1 (by decide) (by decide)
    ![e, h, h] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact he.symm) (S.σ 0 (p.app _ e)) fun j hj => by
      fin_cases j
      · exact SSet.δ_comp_σ_self_apply (S := S) 0 _
      · exact absurd rfl hj
      · refine (SSet.δ_comp_σ_of_gt_apply (S := S) (i := 1) (j := 0) (by decide) _).trans
          (Eq.trans ?_ hph.symm)
        rw [← SSet.δ_naturality_apply, he]
  exact ⟨T, hT 2 (by decide), hT 0 (by decide), hqT⟩

/-- **The two collapse maps detect invertible edges.** In an infinity-operad an edge over an
identity is invertible if its composites with inert edges over the two collapse maps are inert. -/
theorem isInvertibleEdge_of_collapse (hq : SSet.IsInfinityOperad q) {w x y z : C _⦋0⦌}
    {h : SSet.Edge w x} {a : SSet.Edge x y} {a' : SSet.Edge w y} {b : SSet.Edge x z}
    {b' : SSet.Edge w z} (hqh : q.app _ h.edge = finPointedNerve.σ 0 (q.app _ x))
    (hqa : q.app _ a.edge = finStarEdge (FinPointed.collapseLeft m k))
    (hqb : q.app _ b.edge = finStarEdge (FinPointed.collapseRight m k))
    (ha : IsCoCartesianEdge q a.edge) (ha' : IsCoCartesianEdge q a'.edge)
    (hb : IsCoCartesianEdge q b.edge) (hb' : IsCoCartesianEdge q b'.edge)
    (h₁ : edgeClass h ≫ edgeClass a = edgeClass a')
    (h₂ : edgeClass h ≫ edgeClass b = edgeClass b') : C.IsInvertibleEdge h.edge := by
  have hC := SSet.quasicategory_of_innerFibrations_finPointedNerve q hq.1
  have hi : InnerFibration q := ⟨hq.1⟩
  have hx : q.app _ x = finStarVertex (m + k) := by
    rw [← a.src_eq, SSet.δ_naturality_apply, hqa]
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have hw : q.app _ w = finStarVertex (m + k) := by
    rw [← h.src_eq, SSet.δ_naturality_apply, hqh, hx]
    exact SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 0 _
  choose e he₁ hqe he using fun i : Fin (m + k) => hq.2.1 x (finStarEdge (FinPointed.proj _ i))
    (FinPointed.inert_proj _ i) (hx.symm ▸ congrArg ULift.up (ComposableArrows.ext₀ rfl))
  choose T hT₂ hT₀ hqT using fun i => exists_triangle_over (p := q) (h := h.edge)
    ((he₁ i).trans h.tgt_eq.symm) (hqh.trans (by rw [h.tgt_eq]))
  let e' : ∀ i, SSet.Edge x (C.δ 0 (e i)) := fun i => SSet.Edge.mk (e i) (he₁ i) rfl
  let d' : ∀ i, SSet.Edge w (C.δ 0 (e i)) := fun i => SSet.Edge.mk (C.δ 1 (T i))
    ((δ_comp_δ_self_apply (S := C) (i := (1 : Fin 2)) (T i)).trans
      ((congrArg (C.δ 1) (hT₂ i)).trans h.src_eq))
    ((δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) (T i)).symm.trans
      (congrArg (C.δ 0) (hT₀ i)))
  have hd : ∀ i, edgeClass h ≫ edgeClass (e' i) = edgeClass (d' i) := fun i =>
    (TwoCells.nonempty_compStruct_iff h (e' i) (d' i)).1
      ⟨SSet.Edge.CompStruct.mk (T i) (hT₂ i) (hT₀ i) rfl⟩
  have hqd : ∀ i, q.app _ (C.δ 1 (T i)) = finStarEdge (FinPointed.proj _ i) := fun i => by
    rw [SSet.δ_naturality_apply, hqT, hqe]
    exact SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 0 _
  have hd' : ∀ i, IsCoCartesianEdge q (d' i).edge := fun i => by
    induction i using Fin.addCases with
    | left i =>
      exact isCoCartesianEdge_comp_of_factor (e := e' (Fin.castAdd k i)) hi ha
        ((isCocartesianEdge_iff _ _).1 (he _)) ha' hqa
        ((hqe _).trans (congrArg finStarEdge (collapseLeft_proj i).symm)) h₁ (hd _)
    | right i =>
      exact isCoCartesianEdge_comp_of_factor (e := e' (Fin.natAdd m i)) hi hb
        ((isCocartesianEdge_iff _ _).1 (he _)) hb' hqb
        ((hqe _).trans (congrArg finStarEdge (collapseRight_proj i).symm)) h₂ (hd _)
  have hP : IsRelativeProduct q (C.δ 0 h.edge) e := by
    rw [h.tgt_eq]
    exact hq.2.2.1 _ x e hx fun i => ⟨he₁ i, hqe i, he i⟩
  have hP' : IsRelativeProduct q (C.δ 1 h.edge) fun i => C.δ 1 (T i) := by
    rw [h.src_eq]
    exact hq.2.2.1 _ w _ hw fun i => ⟨(d' i).src_eq, hqd i, (isCocartesianEdge_iff _ _).2 (hd' i)⟩
  exact isInvertibleEdge_of_components hP hP' (fun i => (he₁ i).trans h.tgt_eq.symm)
    (hqh.trans (by rw [h.tgt_eq])) T hT₂ hT₀ (fun _ => rfl) hqT

end Collapse

end ComplementaryLemmas.UnitObject
