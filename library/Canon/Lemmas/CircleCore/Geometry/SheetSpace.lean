import Canon.Lemmas.CircleCore.Geometry.Sheet

/-!
# The space of plain sheets

Plain sheets form a multiple simplicial space, which maps to the framed bordisms and contracts to
the standard sheet. A sheet is determined by its framed bordism, and tuples with one sheet as a
member that agree still agree after the contraction.

## Main definitions

* `AdditionalLemmas.CircleCore.sheets`: the space of sheets.
* `AdditionalLemmas.CircleCore.sheetsMap`: sheets as framed bordisms.
* `AdditionalLemmas.CircleCore.sheetsContraction`: the contraction.

## Main results

* `AdditionalLemmas.CircleCore.Sheet.gamma_contract`: tuples with a sheet as a member.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

namespace Sheet

variable {k : Fin 3 → ℕ} {l l' l'' : ℕ} (T : Sheet k l)

theorem spatial_id : T.spatial id = T :=
  Sheet.ext (funext fun i => (T.I i).spatial_id)
    (funext fun s => congrArg T.m (ExtSimplex.map_id s))
    (funext fun s => congrArg T.r (ExtSimplex.map_id s))

theorem spatial_comp (f : Fin (l'' + 1) → Fin (l' + 1)) (g : Fin (l' + 1) → Fin (l + 1)) :
    T.spatial (g ∘ f) = (T.spatial g).spatial f :=
  Sheet.ext (funext fun i => (T.I i).spatial_comp f g)
    (funext fun s => congrArg T.m (ExtSimplex.map_comp f g s))
    (funext fun s => congrArg T.r (ExtSimplex.map_comp f g s))

theorem mem_graph (x : HigherBord.Total 1 3 l) : x ∈ T.toFamily.graph 0 ↔
    T.m x.2.2 - T.r x.2.2 * x.1 0 = x.2.1 1 ∧ x.2 ∈ boxFamily T.I := by
  rw [← T.height_apply x.2.2 (x.1 0, x.2.1 0)]
  rfl

/-- A sheet has points over every point of its box. -/
theorem mem_graph_of_mem {t : Fin 3 → ℝ} {s : ExtSimplex l} (h : (t, s) ∈ boxFamily T.I) :
    ((fun _ => (T.m s - t 1) / T.r s, t, s) : HigherBord.Total 1 3 l) ∈ T.toFamily.graph 0 := by
  refine (T.mem_graph _).2 ⟨?_, h⟩
  change T.m s - T.r s * ((T.m s - t 1) / T.r s) = t 1
  rw [mul_div_cancel₀ _ (T.pos s).ne', sub_sub_cancel]

/-- Points of the box of a sheet, at different levels. -/
theorem mem_box {w : ℝ} (h0 : 0 < w) (h1 : w < 1) (s : ExtSimplex l) :
    (fun i => (1 - w) * (T.I i).a 0 s + w * (T.I i).b (Fin.last _) s, s) ∈ boxFamily T.I :=
  fun i => by
    have h := mul_lt_mul_of_pos_left ((T.I i).a_zero_lt_b_last s) h0
    have h' := mul_lt_mul_of_pos_left ((T.I i).a_zero_lt_b_last s) (sub_pos.2 h1)
    exact ⟨by linarith, by linarith⟩

/-- A sheet has points. -/
theorem nonempty_toTuple : (T.toFamily.toTuple.1.2 0).Nonempty :=
  ⟨_, T.toFamily.mem_graphInf.2 ⟨_, 0, ⟨T.mem_graph_of_mem (T.mem_box (w := 1 / 2) (by norm_num)
    (by norm_num) (ExtSimplex.vertex 0)), Submodule.zero_mem _⟩, rfl⟩⟩

variable {T} in
/-- A sheet is determined by its cuts and its framed bordism. -/
theorem eq_of_toTuple_eq {T' : Sheet k l} (hI : T.I = T'.I)
    (h : T.toFamily.toTuple.1.2 0 = T'.toFamily.toTuple.1.2 0) : T = T' := by
  have hg : T.toFamily.graph 0 = T'.toFamily.graph 0 :=
    Set.image_injective.2 HigherBord.Total.toInf_injective
      ((T.toFamily.toStrSimplex 0).image_graphInf.symm.trans
        ((congrArg _ h).trans (T'.toFamily.toStrSimplex 0).image_graphInf))
  have hs (s : ExtSimplex l) : T.m s = T'.m s ∧ T.r s = T'.r s := by
    have key {w : ℝ} (hw : 0 < w) (hw' : w < 1) : ∃ x, T.m s - T.r s * x =
        (1 - w) * (T.I 1).a 0 s + w * (T.I 1).b (Fin.last _) s ∧ T'.m s - T'.r s * x =
          (1 - w) * (T.I 1).a 0 s + w * (T.I 1).b (Fin.last _) s :=
      have h := T.mem_graph_of_mem (T.mem_box hw hw' s)
      ⟨_, ((T.mem_graph _).1 h).1, ((T'.mem_graph _).1 (hg ▸ h)).1⟩
    obtain ⟨x, hx, hx'⟩ := key (w := 1 / 3) (by norm_num) (by norm_num)
    obtain ⟨y, hy, hy'⟩ := key (w := 2 / 3) (by norm_num) (by norm_num)
    have hab := (T.I 1).a_zero_lt_b_last s
    have hxy : x - y ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at hx
      linarith
    have hrr : T.r s = T'.r s := mul_right_cancel₀ hxy (by linarith)
    exact ⟨by rw [hrr] at hx; linarith, hrr⟩
  exact Sheet.ext hI (funext fun s => (hs s).1) (funext fun s => (hs s).2)

/-- The members of the tuple which has a sheet as a member or is empty. -/
theorem mem_gamma {m : ℕ} (s : Fin 2 → Fin (m + 1)) (j : Fin m) (z) :
    z ∈ (T.toFamily.toTuple.gamma s).1.2 j ↔
      s 1 = j.succ ∧ z ∈ T.toFamily.toTuple.1.2 0 := by
  simp [StableStrTuple.gamma]

variable {T} in
/-- Tuples with a sheet as a member that agree still agree when the sheet has moved. -/
theorem gamma_contract {T' : Sheet k l} {m : ℕ} {s s' : Fin 2 → Fin (m + 1)}
    (h : T.toFamily.toTuple.gamma s = T'.toFamily.toTuple.gamma s') (c : Fin (l + 1) → ℝ) :
    (T.contract c).toFamily.toTuple.gamma s = (T'.contract c).toFamily.toTuple.gamma s' := by
  have hI : T.I = T'.I := congrArg (fun p => p.1.1) h
  have hj (j : Fin m) (z) : s 1 = j.succ ∧ z ∈ T.toFamily.toTuple.1.2 0 ↔
      s' 1 = j.succ ∧ z ∈ T'.toFamily.toTuple.1.2 0 := by
    rw [← mem_gamma, ← mem_gamma, h]
  have hs (j : Fin m) : s 1 = j.succ ↔ s' 1 = j.succ :=
    ⟨fun e => ((hj j _).1 ⟨e, T.nonempty_toTuple.some_mem⟩).1,
      fun e => ((hj j _).2 ⟨e, T'.nonempty_toTuple.some_mem⟩).1⟩
  refine Subtype.ext (Prod.ext (congrArg (fun I i => (I i).contract c) hI)
    (funext fun j => Set.ext fun z => ?_))
  rw [mem_gamma, mem_gamma, hs]
  refine and_congr_right fun e => ?_
  rw [eq_of_toTuple_eq hI (Set.ext fun z => ?_)]
  simpa [e, (hs j).2 e] using hj j z

end Sheet

/-- The multiple simplicial space of sheets. -/
def sheets : NUpleSimplicialSpace.{0} 3 where
  obj K :=
    { obj L := Sheet (fun i => (K.unop i).len) L.unop.len
      map f := TypeCat.ofHom (Sheet.spatial · f.unop.toOrderHom)
      map_id L := by
        ext T : 3
        exact Sheet.spatial_id T
      map_comp f g := by
        ext T : 3
        exact Sheet.spatial_comp T g.unop.toOrderHom f.unop.toOrderHom }
  map g := { app L := TypeCat.ofHom (Sheet.reindex · fun i => (g.unop i).toOrderHom) }

/-- Sheets as framed bordisms. -/
def sheetsMap : sheets ⟶ (PBordFrGamma 3 3).obj (1 : ℕ) where
  app K :=
    { app L := TypeCat.ofHom fun T => T.toFamily.toTuple
      naturality L L' f := by
        ext T : 3
        exact (Sheet.toTuple_spatial T f.unop.toOrderHom).symm }
  naturality K K' g := by
    ext L T : 4
    exact (Sheet.toTuple_reindex T fun i => (g.unop i).toOrderHom).symm

/-- Sheets contract to the standard one. -/
def sheetsContraction : sheets ⋙ tensorRight Δ[1] ⟶ sheets where
  app K :=
    { app L := TypeCat.ofHom fun p => Sheet.contract p.1
        fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)
      naturality L L' f := by
        ext p : 3
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
        exact (Sheet.contract_spatial p.1
          (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
          f.unop.toOrderHom).symm }

theorem ι₀_sheetsContraction (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ sheetsContraction.app K = 𝟙 _ := by
  ext L T
  exact Sheet.contract_eq_self (T := T) (c := fun j => (((SSet.stdSimplex.objEquiv
    (SSet.ι₀.app L T).2).toOrderHom j : ℕ) : ℝ)) fun j => Nat.cast_zero

theorem ι₁_sheetsContraction (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ sheetsContraction.app K = SSet.const (X := sheets.obj K) (Sheet.unit _ 0) := by
  ext L T
  exact Sheet.contract_eq_unit (T := T) (c := fun j => (((SSet.stdSimplex.objEquiv
    (SSet.ι₁.app L T).2).toOrderHom j : ℕ) : ℝ)) fun j => Nat.cast_one

end AdditionalLemmas.CircleCore

end
