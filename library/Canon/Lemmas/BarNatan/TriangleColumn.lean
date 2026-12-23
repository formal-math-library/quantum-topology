/-
Columns of the chain map of the third move that give those of the projection.
-/
import Canon.Lemmas.BarNatan.TriangleEntryValues

/-!
# Columns of the chain map of the third move

When the apex crossing has the smoothing `1` in the state with the circle, the chain map of the
third move carries the projection of the second triangle, followed by the identification
backwards, to the projection of the first: at a smoothing that is not contracted its column is
the identity and, at the state opposite to the circle, one cobordism made of disks from the state
with the circle.

## Main results

* `BarNatan.disks_comp_disks_triangleIdent`: the identification is inverted by disks;
* `BarNatan.sum_triangleEntry_comp_column`: the columns.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram TriangleEntryValues

/-- Disks there and back between smoothings with models on which they compose to the identity. -/
theorem TangleDiagram.IsModel.disks_comp_disks {k : ℕ} {T T' : TangleDiagram k}
    {V : T.State → Smoothing k} {V' : T'.State → Smoothing k} (hV : T.IsModel V)
    (hV' : T'.IsModel V') (s : T.State) (t : T'.State)
    (h : (Cobordism.disks (V (T.overState s)) (V' (T'.overState t))).compSearch
      (Cobordism.disks (V' (T'.overState t)) (V (T.overState s))) = Cobordism.id _) :
    Cob3l.homMk (Cobordism.disks (T.smoothing s) (T'.smoothing t)) ≫
      Cob3l.homMk (Cobordism.disks (T'.smoothing t) (T.smoothing s)) =
        𝟙 (Cob3l.of (T.smoothing s)) := by
  rw [← cancel_mono (hV.vertexIso s).hom, Category.assoc, hV'.vertexIso_disks hV,
    ← Category.assoc, hV.vertexIso_disks hV', Category.assoc, Category.id_comp, Cob3l.homMk_comp,
    Cobordism.comp_eq_compSearch, h, Cob3l.homMk_id, Category.comp_id]

variable (h : Equiv.Perm (Fin 3))

/-- The identification of two smoothings that are not contracted is inverted by disks. -/
theorem disks_comp_disks_triangleIdent {b : Fin 3 → Bool}
    (hb : ¬ IsContractedState (TangleDiagram.oddOver (triangle h)) b) :
    Cob3l.homMk (Cobordism.disks ((triangle h).smoothing b)
        ((triangle' h).smoothing (triangleIdent (TangleDiagram.oddOver (triangle h)) b))) ≫
      Cob3l.homMk (Cobordism.disks
        ((triangle' h).smoothing (triangleIdent (TangleDiagram.oddOver (triangle h)) b))
        ((triangle h).smoothing b)) =
      𝟙 (Cob3l.of ((triangle h).smoothing b)) := by
  obtain ⟨_, _, _, _, -, -, hI, -, -, -⟩ := triCheck_of_perm h
  obtain ⟨-, -, hI⟩ := hI
  obtain ⟨-, -, -, -, h1, -⟩ := hI b fun hc => hb hc
  exact (triangle_isModel h).disks_comp_disks (triangle'_isModel h) b _ h1

/-- The sign of a smoothing that is not contracted squares to one. -/
theorem triangleSign_mul_self (o : Fin 3 → Bool) (hv : o 0 = o 1 ∨ o 1 = o 2)
    (b : Fin 3 → Bool) : triangleSign o b * triangleSign o b = 1 := by
  revert o b
  decide +kernel

/-- **The columns.**  Followed by the identification backwards and, at the state opposite to the
circle, by disks from the circle, the chain map of the third move is the projection of the first
triangle. -/
theorem sum_triangleEntry_comp_column (ha : triangleCircle (TangleDiagram.oddOver (triangle h))
    (triangleApex (TangleDiagram.oddOver (triangle h))) = true)
    {c : Fin 3 → Bool} (hc : ¬ IsContractedState (TangleDiagram.oddOver (triangle h)) c)
    (s : Fin 3 → Bool)
    {C : ∀ u : Fin 3 → Bool,
      Cob3l.of ((triangle' h).smoothing u) ⟶ Cob3l.of ((triangle h).smoothing c)}
    (hC : ∀ u, C u = if u = triangleIdent (TangleDiagram.oddOver (triangle h)) c then
        triangleSign (TangleDiagram.oddOver (triangle h)) c •
          Cob3l.homMk (Cobordism.disks ((triangle' h).smoothing u) ((triangle h).smoothing c))
      else if u = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧
          c = triangleOpposite (TangleDiagram.oddOver (triangle h)) then
        (-triangleOppositeSign (TangleDiagram.oddOver (triangle h))) •
          Cob3l.homMk (Cobordism.disks ((triangle' h).smoothing u) ((triangle h).smoothing c))
      else 0) :
    ∑ u : Fin 3 → Bool, triangleEntry h s u ≫ C u =
      cubeDelta (fun u => Cob3l.of ((triangle h).smoothing u)) s c +
        if s = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧
            c = triangleOpposite (TangleDiagram.oddOver (triangle h)) then
          triangleOppositeSign (TangleDiagram.oddOver (triangle h)) •
            Cob3l.homMk (Cobordism.disks ((triangle h).smoothing s) ((triangle h).smoothing c))
        else 0 := by
  have hX := isSide_triangle h
  have hY := isSide_triangle' h
  have hε := triangleSign_mul_self _ hX.valid c
  have hback := disks_comp_disks_triangleIdent h hc
  obtain ⟨hτ, hττ, -, hτp⟩ := ident_retained _ hX.valid c hc
  obtain ⟨hεp, -, -⟩ := out_of_circle _ hX.valid ha
  have hpp := ident_opposite (TangleDiagram.oddOver (triangle h)) hX.valid
  have hcirc : triangleCircle (TangleDiagram.oddOver (triangle h)) ≠
      triangleIdent (TangleDiagram.oddOver (triangle h)) c := fun e => hτ (.inr (.inl e.symm))
  refine (Finset.sum_congr rfl fun u _ => congrArg (_ ≫ ·) ((hC u).trans (?_ : _ =
    triangleSign (TangleDiagram.oddOver (triangle h)) c •
      ((cubeDelta (fun u => Cob3l.of ((triangle' h).smoothing u)) u
            (triangleIdent (TangleDiagram.oddOver (triangle h)) c) +
          if u = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧
              triangleIdent (TangleDiagram.oddOver (triangle h)) c =
                triangleOpposite (TangleDiagram.oddOver (triangle h)) then
            triangleOppositeSign (TangleDiagram.oddOver (triangle h)) •
              Cob3l.homMk (Cobordism.disks ((triangle' h).smoothing u)
                ((triangle' h).smoothing (triangleIdent (TangleDiagram.oddOver (triangle h)) c)))
          else 0) ≫
        Cob3l.homMk (Cobordism.disks
          ((triangle' h).smoothing (triangleIdent (TangleDiagram.oddOver (triangle h)) c))
          ((triangle h).smoothing c)))))).trans ?_
  · by_cases hu : u = triangleIdent (TangleDiagram.oddOver (triangle h)) c
    · subst hu
      erw [if_pos rfl, cubeDelta_self, if_neg fun e => hcirc e.1.symm, add_zero, Category.id_comp]
    · erw [if_neg hu, cubeDelta_of_ne _ hu, zero_add]
      by_cases hp : u = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧
          c = triangleOpposite (TangleDiagram.oddOver (triangle h))
      · obtain ⟨rfl, rfl⟩ := hp
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, hpp⟩, hεp, Preadditive.zsmul_comp, hpp,
          hY.disks_ident, neg_one_zsmul, neg_zsmul]
      · rw [if_neg hp, if_neg fun e => hp ⟨e.1, hτp.1 e.2⟩, Limits.zero_comp, smul_zero]
  simp only [Preadditive.comp_zsmul, ← Finset.smul_sum, ← Category.assoc, ← Preadditive.sum_comp]
  rw [sum_triangleEntry_comp_retract h ha s hτ]
  by_cases hs : s = c
  · subst hs
    rw [if_pos ⟨hc, rfl⟩, Preadditive.zsmul_comp, hback, smul_smul, hε, one_smul]
    erw [cubeDelta_self,
      if_neg fun e => hc (.inr (.inl e.1)), add_zero]
  · erw [if_neg fun e => hs ?_, cubeDelta_of_ne _ hs, zero_add]
    swap
    · rw [← hττ, e.2, (ident_retained _ hX.valid s e.1).2.1]
    by_cases hp : s = triangleCircle (TangleDiagram.oddOver (triangle h)) ∧
        c = triangleOpposite (TangleDiagram.oddOver (triangle h))
    · obtain ⟨rfl, rfl⟩ := hp
      rw [if_pos ⟨rfl, hpp⟩, if_pos ⟨rfl, rfl⟩, hεp, Preadditive.zsmul_comp, smul_smul,
        neg_one_mul, neg_neg, hpp, ← hX.disks_ident, Category.assoc]
      rw [hpp] at hback
      rw [hback, Category.comp_id]
    · rw [if_neg fun e => hp ⟨e.1, hτp.1 e.2⟩, if_neg hp, Limits.zero_comp, smul_zero]

end BarNatan
