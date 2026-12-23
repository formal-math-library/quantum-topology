/-
The SO(3) state sum of glued tetrahedra as a colouring sum of the gluing with every corner marked.
-/
import Canon.Bridge.Proofs.TuraevViro.ColourSum
import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Lemmas.Topology.TetrahedralGluing.Cells

/-!
# The `SO(3)` state sum of the plain gluing

The edges and faces of glued tetrahedra are the edges and faces of the gluing without marks.  With
every corner marked there is no factor of a vertex in the sum over colourings, so the `SO(3)` state
sum is the power of the constant, one for each vertex that is not ideal, times that sum.

## Main results

* `TuraevViro.GluedTetrahedra.turaevViroSO3_eq_colouringSum`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The edge class of an edge of the triangulation. -/
def plainEdge : T.Edge → T.toOtherGluing.plain.EdgeCell :=
  Quot.lift (fun x => ⟨T.toOtherGluing.plain.cell (x.1, (localEdgeEquiv.symm x.2).1),
    (localEdgeEquiv.symm x.2).2⟩) fun x y h => by
    obtain ⟨i, h1, h2, h3⟩ := T.edgeRel_of_edgeStep h
    exact Subtype.ext (Quot.sound ⟨i, h1, Prod.ext h2.symm h3.symm⟩)

/-- The edge of the triangulation of a class of pairs of corners, none for a vertex. -/
def edgeOfCell : T.toOtherGluing.plain.Cell → Option T.Edge :=
  Quot.lift (fun x => if h : x.2.IsDiag then none
    else some (T.otherEdgeEquiv.symm (Quot.mk _ (x.1, ⟨x.2, h⟩)))) fun x y h => by
    obtain ⟨i, hi, rfl⟩ := h
    by_cases hd : x.2.IsDiag
    · simp [hd, Sym2.isDiag_map (T.toOtherGluing.plain.vertexMap (x.1, i)).injective]
    · have hd' : ¬ (x.2.map (T.toOtherGluing.plain.vertexMap (x.1, i))).IsDiag :=
        mt (Sym2.isDiag_map (T.toOtherGluing.plain.vertexMap (x.1, i)).injective).1 hd
      simp only [dif_neg hd, dif_neg hd', Option.some.injEq]
      exact congrArg T.otherEdgeEquiv.symm (Quot.sound ⟨i, hi, rfl, rfl⟩)

/-- The edge classes are the edges of the triangulation. -/
theorem plainEdge_bijective : Function.Bijective T.plainEdge := by
  refine ⟨fun e e' h => ?_, fun z => ?_⟩
  · have key : ∀ e, T.edgeOfCell (T.plainEdge e).1 = some e := fun e => by
      induction e using Quot.ind with
      | mk x =>
        refine (dif_neg (localEdgeEquiv.symm x.2).2).trans (congrArg some ?_)
        exact T.otherEdgeEquiv.symm_apply_apply (Quot.mk _ x)
    exact Option.some.inj ((key e).symm.trans (h ▸ key e'))
  · obtain ⟨⟨t, s⟩, hs⟩ := Quot.exists_rep z.1
    have hd : ¬ s.IsDiag := fun hd => z.2 (hs ▸ hd)
    refine ⟨Quot.mk _ (t, localEdgeEquiv ⟨s, hd⟩), Subtype.ext ?_⟩
    rw [← hs]
    exact congrArg (fun u : Canon.TetrahedralGluing.LocalEdge =>
      T.toOtherGluing.plain.cell (t, u.1)) (localEdgeEquiv.symm_apply_apply _)

/-- The colours at a tetrahedron, carried to the edge classes. -/
theorem colourAt_plainEdge {r : ℕ} (f : T.Edge → Colour r) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    (T.toOtherGluing.plain.colourAt
      (f ∘ (Equiv.ofBijective _ T.plainEdge_bijective).symm) t a b).1 =
      T.colour (T.evenColours f) t a b h := by
  rw [_root_.TetrahedralGluing.colourAt, dif_neg h, Function.comp_apply]
  refine congrArg (fun e => (f e).1) ((Equiv.symm_apply_eq _).2 (Subtype.ext ?_))
  show _ = T.toOtherGluing.plain.cell (t, (localEdgeEquiv.symm _).1)
  rw [show localEdgeEquiv.symm ⟨{a, b}, Finset.card_pair h⟩ = ⟨s(a, b), by simpa using h⟩ from
    (Equiv.symm_apply_eq _).2 (Subtype.ext (by simp [coe_localEdgeEquiv, Sym2.toFinset_mk_eq]))]

/-- The weight of a side is that of the first side of its face. -/
theorem triangleInv_side {r : ℕ} {q : ℂˣ} (c : T.Edge → ℕ) (φ : T.Face) :
    triangleInv r q (T.sideColours c (T.side (φ, true))).1
        (T.sideColours c (T.side (φ, true))).2.1 (T.sideColours c (T.side (φ, true))).2.2 =
      triangleInv r q (T.sideColours c (T.side (φ, false))).1
        (T.sideColours c (T.side (φ, false))).2.1 (T.sideColours c (T.side (φ, false))).2.2 := by
  have hne : ∀ {n m : Fin 3}, n ≠ m →
      (T.side (φ, false)).2.succAbove n ≠ (T.side (φ, false)).2.succAbove m :=
    fun h => Fin.succAbove_right_injective.ne h
  have hap : ∀ n, T.perm φ ((T.side (φ, false)).2.succAbove n) ≠ (T.side (φ, true)).2 :=
    fun n => T.perm_apex φ ▸ (T.perm φ).injective.ne (Fin.succAbove_ne _ n)
  have h01 := hne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hne (show (1 : Fin 3) ≠ 2 by decide)
  rw [T.triangleInv_colour c (T.side (φ, true)) ((T.perm φ).injective.ne h01)
    ((T.perm φ).injective.ne h02) ((T.perm φ).injective.ne h12) (hap 0) (hap 1) (hap 2),
    T.colour_perm c φ h01 (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _),
    T.colour_perm c φ h02 (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _),
    T.colour_perm c φ h12 (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)]
  rfl

open _root_.TetrahedralGluing in
/-- **The state sum is the colouring sum with every corner marked.** -/
theorem turaevViroSO3_eq_colouringSum {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) :
    T.turaevViroSO3 r A = (so3TuraevViroEta r (A ^ 2) ^ 2) ^ Nat.card T.Vertex *
      MarkedGluing.colouringSum (fun a : Colour r => colorWeight (A ^ 2) a.1)
        (fun a b c => triangleInv r (A ^ 2) a.1 b.1 c.1)
        (fun a b c d e f => tetrahedronTerm r (A ^ 2) a.1 b.1 c.1 d.1 e.1 f.1)
        (so3TuraevViroEta r (A ^ 2) ^ 2) ⟨T.toOtherGluing.plain, fun _ => True⟩ := by
  classical
  rw [T.turaevViroSO3_eq_sum_colour hr A]
  have hv : IsEmpty (T.toOtherGluing.plain.UnmarkedVertex fun _ => True) := by
    refine ⟨fun ⟨v, hd, hm⟩ => ?_⟩
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep v
    induction s using Sym2.ind with
    | h a b =>
      obtain rfl : a = b := hd
      exact hm (t, a) trivial rfl
  simp only [MarkedGluing.colouringSum, Nat.card_of_isEmpty, pow_zero, one_mul]
  congr 1
  rw [← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective _ ((Equiv.ofBijective _ T.plainEdge_bijective).arrowCongr
    (Equiv.refl (Colour r))).bijective fun f => ?_
  show _ = T.toOtherGluing.plain.colouringWeight _ _ _
    (f ∘ (Equiv.ofBijective _ T.plainEdge_bijective).symm)
  have he : ∀ (t : T.Tet) (a b : Fin 4) (h : a ≠ b), _ :=
    fun t a b h => T.colourAt_plainEdge f t h
  rw [colouringWeight]
  refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_
  · rw [← finprod_eq_prod_of_fintype]
    exact finprod_eq_of_bijective _ (Equiv.ofBijective _ T.plainEdge_bijective).bijective
      fun e => by simp
  · rw [finprod_eq_prod_of_fintype]
    refine prod_congr rfl fun t _ => ?_
    simp only [tetTerm, he t 0 1 (by decide), he t 0 2 (by decide), he t 1 2 (by decide),
      he t 2 3 (by decide), he t 1 3 (by decide), he t 0 3 (by decide)]
  · rw [← finprod_eq_prod_of_fintype]
    let E : T.toOtherGluing.Face ≃ Quot fun f g => T.toOtherGluing.plain.partner f = g :=
      Quot.congr (Equiv.refl (T.Tet × Fin 4)) fun a b =>
        eq_comm (a := b) (b := T.toOtherGluing.partner a)
    refine finprod_eq_of_bijective _ (T.otherFaceEquiv.trans E).bijective fun φ => ?_
    obtain ⟨z, hz⟩ : ∃ z, z = Quot.out ((T.otherFaceEquiv.trans E) φ) := ⟨_, rfl⟩
    have hmem : z = T.side (φ, false) ∨ z = T.side (φ, true) := by
      have hmk : E (T.toOtherGluing.face z) = E (T.toOtherGluing.face (T.side (φ, false))) :=
        hz ▸ Quot.out_eq _
      have h : T.toOtherGluing.face (T.side (φ, false)) = T.toOtherGluing.face z :=
        (E.injective hmk).symm
      rwa [T.toOtherGluing.face_eq_iff, toOtherGluing_partner_side] at h
    have hc : ∀ x : T.Tet × Fin 4, faceTerm (fun a b c => triangleInv r (A ^ 2) a.1 b.1 c.1)
        (T.toOtherGluing.plain.colourAt
          (f ∘ (Equiv.ofBijective _ T.plainEdge_bijective).symm) x.1) x.2 =
          triangleInv r (A ^ 2) (T.sideColours (T.evenColours f) x).1
            (T.sideColours (T.evenColours f) x).2.1 (T.sideColours (T.evenColours f) x).2.2 :=
      fun x => by
        simp only [faceTerm, he x.1 _ _ (Fin.succAbove_right_injective.ne
          (show (0 : Fin 3) ≠ 1 by decide)), he x.1 _ _ (Fin.succAbove_right_injective.ne
          (show (0 : Fin 3) ≠ 2 by decide)), he x.1 _ _ (Fin.succAbove_right_injective.ne
          (show (1 : Fin 3) ≠ 2 by decide))]
        rfl
    rw [hc, ← hz]
    rcases hmem with h | h <;> rw [h]
    exact (T.triangleInv_side _ φ).symm

end TuraevViro.GluedTetrahedra

end
