import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Gauge
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualMarkings
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Expansion

/-!
# The colours of the dual that a colouring of a triangulation gives

A colouring of the edges and triangles of a complex colours each triangle of a surface of the
decorated dual by the colour of the edge to which its surface is dual and each edge of a line by
the colour of its triangle.  The colours that occur in the state sum of the dual are of this kind.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main definitions

* `DefectTQFT.Comparison.surfaceEdge`, `lineTriangle`: the edge and the triangle of a cell.
* `DefectTQFT.Comparison.surfaceColours`, `lineColours`: the colours of a colouring.

## Main results

* `DefectTQFT.Comparison.surfaceColours_eq_sheetColour`: the colours agree along the lines.
* `DefectTQFT.Comparison.colours_injective`, `exists_colours_eq`: the colours that agree come
  from one colouring.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open Diagonal DualCells

variable {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {sgn : Finset (Fin N) → ℤˣ}
  {k : Type u} [Field k] {A : OrbifoldLabels (_root_.trivialRTData k)}

/-- An ordered edge is determined by its ends. -/
theorem ordEdge_ext {e e' : K.OrdEdge}
    (h : ({e.1.1, e.1.2} : Finset (Fin N)) = {e'.1.1, e'.1.2}) : e = e' := by
  have h₁ := h.subset (mem_insert_self _ _)
  have h₂ := h.subset (mem_insert_of_mem (mem_singleton_self _))
  have := e.2.1
  have := e'.2.1
  simp only [mem_insert, mem_singleton] at h₁ h₂
  refine Subtype.ext (Prod.ext ?_ ?_) <;> omega

/-- An ordered triangle is determined by its vertices. -/
theorem ordTriangle_ext {t t' : K.OrdTriangle}
    (h : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)) = {t'.1.1, t'.1.2.1, t'.1.2.2}) :
    t = t' := by
  have h₁ := h.subset (mem_insert_self _ _)
  have h₂ := h.subset (mem_insert_of_mem (mem_insert_self _ _))
  have h₃ := h.subset (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have := t.2.1
  have := t.2.2.1
  have := t'.2.1
  have := t'.2.2.1
  simp only [mem_insert, mem_singleton] at h₁ h₂ h₃
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> omega

/-- Two vertices that span a face are an ordered edge. -/
theorem exists_ordEdge {s : Finset (Fin N)} (hc : s.card = 2) (hs : s ∈ K.faces) :
    ∃ e : K.OrdEdge, ({e.1.1, e.1.2} : Finset (Fin N)) = s := by
  have h : ({s.orderEmbOfFin hc 0, s.orderEmbOfFin hc 1} : Finset (Fin N)) = s := by
    conv_rhs => rw [← image_orderEmbOfFin_univ s hc]
    simp [show (univ : Finset (Fin 2)) = {0, 1} from rfl]
  exact ⟨⟨(_, _), (s.orderEmbOfFin hc).strictMono (by decide), h.symm ▸ hs⟩, h⟩

/-- Three vertices that span a face are an ordered triangle. -/
theorem exists_ordTriangle {s : Finset (Fin N)} (hc : s.card = 3) (hs : s ∈ K.faces) :
    ∃ t : K.OrdTriangle, ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)) = s := by
  have h : ({s.orderEmbOfFin hc 0, s.orderEmbOfFin hc 1, s.orderEmbOfFin hc 2} :
      Finset (Fin N)) = s := by
    conv_rhs => rw [← image_orderEmbOfFin_univ s hc]
    simp [show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl]
  exact ⟨⟨(_, _, _), (s.orderEmbOfFin hc).strictMono (by decide),
    (s.orderEmbOfFin hc).strictMono (by decide), h.symm ▸ hs⟩, h⟩

/-- The chain of an edge, a triangle and a tetrahedron. -/
theorem dualCell_triple {e T σ : Finset (Fin N)} (hσ : σ ∈ K.faces) (he : e.card = 2)
    (heT : e ⊆ T) (hTσ : T ⊆ σ) : dualCell ({e, T, σ} : Finset (Finset (Fin N))) = e := by
  refine dualCell_eq K (mem_subdivision hσ (insert_nonempty _ _) ?_ ?_) (mem_insert_self _ _)
    (by simp [heT, heT.trans hTσ])
  · intro a ha b hb _
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact Or.inl subset_rfl | exact Or.inl heT | exact Or.inr heT | exact Or.inl hTσ
      | exact Or.inr hTσ | exact Or.inl (heT.trans hTσ) | exact Or.inr (heT.trans hTσ)
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    have hne : e.Nonempty := card_pos.1 (by omega)
    exact ⟨⟨heT.trans hTσ, hne⟩, ⟨hTσ, hne.mono heT⟩, subset_rfl,
      hne.mono (heT.trans hTσ)⟩

/-- The chain of a triangle and a tetrahedron. -/
theorem dualCell_pair {T σ : Finset (Fin N)} (hσ : σ ∈ K.faces) (hT : T.card = 3)
    (hsub : T ⊆ σ) : dualCell ({T, σ} : Finset (Finset (Fin N))) = T := by
  refine dualCell_eq K (mem_subdivision hσ (insert_nonempty _ _) ?_ ?_) (mem_insert_self _ _)
    (by simp [hsub])
  · intro a ha b hb hab
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab, Or.inl hsub, Or.inr hsub, absurd rfl hab]
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    have hne : T.Nonempty := card_pos.1 (by omega)
    exact ⟨⟨hsub, hne⟩, subset_rfl, hne.mono hsub⟩

variable (K sgn A) in
/-- A triangle of a surface is dual to an ordered edge. -/
theorem exists_surfaceEdge (t : SurfaceCell (A.dualComplex 0 K sgn)) :
    ∃ e : K.OrdEdge, dualCell (chainOf N t.cell) = {e.1.1, e.1.2} := by
  obtain ⟨e, T, σ, hσ, he, -, -, heT, hTσ, hc, -⟩ := exists_surfaceChain K sgn A t
  obtain ⟨E, hE⟩ := exists_ordEdge he
    ((K.isRelLowerSet_faces hσ).2 (heT.trans hTσ) (card_pos.1 (by omega)))
  exact ⟨E, by rw [hc, chainOf_chainCell, dualCell_triple hσ he heT hTσ, hE]⟩

variable (K sgn A) in
/-- An edge of a line is dual to an ordered triangle. -/
theorem exists_lineTriangle (l : LineCell (A.dualComplex 0 K sgn)) :
    ∃ t : K.OrdTriangle, dualCell (chainOf N l.cell) = {t.1.1, t.1.2.1, t.1.2.2} := by
  obtain ⟨T, σ, hσ, hT, -, hsub, hc, -⟩ := exists_lineChain K sgn A l
  obtain ⟨t, ht⟩ := exists_ordTriangle hT
    ((K.isRelLowerSet_faces hσ).2 hsub (card_pos.1 (by omega)))
  exact ⟨t, by rw [hc, chainOf_chainCell, dualCell_pair hσ hT hsub, ht]⟩

/-- The edge to which the surface of a triangle of the dual is dual. -/
def surfaceEdge (t : SurfaceCell (A.dualComplex 0 K sgn)) : K.OrdEdge :=
  (exists_surfaceEdge K sgn A t).choose

/-- The triangle to which the line of an edge of the dual is dual. -/
def lineTriangle (l : LineCell (A.dualComplex 0 K sgn)) : K.OrdTriangle :=
  (exists_lineTriangle K sgn A l).choose

/-- The edge of the chain of an edge, a triangle and a tetrahedron. -/
theorem surfaceEdge_eq {t : SurfaceCell (A.dualComplex 0 K sgn)} {e T σ : Finset (Fin N)}
    (hσ : σ ∈ K.faces) (he : e.card = 2) (heT : e ⊆ T) (hTσ : T ⊆ σ)
    (ht : t.cell = chainCell {e, T, σ}) :
    ({(surfaceEdge t).1.1, (surfaceEdge t).1.2} : Finset (Fin N)) = e := by
  rw [surfaceEdge, ← (exists_surfaceEdge K sgn A t).choose_spec, ht, chainOf_chainCell,
    dualCell_triple hσ he heT hTσ]

/-- The triangle of the chain of a triangle and a tetrahedron. -/
theorem lineTriangle_eq {l : LineCell (A.dualComplex 0 K sgn)} {T σ : Finset (Fin N)}
    (hσ : σ ∈ K.faces) (hT : T.card = 3) (hsub : T ⊆ σ) (hl : l.cell = chainCell {T, σ}) :
    ({(lineTriangle l).1.1, (lineTriangle l).1.2.1, (lineTriangle l).1.2.2} : Finset (Fin N)) =
      T := by
  rw [lineTriangle, ← (exists_lineTriangle K sgn A l).choose_spec, hl, chainOf_chainCell,
    dualCell_pair hσ hT hsub]

/-- The three edges of an ordered triangle by the slots of its sheets. -/
theorem erase_vertex_eq (t : K.OrdTriangle)
    (hc : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)).card = 3) (j : Fin 3) :
    ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)).erase
        (({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)).orderEmbOfFin hc (![1, 2, 0] j)) =
      {(![t.edge1, t.edge2, t.edge0] j).1.1, (![t.edge1, t.edge2, t.edge0] j).1.2} := by
  have hmono : StrictMono (![t.1.1, t.1.2.1, t.1.2.2] : Fin 3 → Fin N) :=
    Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [t.2.1, t.2.2.1]
  have hemb := orderEmbOfFin_unique (f := ![t.1.1, t.1.2.1, t.1.2.2]) hc
    (fun i => by fin_cases i <;> simp) hmono
  rw [← hemb]
  have h1 := t.2.1
  have h2 := t.2.2.1
  ext x
  fin_cases j <;>
    simp only [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2, mem_erase, mem_insert,
      mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    omega

/-- Different slots of a triangle have different edges. -/
theorem slotEdges_injective (t : K.OrdTriangle) :
    Function.Injective ![t.edge1, t.edge2, t.edge0] := by
  intro j j' h
  have h₁ : t.1.1.val < t.1.2.1.val := t.2.1
  have h₂ : t.1.2.1.val < t.1.2.2.val := t.2.2.1
  have h' := congrArg (fun e : K.OrdEdge => (e.1.1.val, e.1.2.val)) h
  fin_cases j <;> fin_cases j' <;>
    simp [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2, Prod.ext_iff] at h' ⊢ <;> omega

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {ψ : Fin n → kˣ} {φ : kˣ}

/-- The colours of the triangles of surfaces that a colouring gives. -/
def surfaceColours (c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)))
    (t : SurfaceCell (A.dualComplex 0 K sgn)) : Fin n :=
  (c.1 (surfaceEdge t)).1

/-- The colours of the edges of lines that a colouring gives. -/
def lineColours (c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)))
    (l : LineCell (A.dualComplex 0 K sgn)) : TriangleColour k S :=
  triangleColour c (lineTriangle l)

section Diagonal

variable {M M' : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}
  {g : GraphChoices (A.dualComplex 0 K sgn)}
  (h : IsDiagonal S ψ φ (A.dualComplex 0 K sgn) g M M' fi fo)
  (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
include h hline

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The colour of a sheet is that of the slot of its edge. -/
theorem exists_slot (l : LineCell (A.dualComplex 0 K sgn)) (s : TriangleColour k S)
    (t : {t : SurfaceCell (A.dualComplex 0 K sgn) // l.cell ⊆ t.cell}) :
    ∃ j : Fin 3, surfaceEdge t.1 =
        ![(lineTriangle l).edge1, (lineTriangle l).edge2, (lineTriangle l).edge0] j ∧
      sheetColour h l s t = s.edge S j := by
  obtain ⟨T, σ, hσ, hT, h4, hsub, hl, -⟩ := exists_lineChain K sgn A l
  obtain ⟨j, hj⟩ := exists_sheetEdge hT h4 hl t.1 t.2
  have htri := lineTriangle_eq hσ hT hsub hl
  refine ⟨j, ?_, congrArg (s.edge S) (Fin.ext ?_)⟩
  · refine ordEdge_ext ((surfaceEdge_eq hσ ?_ (erase_subset _ _) hsub hj).trans ?_)
    · rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), hT]
    · subst htri
      exact erase_vertex_eq _ hT j
  · exact number_eq hT h4 hl hsub hline (g.marking l) j t hj

/-- **The colours of a colouring agree along the lines.** -/
theorem surfaceColours_eq_sheetColour
    (c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)))
    (l : LineCell (A.dualComplex 0 K sgn))
    (t : {t : SurfaceCell (A.dualComplex 0 K sgn) // l.cell ⊆ t.cell}) :
    surfaceColours c t.1 = sheetColour h l (lineColours c l) t := by
  obtain ⟨j, hj, hs⟩ := exists_slot h hline l (lineColours c l) t
  rw [hs, surfaceColours, hj]
  fin_cases j <;> rfl

variable (htet : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, σ.card = 4 ∧ s ⊆ σ)
include htet

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] h hline in
/-- Every triangle has an edge of a line over it. -/
theorem exists_line_over (t : K.OrdTriangle) :
    ∃ l : LineCell (A.dualComplex 0 K sgn), lineTriangle l = t := by
  have hc : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)).card = 3 := by
    rw [card_insert_of_notMem (by simp [t.2.1.ne, (t.2.1.trans t.2.2.1).ne]),
      card_pair t.2.2.1.ne]
  obtain ⟨σ, hσ, h4, hsub⟩ := htet _ t.2.2.2
  obtain ⟨l, hl⟩ := exists_lineCell (sgn := sgn) A hσ hc h4 hsub
  exact ⟨l, ordTriangle_ext (lineTriangle_eq hσ hc hsub hl)⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] h hline in
/-- Every edge has a triangle of a surface over it. -/
theorem exists_surface_over (e : K.OrdEdge) :
    ∃ t : SurfaceCell (A.dualComplex 0 K sgn), surfaceEdge t = e := by
  have hc : ({e.1.1, e.1.2} : Finset (Fin N)).card = 2 := card_pair e.2.1.ne
  obtain ⟨σ, hσ, h4, hsub⟩ := htet _ e.2.2
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (σ \ {e.1.1, e.1.2}).card by
    rw [card_sdiff_of_subset hsub, h4, hc]; norm_num)
  obtain ⟨t, ht⟩ := exists_surfaceCell (sgn := sgn) A hσ hc
    (T := insert x {e.1.1, e.1.2}) (by rw [card_insert_of_notMem (mem_sdiff.1 hx).2, hc]) h4
    (subset_insert _ _) (insert_subset (mem_sdiff.1 hx).1 hsub)
  exact ⟨t, ordEdge_ext (surfaceEdge_eq hσ hc (subset_insert _ _)
    (insert_subset (mem_sdiff.1 hx).1 hsub) ht)⟩

omit h hline in
/-- A colouring is determined by its colours. -/
theorem colours_injective {c c' : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n))}
    (hκ : (surfaceColours c : SurfaceCell (A.dualComplex 0 K sgn) → Fin n) = surfaceColours c')
    (hξ : (lineColours c : LineCell (A.dualComplex 0 K sgn) → TriangleColour k S) =
      lineColours c') : c = c' := by
  have h₁ : c.1 = c'.1 := funext fun e => by
    obtain ⟨t, rfl⟩ := exists_surface_over (sgn := sgn) (A := A) htet e
    exact Subtype.ext (congrFun hκ t)
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := h₁
  refine congrArg (Sigma.mk ℓ) (funext fun t => ?_)
  obtain ⟨l, rfl⟩ := exists_line_over (sgn := sgn) (A := A) htet t
  exact eq_of_heq (Sigma.ext_iff.1 (congrFun hξ l)).2

variable (hstar : ∀ e : K.OrdEdge, ∀ T T' : Finset (Fin N), T ∈ K.faces → T' ∈ K.faces →
    T.card = 3 → T'.card = 3 → {e.1.1, e.1.2} ⊆ T → {e.1.1, e.1.2} ⊆ T' →
    Relation.ReflTransGen (fun U U' : Finset (Fin N) => {e.1.1, e.1.2} ⊆ U ∧
      {e.1.1, e.1.2} ⊆ U' ∧ U.card = 3 ∧ U'.card = 3 ∧
      ∃ σ ∈ K.faces, σ.card = 4 ∧ U ⊆ σ ∧ U' ⊆ σ) T T')
include hstar

/-- **Colours that agree along the lines and across the edges inside the surfaces are those of
a colouring.** -/
theorem exists_colours_eq (κ : SurfaceCell (A.dualComplex 0 K sgn) → Fin n)
    (ξ : LineCell (A.dualComplex 0 K sgn) → TriangleColour k S)
    (hsheet : ∀ l t, κ t.1 = sheetColour h l (ξ l) t)
    (hpair : ∀ q : InteriorPair (A.dualComplex 0 K sgn), κ q.1.1 = κ q.1.2.1)
    (hξ : ∀ l l', lineTriangle l = lineTriangle l' → ξ l = ξ l') :
    ∃ c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)),
      surfaceColours c = κ ∧ lineColours c = ξ := by
  -- two triangles of a surface in one tetrahedron
  have hone : ∀ {e σ T T' : Finset (Fin N)}, σ ∈ K.faces → e.card = 2 → σ.card = 4 →
      T.card = 3 → T'.card = 3 → e ⊆ T → e ⊆ T' → T ⊆ σ → T' ⊆ σ →
      ∀ t t' : SurfaceCell (A.dualComplex 0 K sgn),
      t.cell = chainCell {e, T, σ} → t'.cell = chainCell {e, T', σ} → κ t = κ t' := by
    intro e σ T T' hσ he h4 hT hT' heT heT' hTσ hTσ' t t' ht ht'
    have hne : e ≠ σ := fun h => by rw [h] at he; omega
    have hchain : ({e, σ} : Finset (Finset (Fin N))) ∈ (barycentricSubdivision K).faces :=
      mem_subdivision hσ (insert_nonempty _ _) (by
        intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [absurd rfl hab, Or.inl (heT.trans hTσ), Or.inr (heT.trans hTσ), absurd rfl hab])
        (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
            exact ⟨⟨heT.trans hTσ, card_pos.1 (by omega)⟩, subset_rfl, card_pos.1 (by omega)⟩)
    have hlab := label_chainCell K sgn A hchain (by simp [he, h4])
    rw [dualCell_eq K hchain (mem_insert_self _ _) (by simp [heT.trans hTσ]), he] at hlab
    have hc2 : (chainCell ({e, σ} : Finset (Finset (Fin N)))).card = 2 := by
      rw [card_chainCell, card_pair hne]
    have hsub : chainCell ({e, σ} : Finset (Finset (Fin N))) ⊆ t.cell ∧
        chainCell ({e, σ} : Finset (Finset (Fin N))) ⊆ t'.cell := by
      rw [ht, ht', chainCell_subset_chainCell, chainCell_subset_chainCell]
      constructor <;> intro a ha <;> simp only [mem_insert, mem_singleton] at ha ⊢ <;> tauto
    rcases lt_trichotomy ((t.cell \ chainCell {e, σ}).sum id)
      ((t'.cell \ chainCell {e, σ}).sum id) with hlt | heq | hgt
    · exact hpair ⟨(t, t', chainCell {e, σ}), hc2, hsub.1, hsub.2, ⟨_, hlab⟩, hlt⟩
    · exact congrArg κ (SameStrata.cell_eq_of_sum_sdiff_eq hc2 hsub.1 hsub.2 heq)
    · exact (hpair ⟨(t', t, chainCell {e, σ}), hc2, hsub.2, hsub.1, ⟨_, hlab⟩, hgt⟩).symm
  -- the colour depends on the edge only
  have hedge : ∀ t t', surfaceEdge t = surfaceEdge t' → κ t = κ t' := by
    intro t t' hE
    obtain ⟨e, T, σ, hσ, he, hT, h4, heT, hTσ, ht, -⟩ := exists_surfaceChain K sgn A t
    obtain ⟨e', T', σ', hσ', he', hT', h4', heT', hTσ', ht', -⟩ := exists_surfaceChain K sgn A t'
    have h₁ := surfaceEdge_eq hσ he heT hTσ ht
    obtain rfl : e' = e := by rw [← surfaceEdge_eq hσ' he' heT' hTσ' ht', ← hE, h₁]
    -- one triangle in two tetrahedra
    have hswap : ∀ {U σ σ' : Finset (Fin N)}, σ ∈ K.faces → σ' ∈ K.faces → U.card = 3 →
        σ.card = 4 → σ'.card = 4 → e' ⊆ U → U ⊆ σ → U ⊆ σ' →
        ∀ s s' : SurfaceCell (A.dualComplex 0 K sgn), s.cell = chainCell {e', U, σ} →
          s'.cell = chainCell {e', U, σ'} → κ s = κ s' := by
      intro U σ σ' hσ hσ' hU h4 h4' heU hUσ hUσ' s s' hs hs'
      obtain ⟨l, hl⟩ := exists_lineCell (sgn := sgn) A hσ hU h4 hUσ
      obtain ⟨l', hl'⟩ := exists_lineCell (sgn := sgn) A hσ' hU h4' hUσ'
      have hT : lineTriangle l = lineTriangle l' := ordTriangle_ext
        ((lineTriangle_eq hσ hU hUσ hl).trans (lineTriangle_eq hσ' hU hUσ' hl').symm)
      have hs₁ : l.cell ⊆ s.cell := by
        rw [hl, hs, chainCell_subset_chainCell]
        exact subset_insert _ _
      have hs₂ : l'.cell ⊆ s'.cell := by
        rw [hl', hs', chainCell_subset_chainCell]
        exact subset_insert _ _
      obtain ⟨j, hj, hc⟩ := exists_slot h hline l (ξ l) ⟨s, hs₁⟩
      obtain ⟨j', hj', hc'⟩ := exists_slot h hline l' (ξ l') ⟨s', hs₂⟩
      have hjj : j = j' := by
        have he₂ : surfaceEdge s = surfaceEdge s' := ordEdge_ext
          ((surfaceEdge_eq hσ he heU hUσ hs).trans (surfaceEdge_eq hσ' he heU hUσ' hs').symm)
        rw [hj, hj', ← hT] at he₂
        exact slotEdges_injective _ he₂
      rw [hsheet l ⟨s, hs₁⟩, hsheet l' ⟨s', hs₂⟩, hc, hc', hξ l l' hT, hjj]
    have hTf := (K.isRelLowerSet_faces hσ).2 hTσ (card_pos.1 (by omega))
    have hT'f := (K.isRelLowerSet_faces hσ').2 hTσ' (card_pos.1 (by omega))
    have hpath := hstar (surfaceEdge t) T T' hTf hT'f hT hT' (h₁ ▸ heT) (h₁ ▸ heT')
    rw [h₁] at hpath
    suffices key : ∀ σ'' ∈ K.faces, σ''.card = 4 → T' ⊆ σ'' →
        ∀ s : SurfaceCell (A.dualComplex 0 K sgn), s.cell = chainCell {e', T', σ''} →
          κ t = κ s from key σ' hσ' h4' hTσ' t' ht'
    clear ht' hTσ' hT'f hT' heT'
    induction hpath with
    | refl =>
      intro σ'' hσ'' h4'' hsub s hs
      exact hswap hσ hσ'' hT h4 h4'' heT hTσ hsub t s ht hs
    | @tail U U' _ hstep ih =>
      intro σ'' hσ'' h4'' hsub s hs
      obtain ⟨heU, heU', hU, hU', ρ, hρ, h4ρ, hUρ, hU'ρ⟩ := hstep
      obtain ⟨s₁, hs₁⟩ := exists_surfaceCell (sgn := sgn) A hρ he hU h4ρ heU hUρ
      obtain ⟨s₂, hs₂⟩ := exists_surfaceCell (sgn := sgn) A hρ he hU' h4ρ heU' hU'ρ
      exact (ih ρ hρ h4ρ hUρ s₁ hs₁).trans ((hone hρ he h4ρ hU hU' heU heU' hUρ hU'ρ s₁ s₂ hs₁
        hs₂).trans (hswap hρ hσ'' hU' h4ρ h4'' heU' hU'ρ hsub s₂ s hs₂ hs))
  choose st hst using exists_surface_over (sgn := sgn) (A := A) htet
  choose lt' hlt using exists_line_over (sgn := sgn) (A := A) htet
  have hslot : ∀ (t : K.OrdTriangle) (j : Fin 3),
      κ (st (![t.edge1, t.edge2, t.edge0] j)) = (ξ (lt' t)).edge S j := by
    intro t j
    obtain ⟨T, σ, hσ, hT, h4, hsub, hl, -⟩ := exists_lineChain K sgn A (lt' t)
    have htri := lineTriangle_eq hσ hT hsub hl
    rw [hlt t] at htri
    obtain ⟨s, hs⟩ := exists_surfaceCell (sgn := sgn) A hσ
      (e := T.erase (T.orderEmbOfFin hT (![1, 2, 0] j)))
      (by rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), hT]) hT h4 (erase_subset _ _) hsub
    have hle : (lt' t).cell ⊆ s.cell := by
      rw [hl, hs, chainCell_subset_chainCell]
      exact subset_insert _ _
    have hse : surfaceEdge s = ![t.edge1, t.edge2, t.edge0] j :=
      ordEdge_ext ((surfaceEdge_eq hσ (by rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), hT])
        (erase_subset _ _) hsub hs).trans (by subst htri; exact erase_vertex_eq t hT j))
    rw [← hedge _ _ (hse.trans (hst _).symm), hsheet _ ⟨s, hle⟩]
    refine congrArg ((ξ (lt' t)).edge S) (Fin.ext ?_)
    exact number_eq hT h4 hl hsub hline (g.marking (lt' t)) j ⟨s, hle⟩ hs
  refine ⟨⟨fun e => ⟨κ (st e), mem_univ _⟩, fun t => Fin.cast ?_ (ξ (lt' t)).2⟩, ?_, ?_⟩
  · have h₀ : (ξ (lt' t)).1.1 = κ (st t.edge0) := (hslot t 2).symm
    have h₁ : (ξ (lt' t)).1.2.1 = κ (st t.edge1) := (hslot t 0).symm
    have h₂ : (ξ (lt' t)).1.2.2 = κ (st t.edge2) := (hslot t 1).symm
    have key : ∀ {a b d a' b' d' : Fin n}, a = a' → b = b' → d = d' →
        Module.finrank k ((StateSum.categoryModel k C).H (simples hS a) (simples hS b)
          (simples hS d)) =
        Module.finrank k ((StateSum.categoryModel k C).H (simples hS a') (simples hS b')
          (simples hS d')) := by
      rintro a b d a' b' d' rfl rfl rfl
      rfl
    exact key h₀ h₁ h₂
  · exact funext fun t => hedge _ _ (hst _)
  · refine funext fun l => ?_
    rw [← hξ _ _ (hlt (lineTriangle l))]
    refine Sigma.ext (Prod.ext (hslot _ 2) (Prod.ext (hslot _ 0) (hslot _ 1))) ?_
    have hcast : ∀ {m m' : ℕ} (hm : m = m') (p : Fin m), HEq (Fin.cast hm p) p := by
      rintro m m' rfl p
      rfl
    refine hcast ?_ _
    exact congrArg (fun x : Fin n × Fin n × Fin n => Module.finrank k
        ((StateSum.categoryModel k C).H (simples hS x.1) (simples hS x.2.1) (simples hS x.2.2)))
      (show (ξ (lt' (lineTriangle l))).1 = (κ (st (lineTriangle l).edge0),
          κ (st (lineTriangle l).edge1), κ (st (lineTriangle l).edge2)) from
        Prod.ext (hslot _ 2).symm (Prod.ext (hslot _ 0).symm (hslot _ 1).symm))

end Diagonal

end DefectTQFT.Comparison
