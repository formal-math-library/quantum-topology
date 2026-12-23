import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Sum
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Weights
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Vertices
import Canon.Lemmas.DefectTQFT.TrivialRT.SlotSum

/-!
# The state sum as a sum over colours

On a complex all whose surfaces and lines carry the labels of a spherical category, the sum over
the indices on flags and on ends of edges of lines becomes a sum over one colour for each
triangle of a surface and one for each edge of a line.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main definitions

* `DefectTQFT.Diagonal.IsDiagonal`: what is asked of the complex.
* `DefectTQFT.Diagonal.flagWeight`, `siteWeight`: the weights of the colours.

## Main results

* `DefectTQFT.Diagonal.stateSum_eq_sum_colours`: the state sum as this sum.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.Diagonal

open GraphChoices

variable {k : Type u} [Field k] {n : ℕ} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (S : Fin n → C) (ψ : Fin n → kˣ) (φ : kˣ)

section

variable {K : StratifiedComplex (trivialRTLabel k) 0}

/-- Two triangles at an edge inside a surface, as they are contracted. -/
abbrev InteriorPair (K : StratifiedComplex (trivialRTLabel k) 0) :=
  {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
    q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
    (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
    (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id}

instance : Finite (InteriorPair K) :=
  Finite.of_injective
    (fun q : InteriorPair K => ((q.1.1, q.1.2.1, ⟨q.1.2.2, mem_powerset.2 (q.2.2.1.trans
      (StratifiedComplex.subset_vertexFinset (StratifiedComplex.mem_faces.2
        (by rw [q.1.1.label_eq]; rfl))))⟩) :
      SurfaceCell K × SurfaceCell K × {e // e ∈ K.vertexFinset.powerset}))
    fun q q' hq => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hq
      exact Subtype.ext (Prod.ext hq.1 (Prod.ext hq.2.1 hq.2.2))

/-- An edge of an end and a triangle at it. -/
abbrev EndFlag (K : StratifiedComplex (trivialRTLabel k) 0) (f : ℕ → ℕ)
    (O : StratifiedComplex (trivialRTLabel k) 1) :=
  {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell}

/-- A point of an end and an end of an edge of a line there. -/
abbrev EndIncidence (K : StratifiedComplex (trivialRTLabel k) 0) (f : ℕ → ℕ)
    (O : StratifiedComplex (trivialRTLabel k) 1) :=
  {q : LineCell O × (Σ e : LineCell K, {v : ℕ // v ∈ e.cell}) // q.1.cell.image f = {q.2.2.1}}

/-- The colour of an end of an edge on the side of the edge. -/
def edgeKernel (e : LineCell K) (v i : ℕ) (s : TriangleColour k S) : k :=
  open Classical in if IsHead e v then lineCoord ψ φ S i s else lineVec ψ φ S i s

/-- The colour of an end of an edge on the side of its vertex. -/
def siteKernel (e : LineCell K) (v i : ℕ) (s : TriangleColour k S) : k :=
  open Classical in if IsHead e v then lineVec ψ φ S i s else lineCoord ψ φ S i s

variable (K) in
/-- What is asked of a complex for its state sum to be diagonal. -/
structure IsDiagonal (c : GraphChoices K) (M N : StratifiedComplex (trivialRTLabel k) 1)
    (fi fo : ℕ → ℕ) : Prop where
  surface_label : ∀ t : SurfaceCell K, t.label = sphericalSurface ψ φ
  line_label : ∀ e : LineCell K, e.label = sphericalLine S ψ φ
  label_in : ∀ p : LineCell M, p.label = sphericalLine S ψ φ
  label_out : ∀ p : LineCell N, p.label = sphericalLine S ψ φ
  isSymmetry : ∀ e : LineCell K, ∀ v ∈ e.cell, e.label.IsSymmetry (c.turn e v)
  card_in : ∀ s : SurfaceCell M, (s.cell.image fi).card = 2
  card_out : ∀ s : SurfaceCell N, (s.cell.image fo).card = 2
  existsUnique_owner : ∀ f : Flag K,
    ∃! o : InteriorPair K ⊕ LineCell K ⊕ EndFlag K fi M ⊕ EndFlag K fo N,
      Sum.elim (fun q => f.2.1 = q.1.2.2 ∧ (f.1 = q.1.1 ∨ f.1 = q.1.2.1))
        (Sum.elim (fun e => f.2.1 = e.cell)
          (Sum.elim (fun q => f.1 = q.1.2 ∧ f.2.1 = q.1.1.cell.image fi)
            fun q => f.1 = q.1.2 ∧ f.2.1 = q.1.1.cell.image fo)) o
  contractedOnce : c.IsContractedOnce fi fo M N
  exists_pair : ∀ z : LineVertex K M N fi fo, ∃ e₁ e₂ : LineCell K, z.1.1 ∈ e₁.cell ∧
    z.1.1 ∈ e₂.cell ∧ e₁ ≠ e₂ ∧ (∀ e : LineCell K, z.1.1 ∈ e.cell → e = e₁ ∨ e = e₂) ∧
    IsHead e₁ z.1.1 ∧ ¬ IsHead e₂ z.1.1 ∧ z.1.2 = sphericalLine S ψ φ

variable {S ψ φ} {c : GraphChoices K} {M N : StratifiedComplex (trivialRTLabel k) 1}
  {fi fo : ℕ → ℕ} (h : IsDiagonal S ψ φ K c M N fi fo)
include h

/-- The colour of the sheet of the triangle `t` at the edge `e` for the colour `s` of the edge. -/
def sheetColour (e : LineCell K) (s : TriangleColour k S)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) : Fin n :=
  s.edge S (Fin.cast (congrArg LineMultimodule.size (h.line_label e)) ((c.marking e).number t))

/-- The flag weight of colours of the triangles and edges of lines. -/
def flagWeight (cin : ObjectColouring M) (cout : ObjectColouring N)
    (κ : SurfaceCell K → Fin n) (ξ : LineCell K → TriangleColour k S) : k :=
  (∏ᶠ t : SurfaceCell K, ((ψ (κ t) ^ c.triangleExponent M N fi fo t : kˣ) : k)) *
    (∏ᶠ q : InteriorPair K, if κ q.1.1 = κ q.1.2.1 then
      ((ψ (κ q.1.1) ^ (-simplexWeight M N fi fo q.1.2.2) : kˣ) : k) else 0) *
    (∏ᶠ e : LineCell K, open Classical in
      if ∀ t, κ t.1 = sheetColour h e (ξ e) t then (1 : k) else 0) *
    ((∏ᶠ q : EndFlag K fi M,
        ((ψ (κ q.1.2) ^ (-1 : ℤ) : kˣ) : k) * flagVec n (cin.1 q.1.1) (κ q.1.2)) *
      ∏ᶠ q : EndFlag K fo N,
        ((ψ (κ q.1.2) ^ (-1 : ℤ) : kˣ) : k) * flagCoord n (cout.1 q.1.1) (κ q.1.2))

/-- The weight of colours of the edges of lines at their ends. -/
def siteWeight (fi fo : ℕ → ℕ) (W : PointVertex K → (Fin 4 → TriangleColour k S) → k)
    (E : ∀ z : PointVertex K, Fin 4 ≃ {e : LineCell K // z.1.1 ∈ e.cell})
    (cin : ObjectColouring M) (cout : ObjectColouring N)
    (ξ : LineCell K → TriangleColour k S) : k :=
  (∏ᶠ z : LineVertex K M N fi fo, open Classical in
      if ∀ e e' : LineCell K, z.1.1 ∈ e.cell → z.1.1 ∈ e'.cell → ξ e = ξ e' then (1 : k) else 0) *
    (∏ᶠ z : PointVertex K, W z fun i => ξ (E z i).1) *
    ((∏ᶠ q : EndIncidence K fi M,
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (cin.2 q.1.1) (ξ q.1.2.1)) *
      ∏ᶠ q : EndIncidence K fo N,
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (cout.2 q.1.1) (ξ q.1.2.1))

omit h in
/-- A product over the flags of a triangle. -/
theorem prod_flags [Fintype (Flag K)] (t : SurfaceCell K) (g : Flag K → k)
    [DecidablePred fun f : Flag K => f.1 = t] :
    ∏ f with f.1 = t, g f = ∏ i : Fin 3,
      g ⟨t, t.cell.erase (t.cell.orderEmbOfFin t.card_eq i), erase_subset _ _, by
        rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _)]
        have := t.card_eq
        omega⟩ := by
  classical
  refine (prod_bij (fun i _ => (⟨t, t.cell.erase (t.cell.orderEmbOfFin t.card_eq i),
      erase_subset _ _, by
        rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _)]
        have := t.card_eq
        omega⟩ : Flag K)) (fun i _ => mem_filter.2 ⟨mem_univ _, rfl⟩) ?_ ?_ fun i _ => rfl).symm
  · intro i _ j _ hij
    have h' := congrArg (fun f : Flag K => f.2.1) hij
    exact (t.cell.orderEmbOfFin t.card_eq).injective
      ((erase_inj _ (orderEmbOfFin_mem _ _ _)).1 h')
  · rintro ⟨t', e, he, hc⟩ hf
    obtain rfl : t' = t := (mem_filter.1 hf).2
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ t'.cell, x ∉ e := not_subset.1 fun hs => by
      have := card_le_card hs
      have := t'.card_eq
      omega
    obtain ⟨i, hi⟩ : ∃ i, t'.cell.orderEmbOfFin t'.card_eq i = x := by
      simpa [← Set.mem_range] using hx
    refine ⟨i, mem_univ _, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    refine (eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · exact mem_erase.2 ⟨fun e' => hxe (by rw [← hi, ← e']; exact hy), he hy⟩
    · refine (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).le.trans ?_
      change _ ≤ e.card
      have := t'.card_eq
      omega

/-- The rank of a flag is that of the functions. -/
theorem rank_flag (f : Flag K) : f.1.label.rank = (functionAlgebra k n).rank :=
  rank_eq (h.surface_label f.1)

/-- The triangles are diagonal. -/
theorem prod_triangleWeight [Fintype (SurfaceCell K)] [Fintype (Flag K)]
    [DecidableEq (SurfaceCell K)] (a : ∀ f : Flag K, Fin f.1.label.rank) :
    ∏ t, c.triangleWeight M N fi fo a t = ∑ κ : SurfaceCell K → Fin n,
      (∏ t, ((ψ (κ t) ^ c.triangleExponent M N fi fo t : kˣ) : k)) *
        ∏ f : Flag K, flagVec n (a f) (κ f.1) := by
  have key : ∀ t : SurfaceCell K, c.triangleWeight M N fi fo a t =
      ∑ j, ((ψ j ^ c.triangleExponent M N fi fo t : kˣ) : k) *
        ∏ f with f.1 = t, flagVec n (a f) j := by
    intro t
    refine (counit_eq_sum (h.surface_label t) (c.triangleExponent M N fi fo t)
      (fun l => flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq l)))
      (K.orient t.cell = 1)).trans (sum_congr rfl fun j _ => ?_)
    rw [prod_flags t fun f => flagVec n (a f) j]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [flagIndex, dif_pos ⟨erase_subset _ _, by
      rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _)]
      have := t.card_eq
      omega⟩]
  simp only [key]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_mul_distrib, ← prod_fiberwise univ (fun f : Flag K => f.1)
    fun f => flagVec n (a f) (κ f.1)]
  exact congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun f hf => by
    obtain rfl := (mem_filter.1 hf).2
    rfl)

omit h in
/-- A product over the flags at an edge of a line, by the numbering of its sheets. -/
theorem prod_sheets [Fintype (Flag K)] (e : LineCell K) (g : Flag K → k)
    [DecidablePred fun f : Flag K => f.2.1 = e.cell] :
    ∏ f with f.2.1 = e.cell, g f = ∏ i : Fin e.label.size,
      g ⟨((c.marking e).number.symm i).1, e.cell, ((c.marking e).number.symm i).2, e.card_eq⟩ := by
  classical
  refine (prod_bij (fun i _ => (⟨((c.marking e).number.symm i).1, e.cell,
      ((c.marking e).number.symm i).2, e.card_eq⟩ : Flag K))
    (fun i _ => mem_filter.2 ⟨mem_univ _, rfl⟩) ?_ ?_ fun i _ => rfl).symm
  · intro i _ j _ hij
    exact (c.marking e).number.symm.injective (Subtype.ext (congrArg Sigma.fst hij))
  · rintro ⟨t, e', he, hc⟩ hf
    obtain rfl : e' = e.cell := (mem_filter.1 hf).2
    refine ⟨(c.marking e).number ⟨t, he⟩, mem_univ _, Sigma.subtype_ext ?_ rfl⟩
    simp

omit h in
/-- An index at an end of an edge. -/
theorem endIndex_eq (x : ∀ i : Incidence K, Fin i.1.label.rank) (i : Incidence K) :
    endIndex x i.1 i.2.1 = x i :=
  dif_pos i.2.2

/-- The edges of lines are diagonal. -/
theorem prod_lineWeight [Fintype (LineCell K)] [Fintype (Flag K)] [Fintype (Incidence K)]
    [DecidableEq (LineCell K)] (a : ∀ f : Flag K, Fin f.1.label.rank)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) :
    ∏ e, c.lineWeight a x e = ∑ ξ : LineCell K → TriangleColour k S,
      (∏ i : Incidence K, edgeKernel S ψ φ i.1 i.2.1 (x i) (ξ i.1)) *
        ∏ e, ∏ i : Fin e.label.size, flagCoord n
          (a ⟨((c.marking e).number.symm i).1, e.cell, ((c.marking e).number.symm i).2,
            e.card_eq⟩)
          (sheetColour h e (ξ e) ((c.marking e).number.symm i)) := by
  classical
  have key : ∀ e : LineCell K, c.lineWeight a x e = ∑ s : TriangleColour k S,
      (∏ i ∈ univ.filter (fun i : Incidence K => i.1 = e),
        edgeKernel S ψ φ i.1 i.2.1 (x i) s) *
        ∏ i : Fin e.label.size, flagCoord n
          (a ⟨((c.marking e).number.symm i).1, e.cell, ((c.marking e).number.symm i).2,
            e.card_eq⟩)
          (sheetColour h e s ((c.marking e).number.symm i)) := by
    intro e
    rw [lineWeight_eq, sheetsProd, show (fun i => e.label.act i (c.sheetVec a e i)) =
      fun i => e.label.act i ((e.label.sheet i).surface.copairingVec
        (flagIndex a ((c.marking e).number.symm i).1 e.cell)) from rfl,
      coord_actList_eq_sum S (h.line_label e)]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    · have hfib : univ.filter (fun i : Incidence K => i.1 = e) =
          {⟨e, head e, head_mem e⟩, ⟨e, tail e, tail_mem e⟩} := by
        ext ⟨e', v, hv⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro rfl
          rcases eq_head_or_tail e' hv with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl]
        · rintro (hh | hh) <;> exact congrArg Sigma.fst hh
      rw [hfib, prod_pair fun hh => head_ne_tail e (congrArg (fun i : Incidence K => i.2.1) hh),
        edgeKernel, edgeKernel, if_pos (isHead_head e), if_neg (not_isHead_tail e)]
    · refine prod_congr rfl fun i _ => ?_
      rw [flagIndex, dif_pos ⟨((c.marking e).number.symm i).2, e.card_eq⟩]
      simp [sheetColour]
  simp only [key]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [prod_mul_distrib, ← prod_fiberwise univ (fun i : Incidence K => i.1)
    fun i => edgeKernel S ψ φ i.1 i.2.1 (x i) (ξ i.1)]
  exact congrArg (· * _) (prod_congr rfl fun e _ => prod_congr rfl fun i hi => by
    obtain rfl := (mem_filter.1 hi).2
    rfl)

/-- The contraction with an index is the identity. -/
theorem endEntry_eq (x : ∀ i : Incidence K, Fin i.1.label.rank) (i : Incidence K)
    (y : Fin i.1.label.rank) :
    c.endEntry x i.1 i.2.1 y = if x i = y then 1 else 0 := by
  have hs := h.isSymmetry i.1 i.2.1 i.2.2
  rw [endEntry, endIndex_eq]
  by_cases hd : IsHead i.1 i.2.1
  · rw [if_pos hd, DatumSphere.rotationEntry_eq (h.line_label i.1) hs]
    simp only [eq_comm]
  · rw [if_neg hd]
    exact DatumSphere.rotationEntry_eq (h.line_label i.1) (hs.mul_left _) _ _

end

section StateSum

variable {K : StratifiedComplex (trivialRTLabel k) 0} {S ψ φ} {c : GraphChoices K}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

/-- The colours that an owner of flags takes. -/
abbrev FlagJ (K : StratifiedComplex (trivialRTLabel k) 0)
    (M N : StratifiedComplex (trivialRTLabel k) 1)
    (fi fo : ℕ → ℕ) (n : ℕ) :
    InteriorPair K ⊕ LineCell K ⊕ EndFlag K fi M ⊕ EndFlag K fo N → Type
  | .inl _ => Fin n
  | .inr (.inl _) => Unit
  | .inr (.inr _) => Fin n

instance (o : InteriorPair K ⊕ LineCell K ⊕ EndFlag K fi M ⊕ EndFlag K fo N) :
    Fintype (FlagJ K M N fi fo n o) :=
  match o with
  | .inl _ => (inferInstance : Fintype (Fin n))
  | .inr (.inl _) => (inferInstance : Fintype Unit)
  | .inr (.inr _) => (inferInstance : Fintype (Fin n))

variable (h : IsDiagonal S ψ φ K c M N fi fo) (cin : ObjectColouring M) (cout : ObjectColouring N)
include h

/-- The indices on flags are summed to the flag weight. -/
theorem sum_flags [Fintype (Flag K)] [Fintype (SurfaceCell K)] [Fintype (LineCell K)]
    [Fintype (InteriorPair K)]
    [inst : Fintype (∀ f : Flag K, Fin f.1.label.rank)]
    (κ : SurfaceCell K → Fin n) (ξ : LineCell K → TriangleColour k S) :
    (∏ t, ((ψ (κ t) ^ c.triangleExponent M N fi fo t : kˣ) : k)) *
      ∑ a : ∀ f : Flag K, Fin f.1.label.rank, (∏ f : Flag K, flagVec n (a f) (κ f.1)) *
        ((∏ q : InteriorPair K, edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
          (∏ e, ∏ i : Fin e.label.size, flagCoord n
            (a ⟨((c.marking e).number.symm i).1, e.cell, ((c.marking e).number.symm i).2,
              e.card_eq⟩)
            (sheetColour h e (ξ e) ((c.marking e).number.symm i))) *
          (surfaceEndWeight a fi True cin * surfaceEndWeight a fo False cout)) =
      flagWeight h cin cout κ ξ := by
  classical
  obtain rfl := Subsingleton.elim inst Pi.instFintype
  have := Fintype.ofFinite (EndFlag K fi M)
  have := Fintype.ofFinite (EndFlag K fo N)
  let o : Flag K → InteriorPair K ⊕ LineCell K ⊕ EndFlag K fi M ⊕ EndFlag K fo N :=
    fun f => (h.existsUnique_owner f).choose
  have hspec := fun f => (h.existsUnique_owner f).choose_spec.1
  have ho : ∀ {f x}, Sum.elim (fun q => f.2.1 = q.1.2.2 ∧ (f.1 = q.1.1 ∨ f.1 = q.1.2.1))
      (Sum.elim (fun e => f.2.1 = e.cell)
        (Sum.elim (fun q => f.1 = q.1.2 ∧ f.2.1 = q.1.1.cell.image fi)
          fun q => f.1 = q.1.2 ∧ f.2.1 = q.1.1.cell.image fo)) x → o f = x :=
    fun {f x} hx => ((h.existsUnique_owner f).choose_spec.2 x hx).symm
  let w : ∀ x, FlagJ K M N fi fo n x → k := fun x => match x with
    | .inl q => fun j => ((ψ j ^ (-simplexWeight M N fi fo q.1.2.2) : kˣ) : k)
    | .inr (.inl _) => fun _ => 1
    | .inr (.inr (.inl q)) => fun j =>
        ((ψ j ^ (-1 : ℤ) : kˣ) : k) * flagVec n (cin.1 q.1.1) j
    | .inr (.inr (.inr q)) => fun j =>
        ((ψ j ^ (-1 : ℤ) : kˣ) : k) * flagCoord n (cout.1 q.1.1) j
  let cl : ∀ x, FlagJ K M N fi fo n x → Flag K → Fin n := fun x => match x with
    | .inl _ => fun j _ => j
    | .inr (.inl e) => fun _ f =>
        if hf : e.cell ⊆ f.1.cell then sheetColour h e (ξ e) ⟨f.1, hf⟩ else κ f.1
    | .inr (.inr _) => fun j _ => j
  -- the flags of each owner
  have hpair : ∀ (q : InteriorPair K) (g : Flag K → k), ∏ f with o f = Sum.inl q, g f =
      g ⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩ * g ⟨q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.1⟩ := by
    intro q g
    have hne : q.1.1 ≠ q.1.2.1 := fun e => lt_irrefl _ (e ▸ q.2.2.2.2.2)
    rw [← prod_pair (f := g) fun e => hne (congrArg Sigma.fst e)]
    refine prod_congr (Finset.ext fun f => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hf => ?_, fun hf => ho ?_⟩
    · have h' := hspec f
      rw [show (h.existsUnique_owner f).choose = Sum.inl q from hf] at h'
      obtain ⟨h2, h1 | h1⟩ := h'
      exacts [Or.inl (Sigma.subtype_ext h1 h2), Or.inr (Sigma.subtype_ext h1 h2)]
    · rcases hf with rfl | rfl
      exacts [⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩]
  have hline : ∀ e : LineCell K, univ.filter (fun f => o f = Sum.inr (Sum.inl e)) =
      univ.filter (fun f : Flag K => f.2.1 = e.cell) := by
    intro e
    refine Finset.ext fun f => ?_
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hf => ?_, fun hf => ho hf⟩
    have h' := hspec f
    rwa [show (h.existsUnique_owner f).choose = Sum.inr (Sum.inl e) from hf] at h'
  have hin : ∀ q : EndFlag K fi M, univ.filter (fun f => o f = Sum.inr (Sum.inr (Sum.inl q))) =
      {⟨q.1.2, q.1.1.cell.image fi, q.2, h.card_in q.1.1⟩} := by
    intro q
    refine Finset.ext fun f => ?_
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hf => ?_, fun hf => ho (by subst hf; exact ⟨rfl, rfl⟩)⟩
    have h' := hspec f
    rw [show (h.existsUnique_owner f).choose = Sum.inr (Sum.inr (Sum.inl q)) from hf] at h'
    exact Sigma.subtype_ext h'.1 h'.2
  have hout : ∀ q : EndFlag K fo N, univ.filter (fun f => o f = Sum.inr (Sum.inr (Sum.inr q))) =
      {⟨q.1.2, q.1.1.cell.image fo, q.2, h.card_out q.1.1⟩} := by
    intro q
    refine Finset.ext fun f => ?_
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hf => ?_, fun hf => ho (by subst hf; exact ⟨rfl, rfl⟩)⟩
    have h' := hspec f
    rw [show (h.existsUnique_owner f).choose = Sum.inr (Sum.inr (Sum.inr q)) from hf] at h'
    exact Sigma.subtype_ext h'.1 h'.2
  have hindex : ∀ (a : ∀ f : Flag K, Fin f.1.label.rank) (f : Flag K),
      flagIndex a f.1 f.2.1 = a f := fun a f => dif_pos f.2.2
  have key : ∀ a : ∀ f : Flag K, Fin f.1.label.rank,
      (∏ q : InteriorPair K, edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
        (∏ e, ∏ i : Fin e.label.size, flagCoord n
          (a ⟨((c.marking e).number.symm i).1, e.cell, ((c.marking e).number.symm i).2,
            e.card_eq⟩)
          (sheetColour h e (ξ e) ((c.marking e).number.symm i))) *
        (surfaceEndWeight a fi True cin * surfaceEndWeight a fo False cout) =
      ∑ γ : Flag K → Fin n, coefficient o w cl γ * ∏ f, flagCoord n (a f) (γ f) := by
    intro a
    refine Eq.trans ?_ (prod_sum_eq_sum_colours o w cl fun f => flagCoord n (a f))
    simp only [Fintype.prod_sum_type, surfaceEndWeight, finprod_eq_prod_of_fintype, if_true,
      if_false, mul_assoc]
    refine congrArg₂ (· * ·) (prod_congr rfl fun q _ => ?_)
      (congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_)
        (congrArg₂ (· * ·) (prod_congr rfl fun q _ => ?_) (prod_congr rfl fun q _ => ?_)))
    · rw [edgeWeight, coord_eulerPow_mul_copairingVec (h.surface_label _)]
      refine sum_congr rfl fun j _ => congrArg _ ?_
      rw [hpair q, ← hindex a ⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩,
        ← hindex a ⟨q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.1⟩]
    · rw [Fintype.sum_unique, hline e, prod_sheets (c := c) e]
      simp only [w, one_mul]
      refine prod_congr rfl fun i _ => ?_
      simp only [cl, dif_pos ((c.marking e).number.symm i).2]
    · rw [coord_eulerPow_mul_vec (h.surface_label _)]
      refine sum_congr rfl fun j _ => congrArg _ ?_
      rw [hin q, prod_singleton, ← hindex a ⟨q.1.2, q.1.1.cell.image fi, q.2, h.card_in q.1.1⟩]
    · rw [coord_eulerPow_mul_copairingVec (h.surface_label _)]
      refine sum_congr rfl fun j _ => ?_
      rw [hout q, prod_singleton, ← hindex a ⟨q.1.2, q.1.1.cell.image fo, q.2, h.card_out q.1.1⟩]
      simp only [w, cl]
      ring
  simp only [key]
  rw [sum_prod_mul_eq (fun (f : Flag K) (i : Fin f.1.label.rank) => flagVec n i)
    (fun (f : Flag K) (i : Fin f.1.label.rank) => flagCoord n i)
    (fun f => sum_flagVec_mul_flagCoord (rank_flag h f)) (fun f => κ f.1) (coefficient o w cl)]
  unfold coefficient
  simp only [flagWeight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, mul_assoc]
  refine congrArg _ (congrArg₂ (· * ·) (prod_congr rfl fun q _ => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_)
      (congrArg₂ (· * ·) (prod_congr rfl fun q _ => ?_) (prod_congr rfl fun q _ => ?_))))
  · have hiff : ∀ j, (∀ f, o f = Sum.inl q → κ f.1 = j) ↔ (κ q.1.1 = j ∧ κ q.1.2.1 = j) := by
      refine fun j => ⟨fun hj => ⟨hj ⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩ (ho ⟨rfl, Or.inl rfl⟩),
        hj ⟨q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.1⟩ (ho ⟨rfl, Or.inr rfl⟩)⟩, fun hj f hf => ?_⟩
      have h' := hspec f
      rw [show (h.existsUnique_owner f).choose = Sum.inl q from hf] at h'
      obtain ⟨-, h1 | h1⟩ := h' <;> rw [h1]
      exacts [hj.1, hj.2]
    show ∑ j : Fin n, _ = _
    simp only [cl, hiff, w]
    split_ifs with hq
    · simp [← hq, sum_ite_eq]
    · exact sum_eq_zero fun j _ => if_neg fun hj => hq (hj.1.trans hj.2.symm)
  · rw [Fintype.sum_unique]
    simp only [w]
    suffices hiff : (∀ f, o f = Sum.inr (Sum.inl e) → κ f.1 = cl (Sum.inr (Sum.inl e)) default f) ↔
        ∀ t : {t : SurfaceCell K // e.cell ⊆ t.cell}, κ t.1 = sheetColour h e (ξ e) t by
      split_ifs with h₁ h₂
      exacts [rfl, absurd (hiff.1 h₁) h₂, absurd (hiff.2 ‹_›) h₁, rfl]
    refine ⟨fun hj t => ?_, fun hj f hf => ?_⟩
    · simpa [cl, dif_pos t.2] using hj ⟨t.1, e.cell, t.2, e.card_eq⟩ (ho rfl)
    · have h' : f ∈ univ.filter (fun f : Flag K => f.2.1 = e.cell) :=
        hline e ▸ mem_filter.2 ⟨mem_univ _, hf⟩
      have hs : e.cell ⊆ f.1.cell := (mem_filter.1 h').2 ▸ f.2.2.1
      simpa [cl, dif_pos hs] using hj ⟨f.1, hs⟩
  · rw [sum_eq_single (κ q.1.2) (fun j _ hj => if_neg fun hj' =>
      hj (hj' ⟨q.1.2, q.1.1.cell.image fi, q.2, h.card_in q.1.1⟩ (ho ⟨rfl, rfl⟩)).symm) (by simp)]
    refine if_pos fun f hf => ?_
    have h' : f ∈ univ.filter (fun f => o f = Sum.inr (Sum.inr (Sum.inl q))) :=
      mem_filter.2 ⟨mem_univ _, hf⟩
    rw [hin q, mem_singleton] at h'
    rw [h']
  · rw [sum_eq_single (κ q.1.2) (fun j _ hj => if_neg fun hj' =>
      hj (hj' ⟨q.1.2, q.1.1.cell.image fo, q.2, h.card_out q.1.1⟩ (ho ⟨rfl, rfl⟩)).symm) (by simp)]
    refine if_pos fun f hf => ?_
    have h' : f ∈ univ.filter (fun f => o f = Sum.inr (Sum.inr (Sum.inr q))) :=
      mem_filter.2 ⟨mem_univ _, hf⟩
    rw [hout q, mem_singleton] at h'
    rw [h']

/-- The colours that an owner of ends of edges takes. -/
abbrev SiteJ (S : Fin n → C) (K : StratifiedComplex (trivialRTLabel k) 0)
    (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ) :
    LineVertex K M N fi fo ⊕ PointVertex K ⊕ EndIncidence K fi M ⊕ EndIncidence K fo N → Type
  | .inl _ => TriangleColour k S
  | .inr (.inl _) => Fin 4 → TriangleColour k S
  | .inr (.inr _) => TriangleColour k S

instance (o : LineVertex K M N fi fo ⊕ PointVertex K ⊕ EndIncidence K fi M ⊕ EndIncidence K fo N) :
    Fintype (SiteJ S K M N fi fo o) :=
  match o with
  | .inl _ => (inferInstance : Fintype (TriangleColour k S))
  | .inr (.inl _) => (inferInstance : Fintype (Fin 4 → TriangleColour k S))
  | .inr (.inr _) => (inferInstance : Fintype (TriangleColour k S))

/-- The contraction at a vertex inside a line in colours. -/
theorem lineVertexWeight_eq_sum (x : ∀ i : Incidence K, Fin i.1.label.rank)
    (z : LineVertex K M N fi fo) {e₁ e₂ : LineCell K} (h₁ : z.1.1 ∈ e₁.cell)
    (h₂ : z.1.1 ∈ e₂.cell) (hne : e₁ ≠ e₂)
    (hall : ∀ e : LineCell K, z.1.1 ∈ e.cell → e = e₁ ∨ e = e₂) (hh : IsHead e₁ z.1.1)
    (ht : ¬ IsHead e₂ z.1.1) (hz : z.1.2 = sphericalLine S ψ φ) :
    c.lineVertexWeight M N fi fo x z = ∑ s : TriangleColour k S,
      siteKernel S ψ φ e₁ z.1.1 (endIndex x e₁ z.1.1) s *
        siteKernel S ψ φ e₂ z.1.1 (endIndex x e₂ z.1.1) s := by
  have hl₁ : e₁.label = z.1.2 := (h.line_label e₁).trans hz.symm
  have hl₂ : e₂.label = z.1.2 := (h.line_label e₂).trans hz.symm
  have hs₁ := hl₁ ▸ h.isSymmetry e₁ z.1.1 h₁
  have hs₂ := hl₂ ▸ h.isSymmetry e₂ z.1.1 h₂
  let i₁ : Fin z.1.2.rank := ⟨endIndex x e₁ z.1.1, by
    rw [endIndex, dif_pos h₁, ← hl₁]
    exact (x _).2⟩
  let i₂ : Fin z.1.2.rank := ⟨endIndex x e₂ z.1.1, by
    rw [endIndex, dif_pos h₂, ← hl₂]
    exact (x _).2⟩
  have hsum := sum_lineVec_mul_lineCoord_index S hz i₁ i₂
  rw [lineVertexWeight_eq c x z h₁ h₂ hne hall hh ht hl₁ hl₂ hs₁ hs₂,
    DatumSphere.rotationEntry_eq hz ((hs₂.mul_left _).add hs₁) i₂ i₁]
  simp only [eq_comm (a := i₂), ← hsum]
  refine sum_congr rfl fun s _ => ?_
  rw [siteKernel, siteKernel, if_pos hh, if_neg ht]

omit h in
/-- The two kernels at one end contract to the identity. -/
theorem sum_edgeKernel_mul_siteKernel {e : LineCell K} (he : e.label = sphericalLine S ψ φ)
    (v : ℕ) (y i : Fin e.label.rank) :
    ∑ s, edgeKernel S ψ φ e v y s * siteKernel S ψ φ e v i s = if i = y then (1 : k) else 0 := by
  by_cases hv : IsHead e v
  · simp only [edgeKernel, siteKernel, if_pos hv, mul_comm (lineCoord ψ φ S y _)]
    exact sum_lineVec_mul_lineCoord_index S he i y
  · simp only [edgeKernel, siteKernel, if_neg hv]
    rw [sum_lineVec_mul_lineCoord_index S he y i]
    simp only [eq_comm]

/-- The contraction at an end in colours. -/
theorem lineEndWeight_factor {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hO : ∀ p : LineCell O, p.label = sphericalLine S ψ φ)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) (col : ObjectColouring O)
    (q : EndIncidence K f O) :
    c.endEntry x q.1.2.1 q.1.2.2.1 (col.2 q.1.1) = ∑ s : TriangleColour k S,
      edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (col.2 q.1.1) s *
        siteKernel S ψ φ q.1.2.1 q.1.2.2.1 (x q.1.2) s := by
  have hy : (col.2 q.1.1 : ℕ) < q.1.2.1.label.rank := by
    rw [h.line_label, ← hO q.1.1]
    exact (col.2 q.1.1).2
  exact (endEntry_eq h x q.1.2 ⟨_, hy⟩).trans
    (sum_edgeKernel_mul_siteKernel (h.line_label _) _ ⟨_, hy⟩ _).symm

variable (W : PointVertex K → (Fin 4 → TriangleColour k S) → k)
  (E : ∀ z : PointVertex K, Fin 4 ≃ {e : LineCell K // z.1.1 ∈ e.cell})
  (hpoint : ∀ (x : ∀ i : Incidence K, Fin i.1.label.rank) (z : PointVertex K),
    c.pointWeight x z = ∑ s, W z s *
      ∏ i, siteKernel S ψ φ (E z i).1 z.1.1 (endIndex x (E z i).1 z.1.1) (s i))
include hpoint

/-- The indices on ends of edges are summed to the site weight. -/
theorem sum_sites [Fintype (Incidence K)] [Fintype (LineVertex K M N fi fo)]
    [Fintype (PointVertex K)] [inst : Fintype (∀ i : Incidence K, Fin i.1.label.rank)]
    (ξ : LineCell K → TriangleColour k S) :
    ∑ x : ∀ i : Incidence K, Fin i.1.label.rank,
      (∏ i : Incidence K, edgeKernel S ψ φ i.1 i.2.1 (x i) (ξ i.1)) *
        ((∏ z, c.lineVertexWeight M N fi fo x z) * (∏ z, c.pointWeight x z) *
          (c.lineEndWeight x fi cin * c.lineEndWeight x fo cout)) =
      siteWeight (S := S) (ψ := ψ) (φ := φ) fi fo W E cin cout ξ := by
  classical
  obtain rfl := Subsingleton.elim inst Pi.instFintype
  have := Fintype.ofFinite (EndIncidence K fi M)
  have := Fintype.ofFinite (EndIncidence K fo N)
  let owner : ContractionSite fi fo c.pointIso M N →
      LineVertex K M N fi fo ⊕ PointVertex K ⊕ EndIncidence K fi M ⊕ EndIncidence K fo N :=
    Sum.elim (fun p => .inl p.1)
      (Sum.elim (fun p => .inr (.inl p.1)) fun q => .inr (.inr q))
  let o := owner ∘ Function.surjInv h.contractedOnce.2
  have ho : ∀ s, o (siteIncidence fi fo s) = owner s := fun s =>
    congrArg owner (h.contractedOnce.1 (Function.surjInv_eq h.contractedOnce.2 _))
  have hspec : ∀ i, ∃ s, siteIncidence fi fo (Φ := c.pointIso) s = i ∧ owner s = o i := fun i =>
    ⟨_, Function.surjInv_eq h.contractedOnce.2 i, rfl⟩
  have hline : ∀ (z : LineVertex K M N fi fo) i, o i = .inl z ↔ i.2.1 = z.1.1 := by
    intro z i
    constructor
    · intro hi
      obtain ⟨s, rfl, hs⟩ := hspec i
      rw [hi] at hs
      rcases s with p | p | q
      · exact congrArg (fun z : LineVertex K M N fi fo => z.1.1) (Sum.inl.inj hs)
      all_goals exact absurd hs (by simp [owner])
    · obtain ⟨e, v, hv⟩ := i
      rintro rfl
      exact ho (.inl ⟨z, e, hv⟩)
  have hpt : ∀ (z : PointVertex K) i, o i = .inr (.inl z) ↔ i.2.1 = z.1.1 := by
    intro z i
    constructor
    · intro hi
      obtain ⟨s, rfl, hs⟩ := hspec i
      rw [hi] at hs
      rcases s with p | p | q
      · exact absurd hs (by simp [owner])
      · exact congrArg (fun z : PointVertex K => z.1.1) (Sum.inl.inj (Sum.inr.inj hs))
      · exact absurd hs (by simp [owner])
    · obtain ⟨e, v, hv⟩ := i
      rintro rfl
      obtain ⟨p, hp, -⟩ := existsUnique_mapsTo z (c.pointIso z) e hv
      exact ho (.inr (.inl ⟨z, (e, p), hv, hp⟩))
  have hend : ∀ (q : EndIncidence K fi M ⊕ EndIncidence K fo N),
      univ.filter (fun i => o i = .inr (.inr q)) =
        {q.elim (fun q => q.1.2) fun q => q.1.2} := by
    intro q
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi
      obtain ⟨s, rfl, hs⟩ := hspec i
      rw [hi] at hs
      rcases s with p | p | q'
      · exact absurd hs (by simp [owner])
      · exact absurd hs (by simp [owner])
      · obtain rfl : q' = q := Sum.inr.inj (Sum.inr.inj hs)
        rcases q' with q' | q' <;> rfl
    · rintro rfl
      rcases q with q | q
      exacts [ho (.inr (.inr (.inl q))), ho (.inr (.inr (.inr q)))]
  let w : ∀ o, SiteJ S K M N fi fo o → k := fun o => match o with
    | .inl _ => fun _ => 1
    | .inr (.inl z) => W z
    | .inr (.inr (.inl q)) => fun s =>
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (cin.2 q.1.1) s
    | .inr (.inr (.inr q)) => fun s =>
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (cout.2 q.1.1) s
  let cl : ∀ o, SiteJ S K M N fi fo o → Incidence K → TriangleColour k S := fun o => match o with
    | .inl _ => fun s _ => s
    | .inr (.inl z) => fun s i =>
        if hz : z.1.1 ∈ i.1.cell then s ((E z).symm ⟨i.1, hz⟩) else ξ i.1
    | .inr (.inr _) => fun s _ => s
  have key : ∀ x : ∀ i : Incidence K, Fin i.1.label.rank,
      (∏ z, c.lineVertexWeight M N fi fo x z) * (∏ z, c.pointWeight x z) *
          (c.lineEndWeight x fi cin * c.lineEndWeight x fo cout) =
        ∑ γ : Incidence K → TriangleColour k S, coefficient o w cl γ *
          ∏ i, siteKernel S ψ φ i.1 i.2.1 (x i) (γ i) := by
    intro x
    refine Eq.trans ?_ (prod_sum_eq_sum_colours o w cl fun i =>
      siteKernel S ψ φ i.1 i.2.1 (x i))
    simp only [Fintype.prod_sum_type, lineEndWeight, finprod_eq_prod_of_fintype, mul_assoc]
    refine congrArg₂ (· * ·) (prod_congr rfl fun z _ => ?_)
      (congrArg₂ (· * ·) (prod_congr rfl fun z _ => ?_)
        (congrArg₂ (· * ·) (prod_congr rfl fun q _ => ?_) (prod_congr rfl fun q _ => ?_)))
    · obtain ⟨e₁, e₂, h₁, h₂, hne, hall, hh, ht, hz⟩ := h.exists_pair z
      have hfib : univ.filter (fun i => o i = .inl z) =
          {(⟨e₁, z.1.1, h₁⟩ : Incidence K), ⟨e₂, z.1.1, h₂⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hline]
        refine ⟨fun hi => ?_, ?_⟩
        · rcases hall i.1 (hi ▸ i.2.2) with he | he
          exacts [Or.inl (Sigma.subtype_ext he hi), Or.inr (Sigma.subtype_ext he hi)]
        · rintro (rfl | rfl) <;> rfl
      rw [lineVertexWeight_eq_sum h x z h₁ h₂ hne hall hh ht hz, hfib]
      refine sum_congr rfl fun s _ => ?_
      rw [prod_pair fun e => hne (congrArg Sigma.fst e), one_mul, endIndex, endIndex, dif_pos h₁,
        dif_pos h₂]
    · rw [hpoint x z]
      refine sum_congr rfl fun s _ => congrArg _ ?_
      refine prod_bij (fun i _ => (⟨(E z i).1, z.1.1, (E z i).2⟩ : Incidence K))
        (fun i _ => mem_filter.2 ⟨mem_univ _, (hpt z _).2 rfl⟩) (fun i _ j _ hij => ?_)
        (fun i hi => ?_) fun i _ => ?_
      · exact (E z).injective (Subtype.ext (congrArg Sigma.fst hij))
      · have hv := (hpt z i).1 (mem_filter.1 hi).2
        exact ⟨(E z).symm ⟨i.1, hv ▸ i.2.2⟩, mem_univ _,
          Sigma.subtype_ext (by simp) hv.symm⟩
      · simp only [cl, dif_pos (E z i).2, Subtype.coe_eta, Equiv.symm_apply_apply, endIndex]
    · rw [lineEndWeight_factor h h.label_in x cin q, hend (.inl q)]
      exact sum_congr rfl fun s _ => by rw [prod_singleton]; rfl
    · rw [lineEndWeight_factor h h.label_out x cout q, hend (.inr q)]
      exact sum_congr rfl fun s _ => by rw [prod_singleton]; rfl
  simp only [key]
  rw [sum_prod_mul_eq (fun (i : Incidence K) (y : Fin i.1.label.rank) =>
      edgeKernel S ψ φ i.1 i.2.1 y)
    (fun (i : Incidence K) (y : Fin i.1.label.rank) => siteKernel S ψ φ i.1 i.2.1 y) ?_
    (fun i => ξ i.1) (coefficient o w cl)]
  swap
  · intro i s s'
    by_cases hi : IsHead i.1 i.2.1
    · simp only [edgeKernel, siteKernel, if_pos hi, mul_comm (lineCoord ψ φ S _ _)]
      rw [sum_lineVec_mul_lineCoord S (h.line_label i.1)]
      simp only [eq_comm]
    · simp only [edgeKernel, siteKernel, if_neg hi]
      exact sum_lineVec_mul_lineCoord S (h.line_label i.1) s s'
  unfold coefficient
  simp only [siteWeight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, mul_assoc]
  refine congrArg₂ (· * ·) (prod_congr rfl fun z _ => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun z _ => ?_)
      (congrArg₂ (· * ·) (prod_congr rfl fun q _ => ?_) (prod_congr rfl fun q _ => ?_)))
  · obtain ⟨e₁, -, h₁, -⟩ := h.exists_pair z
    have hf₁ := (hline z ⟨e₁, z.1.1, h₁⟩).2 rfl
    rw [sum_eq_single (ξ e₁) (fun s _ hs => if_neg fun h' => hs (h' _ hf₁).symm) (by simp)]
    have hiff : (∀ i, o i = .inl z → ξ i.1 = ξ e₁) ↔
        ∀ e e' : LineCell K, z.1.1 ∈ e.cell → z.1.1 ∈ e'.cell → ξ e = ξ e' :=
      ⟨fun h' e e' he he' => (h' ⟨e, z.1.1, he⟩ ((hline z _).2 rfl)).trans
          (h' ⟨e', z.1.1, he'⟩ ((hline z _).2 rfl)).symm,
        fun h' i hi => h' i.1 e₁ ((hline z i).1 hi ▸ i.2.2) h₁⟩
    split_ifs with hA hB
    exacts [rfl, absurd (hiff.1 hA) hB, absurd (hiff.2 ‹_›) hA, rfl]
  · rw [sum_eq_single (fun i => ξ (E z i).1) (fun s _ hs => if_neg fun h' => hs ?_) (by simp)]
    · refine if_pos fun i hi => ?_
      simp only [cl, dif_pos ((hpt z i).1 hi ▸ i.2.2), Equiv.apply_symm_apply]
    · funext i
      have h'' := h' ⟨(E z i).1, z.1.1, (E z i).2⟩ ((hpt z _).2 rfl)
      simp only [cl, dif_pos (E z i).2, Subtype.coe_eta, Equiv.symm_apply_apply] at h''
      exact h''.symm
  · rw [sum_eq_single (ξ q.1.2.1) (fun s _ hs => if_neg fun h' =>
      hs (h' q.1.2 (ho (.inr (.inr (.inl q))))).symm) (by simp)]
    refine if_pos fun i hi => ?_
    have hi' : i ∈ univ.filter (fun i => o i = .inr (.inr (Sum.inl q))) :=
      mem_filter.2 ⟨mem_univ _, hi⟩
    rw [hend (.inl q), mem_singleton] at hi'
    rw [hi']
    rfl
  · rw [sum_eq_single (ξ q.1.2.1) (fun s _ hs => if_neg fun h' =>
      hs (h' q.1.2 (ho (.inr (.inr (.inr q))))).symm) (by simp)]
    refine if_pos fun i hi => ?_
    have hi' : i ∈ univ.filter (fun i => o i = .inr (.inr (Sum.inr q))) :=
      mem_filter.2 ⟨mem_univ _, hi⟩
    rw [hend (.inr q), mem_singleton] at hi'
    rw [hi']
    rfl

open Classical in
/-- **The state sum in colours.** -/
theorem stateSum_eq_sum_colours [Fintype (SurfaceCell K)] [Fintype (LineCell K)] :
    c.stateSum fi fo cin cout = c.regionWeight M N fi fo *
      ∑ κ : SurfaceCell K → Fin n, ∑ ξ : LineCell K → TriangleColour k S,
        flagWeight h cin cout κ ξ *
          siteWeight (S := S) (ψ := ψ) (φ := φ) fi fo W E cin cout ξ := by
  classical
  have := Fintype.ofFinite (Flag K)
  have := Fintype.ofFinite (Incidence K)
  have := Fintype.ofFinite (InteriorPair K)
  have := Fintype.ofFinite (LineVertex K M N fi fo)
  have := Fintype.ofFinite (PointVertex K)
  rw [GraphChoices.stateSum_eq_sum c fi fo cin cout]
  refine congrArg _ ?_
  simp only [← sum_flags h cin cout, ← sum_sites h cin cout W E hpoint, mul_sum, sum_mul]
  have e : ∀ a x, c.summand fi fo cin cout a x = ∑ κ : SurfaceCell K → Fin n,
      ∑ ξ : LineCell K → TriangleColour k S,
        (∏ t, ((ψ (κ t) ^ c.triangleExponent M N fi fo t : kˣ) : k)) *
          ((∏ f : Flag K, flagVec n (a f) (κ f.1)) *
            ((∏ q : InteriorPair K, edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
              (∏ e, ∏ i : Fin e.label.size, flagCoord n
                (a ⟨((c.marking e).number.symm i).1, e.cell, ((c.marking e).number.symm i).2,
                  e.card_eq⟩)
                (sheetColour h e (ξ e) ((c.marking e).number.symm i))) *
              (surfaceEndWeight a fi True cin * surfaceEndWeight a fo False cout))) *
          ((∏ i : Incidence K, edgeKernel S ψ φ i.1 i.2.1 (x i) (ξ i.1)) *
            ((∏ z, c.lineVertexWeight M N fi fo x z) * (∏ z, c.pointWeight x z) *
              (c.lineEndWeight x fi cin * c.lineEndWeight x fo cout))) := by
    intro a x
    simp only [summand, finprod_eq_prod_of_fintype, prod_triangleWeight h, prod_lineWeight h,
      sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun κ _ => sum_congr rfl fun ξ _ => by ring
  simp only [e]
  rw [sum_congr rfl fun a _ => sum_comm (γ := ∀ i : Incidence K, Fin i.1.label.rank)]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [sum_congr rfl fun a _ => sum_comm (γ := ∀ i : Incidence K, Fin i.1.label.rank)]
  rw [sum_comm]
  exact sum_congr rfl fun ξ _ => sum_comm

end StateSum

end DefectTQFT.Diagonal
