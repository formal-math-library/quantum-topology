import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.DefectTQFT.TrivialRT.DualRibbonGraph
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.AlgebraSphere
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Book
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Disc
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Membrane
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Square
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.WithoutPoints
import Canon.Lemmas.FurtherTheory.TrivialRT.Ribbonisation.Gluing
import Canon.Lemmas.FurtherTheory.TrivialRT.Ribbonisation.Subdivision

/-!
# Tests of the values of ribbonisations

* It is the value of the ribbon graph dual to the bordism under the Reshetikhin–Turaev functor of
  vector spaces, times the factor of the regions, which is one where their weights are.
* Where all weights are one, it is the contraction of the tensors of the source's ribbon graph.
* The value of a triangle is the counit of the product of the vectors around it, and two triangles
  with three incoming edges and an outgoing one are the product of three vectors.
* On a line with its sheets the vectors on the sheets act one after the other, and the framing turns
  the result.  Every symmetry of the sheets is the turn of a framing.
* The value of a sphere in the three-sphere is the counit of the fourth power of its insertion,
  times the squares of the weights beside it, and that of a knot is the dimension of its space.
* A disc that ends on a line has as value the trace of the square of its insertion on the module of
  the line, times the square of the weight around it.
* The value depends neither on the framings of the lines nor on the triangulation inside a bordism,
  and gluing is composition.
* The map of a bordism in the trivial theory is the source's composite: the injection of the space
  of one end, the value, and the projection to the space of the other.
-/

noncomputable section

namespace DefectTQFT.RibbonisationSanity

open Finset Ribbonisation FurtherTheory

variable {k : Type} [Field k]

/-- No end. -/
abbrev noEnd (k : Type) [Field k] : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1 := .empty _ 1

/-! ### The ribbon graph -/

section DualGraph

open CategoryTheory RibbonDiagramB RibbonDiagramB.VectorSpaces

variable {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y} {μ : EndFraming X.complex}
  {ν : EndFraming Y.complex}

open Classical in
/-- **The source's definition**: the Reshetikhin–Turaev functor of vector spaces takes the ribbon
graph dual to a decorated bordism to its value, up to the factor of the regions.  The spaces of the
ends are identified by their bases. -/
theorem exists_value_eq_eval_dualGraph (d : Framing W.complex W.inMap W.outMap μ ν) :
    ∃ (S : (EndColouring X.complex → k) ≃ₗ[k] (obj (dualGraph d).source : FGModuleCat k))
      (T : (EndColouring Y.complex → k) ≃ₗ[k] (obj (dualGraph d).target : FGModuleCat k)),
      (∀ a, S (Pi.single a 1) = basis _ (index (inIndex d a) (dualGraph d).ins)) ∧
      (∀ b, T (Pi.single b 1) = basis _ (index (outIndex d b) (dualGraph d).outs)) ∧
      ∀ v, T (value d v) = regionFactor W.complex (ends X.complex Y.complex W.inMap W.outMap) •
        (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram).hom.hom (S v) :=
  exists_value_eq_eval d

open Classical in
/-- Where the weights of the regions are one, the value is that of the ribbon graph itself. -/
theorem exists_value_eq_eval_of_weight_eq_one (d : Framing W.complex W.inMap W.outMap μ ν)
    (hφ : ∀ s φ, W.complex.label s = some (regionLabel φ) → φ = 1) :
    ∃ (S : (EndColouring X.complex → k) ≃ₗ[k] (obj (dualGraph d).source : FGModuleCat k))
      (T : (EndColouring Y.complex → k) ≃ₗ[k] (obj (dualGraph d).target : FGModuleCat k)),
      ∀ v, T (value d v) =
        (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram).hom.hom (S v) := by
  obtain ⟨S, T, -, -, h⟩ := exists_value_eq_eval_dualGraph d
  have h1 : regionFactor W.complex (ends X.complex Y.complex W.inMap W.outMap) = 1 :=
    finprod_eq_one_of_forall_eq_one fun s => by rw [hφ _ _ s.2, one_zpow, Units.val_one]
  exact ⟨S, T, fun v => by rw [h, h1, one_smul]⟩

end DualGraph

/-! ### Without weights -/

/-- The entries of the source's map: the contraction of the tensors at the triangles, at the edges
and along the lines. -/
def entry {K : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 0}
    {M N : StratifiedComplex (trivialRTLabels k PEmpty.{2}) 1} {f g : ℕ → ℕ} {μ : EndFraming M}
    {ν : EndFraming N} (d : Framing K f g μ ν) (a : EndColouring M) (b : EndColouring N) : k :=
  ∑ᶠ c : Colouring K f g a b,
    (∏ᶠ t : SurfaceCell K, t.label.frobenius.counit
      (let u := List.ofFn fun i : Fin 3 => t.label.vec (c.1.1 ⟨t, t.cell.erase
        (t.cell.orderEmbOfFin t.card_eq i), erase_subset _ _, (card_erase_of_mem
          (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩)
      (if K.orient t.cell = 1 then u else u.reverse).prod)) *
    (∏ᶠ q : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
      (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
      q.1.1.1.label.coord (c.1.1 q.1.2) (q.1.1.1.label.copairingVec (c.1.1 q.1.1))) *
    (∏ᶠ q : {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1},
      q.1.2.1.label.coord (b.1 q.1.1) (q.1.2.1.label.copairingVec (c.1.1 q.1.2))) *
    ∏ᶠ e : LineCell K, e.label.coord (c.1.2 e 1) (e.label.rotation (d.1 e).2 (d.2.1 e)
      ((List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec (c.1.1
        ⟨((d.1 e).1.number.symm i).1, e.cell, ((d.1 e).1.number.symm i).2, e.card_eq⟩))).prod
          (e.label.vec (c.1.2 e 0))))

/-- **The source's map.**  Where all weights are one, the value has these entries. -/
theorem value_of_weight_eq_one {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
    {μ : EndFraming X.complex} {ν : EndFraming Y.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν)
    (hφ : ∀ s φ, W.complex.label s = some (regionLabel φ) → φ = 1)
    (hψ : ∀ t : SurfaceCell W.complex, t.label.euler = 1) (z : EndColouring X.complex → k)
    (b : EndColouring Y.complex) : value d z b = ∑ᶠ a, entry d a b * z a := by
  have := finite_endColouring X.complex
  let _ := Fintype.ofFinite (EndColouring X.complex)
  refine Eq.trans ?_ (finsum_eq_sum_of_fintype _).symm
  refine sum_congr rfl fun a _ => congrArg (· * z a) ((congrArg₂ (· * ·)
    (finprod_eq_one_of_forall_eq_one fun s => ?_) (finsum_congr fun c => ?_)).trans (one_mul _))
  · rw [hφ _ _ s.2, one_zpow, Units.val_one]
  · refine congrArg (· * _) (congrArg (· * _) (congrArg (· * _) (finprod_congr fun t => ?_)))
    have h : insertion (ends X.complex Y.complex W.inMap W.outMap) t = 1 := by
      unfold insertion
      rw [hψ, one_zpow, Units.val_one, ite_self]
    exact congrArg t.label.frobenius.counit ((congrArg (fun w : Subalgebra.center k
      t.label.carrier => (w : t.label.carrier) * _) h).trans (one_mul _))

/-! ### A disc -/

/-- The triangle `012` with its faces in a surface (`c = 0`), or its boundary (`c = 1`). -/
def disc (σ : SurfaceLabel k) (c : ℕ) : StratifiedComplex (trivialRTLabels k PEmpty.{2}) c where
  label s := if s ⊆ range 3 ∧ s.Nonempty ∧ s.card + c ≤ 3 then some ⟨2, σ⟩ else none
  orient _ := 1
  __ := EulerExamples.disc σ c

/-- The edge opposite to a vertex. -/
def edge (σ : SurfaceLabel k) (i : Fin 3) : SurfaceCell (disc σ 1) :=
  .mk ((range 3).erase i) σ (if_pos (by revert i; decide)) (by revert i; decide)

variable {σ : SurfaceLabel k} {μ : EndFraming (disc σ 1)} {ν : EndFraming (noEnd k)}

theorem insertion_disc (t : SurfaceCell (disc σ 0)) :
    insertion (ends (disc σ 1) (noEnd k) id id) t =
      ((t.label.euler ^ (2 : ℤ) : (Subalgebra.center k t.label.carrier)ˣ) :
        Subalgebra.center k t.label.carrier) := by
  refine (if_pos (isMinOn_iff.2 fun t' _ => (congrArg (fun t => toColex t.cell)
    ((EulerExamples.eq_triangle σ t').trans (EulerExamples.eq_triangle σ t).symm)).ge)).trans
      (congrArg (fun n : ℤ => ((t.label.euler ^ n : (Subalgebra.center k t.label.carrier)ˣ) :
        Subalgebra.center k t.label.carrier)) ((EulerExamples.finsum_disc σ t _).trans ?_))
  have h : ∀ s ∈ (range 3).powerset.erase ∅, eulerTerm (ends (disc σ 1) (noEnd k) id id) 2 s =
      (-1) ^ (3 - s.card) * if s.card + 1 ≤ 3 then 1 else 2 := fun s hs => by
    have hs := mem_erase.1 hs
    have hf : s ∈ (disc σ 1).faces ↔ s.card + 1 ≤ 3 := by
      rw [StratifiedComplex.mem_faces]
      simp [disc, mem_powerset.1 hs.2, nonempty_iff_ne_empty.2 hs.1]
    have hn : s ∉ (noEnd k).faces := Bool.false_ne_true
    simp [eulerTerm, ends, hf, hn]
  rw [sum_congr rfl h]
  decide

/-- **The value of a disc.** -/
theorem contraction_disc (d : Framing (disc σ 0) id id μ ν) (x : Fin 3 → σ.carrier)
    (b : EndColouring (noEnd k)) :
    value.contraction d (fun a => ∏ i, σ.coord (a.1 (edge σ i)) (x i)) b =
      σ.frobenius.counit (σ.euler ^ 2 * (x 0 * x 1 * x 2)) := by
  have := finite_endColouring (disc σ 1)
  let _ : Fintype (EulerExamples.CircleColouring σ) := Fintype.ofFinite (EndColouring (disc σ 1))
  refine Eq.trans (sum_congr rfl fun a _ => congrArg (· * _) ?_) ((EulerExamples.sum_coord_disc σ
    (EulerExamples.productForm σ (σ.euler ^ 2 : σ.carrier)) x).trans
      (EulerExamples.productForm_apply σ _ x))
  have hσ (t : SurfaceCell (disc σ 0)) : t = EulerExamples.triangle σ :=
    EulerExamples.eq_triangle σ t
  have : IsEmpty (LineCell (disc σ 0)) :=
    inferInstanceAs (IsEmpty (LineCell (EulerExamples.disc σ 0)))
  have : IsEmpty (LineCell (disc σ 1)) :=
    inferInstanceAs (IsEmpty (LineCell (EulerExamples.disc σ 1)))
  have : IsEmpty (SurfaceCell (noEnd k)) := ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty (LineCell (noEnd k)) := ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty {p : Finset ℕ × kˣ // (disc σ 0).label p.1 = some (regionLabel p.2)} :=
    ⟨fun p => absurd (congrArg Sigma.fst (EulerExamples.label_disc_eq (σ := σ) (c := 0) p.2).1)
      (by simp [regionLabel])⟩
  have : IsEmpty {q : Strand (disc σ 0) × Strand (disc σ 0) // q.1.2.1 = q.2.2.1 ∧
      (∃ τ, (disc σ 0).label q.1.2.1 = some ⟨2, τ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell} :=
    ⟨fun q => q.2.2.2.ne (congrArg (fun t => toColex t.cell) ((hσ _).trans (hσ _).symm))⟩
  choose i hi using fun q : Strand (disc σ 0) => (by decide : ∀ e ∈ (range 3).powerset, e.card = 2 →
    ∃ i : Fin 3, e = (range 3).erase i) _ (mem_powerset.2 (q.2.2.1.trans
      (EulerExamples.label_disc_eq (σ := σ) (c := 0) q.1.label_eq).2.1)) q.2.2.2
  have hc (c : Colouring (disc σ 0) id id a b) (i : Fin 3) (q : Strand (disc σ 0))
      (hq : q.2.1 = (range 3).erase i) : (c.1.1 q : ℕ) = a.1 (edge σ i) :=
    c.2.1 (edge σ i) q (image_id.trans hq.symm)
  let c : Colouring (disc σ 0) id id a b := ⟨(fun q => ⟨a.1 (edge σ (i q)), (a.1 _).isLt.trans_eq
      (congrArg (fun t => t.label.rank) (hσ q.1)).symm⟩, isEmptyElim),
    fun s q h => by
      obtain rfl : s = edge σ (i q) := SurfaceCell.ext_cell (image_id.symm.trans (h.trans (hi q)))
      rfl, fun e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  have hu (c' : Colouring (disc σ 0) id id a b) : c' = c := Subtype.ext (Prod.ext
    (funext fun q => Fin.ext ((hc c' (i q) q (hi q)).trans (hc c (i q) q (hi q)).symm))
    (funext fun e => isEmptyElim e))
  refine (congrArg₂ (· * ·) (finprod_of_isEmpty _) (finsum_eq_single _ c fun c' h =>
    absurd (hu c') h)).trans ((one_mul _).trans ?_)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (finprod_eq_single _ (EulerExamples.triangle σ) fun t h => absurd (hσ t) h)
      (finprod_of_isEmpty _)) (finprod_of_isEmpty _)) (finprod_of_isEmpty _)).trans ?_
  refine ((mul_one _).trans ((mul_one _).trans (mul_one _))).trans ?_
  have ho (i : Fin 3) : (range 3).orderEmbOfFin rfl i = i :=
    (congrFun (orderEmbOfFin_unique (s := range 3) rfl (f := Fin.val)
      (fun i => mem_range.2 i.isLt) fun _ _ h => h) i).symm
  have hv : (fun i : Fin 3 => σ.vec (c.1.1 ⟨EulerExamples.triangle σ, (range 3).erase
      ((range 3).orderEmbOfFin rfl i), erase_subset _ _, (card_erase_of_mem
        (orderEmbOfFin_mem _ _ _)).trans rfl⟩)) = fun i => σ.vec (a.1 (edge σ i)) :=
    funext fun i => congrArg σ.vec (hc c i _ (congrArg (range 3).erase (ho i)))
  refine (congrArg₂ (fun (x : σ.carrier) (u : Fin 3 → σ.carrier) =>
    σ.frobenius.counit (x * (List.ofFn u).prod))
      (congrArg Subtype.val (insertion_disc (EulerExamples.triangle σ))) hv).trans ?_
  refine Eq.trans ?_ (EulerExamples.productForm_apply σ _ _).symm
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

/-! ### A square -/

/-- The simplices in the sets of `F`, in a surface (`c = 0`) or in an end of it (`c = 1`). -/
def patch (σ : SurfaceLabel k) (c : ℕ) (F : Finset (Finset ℕ)) :
    StratifiedComplex (trivialRTLabels k PEmpty.{2}) c where
  label s := if s.Nonempty ∧ s.card + c ≤ 3 ∧ ∃ t ∈ F, s ⊆ t then some ⟨2, σ⟩ else none
  orient _ := 1
  __ := EulerExamples.patch σ c F

/-- The edges `01`, `12` and `23`. -/
abbrev step (σ : SurfaceLabel k) (i : Fin 3) : SurfaceCell (patch σ 1 {{0, 1}, {1, 2}, {2, 3}}) :=
  EulerExamples.Square.step σ i

/-- The edge `03`. -/
abbrev last (σ : SurfaceLabel k) : SurfaceCell (patch σ 1 {{0, 3}}) :=
  EulerExamples.Square.last σ

theorem insertion_square (t : SurfaceCell (patch σ 0 {{0, 1, 2}, {0, 2, 3}})) :
    insertion (ends (patch σ 1 {{0, 1}, {1, 2}, {2, 3}}) (patch σ 1 {{0, 3}}) id id) t =
      if t.cell = {0, 1, 2} then ((t.label.euler ^ (2 : ℤ) :
        (Subalgebra.center k t.label.carrier)ˣ) : Subalgebra.center k t.label.carrier) else 1 := by
  obtain ⟨n, rfl⟩ := (EulerExamples.Square.triangle_bijective σ).2 t
  have hn := EulerExamples.Square.isMinOn_triangle σ n
  fin_cases n
  · refine (if_pos (hn.2 rfl)).trans (Eq.trans (congrArg (fun n : ℤ => ((σ.euler ^ n :
      (Subalgebra.center k σ.carrier)ˣ) : Subalgebra.center k σ.carrier))
        ((EulerExamples.Square.finsum_square σ _ _).trans ?_)) (if_pos rfl).symm)
    have h : ∀ s ∈ (({0, 1, 2} : Finset ℕ).powerset ∪ ({0, 2, 3} : Finset ℕ).powerset).erase ∅,
        eulerTerm (ends (patch σ 1 {{0, 1}, {1, 2}, {2, 3}}) (patch σ 1 {{0, 3}}) id id) 2 s =
          (-1) ^ (3 - s.card) * if s.card ≤ 2 ∧ s ≠ {0, 2} then 1 else 2 := fun s hs => by
      have hf (F) : s ∈ (patch σ 1 F).faces ↔ s.Nonempty ∧ s.card + 1 ≤ 3 ∧ ∃ t ∈ F, s ⊆ t := by
        rw [StratifiedComplex.mem_faces]
        simp [patch]
      have hs' := (by decide : ∀ s ∈ (({0, 1, 2} : Finset ℕ).powerset ∪
        ({0, 2, 3} : Finset ℕ).powerset).erase ∅, (s.Nonempty ∧ s.card + 1 ≤ 3 ∧ ∃ t ∈
          ({{0, 1}, {1, 2}, {2, 3}} : Finset (Finset ℕ)), s ⊆ t) ∨ (s.Nonempty ∧ s.card + 1 ≤ 3 ∧
            ∃ t ∈ ({{0, 3}} : Finset (Finset ℕ)), s ⊆ t) ↔ s.card ≤ 2 ∧ s ≠ {0, 2}) s hs
      rw [← hf, ← hf] at hs'
      simp [eulerTerm, ends, hs']
    rw [sum_congr rfl h]
    decide
  · exact (if_neg fun h => absurd (hn.1 h) (by decide)).trans
      (if_neg (by decide : ({0, 2, 3} : Finset ℕ) ≠ {0, 1, 2})).symm

/-- **The value of a square.**  Two triangles with three incoming edges and an outgoing one are the
product of three vectors. -/
theorem contraction_square {μ : EndFraming (patch σ 1 {{0, 1}, {1, 2}, {2, 3}})}
    {ν : EndFraming (patch σ 1 {{0, 3}})}
    (d : Framing (patch σ 0 {{0, 1, 2}, {0, 2, 3}}) id id μ ν) (x : Fin 3 → σ.carrier)
    (b : EndColouring (patch σ 1 {{0, 3}})) :
    value.contraction d (fun a => ∏ i, σ.coord (a.1 (step σ i)) (x i)) b =
      σ.coord (b.1 (last σ)) (σ.euler ^ 2 * (x 0 * x 1 * x 2)) := by
  have := finite_endColouring (patch σ 1 {{0, 1}, {1, 2}, {2, 3}})
  let _ : Fintype (EulerExamples.Square.PathColouring σ) :=
    Fintype.ofFinite (EndColouring (patch σ 1 {{0, 1}, {1, 2}, {2, 3}}))
  have hl (c : ℕ) (F) : IsEmpty (LineCell (patch σ c F)) :=
    inferInstanceAs (IsEmpty (LineCell (EulerExamples.patch σ c F)))
  have : IsEmpty {p : Finset ℕ × kˣ //
      (patch σ 0 {{0, 1, 2}, {0, 2, 3}}).label p.1 = some (regionLabel p.2)} :=
    ⟨fun p => absurd (congrArg Sigma.fst (EulerExamples.label_patch_eq (σ := σ) (c := 0) p.2).1)
      (by simp [regionLabel])⟩
  refine Eq.trans (sum_congr rfl fun a _ => congrArg (· * _) ?_) ((EulerExamples.Square.sum_square σ
    (C := fun a => Colouring (patch σ 0 {{0, 1, 2}, {0, 2, 3}}) id id a b) (u := fun a c => c.1.1)
      ?_ ?_ (w := fun t => insertion (ends (patch σ 1 {{0, 1}, {1, 2}, {2, 3}}) (patch σ 1 {{0, 3}})
        id id) t) (z := ![σ.euler ^ 2, 1]) ?_ (fun τ => τ.copairingVec) (fun τ => τ.copairingVec)
          b.1 x).trans ?_)
  · exact (congrArg₂ (· * ·) (finprod_of_isEmpty _) (finsum_congr fun c =>
      (congrArg _ (finprod_of_isEmpty _)).trans (mul_one _))).trans (one_mul _)
  · exact fun a c c' h => Subtype.ext (Prod.ext h (funext fun e => (hl _ _).elim e))
  · exact fun a c => ⟨fun ⟨x, h⟩ => h ▸ x.2.1, fun h => ⟨⟨(c, isEmptyElim), h,
      fun e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e⟩, rfl⟩⟩
  · intro n
    refine (congrArg Subtype.val (insertion_square (EulerExamples.Square.triangle σ n))).trans ?_
    fin_cases n
    exacts [congrArg Subtype.val (if_pos rfl), congrArg Subtype.val (if_neg
      (by decide : ({0, 2, 3} : Finset ℕ) ≠ {0, 1, 2}))]
  · rw [EulerExamples.Square.contract_copairingVec, EulerExamples.Square.contract_copairingVec]
    have h (y : σ.carrier) : y * (σ.euler : σ.carrier) ^ 2 = σ.euler ^ 2 * y :=
      Subalgebra.mem_center_iff.1 ((σ.euler : Subalgebra.center k σ.carrier) ^ 2).2 y
    refine congrArg (σ.coord _) (show x 0 * σ.euler ^ 2 * x 1 * 1 * x 2 = _ from ?_)
    rw [mul_one, h, mul_assoc, mul_assoc, mul_assoc]

/-! ### A line -/

variable (x : LineMultimodule k)

open Classical in
/-- The sheet `i` has the vertex `i + 2` away from the line. -/
def stratum (s : Finset ℕ) : Σ i, trivialRTLabels k PEmpty.{2} i :=
  if h : ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s then ⟨2, (x.sheet h.choose).surface⟩ else ⟨1, x⟩

open Classical in
/-- The edge from `0` to `1` of a line with the triangles `0`, `1`, `i + 2` in its sheets `i`
(`c = 0`), or the edges from `0` over `i + 2` to `1` as its incoming end (`c = 1`). -/
def book (c : ℕ) : StratifiedComplex (trivialRTLabels k PEmpty.{2}) c where
  label s :=
    if s.Nonempty ∧ (∃ v < x.size + 2, s ⊆ {0, 1, v}) ∧ s.card + c ≤ (stratum x s).1 + 1 then
      some (stratum x s)
    else none
  __ := EulerExamples.book x c

/-- The edge of the line. -/
abbrev line : LineCell (book x 0) := EulerExamples.Book.line x

/-- The ends `0` and `1` of the line. -/
abbrev tip (m : Fin 2) : LineCell (book x 1) := EulerExamples.Book.tip x m

/-- The triangle in a sheet. -/
abbrev page (i : Fin x.size) : SurfaceCell (book x 0) := EulerExamples.Book.page x i

/-- The edges of the triangle in a sheet, at `0` and at `1`. -/
abbrev side (i : Fin x.size) (m : Fin 2) : SurfaceCell (book x 1) := EulerExamples.Book.side x i m

variable {x} {μ : EndFraming (book x 1)} {ν : EndFraming (noEnd k)}

theorem insertion_page (i : Fin x.size) :
    (insertion (ends (book x 1) (noEnd k) id id) (page x i) : (page x i).label.carrier) =
      (page x i).label.euler := by
  have h : ∀ u ∈ ({0, 1} : Finset ℕ).powerset,
      eulerTerm (ends (book x 1) (noEnd k) id id) 2 (insert ((i : ℕ) + 2) u) =
        (-1) ^ (2 - u.card) * if u.card ≤ 1 then 1 else 2 := fun u hu => by
    have hu' := mem_powerset.1 hu
    have hc : (insert ((i : ℕ) + 2) u).card = u.card + 1 :=
      card_insert_of_notMem fun h => by simpa using hu' h
    have hf : insert ((i : ℕ) + 2) u ∈ (book x 1).faces ↔ u.card ≤ 1 := by
      rw [StratifiedComplex.mem_faces]
      refine ⟨fun h => ?_, fun h =>
        Option.isSome_of_eq_some (EulerExamples.bookLabel_of_mem (i := i)
        (mem_insert_self _ _) (insert_subset (by simp) (hu'.trans (by simp))) (by omega))⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
      have h₁ := (book x 1).card_le hz
      have h₂ : (z.1 : ℕ) ≤ 2 := by
        rcases EulerExamples.eq_of_bookLabel hz with ⟨-, -, rfl⟩ | ⟨i, -, -, rfl⟩
        exacts [one_le_two, le_rfl]
      omega
    have hn : insert ((i : ℕ) + 2) u ∉ (noEnd k).faces := Bool.false_ne_true
    simp [eulerTerm, ends, hf, hn, hc]
  have hsum : ∑ u ∈ ({0, 1} : Finset ℕ).powerset,
      eulerTerm (ends (book x 1) (noEnd k) id id) 2 (insert ((i : ℕ) + 2) u) = 1 := by
    rw [sum_congr rfl h]
    decide
  have hmin : IsMinOn (fun t' : SurfaceCell (book x 0) => toColex t'.cell)
      {t' | SurfaceJoined (book x 0) ∅ (page x i) t'} (page x i) := isMinOn_iff.2 fun t' ht =>
    (congrArg (fun t : SurfaceCell (book x 0) => toColex t.cell)
      (EulerExamples.Book.eq_of_joined x ht)).le
  refine (congrArg Subtype.val (if_pos hmin)).trans ?_
  exact congrArg (fun z : (Subalgebra.center k (x.sheet i).surface.carrier)ˣ =>
    ((z : Subalgebra.center k (x.sheet i).surface.carrier) : (x.sheet i).surface.carrier))
    ((congrArg ((x.sheet i).surface.euler ^ ·)
      ((EulerExamples.Book.finsum_surface x i _).trans hsum)).trans (zpow_one _))

theorem vertex_line (m : Fin 2) : vertex (line x) m = m :=
  (congrArg (({0, 1} : Finset ℕ).orderEmbOfFin rfl)
    (if_pos (EulerExamples.Book.orient_line x))).trans
    (congrFun (orderEmbOfFin_unique (s := {0, 1}) rfl (f := fun m : Fin 2 => (m : ℕ)) (by decide)
      fun _ _ h => h) m).symm

/-- The vectors `y` on the edges of the triangles, `v` at the tail of the line and `φ` at its head,
as a function of the basis indices. -/
abbrev bookVec (y : ∀ i : Fin x.size, Fin 2 → (x.sheet i).surface.carrier) (v : x.carrier)
    (φ : Module.Dual k x.carrier) (a : EndColouring (book x 1)) : k :=
  (∏ i, ∏ m, (x.sheet i).surface.coord (a.1 (side x i m)) (y i m)) *
    x.coord (a.2 (tip x 0)) v * φ (x.vec (a.2 (tip x 1)))

/-- The vectors on the sheets act one after the other. -/
abbrev bookAct (y : ∀ i : Fin x.size, Fin 2 → (x.sheet i).surface.carrier) :
    Module.End k x.carrier :=
  (List.ofFn fun i => x.act i (x.sheet i).surface.euler * x.act i (y i 1) * x.act i (y i 0)).prod

/-- **The value of a line with its sheets.**  The vectors on the sheets act one after the other from
the tail of the line to its head, and then the framing turns the result. -/
theorem contraction_book (d : Framing (book x 0) id id μ ν)
    (hd : ∀ i h, (d.1 (line x)).1.number ⟨page x i, h⟩ = i)
    (y : ∀ i : Fin x.size, Fin 2 → (x.sheet i).surface.carrier) (v : x.carrier)
    (φ : Module.Dual k x.carrier) (b : EndColouring (noEnd k)) :
    value.contraction d (bookVec y v φ) b =
      φ (x.rotation (d.1 (line x)).2 (d.2.1 (line x)) (bookAct y v)) := by
  have := finite_endColouring (book x 1)
  let _ : Fintype (EulerExamples.Book.Colouring x) := Fintype.ofFinite (EndColouring (book x 1))
  let R : Module.End k x.carrier := (x.rotation (d.1 (line x)).2 (d.2.1 (line x))).toLinearMap
  simp only [bookAct, ← EulerExamples.Book.act_along]
  refine Eq.trans (sum_congr rfl fun a _ => congrArg (· * _) ?_)
    (EulerExamples.Book.sum_end x R y v φ)
  refine Eq.trans ?_ (EulerExamples.Book.sum_strands x (fun i => EulerExamples.Book.along x i
    ((x.sheet i).surface.vec (a.1 (side x i 1))) ((x.sheet i).surface.vec (a.1 (side x i 0))))
      (x.coord (a.2 (tip x 1)) ∘ₗ R ∘ₗ LinearMap.applyₗ (x.vec (a.2 (tip x 0)))))
  have : IsEmpty (SurfaceCell (noEnd k)) := ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty (LineCell (noEnd k)) := ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty {p : Finset ℕ × kˣ // (book x 0).label p.1 = some (regionLabel p.2)} :=
    ⟨fun p => by
    rcases EulerExamples.eq_of_bookLabel p.2 with ⟨-, -, h⟩ | ⟨i, -, -, h⟩ <;>
      exact absurd (congrArg Sigma.fst h) (by simp [regionLabel])⟩
  have : IsEmpty {q : Strand (book x 0) × Strand (book x 0) // q.1.2.1 = q.2.2.1 ∧
      (∃ τ, (book x 0).label q.1.2.1 = some ⟨2, τ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell} :=
    ⟨fun ⟨q, h, ⟨τ, hτ⟩, hq⟩ => hq.ne (congrArg (fun t : SurfaceCell (book x 0) => toColex t.cell)
      (EulerExamples.Book.eq_of_joined x (s := ∅) (.single ⟨q.1.2.1, τ, empty_subset _, q.1.2.2.1,
        h ▸ q.2.2.2.1, q.1.2.2.2, hτ⟩)))⟩
  let l : LineCell (book x 0) := line x
  have hl (e : LineCell (book x 0)) : e = l := EulerExamples.Book.eq_line x e
  have hv (m : Fin 2) : vertex l m = m := vertex_line m
  have hv' (m : Fin 2) : {vertex l m} = (tip x m).cell :=
    congrArg (fun n : ℕ => ({n} : Finset ℕ)) (hv m)
  choose j hj hj' using fun q : Strand (book x 0) =>
    EulerExamples.Book.exists_eq_side x q.2.2.1 q.2.2.2
  let strand (i : Fin x.size) : Strand (book x 0) :=
    ⟨page x i, {0, 1}, show ({0, 1} : Finset ℕ) ⊆ {0, 1, (i : ℕ) + 2} from by
      simp [insert_subset_iff],
      rfl⟩
  have hext (q q' : Strand (book x 0)) (h : q.1 = q'.1) (h' : q.2.1 = q'.2.1) : q = q' := by
    obtain ⟨t, e, he⟩ := q
    obtain ⟨t', e', he'⟩ := q'
    obtain rfl : t = t' := h
    obtain rfl : e = e' := h'
    rfl
  have hapex (i i' : Fin x.size) (m : Fin 2) (e : Finset ℕ) (h : (side x i m).cell = e)
      (h' : e ⊆ (page x i').cell) : i = i' := by
    have h₁ : (i : ℕ) + 2 ∈ e := h ▸ mem_insert_of_mem (mem_singleton_self _)
    exact Fin.ext (Nat.add_right_cancel (EulerExamples.eq_of_subset (subset_rfl :
      ({0, 1, (i' : ℕ) + 2} : Finset ℕ) ⊆ _) (h' h₁)))
  have hr (c : Colouring (book x 0) id id a b) (i m) (q : Strand (book x 0))
      (h : q.2.1 = (side x i m).cell) : (c.1.1 q : ℕ) = a.1 (side x i m) :=
    c.2.1 (side x i m) q (image_id.trans h.symm)
  have hp (c : Colouring (book x 0) id id a b) (e m) : (c.1.2 e m : ℕ) = a.2 (tip x m) := by
    obtain rfl := hl e
    exact c.2.2.1 l m (tip x m) (image_id.trans (hv' m).symm)
  have hbij : Function.Bijective fun (c : Colouring (book x 0) id id a b) (i : Fin x.size) =>
      (c.1.1 (strand i) : Fin (x.sheet i).surface.rank) := by
    refine ⟨fun c c' h => Subtype.ext (Prod.ext (funext fun q => Fin.ext ?_) (funext₂ fun e m =>
      Fin.ext ((hp c e m).trans (hp c' e m).symm))), fun r => ?_⟩
    · rcases hj' q with h' | ⟨m, hm⟩
      · rw [hext q (strand (j q)) (hj q).symm h']
        exact congrArg Fin.val (congrFun h (j q))
      · exact (hr c _ m q hm).trans (hr c' _ m q hm).symm
    · classical
      have hrank (q : Strand (book x 0)) : (x.sheet (j q)).surface.rank = q.1.label.rank :=
        congrArg (fun t : SurfaceCell (book x 0) => t.label.rank) (hj q)
      refine ⟨⟨(fun q => if h : ∃ m, q.2.1 = (side x (j q) m).cell then
          ⟨a.1 (side x (j q) h.choose), (a.1 (side x (j q) h.choose)).isLt.trans_eq (hrank q)⟩
        else ⟨r (j q), (r (j q)).isLt.trans_eq (hrank q)⟩, fun e m => ⟨a.2 (tip x m),
          (a.2 (tip x m)).isLt.trans_eq (congrArg (fun e : LineCell (book x 0) => e.label.rank)
            (hl e)).symm⟩), fun s q h => ?_, fun e m p h => ?_, fun _ _ p => isEmptyElim p,
              fun e e' m m' h => ?_⟩, funext fun i => Fin.ext ?_⟩
      · obtain ⟨⟨i, m⟩, rfl⟩ := (EulerExamples.Book.side_bijective x).2 s
        have h : (side x i m).cell = q.2.1 := image_id.symm.trans h
        have hi : i = j q := hapex i (j q) m _ h
          (q.2.2.1.trans_eq (congrArg SurfaceCell.cell (hj q)).symm)
        have h₀ : ∃ m, q.2.1 = (side x (j q) m).cell := ⟨m, hi ▸ h.symm⟩
        exact (congrArg Fin.val (dif_pos h₀)).trans (congrArg (fun s => (a.1 s : ℕ))
          (SurfaceCell.ext_cell (h₀.choose_spec.symm.trans h.symm)))
      · obtain rfl := hl e
        obtain rfl : p = tip x m := LineCell.ext_cell (image_id.symm.trans (h.trans (hv' m)))
        rfl
      · obtain rfl := hl e
        obtain rfl := hl e'
        obtain rfl : m = m' := Fin.ext ((hv m).symm.trans (h.trans (hv m')))
        rfl
      · refine (congrArg Fin.val (dif_neg fun ⟨m, h⟩ => ?_)).trans (congrArg (fun i => (r i : ℕ))
          ((EulerExamples.Book.page_bijective x).1 (hj (strand i))))
        have h : (j (strand i) : ℕ) + 2 ∈ ({0, 1} : Finset ℕ) :=
          h.ge (mem_insert_of_mem (mem_singleton_self _))
        simp at h
  refine (congrArg₂ (· * ·) (finprod_of_isEmpty _) (finsum_eq_of_bijective _ hbij fun c =>
    ?_)).trans
    ((one_mul _).trans (finsum_eq_sum_of_fintype _))
  refine congrArg₂ (· * ·) (((congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (finprod_of_isEmpty _))
    (finprod_of_isEmpty _)).trans ((mul_one _).trans (mul_one _))).trans
      ((finprod_eq_of_bijective _ (EulerExamples.Book.page_bijective x) fun i => ?_).symm.trans
        (finprod_eq_prod_of_fintype _))) ((finprod_eq_single _ l fun e h =>
          absurd (hl e) h).trans ?_)
  · let A := (x.sheet i).surface
    have ho (n : Fin 3) : (page x i).cell.orderEmbOfFin (page x i).card_eq n =
      ![0, 1, (i : ℕ) + 2] n :=
      (congrFun (orderEmbOfFin_unique (s := {0, 1, (i : ℕ) + 2}) (page x i).card_eq
        (f := ![0, 1, (i : ℕ) + 2]) (fun n => by fin_cases n <;> simp)
        (Fin.strictMono_iff_lt_succ.2 fun n => by fin_cases n <;> simp)) n).symm
    have he (n : Fin 3) : ({0, 1, (i : ℕ) + 2} : Finset ℕ).erase (![0, 1, (i : ℕ) + 2] n) =
        ![{1, (i : ℕ) + 2}, {0, (i : ℕ) + 2}, {0, 1}] n := by
      fin_cases n <;> ext v <;> simp <;> omega
    have hu : (fun n : Fin 3 => A.vec (c.1.1 ⟨page x i, (page x i).cell.erase
        ((page x i).cell.orderEmbOfFin (page x i).card_eq n), erase_subset _ _, (card_erase_of_mem
          (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) (page x i).card_eq)⟩)) =
        ![A.vec (a.1 (side x i 1)), A.vec (a.1 (side x i 0)), A.vec (c.1.1 (strand i))] :=
      funext fun n => match n with
        | 0 => congrArg A.vec (hr c i 1 _ ((congrArg _ (ho 0)).trans (he 0)))
        | 1 => congrArg A.vec (hr c i 0 _ ((congrArg _ (ho 1)).trans (he 1)))
        | 2 => congrArg (fun q => A.vec (c.1.1 ⟨page x i, q⟩))
          (Subtype.ext ((congrArg _ (ho 2)).trans (he 2)))
    refine ((congrArg₂ (fun (z : A.carrier) (u : Fin 3 → A.carrier) => A.frobenius.counit (z *
      (if (book x 0).orient (page x i).cell = 1 then List.ofFn u else (List.ofFn u).reverse).prod))
        (insertion_page i) hu).trans ?_).symm
    exact (congrArg (fun ε : ℤˣ =>
      A.frobenius.counit (A.euler * (if ε = 1 then List.ofFn _
      else (List.ofFn _).reverse).prod)) (EulerExamples.Book.orient_page x i)).trans
        (EulerExamples.Book.counit_along x i _ _ _)
  · have key (E E' : Module.End k x.carrier) (m m' n n' : ℕ) (hE : E = E') (hm : m = m')
        (hn : n = n') :
        x.coord m (R (E (x.vec n))) = x.coord m' (R (E' (x.vec n'))) := by
      rw [hE, hm, hn]
    refine key _ _ _ _ _ _ (congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)) (hp c l 1)
      (hp c l 0)
    refine congrArg (fun q : Strand (book x 0) =>
      x.act i ((x.sheet i).surface.copairingVec (c.1.1 q)))
      (hext _ (strand i) ?_ rfl)
    exact congrArg Subtype.val ((Equiv.symm_apply_eq _).2 (hd i (strand i).2.2.1).symm)

/-- Every symmetry of the sheets is the turn of a framing. -/
theorem exists_framing_book {r : ℕ} (hr : x.IsSymmetry r) :
    ∃ (μ : EndFraming (book x 1)) (ν : EndFraming (noEnd k)) (d : Framing (book x 0) id id μ ν),
      (∀ i h, (d.1 (line x)).1.number ⟨page x i, h⟩ = i) ∧ (d.1 (line x)).2 = r := by
  have : IsEmpty (LineCell (noEnd k)) := ⟨fun t => nomatch t.label_eq⟩
  have hm (m : Fin 2) : x.IsSymmetry (m * r) := by
    fin_cases m
    · exact fun i => by simp
    · simpa using hr
  have hl (e : LineCell (book x 0)) : ∃ n : Marking e, ∀ i h, (n.number ⟨page x i, h⟩ : ℕ) = i := by
    obtain rfl := EulerExamples.Book.eq_line x e
    obtain ⟨n, hn⟩ := EulerExamples.Book.exists_marking_line x
    exact ⟨n, fun i h => congrArg Fin.val (hn i h)⟩
  have hp (p : LineCell (book x 1)) : ∃ n : Marking p, ∀ (m : Fin 2) i h, p.cell = {(m : ℕ)} →
      (n.number ⟨side x i m, h⟩ : ℕ) = (finRotate x.size ^ (m * r : ℕ)) i := by
    obtain ⟨m, rfl⟩ := (EulerExamples.Book.tip_bijective x).2 p
    obtain ⟨n, hn⟩ := EulerExamples.Book.exists_marking_tip x m _ (hm m)
    refine ⟨n, fun m' i h h' => ?_⟩
    obtain rfl : m = m' := Fin.ext (singleton_injective (show {(m : ℕ)} = {(m' : ℕ)} from h'))
    exact congrArg Fin.val (hn i h)
  choose n hn using hl
  choose μ hμ using hp
  refine ⟨μ, isEmptyElim, ⟨fun e => (n e, r), fun e => ?_, fun e _ s _ _ _ _ h => absurd ?_ h,
    fun e s t t' p t₀ hv ht h₀ => ?_, fun _ _ _ _ p => isEmptyElim p, fun _ x => PEmpty.elim x⟩,
      fun i h => Fin.ext (hn _ i h), rfl⟩
  · obtain rfl := EulerExamples.Book.eq_line x e
    exact hr
  · obtain rfl := EulerExamples.Book.eq_line x e
    exact .inl ⟨_, StratifiedComplex.mem_faces.2 (Option.isSome_of_eq_some (tip x s).label_eq),
      image_id.trans (congrArg (fun n : ℕ => ({n} : Finset ℕ))
      (vertex_line s).symm)⟩
  · obtain rfl := EulerExamples.Book.eq_line x e
    have hp : p.cell = {(s : ℕ)} := image_id.symm.trans (hv.trans
      (congrArg (fun n : ℕ => ({n} : Finset ℕ)) (vertex_line s)))
    obtain rfl := EulerExamples.Book.eq_of_joined x ht
    obtain ⟨t, h⟩ := t
    obtain ⟨t₀, h'⟩ := t₀
    obtain ⟨i, rfl⟩ := (EulerExamples.Book.page_bijective x).2 t
    obtain ⟨⟨j, m⟩, rfl⟩ := (EulerExamples.Book.side_bijective x).2 t₀
    have hj : j = i := Fin.ext (Nat.add_right_cancel (EulerExamples.eq_of_subset (subset_rfl :
      ({0, 1, (i : ℕ) + 2} : Finset ℕ) ⊆ _) (h₀ (mem_image_of_mem id
        (mem_insert_of_mem (mem_singleton_self _))))))
    have hm : s = m := by
      have h : (s : ℕ) ∈ ({(m : ℕ), (j : ℕ) + 2} : Finset ℕ) := h' (hp ▸ mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h
      exact Fin.ext (by omega)
    subst hj hm
    refine Eq.trans ?_ (hμ p s j h' hp).symm
    exact congrArg (fun i : Fin x.size => ((finRotate x.size ^ (s * r : ℕ)) i : ℕ))
      (Fin.ext (hn _ j h))

/-- **Framings.**  Every symmetry of the sheets is the turn of a framing of the line with its
sheets, which has this value. -/
theorem exists_contraction_book {r : ℕ} (hr : x.IsSymmetry r) :
    ∃ (μ : EndFraming (book x 1)) (ν : EndFraming (noEnd k)) (d : Framing (book x 0) id id μ ν),
      ∀ (y : ∀ i : Fin x.size, Fin 2 → (x.sheet i).surface.carrier) (v : x.carrier)
        (φ : Module.Dual k x.carrier) (b : EndColouring (noEnd k)),
        value.contraction d (bookVec y v φ) b = φ (x.rotation r hr (bookAct y v)) := by
  obtain ⟨μ, ν, d, hd, rfl⟩ := exists_framing_book hr
  exact ⟨μ, ν, d, contraction_book d hd⟩

/-! ### Closed bordisms -/

/-- **The value of a sphere.**  It has the label `σ`, is the boundary of the tetrahedron `0123` and
lies in the double cone on it with the apices `4` and `5`, a three-sphere. -/
theorem exists_value_sphere (σ : SurfaceLabel k) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty (eulerRTData k)),
      (∀ s, W.complex.label s = if s.Nonempty ∧ s ⊆ range 6 ∧ ¬ range 4 ⊆ s ∧ ¬ {4, 5} ⊆ s then
        some (if 4 ∈ s then regionLabel σ.source else if 5 ∈ s then regionLabel σ.target
          else ⟨2, σ⟩) else none) ∧
      ∀ (μ ν : EndFraming (noEnd k)) (d : Framing W.complex W.inMap W.outMap μ ν) f b, value d f b =
        σ.source ^ 2 * σ.target ^ 2 * σ.frobenius.counit (σ.euler ^ 4) * f b :=
  ⟨EulerExamples.globeBordism σ, EulerExamples.label_globe σ, fun _ _ d f b =>
    (EulerExamples.value_globe d f b b).trans (by push_cast; rfl)⟩

/-- **The value of a knot.**  A line `l` without sheets runs around the triangle `012` in the
three-sphere, the boundary of the simplex `01234`. -/
theorem exists_value_knot {l : LineMultimodule k} (hl : l.size = 0) (hb : l.bulk = 1) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty (eulerRTData k)),
      (∀ s, W.complex.label s = if s.Nonempty ∧ s ⊆ range 5 ∧ s.card ≤ 4 then
        some (if s ⊆ range 3 ∧ s.card ≤ 2 then ⟨1, l⟩ else regionLabel 1) else none) ∧
      ∀ (μ ν : EndFraming (noEnd k)) (d : Framing W.complex W.inMap W.outMap μ ν) f b,
        value d f b = Module.finrank k l.carrier * f b :=
  ⟨EulerExamples.knotBordism hl, fun s => (EulerExamples.label_knot hb s).trans
    (if_congr and_left_comm rfl rfl), fun _ _ d f b => EulerExamples.value_knot hl hb d f b b⟩

/-- **The value of a disc that ends on a line.**  The surface is the triangle `012` in the
three-sphere, the boundary of the simplex `01234`, and its edges are a line `l` that carries a
module over its algebra. -/
theorem exists_value_disc {l : LineMultimodule k} (hl : l.size = 1) (i : Fin l.size)
    (hi : (l.sheet i).sign = 1) :
    ∃ W : DefectBordism (DefectObj.empty (eulerRTData k)) (DefectObj.empty (eulerRTData k)),
      (∀ s, W.complex.label s = if s ⊆ range 5 ∧ s.Nonempty ∧ s.card ≤ 4 then
        some (if s = range 3 then ⟨2, (l.sheet i).surface⟩ else if s ⊆ range 3 then ⟨1, l⟩
          else regionLabel l.bulk) else none) ∧
      ∀ μ ν : EndFraming (noEnd k), Nonempty (Framing W.complex W.inMap W.outMap μ ν) ∧
        ∀ (d : Framing W.complex W.inMap W.outMap μ ν) f b, value d f b =
          l.bulk ^ 2 * LinearMap.trace k _ (l.act i ((l.sheet i).surface.euler ^ 2 :
            (l.sheet i).surface.carrier)) * f b := by
  obtain ⟨W, hW, h⟩ := EulerExamples.exists_membrane hl i hi
  exact ⟨W, hW, fun μ ν => ⟨EulerRT.nonempty_eulerFraming W μ ν, fun d f b => h d f b b⟩⟩

/-! ### Independence and gluing -/

section Gluing

variable {X Y T : DefectObj (eulerRTData k)} {W : DefectBordism X Y} {μ : EndFraming X.complex}
  {ν : EndFraming Y.complex} {π : EndFraming T.complex}

/-- The value does not depend on the framings of the lines inside a bordism. -/
theorem value_framing (d d' : Framing W.complex W.inMap W.outMap μ ν) : value d = value d' :=
  value_eq_value d d'

/-- **Independence of the triangulation.**  The value does not change when an edge inside a bordism
is divided by a new vertex. -/
theorem value_subdivision {V : DefectBordism X Y} {p q w : ℕ} (hpq : p ≠ q)
    (hw : w ∉ W.complex.vertices) (he : {p, q} ∈ W.complex.faces)
    (hends : {p, q} ∉ ends X.complex Y.complex W.inMap W.outMap)
    (hc : V.complex = W.complex.starEdge p q w) (hi : V.inMap = W.inMap) (ho : V.outMap = W.outMap)
    (d : Framing W.complex W.inMap W.outMap μ ν) (d' : Framing V.complex V.inMap V.outMap μ ν) :
    value d' = value d :=
  value_starEdge hpq hw he hends hc hi ho d d'

/-- **Gluing.**  The value of two bordisms glued along their common end is the composite of their
values. -/
theorem value_glue {V : DefectBordism Y T} {U : DefectBordism X T}
    (hmid : ∀ v ∈ Y.complex.vertices, W.outMap v = V.inMap v)
    (hcap : ∀ s ∈ W.complex.faces, s ∈ V.complex.faces → ∃ t ∈ Y.complex.faces,
      t.image W.outMap = s) (hc : U.complex = W.complex.union V.complex)
    (hi : ∀ v ∈ X.complex.vertices, U.inMap v = W.inMap v)
    (ho : ∀ v ∈ T.complex.vertices, U.outMap v = V.outMap v)
    (d : Framing W.complex W.inMap W.outMap μ ν) (d' : Framing V.complex V.inMap V.outMap ν π)
    (dU : Framing U.complex U.inMap U.outMap μ π) : value dU = value d' ∘ₗ value d :=
  value_union hmid hcap hc hi ho d d' dU

end Gluing

/-! ### The map of a bordism -/

open CategoryTheory in
/-- **The source's composite.**  The functions on the basis indices of a surface contain its space,
by `i`, and project to it, by `p`: one composite is the identity, the other the value of a cylinder.
The map of a bordism is the injection, then the value, then the projection. -/
theorem exists_map_eq_comp {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{0} k} [Z.Braided]
    (hZ : IsTrivialRTTheory Z) :
    ∃ (i : ∀ (X : DefectObj (eulerRTData k)) (_ : EndFraming X.complex),
        Z.obj ((addPoints k).obj X) →ₗ[k] (EndColouring X.complex → k))
      (p : ∀ (X : DefectObj (eulerRTData k)) (_ : EndFraming X.complex),
        (EndColouring X.complex → k) →ₗ[k] Z.obj ((addPoints k).obj X)),
      (∀ X μ, p X μ ∘ₗ i X μ = LinearMap.id ∧ ∃ (C : DefectBordism X X)
        (d : Framing C.complex C.inMap C.outMap μ μ), C.toHom = 𝟙 X ∧ i X μ ∘ₗ p X μ = value d) ∧
      ∀ {X Y μ ν} (W : DefectBordism X Y) (d : Framing W.complex W.inMap W.outMap μ ν),
        (Z.map ((addPoints k).bordism W).toHom).hom = p Y ν ∘ₗ value d ∘ₗ i X μ := by
  obtain ⟨ι, ⟨hι, hrange, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  have h (X : DefectObj (eulerRTData k)) (μ : EndFraming X.complex) :
      ∃ (C : DefectBordism X X) (d : Framing C.complex C.inMap C.outMap μ μ)
        (p : (EndColouring X.complex → k) →ₗ[k] Z.obj ((addPoints k).obj X)),
        C.toHom = 𝟙 X ∧ ι X μ ∘ₗ p = value d := by
    obtain ⟨d⟩ := EulerRT.nonempty_eulerFraming (DefectBordism.cylinder X) μ μ
    have hC := DefectBordism.toHom_cylinder X
    refine ⟨DefectBordism.cylinder X, d, (LinearEquiv.ofInjective _ (hι X μ)).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict _ (value d) fun g => (hrange X μ _ d hC).ge ⟨g, rfl⟩, hC, ?_⟩
    exact LinearMap.ext fun _ =>
      congrArg Subtype.val ((LinearEquiv.ofInjective _ (hι _ _)).apply_symm_apply _)
  choose C d p hC hp using h
  let F := (addPoints k).functor ⋙ Z
  have hid (X μ) : p X μ ∘ₗ ι X μ = LinearMap.id := LinearMap.ext fun z => hι X μ <|
    (LinearMap.congr_fun (hp X μ) (ι X μ z)).trans ((hmap X X μ μ _ (d X μ) z).symm.trans
      (congrArg (ι X μ) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((congrArg F.map (hC X μ)).trans (F.map_id X))) z)))
  exact ⟨ι, p, fun X μ => ⟨hid X μ, C X μ, d X μ, hC X μ, hp X μ⟩, fun {X Y μ ν} W e =>
    LinearMap.ext fun z => (LinearMap.congr_fun (hid Y ν) _).symm.trans
      (congrArg (p Y ν) (hmap X Y μ ν W e z))⟩

end DefectTQFT.RibbonisationSanity

end
