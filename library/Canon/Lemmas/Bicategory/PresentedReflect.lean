/-
Reflections of presented 2-categories in a horizontal axis.
-/
import Canon.Bicategory.Presented
import Canon.Lemmas.Bicategory.PresentedGraded

/-!
# Reflecting the diagrams of a presented 2-category

Let `dag` send every generating 2-morphism to one over the same object in the opposite direction.
Reading diagrams backwards with every generator replaced by its image maps spans of diagrams from
`x` to `y` to spans from `y` to `x`. When it maps the relations to relations it gives a
contravariant map on the 2-morphisms that fixes objects and 1-morphisms and commutes with
whiskering.

* `PresentedBicategory.flipCell`: the reflection of spans of diagrams.
* `PresentedBicategory.IsReflection`: the hypotheses on `dag`.
* `PresentedBicategory.Hom₂.flipMap`: the map on 2-morphisms.
* `PresentedBicategory.CommutesMod`: commutation up to relations.
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory MulOpposite

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}

section FlipCell

variable (k : Type u₄) [CommRing k] (dag : G → G)

/-- Diagrams read backwards, with every generator `g` replaced by `dag g`. -/
def flipCell : PreCell k L G →ₗ[k] PreCell k L G :=
  (opLinearEquiv k : PreCell k L G ≃ₗ[k] (PreCell k L G)ᵐᵒᵖ).symm.toLinearMap.comp
    (FreeAlgebra.lift k fun l : Layer L G =>
      op (FreeAlgebra.ι k ((l.1, dag l.2.1, l.2.2) : Layer L G))).toLinearMap

variable {k dag}

@[simp]
theorem flipCell_ι (l : Layer L G) :
    flipCell k dag (FreeAlgebra.ι k l) = FreeAlgebra.ι k (l.1, dag l.2.1, l.2.2) := by
  simp [flipCell]

@[simp]
theorem flipCell_one : flipCell k dag (1 : PreCell k L G) = 1 := by
  simp [flipCell]

@[simp]
theorem flipCell_mul (m n : PreCell k L G) :
    flipCell k dag (m * n) = flipCell k dag n * flipCell k dag m := by
  simp [flipCell]

@[simp]
theorem flipCell_algebraMap (r : k) :
    flipCell k dag (algebraMap k (PreCell k L G) r) = algebraMap k (PreCell k L G) r := by
  simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem flipCell_pow (m : PreCell k L G) (n : ℕ) :
    flipCell k dag (m ^ n) = flipCell k dag m ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, flipCell_mul, ih, ← pow_succ']

/-- The reflection of a product is the product of the reflections in the opposite order. -/
theorem flipCell_list_prod (l : List (PreCell k L G)) :
    flipCell k dag l.prod = (l.map (flipCell k dag)).reverse.prod := by
  induction l with
  | nil => simp
  | cons m l ih => simp [ih, List.prod_append]

/-- The reflection commutes with writing words on both sides. -/
theorem flipCell_whisk (u v : List L) (m : PreCell k L G) :
    flipCell k dag (whisk k u v m) = whisk k u v (flipCell k dag m) := by
  induction m using FreeAlgebra.induction k (Layer L G) with
  | grade0 r => simp
  | grade1 l => simp
  | mul m n hm hn => simp [hm, hn]
  | add m n hm hn => simp [hm, hn]

/-- The reflection by an involution is an involution. -/
theorem flipCell_flipCell (hdag : Function.Involutive dag) (m : PreCell k L G) :
    flipCell k dag (flipCell k dag m) = m := by
  induction m using FreeAlgebra.induction k (Layer L G) with
  | grade0 r => simp
  | grade1 l => simp [hdag l.2.1]
  | mul m n hm hn => simp [hm, hn]
  | add m n hm hn => simp [hm, hn]

/-- The reflection preserves degrees when `dag` does. -/
theorem flipCell_mem_homogeneousPart {gdeg : G → ℤ} (hdeg : ∀ g, gdeg (dag g) = gdeg g)
    {n : ℤ} {m : PreCell k L G} (hm : m ∈ PreCell.homogeneousPart k gdeg n) :
    flipCell k dag m ∈ PreCell.homogeneousPart k gdeg n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction d with
    | nil => simpa using one_mem_homogeneousPart
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, flipCell_mul, flipCell_ι]
      exact mem_homogeneousPart_of_eq (mul_mem_homogeneousPart ih (ι_mem_homogeneousPart _))
        (by rw [layersDeg_cons, hdeg, add_comm])
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

end FlipCell

variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {dag : G → G}

variable (k act reg dom cod R dag) in
/-- `dag` keeps the objects, exchanges sources with targets and maps relations to relations. -/
structure IsReflection : Prop where
  /-- The objects are kept. -/
  reg_eq : ∀ g, reg (dag g) = reg g
  /-- The source of the image is the target. -/
  dom_eq : ∀ g, dom (dag g) = cod g
  /-- The target of the image is the source. -/
  cod_eq : ∀ g, cod (dag g) = dom g
  /-- The relations go to relations. -/
  rel : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    flipCell k dag ρ ∈ ideal k act reg dom cod R a y x

namespace IsReflection

variable (h : IsReflection k act reg dom cod R dag)
include h

/-- The reflection of a diagram from `x` to `y` is a diagram from `y` to `x`. -/
theorem isDiag {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) :
    IsDiag act reg dom cod a y x (d.map fun l => (l.1, dag l.2.1, l.2.2)).reverse := by
  induction d generalizing x with
  | nil => exact Eq.symm hd
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    rw [List.map_cons, List.reverse_cons]
    refine (ih h4).append ⟨?_, ?_, ?_, ?_⟩
    · rw [h.reg_eq, h1]
    · rw [h.reg_eq, h.dom_eq, h.cod_eq, h2]
    · rw [h.dom_eq]
    · rw [isDiag_nil_iff, h.cod_eq, h3]

/-- The reflection maps spans of diagrams from `x` to `y` to spans from `y` to `x`. -/
theorem mem_cells {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    flipCell k dag m ∈ cells k act reg dom cod a y x := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have := prod_mem_cells (k := k) (h.isDiag hd)
    rw [flipCell_list_prod, List.map_map]
    convert this using 1
    rw [List.map_reverse, List.map_map]
    exact congrArg List.prod (congrArg List.reverse
      (List.map_congr_left fun l _ => flipCell_ι l))
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- The reflection of an interchange element is the opposite of one. -/
theorem exch_mem_ideal {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ exch k act reg dom cod a x y) :
    flipCell k dag m ∈ ideal k act reg dom cod R a y x := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hm
  refine neg_mem_iff.1 (mem_ideal_of_mem_exch ⟨p, dag g, q, dag g', r, ?_, ?_, ?_⟩)
  · simpa [h.dom_eq, h.cod_eq] using h.isDiag h2
  · simpa [h.dom_eq, h.cod_eq] using h.isDiag h1
  · simp [h.dom_eq, h.cod_eq]

/-- The reflection maps relations to relations. -/
theorem mem_ideal {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) :
    flipCell k dag m ∈ ideal k act reg dom cod R a y x := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    have hρ' : flipCell k dag ρ ∈ ideal k act reg dom cod R (wordAct act v a) y' x' :=
      hρR.elim (fun h' => h.rel _ _ _ _ h' hρ) h.exch_mem_ideal
    rw [flipCell_mul, flipCell_mul, flipCell_whisk, ← mul_assoc]
    exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (h.mem_cells hβ) (whisk_mem_ideal u v hρ')) (h.mem_cells hα)
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

end IsReflection

/-- The map on 2-morphisms induced by a reflection. -/
def Hom₂.flipMap (h : IsReflection k act reg dom cod R dag) (a : X) (x y : List L) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] Hom₂ k act reg dom cod R a y x :=
  Submodule.mapQ _ _ ((flipCell k dag).restrict fun _ hm => h.mem_cells hm)
    fun _ hm => h.mem_ideal hm

/-- The induced map reverses vertical composition. -/
theorem Hom₂.flipMap_comp (h : IsReflection k act reg dom cod R dag) {a : X} {x y z : List L}
    (f : Hom₂ k act reg dom cod R a x y) (g : Hom₂ k act reg dom cod R a y z) :
    Hom₂.flipMap h a x z (Hom₂.comp f g) =
      Hom₂.comp (Hom₂.flipMap h a y z g) (Hom₂.flipMap h a x y f) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
  exact Hom₂.mk_congr (flipCell_mul m n)

/-- The induced map fixes identities. -/
theorem Hom₂.flipMap_one (h : IsReflection k act reg dom cod R dag) (a : X) (x : List L) :
    Hom₂.flipMap h a x x (Hom₂.one R a x) = Hom₂.one R a x :=
  Hom₂.mk_congr flipCell_one

section CommutesMod

variable (R act reg dom cod) in
/-- Two spans of diagrams from a word to itself commute up to relations. -/
def CommutesMod (a : X) (x : List L) (m n : PreCell k L G) : Prop :=
  m * n - n * m ∈ ideal k act reg dom cod R a x x

variable {a : X} {x : List L} {m m' n : PreCell k L G}

theorem CommutesMod.symm (h : CommutesMod act reg dom cod R a x m n) :
    CommutesMod act reg dom cod R a x n m := by
  unfold CommutesMod
  rw [← neg_sub]
  exact neg_mem h

theorem CommutesMod.mul_left (h : CommutesMod act reg dom cod R a x m n)
    (h' : CommutesMod act reg dom cod R a x m' n) (hm : m ∈ cells k act reg dom cod a x x)
    (hm' : m' ∈ cells k act reg dom cod a x x) :
    CommutesMod act reg dom cod R a x (m * m') n := by
  have e : m * m' * n - n * (m * m') = m * (m' * n - n * m') + (m * n - n * m) * m' := by
    noncomm_ring
  unfold CommutesMod
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells' hm h') (mul_mem_ideal_of_mem_cells h hm')

theorem CommutesMod.pow_left (h : CommutesMod act reg dom cod R a x m n)
    (hm : m ∈ cells k act reg dom cod a x x) (j : ℕ) :
    CommutesMod act reg dom cod R a x (m ^ j) n := by
  induction j with
  | zero => simp [CommutesMod]
  | succ j ih => rw [pow_succ]; exact ih.mul_left h (pow_mem_cells hm j) hm

theorem CommutesMod.pow_pow (h : CommutesMod act reg dom cod R a x m n)
    (hm : m ∈ cells k act reg dom cod a x x) (hn : n ∈ cells k act reg dom cod a x x) (i j : ℕ) :
    CommutesMod act reg dom cod R a x (m ^ i) (n ^ j) :=
  ((h.pow_left hm i).symm.pow_left hn j).symm

/-- Spans of diagrams on the empty word commute up to relations. -/
theorem commutesMod_nil (hm : m ∈ cells k act reg dom cod a [] [])
    (hn : n ∈ cells k act reg dom cod a [] []) : CommutesMod act reg dom cod R a [] m n := by
  simpa [CommutesMod] using exchange_mem_ideal (R := R) hn hm

/-- Spans of diagrams on the parts `p` and `q` of a word `p ++ q` commute up to relations. -/
theorem commutesMod_append {p q : List L} (hm : m ∈ cells k act reg dom cod (wordAct act q a) p p)
    (hn : n ∈ cells k act reg dom cod a q q) :
    CommutesMod act reg dom cod R a (p ++ q) (whisk k [] q m) (whisk k p [] n) :=
  exchange_mem_ideal (R := R) hn hm

end CommutesMod

end PresentedBicategory
