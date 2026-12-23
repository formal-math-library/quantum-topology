/-
Lifting the diagrams of a presented 2-category to a presentation with more objects.
-/
import Canon.Bicategory.Presented

/-!
# Lifting diagrams to a presentation with more objects

Consider two presentations of linear 2-categories with the same letters: the first with
objects `X` and generating 2-morphisms `G`, the second with objects `X'` and generating
2-morphisms `G'`. Suppose that every generator `g : G` has, over every object `x'` of the
second presentation, a lift `γ g x' : G'` with region `x'` between the same two words, and
that these two words carry `x'` to the same object. Then, seen from any base object `a'` of
the second presentation, a diagram of the first lifts to a diagram of the second between the
same words: every layer `(u, g, v)` becomes the layer `(u, γ g x', v)`, where `x'` is the
object that `v` reaches from `a'`.

* `PresentedBicategory.lift`: the algebra map on spans of diagrams.
* `PresentedBicategory.lift_mem_cells`: it maps spans of diagrams between two words to spans
  of diagrams between the same words.
* `PresentedBicategory.lift_mem_ideal`: if it maps the relations of the first presentation to
  relations of the second, over all pairs of objects that correspond under a relation `P`
  compatible with the letters, it maps the relations between two words to relations; so a span
  of diagrams whose lift is not a relation is not a relation.

This is used to see that 2-morphisms of a presented monoidal category (one object) are not
zero: its diagrams are lifted to a 2-category with many objects, every region of a diagram
getting its object, where a model is at hand.
-/

universe u₁ u₁' u₂ u₃ u₃' u₄

namespace PresentedBicategory

variable {X : Type u₁} {X' : Type u₁'} {L : Type u₂} {G : Type u₃} {G' : Type u₃'}
variable {k : Type u₄} [CommRing k]

/-- The algebra map on spans of diagrams that replaces, seen from the base object `a'`, every
layer `(u, g, v)` by the layer `(u, γ g x', v)`, where `x' = wordAct act' v a'` is the object of
the region on the right of the generator. -/
def lift (act' : L → X' → X') (γ : G → X' → G') (a' : X') :
    PreCell k L G →ₐ[k] PreCell k L G' :=
  FreeAlgebra.lift k fun l => FreeAlgebra.ι k (l.1, γ l.2.1 (wordAct act' l.2.2 a'), l.2.2)

/-- The lift of a layer. -/
@[simp]
theorem lift_ι (act' : L → X' → X') (γ : G → X' → G') (a' : X') (l : Layer L G) :
    lift act' γ a' (FreeAlgebra.ι k l) =
      FreeAlgebra.ι k (l.1, γ l.2.1 (wordAct act' l.2.2 a'), l.2.2) := by
  simp [lift]

/-- Lifting commutes with writing words on both sides: the lift from `a'` of a span of
diagrams between the words `u` and `v` is its lift from the object that `v` reaches. -/
theorem lift_whisk (act' : L → X' → X') (γ : G → X' → G') (a' : X') (u v : List L)
    (m : PreCell k L G) :
    lift act' γ a' (whisk k u v m) = whisk k u v (lift act' γ (wordAct act' v a') m) := by
  have h : (lift act' γ a').comp (whisk k u v) =
      (whisk k u v).comp (lift act' γ (wordAct act' v a')) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [wordAct_append]
  exact DFunLike.congr_fun h m

section Cells

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {act' : L → X' → X'} {reg' : G' → X'} {dom' cod' : G' → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}
variable {R' : X' → List L → List L → Set (PreCell k L G')}
variable {γ : G → X' → G'}

/-- A diagram lifts to a diagram between the same words, seen from any base object. -/
theorem IsDiag.lift (hreg : ∀ g x', reg' (γ g x') = x')
    (hdom : ∀ g x', dom' (γ g x') = dom g) (hcod : ∀ g x', cod' (γ g x') = cod g)
    (hact : ∀ g x', wordAct act' (dom g) x' = wordAct act' (cod g) x')
    {a : X} (a' : X') {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) :
    IsDiag act' reg' dom' cod' a' x y
      (d.map fun l => (l.1, γ l.2.1 (wordAct act' l.2.2 a'), l.2.2)) := by
  induction d generalizing x with
  | nil => exact hd
  | cons l d ih =>
    obtain ⟨-, -, h3, h4⟩ := hd
    refine ⟨hreg _ _, ?_, ?_, ?_⟩
    · rw [hreg, hdom, hcod]
      exact hact _ _
    · rw [hdom]
      exact h3
    · rw [hcod]
      exact ih h4

/-- The lift of a diagram is a span of diagrams between the same words. -/
theorem lift_prod_mem_cells (hreg : ∀ g x', reg' (γ g x') = x')
    (hdom : ∀ g x', dom' (γ g x') = dom g) (hcod : ∀ g x', cod' (γ g x') = cod g)
    (hact : ∀ g x', wordAct act' (dom g) x' = wordAct act' (cod g) x')
    {a : X} (a' : X') {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) :
    lift act' γ a' ((d.map (FreeAlgebra.ι k)).prod) ∈ cells k act' reg' dom' cod' a' x y := by
  have h := prod_mem_cells (k := k) (IsDiag.lift hreg hdom hcod hact a' hd)
  have e : lift act' γ a' ((d.map (FreeAlgebra.ι k)).prod) =
      ((d.map fun l => (l.1, γ l.2.1 (wordAct act' l.2.2 a'), l.2.2)).map
        (FreeAlgebra.ι k)).prod := by
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => lift_ι act' γ a' l
  rw [e]
  exact h

/-- Lifting maps spans of diagrams to spans of diagrams between the same words. -/
theorem lift_mem_cells (hreg : ∀ g x', reg' (γ g x') = x')
    (hdom : ∀ g x', dom' (γ g x') = dom g) (hcod : ∀ g x', cod' (γ g x') = cod g)
    (hact : ∀ g x', wordAct act' (dom g) x' = wordAct act' (cod g) x')
    {a : X} (a' : X') {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    lift act' γ a' m ∈ cells k act' reg' dom' cod' a' x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact lift_prod_mem_cells hreg hdom hcod hact a' hd
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- Lifting maps interchange elements to interchange elements. -/
theorem lift_mem_exch (hreg : ∀ g x', reg' (γ g x') = x')
    (hdom : ∀ g x', dom' (γ g x') = dom g) (hcod : ∀ g x', cod' (γ g x') = cod g)
    (hact : ∀ g x', wordAct act' (dom g) x' = wordAct act' (cod g) x')
    {a : X} (a' : X') {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) :
    lift act' γ a' ρ ∈ exch k act' reg' dom' cod' a' x y := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hρ
  have h1' := IsDiag.lift (γ := γ) hreg hdom hcod hact a' h1
  have h2' := IsDiag.lift (γ := γ) hreg hdom hcod hact a' h2
  have e : wordAct act' (q ++ cod g' ++ r) a' = wordAct act' (q ++ dom g' ++ r) a' := by
    rw [List.append_assoc, List.append_assoc, wordAct_append, wordAct_append, wordAct_append,
      wordAct_append, hact]
  refine ⟨p, γ g (wordAct act' (q ++ dom g' ++ r) a'), q, γ g' (wordAct act' r a'), r, ?_, ?_,
    ?_⟩
  · simpa only [List.map_cons, List.map_nil, hdom, hcod] using h1'
  · simpa only [List.map_cons, List.map_nil, hdom, hcod, e] using h2'
  · simp only [map_sub, map_mul, lift_ι, hdom, hcod, e]

/-- Lifting maps relations to relations, when it does so for the given relations over all
pairs of objects that correspond under a relation `P` compatible with the letters. -/
theorem lift_mem_ideal (hreg : ∀ g x', reg' (γ g x') = x')
    (hdom : ∀ g x', dom' (γ g x') = dom g) (hcod : ∀ g x', cod' (γ g x') = cod g)
    (hact : ∀ g x', wordAct act' (dom g) x' = wordAct act' (cod g) x')
    {P : X → X' → Prop} (hP : ∀ l b b', P b b' → P (act l b) (act' l b'))
    (hR : ∀ b b' x y ρ, P b b' → ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
      lift act' γ b' ρ ∈ ideal k act' reg' dom' cod' R' b' x y)
    {a : X} {a' : X'} (ha : P a a') {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) :
    lift act' γ a' m ∈ ideal k act' reg' dom' cod' R' a' x y := by
  have hPw : ∀ v : List L, P (wordAct act v a) (wordAct act' v a') := by
    intro v
    induction v with
    | nil => exact ha
    | cons l v ih => exact hP l _ _ ih
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, lift_whisk]
    have hρ' : lift act' γ (wordAct act' v a') ρ ∈
        ideal k act' reg' dom' cod' R' (wordAct act' v a') x' y' := by
      rcases hρR with hρR | hρR
      · exact hR _ _ _ _ _ (hPw v) hρR hρ
      · exact mem_ideal_of_mem_exch (lift_mem_exch hreg hdom hcod hact _ hρR)
    exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (lift_mem_cells hreg hdom hcod hact a' hα)
        (whisk_mem_ideal u v hρ'))
      (lift_mem_cells hreg hdom hcod hact a' hβ)
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end Cells

end PresentedBicategory
