/-
The universal property of 2-categories given by generators and relations.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.Bicategory.PresentedValues
import Canon.Lemmas.Bicategory.StrictInverse
import Canon.Lemmas.CategoryTheory.Tricategory.StrictFunctorDuals

/-!
# The universal property of presented 2-categories

The 2-category `PresentedBicategory k act reg dom cod R` is the free strict `k`-linear 2-category
on its objects, letters and generators with the relations `R`: a strict `k`-linear 2-functor from
it to a strict `k`-linear 2-category `B` is the same as a choice of values in `B` for the objects,
the letters and the generators for which the relations hold.

## Main definitions

* `PresentedBicategory.valuesOf`: the values of the objects, letters and generators under a strict
  2-functor.

## Main results

* `PresentedBicategory.bijOn_valuesOf`: the universal property.
* `PresentedBicategory.valuesOf_injOn`: a strict `k`-linear 2-functor is determined by its values.
* `PresentedBicategory.satisfies_valuesOf`: its values satisfy the relations.
-/

noncomputable section

open CategoryTheory Bicategory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄ w v u

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {act : L → X → X} {reg : G → X}
  {dom cod : G → List L} {k : Type u₄} [CommRing k]
  {R : X → List L → List L → Set (PreCell k L G)}

/-- The 1-morphism of a letter at an object. -/
def letterHom (l : L) (x : X) :
    (mk x : PresentedBicategory k act reg dom cod R) ⟶ mk (act l x) :=
  homMk [l] rfl

/-- The 2-morphism of a generator whose two words have the same target. -/
def genCell (g : G) (h : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g)) :
    (homMk (dom g) h : (mk (reg g) : PresentedBicategory k act reg dom cod R) ⟶
      mk (wordAct act (cod g) (reg g))) ⟶ homMk (cod g) rfl :=
  cell _ _ (FreeAlgebra.ι k ([], g, [])) (ι_mem_cells ⟨rfl, h, by simp, by simp [IsDiag]⟩)

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- A strict 2-functor sends a word to the composite of the values of its letters. -/
theorem map_homMk (Φ : StrictPseudofunctor (PresentedBicategory k act reg dom cod R) B) {x y : X}
    (w : List L) (h : wordAct act w x = y) :
    Φ.map (homMk w h : (mk x : PresentedBicategory k act reg dom cod R) ⟶ mk y) =
      wordHom (V := fun x => Φ.obj (mk x)) (fun l x => Φ.map (letterHom l x)) w h := by
  subst h
  induction w with
  | nil => exact Φ.map_id _
  | cons l w ih =>
    refine (Φ.map_comp (homMk w rfl) (letterHom l (wordAct act w x))).trans ?_
    rw [ih]
    exact (congrArg (_ ≫ ·) (Strict.comp_id _)).symm

/-- The values of the objects, letters and generators under a strict 2-functor. -/
abbrev valuesOf (Φ : StrictPseudofunctor (PresentedBicategory k act reg dom cod R) B) :
    Values act reg dom cod B where
  obj x := Φ.obj (mk x)
  map l x := Φ.map (letterHom l x)
  cell g h := eqToHom (map_homMk Φ (dom g) h).symm ≫ Φ.map₂ (genCell g h) ≫
    eqToHom (map_homMk Φ (cod g) rfl)

variable (R) in
/-- The 2-morphism of a combination of diagrams between two words with the same target. -/
abbrev wordCell {x y : List L} {a b : X} (hx : wordAct act x a = b) (hy : wordAct act y a = b)
    (m : PreCell k L G) (hm : m ∈ cells k act reg dom cod a x y) :
    (homMk x hx : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b) ⟶ homMk y hy :=
  cell _ _ m hm

variable (Φ : StrictPseudofunctor (PresentedBicategory k act reg dom cod R) B)

/-- The value of a word under a strict 2-functor. -/
theorem word_valuesOf {x y : X} (w : List L) (h : wordAct act w x = y) :
    (valuesOf Φ).word w h = Φ.map (homMk w h) :=
  (map_homMk Φ w h).symm

/-- The value of a diagram with one layer under a strict 2-functor. -/
theorem layer_valuesOf {u v : List L} {g : G} {a b : X} (hg : reg g = wordAct act v a)
    (hw : wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g))
    (hx : wordAct act (u ++ dom g ++ v) a = b) (hy : wordAct act (u ++ cod g ++ v) a = b) :
    (valuesOf Φ).layer hg hw hx hy ≍
      Φ.map₂ (wordCell R hx hy (FreeAlgebra.ι k (u, g, v)) (ι_mem_cells ⟨hg, hw, rfl, rfl⟩)) := by
  have h : wordCell R hx hy (FreeAlgebra.ι k (u, g, v)) (ι_mem_cells ⟨hg, hw, rfl, rfl⟩) =
      homMk v hg.symm ◁ (genCell g hw ▷ homMk u (Values.wordAct_left hg hy)) :=
    cell_congr (by simp [whisk_ι])
  rw [h]
  refine ((valuesOf Φ).layer_heq hg hw hx hy).trans
    (HEq.trans ?_ (Φ.map₂_whiskerLeft_heq _ _).symm)
  have hu := Values.wordAct_left hg hy
  have e₁ : (valuesOf Φ).word (dom g) hw ≫ (valuesOf Φ).word u hu =
      Φ.map (homMk (a := mk (reg g)) (b := mk _) (dom g) hw ≫ homMk (b := mk b) u hu) := by
    rw [word_valuesOf, word_valuesOf]
    exact (Φ.map_comp _ _).symm
  have e₂ : (valuesOf Φ).word (cod g) rfl ≫ (valuesOf Φ).word u hu =
      Φ.map (homMk (a := mk (reg g)) (b := mk _) (cod g) rfl ≫ homMk (b := mk b) u hu) := by
    rw [word_valuesOf, word_valuesOf]
    exact (Φ.map_comp _ _).symm
  exact whiskerLeft_cell_heq rfl rfl rfl (heq_of_eq (word_valuesOf Φ v _)) (heq_of_eq e₁)
    (heq_of_eq e₂) ((whiskerRight_cell_heq rfl rfl rfl (heq_of_eq (word_valuesOf Φ _ _))
      (heq_of_eq (word_valuesOf Φ _ _)) (eqToHom_conj_cell_heq _ _ _)
      (heq_of_eq (word_valuesOf Φ _ _))).trans (Φ.map₂_whiskerRight_heq _ _).symm)

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- The value of a diagram under a strict 2-functor. -/
theorem evalList_valuesOf {x y : List L} {a b : X} (hx : wordAct act x a = b)
    (hy : wordAct act y a = b) {d : List (Layer L G)} (hd : IsDiag act reg dom cod a x y d) :
    (valuesOf Φ).evalList hy hx d ≍
      Φ.map₂ (wordCell R hx hy (d.map (FreeAlgebra.ι k)).prod (prod_mem_cells hd)) := by
  induction d generalizing x with
  | nil =>
    cases hd
    rw [Values.evalList_nil]
    exact (id_cell_heq rfl rfl (heq_of_eq (word_valuesOf Φ _ _))).trans
      (heq_of_eq (Φ.map₂_id _).symm)
  | cons l d ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨hg, hw, rfl, hd⟩ := hd
    have hc := Values.wordAct_step (l := (u, g, v)) ⟨hg, hw, rfl⟩ hx
    rw [Values.evalList_cons _ hy hg hw hx hc]
    refine HEq.trans ?_ (heq_of_eq (Φ.map₂_comp
      (wordCell R hx hc (FreeAlgebra.ι k (u, g, v)) (ι_mem_cells ⟨hg, hw, rfl, rfl⟩))
      (wordCell R hc hy (d.map (FreeAlgebra.ι k)).prod (prod_mem_cells hd)))).symm
    exact comp_cell_heq rfl rfl (heq_of_eq (word_valuesOf Φ _ _)) (heq_of_eq (word_valuesOf Φ _ _))
      (heq_of_eq (word_valuesOf Φ _ _)) (layer_valuesOf Φ hg hw hx hc) (ih hc hd)

variable {Φ} [∀ a b : B, Linear k (a ⟶ b)]

/-- The value of a combination of diagrams under a strict `k`-linear 2-functor. -/
theorem eval_valuesOf (hΦ : Φ.toPseudofunctor.IsLinear k) {x y : List L} {a b : X}
    (hx : wordAct act x a = b) (hy : wordAct act y a = b) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    (valuesOf Φ).eval hx hy m = eqToHom (word_valuesOf Φ x hx) ≫ Φ.map₂ (wordCell R hx hy m hm) ≫
      eqToHom (word_valuesOf Φ y hy).symm := by
  have hadd := hΦ.additive (mk a) (mk b)
  have hlin := hΦ.linear (mk a) (mk b)
  let F := Φ.mapFunctor (mk a) (mk b)
  induction hm using Submodule.span_induction with
  | zero =>
    have h₀ : Φ.map₂ (wordCell R hx hy 0 (zero_mem _)) = 0 := F.map_zero _ _
    rw [map_zero, h₀, Limits.zero_comp, Limits.comp_zero]
  | add m m' hm hm' h h' =>
    have h₀ : Φ.map₂ (wordCell R hx hy (m + m') (add_mem hm hm')) =
        Φ.map₂ (wordCell R hx hy m hm) + Φ.map₂ (wordCell R hx hy m' hm') :=
      F.map_add (f := wordCell R hx hy m hm) (g := wordCell R hx hy m' hm')
    rw [map_add, h, h', h₀]
    simp
  | smul c m hm h =>
    have h₀ : Φ.map₂ (wordCell R hx hy (c • m) (Submodule.smul_mem _ c hm)) =
        c • Φ.map₂ (wordCell R hx hy m hm) := F.map_smul c (wordCell R hx hy m hm)
    rw [map_smul, h, h₀]
    simp
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [Values.eval_prod]
    exact eq_of_heq ((evalList_valuesOf Φ hx hy hd).trans (eqToHom_conj_cell_heq _ _ _).symm)

/-- The values under a strict `k`-linear 2-functor satisfy the relations. -/
theorem satisfies_valuesOf (hΦ : Φ.toPseudofunctor.IsLinear k) : (valuesOf Φ).Satisfies R := by
  intro a b x y hx hy m hR hm
  have hadd := hΦ.additive (mk a) (mk b)
  have h : wordCell R hx hy m hm = 0 := cell_eq_zero_iff.2 (mem_ideal_of_mem hR hm)
  have h₀ : Φ.map₂ (wordCell R hx hy m hm) = 0 := by
    rw [h]
    exact (Φ.mapFunctor (mk a) (mk b)).map_zero _ _
  rw [eval_valuesOf hΦ hx hy hm, h₀, Limits.zero_comp, Limits.comp_zero]

/-- The value of a 2-morphism under a strict `k`-linear 2-functor. -/
theorem map₂_cell_heq (hΦ : Φ.toPseudofunctor.IsLinear k)
    {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} (m : PreCell k L G)
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    Φ.map₂ (cell f g m hm) ≍ (valuesOf Φ).eval f.2 g.2 m := by
  rw [eval_valuesOf hΦ f.2 g.2 hm]
  exact (eqToHom_conj_cell_heq _ _ _).symm

/-- A strict `k`-linear 2-functor is determined by its values on the objects, the letters and the
generators. -/
theorem valuesOf_injOn : Set.InjOn valuesOf
    {Φ : StrictPseudofunctor (PresentedBicategory k act reg dom cod R) B |
      Φ.toPseudofunctor.IsLinear k} := by
  intro Φ hΦ Ψ hΨ h
  refine StrictPseudofunctor.ext_of_heq (fun a => congrFun (congrArg Values.obj h) a.as)
    (fun f => ?_) fun {_ _ f g} η => ?_
  · have e : (valuesOf Φ).word f.1 f.2 ≍ (valuesOf Ψ).word f.1 f.2 := by rw [h]
    exact ((heq_of_eq (word_valuesOf Φ f.1 f.2).symm).trans e).trans
      (heq_of_eq (word_valuesOf Ψ f.1 f.2))
  · obtain ⟨m, hm, rfl⟩ := exists_cell η
    have e : (valuesOf Φ).eval f.2 g.2 m ≍ (valuesOf Ψ).eval f.2 g.2 m := by rw [h]
    exact ((map₂_cell_heq hΦ m hm).trans e).trans (map₂_cell_heq hΨ m hm).symm

namespace Values

omit [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Values that agree on the objects, the letters and the generators are equal. -/
theorem ext_of_heq {E E' : Values act reg dom cod B} (h₀ : ∀ x, E.obj x = E'.obj x)
    (h₁ : ∀ l x, E.map l x ≍ E'.map l x) (h₂ : ∀ g h, E.cell g h ≍ E'.cell g h) : E = E' := by
  obtain ⟨obj, map, c⟩ := E
  obtain ⟨obj', map', c'⟩ := E'
  obtain rfl : obj = obj' := funext h₀
  obtain rfl : map = map' := funext₂ fun l x => eq_of_heq (h₁ l x)
  obtain rfl : c = c' := funext₂ fun g h => eq_of_heq (h₂ g h)
  rfl

variable [BicategoryLinear k B] {E : Values act reg dom cod B}

/-- The 2-functor with given values is `k`-linear. -/
theorem Satisfies.isLinear_functor (hR : E.Satisfies R) :
    hR.functor.toPseudofunctor.IsLinear k where
  additive _ _ := ⟨fun {f g η θ} => map_add (hR.cell f.2 g.2) η θ⟩
  linear _ _ := ⟨fun {f g} η c => map_smul (hR.cell f.2 g.2) c η⟩

/-- The 2-functor with given values has these values. -/
theorem Satisfies.valuesOf_functor (hR : E.Satisfies R) : valuesOf hR.functor = E := by
  refine ext_of_heq (fun _ => rfl) (fun l x => heq_of_eq ?_) fun g h => ?_
  · exact (Strict.id_comp _).trans (Strict.comp_id _)
  · refine (eqToHom_conj_cell_heq _ _ _).trans ((E.eval_ι h rfl rfl h (List.append_nil _)
      (List.append_nil _) rfl).trans ?_)
    exact (id_whiskerLeft_heq _).trans (whiskerRight_id_heq _)

end Values

/-- The universal property of `PresentedBicategory k act reg dom cod R`: its strict `k`-linear
2-functors to a strict `k`-linear 2-category correspond to the values of the objects, the letters
and the generators that satisfy the relations `R`. -/
theorem bijOn_valuesOf [BicategoryLinear k B] : Set.BijOn valuesOf
    {Φ : StrictPseudofunctor (PresentedBicategory k act reg dom cod R) B |
      Φ.toPseudofunctor.IsLinear k} {E | E.Satisfies R} :=
  ⟨fun _ => satisfies_valuesOf, valuesOf_injOn, fun _ hE =>
    ⟨hE.functor, hE.isLinear_functor, hE.valuesOf_functor⟩⟩

end PresentedBicategory
