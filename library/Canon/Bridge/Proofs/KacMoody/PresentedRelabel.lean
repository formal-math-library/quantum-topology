/-
Presented 2-categories along maps of letters and generators, and directed exhaustion.
-/
import Canon.Bicategory.Presented
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.Shifted
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Presented 2-categories along maps of letters and generators

A map of letters and a map of generators that respect actions, regions and boundary words
send diagrams to diagrams and, if relations go to relations, give a functor on the categories of
shifted 1-morphisms. If injective maps from a directed family exhaust the letters, the generators
and the relations, then diagrams and relations of the target come from all large enough stages.

## Main definitions

* `PresentedBicategory.relabel`: the map on combinations of diagrams.
* `PresentedBicategory.Relabelling`: the compatibility of two maps.
* `PresentedBicategory.Relabelling.shiftedFunctor`: the functor of shifted 1-morphisms.

## Main statements

* `PresentedBicategory.eventually_exists_mem_cells`,
  `PresentedBicategory.eventually_exists_mem_ideal`: exhaustion of diagrams and of relations.
-/

universe u₁ u₂ u₂' u₃ u₃' u₄

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {L' : Type u₂'} {G : Type u₃} {G' : Type u₃'}
  (k : Type u₄) [CommRing k]

/-- The image of a layer. -/
def relabelLayer (f : L → L') (g : G → G') (l : Layer L G) : Layer L' G' :=
  (l.1.map f, g l.2.1, l.2.2.map f)

/-- The map of combinations of diagrams that replaces letters and generators by their images. -/
def relabel (f : L → L') (g : G → G') : PreCell k L G →ₐ[k] PreCell k L' G' :=
  FreeAlgebra.lift k fun l => FreeAlgebra.ι k (relabelLayer f g l)

variable {k} {f : L → L'} {g : G → G'}

/-- The image of a layer. -/
@[simp]
theorem relabel_ι (l : Layer L G) :
    relabel k f g (FreeAlgebra.ι k l) = FreeAlgebra.ι k (relabelLayer f g l) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The image of a product of layers. -/
theorem relabel_prod (d : List (Layer L G)) :
    relabel k f g (d.map (FreeAlgebra.ι k)).prod =
      ((d.map (relabelLayer f g)).map (FreeAlgebra.ι k)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => relabel_ι l

/-- Relabelling commutes with writing words on both sides. -/
theorem relabel_whisk (u v : List L) (m : PreCell k L G) :
    relabel k f g (whisk k u v m) = whisk k (u.map f) (v.map f) (relabel k f g m) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (relabel k f g).comp (whisk k u v) = (whisk k (u.map f) (v.map f)).comp (relabel k f g)) m
  simp [relabelLayer]

/-- Relabellings compose. -/
theorem relabel_relabel {L'' : Type*} {G'' : Type*} (f' : L' → L'') (g' : G' → G'')
    (m : PreCell k L G) :
    relabel k f' g' (relabel k f g m) = relabel k (f' ∘ f) (g' ∘ g) m := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (relabel k f' g').comp (relabel k f g) = relabel k (f' ∘ f) (g' ∘ g)) m
  simp [relabelLayer]

/-- The image of an injective relabelling of layers determines the layer. -/
theorem relabelLayer_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (relabelLayer f g) := by
  rintro ⟨u, x, v⟩ ⟨u', x', v'⟩ h
  simp only [relabelLayer, Prod.mk.injEq] at h
  rw [List.map_injective_iff.2 hf h.1, hg h.2.1, List.map_injective_iff.2 hf h.2.2]

variable (k f g) in
open scoped Classical in
/-- The map that deletes the diagrams with a layer outside the image. -/
def retract : PreCell k L' G' →ₐ[k] PreCell k L G :=
  FreeAlgebra.lift k fun l =>
    if h : ∃ l₀, relabelLayer f g l₀ = l then FreeAlgebra.ι k h.choose else 0

/-- The retraction undoes an injective relabelling. -/
theorem retract_relabel (hf : Function.Injective f) (hg : Function.Injective g)
    (m : PreCell k L G) : retract k f g (relabel k f g m) = m := by
  classical
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun l => ?_) :
    (retract k f g).comp (relabel k f g) = AlgHom.id k _) m
  have h : ∃ l₀, relabelLayer f g l₀ = relabelLayer f g l := ⟨l, rfl⟩
  simp only [Function.comp_apply, AlgHom.coe_comp, relabel_ι, retract, FreeAlgebra.lift_ι_apply,
    dif_pos h, relabelLayer_injective hf hg h.choose_spec, AlgHom.id_apply]

/-- An injective relabelling is injective on combinations of diagrams. -/
theorem relabel_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (relabel k f g) :=
  Function.LeftInverse.injective (retract_relabel hf hg)

section Degree

variable {gdeg : G → ℤ} {gdeg' : G' → ℤ}

/-- A relabelling that respects degrees keeps the homogeneous parts. -/
theorem relabel_mem_homogeneousPart (hdeg : ∀ x, gdeg' (g x) = gdeg x) {m : PreCell k L G} {n : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg n) :
    relabel k f g m ∈ PreCell.homogeneousPart k gdeg' n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    rw [relabel_prod]
    exact mem_homogeneousPart_of_eq (prod_mem_homogeneousPart _)
      (by simp [layersDeg, relabelLayer, hdeg, Function.comp_def])
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- The retraction keeps the homogeneous parts. -/
theorem retract_mem_homogeneousPart (hdeg : ∀ x, gdeg' (g x) = gdeg x) {m : PreCell k L' G'}
    {n : ℤ} (hm : m ∈ PreCell.homogeneousPart k gdeg' n) :
    retract k f g m ∈ PreCell.homogeneousPart k gdeg n := by
  classical
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction d with
    | nil => simpa using one_mem_homogeneousPart
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, layersDeg_cons]
      refine mul_mem_homogeneousPart ?_ ih
      rw [retract, FreeAlgebra.lift_ι_apply]
      split_ifs with h
      · have e : g h.choose.2.1 = l.2.1 := congrArg (fun l => l.2.1) h.choose_spec
        exact mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) (by rw [← hdeg, e])
      · exact zero_mem _
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

end Degree

variable (f g) in
/-- Maps of letters and generators that respect actions, regions and boundary words. -/
structure Relabelling (act : L → X → X) (act' : L' → X → X) (reg : G → X) (reg' : G' → X)
    (dom cod : G → List L) (dom' cod' : G' → List L') : Prop where
  act_eq : ∀ l a, act' (f l) a = act l a
  reg_eq : ∀ x, reg' (g x) = reg x
  dom_eq : ∀ x, dom' (g x) = (dom x).map f
  cod_eq : ∀ x, cod' (g x) = (cod x).map f

namespace Relabelling

variable {act : L → X → X} {act' : L' → X → X} {reg : G → X} {reg' : G' → X}
  {dom cod : G → List L} {dom' cod' : G' → List L'}
  (hc : Relabelling f g act act' reg reg' dom cod dom' cod')

include hc

/-- The image of a word acts as the word. -/
theorem wordAct_map (w : List L) (a : X) : wordAct act' (w.map f) a = wordAct act w a := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ih, hc.act_eq]

/-- The image of a diagram is a diagram. -/
theorem isDiag_map {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) :
    IsDiag act' reg' dom' cod' a (x.map f) (y.map f) (d.map (relabelLayer f g)) := by
  induction d generalizing x with
  | nil => exact congrArg _ hd
  | cons l d ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [relabelLayer, hc.reg_eq, h₁, hc.wordAct_map]
    · simpa [relabelLayer, hc.reg_eq, hc.dom_eq, hc.cod_eq, hc.wordAct_map] using h₂
    · simp [relabelLayer, hc.dom_eq, h₃]
    · simpa [relabelLayer, hc.cod_eq] using ih h₄

/-- A list of layers whose image is a diagram is a diagram. -/
theorem isDiag_of_map (hf : Function.Injective f) {a : X} {x y : List L}
    {d : List (Layer L G)}
    (hd : IsDiag act' reg' dom' cod' a (x.map f) (y.map f) (d.map (relabelLayer f g))) :
    IsDiag act reg dom cod a x y d := by
  induction d generalizing x with
  | nil => exact List.map_injective_iff.2 hf hd
  | cons l d ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [relabelLayer, hc.reg_eq, hc.wordAct_map] using h₁
    · simpa [relabelLayer, hc.reg_eq, hc.dom_eq, hc.cod_eq, hc.wordAct_map] using h₂
    · refine List.map_injective_iff.2 hf ?_
      simpa [relabelLayer, hc.dom_eq] using h₃
    · refine ih ?_
      simpa [relabelLayer, hc.cod_eq] using h₄

/-- Combinations of diagrams go to combinations of diagrams. -/
theorem relabel_mem_cells {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    relabel k f g m ∈ cells k act' reg' dom' cod' a (x.map f) (y.map f) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [relabel_prod]
    exact prod_mem_cells (hc.isDiag_map hd)
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

variable {R : X → List L → List L → Set (PreCell k L G)}
  {R' : X → List L' → List L' → Set (PreCell k L' G')}

/-- Interchange elements go to interchange elements. -/
theorem relabel_mem_exch {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ exch k act reg dom cod a x y) :
    relabel k f g m ∈ exch k act' reg' dom' cod' a (x.map f) (y.map f) := by
  obtain ⟨p, G₁, q, G₂, r, h₁, h₂, rfl⟩ := hm
  refine ⟨p.map f, g G₁, q.map f, g G₂, r.map f, ?_, ?_, ?_⟩
  · simpa [relabelLayer, hc.dom_eq, hc.cod_eq] using hc.isDiag_map h₁
  · simpa [relabelLayer, hc.dom_eq, hc.cod_eq] using hc.isDiag_map h₂
  · simp [relabelLayer, hc.dom_eq, hc.cod_eq]

/-- Relations go to relations. -/
theorem relabel_mem_ideal
    (hR : ∀ a x y ρ, ρ ∈ R a x y → relabel k f g ρ ∈ R' a (x.map f) (y.map f))
    {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) :
    relabel k f g m ∈ ideal k act' reg' dom' cod' R' a (x.map f) (y.map f) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    refine Submodule.subset_span ⟨u.map f, v.map f, x'.map f, y'.map f, relabel k f g ρ,
      relabel k f g α, relabel k f g β, ?_, ?_, ?_, ?_, by rw [map_mul, map_mul, relabel_whisk]⟩
    · rw [hc.wordAct_map]
      exact hρR.imp (hR _ _ _ _) hc.relabel_mem_exch
    · rw [hc.wordAct_map]
      exact hc.relabel_mem_cells hρ
    · simpa using hc.relabel_mem_cells hα
    · simpa using hc.relabel_mem_cells hβ
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

variable (hR : ∀ a x y ρ, ρ ∈ R a x y → relabel k f g ρ ∈ R' a (x.map f) (y.map f))

/-- The map of 2-morphisms. -/
def homMap (a : X) (x y : List L) :
    Hom₂ k act reg dom cod R a x y →ₗ[k]
      Hom₂ k act' reg' dom' cod' R' a (x.map f) (y.map f) :=
  Submodule.mapQ _ _
    ((relabel k f g).toLinearMap.restrict fun _ hm => hc.relabel_mem_cells hm)
    fun _ hm => hc.relabel_mem_ideal hR hm

variable {gdeg : G → ℤ} {gdeg' : G' → ℤ} (hdeg : ∀ x, gdeg' (g x) = gdeg x)

include hdeg in
omit hc in
/-- The map of 2-morphisms keeps degrees. -/
theorem homMap_mem_degree (hc : Relabelling f g act act' reg reg' dom cod dom' cod')
    {a : X} {x y : List L} {φ : Hom₂ k act reg dom cod R a x y} {n : ℤ}
    (hφ : φ ∈ Hom₂.degree gdeg R a x y n) :
    hc.homMap hR a x y φ ∈ Hom₂.degree gdeg' R' a (x.map f) (y.map f) n := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hφ
  exact Hom₂.mem_degree_iff.2
    ⟨_, hc.relabel_mem_cells hm, relabel_mem_homogeneousPart hdeg hmn, rfl⟩

variable
  (hh : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
  (hh' : ∀ a x y ρ, ρ ∈ R' a x y → ρ ∈ cells k act' reg' dom' cod' a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg' n)

/-- The functor on the categories of shifted 1-morphisms. -/
def shiftedFunctor (a b : X) :
    letI := grading gdeg hh
    letI := grading gdeg' hh'
    ((Shifted.mk (PresentedBicategory.mk a) : Shifted (PresentedBicategory k act reg dom cod R)) ⟶
        Shifted.mk (PresentedBicategory.mk b)) ⥤
      ((Shifted.mk (PresentedBicategory.mk a) : Shifted
          (PresentedBicategory k act' reg' dom' cod' R')) ⟶
        Shifted.mk (PresentedBicategory.mk b)) :=
  letI := grading gdeg hh
  letI := grading gdeg' hh'
  { obj := fun M => Shifted.Hom.mk ⟨M.1.1.map f, (hc.wordAct_map _ _).trans M.1.2⟩ M.2
    map := fun φ => ⟨hc.homMap hR _ _ _ φ.1, homMap_mem_degree hR hdeg hc φ.2⟩
    map_id := fun M => Subtype.ext (Hom₂.mk_congr (map_one (relabel k f g)))
    map_comp := fun φ ψ => Subtype.ext <| by
      obtain ⟨m, hm, e⟩ := Hom₂.exists_mk φ.1
      obtain ⟨m', hm', e'⟩ := Hom₂.exists_mk ψ.1
      show hc.homMap hR _ _ _ (Hom₂.comp φ.1 ψ.1) =
        Hom₂.comp (hc.homMap hR _ _ _ φ.1) (hc.homMap hR _ _ _ ψ.1)
      rw [e, e']
      exact Hom₂.mk_congr (map_mul (relabel k f g) m m') }

end Relabelling

section Exhaustion

open Filter

variable {J : Type*} [Preorder J]
  {L₀ : J → Type u₂} {G₀ : J → Type u₃} {fs : ∀ j, L₀ j → L'} {gs : ∀ j, G₀ j → G'}
  {act₀ : ∀ j, L₀ j → X → X} {reg₀ : ∀ j, G₀ j → X} {dom₀ cod₀ : ∀ j, G₀ j → List (L₀ j)}
  {act' : L' → X → X} {reg' : G' → X} {dom' cod' : G' → List L'}
  {R₀ : ∀ j, X → List (L₀ j) → List (L₀ j) → Set (PreCell k (L₀ j) (G₀ j))}
  {R' : X → List L' → List L' → Set (PreCell k L' G')}

/-- A list lies in the image of large stages when each of its members does. -/
theorem eventually_exists_map_eq {A : Type*} {A₀ : J → Type*} {h : ∀ j, A₀ j → A}
    (ha : ∀ a, ∀ᶠ j in atTop, ∃ a₀, h j a₀ = a) (w : List A) :
    ∀ᶠ j in atTop, ∃ w₀, List.map (h j) w₀ = w := by
  induction w with
  | nil => exact .of_forall fun _ => ⟨[], rfl⟩
  | cons a w ih =>
    filter_upwards [ha a, ih] with j ⟨a₀, e⟩ ⟨w₀, e'⟩
    exact ⟨a₀ :: w₀, by simp [e, e']⟩

variable (hfs : ∀ j, Function.Injective (fs j))
  (hL : ∀ l, ∀ᶠ j in atTop, ∃ l₀, fs j l₀ = l) (hG : ∀ x, ∀ᶠ j in atTop, ∃ x₀, gs j x₀ = x)
  (hc : ∀ j, Relabelling (fs j) (gs j) (act₀ j) act' (reg₀ j) reg' (dom₀ j) (cod₀ j) dom' cod')

include hL hG in
/-- Every list of layers comes from large stages. -/
theorem eventually_exists_layers (d : List (Layer L' G')) :
    ∀ᶠ j in atTop, ∃ d₀, List.map (relabelLayer (fs j) (gs j)) d₀ = d := by
  refine eventually_exists_map_eq (fun l => ?_) d
  filter_upwards [eventually_exists_map_eq hL l.1, hG l.2.1, eventually_exists_map_eq hL l.2.2]
    with j ⟨u, e⟩ ⟨x, e'⟩ ⟨v, e''⟩
  exact ⟨(u, x, v), by simp [relabelLayer, e, e', e'']⟩

include hfs hL hG hc in
/-- A combination of diagrams comes from every large stage. -/
theorem eventually_exists_mem_cells {a : X} {x y : List L'} {m : PreCell k L' G'}
    (hm : m ∈ cells k act' reg' dom' cod' a x y) :
    ∀ᶠ j in atTop, ∀ x₀ y₀, x₀.map (fs j) = x → y₀.map (fs j) = y →
      ∃ m₀ ∈ cells k (act₀ j) (reg₀ j) (dom₀ j) (cod₀ j) a x₀ y₀,
        relabel k (fs j) (gs j) m₀ = m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    filter_upwards [eventually_exists_layers hL hG d] with j ⟨d₀, e⟩ x₀ y₀ ex ey
    subst e ex ey
    exact ⟨_, prod_mem_cells ((hc j).isDiag_of_map (hfs j) hd), relabel_prod d₀⟩
  | zero => exact .of_forall fun j x₀ y₀ _ _ => ⟨0, zero_mem _, map_zero _⟩
  | add m m' _ _ ih ih' =>
    filter_upwards [ih, ih'] with j h h' x₀ y₀ ex ey
    obtain ⟨m₀, hm₀, e⟩ := h x₀ y₀ ex ey
    obtain ⟨m₀', hm₀', e'⟩ := h' x₀ y₀ ex ey
    exact ⟨m₀ + m₀', add_mem hm₀ hm₀', by rw [map_add, e, e']⟩
  | smul c m _ ih =>
    filter_upwards [ih] with j h x₀ y₀ ex ey
    obtain ⟨m₀, hm₀, e⟩ := h x₀ y₀ ex ey
    exact ⟨c • m₀, Submodule.smul_mem _ c hm₀, by rw [map_smul, e]⟩

variable (hgs : ∀ j, Function.Injective (gs j))
  (hR₀ : ∀ a x y ρ, ρ ∈ R' a x y → ∀ᶠ j in atTop, ∀ x₀ y₀, x₀.map (fs j) = x →
    y₀.map (fs j) = y → ∃ ρ₀ ∈ R₀ j a x₀ y₀, relabel k (fs j) (gs j) ρ₀ = ρ)

include hfs hL hG hc hgs hR₀ in
/-- A relation comes from every large stage. -/
theorem eventually_exists_mem_ideal {a : X} {x y : List L'} {m : PreCell k L' G'}
    (hm : m ∈ ideal k act' reg' dom' cod' R' a x y) :
    ∀ᶠ j in atTop, ∀ x₀ y₀, x₀.map (fs j) = x → y₀.map (fs j) = y →
      ∃ m₀ ∈ ideal k (act₀ j) (reg₀ j) (dom₀ j) (cod₀ j) (R₀ j) a x₀ y₀,
        relabel k (fs j) (gs j) m₀ = m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    have hρ' : ∀ᶠ j in atTop, ∀ x₀ y₀, x₀.map (fs j) = x' → y₀.map (fs j) = y' →
        ∃ ρ₀, (ρ₀ ∈ R₀ j (wordAct act' v a) x₀ y₀ ∨
            ρ₀ ∈ exch k (act₀ j) (reg₀ j) (dom₀ j) (cod₀ j) (wordAct act' v a) x₀ y₀) ∧
          relabel k (fs j) (gs j) ρ₀ = ρ := by
      rcases hρR with h | ⟨p, G₁, q, G₂, r, h₁, h₂, rfl⟩
      · filter_upwards [hR₀ _ _ _ _ h] with j h x₀ y₀ ex ey
        obtain ⟨ρ₀, hρ₀, e⟩ := h x₀ y₀ ex ey
        exact ⟨ρ₀, .inl hρ₀, e⟩
      · filter_upwards [eventually_exists_map_eq hL p, hG G₁, eventually_exists_map_eq hL q,
          hG G₂, eventually_exists_map_eq hL r] with j ⟨p₀, ep⟩ ⟨a₁, e₁⟩ ⟨q₀, eq⟩ ⟨a₂, e₂⟩
            ⟨r₀, er⟩ x₀ y₀ ex ey
        subst ep e₁ eq e₂ er ex ey
        refine ⟨_, .inr ⟨p₀, a₁, q₀, a₂, r₀, (hc j).isDiag_of_map (hfs j) ?_,
          (hc j).isDiag_of_map (hfs j) ?_, rfl⟩, ?_⟩
        · simpa [relabelLayer, (hc j).dom_eq, (hc j).cod_eq] using h₁
        · simpa [relabelLayer, (hc j).dom_eq, (hc j).cod_eq] using h₂
        · simp [relabelLayer, (hc j).dom_eq, (hc j).cod_eq]
    filter_upwards [hρ', eventually_exists_map_eq hL u, eventually_exists_map_eq hL v,
      eventually_exists_map_eq hL x', eventually_exists_map_eq hL y',
      eventually_exists_mem_cells hfs hL hG hc hρ, eventually_exists_mem_cells hfs hL hG hc hα,
      eventually_exists_mem_cells hfs hL hG hc hβ]
      with j hj ⟨u₀, eu⟩ ⟨v₀, ev⟩ ⟨x₁, ex₁⟩ ⟨y₁, ey₁⟩ hρc hαc hβc x₀ y₀ ex ey
    subst eu ev ex₁ ey₁
    obtain ⟨ρ₀, hρ₀, eρ⟩ := hj _ _ rfl rfl
    obtain ⟨ρ₁, hρ₁, eρ₁⟩ := hρc x₁ y₁ rfl rfl
    obtain rfl : ρ₁ = ρ₀ := relabel_injective (hfs j) (hgs j) (eρ₁.trans eρ.symm)
    obtain ⟨α₀, hα₀, eα⟩ := hαc x₀ (u₀ ++ x₁ ++ v₀) ex (by simp)
    obtain ⟨β₀, hβ₀, eβ⟩ := hβc (u₀ ++ y₁ ++ v₀) y₀ (by simp) ey
    rw [(hc j).wordAct_map] at hρ₀ hρ₁
    exact ⟨_, Submodule.subset_span ⟨u₀, v₀, x₁, y₁, ρ₁, α₀, β₀, hρ₀, hρ₁, hα₀, hβ₀, rfl⟩,
      by rw [map_mul, map_mul, relabel_whisk, eα, eρ, eβ]⟩
  | zero => exact .of_forall fun j x₀ y₀ _ _ => ⟨0, zero_mem _, map_zero _⟩
  | add m m' _ _ ih ih' =>
    filter_upwards [ih, ih'] with j h h' x₀ y₀ ex ey
    obtain ⟨m₀, hm₀, e⟩ := h x₀ y₀ ex ey
    obtain ⟨m₀', hm₀', e'⟩ := h' x₀ y₀ ex ey
    exact ⟨m₀ + m₀', add_mem hm₀ hm₀', by rw [map_add, e, e']⟩
  | smul c m _ ih =>
    filter_upwards [ih] with j h x₀ y₀ ex ey
    obtain ⟨m₀, hm₀, e⟩ := h x₀ y₀ ex ey
    exact ⟨c • m₀, Submodule.smul_mem _ c hm₀, by rw [map_smul, e]⟩

end Exhaustion

end PresentedBicategory
