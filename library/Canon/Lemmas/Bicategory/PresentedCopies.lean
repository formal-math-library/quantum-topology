/-
Presented 2-categories as sums of copies of presented 2-categories with fewer objects.
-/
import Canon.Bicategory.Isomorphism
import Canon.Bicategory.Presented.Graded
import Canon.Lemmas.Bicategory.Copies
import Canon.Lemmas.Bicategory.PresentedLift

/-!
# The same diagrams over different objects

Two presentations with the same letters can have the same pieces of diagrams, but different objects
in the regions of a diagram. `PresentedBicategory.lift` puts the objects of the second presentation
into the diagrams of the first. If a map `π` of objects respects the letters and the relations in
both directions, and an index that no letter changes tells objects with the same image apart, then
the first 2-category is the sum of copies of the second, one for every value of the index.

* `PresentedBicategory.IsReplacement`: the objects of a second presentation can be put into the
  diagrams of the first.
* `PresentedBicategory.toCopies`: the 2-functor to the sum of copies.
* `PresentedBicategory.toCopies_isIsomorphism`: it is an isomorphism.
-/

universe u₁ u₁' u₂ u₃ u₃' u₄ u₅

open CategoryTheory Bicategory

namespace PresentedBicategory

variable {X : Type u₁} {X' : Type u₁'} {L : Type u₂} {G : Type u₃} {G' : Type u₃'}
variable {k : Type u₄} [CommRing k]
variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {act' : L → X' → X'} {reg' : G' → X'} {dom' cod' : G' → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}
  {R' : X' → List L → List L → Set (PreCell k L G')}
variable {γ : G → X' → G'} {γ' : G' → X → G}

/-- The lift of the product of a list of layers. -/
theorem lift_prod (a' : X') (d : List (Layer L G)) :
    lift act' γ a' ((d.map (FreeAlgebra.ι k)).prod) =
      ((d.map fun l => (l.1, γ l.2.1 (wordAct act' l.2.2 a'), l.2.2)).map
        (FreeAlgebra.ι k)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun l _ => lift_ι act' γ a' l)

/-- The layers of a diagram over `a` lie over the objects that their right words reach from `a`. -/
theorem IsDiag.reg_eq {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) : ∀ l ∈ d, reg l.2.1 = wordAct act l.2.2 a := by
  induction d generalizing x with
  | nil => simp
  | cons l d ih =>
    intro l' hl'
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact hd.1
    · exact ih hd.2.2.2 l' hl'

/-- Putting in other objects and then the old ones again changes nothing. -/
theorem lift_lift (hγ : ∀ g x', γ' (γ g x') (reg g) = g) {a : X} (a' : X') {x y : List L}
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    lift act γ' a (lift act' γ a' m) = m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [lift_prod, lift_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
    show FreeAlgebra.ι k (l.1, γ' (γ l.2.1 _) (wordAct act l.2.2 a), l.2.2) = FreeAlgebra.ι k l
    rw [← hd.reg_eq l hl, hγ]
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | smul c m _ ih => rw [map_smul, map_smul, ih]

/-- Putting in corresponding objects keeps degrees, if it does so for the pieces. -/
theorem lift_mem_homogeneousPart {gdeg : G → ℤ} {gdeg' : G' → ℤ} {P : X → X' → Prop}
    (hP : ∀ l b b', P b b' → P (act l b) (act' l b'))
    (hdeg : ∀ g x', P (reg g) x' → gdeg' (γ g x') = gdeg g) {a : X} {a' : X'} (ha : P a a')
    {x y : List L} {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) {n : ℤ}
    (hn : m ∈ PreCell.homogeneousPart k gdeg n) :
    lift act' γ a' m ∈ PreCell.homogeneousPart k gdeg' n := by
  have hPw : ∀ v : List L, P (wordAct act v a) (wordAct act' v a') := fun v => by
    induction v with
    | nil => exact ha
    | cons l v ih => exact hP l _ _ ih
  have key : ∀ m ∈ cells k act reg dom cod a x y,
      lift act' γ a' (proj k gdeg n m) ∈ PreCell.homogeneousPart k gdeg' n := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl⟩ := hm
      rw [proj_of_mem (prod_mem_homogeneousPart d)]
      split_ifs with h
      · rw [lift_prod]
        refine mem_homogeneousPart_of_eq (prod_mem_homogeneousPart _) ?_
        rw [h, layersDeg, layersDeg, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
        exact hdeg _ _ (by rw [hd.reg_eq l hl]; exact hPw _)
      · rw [map_zero]
        exact zero_mem _
    | zero => simp
    | add m m' _ _ ih ih' =>
      rw [map_add, map_add]
      exact add_mem ih ih'
    | smul c m _ ih =>
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ _ ih
  have h := key m hm
  rwa [proj_of_mem hn, if_pos rfl] at h

/-- The pieces `γ g x'` are the pieces `g` with the object `x'` of a second presentation on their
right, and with them the relations hold over all objects that `P` relates. -/
structure IsReplacement (act : L → X → X) (reg : G → X) (dom cod : G → List L)
    (R : X → List L → List L → Set (PreCell k L G)) (act' : L → X' → X') (reg' : G' → X')
    (dom' cod' : G' → List L) (R' : X' → List L → List L → Set (PreCell k L G'))
    (γ : G → X' → G') (P : X → X' → Prop) : Prop where
  /-- The object is put on the right of the piece. -/
  reg_eq : ∀ g x', reg' (γ g x') = x'
  /-- The lower word is kept. -/
  dom_eq : ∀ g x', dom' (γ g x') = dom g
  /-- The upper word is kept. -/
  cod_eq : ∀ g x', cod' (γ g x') = cod g
  /-- The two words reach the same object. -/
  target_eq : ∀ g x', wordAct act' (dom g) x' = wordAct act' (cod g) x'
  /-- The letters respect `P`. -/
  act_rel : ∀ l b b', P b b' → P (act l b) (act' l b')
  /-- Relations go to relations. -/
  map_rel : ∀ b b' x y ρ, P b b' → ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
    lift act' γ b' ρ ∈ ideal k act' reg' dom' cod' R' b' x y

namespace IsReplacement

variable {P : X → X' → Prop} (h : IsReplacement act reg dom cod R act' reg' dom' cod' R' γ P)

include h

/-- The map of 2-morphisms over objects that `P` relates. -/
def map {a : X} {a' : X'} (ha : P a a') (x y : List L) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] Hom₂ k act' reg' dom' cod' R' a' x y :=
  Submodule.mapQ _ _ ((lift act' γ a').toLinearMap.restrict fun _ hm =>
      lift_mem_cells h.reg_eq h.dom_eq h.cod_eq h.target_eq a' hm)
    fun _ hm => lift_mem_ideal h.reg_eq h.dom_eq h.cod_eq h.target_eq h.act_rel h.map_rel ha hm

/-- Words reach related objects from related objects. -/
theorem wordAct_rel {a : X} {a' : X'} (ha : P a a') (v : List L) :
    P (wordAct act v a) (wordAct act' v a') := by
  induction v with
  | nil => exact ha
  | cons l v ih => exact h.act_rel l _ _ ih

/-- Identities go to identities. -/
theorem map_one {a : X} {a' : X'} (ha : P a a') (x : List L) :
    h.map ha x x (Hom₂.one R a x) = Hom₂.one R' a' x :=
  Hom₂.mk_congr (_root_.map_one (lift act' γ a'))

/-- Vertical composites go to vertical composites. -/
theorem map_comp {a : X} {a' : X'} (ha : P a a') {x y z : List L}
    (η : Hom₂ k act reg dom cod R a x y) (θ : Hom₂ k act reg dom cod R a y z) :
    h.map ha x z (Hom₂.comp η θ) = Hom₂.comp (h.map ha x y η) (h.map ha y z θ) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk θ
  exact Hom₂.mk_congr (map_mul (lift act' γ a') m m')

/-- Words beside a 2-morphism are kept. -/
theorem map_whisker {a b : X} {a' b' : X'} (ha : P a a') (hb : P b b') {x y x' y' : List L}
    (u v : List L) (hv : wordAct act v a = b) (hv' : wordAct act' v a' = b')
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') (η : Hom₂ k act reg dom cod R b x y) :
    h.map ha x' y' (Hom₂.whisker u v hv hx hy η) =
      Hom₂.whisker u v hv' hx hy (h.map hb x y η) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  subst hv'
  exact Hom₂.mk_congr (lift_whisk act' γ a' u v m)

end IsReplacement

variable {ι : Type u₅} {π : X → X'} {n : X → ι}

/-- Words do not change an index that no letter changes. -/
theorem index_wordAct (hn : ∀ l a, n (act l a) = n a) (w : List L) (a : X) :
    n (wordAct act w a) = n a := by
  induction w with
  | nil => rfl
  | cons l w ih => exact (hn l _).trans ih

variable (h : IsReplacement act reg dom cod R act' reg' dom' cod' R' γ fun b b' => π b = b')
  (hn : ∀ l a, n (act l a) = n a)

include h in
/-- The image of the object that a word reaches. -/
theorem IsReplacement.wordAct_eq {a b : X} {w : List L} (hw : wordAct act w a = b) :
    wordAct act' w (π a) = π b := by
  rw [← h.wordAct_rel rfl w, hw]

/-- The 2-functor from a presented 2-category to the sum of copies of one with fewer objects. -/
def toCopies : StrictPseudofunctor (PresentedBicategory k act reg dom cod R)
    (Copies n fun a => (mk (π a) : PresentedBicategory k act' reg' dom' cod' R')) :=
  StrictPseudofunctor.mk''
    { obj := fun a => ⟨a.as⟩
      map := fun f => ⟨⟨f.1, h.wordAct_eq f.2⟩, by rw [← f.2, index_wordAct hn]⟩
      map₂ := fun {a _ f g} η => h.map rfl f.1 g.1 η
      map₂_id := fun f => h.map_one rfl f.1
      map₂_comp := fun η θ => h.map_comp rfl η θ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun f _ _ η => by
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact h.map_whisker rfl rfl [] f.1 f.2 (h.wordAct_eq f.2) rfl rfl η
      map₂_whisker_right := fun η g => by
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact h.map_whisker rfl rfl g.1 [] rfl rfl (List.append_nil _) (List.append_nil _) η }

/-- The 2-functor is linear on 2-morphisms. -/
theorem toCopies_map₂_smul_add {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    (r : k) (η θ : f ⟶ g) : (toCopies h hn).map₂ (r • η + θ) =
      r • (toCopies h hn).map₂ η + (toCopies h hn).map₂ θ :=
  ((h.map rfl f.1 g.1).map_add (r • η) θ).trans
    (congrArg (· + h.map rfl f.1 g.1 θ) ((h.map rfl f.1 g.1).map_smul r η))

/-- The 2-functor preserves degrees, if the pieces keep their degrees. -/
theorem toCopies_map₂_mem_deg {gdeg : G → ℤ} {gdeg' : G' → ℤ}
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    (hR' : ∀ a x y ρ, ρ ∈ R' a x y → ρ ∈ cells k act' reg' dom' cod' a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg' n)
    (hdeg : ∀ g, gdeg' (γ g (π (reg g))) = gdeg g) {a b : PresentedBicategory k act reg dom cod R}
    {f g : a ⟶ b} {η : f ⟶ g} {d : ℤ} (hη : η ∈ (grading gdeg hR).deg f g d) :
    (toCopies h hn).map₂ η ∈ (grading gdeg' hR').deg ((toCopies h hn).map f).hom
      ((toCopies h hn).map g).hom d := by
  obtain ⟨m, hm, hmd, rfl⟩ := (mem_grading_deg_iff gdeg hR).1 hη
  exact mk_mem_grading_deg gdeg' hR' _ (lift_mem_homogeneousPart h.act_rel
    (fun g x' e => e ▸ hdeg g) rfl hm hmd)

/-- If the objects can be put back, and the index tells objects with the same image apart, the
presented 2-category is isomorphic to the sum of copies. -/
theorem toCopies_isIsomorphism
    (h' : IsReplacement act' reg' dom' cod' R' act reg dom cod R γ' fun b' b => π b = b')
    (hγ : ∀ g x', γ' (γ g x') (reg g) = g) (hγ' : ∀ g' x, γ (γ' g' x) (reg' g') = g')
    (hπ : ∀ a b, n a = n b → π a = π b → a = b) : (toCopies h hn).IsIsomorphism := by
  refine ⟨⟨fun a b e => ?_, fun b => ⟨mk b.as, rfl⟩⟩, fun a b => ⟨fun f g e => ?_, fun f => ?_⟩,
    fun a b f g => ⟨fun η θ e => ?_, fun θ => ⟨h'.map rfl f.1 g.1 θ, ?_⟩⟩⟩
  · exact Subtype.ext (congrArg Copies.as e)
  · exact Subtype.ext (congrArg (fun f => f.hom.1) e)
  · refine ⟨⟨f.hom.1, hπ _ _ ?_ ?_⟩, rfl⟩
    · rw [index_wordAct hn]
      exact f.index
    · exact (h.wordAct_rel rfl f.hom.1).trans f.hom.2
  · have key : ∀ η : f ⟶ g, h'.map rfl f.1 g.1 (h.map rfl f.1 g.1 η) = η := fun η => by
      obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
      exact Hom₂.mk_congr (lift_lift hγ _ hm)
    rw [← key η, ← key θ]
    exact congrArg (h'.map rfl f.1 g.1) e
  · obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk θ
    exact Hom₂.mk_congr (lift_lift hγ' _ hm)

end PresentedBicategory
