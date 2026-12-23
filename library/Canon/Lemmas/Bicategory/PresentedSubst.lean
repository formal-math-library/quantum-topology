/-
Substitution of generators between 2-categories given by generators and relations.
-/
import Canon.Bicategory.Presented
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.Isomorphism

/-!
# Substitution functors between presented 2-categories

Two presentations with the same objects and letters, but different generating 2-morphisms and
relations, give 2-categories with the same objects and 1-morphisms. An assignment `θ` of a span
of diagrams of the second presentation to every generating 2-morphism of the first, between the
right words, extends to an algebra map `PresentedBicategory.subst θ` on spans of diagrams. If it
sends the relations of the first presentation to relations of the second, it induces a strict
2-functor `PresentedBicategory.substFunctor`, the identity on objects and on 1-morphisms. Two
such assignments whose composites fix every generator up to relations give mutually inverse
2-functors, hence isomorphisms of 2-categories
(`PresentedBicategory.substFunctor_isIsomorphism`).
-/

universe u₁ u₂ u₃ u₃' u₄

open CategoryTheory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {G' : Type u₃'}
variable {k : Type u₄} [CommRing k]

/-- The algebra map on spans of diagrams that replaces every generator `g` by the span `θ g`
of diagrams in other generators, keeping the words on both sides of it. -/
def subst (θ : G → PreCell k L G') : PreCell k L G →ₐ[k] PreCell k L G' :=
  FreeAlgebra.lift k fun l => whisk k l.1 l.2.2 (θ l.2.1)

/-- Substitution on a layer. -/
@[simp]
theorem subst_ι (θ : G → PreCell k L G') (l : Layer L G) :
    subst θ (FreeAlgebra.ι k l) = whisk k l.1 l.2.2 (θ l.2.1) := by
  simp [subst]

/-- Substitution commutes with writing words on both sides. -/
theorem subst_whisk (θ : G → PreCell k L G') (u v : List L) (m : PreCell k L G) :
    subst θ (whisk k u v m) = whisk k u v (subst θ m) := by
  have h : (subst θ).comp (whisk k u v) = (whisk k u v).comp (subst θ) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [whisk_whisk]
  exact DFunLike.congr_fun h m

/-- Substituting generators by themselves does nothing. -/
theorem subst_ι_self (m : PreCell k L G) :
    subst (fun g => FreeAlgebra.ι k (([] : List L), g, ([] : List L))) m = m := by
  have h : subst (fun g => FreeAlgebra.ι k (([] : List L), g, ([] : List L))) =
      AlgHom.id k (PreCell k L G) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp
  rw [h]
  rfl

section Cells

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {reg' : G' → X} {dom' cod' : G' → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}
variable {R' : X → List L → List L → Set (PreCell k L G')}
variable {θ : G → PreCell k L G'}

/-- Substitution maps a diagram to a span of diagrams between the same words, when every
generator is replaced by a span of diagrams between its two words. -/
theorem subst_prod_mem_cells
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    {a : X} {x y : List L} {d : List (Layer L G)} (hd : IsDiag act reg dom cod a x y d) :
    subst θ ((d.map (FreeAlgebra.ι k)).prod) ∈ cells k act reg' dom' cod' a x y := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    simpa using one_mem_cells (k := k) (act := act) (reg := reg') (dom := dom') (cod := cod') a x
  | cons l d ih =>
    obtain ⟨h1, -, h3, h4⟩ := hd
    rw [List.map_cons, List.prod_cons, map_mul, subst_ι]
    refine mul_mem_cells ?_ (ih h4)
    subst h3
    have h5 := hθ l.2.1
    rw [h1] at h5
    exact whisk_mem_cells l.1 l.2.2 h5

/-- Substitution maps spans of diagrams to spans of diagrams between the same words. -/
theorem subst_mem_cells
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    subst θ m ∈ cells k act reg' dom' cod' a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact subst_prod_mem_cells hθ hd
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- Substitution maps interchange elements to relations: the interchange law holds for the
spans of diagrams that replace the generators. -/
theorem subst_exch_mem_ideal
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    {a : X} {x y : List L} {ρ : PreCell k L G} (hρ : ρ ∈ exch k act reg dom cod a x y) :
    subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y := by
  obtain ⟨p, g, q, g', r, ⟨h1, -, h3, h4, -, -, h7⟩, -, rfl⟩ := hρ
  rw [isDiag_nil_iff] at h7
  dsimp only at h1 h3 h4 h7
  have hg' : whisk k [] r (θ g') ∈ cells k act reg' dom' cod' a (dom g' ++ r) (cod g' ++ r) := by
    have h5 := hθ g'
    rw [h4] at h5
    exact whisk_right_mem_cells r rfl h5
  have hg : whisk k p q (θ g) ∈ cells k act reg' dom' cod' (wordAct act (dom g' ++ r) a)
      (p ++ dom g ++ q) (p ++ cod g ++ q) := by
    have h5 := hθ g
    rw [h1, List.append_assoc, wordAct_append] at h5
    exact whisk_mem_cells p q h5
  have key := exchange_mem_ideal (R := R') hg' hg
  rw [whisk_whisk, whisk_whisk, whisk_whisk, whisk_whisk] at key
  subst h3 h7
  rw [map_sub, map_mul, map_mul, subst_ι, subst_ι, subst_ι, subst_ι]
  simpa only [List.append_assoc, List.nil_append, List.append_nil] using key

/-- Substitution maps relations to relations, when it does so for the given relations. -/
theorem subst_mem_ideal
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y)
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y) :
    subst θ m ∈ ideal k act reg' dom' cod' R' a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, subst_whisk]
    have hρ' : subst θ ρ ∈ ideal k act reg' dom' cod' R' (wordAct act v a) x' y' := by
      rcases hρR with hρR | hρR
      · exact hR _ _ _ _ hρR hρ
      · exact subst_exch_mem_ideal hθ hρR
    exact mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (subst_mem_cells hθ hα) (whisk_mem_ideal u v hρ'))
      (subst_mem_cells hθ hβ)
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- A double substitution that fixes every generator up to relations fixes every span of
diagrams up to relations. -/
theorem subst_subst_sub_mem_ideal {θ' : G' → PreCell k L G}
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hθ' : ∀ g', θ' g' ∈ cells k act reg dom cod (reg' g') (dom' g') (cod' g'))
    (h : ∀ g, subst θ' (θ g) - FreeAlgebra.ι k (([] : List L), g, ([] : List L)) ∈
      ideal k act reg dom cod R (reg g) (dom g) (cod g))
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    subst θ' (subst θ m) - m ∈ ideal k act reg dom cod R a x y := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil => simp
    | cons l d ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hd
      have hl : IsDiag act reg dom cod a x (l.1 ++ cod l.2.1 ++ l.2.2) [l] :=
        ⟨h1, h2, h3, isDiag_nil _ _⟩
      have e1 : subst θ' (subst θ (FreeAlgebra.ι k l)) - FreeAlgebra.ι k l ∈
          ideal k act reg dom cod R a x (l.1 ++ cod l.2.1 ++ l.2.2) := by
        have h5 := h l.2.1
        rw [h1] at h5
        have h6 := whisk_mem_ideal l.1 l.2.2 h5
        rw [map_sub, whisk_ι] at h6
        rw [subst_ι, subst_whisk, h3]
        simpa using h6
      have e2 := ih h4
      have hc1 : subst θ' (subst θ ((d.map (FreeAlgebra.ι k)).prod)) ∈
          cells k act reg dom cod a (l.1 ++ cod l.2.1 ++ l.2.2) y :=
        subst_mem_cells hθ' (subst_mem_cells hθ (prod_mem_cells h4))
      have hc2 : FreeAlgebra.ι k l ∈ cells k act reg dom cod a x (l.1 ++ cod l.2.1 ++ l.2.2) :=
        ι_mem_cells hl
      have key : subst θ' (subst θ ((List.map (FreeAlgebra.ι k) (l :: d)).prod)) -
            (List.map (FreeAlgebra.ι k) (l :: d)).prod =
          (subst θ' (subst θ (FreeAlgebra.ι k l)) - FreeAlgebra.ι k l) *
              subst θ' (subst θ ((d.map (FreeAlgebra.ι k)).prod)) +
            FreeAlgebra.ι k l * (subst θ' (subst θ ((d.map (FreeAlgebra.ι k)).prod)) -
              (d.map (FreeAlgebra.ι k)).prod) := by
        rw [List.map_cons, List.prod_cons, map_mul, map_mul]
        noncomm_ring
      rw [key]
      exact add_mem (mul_mem_ideal_of_mem_cells e1 hc1) (mul_mem_ideal_of_mem_cells' hc2 e2)
  | zero => simp
  | add m m' _ _ ih ih' =>
    have e := add_mem ih ih'
    have key : subst θ' (subst θ (m + m')) - (m + m') =
        subst θ' (subst θ m) - m + (subst θ' (subst θ m') - m') := by
      rw [map_add, map_add]
      abel
    rw [key]
    exact e
  | smul c m _ ih =>
    have e := Submodule.smul_mem _ c ih
    have key : subst θ' (subst θ (c • m)) - c • m = c • (subst θ' (subst θ m) - m) := by
      rw [map_smul, map_smul, smul_sub]
    rw [key]
    exact e

end Cells

section Degrees

variable {gdeg : G → ℤ} {gdeg' : G' → ℤ} {θ : G → PreCell k L G'}

/-- Substitution preserves degrees, when every generator is replaced by a homogeneous span of
diagrams of its degree. -/
theorem subst_mem_homogeneousPart
    (hdeg : ∀ g, θ g ∈ PreCell.homogeneousPart k gdeg' (gdeg g)) {m : PreCell k L G} {n : ℤ}
    (hm : m ∈ PreCell.homogeneousPart k gdeg n) :
    subst θ m ∈ PreCell.homogeneousPart k gdeg' n := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    induction d with
    | nil => simpa using one_mem_homogeneousPart (k := k) (gdeg := gdeg')
    | cons l d ih =>
      rw [List.map_cons, List.prod_cons, map_mul, subst_ι, layersDeg_cons]
      exact mul_mem_homogeneousPart (whisk_mem_homogeneousPart _ _ (hdeg l.2.1)) ih
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end Degrees

section Functor

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {reg' : G' → X} {dom' cod' : G' → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}
variable {R' : X → List L → List L → Set (PreCell k L G')}

/-- The linear map on 2-morphisms between two words induced by a substitution of generators
that respects words and relations. -/
def Hom₂.substMap (θ : G → PreCell k L G')
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y) (a : X) (x y : List L) :
    Hom₂ k act reg dom cod R a x y →ₗ[k] Hom₂ k act reg' dom' cod' R' a x y :=
  Submodule.mapQ _ _
    ((subst θ).toLinearMap.restrict fun _ hm => subst_mem_cells hθ hm)
    fun _ hm => subst_mem_ideal hθ hR hm

/-- The induced map preserves identity 2-morphisms. -/
theorem Hom₂.substMap_one (θ : G → PreCell k L G')
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y) (a : X) (x : List L) :
    Hom₂.substMap θ hθ hR a x x (Hom₂.one R a x) = Hom₂.one R' a x :=
  Hom₂.mk_congr (map_one (subst θ))

/-- The induced map preserves vertical composition. -/
theorem Hom₂.substMap_comp (θ : G → PreCell k L G')
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y) {a : X} {x y z : List L}
    (f : Hom₂ k act reg dom cod R a x y) (g : Hom₂ k act reg dom cod R a y z) :
    Hom₂.substMap θ hθ hR a x z (Hom₂.comp f g) =
      Hom₂.comp (Hom₂.substMap θ hθ hR a x y f) (Hom₂.substMap θ hθ hR a y z g) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
  exact Hom₂.mk_congr (map_mul (subst θ) m n)

/-- The induced map commutes with whiskering. -/
theorem Hom₂.substMap_whisker (θ : G → PreCell k L G')
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y) {a b : X} {x y x' y' : List L}
    (u v : List L) (hb : wordAct act v a = b) (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y')
    (f : Hom₂ k act reg dom cod R b x y) :
    Hom₂.substMap θ hθ hR a x' y' (Hom₂.whisker u v hb hx hy f) =
      Hom₂.whisker u v hb hx hy (Hom₂.substMap θ hθ hR b x y f) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact Hom₂.mk_congr (subst_whisk θ u v m)

/-- The strict 2-functor between two presented 2-categories with the same objects and letters
induced by a substitution of generators that respects words and relations. It is the identity
on objects and on the words of 1-morphisms, and sends the class of a span of diagrams to the
class of its substitution. -/
def substFunctor (θ : G → PreCell k L G')
    (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y) :
    StrictPseudofunctor (PresentedBicategory k act reg dom cod R)
      (PresentedBicategory k act reg' dom' cod' R') :=
  StrictPseudofunctor.mk''
    { obj := fun a => mk a.as
      map := fun f => ⟨f.1, f.2⟩
      map₂ := fun {a _ f g} η => Hom₂.substMap θ hθ hR a.as f.1 g.1 η
      map₂_id := fun {a _} f => Hom₂.substMap_one θ hθ hR a.as f.1
      map₂_comp := fun η ζ => Hom₂.substMap_comp θ hθ hR η ζ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun f _ _ η => by
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact Hom₂.substMap_whisker θ hθ hR [] f.1 f.2 rfl rfl η
      map₂_whisker_right := fun η g => by
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact Hom₂.substMap_whisker θ hθ hR g.1 [] rfl (List.append_nil _) (List.append_nil _) η }

variable (θ : G → PreCell k L G')
  (hθ : ∀ g, θ g ∈ cells k act reg' dom' cod' (reg g) (dom g) (cod g))
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    subst θ ρ ∈ ideal k act reg' dom' cod' R' a x y)

/-- The substitution functor is the identity on the underlying objects. -/
@[simp]
theorem substFunctor_obj (a : PresentedBicategory k act reg dom cod R) :
    (substFunctor θ hθ hR).obj a = mk a.as :=
  rfl

/-- The substitution functor is the identity on the words of 1-morphisms. -/
@[simp]
theorem substFunctor_map_val {a b : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) :
    ((substFunctor θ hθ hR).map f).1 = f.1 :=
  rfl

/-- The substitution functor sends the class of a span of diagrams to the class of its
substitution. -/
theorem substFunctor_map₂_cell {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b)
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    (substFunctor θ hθ hR).map₂ (cell f g m hm) =
      cell ((substFunctor θ hθ hR).map f) ((substFunctor θ hθ hR).map g) (subst θ m)
        (subst_mem_cells hθ hm) :=
  rfl

/-- The substitution functor is `k`-linear on 2-morphisms. -/
theorem substFunctor_map₂_smul_add {a b : PresentedBicategory k act reg dom cod R}
    {f g : a ⟶ b} (r : k) (η ζ : f ⟶ g) :
    (substFunctor θ hθ hR).map₂ (r • η + ζ) =
      r • (substFunctor θ hθ hR).map₂ η + (substFunctor θ hθ hR).map₂ ζ :=
  ((Hom₂.substMap θ hθ hR a.as f.1 g.1).map_add (r • η) ζ).trans
    (congrArg (· + Hom₂.substMap θ hθ hR a.as f.1 g.1 ζ)
      ((Hom₂.substMap θ hθ hR a.as f.1 g.1).map_smul r η))

/-- The substitution functor preserves the degrees of 2-morphisms, when every generator is
replaced by a homogeneous span of diagrams of its degree. -/
theorem substFunctor_map₂_mem_deg {gdeg : G → ℤ} {gdeg' : G' → ℤ}
    (hh : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    (hh' : ∀ a x y ρ, ρ ∈ R' a x y → ρ ∈ cells k act reg' dom' cod' a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg' n)
    (hdeg : ∀ g, θ g ∈ PreCell.homogeneousPart k gdeg' (gdeg g))
    {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ}
    (hη : η ∈ (grading gdeg hh).deg f g n) :
    (substFunctor θ hθ hR).map₂ η ∈
      (grading gdeg' hh').deg ((substFunctor θ hθ hR).map f) ((substFunctor θ hθ hR).map g) n := by
  obtain ⟨m, hm, hmn, rfl⟩ := (mem_grading_deg_iff gdeg hh).1 hη
  exact mk_mem_grading_deg gdeg' hh' (subst_mem_cells hθ hm) (subst_mem_homogeneousPart hdeg hmn)

variable (θ' : G' → PreCell k L G)
  (hθ' : ∀ g', θ' g' ∈ cells k act reg dom cod (reg' g') (dom' g') (cod' g'))
  (hR' : ∀ a x y ρ, ρ ∈ R' a x y → ρ ∈ cells k act reg' dom' cod' a x y →
    subst θ' ρ ∈ ideal k act reg dom cod R a x y)

include hθ' hR' in

/-- If the composite of two substitutions fixes every generator up to relations, the composite
of the two substitution functors fixes every 2-morphism. -/
theorem substFunctor_map₂_map₂
    (h : ∀ g, subst θ' (θ g) - FreeAlgebra.ι k (([] : List L), g, ([] : List L)) ∈
      ideal k act reg dom cod R (reg g) (dom g) (cod g))
    {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} (η : f ⟶ g) :
    (substFunctor θ' hθ' hR').map₂ ((substFunctor θ hθ hR).map₂ η) = η := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  exact Hom₂.mk_eq_mk_iff.2 (subst_subst_sub_mem_ideal hθ hθ' h hm)

include hθ' hR' in
/-- Two substitutions of generators, each respecting words and relations, whose composites fix
every generator up to relations, induce isomorphisms of 2-categories. -/
theorem substFunctor_isIsomorphism
    (h : ∀ g, subst θ' (θ g) - FreeAlgebra.ι k (([] : List L), g, ([] : List L)) ∈
      ideal k act reg dom cod R (reg g) (dom g) (cod g))
    (h' : ∀ g', subst θ (θ' g') - FreeAlgebra.ι k (([] : List L), g', ([] : List L)) ∈
      ideal k act reg' dom' cod' R' (reg' g') (dom' g') (cod' g')) :
    (substFunctor θ hθ hR).IsIsomorphism := by
  refine ⟨⟨fun a b hab => ?_, fun b => ⟨mk b.as, rfl⟩⟩, fun a b => ⟨fun f g hfg => ?_, fun f =>
    ⟨⟨f.1, f.2⟩, rfl⟩⟩, fun a b f g => ⟨fun η ζ hηζ => ?_, fun η =>
        ⟨(substFunctor θ' hθ' hR').map₂ η,
      substFunctor_map₂_map₂ θ' hθ' hR' θ hθ hR h' η⟩⟩⟩
  · exact Subtype.ext (congrArg Subtype.val hab)
  · exact Subtype.ext (congrArg Subtype.val hfg)
  · rw [← substFunctor_map₂_map₂ θ hθ hR θ' hθ' hR' h η, hηζ,
      substFunctor_map₂_map₂ θ hθ hR θ' hθ' hR' h ζ]

end Functor

end PresentedBicategory
