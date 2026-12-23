/-
Tests for linear 2-categories given by generators and relations.
-/
import Canon.Bicategory.Presented
import Canon.Lemmas.Bicategory.PresentedCharacter

/-!
# Tests for linear 2-categories given by generators and relations

* Objects are the elements of `X`, 1-morphisms are words, composed by concatenation, and the
  bicategory is strict.
* The given relations hold, and so does the interchange law.
* Without generating 2-morphisms the 2-morphisms are the scalar multiples of identities.
* A rank-one model (a scalar for every generator, satisfying the relations) gives multiplicative
  linear forms on the 2-morphisms; in particular, without relations no diagram is zero.
-/

namespace PresentedBicategory.Sanity

universe u₁ u₂ u₃ u₄

open CategoryTheory Bicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

/-- The objects are the elements of `X`, each exactly once. -/
theorem as_bijective :
    Function.Bijective (as : PresentedBicategory k act reg dom cod R → X) :=
  ⟨fun a b h => show mk a.as = mk b.as from congrArg mk h, fun x => ⟨mk x, rfl⟩⟩

/-- A 1-morphism is determined by its word. -/
theorem hom_val_injective (a b : PresentedBicategory k act reg dom cod R) :
    Function.Injective (fun f : a ⟶ b => f.1) :=
  fun _ _ h => Subtype.ext h

/-- The words of the 1-morphisms from `a` to `b` are the words that carry `a` to `b`. -/
theorem exists_hom_val_eq_iff (a b : PresentedBicategory k act reg dom cod R) (w : List L) :
    (∃ f : a ⟶ b, f.1 = w) ↔ wordAct act w a.as = b.as :=
  ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun hw => ⟨homMk w hw, rfl⟩⟩

/-- A word acts letter by letter, the last letter first. -/
theorem wordAct_pair (l l' : L) (a : X) : wordAct act [l, l'] a = act l (act l' a) := rfl

/-- The composite of two 1-morphisms is the word of the second followed by the word of the
first, and the identity is the empty word. -/
theorem comp_val_eq {a b c : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = g.1 ++ f.1 ∧ (𝟙 a : a ⟶ a).1 = [] :=
  ⟨rfl, rfl⟩

/-- Composition of 1-morphisms is strictly associative and unital, and the associator is the
identity 2-morphism. -/
theorem comp_assoc_eq {a b c d : PresentedBicategory k act reg dom cod R} (f : a ⟶ b)
    (g : b ⟶ c) (h : c ⟶ d) :
    ∃ e : (f ≫ g) ≫ h = f ≫ g ≫ h, (α_ f g h).hom = eqToHom e ∧ 𝟙 a ≫ f = f ∧ f ≫ 𝟙 b = f :=
  ⟨comp_assoc' f g h, rfl, id_comp' f, comp_id' f⟩

/-- The interchange law: two 2-morphisms side by side may be applied in either order. -/
theorem whisker_exchange_eq {a b c : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) : f ◁ θ ≫ η ▷ i = η ▷ h ≫ g ◁ θ :=
  whisker_exchange η θ

/-- A given relation holds: its class is zero. -/
theorem cell_eq_zero_of_mem {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    {ρ : PreCell k L G} (hρ : ρ ∈ R a.as f.1 g.1)
    (hc : ρ ∈ cells k act reg dom cod a.as f.1 g.1) : cell f g ρ hc = 0 :=
  cell_eq_zero_iff.2 (mem_ideal_of_mem hρ hc)

/-- Without generating 2-morphisms every span of diagrams from a word to itself is a scalar
multiple of the empty diagram, and there is no diagram between distinct words. -/
theorem mem_cells_of_isEmpty [IsEmpty G] {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) : (x = y ∧ ∃ r : k, m = r • 1) ∨ m = 0 := by
  by_cases hxy : x = y
  · refine Or.inl ⟨hxy, ?_⟩
    refine Submodule.span_induction (p := fun m _ => ∃ r : k, m = r • 1) ?_ ⟨0, by simp⟩ ?_ ?_ hm
    · rintro _ ⟨d, -, rfl⟩
      cases d with
      | nil => exact ⟨1, by simp⟩
      | cons l _ => exact (IsEmpty.false l.2.1).elim
    · rintro _ _ _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
      exact ⟨r + s, (add_smul r s 1).symm⟩
    · rintro c _ _ ⟨r, rfl⟩
      exact ⟨c * r, (mul_smul c r 1).symm⟩
  · refine Or.inr ?_
    have h0 : cells k act reg dom cod a x y = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨d, hd, rfl⟩
      cases d with
      | nil => exact absurd (isDiag_nil_iff.1 hd) hxy
      | cons l _ => exact (IsEmpty.false l.2.1).elim
    rw [h0] at hm
    exact (Submodule.mem_bot k).1 hm

/-- Without generating 2-morphisms, every 2-morphism from a 1-morphism to itself is a scalar
multiple of the identity. -/
theorem eq_smul_id_of_isEmpty [IsEmpty G] {a b : PresentedBicategory k act reg dom cod R}
    {f : a ⟶ b} (η : f ⟶ f) : ∃ r : k, η = r • 𝟙 f := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  rcases mem_cells_of_isEmpty hm with ⟨-, r, rfl⟩ | rfl
  · exact ⟨r, rfl⟩
  · exact ⟨0, by rw [zero_smul]; rfl⟩

/-- Without generating 2-morphisms, there is no non-zero 2-morphism between distinct
1-morphisms. -/
theorem eq_zero_of_isEmpty [IsEmpty G] {a b : PresentedBicategory k act reg dom cod R}
    {f g : a ⟶ b} (hfg : f ≠ g) (η : f ⟶ g) : η = 0 := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  rcases mem_cells_of_isEmpty hm with ⟨h, -⟩ | rfl
  · exact absurd (Subtype.ext h) hfg
  · rfl

/-- **Rank-one models.** Let `S` be a set of objects and `val g` a scalar for every generating
2-morphism, such that every relation between words supported in `S` has scalar zero. Then there
are linear forms on the 2-morphisms that are multiplicative for vertical composition, send the
identity of a supported 1-morphism to `1`, and send the class of a single layer between
supported words to the scalar of its generator. -/
theorem exists_multiplicative (S : Set X) (val : G → k)
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y → Supported act S b x →
      Supported act S b y → charHom act dom cod S val b ρ = 0) :
    ∃ ev : ∀ {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b), (f ⟶ g) →ₗ[k] k,
      (∀ {a b : PresentedBicategory k act reg dom cod R} {f g h : a ⟶ b} (η : f ⟶ g)
        (θ : g ⟶ h), ev f h (η ≫ θ) = ev f g η * ev g h θ) ∧
      (∀ {a b : PresentedBicategory k act reg dom cod R} (f : a ⟶ b),
        Supported act S a.as f.1 → ev f f (𝟙 f) = 1) ∧
      ∀ {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b) (l : Layer L G)
        (hl : IsDiag act reg dom cod a.as f.1 g.1 [l]),
        Supported act S a.as f.1 → Supported act S a.as g.1 →
          ev f g (cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl)) = val l.2.1 :=
  ⟨fun f g => character hR f g, fun η θ => character_comp hR η θ,
    fun _ hf => character_id hR hf, fun _ _ _ hl hf hg => character_cell_ι hR hf hg hl⟩

/-- Without relations, no single layer between words is zero, over a non-trivial ring: the
2-category is freely generated. -/
theorem cell_ι_ne_zero_of_empty [Nontrivial k]
    {a b : PresentedBicategory k act reg dom cod fun _ _ _ => ∅} (f g : a ⟶ b) (l : Layer L G)
    (hl : IsDiag act reg dom cod a.as f.1 g.1 [l]) :
    cell f g (FreeAlgebra.ι k l) (ι_mem_cells hl) ≠ 0 := by
  obtain ⟨ev, -, -, hev⟩ := exists_multiplicative (k := k) (act := act) (reg := reg) (dom := dom)
    (cod := cod) (R := fun _ _ _ => ∅) Set.univ (fun _ => 1) (fun _ _ _ _ h => h.elim)
  intro h
  have h1 := hev f g l hl (supported_univ _ _) (supported_univ _ _)
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Without relations, a single layer from a 1-morphism to itself is not the identity, over a
non-trivial ring. -/
theorem cell_ι_ne_id_of_empty [Nontrivial k]
    {a b : PresentedBicategory k act reg dom cod fun _ _ _ => ∅} (f : a ⟶ b) (l : Layer L G)
    (hl : IsDiag act reg dom cod a.as f.1 f.1 [l]) :
    cell f f (FreeAlgebra.ι k l) (ι_mem_cells hl) ≠ 𝟙 f := by
  obtain ⟨ev, -, hid, hev⟩ := exists_multiplicative (k := k) (act := act) (reg := reg)
    (dom := dom) (cod := cod) (R := fun _ _ _ => ∅) Set.univ (fun _ => 0) (fun _ _ _ _ h => h.elim)
  intro h
  have h1 := hev f f l hl (supported_univ _ _) (supported_univ _ _)
  rw [h, hid f (supported_univ _ _)] at h1
  exact one_ne_zero h1

end PresentedBicategory.Sanity
