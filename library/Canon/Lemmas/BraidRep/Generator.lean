import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Canon.Lemmas.BraidRep.Basic

/-!
# Finite braid group images pass from a generating object to the objects it generates

Let `V` be an object of a braided monoidal preadditive category such that every braid group
`B_n` has finite image on `V^{⊗n}`.  If the identity of an object `X` is a finite sum of
morphisms that factor through tensor powers of `V`, then every braid group `B_m` has finite image
on `X^{⊗m}`.

The proof has two parts.

* For a finite family of objects `Y j` and a decomposition `𝟙 X = ∑ j, i j ≫ p j` through them,
  the action of a braid on `X^{⊗m}` is determined by morphisms between the mixed tensor products
  `Y j₁ ⊗ (Y j₂ ⊗ ⋯)` that are composites of braidings of adjacent factors
  (`BraidRep.MixedBraid`); if there are finitely many of these, the image of `B_m` is finite.
* For `Y j = V^{⊗(a j)}` a mixed tensor product is a tensor power of `V`, and a braiding of two
  adjacent blocks is the action of a braid on this tensor power (cabling).
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section MixedBraid

variable {J : Type w} (Y : J → C)

/-- The tensor product `Y j₁ ⊗ (Y j₂ ⊗ (⋯ ⊗ 𝟙))` of the members of a family of objects listed
by `L = [j₁, j₂, …]`. -/
def tensorFam : List J → C
  | [] => 𝟙_ C
  | j :: L => Y j ⊗ tensorFam L

variable [BraidedCategory C]

/-- The braiding of the first two factors of `A ⊗ (B ⊗ T)`. -/
def braidHead (A B T : C) : A ⊗ (B ⊗ T) ≅ B ⊗ (A ⊗ T) :=
  (α_ A B T).symm ≪≫ whiskerRightIso (β_ A B) T ≪≫ α_ B A T

/-- The braiding of the first two factors, spelled out with associators. -/
theorem braidHead_hom (A B T : C) :
    (braidHead A B T).hom = (α_ A B T).inv ≫ (β_ A B).hom ▷ T ≫ (α_ B A T).hom := rfl

/-- The inverse of the braiding of the first two factors, spelled out with associators. -/
theorem braidHead_inv (A B T : C) :
    (braidHead A B T).inv = (α_ B A T).inv ≫ (β_ A B).inv ▷ T ≫ (α_ A B T).hom := by
  simp [braidHead]

/-- For two equal factors the braiding of the first two factors is `BraidRep.braidFirst`. -/
theorem braidFirst_eq_braidHead (X T : C) : braidFirst X T = braidHead X X T := rfl

/-- The braiding of the first two factors is natural in all three objects. -/
@[reassoc]
theorem braidHead_naturality {A A' B B' T T' : C} (f : A ⟶ A') (g : B ⟶ B') (t : T ⟶ T') :
    (braidHead A B T).hom ≫ (g ⊗ₘ (f ⊗ₘ t)) = (f ⊗ₘ (g ⊗ₘ t)) ≫ (braidHead A' B' T').hom := by
  simp only [braidHead_hom, Category.assoc]
  have h : (β_ A B).hom ▷ T ≫ ((g ⊗ₘ f) ⊗ₘ t) = ((f ⊗ₘ g) ⊗ₘ t) ≫ (β_ A' B').hom ▷ T' := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]
  rw [← associator_naturality, reassoc_of% h, associator_inv_naturality_assoc]

/-- The inverse of the braiding of the first two factors is natural in all three objects. -/
@[reassoc]
theorem braidHead_inv_naturality {A A' B B' T T' : C} (f : A ⟶ A') (g : B ⟶ B') (t : T ⟶ T') :
    (braidHead A B T).inv ≫ (f ⊗ₘ (g ⊗ₘ t)) = (g ⊗ₘ (f ⊗ₘ t)) ≫ (braidHead A' B' T').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, braidHead_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The isomorphisms between mixed tensor products of a family of objects that are composed of
braidings of adjacent factors and their inverses. -/
inductive MixedBraid : (L L' : List J) → (tensorFam Y L ≅ tensorFam Y L') → Prop
  | refl (L : List J) : MixedBraid L L (Iso.refl _)
  | trans {L L' L'' : List J} {f : tensorFam Y L ≅ tensorFam Y L'}
      {g : tensorFam Y L' ≅ tensorFam Y L''} :
      MixedBraid L L' f → MixedBraid L' L'' g → MixedBraid L L'' (f ≪≫ g)
  | symm {L L' : List J} {f : tensorFam Y L ≅ tensorFam Y L'} :
      MixedBraid L L' f → MixedBraid L' L f.symm
  | cons (j : J) {L L' : List J} {f : tensorFam Y L ≅ tensorFam Y L'} :
      MixedBraid L L' f → MixedBraid (j :: L) (j :: L') (whiskerLeftIso (Y j) f)
  | swap (a b : J) (L : List J) :
      MixedBraid (a :: b :: L) (b :: a :: L) (braidHead (Y a) (Y b) (tensorFam Y L))

end MixedBraid

section Sum

variable {J : Type w} {Y : J → C} {X : C}

/-- The tensor product `i j₁ ⊗ (i j₂ ⊗ ⋯)` of the morphisms `i j : X ⟶ Y j` along a list
`L = [j₁, j₂, …]` of length `m`, from `X^{⊗m}` to the mixed tensor product of the `Y j`. -/
def inclFam (i : ∀ j, X ⟶ Y j) : (L : List J) → (m : ℕ) → L.length = m →
    (tensorPow X m ⟶ tensorFam Y L)
  | [], 0, _ => 𝟙 _
  | j :: L, m + 1, h => i j ⊗ₘ inclFam i L m (Nat.succ.inj h)
  | [], _ + 1, h => absurd h (by simp)
  | _ :: _, 0, h => absurd h (by simp)

variable [Preadditive C] [MonoidalPreadditive C]

/-- The morphisms `i j₁ ⊗ (i j₂ ⊗ ⋯)` are jointly monic, also after tensoring on the left with
an object, when `𝟙 X = ∑ j, i j ≫ p j`. -/
theorem eq_of_comp_whiskerLeft_inclFam_eq [Fintype J] (i : ∀ j, X ⟶ Y j) (p : ∀ j, Y j ⟶ X)
    (hip : ∑ j, i j ≫ p j = 𝟙 X) :
    ∀ (m : ℕ) (A Z : C) (g g' : Z ⟶ A ⊗ tensorPow X m),
      (∀ (L : List J) (h : L.length = m),
        g ≫ A ◁ inclFam i L m h = g' ≫ A ◁ inclFam i L m h) → g = g'
  | 0, A, Z, g, g', H => by
    have h0 : g ≫ A ◁ 𝟙 (tensorPow X 0) = g' ≫ A ◁ 𝟙 (tensorPow X 0) := H [] rfl
    rwa [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id] at h0
  | m + 1, A, Z, g, g', H => by
    suffices hs : ∀ f f' : Z ⟶ A ⊗ (X ⊗ tensorPow X m),
        (∀ (j : J) (L : List J) (h : L.length = m),
          f ≫ A ◁ (i j ⊗ₘ inclFam i L m h) = f' ≫ A ◁ (i j ⊗ₘ inclFam i L m h)) → f = f' from
      hs g g' fun j L h => H (j :: L) (by simp [h])
    intro f f' H'
    have key : ∀ j, f ≫ (α_ A X (tensorPow X m)).inv ≫ (A ◁ i j) ▷ tensorPow X m =
        f' ≫ (α_ A X (tensorPow X m)).inv ≫ (A ◁ i j) ▷ tensorPow X m := by
      intro j
      refine eq_of_comp_whiskerLeft_inclFam_eq i p hip m (A ⊗ Y j) Z _ _ ?_
      intro L h
      have HL := H' j L h
      have e : A ◁ (i j ⊗ₘ inclFam i L m h) =
          ((α_ A X (tensorPow X m)).inv ≫ (A ◁ i j) ▷ tensorPow X m ≫
            (A ⊗ Y j) ◁ inclFam i L m h) ≫ (α_ A (Y j) (tensorFam Y L)).hom := by
        rw [tensorHom_def]
        monoidal
      rw [e] at HL
      simp only [← Category.assoc] at HL
      have HL' := (cancel_mono _).mp HL
      simpa only [Category.assoc] using HL'
    have e1 : ∀ f : Z ⟶ A ⊗ (X ⊗ tensorPow X m), f ≫ (α_ A X (tensorPow X m)).inv =
        ∑ j, (f ≫ (α_ A X (tensorPow X m)).inv ≫ (A ◁ i j) ▷ tensorPow X m) ≫
          (A ◁ p j) ▷ tensorPow X m := by
      intro f
      have e0 : ∀ j, (f ≫ (α_ A X (tensorPow X m)).inv ≫ (A ◁ i j) ▷ tensorPow X m) ≫
          (A ◁ p j) ▷ tensorPow X m =
          (f ≫ (α_ A X (tensorPow X m)).inv) ≫ (A ◁ (i j ≫ p j)) ▷ tensorPow X m := by
        intro j
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      rw [Finset.sum_congr rfl fun j _ => e0 j, ← Preadditive.comp_sum, ← sum_whiskerRight,
        ← whiskerLeft_sum, hip, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.comp_id]
    have e2 : f ≫ (α_ A X (tensorPow X m)).inv = f' ≫ (α_ A X (tensorPow X m)).inv := by
      rw [e1 f, e1 f']
      exact Finset.sum_congr rfl fun j _ => by rw [key j]
    exact (cancel_mono _).mp e2

section

omit [Preadditive C] [MonoidalPreadditive C]

variable [BraidedCategory C]

/-- An endomorphism `g` of `X^{⊗m}` is carried by braidings of the family `Y` when each composite
`g ≫ (i j₁ ⊗ (i j₂ ⊗ ⋯))` is a tensor product `i j₁' ⊗ (i j₂' ⊗ ⋯)` followed by a composite of
braidings of adjacent factors. -/
def IsMixed (i : ∀ j, X ⟶ Y j) (m : ℕ) (g : tensorPow X m ⟶ tensorPow X m) : Prop :=
  ∀ (L : List J) (h : L.length = m), ∃ (L' : List J) (h' : L'.length = m)
    (f : tensorFam Y L' ≅ tensorFam Y L), MixedBraid Y L' L f ∧
      g ≫ inclFam i L m h = inclFam i L' m h' ≫ f.hom

/-- The identity is carried by braidings of the family. -/
theorem isMixed_id (i : ∀ j, X ⟶ Y j) (m : ℕ) : IsMixed i m (𝟙 _) := fun L h =>
  ⟨L, h, Iso.refl _, MixedBraid.refl L, (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- A composite of endomorphisms carried by braidings of the family is carried by braidings of
the family. -/
theorem IsMixed.comp {i : ∀ j, X ⟶ Y j} {m : ℕ} {g g' : tensorPow X m ⟶ tensorPow X m}
    (hg : IsMixed i m g) (hg' : IsMixed i m g') : IsMixed i m (g' ≫ g) := by
  intro L h
  obtain ⟨L', h', f, hf, e⟩ := hg L h
  obtain ⟨L'', h'', f', hf', e'⟩ := hg' L' h'
  refine ⟨L'', h'', f' ≪≫ f, hf'.trans hf, ?_⟩
  rw [Category.assoc, e, ← Category.assoc, e', Category.assoc]
  rfl

/-- The generators of the braid action on `X^{⊗(n+1)}` and their inverses are carried by
braidings of the family. -/
theorem isMixed_gen (i : ∀ j, X ⟶ Y j) : ∀ (n : ℕ) (k : Fin n),
    IsMixed i (n + 1) (gen X n k).hom ∧ IsMixed i (n + 1) (gen X n k).inv
  | 0, k => k.elim0
  | n + 1, k => by
    induction k using Fin.cases with
    | zero =>
      constructor
      · intro L h
        rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
        · simp at h
        · simp at h
        · exact ⟨b :: a :: L, h, braidHead (Y b) (Y a) (tensorFam Y L), MixedBraid.swap b a L,
            braidHead_naturality (i b) (i a) (inclFam i L n _)⟩
      · intro L h
        rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
        · simp at h
        · simp at h
        · exact ⟨b :: a :: L, h, (braidHead (Y a) (Y b) (tensorFam Y L)).symm,
            (MixedBraid.swap a b L).symm,
            braidHead_inv_naturality (i a) (i b) (inclFam i L n _)⟩
    | succ k =>
      have ih := isMixed_gen i n k
      constructor
      · intro L h
        rcases L with _ | ⟨a, L⟩
        · simp at h
        · obtain ⟨L', h', f, hf, e⟩ := ih.1 L (Nat.succ.inj h)
          refine ⟨a :: L', congrArg Nat.succ h', whiskerLeftIso (Y a) f, hf.cons a, ?_⟩
          change X ◁ (gen X n k).hom ≫ (i a ⊗ₘ inclFam i L (n + 1) _) =
            (i a ⊗ₘ inclFam i L' (n + 1) _) ≫ Y a ◁ f.hom
          rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id, e]
      · intro L h
        rcases L with _ | ⟨a, L⟩
        · simp at h
        · obtain ⟨L', h', f, hf, e⟩ := ih.2 L (Nat.succ.inj h)
          refine ⟨a :: L', congrArg Nat.succ h', whiskerLeftIso (Y a) f, hf.cons a, ?_⟩
          change X ◁ (gen X n k).inv ≫ (i a ⊗ₘ inclFam i L (n + 1) _) =
            (i a ⊗ₘ inclFam i L' (n + 1) _) ≫ Y a ◁ f.hom
          rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id, e]

/-- The action of every braid on `X^{⊗m}` is carried by braidings of the family. -/
theorem isMixed_rep (i : ∀ j, X ⟶ Y j) (m : ℕ) (b : Braid.BraidGroup m) :
    IsMixed i m (rep X m b).hom := by
  cases m with
  | zero =>
    rw [rep_eq_one_of_le_one X (Nat.zero_le 1) b]
    exact isMixed_id i 0
  | succ n =>
    have hb : rep X (n + 1) b ∈ (rep X (n + 1)).range := ⟨b, rfl⟩
    rw [range_rep_succ] at hb
    generalize rep X (n + 1) b = g at hb
    induction hb using Subgroup.closure_induction_left with
    | one => exact isMixed_id i (n + 1)
    | mul_left x hx y _ ih =>
      obtain ⟨k, rfl⟩ := hx
      exact (isMixed_gen i n k).1.comp ih
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨k, rfl⟩ := hx
      exact (isMixed_gen i n k).2.comp ih

end

variable [BraidedCategory C]

/-- If the identity of `X` is a finite sum `∑ j, i j ≫ p j` of morphisms factoring through the
objects `Y j`, and between any two mixed tensor products of the `Y j` there are only finitely many
composites of braidings of adjacent factors, then the image of the braid group `B_m` in the
automorphisms of `X^{⊗m}` is finite. -/
theorem finite_range_rep_of_finite_mixedBraid [Fintype J] (i : ∀ j, X ⟶ Y j) (p : ∀ j, Y j ⟶ X)
    (hip : ∑ j, i j ≫ p j = 𝟙 X) (hfin : ∀ L L' : List J, {f | MixedBraid Y L L' f}.Finite)
    (m : ℕ) : (Set.range (rep X m)).Finite := by
  have hJ : {L : List J | L.length = m}.Finite := List.finite_length_eq J m
  have : Finite {L : List J // L.length = m} := hJ.to_subtype
  let W : ∀ L : {L : List J // L.length = m}, Set (tensorPow X m ⟶ tensorFam Y L.1) := fun L =>
    {φ | ∃ (L' : List J) (h' : L'.length = m) (f : tensorFam Y L' ≅ tensorFam Y L.1),
      MixedBraid Y L' L.1 f ∧ φ = inclFam i L' m h' ≫ f.hom}
  have hW : ∀ L, (W L).Finite := by
    intro L
    have hsub : W L ⊆ ⋃ L' : {L : List J // L.length = m},
        (fun f : tensorFam Y L'.1 ≅ tensorFam Y L.1 => inclFam i L'.1 m L'.2 ≫ f.hom) ''
          {f | MixedBraid Y L'.1 L.1 f} := by
      rintro φ ⟨L', h', f, hf, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨L', h'⟩, f, hf, rfl⟩
    exact (Set.finite_iUnion fun L' : {L : List J // L.length = m} =>
      (hfin L'.1 L.1).image _).subset hsub
  let enc : Aut (tensorPow X m) →
      ∀ L : {L : List J // L.length = m}, (tensorPow X m ⟶ tensorFam Y L.1) :=
    fun g L => g.hom ≫ inclFam i L.1 m L.2
  have hpi : (Set.univ.pi W).Finite := Set.Finite.pi fun L => hW L
  refine Set.Finite.of_finite_image (f := enc) (hpi.subset ?_) ?_
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    intro L _
    obtain ⟨L', h', f, hf, e⟩ := isMixed_rep i m b L.1 L.2
    exact ⟨L', h', f, hf, e⟩
  · intro g _ g' _ hgg'
    apply Iso.ext
    have key := eq_of_comp_whiskerLeft_inclFam_eq i p hip m (𝟙_ C) (tensorPow X m)
      (g.hom ≫ (λ_ _).inv) (g'.hom ≫ (λ_ _).inv) ?_
    · exact (cancel_mono _).mp key
    · intro L h
      have e : g.hom ≫ inclFam i L m h = g'.hom ≫ inclFam i L m h := congrFun hgg' ⟨L, h⟩
      rw [Category.assoc, Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc,
        ← Category.assoc, e]

end Sum

section Cabling

variable [BraidedCategory C]

/-- The braiding of the first two factors is natural in the third. -/
@[reassoc]
theorem braidHead_naturality_right (A B : C) {T T' : C} (t : T ⟶ T') :
    (braidHead A B T).hom ≫ B ◁ A ◁ t = A ◁ B ◁ t ≫ (braidHead A B T').hom := by
  have h := braidHead_naturality (𝟙 A) (𝟙 B) t
  simpa only [id_tensorHom] using h

/-- A strand crossing a tensor product `V ⊗ B` crosses `V` and then `B`. -/
theorem braidHead_tensor_right (V B N : C) :
    (braidHead V (V ⊗ B) N).hom ≫ (α_ V B (V ⊗ N)).hom =
      V ◁ (α_ V B N).hom ≫ (braidHead V V (B ⊗ N)).hom ≫ V ◁ (braidHead V B N).hom := by
  simp only [braidHead_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- A tensor product `V ⊗ A` crossing `D`: first `A` crosses, then `V`. -/
theorem braidHead_tensor_left (V A D N : C) :
    (braidHead (V ⊗ A) D N).hom ≫ D ◁ (α_ V A N).hom =
      (α_ V A (D ⊗ N)).hom ≫ V ◁ (braidHead A D N).hom ≫ (braidHead V D (A ⊗ N)).hom := by
  simp only [braidHead_hom, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- Crossing the unit object on the right does nothing. -/
theorem braidHead_unit_right (V N : C) :
    V ◁ (λ_ N).inv ≫ (braidHead V (𝟙_ C) N).hom ≫ (λ_ (V ⊗ N)).hom = 𝟙 (V ⊗ N) := by
  simp only [braidHead_hom, braiding_tensorUnit_right]
  monoidal

/-- The unit object crossing on the left does nothing. -/
theorem braidHead_unit_left (D N : C) :
    (λ_ (D ⊗ N)).inv ≫ (braidHead (𝟙_ C) D N).hom ≫ D ◁ (λ_ N).hom = 𝟙 (D ⊗ N) := by
  simp only [braidHead_hom, braiding_tensorUnit_left]
  monoidal

/-- The recursion for one strand crossing a block, in terms of arbitrary rebracketing
morphisms `m`, `m'`. -/
theorem strandCross_succ_aux {V B N M P : C} (m : M ⟶ B ⊗ N) (m' : B ⊗ (V ⊗ N) ⟶ P) :
    V ◁ (V ◁ m ≫ (α_ V B N).inv) ≫ (braidHead V (V ⊗ B) N).hom ≫
        (α_ V B (V ⊗ N)).hom ≫ V ◁ m' =
      (braidHead V V M).hom ≫ V ◁ (V ◁ m ≫ (braidHead V B N).hom ≫ m') := by
  rw [reassoc_of% braidHead_tensor_right V B N]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.whiskerLeft_inv_hom_assoc]
  rw [braidHead_naturality_right_assoc]

/-- The recursion for a block crossing a block, in terms of arbitrary rebracketing morphisms. -/
theorem blockCross_succ_aux {V A D N Q R S U X₀ : C} (x : X₀ ⟶ A ⊗ Q) (y : Q ⟶ D ⊗ N)
    (z : A ⊗ N ⟶ R) (w : D ⊗ R ⟶ S) (w' : S ⟶ D ⊗ R) (hw : w ≫ w' = 𝟙 _)
    (u : D ⊗ (V ⊗ R) ⟶ U) :
    (V ◁ x ≫ (α_ V A Q).inv) ≫ (V ⊗ A) ◁ y ≫ (braidHead (V ⊗ A) D N).hom ≫
        D ◁ ((α_ V A N).hom ≫ V ◁ z) ≫ u =
      V ◁ (x ≫ A ◁ y ≫ (braidHead A D N).hom ≫ D ◁ z ≫ w) ≫ V ◁ w' ≫
        (braidHead V D R).hom ≫ u := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensor_whiskerLeft,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% braidHead_tensor_left V A D N, braidHead_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc V w w', hw, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

variable (V : C)

omit [BraidedCategory C] in
/-- The isomorphism `V^{⊗a} ⊗ V^{⊗b} ≅ V^{⊗(b + a)}` that rebrackets to the right. -/
def tensorPowMul : (a b : ℕ) → (tensorPow V a ⊗ tensorPow V b ≅ tensorPow V (b + a))
  | 0, b => λ_ (tensorPow V b)
  | a + 1, b => α_ V (tensorPow V a) (tensorPow V b) ≪≫ whiskerLeftIso V (tensorPowMul a b)

/-- The isomorphisms between tensor powers of `V` that are the action of a braid. -/
inductive IsBraidIso : ∀ {n n' : ℕ}, (tensorPow V n ≅ tensorPow V n') → Prop
  | of {n : ℕ} (g : Aut (tensorPow V n)) (hg : g ∈ (rep V n).range) : IsBraidIso g

variable {V}

/-- The identity of a tensor power is the action of the trivial braid. -/
theorem IsBraidIso.refl (n : ℕ) : IsBraidIso V (Iso.refl (tensorPow V n)) :=
  .of 1 (one_mem _)

/-- A composite of actions of braids is the action of a braid. -/
theorem IsBraidIso.trans {n n' n'' : ℕ} {e : tensorPow V n ≅ tensorPow V n'}
    {e' : tensorPow V n' ≅ tensorPow V n''} (h : IsBraidIso V e) (h' : IsBraidIso V e') :
    IsBraidIso V (e ≪≫ e') := by
  cases h with
  | of g hg =>
    cases h' with
    | of g' hg' => exact .of (g' * g) (mul_mem hg' hg)

/-- The inverse of the action of a braid is the action of a braid. -/
theorem IsBraidIso.symm {n n' : ℕ} {e : tensorPow V n ≅ tensorPow V n'} (h : IsBraidIso V e) :
    IsBraidIso V e.symm := by
  cases h with
  | of g hg => exact .of g⁻¹ (inv_mem hg)

/-- Tensoring on the left with the identity of `V` carries the action of a braid on `V^{⊗n}` to
the action of a braid on `V^{⊗(n+1)}`. -/
theorem whiskerLeftIso_mem_range_rep {n : ℕ} {g : Aut (tensorPow V n)}
    (hg : g ∈ (rep V n).range) :
    (show Aut (tensorPow V (n + 1)) from whiskerLeftIso V g) ∈ (rep V (n + 1)).range := by
  let wl : Aut (tensorPow V n) →* Aut (tensorPow V (n + 1)) :=
    { toFun := fun g => whiskerLeftIso V g
      map_one' := by
        apply Iso.ext
        exact MonoidalCategory.whiskerLeft_id V (tensorPow V n)
      map_mul' := by
        intro g g'
        apply Iso.ext
        exact MonoidalCategory.whiskerLeft_comp V g'.hom g.hom }
  change wl g ∈ (rep V (n + 1)).range
  cases n with
  | zero =>
    obtain ⟨b, rfl⟩ := hg
    rw [rep_eq_one_of_le_one V (Nat.zero_le 1) b, map_one]
    exact one_mem _
  | succ k =>
    rw [range_rep_succ] at hg
    have hle : Subgroup.closure (Set.range (gen V k)) ≤ ((rep V (k + 2)).range).comap wl := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Braid.BraidGroup.σ (n := k + 2) j.succ, rep_σ V (k + 1) j.succ⟩
    exact hle hg

/-- Tensoring on the left with the identity of `V` carries the action of a braid to the action
of a braid. -/
theorem IsBraidIso.whiskerLeft {n n' : ℕ} {e : tensorPow V n ≅ tensorPow V n'}
    (h : IsBraidIso V e) :
    IsBraidIso V (show tensorPow V (n + 1) ≅ tensorPow V (n' + 1) from whiskerLeftIso V e) := by
  cases h with
  | of g hg => exact .of _ (whiskerLeftIso_mem_range_rep hg)

/-- Tensoring on the left with the identity of `V^{⊗a}` carries the action of a braid to the
action of a braid. -/
theorem IsBraidIso.tensorPowMul_conj {n n' : ℕ} {e : tensorPow V n ≅ tensorPow V n'}
    (h : IsBraidIso V e) : ∀ a : ℕ, IsBraidIso V ((tensorPowMul V a n).symm ≪≫
      whiskerLeftIso (tensorPow V a) e ≪≫ tensorPowMul V a n')
  | 0 => by
    have he : (tensorPowMul V 0 n).symm ≪≫ whiskerLeftIso (tensorPow V 0) e ≪≫
        tensorPowMul V 0 n' = e := by
      apply Iso.ext
      change (λ_ (tensorPow V n)).inv ≫ 𝟙_ C ◁ e.hom ≫ (λ_ (tensorPow V n')).hom = e.hom
      rw [id_whiskerLeft]
      simp
    rw [he]
    exact h
  | a + 1 => by
    have ih := (IsBraidIso.tensorPowMul_conj h a).whiskerLeft
    have he : (tensorPowMul V (a + 1) n).symm ≪≫ whiskerLeftIso (tensorPow V (a + 1)) e ≪≫
        tensorPowMul V (a + 1) n' = whiskerLeftIso V ((tensorPowMul V a n).symm ≪≫
          whiskerLeftIso (tensorPow V a) e ≪≫ tensorPowMul V a n') := by
      apply Iso.ext
      change (V ◁ (tensorPowMul V a n).inv ≫ (α_ V (tensorPow V a) (tensorPow V n)).inv) ≫
          (V ⊗ tensorPow V a) ◁ e.hom ≫ (α_ V (tensorPow V a) (tensorPow V n')).hom ≫
            V ◁ (tensorPowMul V a n').hom =
        V ◁ ((tensorPowMul V a n).inv ≫ tensorPow V a ◁ e.hom ≫ (tensorPowMul V a n').hom)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensor_whiskerLeft,
        Iso.inv_hom_id_assoc]
    rw [he]
    exact ih

variable (V)

/-- One strand crossing a block of `b` strands, with `c` further strands to the right: an
isomorphism `V^{⊗(c+b+1)} ≅ V^{⊗(c+1+b)}`. -/
def strandCross (c b : ℕ) : tensorPow V (c + b + 1) ≅ tensorPow V (c + 1 + b) :=
  whiskerLeftIso V (tensorPowMul V b c).symm ≪≫
    braidHead V (tensorPow V b) (tensorPow V c) ≪≫ tensorPowMul V b (c + 1)

/-- A block of `a` strands crossing a block of `b` strands, with `n` further strands to the
right: an isomorphism `V^{⊗(n+b+a)} ≅ V^{⊗(n+a+b)}`. -/
def blockCross (a b n : ℕ) : tensorPow V (n + b + a) ≅ tensorPow V (n + a + b) :=
  (tensorPowMul V a (n + b)).symm ≪≫ whiskerLeftIso (tensorPow V a) (tensorPowMul V b n).symm ≪≫
    braidHead (tensorPow V a) (tensorPow V b) (tensorPow V n) ≪≫
      whiskerLeftIso (tensorPow V b) (tensorPowMul V a n) ≪≫ tensorPowMul V b (n + a)

/-- A strand crossing no strands is the identity. -/
theorem strandCross_zero (c : ℕ) : strandCross V c 0 = Iso.refl _ := by
  apply Iso.ext
  exact braidHead_unit_right V (tensorPow V c)

/-- A strand crosses `b + 1` strands by crossing the first one and then the remaining `b`. -/
theorem strandCross_succ (c b : ℕ) : strandCross V c (b + 1) =
    braidFirst V (tensorPow V (c + b)) ≪≫ whiskerLeftIso V (strandCross V c b) := by
  apply Iso.ext
  exact strandCross_succ_aux (V := V) (tensorPowMul V b c).inv (tensorPowMul V b (c + 1)).hom

/-- An empty block crossing a block of strands is the identity. -/
theorem blockCross_zero (b n : ℕ) : blockCross V 0 b n = Iso.refl _ := by
  apply Iso.ext
  change (λ_ (tensorPow V (n + b))).inv ≫ 𝟙_ C ◁ (tensorPowMul V b n).inv ≫
      (braidHead (𝟙_ C) (tensorPow V b) (tensorPow V n)).hom ≫
        tensorPow V b ◁ (λ_ (tensorPow V n)).hom ≫ (tensorPowMul V b n).hom = 𝟙 _
  rw [id_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% braidHead_unit_left (tensorPow V b) (tensorPow V n), Iso.inv_hom_id]

/-- A block of `a + 1` strands crosses a block of `b` strands by letting its last `a` strands
cross first and then its first strand. -/
theorem blockCross_succ (a b n : ℕ) : blockCross V (a + 1) b n =
    whiskerLeftIso V (blockCross V a b n) ≪≫ strandCross V (n + a) b := by
  apply Iso.ext
  exact blockCross_succ_aux (V := V) (tensorPowMul V a (n + b)).inv (tensorPowMul V b n).inv
    (tensorPowMul V a n).hom (tensorPowMul V b (n + a)).hom (tensorPowMul V b (n + a)).inv
    (Iso.hom_inv_id _) (tensorPowMul V b (n + a + 1)).hom

variable {V}

/-- A strand crossing a block of strands is the action of a braid. -/
theorem isBraidIso_strandCross (c : ℕ) : ∀ b : ℕ, IsBraidIso V (strandCross V c b)
  | 0 => by
    rw [strandCross_zero]
    exact IsBraidIso.refl _
  | b + 1 => by
    rw [strandCross_succ]
    refine IsBraidIso.trans (.of (gen V (c + b + 1) 0) ?_) (isBraidIso_strandCross c b).whiskerLeft
    exact ⟨Braid.BraidGroup.σ (n := c + b + 2) (0 : Fin (c + b + 1)), rep_σ V (c + b + 1) 0⟩

/-- A block of strands crossing a block of strands is the action of a braid. -/
theorem isBraidIso_blockCross (b n : ℕ) : ∀ a : ℕ, IsBraidIso V (blockCross V a b n)
  | 0 => by
    rw [blockCross_zero]
    exact IsBraidIso.refl _
  | a + 1 => by
    rw [blockCross_succ]
    exact (isBraidIso_blockCross b n a).whiskerLeft.trans (isBraidIso_strandCross (n + a) b)

/-- If every braid group has finite image on the tensor powers of `V`, there are only finitely
many actions of braids between two tensor powers of `V`. -/
theorem finite_setOf_isBraidIso (hV : ∀ n, (Set.range (rep V n)).Finite) (n n' : ℕ) :
    {e : tensorPow V n ≅ tensorPow V n' | IsBraidIso V e}.Finite := by
  by_cases h : n = n'
  · subst h
    refine (hV n).subset ?_
    intro e he
    cases he with
    | of g hg => exact hg
  · have hempty : {e : tensorPow V n ≅ tensorPow V n' | IsBraidIso V e} = ∅ := by
      ext e
      refine iff_of_false (fun he => ?_) (Set.notMem_empty e)
      cases he
      exact h rfl
    rw [hempty]
    exact Set.finite_empty

omit [BraidedCategory C] in
/-- Rebracketing commutes with tensoring on the left: the step of `BraidRep.flatIso` for a
further first factor. -/
theorem flatIso_cons_aux {A T T' N N' P P' : C} (φ : T ≅ N) (φ' : T' ≅ N') (f : T ≅ T')
    (μ : A ⊗ N ≅ P) (μ' : A ⊗ N' ≅ P') :
    (whiskerLeftIso A φ ≪≫ μ).symm ≪≫ whiskerLeftIso A f ≪≫ (whiskerLeftIso A φ' ≪≫ μ') =
      μ.symm ≪≫ whiskerLeftIso A (φ.symm ≪≫ f ≪≫ φ') ≪≫ μ' := by
  apply Iso.ext
  simp

/-- Rebracketing the third factor commutes with the braiding of the first two factors: the step
of `BraidRep.flatIso` for a crossing of the first two blocks. -/
theorem flatIso_swap_aux {A B T N P Q R S : C} (φ : T ≅ N) (m₁ : P ⟶ A ⊗ R) (m₂ : R ⟶ B ⊗ N)
    (m₃ : A ⊗ N ⟶ S) (m₄ : B ⊗ S ⟶ Q) :
    (m₁ ≫ A ◁ (m₂ ≫ B ◁ φ.inv)) ≫ (braidHead A B T).hom ≫ B ◁ (A ◁ φ.hom ≫ m₃) ≫ m₄ =
      m₁ ≫ A ◁ m₂ ≫ (braidHead A B N).hom ≫ B ◁ m₃ ≫ m₄ := by
  have e : A ◁ B ◁ φ.inv ≫ A ◁ B ◁ φ.hom = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [braidHead_naturality_right_assoc, reassoc_of% e]

variable (V) {J : Type w} (a : J → ℕ)

/-- The number of tensor factors `V` in the mixed tensor product of the powers `V^{⊗(a j)}`
listed by `L`. -/
def flatLen : List J → ℕ
  | [] => 0
  | j :: L => flatLen L + a j

/-- The mixed tensor product of the powers `V^{⊗(a j)}` listed by `L` is a tensor power
of `V`. -/
def flatIso : (L : List J) →
    (tensorFam (fun j => tensorPow V (a j)) L ≅ tensorPow V (flatLen a L))
  | [] => Iso.refl _
  | j :: L => whiskerLeftIso (tensorPow V (a j)) (flatIso L) ≪≫
      tensorPowMul V (a j) (flatLen a L)

/-- A composite of braidings of adjacent blocks of a mixed tensor product of powers of `V` is the
action of a braid on a tensor power of `V`. -/
theorem isBraidIso_of_mixedBraid {L L' : List J}
    {f : tensorFam (fun j => tensorPow V (a j)) L ≅ tensorFam (fun j => tensorPow V (a j)) L'}
    (h : MixedBraid (fun j => tensorPow V (a j)) L L' f) :
    IsBraidIso V ((flatIso V a L).symm ≪≫ f ≪≫ flatIso V a L') := by
  induction h with
  | refl L =>
    have he : (flatIso V a L).symm ≪≫ Iso.refl _ ≪≫ flatIso V a L = Iso.refl _ := by
      apply Iso.ext
      simp
    rw [he]
    exact IsBraidIso.refl _
  | @trans L L' L'' f g _ _ ihf ihg =>
    have he : (flatIso V a L).symm ≪≫ (f ≪≫ g) ≪≫ flatIso V a L'' =
        ((flatIso V a L).symm ≪≫ f ≪≫ flatIso V a L') ≪≫
          ((flatIso V a L').symm ≪≫ g ≪≫ flatIso V a L'') := by
      apply Iso.ext
      simp
    rw [he]
    exact ihf.trans ihg
  | @symm L L' f _ ih =>
    have he : (flatIso V a L').symm ≪≫ f.symm ≪≫ flatIso V a L =
        ((flatIso V a L).symm ≪≫ f ≪≫ flatIso V a L').symm := by
      apply Iso.ext
      simp
    rw [he]
    exact ih.symm
  | @cons j L L' f _ ih =>
    have he := flatIso_cons_aux (A := tensorPow V (a j)) (flatIso V a L) (flatIso V a L') f
      (tensorPowMul V (a j) (flatLen a L)) (tensorPowMul V (a j) (flatLen a L'))
    exact he ▸ ih.tensorPowMul_conj (a j)
  | swap a' b' L =>
    have he : (flatIso V a (a' :: b' :: L)).symm ≪≫
        braidHead (tensorPow V (a a')) (tensorPow V (a b'))
          (tensorFam (fun j => tensorPow V (a j)) L) ≪≫ flatIso V a (b' :: a' :: L) =
        blockCross V (a a') (a b') (flatLen a L) := by
      apply Iso.ext
      exact flatIso_swap_aux (flatIso V a L) (tensorPowMul V (a a') (flatLen a L + a b')).inv
        (tensorPowMul V (a b') (flatLen a L)).inv (tensorPowMul V (a a') (flatLen a L)).hom
        (tensorPowMul V (a b') (flatLen a L + a a')).hom
    have hb := isBraidIso_blockCross (V := V) (a b') (flatLen a L) (a a')
    rw [← he] at hb
    exact hb

variable {V}

/-- If every braid group has finite image on the tensor powers of `V`, there are finitely many
composites of braidings of adjacent blocks between two mixed tensor products of powers
of `V`. -/
theorem finite_setOf_mixedBraid_tensorPow (hV : ∀ n, (Set.range (rep V n)).Finite)
    (L L' : List J) : {f | MixedBraid (fun j => tensorPow V (a j)) L L' f}.Finite := by
  refine Set.Finite.of_injOn (f := fun f => (flatIso V a L).symm ≪≫ f ≪≫ flatIso V a L')
    (t := {e | IsBraidIso V e}) (fun f hf => isBraidIso_of_mixedBraid V a hf) ?_
    (finite_setOf_isBraidIso hV _ _)
  intro f _ g _ hfg
  have h := congrArg Iso.hom hfg
  simp only [Iso.trans_hom, Iso.symm_hom] at h
  exact Iso.ext ((cancel_mono _).mp ((cancel_epi _).mp h))

/-- **Finite braid group images pass from a generating object to the objects it generates.**
Let `V` be an object of a braided monoidal preadditive category such that every braid group `B_n`
has finite image in the automorphisms of `V^{⊗n}`.  If the identity of `X` is a finite sum
`∑ j, i j ≫ p j` of morphisms factoring through tensor powers `V^{⊗(a j)}`, then every braid
group `B_n` has finite image in the automorphisms of `X^{⊗n}`. -/
theorem finite_range_rep_of_sum_eq_id [Preadditive C] [MonoidalPreadditive C] (V : C)
    (hV : ∀ n, (Set.range (rep V n)).Finite) (X : C) {J : Type w} [Fintype J] (a : J → ℕ)
    (i : ∀ j, X ⟶ tensorPow V (a j)) (p : ∀ j, tensorPow V (a j) ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X) (n : ℕ) : (Set.range (rep X n)).Finite :=
  finite_range_rep_of_finite_mixedBraid (Y := fun j => tensorPow V (a j)) i p h
    (finite_setOf_mixedBraid_tensorPow a hV) n

end Cabling

end BraidRep
