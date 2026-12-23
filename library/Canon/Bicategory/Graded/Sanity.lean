/-
Tests for graded bicategories.
-/
import Canon.Bicategory.Graded
import Canon.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.Bicategory.Examples
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.Bicategory.PowerBicat
import Canon.Lemmas.Bicategory.ShiftBicat
import Canon.Bicategory.Preadditive.Sanity
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.FurtherNotions.KacMoodyGrading
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.DFinsupp

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- Homogeneous parts of different degrees only share the zero 2-morphism. -/
theorem deg_inf_deg_eq_bot {a b : B} (f g : a ⟶ b) {m n : ℤ} (h : m ≠ n) :
    Grading.deg f g m ⊓ Grading.deg f g n = ⊥ :=
  (((GradedModule.isInternal_addSubgroup_iff _).1 (Grading.isInternal f g)).1.pairwiseDisjoint
    h).eq_bot

/-- A 2-morphism that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_deg_of_mem_deg {a b : B} {f g : a ⟶ b} {m n : ℤ} (h : m ≠ n)
    {η : f ⟶ g} (hm : η ∈ Grading.deg f g m) (hn : η ∈ Grading.deg f g n) : η = 0 := by
  have h0 : η ∈ Grading.deg f g m ⊓ Grading.deg f g n := ⟨hm, hn⟩
  rw [deg_inf_deg_eq_bot f g h] at h0
  exact h0

/-- The homogeneous parts generate the group of all 2-morphisms. -/
theorem iSup_deg_eq_top {a b : B} (f g : a ⟶ b) : ⨆ n, Grading.deg f g n = ⊤ :=
  ((GradedModule.isInternal_addSubgroup_iff _).1 (Grading.isInternal f g)).2

/-- Every 2-morphism is a finite sum of homogeneous 2-morphisms. -/
theorem exists_sum_homogeneous {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    ∃ (s : Finset ℤ) (c : ℤ → (f ⟶ g)), (∀ n, c n ∈ Grading.deg f g n) ∧ η = ∑ n ∈ s, c n := by
  classical
  obtain ⟨x, rfl⟩ := (Grading.isInternal f g).surjective η
  refine ⟨x.support, fun n => (x n : f ⟶ g), fun n => (x n).2, ?_⟩
  conv_lhs => rw [← DirectSum.sum_support_of x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _

/-- The decomposition into homogeneous 2-morphisms is unique: a finite sum of homogeneous
2-morphisms of different degrees vanishes only if every summand does. -/
theorem eq_zero_of_sum_homogeneous_eq_zero {a b : B} {f g : a ⟶ b} (s : Finset ℤ)
    (c : ℤ → (f ⟶ g)) (hc : ∀ n ∈ s, c n ∈ Grading.deg f g n) (h0 : ∑ n ∈ s, c n = 0) :
    ∀ n ∈ s, c n = 0 := by
  have h1 := ((GradedModule.isInternal_addSubgroup_iff _).1 (Grading.isInternal f g)).1
  rw [← iSupIndep_map_orderIso_iff (AddSubgroup.toIntSubmodule : AddSubgroup (f ⟶ g) ≃o _)] at h1
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 h1 s c hc h0

/-- An identity 2-morphism is homogeneous of degree `n` only for `n = 0`, unless it is zero. -/
theorem id_mem_deg_iff {a b : B} (f : a ⟶ b) (n : ℤ) :
    𝟙 f ∈ Grading.deg f f n ↔ n = 0 ∨ 𝟙 f = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (eq_zero_of_mem_deg_of_mem_deg hn h (Grading.id_mem f))
  · rintro (rfl | h)
    · exact Grading.id_mem f
    · rw [h]
      exact zero_mem _

/-- Horizontal composition adds degrees. -/
theorem hcomp_mem_deg {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} {m n : ℤ} {η : f ⟶ g} {θ : h ⟶ i}
    (hη : η ∈ Grading.deg f g m) (hθ : θ ∈ Grading.deg h i n) :
    η ▷ h ≫ g ◁ θ ∈ Grading.deg (f ≫ h) (g ≫ i) (m + n) :=
  Grading.comp_mem (Grading.whiskerRight_mem h hη) (Grading.whiskerLeft_mem g hθ)

/-- The inverse of an invertible 2-morphism of degree zero has degree zero. -/
theorem inv_mem_deg_zero {a b : B} {f g : a ⟶ b} (e : f ≅ g) (h : e.hom ∈ Grading.deg f g 0) :
    e.inv ∈ Grading.deg g f 0 :=
  Grading.inv_mem e h

/-- The inverses of the associativity and unit constraints have degree zero. -/
theorem constraints_inv_mem_deg_zero {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv ∈ Grading.deg (f ≫ g ≫ h) ((f ≫ g) ≫ h) 0 ∧
      (λ_ f).inv ∈ Grading.deg f (𝟙 a ≫ f) 0 ∧ (ρ_ f).inv ∈ Grading.deg f (f ≫ 𝟙 b) 0 :=
  ⟨Grading.associator_inv_mem f g h, Grading.leftUnitor_inv_mem f, Grading.rightUnitor_inv_mem f⟩

/-- The 2-morphism that identifies two equal 1-morphisms has degree zero. -/
theorem eqToHom_mem_deg_zero {a b : B} {f g : a ⟶ b} (h : f = g) :
    eqToHom h ∈ Grading.deg f g 0 := by
  subst h
  exact Grading.id_mem f

end General

section Strict

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The notion for strict 2-categories: in a strict locally preadditive bicategory, groups of
homogeneous 2-morphisms that decompose the groups of 2-morphisms, contain the identities in
degree zero, add degrees under vertical composition and are preserved by whiskering are the
homogeneous parts of a grading. Nothing is asked of the constraints, which are identities. -/
theorem exists_grading_of_strict [Bicategory.Strict B] [LocallyPreadditive B]
    (deg : ∀ {a b : B} (f g : a ⟶ b), ℤ → AddSubgroup (f ⟶ g))
    (isInternal : ∀ {a b : B} (f g : a ⟶ b), DirectSum.IsInternal (deg f g))
    (id_mem : ∀ {a b : B} (f : a ⟶ b), 𝟙 f ∈ deg f f 0)
    (comp_mem : ∀ {a b : B} {f g h : a ⟶ b} {m n : ℤ} {η : f ⟶ g} {θ : g ⟶ h},
      η ∈ deg f g m → θ ∈ deg g h n → η ≫ θ ∈ deg f h (m + n))
    (whiskerLeft_mem : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {n : ℤ} {η : g ⟶ h},
      η ∈ deg g h n → f ◁ η ∈ deg (f ≫ g) (f ≫ h) n)
    (whiskerRight_mem : ∀ {a b c : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (h : b ⟶ c),
      η ∈ deg f g n → η ▷ h ∈ deg (f ≫ h) (g ≫ h) n) :
    ∃ G : Grading B, ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), G.deg f g n = deg f g n := by
  have key : ∀ {a b : B} {f g : a ⟶ b} (h : f = g), eqToHom h ∈ deg f g 0 := by
    intro a b f g h
    subst h
    exact id_mem f
  refine ⟨{ deg := deg
            isInternal := isInternal
            id_mem := id_mem
            comp_mem := comp_mem
            whiskerLeft_mem := whiskerLeft_mem
            whiskerRight_mem := whiskerRight_mem
            associator_hom_mem := fun f g h => ?_
            leftUnitor_hom_mem := fun f => ?_
            rightUnitor_hom_mem := fun f => ?_ }, fun _ _ _ => rfl⟩
  · rw [Bicategory.Strict.associator_eqToIso]
    exact key (Bicategory.Strict.assoc f g h)
  · rw [Bicategory.Strict.leftUnitor_eqToIso]
    exact key (Bicategory.Strict.id_comp f)
  · rw [Bicategory.Strict.rightUnitor_eqToIso]
    exact key (Bicategory.Strict.comp_id f)

/-- The notion gives back graded additive 2-categories with translation.  For a strict
2-category with subgroups of 2-morphisms of each degree, being the homogeneous parts of a grading
that is additive with translation is the same as: each category of 1-morphisms is a graded
category, in that the subgroups decompose the groups of 2-morphisms, identities have degree zero
and composition adds degrees; horizontal composition is a graded functor, in that the horizontal
composite of 2-morphisms of degrees `m` and `n` has degree `m + n`; there are zero objects and
direct sums with homogeneous injections and projections; and every 1-morphism has a translate
by an isomorphism of each degree. -/
theorem exists_additiveWithTranslation_iff_of_strict [Bicategory.Strict B] [LocallyPreadditive B]
    (deg : ∀ {a b : B} (f g : a ⟶ b), ℤ → AddSubgroup (f ⟶ g)) :
    (∃ G : Grading B, (∀ {a b : B} (f g : a ⟶ b) (n : ℤ), G.deg f g n = deg f g n) ∧
        G.IsAdditiveWithTranslation) ↔
      (∀ {a b : B} (f g : a ⟶ b), DirectSum.IsInternal (deg f g)) ∧
      (∀ {a b : B} (f : a ⟶ b), 𝟙 f ∈ deg f f 0) ∧
      (∀ {a b : B} {f g h : a ⟶ b} {m n : ℤ} {η : f ⟶ g} {θ : g ⟶ h},
        η ∈ deg f g m → θ ∈ deg g h n → η ≫ θ ∈ deg f h (m + n)) ∧
      (∀ {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} {m n : ℤ} {η : f ⟶ g} {θ : h ⟶ i},
        η ∈ deg f g m → θ ∈ deg h i n → η ▷ h ≫ g ◁ θ ∈ deg (f ≫ h) (g ≫ i) (m + n)) ∧
      (∀ a b : B, Limits.HasZeroObject (a ⟶ b)) ∧
      (∀ {a b : B} (f g : a ⟶ b), ∃ c : Limits.BinaryBicone f g, Nonempty c.IsBilimit ∧
        (∃ s, c.inl ∈ deg f c.pt s) ∧ (∃ s, c.inr ∈ deg g c.pt s) ∧
          (∃ s, c.fst ∈ deg c.pt f s) ∧ ∃ s, c.snd ∈ deg c.pt g s) ∧
      ∀ {a b : B} (f : a ⟶ b) (m : ℤ), ∃ (g : a ⟶ b) (e : f ≅ g), e.hom ∈ deg f g m := by
  constructor
  · rintro ⟨G, hG, hA⟩
    refine ⟨fun f g => ?_, fun f => hG f f 0 ▸ G.id_mem f,
      fun {_ _ f g h m n _ _} hη hθ => hG f h (m + n) ▸
        G.comp_mem ((hG f g m).symm ▸ hη) ((hG g h n).symm ▸ hθ),
      fun {_ _ _ f g h i m n _ _} hη hθ => hG (f ≫ h) (g ≫ i) (m + n) ▸
        @hcomp_mem_deg _ _ _ G _ _ _ _ _ _ _ _ _ _ _ ((hG f g m).symm ▸ hη) ((hG h i n).symm ▸ hθ),
      hA.hasZeroObject, fun f g => ?_, fun f m => ?_⟩
    · rw [← funext (hG f g)]
      exact G.isInternal f g
    · obtain ⟨c, hc, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, s, hs⟩ := hA.exists_bicone f g
      exact ⟨c, hc, ⟨p, hG _ _ p ▸ hp⟩, ⟨q, hG _ _ q ▸ hq⟩, ⟨r, hG _ _ r ▸ hr⟩, s,
        hG _ _ s ▸ hs⟩
    · obtain ⟨g, e, he⟩ := hA.exists_translation f m
      exact ⟨g, e, hG _ _ m ▸ he⟩
  · rintro ⟨isInternal, id_mem, comp_mem, hcomp_mem, hzero, hsum, htrans⟩
    have left : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {n : ℤ} {η : g ⟶ h},
        η ∈ deg g h n → f ◁ η ∈ deg (f ≫ g) (f ≫ h) n := fun f _ _ n _ hη => by
      simpa using hcomp_mem (id_mem f) hη
    have right : ∀ {a b c : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (h : b ⟶ c),
        η ∈ deg f g n → η ▷ h ∈ deg (f ≫ h) (g ≫ h) n := fun {_ _ _ _ _ n _} h hη => by
      simpa using hcomp_mem hη (id_mem h)
    obtain ⟨G, hG⟩ := exists_grading_of_strict deg isInternal id_mem comp_mem left right
    refine ⟨G, hG,
      { hasZeroObject := hzero, exists_bicone := fun f g => ?_, exists_translation := ?_ }⟩
    · obtain ⟨c, hc, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩, s, hs⟩ := hsum f g
      exact ⟨c, hc, ⟨p, (hG _ _ p).symm ▸ hp⟩, ⟨q, (hG _ _ q).symm ▸ hq⟩,
        ⟨r, (hG _ _ r).symm ▸ hr⟩, s, (hG _ _ s).symm ▸ hs⟩
    · intro a b f m
      obtain ⟨g, e, he⟩ := htrans f m
      exact ⟨g, e, (hG _ _ m).symm ▸ he⟩

end Strict

section FormalSums

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : B}

/-- Formal direct sums of 1-morphisms: the matrices of 2-morphisms between two formal direct
sums all of whose entries are homogeneous of degree `n`. -/
def matDeg (M N : Mat_ (a ⟶ b)) (n : ℤ) : AddSubgroup (M ⟶ N) where
  carrier := {η | ∀ i j, η i j ∈ Grading.deg (M.X i) (N.X j) n}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun h h' i j => add_mem (h i j) (h' i j)
  neg_mem' := fun h i j => neg_mem (h i j)

/-- The entry of a matrix, as a homomorphism. -/
def matEntry (M N : Mat_ (a ⟶ b)) (i : M.ι) (j : N.ι) : (M ⟶ N) →+ (M.X i ⟶ N.X j) where
  toFun η := η i j
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The group of matrices of 2-morphisms between two formal direct sums of 1-morphisms is the
direct sum of its subgroups of matrices with homogeneous entries of a given degree. -/
theorem matDeg_isInternal (M N : Mat_ (a ⟶ b)) : DirectSum.IsInternal (matDeg M N) := by
  classical
  rw [GradedModule.isInternal_addSubgroup_iff]
  constructor
  · intro n
    rw [disjoint_iff_inf_le]
    intro η hη
    obtain ⟨h1, h2⟩ := hη
    rw [AddSubgroup.mem_bot]
    funext i j
    have hind := ((GradedModule.isInternal_addSubgroup_iff _).1
      (Grading.isInternal (M.X i) (N.X j))).1 n
    have h3 : η i j ∈ ⨆ m, ⨆ (_ : m ≠ n), Grading.deg (M.X i) (N.X j) m := by
      have hle : (⨆ m, ⨆ (_ : m ≠ n), matDeg M N m) ≤
          (⨆ m, ⨆ (_ : m ≠ n), Grading.deg (M.X i) (N.X j) m).comap (matEntry M N i j) :=
        iSup₂_le fun m hm θ hθ => AddSubgroup.mem_iSup_of_mem m
          (AddSubgroup.mem_iSup_of_mem hm (hθ i j))
      exact hle h2
    exact (AddSubgroup.mem_bot).1 (hind.le_bot ⟨h1 i j, h3⟩)
  · rw [eq_top_iff]
    intro η _
    choose x hx using fun i j => (Grading.isInternal (M.X i) (N.X j)).surjective (η i j)
    let S : Finset ℤ :=
      Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (x i j).support
    let θ : ℤ → (M ⟶ N) := fun n i j => ((x i j n : Grading.deg (M.X i) (N.X j) n) : M.X i ⟶ N.X j)
    have hη : η = ∑ n ∈ S, θ n := by
      funext i j
      have e1 : (∑ n ∈ S, θ n) i j = ∑ n ∈ S, θ n i j := by
        have := map_sum (matEntry M N i j) θ S
        exact this
      rw [e1, ← hx i j]
      conv_lhs => rw [← DirectSum.sum_support_of (x i j)]
      rw [map_sum]
      have hsub : (x i j).support ⊆ S := fun n hn =>
        Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩⟩
      rw [Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _
      · intro n _ hn
        have h0 : x i j n = 0 := by
          by_contra h
          exact hn (DFinsupp.mem_support_iff.2 h)
        rw [h0, map_zero, map_zero]
    rw [hη]
    exact sum_mem fun n _ => AddSubgroup.mem_iSup_of_mem n fun i j => (x i j n).2

/-- Identities of formal direct sums have degree zero. -/
theorem id_mem_matDeg (M : Mat_ (a ⟶ b)) : 𝟙 M ∈ matDeg M M 0 := by
  classical
  intro i j
  rw [Mat_.id_apply]
  split_ifs with h
  · subst h
    exact Grading.id_mem _
  · exact zero_mem _

/-- Composition of matrices of 2-morphisms adds degrees. -/
theorem comp_mem_matDeg {M N K : Mat_ (a ⟶ b)} {m n : ℤ} {η : M ⟶ N} {θ : N ⟶ K}
    (hη : η ∈ matDeg M N m) (hθ : θ ∈ matDeg N K n) : η ≫ θ ∈ matDeg M K (m + n) := by
  intro i k
  rw [Mat_.comp_apply]
  exact sum_mem fun j _ => Grading.comp_mem (hη i j) (hθ j k)

/-- Horizontal composition of matrices of 2-morphisms adds degrees. -/
theorem matCompMap_mem_matDeg {M M' : Mat_ (a ⟶ b)} {N N' : Mat_ (b ⟶ c)} {m n : ℤ}
    {η : M ⟶ M'} {θ : N ⟶ N'} (hη : η ∈ matDeg M M' m) (hθ : θ ∈ matDeg N N' n) :
    matCompMap η θ ∈ matDeg (matComp M N) (matComp M' N') (m + n) :=
  fun p q => Grading.comp_mem (Grading.whiskerRight_mem _ (hη p.1 q.1))
    (Grading.whiskerLeft_mem _ (hθ p.2 q.2))

/-- A formal direct sum of 1-morphisms is the direct sum of its summands, and the projections
and injections have degree zero. -/
theorem isoBiproductEmbedding_mem_matDeg (M : Mat_ (a ⟶ b)) (i : M.ι) :
    M.isoBiproductEmbedding.hom ≫ Limits.biproduct.π _ i ∈
        matDeg M ((Mat_.embedding (a ⟶ b)).obj (M.X i)) 0 ∧
      Limits.biproduct.ι (fun i => (Mat_.embedding (a ⟶ b)).obj (M.X i)) i ≫
          M.isoBiproductEmbedding.inv ∈
        matDeg ((Mat_.embedding (a ⟶ b)).obj (M.X i)) M 0 := by
  classical
  constructor
  · have e : M.isoBiproductEmbedding.hom ≫ Limits.biproduct.π _ i =
        (fun j _ => if h : j = i then eqToHom (congr_arg M.X h) else 0 :
          M ⟶ (Mat_.embedding (a ⟶ b)).obj (M.X i)) :=
      Limits.biproduct.lift_π _ _
    rw [e]
    intro j _
    show (if h : j = i then eqToHom (congr_arg M.X h) else 0) ∈ Grading.deg (M.X j) (M.X i) 0
    split_ifs with h
    · subst h
      exact Grading.id_mem _
    · exact zero_mem _
  · have e : Limits.biproduct.ι (fun i => (Mat_.embedding (a ⟶ b)).obj (M.X i)) i ≫
          M.isoBiproductEmbedding.inv =
        (fun _ k => if h : i = k then eqToHom (congr_arg M.X h) else 0 :
          (Mat_.embedding (a ⟶ b)).obj (M.X i) ⟶ M) :=
      Limits.biproduct.ι_desc _ _
    rw [e]
    intro _ k
    show (if h : i = k then eqToHom (congr_arg M.X h) else 0) ∈ Grading.deg (M.X i) (M.X k) 0
    split_ifs with h
    · subst h
      exact Grading.id_mem _
    · exact zero_mem _

/-- A 2-morphism, as a matrix with one entry between formal direct sums with one summand, has
the degree that it has as a 2-morphism. -/
theorem embedding_map_mem_matDeg_iff {f g : a ⟶ b} (η : f ⟶ g) (n : ℤ) :
    (Mat_.embedding (a ⟶ b)).map η ∈
        matDeg ((Mat_.embedding (a ⟶ b)).obj f) ((Mat_.embedding (a ⟶ b)).obj g) n ↔
      η ∈ Grading.deg f g n :=
  ⟨fun h => h PUnit.unit PUnit.unit, fun h _ _ => h⟩

end FormalSums

section Examples

/-- The grading concentrated in degree zero: every 2-morphism has degree zero. Every locally
preadditive bicategory is graded in this way. -/
@[instance_reducible]
def trivialGrading (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] : Grading B where
  deg _ _ n := if n = 0 then ⊤ else ⊥
  isInternal f g := by
    rw [GradedModule.isInternal_addSubgroup_iff]
    refine ⟨fun n => ?_, ?_⟩
    · beta_reduce
      by_cases hn : n = 0
      · have h : (⨆ (m : ℤ) (_ : m ≠ n), (if m = 0 then (⊤ : AddSubgroup (f ⟶ g)) else ⊥)) = ⊥ := by
          refine le_bot_iff.1 (iSup₂_le fun m hm => ?_)
          rw [if_neg (hn ▸ hm)]
        rw [h]
        exact disjoint_bot_right
      · rw [if_neg hn]
        exact disjoint_bot_left
    · exact top_unique (le_iSup_of_le 0 (by rw [if_pos rfl]))
  id_mem _ := by simp
  comp_mem {_ _ _ _ _ m n _ _} hη hθ := by
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · rw [if_pos (by omega)]
        exact AddSubgroup.mem_top _
      · rw [if_neg hn] at hθ
        rw [(AddSubgroup.mem_bot).1 hθ, Limits.comp_zero]
        exact zero_mem _
    · rw [if_neg hm] at hη
      rw [(AddSubgroup.mem_bot).1 hη, Limits.zero_comp]
      exact zero_mem _
  whiskerLeft_mem f _ _ n _ hη := by
    by_cases hn : n = 0
    · rw [if_pos hn]
      exact AddSubgroup.mem_top _
    · rw [if_neg hn] at hη
      rw [(AddSubgroup.mem_bot).1 hη, whiskerLeft_zero_eq]
      exact zero_mem _
  whiskerRight_mem {_ _ _ _ _ n _} h hη := by
    by_cases hn : n = 0
    · rw [if_pos hn]
      exact AddSubgroup.mem_top _
    · rw [if_neg hn] at hη
      rw [(AddSubgroup.mem_bot).1 hη, zero_whiskerRight_eq]
      exact zero_mem _
  associator_hom_mem _ _ _ := by simp
  leftUnitor_hom_mem _ := by simp
  rightUnitor_hom_mem _ := by simp

/-- In the grading concentrated in degree zero, the only 2-morphism of a nonzero degree is
zero. -/
theorem trivialGrading_deg (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] {a b : B} (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g) :
    η ∈ (trivialGrading B).deg f g n ↔ n = 0 ∨ η = 0 := by
  change η ∈ (if n = 0 then (⊤ : AddSubgroup (f ⟶ g)) else ⊥) ↔ _
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

variable {R : Type u} [CommRing R]

/-- The one-object bicategory of a commutative ring `R`: the 2-morphisms of its only
1-morphism are the elements of `R`. -/
theorem ringBicat_cell_bijective :
    Function.Bijective (RingBicat.cell : R → (RingBicat.one R ⟶ RingBicat.one R)) :=
  Function.bijective_id

/-- In the one-object bicategory of `R`, vertical composition is the multiplication of `R`. -/
theorem ringBicat_cell_comp (r s : R) :
    RingBicat.cell r ≫ RingBicat.cell s = RingBicat.cell (r * s) :=
  rfl

/-- In the one-object bicategory of `R`, horizontal composition is the multiplication of `R`. -/
theorem ringBicat_cell_hcomp (r s : R) :
    RingBicat.cell r ▷ RingBicat.one R ≫ RingBicat.one R ◁ RingBicat.cell s =
      RingBicat.cell (r * s) :=
  rfl

/-- The homogeneous 2-morphisms of the one-object bicategory of a graded ring are the
homogeneous elements of the ring. -/
theorem gradingOfGradedRing_deg {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ)
    [GradedRing 𝒜] (n : ℤ) (r : R) :
    RingBicat.cell r ∈ (gradingOfGradedRing 𝒜).deg (RingBicat.one R) (RingBicat.one R) n ↔
      r ∈ 𝒜 n :=
  Iff.rfl

/-- The 2-morphism `T ^ n` of the one-object bicategory of `ℤ[T, T⁻¹]` has degree `n`. -/
theorem laurentGrading_T_mem (n : ℤ) :
    RingBicat.cell (LaurentPolynomial.T n : LaurentPolynomial ℤ) ∈
      laurentGrading.deg (RingBicat.one _) (RingBicat.one _) n :=
  AddMonoidAlgebra.single_mem_grade n 1

/-- The 2-morphism `1 + T` of the one-object bicategory of `ℤ[T, T⁻¹]` is not homogeneous. -/
theorem laurentGrading_one_add_T_not_mem (n : ℤ) :
    RingBicat.cell (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ∉
      laurentGrading.deg (RingBicat.one _) (RingBicat.one _) n := by
  intro h
  have h' : (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ).coeff.support ⊆ {n} :=
    (AddMonoidAlgebra.mem_grade_iff ℤ n _).1 h
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = AddMonoidAlgebra.single 1 1 := rfl
  have c0 : (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ).coeff 0 = 1 := by
    rw [hT, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega), add_zero]
  have c1 : (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ).coeff 1 = 1 := by
    rw [hT, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega), zero_add]
  have m0 : (0 : ℤ) ∈ ({n} : Finset ℤ) := h' (Finsupp.mem_support_iff.2 (by rw [c0]; exact one_ne_zero))
  have m1 : (1 : ℤ) ∈ ({n} : Finset ℤ) := h' (Finsupp.mem_support_iff.2 (by rw [c1]; exact one_ne_zero))
  rw [Finset.mem_singleton] at m0 m1
  omega

/-- A family of subgroups all equal to the whole group of 2-morphisms is not a grading. -/
theorem not_grading_deg_eq_top :
    ¬∃ G : Grading (RingBicat ℤ), ∀ n, G.deg (RingBicat.one ℤ) (RingBicat.one ℤ) n = ⊤ := by
  rintro ⟨G, hG⟩
  have h := @deg_inf_deg_eq_bot _ _ _ G _ _ (RingBicat.one ℤ) (RingBicat.one ℤ) 0 1 (by omega)
  rw [hG, hG, inf_idem] at h
  have h1 : RingBicat.cell (1 : ℤ) ∈ (⊥ : AddSubgroup (RingBicat.one ℤ ⟶ RingBicat.one ℤ)) := by
    rw [← h]
    exact AddSubgroup.mem_top _
  exact one_ne_zero ((AddSubgroup.mem_bot).1 h1 : (1 : ℤ) = 0)

/-- No grading of the one-object bicategory of `ℤ[T, T⁻¹]` gives degree `1` to `T` and degree
`3` to `T ^ 2`: vertical composition adds degrees. -/
theorem not_grading_T_sq :
    ¬∃ G : Grading (RingBicat (LaurentPolynomial ℤ)),
      RingBicat.cell (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ∈
          G.deg (RingBicat.one _) (RingBicat.one _) 1 ∧
        RingBicat.cell (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) ∈
          G.deg (RingBicat.one _) (RingBicat.one _) 3 := by
  rintro ⟨G, h1, h3⟩
  have h2 : RingBicat.cell (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) ∈
      G.deg (RingBicat.one _) (RingBicat.one _) (1 + 1) := by
    have e : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 1 * LaurentPolynomial.T 1 := by
      rw [← LaurentPolynomial.T_add]
      rfl
    rw [e]
    exact G.comp_mem h1 h1
  have h0 := @eq_zero_of_mem_deg_of_mem_deg _ _ _ G _ _ _ _ _ _ (by omega) _ h2 h3
  have hT : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) = AddMonoidAlgebra.single 2 1 := rfl
  have c2 : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff 2 = 1 := by
    rw [hT, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have h4 : (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) = 0 := h0
  rw [h4, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at c2
  exact zero_ne_one c2

/-- Non-example: horizontal composition must be additive.  In `PowerBicat` whiskering takes powers:
it keeps identities, composites and zero, so degree zero for all 2-morphisms would do, but there is
no grading. -/
theorem isEmpty_grading_powerBicat : IsEmpty (Grading PowerBicat) := ⟨fun G => by
  have h := G.whiskerLeft_add (PowerBicat.mor 1) (PowerBicat.cell 0 1) (PowerBicat.cell 0 1)
  have h' : ((1 : ℤ) + 1) ^ 2 ^ 1 = 1 ^ 2 ^ 1 + 1 ^ 2 ^ 1 := congrArg PowerBicat.val h
  norm_num at h'⟩

/-- The 1-morphisms of the bicategory `ShiftBicat R c` are the integers. -/
theorem shiftBicat_mor_bijective (c : ℤ) :
    Function.Bijective (ShiftBicat.mor R c) :=
  ⟨fun _ _ h => congrArg ShiftBicat.Hom.n h, fun f => ⟨f.n, rfl⟩⟩

/-- In `ShiftBicat R c` the 1-morphisms `m` and `n` compose to `m + n + c`, and the identity
1-morphism is `0`. -/
theorem shiftBicat_mor_comp (c m n : ℤ) :
    ShiftBicat.mor R c m ≫ ShiftBicat.mor R c n = ShiftBicat.mor R c (m + n + c) ∧
      𝟙 (ShiftBicat.star R c) = ShiftBicat.mor R c 0 :=
  ⟨rfl, rfl⟩

/-- In `ShiftBicat R c` the 2-morphisms between any two 1-morphisms are the elements of `R`. -/
theorem shiftBicat_cell_bijective (c m n : ℤ) :
    Function.Bijective
      (ShiftBicat.cell m n : R → (ShiftBicat.mor R c m ⟶ ShiftBicat.mor R c n)) :=
  Function.bijective_id

/-- In `ShiftBicat R c` vertical composition is the multiplication of `R`. -/
theorem shiftBicat_cell_comp (c m n p : ℤ) (r s : R) :
    (ShiftBicat.cell m n r : ShiftBicat.mor R c m ⟶ ShiftBicat.mor R c n) ≫
      ShiftBicat.cell n p s = ShiftBicat.cell m p (r * s) :=
  rfl

/-- In `ShiftBicat R c` whiskering by a 1-morphism `p` carries the 2-morphism `r` from `m` to
`n` to the 2-morphism `r` between the composites with `p`. -/
theorem shiftBicat_cell_whisker (c p m n : ℤ) (r : R) :
    ShiftBicat.mor R c p ◁ (ShiftBicat.cell m n r : ShiftBicat.mor R c m ⟶ ShiftBicat.mor R c n) =
        ShiftBicat.cell (p + m + c) (p + n + c) r ∧
      (ShiftBicat.cell m n r : ShiftBicat.mor R c m ⟶ ShiftBicat.mor R c n) ▷ ShiftBicat.mor R c p =
        ShiftBicat.cell (m + p + c) (n + p + c) r :=
  ⟨rfl, rfl⟩

/-- The bicategory of shifted copies of a graded ring and its grading: the 1-morphisms are
the integers, composed by addition; the 2-morphisms between any two of them are the elements
of the ring; and the 2-morphism `r` from `m` to `n` has degree `k` exactly when `r` lies in
the piece of degree `k + m - n` of the ring. -/
theorem shiftGradingOfGradedRing_deg {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℤ → σ) [GradedRing 𝒜] :
    Function.Bijective (ShiftBicat.mor R 0) ∧
      (∀ m n : ℤ, ShiftBicat.mor R 0 m ≫ ShiftBicat.mor R 0 n = ShiftBicat.mor R 0 (m + n)) ∧
      (∀ m n : ℤ, Function.Bijective
        (ShiftBicat.cell m n : R → (ShiftBicat.mor R 0 m ⟶ ShiftBicat.mor R 0 n))) ∧
      ∀ (m n k : ℤ) (r : R), ShiftBicat.cell m n r ∈
          (shiftGradingOfGradedRing 𝒜).deg (ShiftBicat.mor R 0 m) (ShiftBicat.mor R 0 n) k ↔
        r ∈ 𝒜 (k + m - n) :=
  ⟨shiftBicat_mor_bijective 0, fun m n => congrArg (ShiftBicat.mor R 0) (add_zero (m + n)),
    fun m n => shiftBicat_cell_bijective 0 m n, fun _ _ _ _ => Iff.rfl⟩

/-- Translation: in the bicategory of shifted copies of a graded ring, any two 1-morphisms
`m` and `n` are isomorphic by a 2-morphism that is homogeneous of degree `n - m`, with
inverse of degree `m - n`. -/
theorem shiftGradingOfGradedRing_translation {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
    (𝒜 : ℤ → σ) [GradedRing 𝒜] (m n : ℤ) :
    ∃ e : ShiftBicat.mor R 0 m ≅ ShiftBicat.mor R 0 n,
      e.hom ∈ (shiftGradingOfGradedRing 𝒜).deg _ _ (n - m) ∧
        e.inv ∈ (shiftGradingOfGradedRing 𝒜).deg _ _ (m - n) := by
  refine ⟨ShiftBicat.oneIso _ _, ?_, ?_⟩
  · show (1 : R) ∈ 𝒜 (n - m + m - n)
    have e : (0 : ℤ) = n - m + m - n := by ring
    exact e ▸ (SetLike.GradedOne.one_mem : (1 : R) ∈ 𝒜 0)
  · show (1 : R) ∈ 𝒜 (m - n + n - m)
    have e : (0 : ℤ) = m - n + n - m := by ring
    exact e ▸ (SetLike.GradedOne.one_mem : (1 : R) ∈ 𝒜 0)

/-- In the bicategory of shifted copies of `ℤ[T, T⁻¹]`, the 2-morphism `T ^ j` from `m` to
`n` is homogeneous of degree `k` exactly for `k = j + n - m`. So there are nonzero
2-morphisms of nonzero degree between different 1-morphisms. -/
theorem laurentShiftGrading_T_mem_iff (j m n k : ℤ) :
    ShiftBicat.cell m n (LaurentPolynomial.T j : LaurentPolynomial ℤ) ∈
        laurentShiftGrading.deg (ShiftBicat.mor _ 0 m) (ShiftBicat.mor _ 0 n) k ↔
      k = j + n - m := by
  have h : ShiftBicat.cell m n (LaurentPolynomial.T j : LaurentPolynomial ℤ) ∈
        laurentShiftGrading.deg (ShiftBicat.mor _ 0 m) (ShiftBicat.mor _ 0 n) k ↔
      (LaurentPolynomial.T j : LaurentPolynomial ℤ) ∈ AddMonoidAlgebra.grade ℤ (k + m - n) :=
    Iff.rfl
  rw [h, LaurentPolynomial.T_mem_grade_iff]
  constructor <;> intro h' <;> omega

/-- In the bicategory of shifted copies of `ℤ[T, T⁻¹]`, the horizontal composite of `T ^ i`
from `m` to `n` and `T ^ j` from `p` to `q` is `T ^ (i + j)` from `m + p` to `n + q`, and
its degree `i + j + (n + q) - (m + p)` is the sum of the degrees `i + n - m` and
`j + q - p`. -/
theorem laurentShiftGrading_hcomp_T (i j m n p q : ℤ) :
    (ShiftBicat.cell m n (LaurentPolynomial.T i : LaurentPolynomial ℤ) :
          ShiftBicat.mor _ 0 m ⟶ ShiftBicat.mor _ 0 n) ▷ ShiftBicat.mor _ 0 p ≫
        ShiftBicat.mor _ 0 n ◁ ShiftBicat.cell p q (LaurentPolynomial.T j) =
      ShiftBicat.cell (m + p + 0) (n + q + 0) (LaurentPolynomial.T (i + j)) ∧
    ShiftBicat.cell (m + p + 0) (n + q + 0) (LaurentPolynomial.T (i + j) : LaurentPolynomial ℤ) ∈
      laurentShiftGrading.deg (ShiftBicat.mor _ 0 (m + p + 0)) (ShiftBicat.mor _ 0 (n + q + 0))
        ((i + n - m) + (j + q - p)) := by
  refine ⟨(LaurentPolynomial.T_add i j).symm, ?_⟩
  rw [laurentShiftGrading_T_mem_iff]
  ring

/-- Rouquier's 2-category of `sl₂` over a field of characteristic zero, with the weights `lam : ℤ`
as objects: the dot has degree `2` and the crossing degree `-2`, and neither has a further degree,
so that neither is zero. -/
theorem exists_grading_rouquierSl2 (k : Type*) [Field k] [CharZero k] :
    ∃ G : Grading (KacMoody.A k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
        fun _ _ => 0), ∀ lam n : ℤ,
      (KacMoody.A.dot k _ _ _ 0 lam ∈ G.deg _ _ n ↔ n = 2) ∧
        (KacMoody.A.cross k _ _ _ 0 0 lam ∈ G.deg _ _ n ↔ n = -2) :=
  FurtherNotions.KacMoody.exists_grading_sl2 k

end Examples

end CategoryTheory.Bicategory
