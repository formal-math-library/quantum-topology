/-
Tests for the functors from cobordisms to their classes, for the degree of a dotted cobordism
and for the dotted cobordisms made of disks.
-/
import Canon.BarNatan.DottedKob
import Canon.BarNatan.Cob3Local.Sanity
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.DottedHandle
import Canon.Lemmas.BarNatan.DottedRelations

/-!
# Tests for the functors to `Cob³/l` and `Cob³•/l`, for degrees and for disks

The functor `Cob3.toCob3l` is universal among the functors on cobordisms, to pre-additive
categories, whose additive extension does not tell apart the formal combinations of cobordisms
related by `S`, by `T` or by `4Tu`: it is one of them, and each of them is the functor to
`Cob³/l` followed by exactly one additive functor.  Among the classes of the cobordisms the
three relations hold: a cobordism with a closed sphere goes to zero, a closed torus beside a
cobordism is a factor two, and the four-tube relation holds.  Twice a tube is the sum of its two
cuttings with a handle on one disk, twice a closed surface of genus two is zero, a closed torus
is twice the identity, which is not zero.  Followed by Khovanov's topological field theory the
functor sends the two disks to the unit and the counit and the pair of pants to the
multiplication.  The functor is not faithful, the images generate the groups of morphisms, and
the functor is the identity on smoothings.

The functor `Cob3.toDotl` sends a cobordism to the class of the dotted cobordism without dots.
Its additive extension does not tell apart formal combinations related by `S`, by `T` or by
`4Tu`, so that it is the functor to `Cob³/l` followed by exactly one additive functor from
`Cob³/l` to `Cob³•/l`.  A handle on a component is twice a dot on it, two handles are four times
two dots, which is zero, a tube is the sum of the two pairs of disks of which one carries a dot,
and the three relations hold among the images.  A closed torus beside a cobordism is twice a
closed sphere with one dot beside it, and that sphere may be deleted; a closed torus is twice
the identity, which is zero only when `2 = 0` in the ring of coefficients; the closed surfaces
of genus two and three go to zero.  The functor does not collapse: over a ring that is not zero
the images of the identities of the smoothings without boundary points and the image of a disk
are not zero.

The degree of a dotted cobordism: a disk has degree `1` and a disk with one dot degree `-1`, the
degrees of `v₊` and `v₋`; every dot lowers the degree by `2`, on a closed component and on a
component with boundary, the component being counted once however many boundary circles it has;
the two sides of each of the four local relations have the same degree.

A dotted cobordism is made of disks with at most one dot when it is a disk, a disk with one dot,
disks capping loops, the curtains over the arcs of a smoothing or a saddle; it is not when a
component has two dots, is an annulus, has a handle or is closed.
-/

namespace BarNatan

namespace DottedKobSanity

open CategoryTheory Cob3Sanity

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The cobordism `C` with `d` dots on each of its components that meet the boundary. -/
def dotted (C : Cobordism O O') (d : ℕ) : DottedCobordism O O' where
  rel := C.rel
  decRel := C.decRel
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := C.genus
  genus_congr := C.genus_congr
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := C.closed.map fun g => (g, 0)

/-- The closed connected surface of genus `g` with `d` dots, as a dotted cobordism from the empty
smoothing to itself. -/
def closedDotted (g d : ℕ) : DottedCobordism (loops 0) (loops 0) :=
  (DottedCobordism.id (loops 0)).addClosed g d

/-! ### The functor from `Cob³` to `Cob³/l` -/

/-- An additive functor on the formal combinations of cobordisms is the additive extension of
its restriction to the cobordisms. -/
theorem eq_lift_embedding_comp {D : Type 1} [Category.{0} D] [Preadditive D]
    (F : Free ℤ (Cob3 k) ⥤ D) [F.Additive] :
    F = Free.lift ℤ (Free.embedding ℤ (Cob3 k) ⋙ F) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  have key : ∀ (X Y : Cob3 k) (f : (X ⟶ Y) →₀ ℤ),
      F.map (X := (Free.embedding ℤ (Cob3 k)).obj X) (Y := (Free.embedding ℤ (Cob3 k)).obj Y) f =
        (Free.lift ℤ (Free.embedding ℤ (Cob3 k) ⋙ F)).map
          (X := (Free.embedding ℤ (Cob3 k)).obj X) (Y := (Free.embedding ℤ (Cob3 k)).obj Y) f := by
    intro X Y f
    induction f using Finsupp.induction_linear with
    | zero => exact (F.map_zero _ _).trans (Functor.map_zero (Free.lift ℤ _) _ _).symm
    | add f g hf hg =>
      exact (F.map_add (f := f) (g := g)).trans
        ((congrArg₂ (· + ·) hf hg).trans (Functor.map_add (Free.lift ℤ _) (f := f) (g := g)).symm)
    | single c n =>
      refine Eq.trans ?_ (Free.lift_map_single ℤ (Free.embedding ℤ (Cob3 k) ⋙ F) c n).symm
      rw [← Finsupp.smul_single_one c n]
      exact F.map_zsmul (f := (Free.embedding ℤ (Cob3 k)).map c) (r := n)
  exact key X Y f

/-- The additive extension of a functor on cobordisms, to a pre-additive category, whose values
satisfy the relations `S`, `T` and `4Tu` does not tell apart the formal combinations of
cobordisms related by `S`, by `T` or by `4Tu`. -/
theorem lift_map_eq_of_rel {D : Type 1} [Category.{0} D] [Preadditive D] (G : Cob3 k ⥤ D)
    (hS : ∀ {O O' : Smoothing k} (C : Cobordism O O'), 0 ∈ C.closed → G.map (Cob3.homMk C) = 0)
    (hT : ∀ {O O' : Smoothing k} (C : Cobordism O O'),
      G.map (Cob3.homMk (C.addClosed 1)) = G.map (Cob3.homMk C) + G.map (Cob3.homMk C))
    (h4 : ∀ {O O' : Smoothing k} (E : Cobordism (O.addLoops 4) O'),
      G.map (Cob3.homMk ((Cobordism.tube O 0 1).comp E)) +
          G.map (Cob3.homMk ((Cobordism.tube O 2 3).comp E)) =
        G.map (Cob3.homMk ((Cobordism.tube O 0 2).comp E)) +
          G.map (Cob3.homMk ((Cobordism.tube O 1 3).comp E)))
    {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g) :
    (Free.lift ℤ G).map f = (Free.lift ℤ G).map g := by
  have hmk : ∀ {P P' : Smoothing k} (C : Cobordism P P'),
      (Free.lift ℤ G).map (Cob3.freeMk C) = G.map (Cob3.homMk C) := fun C =>
    (Free.lift_map_single ℤ G (Cob3.homMk C) 1).trans (one_smul ℤ _)
  have hcl : ∀ {S : Set (Cob3.freeOf O ⟶ Cob3.freeOf O')},
      (∀ x ∈ S, (Free.lift ℤ G).map x = 0) → f - g ∈ AddSubgroup.closure S →
        (Free.lift ℤ G).map f = (Free.lift ℤ G).map g := by
    intro S hS' hfg
    rw [← sub_eq_zero, ← Functor.map_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => (Free.lift ℤ G).map y = 0)
      (fun y hy => hS' y hy) ?_ ?_ ?_ hfg
    · exact Functor.map_zero _ _ _
    · intro y z _ _ hy hz
      rw [Functor.map_add, hy, hz, add_zero]
    · intro y _ hy
      rw [Functor.map_neg, hy, neg_zero]
  rcases h with h | h | h
  · refine hcl ?_ h
    rintro _ ⟨C, hC, rfl⟩
    rw [hmk]
    exact hS C hC
  · refine hcl ?_ h
    rintro _ ⟨C, rfl⟩
    rw [Functor.map_sub, Functor.map_add, hmk, hmk]
    exact sub_eq_zero.2 (hT C)
  · refine hcl ?_ h
    rintro _ ⟨E, rfl⟩
    rw [Functor.map_sub, Functor.map_add, Functor.map_add, hmk, hmk, hmk, hmk]
    exact sub_eq_zero.2 (h4 E)

/-- The functor to `Cob³/l` is universal among the functors on cobordisms, to pre-additive
categories, whose additive extension does not tell apart the formal combinations of cobordisms
related by `S`, by `T` or by `4Tu`: it is one of them, and each of them is the functor to
`Cob³/l` followed by exactly one additive functor. -/
theorem toCob3l_universal :
    (∀ {O O' : Smoothing k} (f g : Cob3.freeOf O ⟶ Cob3.freeOf O'),
      sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g →
        (Free.lift ℤ (Cob3.toCob3l k)).map f = (Free.lift ℤ (Cob3.toCob3l k)).map g) ∧
    ∀ (D : Type 1) [Category.{0} D] [Preadditive D] (G : Cob3 k ⥤ D),
      (∀ {O O' : Smoothing k} (f g : Cob3.freeOf O ⟶ Cob3.freeOf O'),
        sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g →
          (Free.lift ℤ G).map f = (Free.lift ℤ G).map g) →
      ∃! H : Cob3l k ⥤ D, H.Additive ∧ Cob3.toCob3l k ⋙ H = G := by
  have key : Free.lift ℤ (Cob3.toCob3l k) = Cob3l.quotient k :=
    (eq_lift_embedding_comp (Cob3l.quotient k)).symm
  refine ⟨fun f g h => ?_, fun D _ _ G hG => ?_⟩
  · rw [key]
    exact Cob3LocalSanity.proj_map_eq_of_rel h
  · have hl := Cob3LocalSanity.map_eq_of_localRel (Free.lift ℤ G) hG
    let H : Cob3l k ⥤ D := CategoryTheory.Quotient.lift (localRel k) (Free.lift ℤ G) hl
    have hH : Cob3l.quotient k ⋙ H = Free.lift ℤ G := CategoryTheory.Quotient.lift_spec _ _ _
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · have : (CategoryTheory.Quotient.functor (localRel k) ⋙ H).Additive :=
        { map_add := fun {_ _ f g} => (Free.lift ℤ G).map_add (f := f) (g := g) }
      have : (CategoryTheory.Quotient.functor (localRel k)).Additive := Cob3l.quotient_additive k
      exact Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (localRel k)) H
    · change Free.embedding ℤ (Cob3 k) ⋙ (Cob3l.quotient k ⋙ H) = G
      rw [hH]
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
        heq_of_eq ((Free.lift_map_single ℤ G f 1).trans (one_smul ℤ _))
    · rintro H' ⟨hH', rfl⟩
      refine CategoryTheory.Quotient.lift_unique (localRel k) _ hl H' ?_
      exact eq_lift_embedding_comp (Cob3l.quotient k ⋙ H')

/-- The relations `S`, `T` and `4Tu` hold among the classes of the cobordisms: the class of a
cobordism with a closed sphere is the zero morphism of `Cob³/l`, a closed torus beside a
cobordism is twice the cobordism, and `C₀₁ + C₂₃ = C₀₂ + C₁₃` for the four tubes on a cobordism
with four disks removed. -/
theorem toCob3l_map_relations :
    (∀ C : Cobordism O O', 0 ∈ C.closed →
      (Cob3.toCob3l k).map (Cob3.homMk C) = (0 : Cob3l.of O ⟶ Cob3l.of O')) ∧
    (∀ C : Cobordism O O', (Cob3.toCob3l k).map (Cob3.homMk (C.addClosed 1)) =
      2 • (Cob3.toCob3l k).map (Cob3.homMk C)) ∧
    ∀ D : Cobordism (O.addLoops 4) O',
      (Cob3.toCob3l k).map (Cob3.homMk ((Cobordism.tube O 0 1).comp D)) +
          (Cob3.toCob3l k).map (Cob3.homMk ((Cobordism.tube O 2 3).comp D)) =
        (Cob3.toCob3l k).map (Cob3.homMk ((Cobordism.tube O 0 2).comp D)) +
          (Cob3.toCob3l k).map (Cob3.homMk ((Cobordism.tube O 1 3).comp D)) :=
  ⟨homMk_eq_zero_of_sphere, homMk_addClosed_one, fourTu⟩

/-- Neck cutting among the classes of cobordisms, and the closed surface of genus two: twice a
tube is the sum of the two ways of cutting it into two disks and adding a handle to one of
them, and twice a closed surface of genus two is sent to zero. -/
theorem toCob3l_map_neck_cutting_genus_two :
    2 • (Cob3.toCob3l 0).map (Cob3.homMk (annulus 0)) =
        (Cob3.toCob3l 0).map (Cob3.homMk (twoDisks 1 0)) +
          (Cob3.toCob3l 0).map (Cob3.homMk (twoDisks 0 1)) ∧
      2 • (Cob3.toCob3l 0).map (Cob3.homMk (closedSurface 2)) = 0 :=
  ⟨neck_cutting, two_nsmul_genus_two⟩

/-- A closed torus is sent to twice the identity of the empty smoothing in `Cob³/l`, which is
not zero. -/
theorem toCob3l_map_torus :
    (Cob3.toCob3l 0).map (Cob3.homMk (closedSurface 1)) = 2 • 𝟙 (Cob3l.of (loops 0)) ∧
      (Cob3.toCob3l 0).map (Cob3.homMk (closedSurface 1)) ≠ 0 :=
  ⟨torus_eq_two, torus_ne_zero⟩

/-- Khovanov's topological field theory after the functor to `Cob³/l`, on the states of the
loops, a state being the set of the loops that carry `v₋`: the disk bounded by a new loop is the
unit `1 ↦ v₊`, the disk that caps a loop is the counit `v₊ ↦ 0`, `v₋ ↦ 1`, and the pair of pants
that merges two loops is the multiplication `v₊ v₊ ↦ v₊`, `v₊ v₋ ↦ v₋`, `v₋ v₊ ↦ v₋`,
`v₋ v₋ ↦ 0`. -/
theorem toCob3l_khovanov (u : Finset (loops 0).Loop → ℤ) (v : Finset (loops 1).Loop → ℤ)
    (w : Finset (loops 2).Loop → ℤ) :
    (((Cob3.toCob3l 0 ⋙ khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier).map
          (Cob3.homMk cup)).hom u ∅ = u ∅ ∧
        ((Cob3.toCob3l 0 ⋙ khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier).map
          (Cob3.homMk cup)).hom u Finset.univ = 0) ∧
      ((Cob3.toCob3l 0 ⋙ khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier).map
        (Cob3.homMk cap)).hom v ∅ = v Finset.univ ∧
      ((Cob3.toCob3l 0 ⋙ khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier).map
        (Cob3.homMk (connected (loops 2) (loops 1) 0))).hom w ∅ = w ∅ ∧
      ((Cob3.toCob3l 0 ⋙ khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier).map
        (Cob3.homMk (connected (loops 2) (loops 1) 0))).hom w Finset.univ =
          w {(0 : Fin 2)} + w {(1 : Fin 2)} := by
  have h0 : ∀ S : Finset (loops 0).Loop, S = ∅ := by decide
  refine ⟨⟨(khovanovFunctor_map_homMk cup u ∅).trans ?_,
      (khovanovFunctor_map_homMk cup u Finset.univ).trans ?_⟩,
    (khovanovFunctor_map_homMk cap v ∅).trans ?_,
    (khovanovFunctor_map_homMk _ w ∅).trans ?_,
    (khovanovFunctor_map_homMk _ w Finset.univ).trans ?_⟩
  · rw [Fintype.sum_eq_single ∅ (fun S hS => absurd (h0 S) hS)]
    have h : Cobordism.khovanovEntry cup (∅ : Finset (loops 0).Loop)
        (∅ : Finset (loops 1).Loop) = 1 := by
      decide
    rw [h, mul_one]
  · rw [Fintype.sum_eq_single ∅ (fun S hS => absurd (h0 S) hS)]
    have h : Cobordism.khovanovEntry cup (∅ : Finset (loops 0).Loop)
        (Finset.univ : Finset (loops 1).Loop) = 0 := by
      decide
    rw [h, mul_zero]
  · rw [Fintype.sum_eq_single Finset.univ]
    · have h : Cobordism.khovanovEntry cap (Finset.univ : Finset (loops 1).Loop)
          (∅ : Finset (loops 0).Loop) = 1 := by
        decide
      rw [h, mul_one]
    · intro S hS
      have h : ∀ S : Finset (loops 1).Loop, S ≠ Finset.univ →
          Cobordism.khovanovEntry cap S (∅ : Finset (loops 0).Loop) = 0 := by
        decide
      rw [h S hS, mul_zero]
  · rw [Fintype.sum_eq_single ∅]
    · have h : Cobordism.khovanovEntry (connected (loops 2) (loops 1) 0)
          (∅ : Finset (loops 2).Loop) (∅ : Finset (loops 1).Loop) = 1 := by
        decide
      rw [h, mul_one]
    · intro S hS
      have h : ∀ S : Finset (loops 2).Loop, S ≠ ∅ →
          Cobordism.khovanovEntry (connected (loops 2) (loops 1) 0) S
            (∅ : Finset (loops 1).Loop) = 0 := by
        decide
      rw [h S hS, mul_zero]
  · rw [Fintype.sum_eq_add ({(0 : Fin 2)} : Finset (loops 2).Loop) {(1 : Fin 2)} (by decide)]
    · have h : Cobordism.khovanovEntry (connected (loops 2) (loops 1) 0)
          ({(0 : Fin 2)} : Finset (loops 2).Loop) (Finset.univ : Finset (loops 1).Loop) = 1 ∧
          Cobordism.khovanovEntry (connected (loops 2) (loops 1) 0)
          ({(1 : Fin 2)} : Finset (loops 2).Loop) (Finset.univ : Finset (loops 1).Loop) = 1 := by
        decide
      rw [h.1, h.2, mul_one, mul_one]
    · intro S hS
      have h : ∀ S : Finset (loops 2).Loop, S ≠ {(0 : Fin 2)} ∧ S ≠ {(1 : Fin 2)} →
          Cobordism.khovanovEntry (connected (loops 2) (loops 1) 0) S
            (Finset.univ : Finset (loops 1).Loop) = 0 := by
        decide
      rw [h S hS, mul_zero]

/-- The functor to `Cob³/l` is not faithful: a sphere, and a sphere beside a torus, are two
cobordisms with the same class. -/
theorem toCob3l_not_faithful :
    Cob3.homMk (closedSurface 0) ≠ Cob3.homMk ((closedSurface 0).addClosed 1) ∧
      (Cob3.toCob3l 0).map (Cob3.homMk (closedSurface 0)) =
        (Cob3.toCob3l 0).map (Cob3.homMk ((closedSurface 0).addClosed 1)) :=
  ⟨fun h => absurd (congrArg (fun C : Cobordism (loops 0) (loops 0) => C.closed.card)
      (homMk_injective h)) (by decide),
    (homMk_eq_zero_of_sphere _ (by decide)).trans (homMk_eq_zero_of_sphere _ (by decide)).symm⟩

/-- The classes of the cobordisms generate the morphisms of `Cob³/l`: every morphism is a formal
`ℤ`-linear combination of images of cobordisms. -/
theorem exists_eq_sum_toCob3l_map (f : Cob3l.of O ⟶ Cob3l.of O') :
    ∃ s : Cobordism O O' →₀ ℤ, f = s.sum fun C n => n • (Cob3.toCob3l k).map (Cob3.homMk C) :=
  exists_eq_sum f

/-- The functor to `Cob³/l` is the identity on smoothings and sends a cobordism to its class. -/
theorem toCob3l_obj_map (C : Cobordism O O') :
    (Cob3.toCob3l k).obj (Cob3.of O) = Cob3l.of O ∧
      (Cob3.toCob3l k).map (Cob3.homMk C) = Cob3l.homMk C :=
  ⟨rfl, rfl⟩

/-! ### The functor from `Cob³` to `Cob³•/l` -/

section ToDotl

variable (R : Type) [CommRing R]

/-- The relation `4Tu` among the classes in `Cob³•/l` of the dotted cobordisms without dots. -/
theorem homMk_ofCobordism_fourTu (D : Cobordism (O.addLoops 4) O') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 0 1).comp D)) +
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 2 3).comp D)) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 0 2).comp D)) +
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 1 3).comp D)) := by
  have h := Cob3Dotl.homMk_ofCobordism_fourTu R D
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul] at h
  have h' : Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 0 1).comp D)) +
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 2 3).comp D)) +
        (-Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 0 2).comp D)) +
          -Cob3Dotl.homMk R (DottedCobordism.ofCobordism ((Cobordism.tube O 1 3).comp D)))) =
      0 := h
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h'
  abel

/-- Formal combinations of cobordisms that are related by `S`, by `T` or by `4Tu` become equal
in `Cob³•/l`: the additive extension of the functor to `Cob³•/l` does not tell them apart. -/
theorem toDotl_lift_map_eq_of_rel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : sphereRel f g ∨ torusRel f g ∨ fourTubeRel f g) :
    (Free.lift ℤ (Cob3.toDotl R k)).map f = (Free.lift ℤ (Cob3.toDotl R k)).map g :=
  lift_map_eq_of_rel (Cob3.toDotl R k)
    (fun C hC => Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere R C hC)
    (fun C => Cob3Dotl.homMk_ofCobordism_addClosed_one R C)
    (fun E => homMk_ofCobordism_fourTu R E) h

/-- `Cob³•/l` extends `Cob³/l`: exactly one additive functor from `Cob³/l` to `Cob³•/l` sends
the class of every cobordism in `Cob³/l` to its class in `Cob³•/l`, that is, gives the functor
to `Cob³•/l` when the functor to `Cob³/l` is followed by it. -/
theorem existsUnique_toCob3l_comp_eq_toDotl :
    ∃! F : Cob3l k ⥤ Cob3Dotl R k, F.Additive ∧ Cob3.toCob3l k ⋙ F = Cob3.toDotl R k :=
  toCob3l_universal.2 _ (Cob3.toDotl R k) fun _ _ h => toDotl_lift_map_eq_of_rel R h

/-- A handle is twice a dot: the image of the surface of genus one between two loops is twice
the class of the annulus with one dot. -/
theorem toDotl_map_handle :
    (Cob3.toDotl R 0).map (Cob3.homMk (connected (loops 1) (loops 1) 1)) =
      (2 : R) • Cob3Dotl.homMk R (dotted (connected (loops 1) (loops 1) 0) 1) := by
  let x : Port (loops 1) (loops 1) := Sum.inr (Sum.inl (0 : Fin 1))
  have h := Cob3Dotl.homMk_addHandle R
    (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 0)) x
  have h1 : (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 0)).addHandle x =
      DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 1) :=
    DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have h2 : (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 0)).addDots x 1 =
      dotted (connected (loops 1) (loops 1) 0) 1 :=
    DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) rfl
  rw [h1, h2] at h
  exact h

/-- Neck cutting through the functor: the image of the tube bounded by two new loops is the sum
of the two pairs of disks of which one carries a dot. -/
theorem toDotl_map_neck (O : Smoothing k) :
    (Cob3.toDotl R k).map (Cob3.homMk (Cobordism.neckOn O)) =
      Cob3Dotl.homMk R (DottedCobordism.caps O ![1, 0]) +
        Cob3Dotl.homMk R (DottedCobordism.caps O ![0, 1]) := by
  have h := Cob3Dotl.homMk_neck_comp R (DottedCobordism.id (O.addLoops 2))
  rw [DottedCobordism.comp_id, DottedCobordism.comp_id, DottedCobordism.comp_id] at h
  exact h

/-- The relations `S`, `T` and `4Tu` hold among the images in `Cob³•/l` of the cobordisms: the
image of a cobordism with a closed sphere is zero, a closed torus beside a cobordism is twice
the cobordism, and `C₀₁ + C₂₃ = C₀₂ + C₁₃` for the four tubes on a cobordism with four disks
removed. -/
theorem toDotl_map_relations :
    (∀ C : Cobordism O O', 0 ∈ C.closed → (Cob3.toDotl R k).map (Cob3.homMk C) = 0) ∧
    (∀ C : Cobordism O O', (Cob3.toDotl R k).map (Cob3.homMk (C.addClosed 1)) =
      (2 : R) • (Cob3.toDotl R k).map (Cob3.homMk C)) ∧
    ∀ D : Cobordism (O.addLoops 4) O',
      (Cob3.toDotl R k).map (Cob3.homMk ((Cobordism.tube O 0 1).comp D)) +
          (Cob3.toDotl R k).map (Cob3.homMk ((Cobordism.tube O 2 3).comp D)) =
        (Cob3.toDotl R k).map (Cob3.homMk ((Cobordism.tube O 0 2).comp D)) +
          (Cob3.toDotl R k).map (Cob3.homMk ((Cobordism.tube O 1 3).comp D)) :=
  ⟨fun C h => Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere R C h,
    fun C => (Cob3Dotl.homMk_ofCobordism_addClosed_one R C).trans (two_smul R _).symm,
    fun D => homMk_ofCobordism_fourTu R D⟩

/-- Two handles are four times two dots, and two dots on a component are zero: the image of
the surface of genus two between two loops is four times the class of the annulus with two dots,
which is zero. -/
theorem toDotl_map_two_handles :
    (Cob3.toDotl R 0).map (Cob3.homMk (connected (loops 1) (loops 1) 2)) =
        (4 : R) • Cob3Dotl.homMk R (dotted (connected (loops 1) (loops 1) 0) 2) ∧
      Cob3Dotl.homMk R (dotted (connected (loops 1) (loops 1) 0) 2) = 0 := by
  let x : Port (loops 1) (loops 1) := Sum.inr (Sum.inl (0 : Fin 1))
  have h0 : Cob3Dotl.homMk R (dotted (connected (loops 1) (loops 1) 0) 2) = 0 :=
    Cob3Dotl.homMk_eq_zero_of_two_le_dots R _ x le_rfl
  refine ⟨?_, h0⟩
  have h := Cob3Dotl.homMk_addHandle R
    (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 1)) x
  have h1 : (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 1)).addHandle x =
      DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 2) :=
    DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have h2 : (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 1)).addDots x 1 =
      (dotted (connected (loops 1) (loops 1) 0) 1).addHandle x :=
    DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have h3 : (dotted (connected (loops 1) (loops 1) 0) 1).addDots x 1 =
      dotted (connected (loops 1) (loops 1) 0) 2 :=
    DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) rfl
  rw [h1, h2, Cob3Dotl.homMk_addHandle, h3, h0, smul_zero, smul_zero] at h
  rw [h0, smul_zero]
  exact h

/-- A closed torus beside a cobordism is twice a closed sphere with one dot beside it, and a
closed sphere with one dot may be deleted: it does not change the class. -/
theorem toDotl_map_torus_dotted_sphere (C : Cobordism O O') :
    (Cob3.toDotl R k).map (Cob3.homMk (C.addClosed 1)) =
        (2 : R) • Cob3Dotl.homMk R ((DottedCobordism.ofCobordism C).addClosed 0 1) ∧
      Cob3Dotl.homMk R ((DottedCobordism.ofCobordism C).addClosed 0 1) =
        (Cob3.toDotl R k).map (Cob3.homMk C) := by
  have h := Cob3Dotl.homMk_addClosed_zero_one R (DottedCobordism.ofCobordism C)
  refine ⟨?_, h⟩
  rw [h]
  exact (toDotl_map_relations R).2.1 C

/-- The image of a closed torus is twice the identity of the empty smoothing in `Cob³•/l`, and
it is zero only when `2 = 0` in the ring of coefficients. -/
theorem toDotl_map_torus :
    (Cob3.toDotl R 0).map (Cob3.homMk (closedSurface 1)) =
        (2 : R) • 𝟙 (Cob3Dotl.of R (loops 0)) ∧
      ((Cob3.toDotl R 0).map (Cob3.homMk (closedSurface 1)) = 0 ↔ (2 : R) = 0) := by
  have h : (Cob3.toDotl R 0).map (Cob3.homMk (closedSurface 1)) =
      (2 : R) • 𝟙 (Cob3Dotl.of R (loops 0)) :=
    ((toDotl_map_relations R).2.1 (Cobordism.id (loops 0))).trans
      (congrArg ((2 : R) • ·) ((Cob3.toDotl R 0).map_id (Cob3.of (loops 0))))
  refine ⟨h, ?_⟩
  have e : (2 : R) • 𝟙 (Cob3Dotl.of R (loops 0)) = (2 : ℤ) • 𝟙 (Cob3Dotl.of R (loops 0)) := by
    rw [← Int.cast_smul_eq_zsmul R, Int.cast_ofNat]
  have key : (2 : R) • 𝟙 (Cob3Dotl.of R (loops 0)) = 0 ↔ (2 : R) = 0 := by
    rw [e, Cob3Dotl.zsmul_id_eq_zero_iff, Int.cast_ofNat]
  exact ⟨fun h2 => key.1 (h.symm.trans h2), fun h2 => h.trans (key.2 h2)⟩

/-- The functor to `Cob³•/l` does not collapse: over a ring that is not zero, the image of the
identity of a smoothing without boundary points is not zero, and the image of the disk bounded
by a loop is not zero. -/
theorem toDotl_map_ne_zero [Nontrivial R] :
    (∀ O : Smoothing 0, (Cob3.toDotl R 0).map (𝟙 (Cob3.of O)) ≠ 0) ∧
      (Cob3.toDotl R 0).map (Cob3.homMk cup) ≠ 0 := by
  refine ⟨fun O h => Cob3Dotl.id_ne_zero R O
    (((Cob3.toDotl R 0).map_id (Cob3.of O)).symm.trans h), fun h => ?_⟩
  have h' : Cob3Dotl.homMk R (DottedCobordism.ofCobordism cup) = 0 := h
  have h1 := dottedFunctor_map_homMk_ofCobordism R cup
    (Pi.single (∅ : Finset (loops 0).Loop) (1 : R)) (∅ : Finset (loops 1).Loop)
  rw [h', Functor.map_zero] at h1
  have h0 : ∀ S : Finset (loops 0).Loop, S = ∅ := by decide
  rw [Fintype.sum_eq_single ∅ (fun S hS => absurd (h0 S) hS), Pi.single_eq_same, one_mul] at h1
  have hc : Cobordism.khovanovEntry cup (∅ : Finset (loops 0).Loop)
      (∅ : Finset (loops 1).Loop) = 1 := by
    decide
  rw [hc, Int.cast_one] at h1
  exact zero_ne_one h1

/-- The images of the closed surfaces of genus two and of genus three are zero. -/
theorem toDotl_map_genus_two_three :
    (Cob3.toDotl R 0).map (Cob3.homMk (closedSurface 2)) = 0 ∧
      (Cob3.toDotl R 0).map (Cob3.homMk (closedSurface 3)) = 0 := by
  have key : ∀ g, 2 ≤ g → (Cob3.toDotl R 0).map (Cob3.homMk (closedSurface g)) = 0 := by
    intro g hg
    have h := Cob3Dotl.homMk_addClosed R (DottedCobordism.id (loops 0)) g 0
    rw [if_neg (by omega), zero_smul] at h
    exact h
  exact ⟨key 2 le_rfl, key 3 (by decide)⟩

/-- The dotted cobordism of the image has the surface of the cobordism and no dot. -/
theorem ofCobordism_toCobordism_dots (C : Cobordism O O') :
    (DottedCobordism.ofCobordism C).toCobordism = C ∧
      (∀ x, (DottedCobordism.ofCobordism C).dots x = 0) ∧
      ∀ c ∈ (DottedCobordism.ofCobordism C).closed, c.2 = 0 := by
  refine ⟨Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_, fun _ => rfl, fun c hc => ?_⟩
  · change (C.closed.map fun g => (g, 0)).map Prod.fst = C.closed
    rw [Multiset.map_map]
    exact Multiset.map_id C.closed
  · obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hc
    rfl

/-- The functor to `Cob³•/l` is the identity on smoothings and sends a cobordism to the class of
the dotted cobordism without dots on the same surface. -/
theorem toDotl_obj_map (C : Cobordism O O') :
    (Cob3.toDotl R k).obj (Cob3.of O) = Cob3Dotl.of R O ∧
      (Cob3.toDotl R k).map (Cob3.homMk C) =
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) :=
  ⟨rfl, rfl⟩

end ToDotl

/-! ### The degree of a dotted cobordism -/

/-- A disk has degree `1` and a disk with one dot has degree `-1`, the degrees of `v₊` and of
`v₋`, whether it is bounded by a loop of the top or of the bottom; a disk with two dots has
degree `-3`. -/
theorem deg_disk : (DottedCobordism.ofCobordism cup).deg = 1 ∧ (dotted cup 1).deg = -1 ∧
    (DottedCobordism.ofCobordism cap).deg = 1 ∧ (dotted cap 1).deg = -1 ∧
    (dotted cup 2).deg = -3 := by
  decide

/-- A dot on a component with several boundary circles is counted once: an annulus with one dot
has degree `-2`, a pair of pants with one dot degree `-3`, a saddle with one dot degree `-3`,
and two disks with one dot each have degree `-2`. -/
theorem deg_dotted : (dotted (connected (loops 1) (loops 1) 0) 1).deg = -2 ∧
    (dotted (connected (loops 2) (loops 1) 0) 1).deg = -3 ∧
    (dotted (connected sideways upright 0) 1).deg = -3 ∧
    (dotted (twoDisks 0 0) 1).deg = -2 := by
  decide

/-- A dot has the degree of a handle: the annulus with one dot and the surface of genus one
between two loops have the same degree. -/
theorem deg_dot_eq_deg_handle : (dotted (connected (loops 1) (loops 1) 0) 1).deg =
    (DottedCobordism.ofCobordism (connected (loops 1) (loops 1) 1)).deg := by
  decide

/-- The degrees of the closed surfaces: a sphere `2`, a sphere with one dot `0`, a sphere with
two dots `-2`, a torus `0`, a torus with one dot `-2`. -/
theorem deg_closed : (closedDotted 0 0).deg = 2 ∧ (closedDotted 0 1).deg = 0 ∧
    (closedDotted 0 2).deg = -2 ∧ (closedDotted 1 0).deg = 0 ∧ (closedDotted 1 1).deg = -2 := by
  decide

/-- A closed component of genus `g` with `d` dots adds `2 - 2 * g - 2 * d` to the degree, whatever
other components there are, among them closed ones of the same kind. -/
theorem deg_addClosed (C : DottedCobordism O O') (g d : ℕ) :
    (C.addClosed g d).deg = C.deg + (2 - 2 * (g : ℤ) - 2 * (d : ℤ)) := by
  have hχ : (C.addClosed g d).toCobordism.eulerChar =
      C.toCobordism.eulerChar + (2 - 2 * (g : ℤ)) := by
    change _ + (((g, d) ::ₘ C.closed).map Prod.fst |>.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum = _
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, add_left_comm, add_comm]
    rfl
  have hd : (C.addClosed g d).totalDots = C.totalDots + d := by
    change _ + (((g, d) ::ₘ C.closed).map Prod.snd).sum = _
    rw [Multiset.map_cons, Multiset.sum_cons, add_left_comm, add_comm]
    rfl
  rw [DottedCobordism.deg, DottedCobordism.deg, Cobordism.deg, Cobordism.deg, hχ, hd]
  push_cast
  ring

/-- Every closed component counts: two spheres with two dots each have degree `-4`, and two
spheres with one dot each have degree `0`. -/
theorem deg_two_spheres : ((closedDotted 0 2).addClosed 0 2).deg = -4 ∧
    ((closedDotted 0 1).addClosed 0 1).deg = 0 := by
  decide

/-- The two sides of the neck-cutting relation have the same degree: the tube and the two disks
of which one carries a dot, all of degree `0`. -/
theorem deg_neck_caps : (DottedCobordism.neck (loops 0)).deg = 0 ∧
    (DottedCobordism.caps (loops 0) ![1, 0]).deg = 0 ∧
    (DottedCobordism.caps (loops 0) ![0, 1]).deg = 0 ∧
    (DottedCobordism.neck sideways).deg = 0 ∧ (DottedCobordism.caps sideways ![1, 0]).deg = 0 := by
  decide

/-! ### Dotted cobordisms made of disks -/

/-- A disk and a disk with one dot are made of disks with at most one dot. -/
theorem isDisks_disk : (DottedCobordism.ofCobordism cup).IsDisks ∧ (dotted cup 1).IsDisks ∧
    (DottedCobordism.ofCobordism cap).IsDisks ∧ (dotted cap 1).IsDisks := by
  decide

/-- Disks capping two loops, with a dot on any of them, are made of disks with at most one
dot. -/
theorem isDisks_caps : ∀ d : Fin 2 → Fin 2,
    (DottedCobordism.caps (loops 0) fun j => (d j : ℕ)).IsDisks := by
  decide

/-- The curtains over the arcs of a smoothing of a crossing and the saddle between its two
smoothings are made of disks, with a dot on each or without. -/
theorem isDisks_curtains_saddle : (DottedCobordism.id sideways).IsDisks ∧
    (dotted (Cobordism.id sideways) 1).IsDisks ∧
    (DottedCobordism.ofCobordism (connected sideways upright 0)).IsDisks ∧
    (dotted (connected sideways upright 0) 1).IsDisks := by
  decide

/-- A disk with two dots is not a disk with at most one dot. -/
theorem not_isDisks_two_dots : ¬ (dotted cup 2).IsDisks ∧
    ¬ (DottedCobordism.caps (loops 0) ![0, 2]).IsDisks := by
  decide

/-- An annulus is not a disk: the cylinder over a loop, the tube between two loops of the top,
and the connected surface between a smoothing of a crossing and itself. -/
theorem not_isDisks_annulus : ¬ (DottedCobordism.id (loops 1)).IsDisks ∧
    ¬ (DottedCobordism.neck (loops 0)).IsDisks ∧
    ¬ (DottedCobordism.ofCobordism (connected sideways sideways 0)).IsDisks ∧
    ¬ (DottedCobordism.ofCobordism (connected (loops 2) (loops 1) 0)).IsDisks := by
  decide

/-- An annulus whose two boundary circles are of different kinds is not a disk: the connected
surface between the two smoothings of a crossing, of which one has a loop beside it. -/
theorem not_isDisks_mixed_annulus :
    ¬ (DottedCobordism.ofCobordism (connected (sideways.addLoops 1) upright 0)).IsDisks ∧
      ¬ (DottedCobordism.ofCobordism (connected sideways (upright.addLoops 1) 0)).IsDisks := by
  decide

/-- A surface of genus one bounded by a loop is not a disk. -/
theorem not_isDisks_genus : ¬ (DottedCobordism.ofCobordism (twoDisks 0 1)).IsDisks ∧
    ¬ (DottedCobordism.ofCobordism (curtains 1 0)).IsDisks := by
  decide

/-- A dotted cobordism with a closed component is not made of disks, whatever the component:
a sphere, a sphere with one dot, or a torus beside a disk. -/
theorem not_isDisks_closed : ¬ (closedDotted 0 0).IsDisks ∧ ¬ (closedDotted 0 1).IsDisks ∧
    ¬ ((DottedCobordism.ofCobordism cup).addClosed 1 0).IsDisks := by
  decide

end DottedKobSanity

end BarNatan
