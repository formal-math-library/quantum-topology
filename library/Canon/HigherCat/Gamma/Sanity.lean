import Canon.HigherCat.Gamma
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaSetMonoid
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.NUplePi
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.InfinityCat.GammaFinPointed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Canon.Lemmas.Bordism.Higher.GammaSegal
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.PiAnodyne

/-!
# Tests for Segal's category `Γ` and symmetric monoidal n-fold Segal spaces

Segal's category is tested by values: its morphisms from `⟨m⟩` to `⟨k⟩` are the pointed maps,
of which there are `(k + 1) ^ m`, the object `⟨0⟩` is a zero object, two objects are
isomorphic only if they are equal, and `Γ` maps fully faithfully to pointed sets with the
finite pointed sets as essential image.  It is isomorphic, as a category, to the skeletal
category of the pointed sets `{*, 1, …, n}` whose nerve is the base of symmetric monoidal
∞-categories, by a functor that sends the Segal morphisms `γ_β` to the pointed maps `ρ^β`.

For symmetric monoidal n-fold Segal spaces the example is a commutative monoid `M`: Segal's
`Γ`-set `⟨m⟩ ↦ M^m`, taken as discrete spaces constant in all `n` directions, on which the map
`⟨2⟩ ⟶ ⟨1⟩` acts by the addition of `M`. In general a `Γ`-set, taken in this way, is symmetric
monoidal exactly when its Segal maps are bijective. The constant `Γ`-object on a discrete space
is symmetric monoidal only for a one-point space, and the `Γ`-set corepresented by `⟨1⟩`, whose
value at `⟨m⟩` has `m + 1` elements, is not. For every symmetric monoidal n-fold Segal space
the value at `⟨0⟩` is levelwise weakly contractible, the components at each multi-index form a
commutative monoid, and for `n = 1` the homotopy category of the value at `⟨m⟩` is the `m`-th power
of the one at `⟨1⟩`.

The Segal maps need not be isomorphisms: the constant `Γ`-object on the nerve of the category
with two objects and exactly one arrow between any two objects, a contractible Kan complex with
two vertices, is symmetric monoidal, its Segal maps being the diagonal maps of a contractible
space into its powers. And the Segal maps alone do not suffice: for the tuples of elements of
a commutative monoid put in the second of two directions (`tuplesSecond`), all Segal maps are
weak homotopy equivalences, but the values are not 2-fold Segal spaces as soon as the monoid
has two different elements.

The Segal maps are asked to be weak homotopy equivalences at every multi-index. They are then
Dwyer–Kan equivalences of n-uple simplicial spaces, for every symmetric monoidal n-fold Segal
space, complete or not (`isDwyerKanEquivalence_pi_lift_of_isSymmetricMonoidal`). For a functor
with complete values, as those of a commutative monoid, the two conditions agree, and the notion
is the one of the source (`isSymmetricMonoidal_iff_of_isCompleteNFoldSegal`). For values that
are not complete the levelwise condition asks more: on the constant `Γ`-object on the nerve,
with discrete levels, of the category with two objects and exactly one arrow between any two of
them, the Segal map for `m = 0` is a Dwyer–Kan equivalence and no levelwise weak equivalence,
and this `Γ`-object is not symmetric monoidal.

The `n`-dimensional bordisms under disjoint union, made into Kan complexes and completed, are
symmetric monoidal by `FurtherNotions.exists_bord`, which rests on the proofs about bordisms and so
stands with them, in `Canon.Bridge.Proofs.HigherBord.BordismCategories`. The last tests treat the
bordisms that are cut along no direction: closed manifolds of any dimension in `ℝ^∞`. They are
symmetric monoidal under disjoint union, also with Kan complexes as values, which are then
complete, and those of dimension zero have more than one path component.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

/-! ### Segal's category -/

/-- The object `⟨m⟩` of `Γ`. -/
def SegalGamma.ofNat (m : ℕ) : SegalGamma := m

/-- The morphisms from `⟨m⟩` to `⟨k⟩` are the maps from `{0, …, m}` to `{0, …, k}` that send
`0` to `0`. -/
def SegalGamma.homEquiv (m k : ℕ) :
    (SegalGamma.ofNat m ⟶ SegalGamma.ofNat k) ≃
      {f : Fin (m + 1) → Fin (k + 1) // f 0 = 0} where
  toFun f := ⟨f.hom.toFun, f.hom.map_point⟩
  invFun g := InducedCategory.homMk { toFun := g.1, map_point := g.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition in `Γ` is composition of maps. -/
theorem SegalGamma.homEquiv_comp {m k l : ℕ} (f : SegalGamma.ofNat m ⟶ SegalGamma.ofNat k)
    (g : SegalGamma.ofNat k ⟶ SegalGamma.ofNat l) :
    (SegalGamma.homEquiv m l (f ≫ g)).1 =
      (SegalGamma.homEquiv k l g).1 ∘ (SegalGamma.homEquiv m k f).1 :=
  rfl

/-- The identity of `⟨m⟩` is the identity map. -/
theorem SegalGamma.homEquiv_id (m : ℕ) :
    (SegalGamma.homEquiv m m (𝟙 (SegalGamma.ofNat m))).1 = id :=
  rfl

/-- There are `(k + 1) ^ m` morphisms from `⟨m⟩` to `⟨k⟩`: each of the `m` elements other than
the base point may go to any of the `k + 1` elements. -/
theorem SegalGamma.card_hom (m k : ℕ) :
    Nat.card (SegalGamma.ofNat m ⟶ SegalGamma.ofNat k) = (k + 1) ^ m := by
  let e : {f : Fin (m + 1) → Fin (k + 1) // f 0 = 0} ≃ (Fin m → Fin (k + 1)) :=
    { toFun := fun f => Fin.tail f.1
      invFun := fun g => ⟨Fin.cons 0 g, rfl⟩
      left_inv := fun f => Subtype.ext (by
        have h := Fin.cons_self_tail f.1
        rw [f.2] at h
        exact h)
      right_inv := fun g => Fin.tail_cons _ _ }
  rw [Nat.card_congr ((SegalGamma.homEquiv m k).trans e), Nat.card_fun, Nat.card_fin,
    Nat.card_fin]

/-- The object `⟨0⟩` is a zero object of `Γ`. -/
theorem isZero_segalGamma_zero : IsZero (SegalGamma.ofNat 0) := by
  refine ⟨fun k => ⟨⟨⟨(SegalGamma.homEquiv 0 k).symm ⟨fun _ => 0, rfl⟩⟩, fun f => ?_⟩⟩,
    fun k => ⟨⟨⟨(SegalGamma.homEquiv k 0).symm ⟨fun _ => 0, rfl⟩⟩, fun f => ?_⟩⟩⟩
  · refine (SegalGamma.homEquiv 0 k).injective (Subtype.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (SegalGamma.homEquiv 0 k f).2
  · exact (SegalGamma.homEquiv k 0).injective
      (Subtype.ext (funext fun j => Subsingleton.elim (α := Fin 1) _ _))

/-- Two objects of `Γ` are isomorphic only if they are equal. -/
theorem SegalGamma.nonempty_iso_iff (m k : ℕ) :
    Nonempty (SegalGamma.ofNat m ≅ SegalGamma.ofNat k) ↔ m = k := by
  constructor
  · rintro ⟨e⟩
    have h1 : ∀ x, e.inv.hom.toFun (e.hom.hom.toFun x) = x := fun x =>
      congrArg (fun f : SegalGamma.ofNat m ⟶ SegalGamma.ofNat m => f.hom.toFun x) e.hom_inv_id
    have h2 : ∀ x, e.hom.hom.toFun (e.inv.hom.toFun x) = x := fun x =>
      congrArg (fun f : SegalGamma.ofNat k ⟶ SegalGamma.ofNat k => f.hom.toFun x) e.inv_hom_id
    have h : m + 1 = k + 1 :=
      Fin.equiv_iff_eq.1 ⟨⟨e.hom.hom.toFun, e.inv.hom.toFun, h1, h2⟩⟩
    exact Nat.succ_injective h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- `Γ` is a skeleton of the category of finite pointed sets: it has a fully faithful functor to
pointed sets whose essential image consists of the finite ones (and isomorphic objects of `Γ`
are equal). -/
theorem SegalGamma.exists_fullyFaithful_forall_finite_iff :
    ∃ F : SegalGamma ⥤ Pointed.{0}, Nonempty F.FullyFaithful ∧
      ∀ X : Pointed.{0}, Finite X ↔ ∃ m : ℕ, Nonempty (F.obj (SegalGamma.ofNat m) ≅ X) := by
  classical
  refine ⟨inducedFunctor _, ⟨fullyFaithfulInducedFunctor _⟩, fun X => ⟨fun hX => ?_, ?_⟩⟩
  · have : Nonempty X := ⟨X.point⟩
    obtain ⟨c, hc⟩ : ∃ c, Nat.card X = c + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := X)).ne'
    have e₀ : X ≃ Fin (c + 1) :=
      (Nat.equivFinOfCardPos (by rw [hc]; exact Nat.succ_ne_zero c)).trans (finCongr hc)
    let e : X ≃ Fin (c + 1) := e₀.trans (Equiv.swap (e₀ X.point) 0)
    have he : e X.point = 0 := by simp [e]
    exact ⟨c, ⟨(Pointed.Iso.mk e he).symm⟩⟩
  · rintro ⟨m, ⟨e⟩⟩
    have h₁ := congrArg Pointed.Hom.toFun e.hom_inv_id
    have h₂ := congrArg Pointed.Hom.toFun e.inv_hom_id
    exact Finite.of_equiv (Fin (m + 1))
      ⟨e.hom.toFun, e.inv.toFun, congrFun h₁, congrFun h₂⟩

/-- Segal's category `Γ` is the skeletal category of pointed finite sets whose nerve is the
base `N(Fin_*)` of symmetric monoidal ∞-categories, `InfinityCat.NFin`: the functor
`FinPtd.ofGamma` from `Γ` to that category, which sends `⟨m⟩` to `{*, 1, …, m}`, has an inverse
functor, so that its nerve is an isomorphism from the nerve of `Γ` to `N(Fin_*)`, and it sends
the Segal morphism `γ_β` to the pointed map `ρ^β`. -/
theorem SegalGamma.isIso_nerveMap_ofGamma :
    InfinityCat.FinPtd.ofGamma.{u} ⋙ InfinityCat.FinPtd.toGamma.{u} = 𝟭 SegalGamma ∧
      InfinityCat.FinPtd.toGamma.{u} ⋙ InfinityCat.FinPtd.ofGamma.{u} =
        𝟭 InfinityCat.FinPtd.{u} ∧
      IsIso (nerveMap InfinityCat.FinPtd.ofGamma.{0} :
        nerve SegalGamma ⟶ InfinityCat.NFin.{0}) ∧
      ∀ (m : ℕ) (β : Fin m),
        InfinityCat.FinPtd.ofGamma.{u}.map (SegalGamma.segalMorphism m β) =
          InfinityCat.FinPtd.rho.{u} m β :=
  ⟨InfinityCat.FinPtd.ofGamma_comp_toGamma, InfinityCat.FinPtd.toGamma_comp_ofGamma,
    InfinityCat.FinPtd.isIso_nerveMap_ofGamma, InfinityCat.FinPtd.ofGamma_map_segalMorphism⟩

/-- The Segal morphism `γ_β` sends the element `β + 1` of `⟨m⟩` to `1` and every other element
to the base point. -/
theorem SegalGamma.homEquiv_segalMorphism (m : ℕ) (β : Fin m) (j : Fin (m + 1)) :
    (SegalGamma.homEquiv m 1 (SegalGamma.segalMorphism m β)).1 j =
      if j = β.succ then 1 else 0 := by
  change (if j.val = β.succ.val then (1 : Fin 2) else 0) = _
  simp [Fin.ext_iff]

/-! ### Symmetric monoidal n-fold Segal spaces -/

/-- Segal's `Γ`-set of a commutative monoid `M`: its value at `⟨m⟩` is `M^m`, and a pointed map
`f : ⟨m⟩ ⟶ ⟨k⟩` sends a tuple to the tuple whose `j`-th entry is the sum of the entries with
index `i` such that `f i = j`; entries sent to the base point are dropped. -/
def gammaOfMonoid (M : Type u) [AddCommMonoid M] : SegalGamma ⥤ Type u where
  obj m := Fin m → M
  map {m k} f := ↾fun (x : Fin m → M) (j : Fin k) =>
    ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then x i else 0
  map_id m := by
    ext x j
    change (∑ i : Fin m, if i.succ = j.succ then x i else 0) = x j
    simp [Fin.succ_inj]
  map_comp {m k l} f g := by
    ext x j
    change (∑ i : Fin m, if g.hom.toFun (f.hom.toFun i.succ) = j.succ then x i else 0) =
      ∑ a : Fin k, if g.hom.toFun a.succ = j.succ then
        (∑ i : Fin m, if f.hom.toFun i.succ = a.succ then x i else 0) else 0
    have h1 : ∀ a : Fin k, (if g.hom.toFun a.succ = j.succ then
        (∑ i : Fin m, if f.hom.toFun i.succ = a.succ then x i else 0) else 0) =
        ∑ i : Fin m, if g.hom.toFun a.succ = j.succ ∧ f.hom.toFun i.succ = a.succ then x i
          else 0 := fun a => by
      split_ifs with h <;> simp [h]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Fin.eq_zero_or_eq_succ (f.hom.toFun i.succ) with h | ⟨a0, h⟩
    · have hg : g.hom.toFun 0 = 0 := g.hom.map_point
      simp [h, hg, (Fin.succ_ne_zero _).symm]
    · rw [h, Finset.sum_eq_single a0]
      · simp
      · intro b _ hb
        simp [Fin.succ_inj, Ne.symm hb]
      · intro h0
        exact absurd (Finset.mem_univ a0) h0

/-- The `Γ`-object of n-uple simplicial spaces given by a commutative monoid `M`: its value at
`⟨m⟩` is the constant diagram on the discrete space `M^m`. -/
def monoidGamma (n : ℕ) (M : Type u) [AddCommMonoid M] :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  gammaOfMonoid M ⋙ SimplicialObject.const (Type u) ⋙ Functor.const _

/-- The Segal morphism `γ_β` picks the entry number `β` of a tuple. -/
theorem gammaOfMonoid_map_segalMorphism (M : Type u) [AddCommMonoid M] (m : ℕ) (β : Fin m)
    (x : Fin m → M) (j : Fin 1) :
    (gammaOfMonoid M).map (SegalGamma.segalMorphism m β) x j = x β := by
  change (∑ i : Fin m, if (if i.succ.val = β.succ.val then (1 : Fin 2) else 0) = j.succ then x i
    else 0) = x β
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    have : ¬ (b : ℕ) = β := fun h => hb (Fin.ext h)
    simp [this]
  · intro h0
    exact absurd (Finset.mem_univ β) h0

/-- The map `⟨2⟩ ⟶ ⟨1⟩` sending `1` and `2` to `1` adds the two entries of a pair: the
operation that `Γ` gives to the value at `⟨1⟩` is the addition of `M`. -/
theorem gammaOfMonoid_map_fold (M : Type u) [AddCommMonoid M]
    (f : SegalGamma.ofNat 2 ⟶ SegalGamma.ofNat 1)
    (hf : ∀ i : Fin 2, (SegalGamma.homEquiv 2 1 f).1 i.succ = 1) (x : Fin 2 → M) (j : Fin 1) :
    (gammaOfMonoid M).map f x j = x 0 + x 1 := by
  change (∑ i : Fin 2, if (SegalGamma.homEquiv 2 1 f).1 i.succ = j.succ then x i else 0) =
    x 0 + x 1
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Fin.sum_univ_two, hf]

/-- The map `⟨2⟩ ⟶ ⟨2⟩` exchanging `1` and `2` exchanges the two entries of a pair: the symmetry
of the monoidal structure comes from the automorphisms of the finite pointed sets. -/
theorem gammaOfMonoid_map_swap (M : Type u) [AddCommMonoid M] (x : Fin 2 → M) :
    (gammaOfMonoid M).map ((SegalGamma.homEquiv 2 2).symm ⟨![0, 2, 1], rfl⟩) x = ![x 1, x 0] := by
  have key : ∀ j : Fin 2,
      (∑ i : Fin 2, if ![(0 : Fin 3), 2, 1] i.succ = (j.succ : Fin 3) then x i else 0) =
        (![x 1, x 0] : Fin 2 → M) j := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_two]
  exact funext key

/-- A commutative monoid, as a discrete space constant in all directions, is a symmetric
monoidal n-fold Segal space: the Segal maps are the bijections `M^m → (M^1)^m`. -/
theorem isSymmetricMonoidal_monoidGamma (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidal (monoidGamma n M) := by
  refine ⟨fun m => isNFoldSegal_const n _, fun m k => ?_⟩
  refine (isWeakEquivalence_pi_lift_discrete_map_iff (fun (β : Fin m) (x : Fin m → M) =>
    (gammaOfMonoid M).map (SegalGamma.segalMorphism m β) x)).2 ?_
  constructor
  · intro x y h
    funext β
    have := congrFun (congrFun h β) 0
    simpa [gammaOfMonoid_map_segalMorphism] using this
  · intro y
    refine ⟨fun β => y β 0, ?_⟩
    funext β j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact gammaOfMonoid_map_segalMorphism M m β _ _

/-- The constant `Γ`-object on a set `S`, as a discrete space constant in all directions, is a
symmetric monoidal n-fold Segal space only when `S` has exactly one element: its Segal maps are
the diagonal maps `S → S^m`, and for `m = 0` the target is a point. -/
theorem isSymmetricMonoidal_const_discrete_iff (n : ℕ) (S : Type u) :
    IsSymmetricMonoidal ((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const (Type u)).obj S))) ↔ Nonempty (Unique S) := by
  have key : ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence (Pi.lift fun β : Fin m =>
        (((Functor.const SegalGamma).obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
          ((SimplicialObject.const (Type u)).obj S))).map (SegalGamma.segalMorphism m β)).app k) ↔
        Function.Bijective fun (s : S) (_ : Fin m) => s := fun m k =>
    isWeakEquivalence_pi_lift_discrete_map_iff (fun (_ : Fin m) (s : S) => s)
  constructor
  · intro h
    obtain ⟨hi, hs⟩ := (key 0 (op (zeroIndex n))).1 (h.2 0 (op (zeroIndex n)))
    obtain ⟨s, -⟩ := hs Fin.elim0
    exact ⟨⟨⟨s⟩, fun t => hi (funext fun i => i.elim0)⟩⟩
  · rintro ⟨hS⟩
    refine ⟨fun m => isNFoldSegal_const n _, fun m k => (key m k).2 ⟨fun s t _ => ?_, fun g => ?_⟩⟩
    · exact (hS.uniq s).trans (hS.uniq t).symm
    · exact ⟨default, funext fun i => (hS.uniq (g i)).symm⟩

/-- A functor `F` from `Γ` to sets, taken as discrete spaces constant in all directions, is a
symmetric monoidal n-fold Segal space exactly when it is special: for every `m` the map
`F⟨m⟩ → (F⟨1⟩)^m` given by the Segal morphisms is bijective. -/
theorem isSymmetricMonoidal_comp_const_iff (n : ℕ) (F : SegalGamma ⥤ Type u) :
    IsSymmetricMonoidal (F ⋙ SimplicialObject.const (Type u) ⋙
      Functor.const (Fin n → SimplexCategory)ᵒᵖ) ↔
      ∀ m : ℕ, Function.Bijective fun (x : F.obj (SegalGamma.ofNat m)) (β : Fin m) =>
        F.map (SegalGamma.segalMorphism m β) x := by
  have key : ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence (Pi.lift fun β : Fin m =>
        ((F ⋙ SimplicialObject.const (Type u) ⋙
          Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (SegalGamma.segalMorphism m β)).app k) ↔
      Function.Bijective fun (x : F.obj (SegalGamma.ofNat m)) (β : Fin m) =>
        F.map (SegalGamma.segalMorphism m β) x := fun m k =>
    isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m) (x : F.obj (SegalGamma.ofNat m)) =>
        F.map (SegalGamma.segalMorphism m β) x)
  exact ⟨fun h m => (key m (op (zeroIndex n))).1 (h.2 m _),
    fun h => ⟨fun m => isNFoldSegal_const n _, fun m k => (key m k).2 (h m)⟩⟩

/-- The functor `⟨m⟩ ↦ Hom(⟨1⟩, ⟨m⟩)`, whose value at `⟨m⟩` is the set `⟨m⟩` itself, is not a
symmetric monoidal n-fold Segal space: `⟨2⟩` has three elements and `⟨1⟩ × ⟨1⟩` has four. Its
Segal maps for `m = 0` and `m = 1` are bijective. -/
theorem not_isSymmetricMonoidal_coyoneda_comp_const (n : ℕ) :
    ¬ IsSymmetricMonoidal (coyoneda.obj (op (SegalGamma.ofNat 1)) ⋙
      SimplicialObject.const Type ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ) := by
  intro h
  have hc := Nat.card_congr
    (Equiv.ofBijective _ ((isSymmetricMonoidal_comp_const_iff n _).1 h 2))
  have h₁ : Nat.card ((coyoneda.obj (op (SegalGamma.ofNat 1))).obj (SegalGamma.ofNat 2)) = 3 :=
    SegalGamma.card_hom 1 2
  have h₂ : Nat.card (Fin 2 → (SegalGamma.ofNat 1 ⟶ SegalGamma.ofNat 1)) = 4 := by
    rw [Nat.card_fun, Nat.card_fin, SegalGamma.card_hom 1 1]
    rfl
  exact absurd (h₁.symm.trans (hc.trans h₂)) (by decide)

/-- In a symmetric monoidal n-fold Segal space `A` the value `A⟨0⟩` is levelwise weakly
contractible: at every multi-index its map to the point is a weak homotopy equivalence. -/
theorem isWeakEquivalence_obj_zero_to_stdSimplex_zero {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidal A)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (f : (A.obj (SegalGamma.ofNat 0)).obj k ⟶ Δ[0]) :
    IsWeakEquivalence f := by
  have h := hA.2 0 k
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from
      (∏ᶜ fun _ : Fin 0 => (A.obj (1 : ℕ)).obj k)) :=
    ⟨Pi.lift fun i => i.elim0, Pi.hom_ext _ _ fun i => i.elim0,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext f (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
  exact h.comp (isWeakEquivalence_of_isIso _)

/-- The components of a symmetric monoidal n-fold Segal space `A` form a commutative monoid, at
every multi-index: a map `f : ⟨m⟩ ⟶ ⟨1⟩` adds those of the `m` components of a component of `A⟨m⟩`
that `f` sends to `1`. -/
theorem exists_addCommMonoid_π₀_obj_one {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidal A) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ _ : AddCommMonoid (SSet.π₀ ((A.obj (1 : ℕ)).obj k)),
      ∀ (m : ℕ) (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (c : SSet.π₀ ((A.obj m).obj k)),
        SSet.mapπ₀ ((A.map f).app k) c = ∑ i : Fin m,
          if (SegalGamma.homEquiv m 1 f).1 i.succ = 1 then
            SSet.mapπ₀ ((A.map (SegalGamma.segalMorphism m i)).app k) c else 0 := by
  have h (m : ℕ) : Function.Bijective (CobordismGeneral.GammaSetMonoid.components
      (A ⋙ (evaluation _ _).obj k ⋙ SSet.π₀Functor) m) :=
    bijective_π₀_of_pi_lift _ (hA.2 m k)
  refine ⟨CobordismGeneral.GammaSetMonoid.addCommMonoid h, fun m f c => ?_⟩
  have e : SegalGamma.segalMorphism 1 0 = 𝟙 (show SegalGamma from (1 : ℕ)) :=
    (SegalGamma.homEquiv 1 1).injective (Subtype.ext (funext fun j => by
      rw [SegalGamma.homEquiv_segalMorphism]; revert j; decide))
  have h₁ := congrFun (CobordismGeneral.GammaSetMonoid.components_map h f c) 0
  rw [CobordismGeneral.GammaSetMonoid.components, e, CategoryTheory.Functor.map_id] at h₁
  exact h₁

/-- In a symmetric monoidal Segal space the homotopy category of `A⟨m⟩` is equivalent to the `m`-th
power of the one of `A⟨1⟩`, by the functors of the Segal morphisms.  So the homotopy category of
`A⟨1⟩` has a tensor product. -/
theorem isEquivalence_hoCat_map_segalMorphism {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) (m : ℕ) : (Functor.pi' fun β : Fin m =>
      hoCat.map (A.map (SegalGamma.segalMorphism m β))).IsEquivalence :=
  hA.isEquivalence_hoSegalFunctor m

/-! ### Segal maps that are not isomorphisms -/

/-- The diagonal map of a simplicial set into a finite power of itself is a weak homotopy
equivalence when the simplicial set contracts to a vertex: the constant map at that vertex is an
inverse up to homotopy, since the contraction contracts the powers coordinate by coordinate. -/
theorem isWeakEquivalence_pi_lift_id_of_contraction {E : SSet.{u}} (v : E _⦋0⦌)
    (c : E ⊗ Δ[1] ⟶ E) (h₀ : SSet.ι₀ ≫ c = 𝟙 E) (h₁ : SSet.ι₁ ≫ c = SSet.const v) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun _ : Fin m => 𝟙 E) := by
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const v) ?_ ?_
  · rw [SSet.comp_const]
    exact (HomotopyClass.mk_eq_of_homotopy
      { h := c
        h₀ := h₀
        h₁ := h₁
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
  · exact (HomotopyClass.mk_eq_of_homotopy
      { h := Pi.lift fun β => (Pi.π (fun _ : Fin m => E) β ▷ Δ[1]) ≫ c
        h₀ := by
          refine Pi.hom_ext _ _ fun β => ?_
          rw [Category.assoc, Pi.lift_π, SSet.ι₀_comp_assoc, h₀, Category.comp_id]
          exact (Category.id_comp _).symm
        h₁ := by
          refine Pi.hom_ext _ _ fun β => ?_
          rw [Category.assoc, Pi.lift_π, SSet.ι₁_comp_assoc, h₁, SSet.comp_const]
          change _ = (SSet.const _ ≫ Pi.lift _) ≫ _
          rw [Category.assoc, Pi.lift_π, Category.comp_id]
        rel := by
          refine Pi.hom_ext _ _ fun β => ?_
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm

/-- The nerve of the category with two objects and exactly one arrow between any two objects
contracts to a vertex, so its diagonal map into a finite power of itself is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_pi_lift_id_nerve_codiscrete (m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete (ULift.{u} Bool)))) := by
  let α : 𝟭 (Codiscrete (ULift.{u} Bool)) ⟶
      (Functor.const _).obj (Codiscrete.mk (ULift.up true)) := { app := fun _ => ⟨⟩ }
  refine isWeakEquivalence_pi_lift_id_of_contraction
    (nerveEquiv.symm (Codiscrete.mk (ULift.up true))) (nerveHomotopyMap α)
    (nerveHomotopyMap_ι₀ α) ((nerveHomotopyMap_ι₁ α).trans ?_) m
  refine NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The constant `Γ`-object on the nerve of the category with two objects and exactly one arrow
between any two objects, constant in all `n` directions, is a symmetric monoidal n-fold Segal
space: this nerve is a Kan complex, and the Segal maps are its diagonal maps into its powers,
which are weak homotopy equivalences because it is contractible. -/
theorem isSymmetricMonoidal_const_nerve_codiscrete (n : ℕ) :
    IsSymmetricMonoidal ((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        (nerve (Codiscrete (ULift.{u} Bool))))) :=
  have := kanComplex_nerve_codiscrete (ULift.{u} Bool)
  ⟨fun _ => isNFoldSegal_const n _, fun m _ => isWeakEquivalence_pi_lift_id_nerve_codiscrete m⟩

/-- The Segal maps of this constant `Γ`-object are not all isomorphisms: for `m = 0` the map
goes from the nerve, which has two vertices, to the empty product, which is a point. -/
theorem not_isIso_pi_lift_const_nerve_codiscrete (n : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ¬ IsIso (Pi.lift fun β : Fin 0 => (((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        (nerve (Codiscrete (ULift.{u} Bool))))).map (SegalGamma.segalMorphism 0 β)).app k) := by
  intro h
  have e : SSet.const (X := Δ[0]) (nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} true))) =
      SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} false))) :=
    (cancel_mono (Pi.lift fun β : Fin 0 => (((Functor.const SegalGamma).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        (nerve (Codiscrete (ULift.{u} Bool))))).map
        (SegalGamma.segalMorphism 0 β)).app k)).1 (Pi.hom_ext _ _ fun i => i.elim0)
  have e' : nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} true)) =
      nerveEquiv.symm (Codiscrete.mk (ULift.up.{u} false)) :=
    (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv e).trans (SSet.yonedaEquiv_const _))
  exact absurd (congrArg (fun z => z.as.down) (nerveEquiv.symm.injective e')) (by decide)

/-! ### Segal maps alone do not suffice -/

/-- The simplicial set of tuples of elements of a set `S`: its `l`-simplices are the
`(l + 1)`-tuples of elements of `S`, and a map of simplices acts by reindexing. It is the nerve
of the category with the elements of `S` as objects and exactly one morphism between any two
objects. -/
def tupleNerve : Type u ⥤ SSet.{u} where
  obj S :=
    { obj := fun l => Fin (l.unop.len + 1) → S
      map := fun θ => ↾fun a j => a (θ.unop.toOrderHom j) }
  map φ := { app := fun l => ↾fun a => φ ∘ a }

/-- The tuples of elements of a commutative monoid `M` put in the second of two directions: the
`Γ`-object whose value at `⟨m⟩` has, at the multi-index `(k, l)`, the set of `(l + 1)`-tuples
of elements of `M^m`, as a discrete simplicial set; a map of pointed sets acts on every entry
by adding over its fibres. Its value at `⟨1⟩` is the nerve of the category with objects the
elements of `M` and one morphism between any two, put in the second direction and constant in
the first. -/
def tuplesSecond (M : Type u) [AddCommMonoid M] : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  gammaOfMonoid M ⋙ tupleNerve ⋙
    (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type u)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op

/-- The Segal maps of the tuples put in the second direction are weak homotopy equivalences: at
every multi-index they are the bijections from tuples of elements of `M^m` to `m`-tuples of
tuples of elements of `M^1`. -/
theorem isWeakEquivalence_pi_lift_tuplesSecond (M : Type u) [AddCommMonoid M] (m : ℕ)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((tuplesSecond M).map (SegalGamma.segalMorphism m β)).app k) := by
  refine (isWeakEquivalence_pi_lift_discrete_map_iff
    (fun (β : Fin m) (a : Fin ((k.unop 1).len + 1) → Fin m → M) (j : Fin ((k.unop 1).len + 1)) =>
      (gammaOfMonoid M).map (SegalGamma.segalMorphism m β) (a j))).2 ⟨fun a b h => ?_, fun c => ?_⟩
  · funext j β
    have := congrFun (congrFun (congrFun h β) j) 0
    simpa [gammaOfMonoid_map_segalMorphism] using this
  · refine ⟨fun j β => c β j 0, ?_⟩
    funext β j i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact gammaOfMonoid_map_segalMorphism M m β _ _

/-- For a monoid `M` with two different elements, the value at `⟨1⟩` of the tuples put in the
second direction is not a 2-fold Segal space: where the first index is `0` it still depends on
the second, since a pair of two different elements is not constant. -/
theorem not_isNFoldSegal_tuplesSecond_obj_one (M : Type u) [AddCommMonoid M] [Nontrivial M] :
    ¬ IsNFoldSegal ((tuplesSecond M).obj (1 : ℕ)) := by
  intro h
  have h1 := h.2 0 (zeroIndex 2) (fun _ => ⦋1⦌)
  have hb := (isWeakEquivalence_discrete_map_iff
    (fun (a : Fin 1 → Fin 1 → M) (_ : Fin 2) => a 0)).1 h1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  obtain ⟨a, ha⟩ := hb.2 ![fun _ => x, fun _ => y]
  have h0 := congrFun (congrFun ha 0) 0
  have h1' := congrFun (congrFun ha 1) 0
  exact hxy (h0.symm.trans h1')

/-- The tuples of elements of a monoid with two different elements, put in the second
direction, are not a symmetric monoidal 2-fold Segal space, although all their Segal maps are
weak homotopy equivalences: the values are not 2-fold Segal spaces. -/
theorem not_isSymmetricMonoidal_tuplesSecond (M : Type u) [AddCommMonoid M] [Nontrivial M] :
    ¬ IsSymmetricMonoidal (tuplesSecond M) :=
  fun h => not_isNFoldSegal_tuplesSecond_obj_one M (h.1 _)

/-! ### A symmetric monoidal category with morphisms that are not identities

The preordered commutative monoids give symmetric monoidal 1-fold Segal spaces whose values are
neither constant nor, in general, complete. -/

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The value at `⟨1⟩` of the functor of a preordered commutative monoid with two different
comparable elements is not essentially constant: the inequality is a morphism that is not an
identity. -/
theorem not_isEssentiallyConstant_orderedGamma_obj_one {x y : M} (hxy : x ≤ y) (hne : x ≠ y) :
    ¬ IsEssentiallyConstant ((orderedGamma M).obj (1 : ℕ)) := by
  intro h
  have h1 : IsWeakEquivalence (discrete.map
      ((orderNerve (MonoidChain M 1)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)) :=
    h fun _ => ⦋1⦌
  obtain ⟨v, hv⟩ := ((isWeakEquivalence_discrete_map_iff _).1 h1).2
    (orderNerve.edge (MonoidChain.ofList [x] 1) (MonoidChain.ofList [y] 1)
      ((MonoidChain.le_iff_one _ _).2 (by
        rwa [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry])))
  have e0 := congrArg (fun c : Fin 2 →o MonoidChain M 1 => (c 0).1 0 1) hv
  have e1 := congrArg (fun c : Fin 2 →o MonoidChain M 1 => (c 1).1 0 1) hv
  have e := e0.symm.trans e1
  simp only [orderNerve.edge] at e
  exact hne ((MonoidChain.ofList_one_entry x).symm.trans
    (e.trans (MonoidChain.ofList_one_entry y)))

/-- The value at `⟨1⟩` of the functor of a preordered commutative monoid with two different
elements that are related in both directions is not complete: the two elements are isomorphic
objects that are not equal. -/
theorem not_isCompleteNFoldSegal_orderedGamma_obj_one {x y : M} (hxy : x ≤ y) (hyx : y ≤ x)
    (hne : x ≠ y) : ¬ IsCompleteNFoldSegal ((orderedGamma M).obj (1 : ℕ)) := by
  intro h
  have hc : IsCompleteSegalSpace (orderSpace (MonoidChain M 1)) :=
    (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).1 h
  have hle : MonoidChain.ofList [x] 1 ≤ MonoidChain.ofList [y] 1 :=
    (MonoidChain.le_iff_one _ _).2 (by
      rwa [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry])
  have hge : MonoidChain.ofList [y] 1 ≤ MonoidChain.ofList [x] 1 :=
    (MonoidChain.le_iff_one _ _).2 (by
      rwa [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry])
  have hinv : IsInvertible (orderSpace (MonoidChain M 1)) (orderNerve.edge _ _ hle) :=
    (HoArrow.isIso_ofEdge_iff _).1 ((HoArrow.isIso_iff_hi_le_lo (leArrow _ _ hle)).2 hge)
  obtain ⟨v, hv⟩ := (((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible
    (orderNerve (MonoidChain M 1))).1 hc).2 _).1 hinv
  have e0 := congrArg (fun c : Fin 2 →o MonoidChain M 1 => (c 0).1 0 1) hv
  have e1 := congrArg (fun c : Fin 2 →o MonoidChain M 1 => (c 1).1 0 1) hv
  have e := e0.symm.trans e1
  simp only [orderNerve.edge] at e
  exact hne ((MonoidChain.ofList_one_entry x).symm.trans
    (e.trans (MonoidChain.ofList_one_entry y)))

end Ordered

/-- The natural numbers under addition, ordered as usual, are a symmetric monoidal 1-fold Segal
space that is not constant in its simplicial direction. -/
theorem isSymmetricMonoidal_orderedGamma_nat_and_not_isEssentiallyConstant :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℕ)) ∧
      ¬ IsEssentiallyConstant ((orderedGamma (Multiplicative ℕ)).obj (1 : ℕ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _,
    not_isEssentiallyConstant_orderedGamma_obj_one _
      (x := Multiplicative.ofAdd 0) (y := Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd_le.2 (Nat.zero_le 1)) (by decide)⟩

/-- The integers under addition with the preorder in which any two integers are related: a
symmetric monoidal category in which all objects are isomorphic. -/
def ChaoticInt : Type := Multiplicative ℤ

instance : CommMonoid ChaoticInt := inferInstanceAs (CommMonoid (Multiplicative ℤ))

instance : Preorder ChaoticInt where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance : MulLeftMono ChaoticInt := ⟨fun _ _ _ _ => trivial⟩

/-- A symmetric monoidal 1-fold Segal space need not have complete values: the integers with
any two of them related form one whose value at `⟨1⟩` is not complete. -/
theorem isSymmetricMonoidal_orderedGamma_chaoticInt_and_not_isCompleteNFoldSegal :
    IsSymmetricMonoidal (orderedGamma ChaoticInt) ∧
      ¬ IsCompleteNFoldSegal ((orderedGamma ChaoticInt).obj (1 : ℕ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _,
    not_isCompleteNFoldSegal_orderedGamma_obj_one _
      (x := (Multiplicative.ofAdd (0 : ℤ) : ChaoticInt))
      (y := (Multiplicative.ofAdd (1 : ℤ) : ChaoticInt)) trivial trivial
      (fun h => absurd (Multiplicative.ofAdd.injective h) (by decide))⟩

/-- The Segal maps of a symmetric monoidal n-fold Segal space are Dwyer–Kan equivalences: for
every `m`, the map of n-uple simplicial spaces from `A⟨m⟩` to the product of `m` copies of
`A⟨1⟩` induced by the Segal morphisms is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_pi_lift_of_isSymmetricMonoidal {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (h : IsSymmetricMonoidal A) (m : ℕ) :
    IsDwyerKanEquivalence
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β) :
        A.obj (SegalGamma.ofNat m) ⟶ ∏ᶜ fun _ : Fin m => A.obj (SegalGamma.ofNat 1)) := by
  have hw : ∀ k, IsWeakEquivalence
      ((Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β) :
        A.obj (SegalGamma.ofNat m) ⟶ ∏ᶜ fun _ : Fin m => A.obj (SegalGamma.ofNat 1)).app k) :=
    fun k => (isWeakEquivalence_pi_lift_app_iff _ _ k).2 (h.2 m k)
  cases n with
  | zero => exact hw _
  | succ n =>
    have hK : ∀ (j : SegalGamma) k, SSet.KanComplex ((A.obj j).obj k) :=
      fun j k => (h.1 j).1.kanComplex_obj 0 k.unop
    exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (hK _)
      (kanComplex_pi_obj _ (fun _ => hK _)) hw

/-- For a functor from `Γ` whose values are complete n-fold Segal spaces, being a symmetric
monoidal n-fold Segal space says that for every `m` the map from `A⟨m⟩` to the product of `m`
copies of `A⟨1⟩` induced by the Segal morphisms is an equivalence, in the sense of Dwyer and
Kan: the condition by which symmetric monoidal complete n-fold Segal spaces are defined. -/
theorem isSymmetricMonoidal_iff_of_isCompleteNFoldSegal {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) :
    IsSymmetricMonoidal A ↔ ∀ m : ℕ, IsDwyerKanEquivalence
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β) :
        A.obj (SegalGamma.ofNat m) ⟶ ∏ᶜ fun _ : Fin m => A.obj (SegalGamma.ofNat 1)) := by
  refine ⟨isDwyerKanEquivalence_pi_lift_of_isSymmetricMonoidal, fun h => ⟨fun m => (hA m).1,
    fun m k => (isWeakEquivalence_pi_lift_app_iff _ _ k).1 ?_⟩⟩
  exact (h m).isWeakEquivalence_app_of_isCompleteNFoldSegal (hA _)
    (ObjectProperty.prop_of_isLimit (P := IsCompleteNFoldSegal.{u} (n := n))
      (limit.isLimit (Discrete.functor fun _ : Fin m => A.obj (SegalGamma.ofNat 1)))
      fun _ => hA _) k

/-- The symmetric monoidal n-fold Segal space of a commutative monoid has complete values. -/
theorem isSymmetricMonoidal_monoidGamma_and_isCompleteNFoldSegal (n : ℕ) (M : Type u)
    [AddCommMonoid M] :
    IsSymmetricMonoidal (monoidGamma n M) ∧
      ∀ m : SegalGamma, IsCompleteNFoldSegal ((monoidGamma n M).obj m) :=
  ⟨isSymmetricMonoidal_monoidGamma n M, fun _ => isCompleteNFoldSegal_const_discrete n _⟩

/-- The levelwise condition on the Segal maps asks more than Dwyer–Kan equivalences when the
values are not complete. The constant `Γ`-object on the nerve, with discrete levels, of the
category with two objects and exactly one arrow between any two of them has 1-fold Segal spaces
as values, and its Segal map for `m = 0`, from this nerve to the empty product, is a Dwyer–Kan
equivalence. But at the level `(0)` this map sends two points to one, so it is no weak homotopy
equivalence there, and the constant `Γ`-object is not symmetric monoidal. -/
theorem isDwyerKanEquivalence_pi_lift_and_not_isSymmetricMonoidal_const_discreteSpace :
    (∀ m : SegalGamma, IsNFoldSegal (((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (Codiscrete Bool)))).obj m)) ∧
    IsDwyerKanEquivalence (Pi.lift fun β : Fin 0 => ((Functor.const SegalGamma).obj
        (discreteSpace.obj (nerve (Codiscrete Bool)))).map (SegalGamma.segalMorphism 0 β) :
      discreteSpace.obj (nerve (Codiscrete Bool)) ⟶
        ∏ᶜ fun _ : Fin 0 => discreteSpace.obj (nerve (Codiscrete Bool))) ∧
    ¬ IsSymmetricMonoidal ((Functor.const SegalGamma).obj
      (discreteSpace.obj (nerve (Codiscrete Bool)))) := by
  refine ⟨fun _ => isNFoldSegal_discreteSpace_nerve _, ?_, fun h => ?_⟩
  · have hG := not_isWeakEquivalence_nerveMap_codiscrete_bool_app.1
    -- the levels of the nerve of the one-point category and of the empty product are points
    have hP : ∀ K, IsTerminal ((discreteSpace.obj (nerve (Discrete PUnit))).obj K) := fun K => by
      have : Unique ((nerve (Discrete PUnit)).obj (op (K.unop 0))) :=
        ⟨⟨(Functor.const _).obj ⟨⟨⟩⟩⟩, fun F => Functor.punit_ext' _ _⟩
      exact IsTerminal.ofUniqueHom (fun W => { app := fun _ => ↾fun _ =>
          (default : (nerve (Discrete PUnit)).obj (op (K.unop 0))) })
        fun W m => by
          ext
          exact Subsingleton.elim (α := (nerve (Discrete PUnit)).obj (op (K.unop 0))) _ _
    have hT : ∀ K, IsTerminal
        ((∏ᶜ fun _ : Fin 0 => discreteSpace.obj (nerve (Codiscrete Bool))).obj K) := fun K =>
      IsTerminal.ofIso (IsTerminal.ofUniqueHom (fun W => Pi.lift fun i => i.elim0)
        fun W m => Pi.hom_ext _ _ fun i => i.elim0) (piObjIso _ K).symm
    let H : discreteSpace.obj (nerve (Discrete PUnit)) ⟶
        ∏ᶜ fun _ : Fin 0 => discreteSpace.obj (nerve (Codiscrete Bool)) :=
      Pi.lift fun i => i.elim0
    have : ∀ K, IsIso (H.app K) := fun K =>
      ⟨(hP K).from _, (hP K).hom_ext _ _, (hT K).hom_ext _ _⟩
    have : IsIso H := NatIso.isIso_of_isIso_app H
    have e : (Pi.lift fun β : Fin 0 => ((Functor.const SegalGamma).obj
        (discreteSpace.obj (nerve (Codiscrete Bool)))).map (SegalGamma.segalMorphism 0 β) :
      discreteSpace.obj (nerve (Codiscrete Bool)) ⟶
        ∏ᶜ fun _ : Fin 0 => discreteSpace.obj (nerve (Codiscrete Bool))) =
        discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool))) ≫ H :=
      Pi.hom_ext _ _ fun i => i.elim0
    rw [e]
    exact hG.comp_isIso H
  · have hw := isWeakEquivalence_obj_zero_to_stdSimplex_zero h (op (zeroIndex 1))
      (SSet.stdSimplex.isTerminalObj₀.from _)
    have hb := (IsWeakEquivalence.bijective_mapπ₀ hw).1
    have hsub : Subsingleton (SSet.π₀ (Δ[0] : SSet.{0})) := by
      have : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
        ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      exact congrArg SSet.π₀.mk (Subsingleton.elim _ _)
    have h₁ : SSet.π₀.mk (X := discrete.obj ((nerve (Codiscrete Bool)) _⦋0⦌))
        (nerveEquiv.symm ⟨true⟩) = SSet.π₀.mk (nerveEquiv.symm ⟨false⟩) :=
      hb (Subsingleton.elim _ _)
    have h₂ : (nerveEquiv.symm ⟨true⟩ : (nerve (Codiscrete Bool)) _⦋0⦌) = nerveEquiv.symm ⟨false⟩ :=
      (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv _) h₁).trans
        (π₀DiscreteEquiv_mk _))
    exact Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective h₂))

end HigherCat

/-! ### Closed manifolds under disjoint union -/

namespace AdditionalLemmas

open CategoryTheory HigherCat HigherBord Opposite Simplicial

/-- **Closed manifolds under disjoint union.** The bordisms of Calaque and Scheimbauer that are cut
along no direction are the closed `n`-dimensional submanifolds of `ℝ^∞`, in smooth families. They
form a symmetric monoidal space: the Segal map sends disjoint manifolds `M_1, …, M_m` to the list
of them, and there is room in `ℝ^∞` to make any `m` manifolds disjoint. -/
theorem isSymmetricMonoidal_closedManifolds (n : ℕ) : IsSymmetricMonoidal (PBordGamma n 0) := by
  refine ⟨fun m => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun m K => ?_⟩
  have : IsIso (PBordGamma.single (n := n) K) :=
    ⟨PBordGamma.entry 0 _, PBordGamma.single_entry _, PBordGamma.entry_single _⟩
  have e : (Limits.Pi.lift fun β : Fin m =>
      ((PBordGamma n 0).map (SegalGamma.segalMorphism m β)).app K) =
      (Limits.Pi.lift fun β : Fin m => PBordGamma.entry (n := n) β K) ≫
        Limits.Pi.map fun _ : Fin m => PBordGamma.single (n := n) K :=
    Limits.Pi.hom_ext _ _ fun β => by simp [PBordGamma.map_segalMorphism_app]
  rw [e]
  exact (PBordGamma.isWeakEquivalence_pi_lift_entry n m K).comp (isWeakEquivalence_of_isIso _)

/-- The closed manifolds map, by weak homotopy equivalences, to a symmetric monoidal space whose
values are Kan complexes, so complete. -/
theorem exists_isSymmetricMonoidal_isCompleteNFoldSegal_closedManifolds (n : ℕ) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0) (i : PBordGamma n 0 ⟶ B),
      (∀ m K, IsWeakEquivalence ((i.app m).app K)) ∧ IsSymmetricMonoidal B ∧
        ∀ m, IsCompleteNFoldSegal (B.obj m) := by
  obtain ⟨B, i, hi, hB⟩ := exists_isWeakEquivalence_app_app_kanComplex (PBordGamma n 0)
  refine ⟨B, i, hi, ⟨fun m => ⟨fun j => j.elim0, fun j => j.elim0⟩, fun m K => ?_⟩, fun m =>
    ⟨⟨fun j => j.elim0, fun j => j.elim0⟩, fun k => hB m (op k), fun j => j.elim0⟩⟩
  have : ∀ _ : Fin m, SSet.KanComplex ((B.obj (1 : ℕ)).obj K) := fun _ => hB _ K
  refine IsWeakEquivalence.of_comp_left (hi m K) ?_
  have e : (i.app m).app K ≫ (Limits.Pi.lift fun β : Fin m =>
      (B.map (SegalGamma.segalMorphism m β)).app K) =
      (Limits.Pi.lift fun β : Fin m =>
        ((PBordGamma n 0).map (SegalGamma.segalMorphism m β)).app K) ≫
        Limits.Pi.map fun _ : Fin m => (i.app (1 : ℕ)).app K :=
    Limits.Pi.hom_ext _ _ fun β => by simp
  rw [e]
  exact ((isSymmetricMonoidal_closedManifolds n).2 m K).comp
    (isWeakEquivalence_pi_map_of_kanComplex_target fun _ => hi _ K)

/-- The space of closed manifolds of dimension zero is not connected: no path joins the empty
manifold to the point. -/
theorem exists_π₀_ne_closedManifolds :
    ∃ x y : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ)),
      SSet.π₀.mk x ≠ SSet.π₀.mk y :=
  ⟨_, _, PBordGamma.mk_single_ne_mk_single (PBord.total_emptyVertex 0 0 (op (zeroIndex 0)))
    (PBord.total_boxVertex_zero_nonempty fun i => i.elim0)⟩

end AdditionalLemmas
