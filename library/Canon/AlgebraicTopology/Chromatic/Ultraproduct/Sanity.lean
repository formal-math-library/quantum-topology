import Canon.AlgebraicTopology.Chromatic.Ultraproduct
import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Sheaves.PresheafOfFunctions

universe v u

open CategoryTheory Limits TopologicalSpace Opposite Filter

section Helpers

/-- A product of categories over an index set with a single element `j₀` is the fibre at `j₀`. -/
theorem nonempty_pi_equivalence_of_forall_eq {J : Type*} (E : J → Type u)
    [∀ j, Category.{v} (E j)] (j₀ : J) (h : ∀ j, j = j₀) : Nonempty ((∀ j, E j) ≌ E j₀) := by
  have : (Pi.eval E j₀).Faithful :=
    ⟨fun {a b} f g hfg => funext fun j => by obtain rfl := h j; exact hfg⟩
  have : (Pi.eval E j₀).Full :=
    ⟨fun {a b} g => ⟨fun j => by obtain rfl := h j; exact g, rfl⟩⟩
  have : (Pi.eval E j₀).EssSurj :=
    ⟨fun y => ⟨fun j => by obtain rfl := h j; exact y, ⟨Iso.refl _⟩⟩⟩
  have : (Pi.eval E j₀).IsEquivalence := {}
  exact ⟨(Pi.eval E j₀).asEquivalence⟩

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X]

/-- For discrete `X`, the extension `βX → Ultrafilter X` of `pure`. -/
noncomputable def stoneCechToUltrafilter : StoneCech X → Ultrafilter X :=
  stoneCechExtend (β := Ultrafilter X) (g := pure) continuous_of_discreteTopology

/-- The extension `βX → Ultrafilter X` is continuous. -/
theorem continuous_stoneCechToUltrafilter : Continuous (stoneCechToUltrafilter (X := X)) :=
  continuous_stoneCechExtend _

/-- The extension sends `ι x` to the principal ultrafilter at `x`. -/
theorem stoneCechToUltrafilter_stoneCechUnit (x : X) :
    stoneCechToUltrafilter (stoneCechUnit x) = pure x :=
  stoneCechExtend_stoneCechUnit _ x

/-- The basic clopen `Â = {U ∈ βX | A ∈ U}` of the Stone–Čech compactification of a discrete
space, read through the identification of `βX` with the ultrafilters on `X`. -/
def basicOpenStoneCech (A : Set X) : Opens (StoneCech X) :=
  ⟨stoneCechToUltrafilter ⁻¹' {u | A ∈ u},
    (ultrafilter_isOpen_basic A).preimage continuous_stoneCechToUltrafilter⟩

/-- `ι x ∈ Â` iff `x ∈ A`, i.e. `ι⁻¹ Â = A`. -/
theorem mem_basicOpenStoneCech_unit (A : Set X) (x : X) :
    stoneCechUnit x ∈ basicOpenStoneCech A ↔ x ∈ A := by
  change A ∈ stoneCechToUltrafilter (stoneCechUnit x) ↔ x ∈ A
  rw [stoneCechToUltrafilter_stoneCechUnit, Ultrafilter.mem_pure]

/-- For discrete `X`, `ι : X → βX` is injective. -/
theorem stoneCechUnit_injective_of_discrete :
    Function.Injective (stoneCechUnit : X → StoneCech X) := fun a b hab => by
  have h := (mem_basicOpenStoneCech_unit {a} a).2 (Set.mem_singleton a)
  rw [hab, mem_basicOpenStoneCech_unit] at h
  exact (Set.mem_singleton_iff.1 h).symm

/-- For discrete `X`, each `ι x` is an isolated point of `βX` (`{ι x}` is the basic clopen of
`{x}`). -/
theorem isOpen_singleton_stoneCechUnit (x : X) :
    IsOpen ({stoneCechUnit x} : Set (StoneCech X)) := by
  have hV := (basicOpenStoneCech ({x} : Set X)).isOpen
  have hsub : ((basicOpenStoneCech ({x} : Set X)) : Set (StoneCech X)) ⊆ {stoneCechUnit x} := by
    refine (Dense.open_subset_closure_inter denseRange_stoneCechUnit hV).trans
      (closure_minimal ?_ isClosed_singleton)
    rintro _ ⟨hy, y, rfl⟩
    have hyx := Set.mem_singleton_iff.1 ((mem_basicOpenStoneCech_unit {x} y).1 hy)
    exact Set.mem_singleton_iff.2 (congrArg stoneCechUnit hyx)
  have heq : ((basicOpenStoneCech ({x} : Set X)) : Set (StoneCech X)) = {stoneCechUnit x} :=
    hsub.antisymm (Set.singleton_subset_iff.2
      ((mem_basicOpenStoneCech_unit _ x).2 (Set.mem_singleton x)))
  exact heq ▸ hV

end Helpers

/-- The subsets of `X` containing a fixed point `x₀` form an ultrafilter, the principal
ultrafilter at `x₀`. -/
theorem Ultrafilter.exists_forall_mem_iff_mem {X : Type*} (x₀ : X) :
    ∃ U : Ultrafilter X, ∀ s : Set X, s ∈ U ↔ x₀ ∈ s :=
  ⟨pure x₀, fun _ => Ultrafilter.mem_pure⟩

/-- The remainder of the Stone–Čech compactification of a finite space is empty. -/
theorem stoneCechRemainder_eq_empty_of_finite (X : Type u) [TopologicalSpace X] [Finite X] :
    stoneCechRemainder X = ∅ := by
  have hc : IsClosed (Set.range (stoneCechUnit : X → StoneCech X)) :=
    (Set.finite_range _).isClosed
  have hu : Set.range (stoneCechUnit : X → StoneCech X) = Set.univ := by
    rw [← hc.closure_eq]
    exact Dense.closure_eq denseRange_stoneCechUnit
  simp [stoneCechRemainder, hu]

/-- The remainder `∂βℕ` is non-empty: it contains a non-principal ultrafilter. -/
theorem stoneCechRemainder_nat_nonempty : (stoneCechRemainder ℕ).Nonempty := by
  have hpc : Continuous (pure : ℕ → Ultrafilter ℕ) := continuous_of_discreteTopology
  have hg : Continuous (stoneCechExtend hpc) := continuous_stoneCechExtend hpc
  have hsub : Set.range (pure : ℕ → Ultrafilter ℕ) ⊆ Set.range (stoneCechExtend hpc) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨stoneCechUnit n, stoneCechExtend_stoneCechUnit hpc n⟩
  have hsurj : Set.range (stoneCechExtend hpc) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← Dense.closure_eq (denseRange_pure (α := ℕ))]
    exact closure_minimal hsub (isCompact_range hg).isClosed
  obtain ⟨b, hb⟩ : hyperfilter ℕ ∈ Set.range (stoneCechExtend hpc) := by
    rw [hsurj]; exact Set.mem_univ _
  refine ⟨b, ?_⟩
  show b ∉ Set.range stoneCechUnit
  rintro ⟨n, rfl⟩
  rw [stoneCechExtend_stoneCechUnit] at hb
  have h1 : ({n}ᶜ : Set ℕ) ∈ hyperfilter ℕ :=
    compl_mem_hyperfilter_of_finite (Set.finite_singleton n)
  rw [← hb, Ultrafilter.mem_pure] at h1
  exact h1 rfl

section NaiveCompletion

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X]

/-- For discrete `X` and the presheaf of functions with fibres `T x`, the sections of the naive
completion over the basic clopen `Â ⊆ βX` are `∏_{x ∈ A} T x`, the term of (6.19). -/
theorem naiveCompletion_presheafToTypes_basicOpen (T : X → Type) (A : Set X) :
    Nonempty ((TopCat.presheafToTypes (TopCat.of X) T).naiveCompletion.obj
      (op (basicOpenStoneCech A)) ≃ ∀ x : A, T x) :=
  ⟨{ toFun := fun f a => f ⟨a.1, (mem_basicOpenStoneCech_unit A a.1).2 a.2⟩
     invFun := fun g x => g ⟨x.1, (mem_basicOpenStoneCech_unit A x.1).1 x.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The sections of a naive completion over the empty open set of `βY` are those of `F` over `∅`:
for the presheaf of functions, a single section. -/
theorem naiveCompletion_presheafToTypes_bot_subsingleton {Y : TopCat.{0}} (T : Y → Type) :
    Subsingleton ((TopCat.presheafToTypes Y T).naiveCompletion.obj (op ⊥)) :=
  ⟨fun _ _ => funext fun x => by
    have hx : stoneCechUnit x.1 ∈ ((⊥ : Opens (StoneCech Y)) : Set (StoneCech Y)) := x.2
    rw [Opens.coe_bot] at hx
    exact absurd hx (Set.notMem_empty _)⟩

end NaiveCompletion

/-- Over the empty open set, `∏_{x ∈ ∅} D x` has a single object. -/
theorem presheafToCat_obj_bot_subsingleton (Y : TopCat.{0}) (D : Y → Cat.{v, u}) :
    Subsingleton ((TopCat.presheafToCat Y D).obj (op ⊥)) :=
  ⟨fun _ _ => funext fun x => by
    have hx : x.1 ∈ ((⊥ : Opens Y) : Set Y) := x.2
    rw [Opens.coe_bot] at hx
    exact absurd hx (Set.notMem_empty _)⟩

/-- Over an isolated point `{y}` of a discrete space, the sections are the fibre `D y`. -/
theorem presheafToCat_obj_singleton {Y : TopCat.{0}} [DiscreteTopology Y] (D : Y → Cat.{v, u})
    (y : Y) : Nonempty ((TopCat.presheafToCat Y D).obj (op ⟨{y}, isOpen_discrete _⟩) ≌ D y) :=
  nonempty_pi_equivalence_of_forall_eq (fun z : {z : Y // z ∈ ({y} : Set Y)} => (D z : Type u))
    ⟨y, Set.mem_singleton y⟩ fun z => Subtype.ext (Set.mem_singleton_iff.1 z.2)

section MoravaLocal

local notation "𝒫" => Subtype Nat.Prime

local notation "β𝒫" => TopCat.of (StoneCech 𝒫)

variable (C : 𝒫 → Type u) [∀ p, Category.{v} (C p)] [∀ p, Preadditive (C p)]
  [∀ p, HasShift (C p) ℤ] [∀ p, MonoidalCategory (C p)] (K : ∀ p, C p)

/-- The sections of the bundle over the basic clopen `Â ⊆ βP` are `∏_{p ∈ A} Sp_{K(n)}`. -/
theorem moravaLocalBundle_obj_basicOpen (A : Set 𝒫) :
    Nonempty ((moravaLocalBundle C K).obj (op (basicOpenStoneCech A)) ≌
      ∀ p : A, (isKLocal (K p.1)).FullSubcategory) :=
  ⟨(Pi.equivalenceOfEquiv
    (fun s : {x : 𝒫 // stoneCechUnit x ∈ basicOpenStoneCech A} =>
      (isKLocal (K s.1)).FullSubcategory)
    (Equiv.subtypeEquivRight fun x => (mem_basicOpenStoneCech_unit A x).symm)).symm⟩

/-- The global sections of the bundle are the product `∏_p Sp_{K(n)}` over all primes. -/
theorem moravaLocalBundle_obj_top :
    Nonempty ((moravaLocalBundle C K).obj (op ⊤) ≌ ∀ p : 𝒫, (isKLocal (K p)).FullSubcategory) :=
  ⟨(Pi.equivalenceOfEquiv
    (fun s : {x : 𝒫 // stoneCechUnit x ∈ (⊤ : Opens (StoneCech 𝒫))} =>
      (isKLocal (K s.1)).FullSubcategory)
    ⟨fun p => ⟨p, Opens.mem_top _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩).symm⟩

/-- At the principal ultrafilter `ι p`, the ultraproduct `∏_U Sp_{K(n)}` is `Sp_{K(n)}` at `p`. -/
theorem moravaLocalUltraproduct_stoneCechUnit (p : 𝒫)
    [HasColimit ((OpenNhds.inclusion (X := β𝒫) (stoneCechUnit p)).op ⋙ moravaLocalBundle C K)] :
    Nonempty (moravaLocalUltraproduct C K (stoneCechUnit p) ≌
      (isKLocal (K p)).FullSubcategory) := by
  let N : OpenNhds (X := β𝒫) (stoneCechUnit p) :=
    ⟨⟨{stoneCechUnit p}, isOpen_singleton_stoneCechUnit p⟩, Set.mem_singleton _⟩
  have hT : IsTerminal (op N) := IsTerminal.ofUniqueHom
    (fun W => (homOfLE (show N.1 ≤ W.unop.1 from fun y hy =>
      (Set.mem_singleton_iff.1 hy) ▸ W.unop.2)).op)
    (fun _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have e₁ : moravaLocalUltraproduct C K (stoneCechUnit p) ≌
      ((OpenNhds.inclusion (X := β𝒫) (stoneCechUnit p)).op ⋙ moravaLocalBundle C K).obj (op N) :=
    Cat.equivOfIso (colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal hT _⟩)
  obtain ⟨e₂⟩ := nonempty_pi_equivalence_of_forall_eq
    (fun s : {x : 𝒫 // stoneCechUnit x ∈ N.1} => (isKLocal (K s.1)).FullSubcategory)
    ⟨p, Set.mem_singleton _⟩
    (fun s => Subtype.ext (stoneCechUnit_injective_of_discrete
      (show stoneCechUnit s.1 = stoneCechUnit p from s.2)))
  exact ⟨e₁.trans e₂⟩

/-- Each `A ∈ U` gives the germ functor `∏_{p ∈ A} Sp_{K(n)} ⥤ ∏_U Sp_{K(n)}`, the leg at `A` of
the colimit (6.19). -/
theorem moravaLocalUltraproduct_germ (A : Set 𝒫) (U : StoneCech 𝒫)
    (hU : U ∈ basicOpenStoneCech A)
    [HasColimit ((OpenNhds.inclusion (X := β𝒫) U).op ⋙ moravaLocalBundle C K)] :
    Nonempty ((∀ p : A, (isKLocal (K p.1)).FullSubcategory) ⥤ moravaLocalUltraproduct C K U) := by
  obtain ⟨e⟩ := moravaLocalBundle_obj_basicOpen C K A
  exact ⟨e.inverse ⋙ (colimit.ι ((OpenNhds.inclusion (X := β𝒫) U).op ⋙ moravaLocalBundle C K)
    (op ⟨basicOpenStoneCech A, hU⟩)).toFunctor⟩

end MoravaLocal

section MoravaLocalNonPrincipal

local notation "𝒫" => Subtype Nat.Prime

local notation "β𝒫" => TopCat.of (StoneCech 𝒫)

variable (C : 𝒫 → Type v) [∀ p, Category.{v} (C p)] [∀ p, Preadditive (C p)]
  [∀ p, HasShift (C p) ℤ] [∀ p, MonoidalCategory (C p)] (K : ∀ p, C p)

/-- At a non-principal ultrafilter `U ∈ ∂βP`, two global sections `X, Y ∈ ∏_p Sp_{K(n)}` that
agree at every prime except `q` have the same image in `∏_U Sp_{K(n)}` under the colimit leg at
`⊤`, since `{q}ᶜ ∈ U`. This fails at the principal ultrafilter `ι q`. The colimit exists here
(`Cat.{v, v}` has colimits), so the `HasColimit` hypothesis of `moravaLocalUltraproduct` is found
by instance search. -/
theorem moravaLocalUltraproduct_leg_top_obj_eq_of_forall_ne (U : StoneCech 𝒫)
    (hU : U ∈ stoneCechRemainder 𝒫) (q : 𝒫) (X Y : (moravaLocalBundle C K).obj (op ⊤))
    (h : ∀ p : 𝒫, p ≠ q → X ⟨p, trivial⟩ = Y ⟨p, trivial⟩) :
    (colimit.ι ((OpenNhds.inclusion (X := β𝒫) U).op ⋙ moravaLocalBundle C K) (op ⟨⊤, trivial⟩) :
        _ ⟶ moravaLocalUltraproduct C K U).toFunctor.obj X =
      (colimit.ι ((OpenNhds.inclusion (X := β𝒫) U).op ⋙ moravaLocalBundle C K)
        (op ⟨⊤, trivial⟩) : _ ⟶ moravaLocalUltraproduct C K U).toFunctor.obj Y := by
  have hq : U ∉ basicOpenStoneCech ({q} : Set 𝒫) := by
    have hsub : ((basicOpenStoneCech ({q} : Set 𝒫)) : Set (StoneCech 𝒫)) ⊆
        {stoneCechUnit q} := by
      refine (Dense.open_subset_closure_inter denseRange_stoneCechUnit
        (basicOpenStoneCech ({q} : Set 𝒫)).isOpen).trans (closure_minimal ?_ isClosed_singleton)
      rintro _ ⟨hy, y, rfl⟩
      have hyq := Set.mem_singleton_iff.1 ((mem_basicOpenStoneCech_unit {q} y).1 hy)
      exact Set.mem_singleton_iff.2 (congrArg stoneCechUnit hyq)
    intro hUq
    exact hU ⟨q, (Set.mem_singleton_iff.1 (hsub hUq)).symm⟩
  have hW : U ∈ basicOpenStoneCech ({q}ᶜ : Set 𝒫) :=
    (Ultrafilter.mem_or_compl_mem (stoneCechToUltrafilter U) {q}).resolve_left hq
  let F := (OpenNhds.inclusion (X := β𝒫) U).op ⋙ moravaLocalBundle C K
  let W : OpenNhds (X := β𝒫) U := ⟨basicOpenStoneCech ({q}ᶜ : Set 𝒫), hW⟩
  let f : op (⟨⊤, trivial⟩ : OpenNhds (X := β𝒫) U) ⟶ op W :=
    (homOfLE (show W.1 ≤ (⊤ : Opens (StoneCech 𝒫)) from le_top)).op
  have hXY : (F.map f).toFunctor.obj X = (F.map f).toFunctor.obj Y := by
    funext s
    exact h s.1 fun hs => ((mem_basicOpenStoneCech_unit _ s.1).1 s.2) hs
  have hw : F.map f ≫ colimit.ι F (op W) = colimit.ι F (op ⟨⊤, trivial⟩) := colimit.w F f
  refine (congrArg (fun g : F.obj (op ⟨⊤, trivial⟩) ⟶ colimit F => g.toFunctor.obj X)
    hw).symm.trans ((congrArg (colimit.ι F (op W)).toFunctor.obj hXY).trans ?_)
  exact congrArg (fun g : F.obj (op ⟨⊤, trivial⟩) ⟶ colimit F => g.toFunctor.obj Y) hw

end MoravaLocalNonPrincipal
