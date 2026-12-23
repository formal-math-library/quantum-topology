import Canon.AlgebraicTopology.TQFT.CobordismHypothesis.Delooping
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths
import Canon.Topology.Category.DeltaGenerated.Quillen.TwoOfThree
import Mathlib.CategoryTheory.SingleObj

/-!
# Discrete groups as higher categories

A discrete monoid `M` has a delooping: the nerve of the category with one object and the elements of
`M` as its endomorphisms, constant in all further simplicial directions. A discrete abelian group
`A` is a symmetric monoidal higher category, the special Γ-object `⟨l⟩ ↦ A^l`, and its delooping as
a symmetric monoidal category is the delooping of the monoid.

## Main definitions

* `ComplementaryLemmas.DiscreteGroup.gammaCat A n`: the special Γ-object of an abelian group.
* `ComplementaryLemmas.DiscreteGroup.deloop M n`: the delooping of a monoid.
* `ComplementaryLemmas.DiscreteGroup.barToNerve A n`: the comparison of the two deloopings.
-/

open CategoryTheory Limits Opposite Simplicial SimplexCategory Topology unitInterval

namespace ComplementaryLemmas.DiscreteGroup

/-- Segal's category `Γ^op` of the pointed sets `⟨l⟩ = Option (Fin l)`, based at `none`. -/
abbrev GammaOp := InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

/-- The discrete Delta-generated space on a type. -/
abbrev disc (T : Type) : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.discrete.obj T)

instance discreteTopology_discrete (T : Type) : DiscreteTopology (TopCat.discrete.obj T) := ⟨rfl⟩

instance discreteTopology_disc (T : Type) : DiscreteTopology (disc T) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun a => ?_
  have := (isOpen_discrete ({a} : Set (TopCat.discrete.obj T))).preimage
    (WithGeneratedByTopology.continuous_equiv (X := fun n : ℕ => Fin n → ℝ)
      (Y := TopCat.discrete.obj T))
  exact this

/-- Every path in a discrete space is constant. -/
theorem eq_of_joined_disc {T : Type} (a b : disc T) (h : Joined a b) : a = b :=
  TopCat.eq_of_joined_toDeltaGenerated TopCat.eq_of_joined_discrete a b h

/-- The continuous map of discrete spaces given by a function. -/
def discMap {S T : Type} (g : S → T) : disc S ⟶ disc T :=
  TopCat.toDeltaGenerated.map (TopCat.discrete.map (TypeCat.ofHom g))

theorem discMap_ext {S T : Type} {f g : disc S ⟶ disc T} (h : ∀ s, f.hom.hom s = g.hom.hom s) :
    f = g :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext h))

section Gamma

/-- The map `A^l → A^k` along a pointed map, summing over its fibres. -/
def push {A : Type} [AddCommGroup A] {l k : ℕ} (f : Option (Fin l) → Option (Fin k))
    (a : Fin l → A) : Fin k → A :=
  fun j => ∑ i, if f (some i) = some j then a i else 0

variable {A : Type} [AddCommGroup A]

theorem push_id {l : ℕ} (a : Fin l → A) : push id a = a := by
  funext j; simp [push]

theorem push_comp {l k r : ℕ} (f : Option (Fin l) → Option (Fin k))
    (g : Option (Fin k) → Option (Fin r)) (hg : g none = none) (a : Fin l → A) :
    push (g ∘ f) a = push g (push f a) := by
  funext j
  simp only [push, Function.comp_apply]
  have e : ∀ m : Fin k, (if g (some m) = some j then
      ∑ i, (if f (some i) = some m then a i else 0) else 0) =
      ∑ i, (if g (some m) = some j then (if f (some i) = some m then a i else 0) else 0) :=
    fun m => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Option.eq_none_or_eq_some (f (some i)) with h | ⟨m₀, h⟩
  · simp [h, hg]
  · simp only [h]
    rw [Finset.sum_eq_single m₀ (fun m _ hm => by simp [Ne.symm hm]) (by simp)]
    simp

/-- The spine diagram of a constant simplicial space. -/
abbrev constSpine (Y : DeltaGenerated.{0}) (n : ℕ) :=
  SimplicialObject.spineIndex ((Functor.const SimplexCategoryᵒᵖ).obj Y) n

/-- In the spine limit of a constant simplicial space, the leg at an edge is the leg at its
source. -/
theorem ι_inr_constSpine (Y : DeltaGenerated.{0}) (n : ℕ) (v : Fin n) :
    Multiequalizer.ι (constSpine Y n) (Sum.inr v : (SimplicialObject.spineShape n).L) =
      Multiequalizer.ι (constSpine Y n)
        (Sum.inl v.castSucc : (SimplicialObject.spineShape n).L) := by
  have h : Multiequalizer.ι (constSpine Y n) (Sum.inr v : (SimplicialObject.spineShape n).L) ≫ 𝟙 Y =
      Multiequalizer.ι (constSpine Y n)
        (Sum.inl v.castSucc : (SimplicialObject.spineShape n).L) ≫ 𝟙 Y :=
    Multiequalizer.condition (constSpine Y n) (Sum.inl v : (SimplicialObject.spineShape n).R)
  exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))

/-- In the spine limit of a constant simplicial space, all vertex legs agree. -/
theorem ι_inl_constSpine (Y : DeltaGenerated.{0}) (n : ℕ) (v : Fin (n + 1)) :
    Multiequalizer.ι (constSpine Y n) (Sum.inl v : (SimplicialObject.spineShape n).L) =
      Multiequalizer.ι (constSpine Y n) (Sum.inl 0 : (SimplicialObject.spineShape n).L) := by
  induction v using Fin.induction with
  | zero => rfl
  | succ v ih =>
    have h : Multiequalizer.ι (constSpine Y n)
          (Sum.inr v : (SimplicialObject.spineShape n).L) ≫ 𝟙 Y =
        Multiequalizer.ι (constSpine Y n)
          (Sum.inl v.succ : (SimplicialObject.spineShape n).L) ≫ 𝟙 Y :=
      Multiequalizer.condition (constSpine Y n) (Sum.inr v : (SimplicialObject.spineShape n).R)
    have h' := (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
    exact h'.symm.trans ((ι_inr_constSpine Y n v).trans ih)

/-- The Segal maps of a constant simplicial space are isomorphisms. -/
theorem isIso_segalMap_const (Y : DeltaGenerated.{0}) (n : ℕ) :
    IsIso (SimplicialObject.segalMap ((Functor.const SimplexCategoryᵒᵖ).obj Y) n) := by
  refine ⟨⟨Multiequalizer.ι (constSpine Y n)
    (Sum.inl 0 : (SimplicialObject.spineShape n).L), ?_, ?_⟩⟩
  · exact Multiequalizer.lift_ι _ _ _ _ _
  · refine Multiequalizer.hom_ext _ _ _ fun a => ?_
    erw [Category.assoc, Category.id_comp]
    rcases a with v | v
    · erw [Multiequalizer.lift_ι]
      exact (Category.comp_id _).trans (ι_inl_constSpine Y n v).symm
    · erw [Multiequalizer.lift_ι]
      exact (Category.comp_id _).trans
        ((ι_inl_constSpine Y n v.castSucc).symm.trans (ι_inr_constSpine Y n v).symm)

/-- The collapse `⟨l⟩ → ⟨1⟩` keeping `i`. -/
abbrev collapse {l : ℕ} (i : Fin l) : Option (Fin l) → Option (Fin 1) :=
  fun x => x.bind fun j => if j = i then some 0 else none

variable (A)

/-- The Segal map `A^l → (A^1)^l` is an isomorphism. -/
theorem isIso_special (l : ℕ) :
    IsIso (Pi.lift fun i : Fin l => discMap (push (A := A) (collapse i)) :
      disc (Fin l → A) ⟶ ∏ᶜ fun _ : Fin l => disc (Fin 1 → A)) := by
  let F : Fin l → DeltaGenerated.{0} := fun _ => disc (Fin 1 → A)
  let fs : ∀ i : Fin l, disc (Fin l → A) ⟶ F i := fun i => discMap (push (A := A) (collapse i))
  have hcont : Continuous (Y := (disc (Fin l → A)).obj) fun p : (∏ᶜ F).obj =>
      (fun i => ((Pi.π F i).hom.hom p : Fin 1 → A) 0 : Fin l → A) := by
    refine continuous_discrete_rng.2 fun a => ?_
    have : (fun p : (∏ᶜ F).obj => (fun i => ((Pi.π F i).hom.hom p : Fin 1 → A) 0 :
        Fin l → A)) ⁻¹' {a} = ⋂ i, (Pi.π F i).hom.hom ⁻¹' {fun _ => a i} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iInter]
      constructor
      · rintro h i
        rw [← h]
        funext z
        rw [Fin.fin_one_eq_zero z]
      · intro h
        funext i
        rw [h i]
    refine (congrArg IsOpen this).mpr ?_
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage
      (Pi.π F i).hom.hom.continuous
  let g : ∏ᶜ F ⟶ disc (Fin l → A) := ObjectProperty.homMk (TopCat.ofHom ⟨_, hcont⟩)
  have hπ : ∀ i a, (Pi.π F i).hom.hom ((Pi.lift fs).hom.hom a) = (fs i).hom.hom a :=
    fun i a => congrArg (fun h : disc (Fin l → A) ⟶ F i => h.hom.hom a) (Pi.lift_π fs i)
  refine ⟨⟨g, discMap_ext fun a => funext fun i => ?_, Pi.hom_ext _ _ fun i => ?_⟩⟩
  · show ((Pi.π F i).hom.hom ((Pi.lift fs).hom.hom a) : Fin 1 → A) 0 = a i
    rw [hπ]
    show push (collapse i) a 0 = a i
    simp only [push, collapse, Option.bind_some]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    refine ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun p => funext fun z => ?_))
    rw [Fin.fin_one_eq_zero z]
    show push (collapse i) (fun j => ((Pi.π F j).hom.hom p : Fin 1 → A) 0) 0 = _
    simp [push]
    rfl

/-- The Γ-space `⟨l⟩ ↦ A^l` of a discrete abelian group. -/
def gammaSpace : GammaOp ⥤ DeltaGenerated.{0} where
  obj l := disc (Fin l → A)
  map f := discMap (push f.hom.toFun)
  map_id _ := discMap_ext fun a => push_id a
  map_comp _ g := discMap_ext fun a => push_comp _ _ g.hom.map_point a

/-- A discrete abelian group `A` as a symmetric monoidal (∞,n)-category: the special Γ-object
`⟨l⟩ ↦ A^l`, constant in every simplicial direction. -/
def gammaCat (n : ℕ) : SpecialSegalGammaObject.{0} n where
  toGamma := gammaSpace A ⋙ Functor.const _
  satisfiesStrictSegal l _ _ n :=
    DeltaGeneratedQuillen.p1_weq_iso _ (isIso_segalMap_const ((gammaSpace A).obj l) n)
  globular _ _ _ _ := DeltaGeneratedQuillen.p1_weq_iso _ (inferInstanceAs (IsIso (𝟙 _)))
  special_zero _ := DeltaGenerated.weakHomotopyEquivalences_of_bijective _ (fun _ _ _ => rfl)
    ⟨fun a b _ => Subsingleton.elim (α := Fin 0 → A) a b, fun _ => ⟨fun i => i.elim0, rfl⟩⟩
  special l _ := DeltaGeneratedQuillen.p1_weq_iso _ (isIso_special (A := A) l)

variable {A} in
/-- A homomorphism of discrete abelian groups as a symmetric monoidal functor: the maps
`A^l → B^l`. -/
def gammaMap {B : Type} [AddCommGroup B] (φ : A →+ B) (n : ℕ) :
    (gammaCat A n).toGamma ⟶ (gammaCat B n).toGamma :=
  Functor.whiskerRight
    { app := fun l => discMap (fun a => φ ∘ a)
      naturality := fun l l' f => discMap_ext fun a => funext fun j => by
        show φ (push f.hom.toFun a j) = push f.hom.toFun (fun i => φ (a i)) j
        simp only [push, map_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp }
    (Functor.const _)

end Gamma

section HomSpace

open NFoldSimplicialObject

variable {n : ℕ} (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{0})
  (x y : X.obj fun _ => op ⦋0⦌) (k : Fin n → SimplexCategoryᵒᵖ)

/-- If there is one object only, a morphism is given by its edge: the two paths in the space of
objects are constant. -/
theorem bijective_homSpace_edge (h : Subsingleton ((level X 0).obj k)) :
    Function.Bijective fun p : homSpace X x y k => p.1.2.1 := by
  refine ⟨fun p q e => Subtype.ext (Prod.ext ?_ (Prod.ext e ?_)), fun e => ⟨⟨
    (ContinuousMap.const _ (degen X x k), e, ContinuousMap.const _ (degen X y k)),
    rfl, h.elim _ _, h.elim _ _, rfl⟩, rfl⟩⟩
  · exact ContinuousMap.ext fun t => h.elim _ _
  · exact ContinuousMap.ext fun t => h.elim _ _

/-- If there is one object only and every path in the space of edges is constant, then every path in
the space of morphisms is constant. -/
theorem eq_of_joined_homObject (h : Subsingleton ((level X 0).obj k))
    (h₁ : ∀ a b : (level X 1).obj k, Joined a b → a = b) (a b : (homObject X x y).obj k)
    (hab : Joined a b) : a = b :=
  TopCat.eq_of_joined_toDeltaGenerated (T := (homTop X x y).obj k) (fun p q hpq =>
    (bijective_homSpace_edge X x y k h).1 (h₁ _ _ (hpq.map
      (f := fun p : homSpace X x y k => p.1.2.1) (by fun_prop)))) a b hab

end HomSpace

section Deloop

variable (M : Type) [Monoid M] (n : ℕ)

/-- The delooping of a discrete monoid `M`: the nerve of the category with one object and the
elements of `M` as its endomorphisms in the first direction, constant in the other `n`. -/
def deloop : NFoldSimplicialObject (n + 1) DeltaGenerated.{0} :=
  Pi.eval (fun _ : Fin (n + 1) => SimplexCategoryᵒᵖ) 0 ⋙ nerve (SingleObj M) ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

variable {M} in
/-- The map of deloopings given by a homomorphism. -/
def deloopMap {N : Type} [Monoid N] (φ : M →* N) : deloop M n ⟶ deloop N n :=
  Functor.whiskerLeft _ (Functor.whiskerRight (nerveMap (SingleObj.mapHom _ _ φ)) _)

/-- The object of the delooping of a monoid. -/
def point : (deloop M n).obj fun _ => op ⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star _)

instance subsingleton_deloop_zero (k : Fin n → SimplexCategoryᵒᵖ) :
    Subsingleton ((NFoldSimplicialObject.level (deloop M n) 0).obj k) :=
  ⟨fun _ _ => ComposableArrows.ext₀ (C := SingleObj M) rfl⟩

variable {M} in
/-- The edge of the delooping given by an element of the monoid. -/
def edge (k : Fin n → SimplexCategoryᵒᵖ) (a : M) :
    (NFoldSimplicialObject.level (deloop M n) 1).obj k :=
  (ComposableArrows.mk₁ (X₀ := SingleObj.star M) (X₁ := SingleObj.star M) a :
    ComposableArrows (SingleObj M) 1)

theorem bijective_edge (k : Fin n → SimplexCategoryᵒᵖ) :
    Function.Bijective (edge (M := M) n k) := by
  refine ⟨fun a b h => congrArg (fun p => ComposableArrows.hom (C := SingleObj M) p) h, fun p => ?_⟩
  obtain ⟨X₀, X₁, f, hf⟩ := ComposableArrows.mk₁_surjective (C := SingleObj M) p
  exact ⟨f, hf.symm⟩

end Deloop

section Bar

/-- An edge `j` of the target simplex is pulled back to the edge `k` that it lies over. -/
theorem edgePullback_eq_some_iff {a b : ℕ} (g : Fin (a + 1) →o Fin (b + 1)) (j : Fin b)
    (k : Fin a) : edgePullback g (some j) = some k ↔
      g k.castSucc ≤ j.castSucc ∧ j.castSucc < g k.succ := by
  simp only [edgePullback, Option.bind_some]
  split_ifs with h
  · rw [Option.some_inj, Fin.find_eq_iff]
    refine ⟨fun h' => h'.1, fun hk => ⟨hk, fun i hi hi' => absurd (hi'.2.trans_le
      ((g.monotone (Fin.castSucc_lt_iff_succ_le.1 hi)).trans hk.1)) (lt_irrefl _)⟩⟩
  · simp only [false_iff]
    exact fun hk => h ⟨k, hk⟩

variable {A : Type} [AddCommGroup A]

/-- The sum of the entries of a tuple between two vertices. -/
def between {l : ℕ} (a : Fin l → A) (i j : Fin (l + 1)) : A :=
  ∑ m : Fin l, if i ≤ m.castSucc ∧ m.castSucc < j then a m else 0

theorem between_self {l : ℕ} (a : Fin l → A) (i : Fin (l + 1)) : between a i i = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h => absurd (h.1.trans_lt h.2) (lt_irrefl _)

theorem between_add {l : ℕ} (a : Fin l → A) {i j k : Fin (l + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    between a i j + between a j k = between a i k := by
  rw [between, between, between, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases lt_or_ge m.castSucc j with h | h
  · simp [h, h.trans_le hjk, not_le.2 h]
  · simp [h, not_lt.2 h, hij.trans h]

theorem between_castSucc_succ {l : ℕ} (a : Fin l → A) (m : Fin l) :
    between a m.castSucc m.succ = a m := by
  rw [between, Finset.sum_eq_single m (fun i _ hi => if_neg fun h => hi ?_) (by simp)]
  · simp
  · exact le_antisymm (Fin.castSucc_lt_succ_iff.1 h.2) (Fin.castSucc_le_castSucc_iff.1 h.1)

theorem between_push {b c : ℕ} (g : Fin (b + 1) →o Fin (c + 1)) (a : Fin c → A)
    {i j : Fin (b + 1)} (hij : i ≤ j) :
    between (push (edgePullback g) a) i j = between a (g i) (g j) := by
  have e : ∀ m : Fin b, (if i ≤ m.castSucc ∧ m.castSucc < j then push (edgePullback g) a m else 0) =
      ∑ l, if i ≤ m.castSucc ∧ m.castSucc < j ∧ edgePullback g (some l) = some m then a l else 0 :=
    fun m => by
      split_ifs with h
      · simp [push, h]
      · exact (Finset.sum_eq_zero fun l _ => if_neg fun h' => h ⟨h'.1, h'.2.1⟩).symm
  rw [between, Finset.sum_congr rfl fun m _ => e m, Finset.sum_comm, between]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases hl : edgePullback g (some l) with _ | k
  · have key : ∀ k : Fin b, ¬ (g k.castSucc ≤ l.castSucc ∧ l.castSucc < g k.succ) := fun k hk => by
      rw [(edgePullback_eq_some_iff g l k).2 hk] at hl
      exact Option.some_ne_none _ hl
    rw [if_neg fun h => ?_]
    · simp
    · have : ∀ v : Fin (b + 1), i ≤ v → g v ≤ l.castSucc := fun v => by
        induction v using Fin.induction with
        | zero => exact fun hv => (g.monotone (Fin.zero_le i)).trans h.1
        | succ v ih =>
          intro hv
          rcases hv.eq_or_lt with rfl | hv
          · exact h.1
          · exact not_lt.1 fun h' => key v ⟨ih (Fin.le_castSucc_iff.2 hv), h'⟩
      exact absurd h.2 (not_lt.2 (this j hij))
  · have hk := (edgePullback_eq_some_iff g l k).1 hl
    have iff₁ : i ≤ k.castSucc ↔ g i ≤ l.castSucc := by
      refine ⟨fun h => (g.monotone h).trans hk.1, fun h => not_lt.1 fun h' => ?_⟩
      exact absurd (hk.2.trans_le ((g.monotone (Fin.castSucc_lt_iff_succ_le.1 h')).trans h))
        (lt_irrefl _)
    have iff₂ : k.castSucc < j ↔ l.castSucc < g j := by
      refine ⟨fun h => hk.2.trans_le (g.monotone (Fin.castSucc_lt_iff_succ_le.1 h)),
        fun h => not_le.1 fun h' => ?_⟩
      exact absurd (h.trans_le ((g.monotone h').trans hk.1)) (lt_irrefl _)
    rw [Finset.sum_eq_single k (fun m _ hm => if_neg fun h => hm (Option.some_inj.1 h.2.2).symm)
      (by simp)]
    simp [iff₁, iff₂]

/-- The chain of composable endomorphisms given by a tuple. -/
def barSimplex {l : ℕ} (a : Fin l → A) : ComposableArrows (SingleObj (Multiplicative A)) l where
  obj _ := SingleObj.star _
  map {i j} _ := (Multiplicative.ofAdd (between a i j) : Multiplicative A)
  map_id i := congrArg Multiplicative.ofAdd (between_self a i)
  map_comp f g := (congrArg Multiplicative.ofAdd ((between_add a (leOfHom f)
    (leOfHom g)).symm.trans (add_comm _ _)))

theorem barSimplex_push {b c : ℕ} (g : Fin (b + 1) →o Fin (c + 1)) (a : Fin c → A) :
    barSimplex (push (edgePullback g) a) = g.monotone.functor ⋙ barSimplex a :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    show (Multiplicative.ofAdd (between (push (edgePullback g) a) i j) : Multiplicative A) =
      1 * Multiplicative.ofAdd (between a (g i) (g j)) * 1
    rw [one_mul, mul_one, between_push g a (leOfHom f)]

/-- Every chain of endomorphisms is that of one tuple. -/
theorem bijective_barSimplex (l : ℕ) : Function.Bijective (barSimplex (A := A) (l := l)) := by
  refine ⟨fun a b h => funext fun m => ?_, fun F => ?_⟩
  · have := congrArg (fun F : ComposableArrows (SingleObj (Multiplicative A)) l =>
      (F.map (homOfLE (Fin.castSucc_lt_succ (i := m)).le) : Multiplicative A)) h
    rw [← between_castSucc_succ a m, ← between_castSucc_succ b m]
    exact Multiplicative.ofAdd.injective this
  · refine ⟨fun m => Multiplicative.toAdd
      (F.map (homOfLE (Fin.castSucc_lt_succ (i := m)).le) : Multiplicative A),
      ComposableArrows.ext (fun _ => rfl) fun i hi => ?_⟩
    show (Multiplicative.ofAdd (between _ (Fin.castSucc ⟨i, hi⟩) (Fin.succ ⟨i, hi⟩)) :
      Multiplicative A) = 1 * (F.map' i (i + 1) : Multiplicative A) * 1
    rw [between_castSucc_succ, one_mul, mul_one]
    rfl

variable {B : Type} [AddCommGroup B]

theorem between_comp (φ : A →+ B) {l : ℕ} (a : Fin l → A) (i j : Fin (l + 1)) :
    between (φ ∘ a) i j = φ (between a i j) := by
  rw [between, between, map_sum]
  exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

theorem barSimplex_comp (φ : A →+ B) {l : ℕ} (a : Fin l → A) :
    barSimplex (φ ∘ a) = barSimplex a ⋙ SingleObj.mapHom _ _ φ.toMultiplicative :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    show (Multiplicative.ofAdd (between (φ ∘ a) i j) : Multiplicative B) =
      1 * Multiplicative.ofAdd (φ (between a i j)) * 1
    rw [one_mul, mul_one, between_comp]

variable (A)

/-- The delooping of a discrete abelian group as a symmetric monoidal category maps to its delooping
as a group: a tuple goes to the chain of its entries. -/
def barToNerve (n : ℕ) : (gammaCat A n).delooping ⟶ deloop (Multiplicative A) n where
  app k := discMap fun a : Fin (k 0).unop.len → A => barSimplex a
  naturality _ _ φ := discMap_ext fun a => barSimplex_push (φ 0).unop.toOrderHom a

end Bar

section Commutative

open NFoldSimplicialObject

variable {M : Type} [Monoid M] {n : ℕ}

/-- The level `(j, 0, …, 0)`. -/
abbrev lev (n j : ℕ) : Fin (n + 1) → SimplexCategoryᵒᵖ :=
  (insertCoordinate 0).obj (op ⦋j⦌, fun _ => op ⦋0⦌)

/-- The face maps from the level `(2, 0, …, 0)` to the level `(1, 0, …, 0)`. -/
def face (n : ℕ) (i : Fin 3) : lev n 2 ⟶ lev n 1 :=
  (insertCoordinate 0).map ((δ i).op, 𝟙 _)

/-- The element of the monoid on an edge of its delooping. -/
def elt (e : (deloop M n).obj (lev n 1)) : M :=
  ComposableArrows.hom (C := SingleObj M) (show ComposableArrows (SingleObj M) 1 from e)

/-- The inner face of a triangle in the delooping of a monoid is the product of the outer ones. -/
theorem elt_face_one (s : (deloop M n).obj (lev n 2)) :
    elt (((deloop M n).map (face n 1)).hom.hom s) =
      elt (((deloop M n).map (face n 0)).hom.hom s) *
        elt (((deloop M n).map (face n 2)).hom.hom s) :=
  (show Fin 3 ⥤ SingleObj M from s).map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))

/-- The fold `⟨2⟩ → ⟨1⟩`. -/
def fold : SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋2⦌) ⟶
    SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋1⦌) :=
  InducedCategory.homMk ⟨fun x : Option (Fin 2) => x.map fun _ => (0 : Fin 1), rfl⟩

/-- The collapse `⟨2⟩ → ⟨1⟩` keeping `i`. -/
def keep (i : Fin 2) : SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋2⦌) ⟶
    SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋1⦌) :=
  InducedCategory.homMk ⟨fun x : Option (Fin 2) =>
    x.bind fun j => if j = i then some (0 : Fin 1) else none, rfl⟩

/-- The exchange `⟨2⟩ → ⟨2⟩`. -/
def exchange : SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋2⦌) ⟶
    SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋2⦌) :=
  InducedCategory.homMk ⟨fun x : Option (Fin 2) => (x.map (1 - ·) : Option (Fin 2)), rfl⟩

theorem exchange_fold : exchange ≫ fold = fold :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

theorem exchange_keep (i : Fin 2) : exchange ≫ keep i = keep (1 - i) :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x i; decide))

theorem gammaOfSimplexOp_inner :
    SpecialSegalGammaObject.gammaOfSimplexOp.map (δ (n := 1) 1).op = fold :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

theorem gammaOfSimplexOp_first :
    SpecialSegalGammaObject.gammaOfSimplexOp.map (δ (n := 1) 2).op = keep 0 :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

theorem gammaOfSimplexOp_second :
    SpecialSegalGammaObject.gammaOfSimplexOp.map (δ (n := 1) 0).op = keep 1 :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

/-- Any two objects of a symmetric monoidal category are the entries of a pair, up to paths. -/
theorem exists_pair (C : SpecialSegalGammaObject.{0} n) (k : Fin n → SimplexCategoryᵒᵖ)
    (u : Fin 2 → (C.toGamma.obj (1 : ℕ)).obj k) : ∃ s : (C.toGamma.obj (2 : ℕ)).obj k,
      ∀ i, Joined (((C.toGamma.map (keep i)).app k).hom.hom s) (u i) := by
  let F : Fin 2 → DeltaGenerated.{0} := fun _ => (C.toGamma.obj (1 : ℕ)).obj k
  let f (i : Fin 2) : DeltaGenerated.of PUnit.{1} ⟶ F i :=
    ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{1} (u i)))
  let g (i : Fin 2) : (C.toGamma.obj (2 : ℕ)).obj k ⟶ F i := (C.toGamma.map (keep i)).app k
  obtain ⟨a, ha⟩ := (C.special 2 k).1.2 (ZerothHomotopy.mk ((Pi.lift f).hom.hom PUnit.unit))
  induction a using ZerothHomotopy.rec with | mk s => ?_
  have h : Joined ((Pi.lift g).hom.hom s) ((Pi.lift f).hom.hom PUnit.unit) := Quotient.exact ha
  refine ⟨s, fun i => ?_⟩
  have h' := h.map (Pi.π F i).hom.hom.continuous
  rwa [show (Pi.π F i).hom.hom ((Pi.lift g).hom.hom s) = (g i).hom.hom s from
      congrArg (fun t => t.hom.hom s) (Pi.lift_π g i),
    show (Pi.π F i).hom.hom ((Pi.lift f).hom.hom PUnit.unit) = u i from
      congrArg (fun t => t.hom.hom PUnit.unit) (Pi.lift_π f i)] at h'

/-- The faces of the delooping of a symmetric monoidal category in its first direction. -/
theorem delooping_map_face (C : SpecialSegalGammaObject.{0} n) (i : Fin 3) :
    C.delooping.map (face n i) =
      (C.toGamma.map (SpecialSegalGammaObject.gammaOfSimplexOp.map (δ (n := 1) i).op)).app
        fun _ => op ⦋0⦌ := by
  change (C.toGamma.map (SpecialSegalGammaObject.gammaOfSimplexOp.map (δ (n := 1) i).op)).app
      (fun _ => op ⦋0⦌) ≫ (C.toGamma.obj _).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Composition in a delooping is commutative.** If a delooping `R` of a symmetric monoidal
category maps to the delooping of a discrete monoid and reaches all its edges, then the monoid is
commutative. -/
theorem mul_comm_of_delooping (C : SpecialSegalGammaObject.{0} n)
    {R : NFoldSimplicialObject (n + 1) DeltaGenerated.{0}} (p : R ⟶ C.delooping)
    (hp : levelwiseWeakEquivalences (n + 1) p) (q : R ⟶ deloop M n)
    (hq : ∀ a : M, ∃ f : R.obj (lev n 1), elt ((q.app _).hom.hom f) = a) (a b : M) :
    a * b = b * a := by
  obtain ⟨f, rfl⟩ := hq b
  obtain ⟨g, rfl⟩ := hq a
  obtain ⟨s, hs⟩ := exists_pair C (fun _ => op ⦋0⦌) ![(p.app _).hom.hom f, (p.app _).hom.hom g]
  have lift : ∀ s : C.delooping.obj (lev n 2), ∃ t : R.obj (lev n 2),
      Joined ((p.app _).hom.hom t) s := fun s => by
    obtain ⟨a, ha⟩ := (hp (lev n 2)).1.2 (ZerothHomotopy.mk s)
    induction a using ZerothHomotopy.rec with | mk t => exact ⟨t, Quotient.exact ha⟩
  have reflect : ∀ x y : R.obj (lev n 1), Joined ((p.app _).hom.hom x) ((p.app _).hom.hom y) →
      elt ((q.app _).hom.hom x) = elt ((q.app _).hom.hom y) := fun x y h =>
    congrArg elt (eq_of_joined_disc _ _ (Joined.map (Quotient.exact ((hp (lev n 1)).1.1
      (a₁ := ZerothHomotopy.mk x) (a₂ := ZerothHomotopy.mk y) (Quotient.sound h)))
        (q.app (lev n 1)).hom.hom.continuous))
  have hp' : ∀ (t : R.obj (lev n 2)) (s : C.delooping.obj (lev n 2)) (i : Fin 3),
      Joined ((p.app _).hom.hom t) s → Joined ((p.app _).hom.hom ((R.map (face n i)).hom.hom t))
        (((C.toGamma.map (SpecialSegalGammaObject.gammaOfSimplexOp.map (δ (n := 1) i).op)).app
          fun _ => op ⦋0⦌).hom.hom s) := fun t s i h => by
    have h' := h.map (C.delooping.map (face n i)).hom.hom.continuous
    rw [show (C.delooping.map (face n i)).hom.hom ((p.app _).hom.hom t) =
      (p.app _).hom.hom ((R.map (face n i)).hom.hom t) from
        (congrArg (fun z => z.hom.hom t) (p.naturality (face n i))).symm] at h'
    exact h'.trans (congrArg (fun z => z.hom.hom s) (delooping_map_face C i) ▸ Joined.refl _)
  have hq' : ∀ (t : R.obj (lev n 2)) (i : Fin 3),
      elt ((q.app _).hom.hom ((R.map (face n i)).hom.hom t)) =
        elt (((deloop M n).map (face n i)).hom.hom ((q.app _).hom.hom t)) := fun t i =>
    congrArg (fun z => elt (z.hom.hom t)) (q.naturality (face n i))
  obtain ⟨t, ht⟩ := lift s
  obtain ⟨t', ht'⟩ := lift (((C.toGamma.map exchange).app fun _ => op ⦋0⦌).hom.hom s)
  have ex : ∀ h : SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋2⦌) ⟶
      SpecialSegalGammaObject.gammaOfSimplexOp.obj (op ⦋1⦌),
      ((C.toGamma.map h).app fun _ => op ⦋0⦌).hom.hom
          (((C.toGamma.map exchange).app fun _ => op ⦋0⦌).hom.hom s) =
        ((C.toGamma.map (exchange ≫ h)).app fun _ => op ⦋0⦌).hom.hom s := fun h => by
    rw [C.toGamma.map_comp]
    rfl
  have h0 := hp' t s 0 ht
  have h1 := hp' t s 1 ht
  have h2 := hp' t s 2 ht
  have h0' := hp' t' _ 0 ht'
  have h1' := hp' t' _ 1 ht'
  have h2' := hp' t' _ 2 ht'
  rw [gammaOfSimplexOp_second] at h0 h0'
  rw [gammaOfSimplexOp_inner] at h1 h1'
  rw [gammaOfSimplexOp_first] at h2 h2'
  rw [ex, exchange_keep] at h0' h2'
  rw [ex, exchange_fold] at h1'
  have e := elt_face_one ((q.app _).hom.hom t)
  have e' := elt_face_one ((q.app _).hom.hom t')
  rw [← hq', ← hq', ← hq', reflect _ _ (h0.trans (hs 1)), reflect _ _ (h2.trans (hs 0))] at e
  rw [← hq', ← hq', ← hq', reflect _ _ (h0'.trans (hs 0)), reflect _ _ (h2'.trans (hs 1))] at e'
  rw [← e, ← e']
  exact reflect _ _ (h1.trans h1'.symm)

end Commutative

end ComplementaryLemmas.DiscreteGroup
