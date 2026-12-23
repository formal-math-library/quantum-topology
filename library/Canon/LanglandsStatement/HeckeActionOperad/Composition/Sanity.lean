import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject.Sanity
import Canon.LanglandsStatement.HeckeActionOperad.PairObject.Sanity

/-!
# Tests for convolution, diagonals and the composition of Hecke maps

Convolving and acting is acting in turn, with the first colour first and at the first labels.  The
chains of modifications over it are the convolution diagram, a fibre product of two Hecke stacks
over the stack of bundles, and those over the two actions are the two Hecke stacks.  Each of these
maps has a universal property.

Restricting a colour and acting is acting and restricting the module; convolution restricted to
the disjoint locus is the exterior product, where no colour comes before the other and each fills
one cluster.  The disjoint locus has a universal property, and the restrictions are all operations
between colours, or modules, with points.
-/

namespace LanglandsStatement.HeckeActionOperad.Composition.Sanity

universe u w

open CategoryTheory InfinityCat PairObject.Sanity

/-- Convolution puts the first colour first. -/
theorem convolve_order (n m : ℕ) :
    (convolveMap.{w} n m).points.before (0 : Fin 1) (0 : Fin (n + m + 1 + 1)) (0 : Fin 2)
        (1 : Fin 2) ∧
      ¬ (convolveMap.{w} n m).points.before (0 : Fin 1) (0 : Fin (n + m + 1 + 1)) (1 : Fin 2)
        (0 : Fin 2) :=
  ⟨⟨⟨(0 : Fin (n + 1)), trivial⟩, ⟨(0 : Fin (m + 1)), trivial⟩, Nat.zero_lt_one⟩,
    fun h => Nat.not_lt_zero _ h.2.2⟩

/-- Convolution puts the labels of the first colour of the pair first, then those of the second. -/
theorem convolve_labels (n m : ℕ) (i : ((pairObject.{w} n m).points.colour (0 : Fin 2)).Label)
    (j : ((pairObject.{w} n m).points.colour (1 : Fin 2)).Label) :
    ((convolveMap.{w} n m).points.label (0 : Fin 2) (0 : Fin 1) rfl i).val = i.val ∧
      ((convolveMap.{w} n m).points.label (1 : Fin 2) (0 : Fin 1) rfl j).val = n + 1 + j.val :=
  ⟨rfl, rfl⟩

/-- On positions, with the module last, these operations are the maps `m ⊗ id`, `id ⊗ a` and `a` of
an algebra with a module: the two colours are multiplied, or the first one acts, and then the
other one. -/
theorem positionsMap_eq (n m : ℕ) :
    (positionsMap (convolveMap.{w} n m) = fun x : Fin 3 => some (![0, 0, 1] x : Fin 2)) ∧
      (positionsMap (actFirstMap.{w} n m) = fun x : Fin 3 => some (![1, 0, 1] x : Fin 2)) ∧
      positionsMap (actSecondMap.{w} n m) = fun _ : Fin 2 => some (0 : Fin 1) := by
  refine ⟨funext fun (x : Fin 3) => ?_, funext fun (x : Fin 3) => ?_, funext fun (x : Fin 2) => ?_⟩
  · match x with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · match x with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · match x with
    | 0 => rfl
    | 1 => rfl

/-- The colour acting second gets the last labels, the module keeps the first ones. -/
theorem actSecond_labels (n m : ℕ) (j : Fin (m + 1)) :
    (actSecondMap.{w} n m).act (0 : Fin 1) = some (rightLabel n m) ∧
      (rightLabel n m j).val = n + 1 + j.val ∧
      ∀ i : Fin (n + 1), ((actSecondMap.{w} n m).label i).val = i.val :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Between the two actions the module has the labels of the first colour and the second colour is
left, so this is not the module alone. -/
theorem laterObject_shape (n m : ℕ) :
    (laterObject.{w} n m).size = n + 1 ∧ (laterObject.{w} n m).points = (heckeObject m).points ∧
      laterObject.{w} n m ≠ moduleObject (n + 1) :=
  ⟨rfl, rfl, fun h => Nat.one_ne_zero (congrArg (fun o => o.points.index.card) h)⟩

/-- The colour acting first keeps its labels and the other colour is kept. -/
theorem actFirst_labels (n m : ℕ) (i : Fin (n + 1)) :
    ((actFirstMap.{w} n m).act (0 : Fin 2)).map (fun l => l i) = some i ∧
      (actFirstMap.{w} n m).act (1 : Fin 2) = none :=
  ⟨rfl, rfl⟩

/-- After convolution the first colour acts before the second, each at its own labels. -/
theorem convolve_eq_acting (n m : ℕ) : convolveMap.{w} n m ≫ heckeMap (n + m + 1) =
    acting (some (leftLabel n m)) (some (rightLabel n m)) false := by
  have act : ∀ a : Fin 2, (convolveMap.{w} n m ≫ heckeMap (n + m + 1)).act a =
      some (unionLabel n m a) := fun a =>
    (compAct_of_index (convolveMap n m) (heckeMap _) (b := (0 : Fin 1)) rfl).trans rfl
  have h := acting_eq (convolveMap.{w} n m ≫ heckeMap (n + m + 1)) (r := false)
    (iff_of_false (fun ⟨_, _, h⟩ => ?_) Bool.false_ne_true)
  · rw [act, act] at h
    exact h.symm
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, -, h | ⟨-, j, -, -, h⟩⟩
    exacts [(nomatch h), (nomatch h), h.elim, Nat.not_lt_zero _ h]

/-- Acting in turn, the first colour acts before the second, each at its own labels. -/
theorem actFirst_eq_acting (n m : ℕ) : actFirstMap.{w} n m ≫ actSecondMap n m =
    acting (some (leftLabel n m)) (some (rightLabel n m)) false := by
  have h₀ : (actFirstMap.{w} n m ≫ actSecondMap n m).act (0 : Fin 2) = some (leftLabel n m) :=
    (compAct_of_none (actFirstMap n m) (actSecondMap n m) (a := (0 : Fin 2)) rfl).trans rfl
  have h₁ : (actFirstMap.{w} n m ≫ actSecondMap n m).act (1 : Fin 2) = some (rightLabel n m) :=
    (compAct_of_index (actFirstMap n m) (actSecondMap n m) (a := (1 : Fin 2)) (b := (0 : Fin 1))
      rfl).trans rfl
  have h := acting_eq (actFirstMap.{w} n m ≫ actSecondMap n m) (r := false)
    (iff_of_false (fun ⟨_, _, h⟩ => ?_) Bool.false_ne_true)
  · rw [h₀, h₁] at h
    exact h.symm
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', h, h', -⟩
    exacts [(nomatch h), (nomatch h), (nomatch h')]

/-- Convolving and acting is acting in turn. -/
theorem convolve_hecke (n m : ℕ) :
    convolveMap.{w} n m ≫ heckeMap (n + m + 1) = actFirstMap n m ≫ actSecondMap n m :=
  (convolve_eq_acting n m).trans (actFirst_eq_acting n m).symm

/-- The labels of the two colours are complementary. -/
lemma bijective_labels (n m : ℕ) :
    Function.Bijective (Sum.elim (leftLabel n m) (rightLabel n m)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun j => ?_, by simp; omega⟩
  by_cases h : j.val < n + 1
  · exact ⟨Sum.inl ⟨j, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j.val - (n + 1), by omega⟩, Fin.ext (by simp; omega)⟩

section Chains

open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre HeckeStackChains
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)

/-- Convolution followed by the Hecke map, as an operation with the module as output. -/
noncomputable abbrev convolveOperation (n m : ℕ) : ModuleOperation.{w} :=
  ⟨pairObject n m, moduleObject (n + m + 1 + 1), convolveMap n m ≫ heckeMap (n + m + 1)⟩

/-- The action of the first colour as an operation with the module as output. -/
abbrev actFirstOperation (n m : ℕ) : ModuleOperation.{w} :=
  ⟨pairObject n m, laterObject n m, actFirstMap n m⟩

/-- The action of the second colour as an operation with the module as output. -/
abbrev actSecondOperation (n m : ℕ) : ModuleOperation.{w} :=
  ⟨laterObject n m, moduleObject (n + m + 1 + 1), actSecondMap n m⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] (n m : ℕ)

/-- **The chains over convolution followed by the Hecke map are the convolution diagram**, which is
the fibre product of two Hecke stacks over the stack of bundles: the bundle is modified at `n + 1`
points, and the modified bundle at `m + 1` others. -/
theorem convolve_chains :
    ∃ F : (curveFibre X (hopfGroup k H) (convolveOperation n m)).toBasedCategory ⥤ᵇ
        (fiberProduct (newBundle X H n) (oldBundle X H m)).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((fiberProductFst _ _).comp (oldBundle X H n)) = cutFunctor (GlobalCut.start _) ∧
        F.comp ((fiberProductSnd _ _).comp (newBundle X H m)) = cutFunctor (finish _) := by
  rw [convolveOperation, convolve_eq_acting]
  exact bothAct_false_chains X H (bijective_labels n m)

/-- **The chains over the first action are the Hecke stack** at `n + 1` points. -/
theorem actFirst_chains :
    ∃ F : (curveFibre X (hopfGroup k H) (actFirstOperation n m)).toBasedCategory ⥤ᵇ
        (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (oldBundle X H n) = cutFunctor (GlobalCut.start _) ∧
        F.comp (newBundle X H n) = cutFunctor (finish _) ∧
        F.comp (heckePoints X (hopfGroup k H) _) = tupleFunctor X (hopfGroup k H) _ :=
  exists_isEquivalence_heckeStack ⟨(0 : Fin 2), Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩,
    fun (a : Fin 2) h => match a, h with
      | 0, _ => rfl
      | 1, h => nomatch h.1⟩, fun j => iff_of_true ⟨_, rfl, j, rfl⟩ ⟨⟨j⟩, rfl⟩⟩

/-- The modification, of a bundle that comes with `n + 1` further points. -/
noncomputable abbrev modificationPart :=
  fiberProductFst (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (m + 1)))).toFinal
    (pointsStack X (ULift.{u} (Fin (n + 1)))).toFinal

/-- **The chains over the second action are the Hecke stack** at `m + 1` points, with `n + 1`
further points, which the bundles had already. -/
theorem actSecond_chains :
    ∃ F : (curveFibre X (hopfGroup k H) (actSecondOperation n m)).toBasedCategory ⥤ᵇ
        ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (m + 1)))).prod
          (pointsStack X (ULift.{u} (Fin (n + 1))))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((modificationPart X H n m).comp (oldBundle X H m)) =
          cutFunctor (GlobalCut.start _) ∧
        F.comp ((modificationPart X H n m).comp (newBundle X H m)) = cutFunctor (finish _) := by
  obtain ⟨F, hF, h₀, h₁, -⟩ := exists_isEquivalence_prod (X := X) (H := H)
    (ρ := actSecondOperation n m) ⟨(0 : Fin 1), Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩,
      fun (a : Fin 1) _ => Subsingleton.elim a 0⟩, reaches_iff rfl⟩
    (bijective_down (bijective_labels n m))
  exact ⟨F, hF, h₀, h₁⟩

end Chains

/-- An operation after convolution is determined by the composite. -/
lemma convolveMap_comp_injective (n m : ℕ) {Z : HeckeActionOperad.{w}}
    {g g' : heckeObject.{w} (n + m + 1) ⟶ Z} (h : convolveMap n m ≫ g = convolveMap n m ≫ g') :
    g = g' := by
  have hl : ∀ (k : pairObject.{w} n m ⟶ Z) (g : heckeObject.{w} (n + m + 1) ⟶ Z),
      k = convolveMap n m ≫ g → ∀ (a : Fin 2) b hk hg i,
        k.points.label a b hk i = g.points.label (0 : Fin 1) b hg (unionLabel n m a i) := by
    rintro _ g rfl a b hk hg i
    exact FactorisationOperad.Hom.comp_label (convolveMap n m).points g.points
      (a := a) (b := (0 : Fin 1)) rfl hg i
  have ha : ∀ a : Fin 2, compAct (convolveMap n m) g a = compAct (convolveMap n m) g' a := fun a =>
    congrArg (fun k => k.act a) h
  have hi : g.points.index (0 : Fin 1) = g'.points.index (0 : Fin 1) :=
    congrArg (fun k => k.points.index (0 : Fin 2)) h
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun (a : Fin 1) => ?_)
      (fun (a : Fin 1) b k k' i => ?_) fun b j (a : Fin 1) (a' : Fin 1) => ?_)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 1) (a' : Fin 1) => ?_
  · exact Subsingleton.elim 0 a ▸ hi
  · obtain rfl := Subsingleton.elim 0 a
    obtain ⟨a, i, rfl⟩ := exists_unionLabel_eq n m i
    exact (hl _ g rfl a b k k i).symm.trans (hl _ g' h a b k k' i)
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (FactorisationOperad.Hom.before_irrefl _ _ _ _)
      (FactorisationOperad.Hom.before_irrefl _ _ _ _)
  · obtain rfl := Subsingleton.elim 0 a
    have hc : ∀ (g : heckeObject.{w} (n + m + 1) ⟶ Z) (a : Fin 2), compAct (convolveMap n m) g a =
        (g.act (0 : Fin 1)).map fun l i => l (unionLabel n m a i) := fun g a =>
      compAct_of_index (convolveMap n m) g (b := (0 : Fin 1)) rfl
    have h₀ := (hc g 0).symm.trans ((ha 0).trans (hc g' 0))
    have h₁ := (hc g 1).symm.trans ((ha 1).trans (hc g' 1))
    rcases hg : g.act (0 : Fin 1) with _ | l <;> rcases hg' : g'.act (0 : Fin 1) with _ | l' <;>
      rw [hg, hg'] at h₀ h₁
    · exact nomatch h₀
    · exact nomatch h₀
    · refine congrArg some (funext fun i => ?_)
      obtain ⟨a, i, rfl⟩ := exists_unionLabel_eq n m i
      match a, i with
      | 0, i => exact congrFun (Option.some_injective _ h₀) i
      | 1, i => exact congrFun (Option.some_injective _ h₁) i
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)

/-- **Convolution treats the two colours of a pair as one**: an operation from the pair that treats
them alike, and never puts the second one first, is convolution followed by one operation. -/
theorem existsUnique_convolveMap_comp_eq (n m : ℕ) {Z : HeckeActionOperad.{w}}
    (f : pairObject.{w} n m ⟶ Z) (hi : f.points.index (0 : Fin 2) = f.points.index (1 : Fin 2))
    (ha : (f.act (0 : Fin 2)).isSome = (f.act (1 : Fin 2)).isSome)
    (h : ¬ f.before (1 : Fin 2) (0 : Fin 2))
    (h' : ∀ b j, ¬ f.points.before b j (1 : Fin 2) (0 : Fin 2)) :
    ∃! g : heckeObject (n + m + 1) ⟶ Z, convolveMap n m ≫ g = f := by
  have hia : ∀ a : Fin 2, f.points.index (0 : Fin 2) = f.points.index a := fun a => match a with
    | 0 => rfl
    | 1 => hi
  have hz : ∀ b, f.points.index (0 : Fin 2) = some b →
      ∃ z : Fin (n + m + 1 + 1) → (Z.points.colour b).Label,
        ∀ (a : Fin 2) e i, z (unionLabel n m a i) = f.points.label a b e i := fun b e => by
    obtain ⟨z, h₀, h₁⟩ := HeckeStackChains.exists_joined_tuple (bijective_labels n m)
      (f.points.label (0 : Fin 2) b e) (f.points.label (1 : Fin 2) b (hi ▸ e))
    exact ⟨z, fun a _ i => match a, i with
      | 0, i => congrFun h₀ i
      | 1, i => congrFun h₁ i⟩
  choose z hz using hz
  obtain ⟨x, hx⟩ : ∃ x : Option (Fin (n + m + 1 + 1) → Fin Z.size),
      ∀ a : Fin 2, (x.map fun l i => l (unionLabel n m a i)) = f.act a := by
    rcases h₀ : f.act (0 : Fin 2) with _ | l₀ <;> rcases h₁ : f.act (1 : Fin 2) with _ | l₁
    · exact ⟨none, fun a => match a with
        | 0 => h₀.symm
        | 1 => h₁.symm⟩
    · exact nomatch h₀ ▸ h₁ ▸ ha
    · exact nomatch h₀ ▸ h₁ ▸ ha
    · obtain ⟨l, e₀, e₁⟩ := HeckeStackChains.exists_joined_tuple (bijective_labels n m) l₀ l₁
      exact ⟨some l, fun a => match a with
        | 0 => (congrArg some e₀).trans h₀.symm
        | 1 => (congrArg some e₁).trans h₁.symm⟩
  obtain ⟨g, hgi, hgl, hga⟩ : ∃ g : heckeObject.{w} (n + m + 1) ⟶ Z,
      g.points.index (0 : Fin 1) = f.points.index (0 : Fin 2) ∧
      (∀ b e e', g.points.label (0 : Fin 1) b e = z b e') ∧ g.act (0 : Fin 1) = x :=
    ⟨{points :=
        { index := fun _ => f.points.index (0 : Fin 2)
          label := fun _ b e => z b e
          reflects := fun _ _ _ _ _ _ => trivial
          isHecke_eq_false := fun _ => f.points.isHecke_eq_false (0 : Fin 2)
          exists_eq_label := fun b hb j =>
            have ⟨(a : Fin 2), e, i, _, hj⟩ := f.points.exists_eq_label b hb j
            ⟨(0 : Fin 1), (hia a).trans e, unionLabel n m a i, rfl, (hz b _ a e i).trans hj⟩
          before := fun _ _ _ _ => False
          before_congr := fun _ _ _ _ => rfl
          meets_of_before := fun _ _ _ _ h => h.elim
          acyclic := fun a h =>
            (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
          before_trans := fun _ _ _ _ _ h => h.elim
          before_total := fun _ _ a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h }
      scalars := fun i => Fin.elim0 i
      act := fun _ => x
      index_of_act := fun _ e => f.index_of_act (0 : Fin 2) (hx 0 ▸ Option.isSome_map.trans e)
      cluster_of_act := fun _ _ _ _ => trivial
      label := Fin.elim0
      before := fun _ _ => False
      acting_of_before := fun _ _ h => h.elim
      before_irrefl := fun _ h => h
      before_trans := fun _ _ _ h => h.elim
      before_total := fun a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h },
      rfl, fun _ _ _ => rfl, rfl⟩
  have hg : convolveMap n m ≫ g = f := by
    refine PairObject.Sanity.hom_ext (fun a => hgi.trans (hia a)) (fun a b e e' i => ?_)
      (fun a => ?_) ⟨fun ⟨_, _, h⟩ => ?_, fun b j h => ?_⟩ ⟨h, h'⟩
    · refine (FactorisationOperad.Hom.comp_label (convolveMap n m).points g.points (a := a)
        (b := (0 : Fin 1)) rfl e i).trans ?_
      rw [hgl b e ((hia a).trans e')]
      exact hz b _ a e' i
    · refine (compAct_of_index (convolveMap n m) g (b := (0 : Fin 1)) rfl).trans ?_
      rw [hga]
      exact hx a
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, -, h | ⟨-, j, -, -, h⟩⟩
      · exact nomatch h
      · exact nomatch h
      · exact g.before_irrefl b (Subsingleton.elim (α := Fin 1) b' b ▸ h)
      · exact Nat.not_lt_zero _ h
    · obtain ⟨-, -, ⟨c, -, l, -, -, -, -, -, h⟩ | ⟨c, c', -, -, h⟩⟩ := h
      · exact Nat.not_lt_zero _ h
      · exact g.points.before_irrefl b j c (Subsingleton.elim (α := Fin 1) c' c ▸ h)
  exact ⟨g, hg, fun g' e => convolveMap_comp_injective n m (e.trans hg.symm)⟩

/-- **The second action is universal** among the operations to bundles with points by which the
colour acts: each of them is this one followed by one operation on bundles with points. -/
theorem existsUnique_actSecondMap_comp_eq (n m : ℕ) {k : ℕ}
    (f : laterObject.{w} n m ⟶ moduleObject k) (h : (f.act (0 : Fin 1)).isSome) :
    ∃! g : moduleObject (n + m + 1 + 1) ⟶ moduleObject k, actSecondMap n m ≫ g = f := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨z, h₀, h₁⟩ := HeckeStackChains.exists_joined_tuple (bijective_labels n m) f.label l
  have act : ∀ g : moduleObject (n + m + 1 + 1) ⟶ moduleObject k,
      (actSecondMap n m ≫ g).act (0 : Fin 1) = some fun i => g.label (rightLabel n m i) := fun g =>
    (compAct_of_none (actSecondMap n m) g rfl).trans rfl
  refine ⟨ModuleObjectSanity.pullback z, ?_, fun g hg => ModuleObjectSanity.hom_ext g _ ?_⟩
  · refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun _ b => b.elim0)
      fun b => b.elim0) (funext fun i => i.elim0) (fun (a : Fin 1) => ?_) h₀
      fun (a : Fin 1) (a' : Fin 1) => ?_
    · exact (Option.eq_none_iff_forall_ne_some.2 fun b => b.elim0).trans
        (Option.eq_none_iff_forall_ne_some.2 fun b => b.elim0).symm
    · obtain rfl := Subsingleton.elim 0 a
      exact (act _).trans ((congrArg some h₁).trans hl.symm)
    · obtain rfl := Subsingleton.elim a a'
      exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)
  · have e₀ : ∀ i, g.label (leftLabel n m i) = f.label i := congrFun (congrArg Hom.label hg)
    have e₁ : ∀ i, g.label (rightLabel n m i) = l i := congrFun (Option.some_injective _
      ((act g).symm.trans ((congrArg (fun f => f.act (0 : Fin 1)) hg).trans hl)))
    funext j
    obtain ⟨i | i, rfl⟩ := (bijective_labels n m).2 j
    · exact (e₀ i).trans (congrFun h₀ i).symm
    · exact (e₁ i).trans (congrFun h₁ i).symm

/-- The colours acting after the first colour of a pair has acted. -/
lemma compAct_actFirstMap (n m : ℕ) {Z : HeckeActionOperad.{w}} (g : laterObject.{w} n m ⟶ Z) :
    compAct (actFirstMap n m) g (0 : Fin 2) = some g.label ∧
      compAct (actFirstMap n m) g (1 : Fin 2) = g.act (0 : Fin 1) := by
  constructor
  · exact compAct_of_none (actFirstMap n m) g (a := (0 : Fin 2)) rfl
  · refine (compAct_of_index (actFirstMap n m) g (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl).trans ?_
    rcases g.act (0 : Fin 1) with _ | l <;> rfl

/-- An operation is determined by what it does after the first colour of a pair has acted. -/
lemma actFirstMap_comp_injective (n m : ℕ) {Z : HeckeActionOperad.{w}}
    {g g' : laterObject.{w} n m ⟶ Z} (h : actFirstMap n m ≫ g = actFirstMap n m ≫ g') : g = g' := by
  have hl : ∀ (k : pairObject.{w} n m ⟶ Z) (g : laterObject.{w} n m ⟶ Z), k = actFirstMap n m ≫ g →
      ∀ b hk hg i, k.points.label (1 : Fin 2) b hk i = g.points.label (0 : Fin 1) b hg i := by
    rintro _ g rfl b hk hg i
    exact FactorisationOperad.Hom.comp_label (actFirstMap n m).points g.points
      (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl hg i
  have ha : ∀ a : Fin 2, compAct (actFirstMap n m) g a = compAct (actFirstMap n m) g' a := fun a =>
    congrArg (fun k => k.act a) h
  have hi : g.points.index (0 : Fin 1) = g'.points.index (0 : Fin 1) :=
    congrArg (fun k => k.points.index (1 : Fin 2)) h
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun (a : Fin 1) => ?_)
      (fun (a : Fin 1) b k k' i => ?_) fun b j (a : Fin 1) (a' : Fin 1) => ?_)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) ?_ fun (a : Fin 1) (a' : Fin 1) => ?_
  · exact Subsingleton.elim 0 a ▸ hi
  · obtain rfl := Subsingleton.elim 0 a
    exact (hl _ g rfl b k k i).symm.trans (hl _ g' h b k k' i)
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (FactorisationOperad.Hom.before_irrefl _ _ _ _)
      (FactorisationOperad.Hom.before_irrefl _ _ _ _)
  · exact Subsingleton.elim 0 a ▸ ((compAct_actFirstMap n m g).2.symm.trans (ha 1)).trans
      (compAct_actFirstMap n m g').2
  · exact Option.some_injective _ (((compAct_actFirstMap n m g).1.symm.trans (ha 0)).trans
      (compAct_actFirstMap n m g').1)
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)

/-- What is left of a pair after its first colour has acted: every operation from the pair in which
the first colour acts before the second goes through it, in one way. -/
theorem existsUnique_actFirstMap_comp_eq (n m : ℕ) {Z : HeckeActionOperad.{w}}
    (h : pairObject.{w} n m ⟶ Z) (h₀ : (h.act (0 : Fin 2)).isSome)
    (h₁ : ¬ h.before (1 : Fin 2) (0 : Fin 2)) :
    ∃! g : laterObject.{w} n m ⟶ Z, actFirstMap n m ≫ g = h := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h₀
  have hi₀ : h.points.index (0 : Fin 2) = none := h.index_of_act _ h₀
  have hex : ∀ b, (Z.points.colour b).isHecke = true → ∀ j, ∃ e i,
      h.points.label (1 : Fin 2) b e i = j := fun b hb j => by
    obtain ⟨(a : Fin 2), e, i, -, hj⟩ := h.points.exists_eq_label b hb j
    match a, e, i, hj with
    | 0, e, _, _ => exact nomatch hi₀.symm.trans e
    | 1, e, i, hj => exact ⟨e, i, hj⟩
  obtain ⟨g, hgi, hgl, hga, hg⟩ : ∃ g : laterObject.{w} n m ⟶ Z,
      g.points.index (0 : Fin 1) = h.points.index (1 : Fin 2) ∧
      (∀ b e e' i, g.points.label (0 : Fin 1) b e i = h.points.label (1 : Fin 2) b e' i) ∧
      g.act (0 : Fin 1) = h.act (1 : Fin 2) ∧ g.label = l :=
    ⟨{points :=
        { index := fun _ => h.points.index (1 : Fin 2)
          label := fun _ => h.points.label (1 : Fin 2)
          reflects := fun _ _ _ _ _ _ => trivial
          isHecke_eq_false := fun _ => h.points.isHecke_eq_false (1 : Fin 2)
          exists_eq_label := fun b hb j =>
            have ⟨e, i, hj⟩ := hex b hb j
            ⟨(0 : Fin 1), e, i, rfl, hj⟩
          before := fun _ _ _ _ => False
          before_congr := fun _ _ _ _ => rfl
          meets_of_before := fun _ _ _ _ h => h.elim
          acyclic := fun a h =>
            (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
          before_trans := fun _ _ _ _ _ h => h.elim
          before_total := fun _ _ a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h }
      scalars := fun i => Fin.elim0 i
      act := fun _ => h.act (1 : Fin 2)
      index_of_act := fun _ => h.index_of_act (1 : Fin 2)
      cluster_of_act := fun _ _ _ _ => trivial
      label := l
      before := fun _ _ => False
      acting_of_before := fun _ _ h => h.elim
      before_irrefl := fun _ h => h
      before_trans := fun _ _ _ h => h.elim
      before_total := fun a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h },
      rfl, fun _ _ _ _ => rfl, rfl, rfl⟩
  have hgh : actFirstMap n m ≫ g = h := by
    refine hom_ext (fun a => ?_) (fun a b k k' i => ?_) (fun a => ?_)
      ⟨?_, fun b j e => ?_⟩ ⟨h₁, fun b j e => ?_⟩
    · match a with
      | 0 => exact hi₀.symm
      | 1 => exact hgi
    · match a, k, k', i with
      | 0, _, k', _ => exact nomatch hi₀.symm.trans k'
      | 1, k, k', i => exact (FactorisationOperad.Hom.comp_label (actFirstMap n m).points g.points
          (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl (hgi.trans k') i).trans (hgl b _ k' i)
    · match a with
      | 0 => exact (compAct_actFirstMap n m g).1.trans (hg ▸ hl.symm)
      | 1 => exact (compAct_actFirstMap n m g).2.trans hga
    · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, h, -⟩⟩ <;> exact nomatch h
    · obtain ⟨-, -, e, -⟩ := FactorisationOperad.Hom.meets_of_before _ b j _ _ e
      exact nomatch e
    · obtain ⟨-, -, e, -⟩ := h.points.meets_of_before b j _ _ e
      exact nomatch hi₀.symm.trans e
  exact ⟨g, hgh, fun g' e => actFirstMap_comp_injective n m (e.trans hgh.symm)⟩

/-- The two sets of labels are in two clusters of the disjoint colour. -/
theorem disjoint_clusters (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    ¬ ((disjointObject.{w} n m).points.colour (0 : Fin 1)).cluster
      (leftLabel n m i) (rightLabel n m j) := fun h => by
  have h' : decide (i.val < n + 1) = decide (n + 1 + j.val < n + 1) := h
  rw [decide_eq_true i.isLt, decide_eq_false (by omega)] at h'
  exact nomatch h'

/-- In the exterior product no colour comes before the other. -/
theorem exterior_unordered (n m : ℕ) (j : Fin (n + m + 1 + 1)) :
    ¬ (exteriorMap.{w} n m).points.before (0 : Fin 1) j (0 : Fin 2) (1 : Fin 2) := by
  rintro ⟨⟨(i : Fin (n + 1)), hi⟩, ⟨(i' : Fin (m + 1)), hi'⟩, -⟩
  exact disjoint_clusters n m i i' (Setoid.trans' _ hi (Setoid.symm' _ hi'))

/-- Restricting the colour and acting is acting and restricting the module. -/
theorem diagonal_hecke {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) (hp : Function.Surjective p) :
    heckeMap.{w} n ≫ moduleDiagonal p = colourDiagonal p hp ≫ heckeMap m := by
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of rfl (fun _ b => Fin.elim0 b)
    fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) ?_ (funext fun i => Fin.elim0 i)
    fun (a : Fin 1) (a' : Fin 1) => ?_
  · intro (a : Fin 1)
    change compAct (heckeMap.{w} n) (moduleDiagonal p) a =
      compAct (colourDiagonal p hp) (heckeMap m) a
    rw [compAct_of_none (heckeMap n) (moduleDiagonal p) (a := a) rfl,
      compAct_of_index (colourDiagonal p hp) (heckeMap m) (a := a) (b := (0 : Fin 1)) rfl]
    rfl
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false ((heckeMap.{w} n ≫ moduleDiagonal p).before_irrefl a)
      ((colourDiagonal.{w} p hp ≫ heckeMap m).before_irrefl a)

/-- Convolution on the disjoint locus is the exterior product. -/
theorem convolve_disjoint (n m : ℕ) :
    convolveMap.{w} n m ≫ disjointMap n m = exteriorMap n m := by
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of rfl
      (fun (a : Fin 2) (b : Fin 1) h h' i => ?_) fun (b : Fin 1) j (a : Fin 2) (a' : Fin 2) => ?_)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) rfl fun (a : Fin 2) (a' : Fin 2) => ?_
  · exact (FactorisationOperad.compLabel_eq (convolveMap n m).points (disjointMap n m).points
      (a := a) (b := (0 : Fin 1)) rfl (congrArg some (Subsingleton.elim (α := Fin 1) 0 b)) i).trans
      rfl
  · constructor
    · rintro ⟨⟨-, _, i, hi⟩, ⟨-, _, i', hi'⟩, h⟩
      rw [FactorisationOperad.compLabel_eq (convolveMap n m).points (disjointMap n m).points
        (a := a) (b := (0 : Fin 1)) rfl (congrArg some (Subsingleton.elim (α := Fin 1) 0 b))] at hi
      rw [FactorisationOperad.compLabel_eq (convolveMap n m).points (disjointMap n m).points
        (a := a') (b := (0 : Fin 1)) rfl
        (congrArg some (Subsingleton.elim (α := Fin 1) 0 b))] at hi'
      rcases h with ⟨c, -, l, -, -, -, -, -, hlt⟩ | ⟨c, c', -, -, -, -, hlt⟩
      · exact ⟨⟨i, hi⟩, ⟨i', hi'⟩, hlt⟩
      · obtain rfl := Subsingleton.elim (α := Fin 1) c c'
        exact absurd hlt (lt_irrefl _)
    · rintro ⟨⟨i, hi⟩, ⟨i', hi'⟩, hlt⟩
      have hb : (disjointMap.{w} n m).points.index (0 : Fin 1) = some b :=
        congrArg some (Subsingleton.elim (α := Fin 1) 0 b)
      refine ⟨(FactorisationOperad.meets_comp_iff _ _).2
          ⟨isHecke_pair n m a, (0 : Fin 1), rfl, hb, i, hi⟩,
        (FactorisationOperad.meets_comp_iff _ _).2
          ⟨isHecke_pair n m a', (0 : Fin 1), rfl, hb, i', hi'⟩,
        Or.inl ⟨(0 : Fin 1), hb, unionLabel n m a i, rfl, rfl, hi, ⟨i, trivial⟩, ⟨i', trivial⟩,
          hlt⟩⟩
  · exact (compAct_of_index (convolveMap n m) (disjointMap n m) (a := a) (b := (0 : Fin 1))
      rfl).trans rfl
  · exact iff_of_false (fun h => nomatch h.1.1) fun h => h

/-- In the exterior product each of the two colours fills one cluster. -/
theorem exterior_cluster_iff (n m : ℕ) (a a' : Fin 2)
    (i : ((pairObject.{w} n m).points.colour a).Label)
    (i' : ((pairObject.{w} n m).points.colour a').Label) :
    Quotient.mk ((disjointObject.{w} n m).points.colour (0 : Fin 1)).cluster
        ((exteriorMap n m).points.label a (0 : Fin 1) rfl i) =
      Quotient.mk _ ((exteriorMap n m).points.label a' (0 : Fin 1) rfl i') ↔ a = a' := by
  have hl : ∀ i : Fin (n + 1), decide ((leftLabel n m i).val < n + 1) = true := fun i =>
    decide_eq_true i.isLt
  have hr : ∀ j : Fin (m + 1), decide ((rightLabel n m j).val < n + 1) = false := fun j =>
    decide_eq_false (Nat.not_lt.2 (Nat.le_add_right _ _))
  refine Quotient.eq.trans ?_
  match a, a', i, i' with
  | 0, 0, i, i' => exact iff_of_true ((hl i).trans (hl i').symm) rfl
  | 1, 1, i, i' => exact iff_of_true ((hr i).trans (hr i').symm) rfl
  | 0, 1, i, i' => exact iff_of_false (disjoint_clusters.{w} n m i i') fun h => nomatch h
  | 1, 0, i, i' =>
    exact iff_of_false (fun h => disjoint_clusters.{w} n m i' i (Setoid.symm' _ h))
      fun h => nomatch h

/-- The disjoint colour has two clusters, however many labels. -/
theorem card_clusters (n m : ℕ) :
    Nat.card (Quotient ((disjointObject.{w} n m).points.colour (0 : Fin 1)).cluster) = 2 := by
  let f : Fin 2 → Quotient ((disjointObject.{w} n m).points.colour (0 : Fin 1)).cluster := fun a =>
    Quotient.mk _ ((exteriorMap n m).points.label a (0 : Fin 1) rfl ⟨0, Nat.succ_pos _⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a a' h => (exterior_cluster_iff n m a a' _ _).1 h, fun q => ?_⟩
    induction q using Quotient.ind with
    | _ j =>
      obtain ⟨a, i, rfl⟩ := exists_unionLabel_eq n m j
      exact ⟨a, (exterior_cluster_iff n m a a _ i).2 rfl⟩
  exact (Nat.card_eq_of_bijective f hf).symm.trans (Nat.card_fin 2)

/-- Universal property of the disjoint locus: an operation that keeps a colour with both sets of
labels factors through it exactly when it sends the two sets to different clusters. -/
theorem exists_disjointMap_comp_eq_iff (n m : ℕ) {Z : HeckeActionOperad.{w}}
    (f : heckeObject.{w} (n + m + 1) ⟶ Z) (b : Fin Z.points.index.card)
    (hb : f.points.index (0 : Fin 1) = some b) :
    (∃ g : disjointObject n m ⟶ Z, disjointMap n m ≫ g = f) ↔
      ∀ i j, Quotient.mk (Z.points.colour b).cluster
        (f.points.label (0 : Fin 1) b hb (leftLabel n m i)) ≠
          Quotient.mk _ (f.points.label (0 : Fin 1) b hb (rightLabel n m j)) := by
  refine Iff.trans ?_ (forall₂_congr fun i j => not_congr Quotient.eq.symm)
  constructor
  · rintro ⟨g, rfl⟩ i j h
    have hl : ∀ x : Fin (n + m + 1 + 1), (disjointMap n m ≫ g).points.label (0 : Fin 1) b hb x =
        g.points.label (0 : Fin 1) b hb x := fun x =>
      FactorisationOperad.Hom.comp_label (disjointMap n m).points g.points
        (a := (0 : Fin 1)) (b := (0 : Fin 1)) (c := b) rfl hb x
    rw [hl, hl] at h
    exact disjoint_clusters.{w} n m i j (g.points.reflects (0 : Fin 1) b hb _ _ h)
  · intro H
    have hz : ∀ a : Fin 1, f.points.index a = some b := fun a => Subsingleton.elim 0 a ▸ hb
    have hr : ∀ (a : Fin 1) b' (h : f.points.index a = some b') (i i' : Fin (n + m + 1 + 1)),
        (Z.points.colour b').cluster (f.points.label a b' h i) (f.points.label a b' h i') →
          (disjointColour.{w} n m).cluster i i' := fun a b' h i i' hi => by
      obtain rfl := Subsingleton.elim 0 a
      obtain rfl := Option.some_injective _ (hb.symm.trans h)
      have key : ∀ i i' : Fin (n + m + 1 + 1), i.val < n + 1 → ¬ i'.val < n + 1 →
          ¬ (Z.points.colour b).cluster (f.points.label (0 : Fin 1) b hb i)
            (f.points.label (0 : Fin 1) b hb i') := fun i i' h h' hi => by
        have e : i' = rightLabel n m ⟨i'.val - (n + 1), by omega⟩ := Fin.ext (by simp; omega)
        rw [e] at hi
        exact H ⟨i.val, h⟩ _ hi
      change decide (i.val < n + 1) = decide (i'.val < n + 1)
      by_cases h₁ : i.val < n + 1 <;> by_cases h₂ : i'.val < n + 1
      · rw [decide_eq_true h₁, decide_eq_true h₂]
      · exact absurd hi (key i i' h₁ h₂)
      · exact absurd (Setoid.symm' _ hi) (key i' i h₂ h₁)
      · rw [decide_eq_false h₁, decide_eq_false h₂]
    refine ⟨{
      points :=
        { index := f.points.index
          label := f.points.label
          reflects := hr
          isHecke_eq_false := f.points.isHecke_eq_false
          exists_eq_label := f.points.exists_eq_label
          before := f.points.before
          before_congr := f.points.before_congr
          meets_of_before := f.points.meets_of_before
          acyclic := f.points.acyclic
          before_trans := f.points.before_trans
          before_total := f.points.before_total }
      scalars := f.scalars
      act := f.act
      index_of_act := f.index_of_act
      cluster_of_act := fun a ha => absurd ha (not_isSome_act f (hz a))
      label := f.label
      before := f.before
      acting_of_before := f.acting_of_before
      before_irrefl := f.before_irrefl
      before_trans := f.before_trans
      before_total := f.before_total }, ?_⟩
    refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun (a : Fin 1) => ?_)
        (fun (a : Fin 1) c h h' i => ?_) fun b j (a : Fin 1) (a' : Fin 1) => ?_)
      (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
      fun (a : Fin 1) (a' : Fin 1) => ?_
    · obtain rfl := Subsingleton.elim 0 a
      rfl
    · obtain rfl := Subsingleton.elim 0 a
      exact FactorisationOperad.Hom.comp_label (disjointMap n m).points _
        (a := (0 : Fin 1)) (b := (0 : Fin 1)) (c := c) rfl h' i
    · obtain rfl := Subsingleton.elim a a'
      exact iff_of_false (FactorisationOperad.Hom.before_irrefl _ _ _ _)
        (FactorisationOperad.Hom.before_irrefl _ _ _ _)
    · obtain rfl := Subsingleton.elim 0 a
      refine (compAct_of_index (disjointMap n m) _ (a := (0 : Fin 1)) (b := (0 : Fin 1))
        rfl).trans ?_
      rcases f.act (0 : Fin 1) with _ | l <;> rfl
    · obtain rfl := Subsingleton.elim a a'
      exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)

/-- Operations between Hecke colours in one cluster are equal when their labels go to the same
ones. -/
lemma heckeObject_hom_ext {n m : ℕ} {f g : heckeObject.{w} n ⟶ heckeObject m}
    (h : ∀ hf hg i, f.points.label (0 : Fin 1) (0 : Fin 1) hf i =
      g.points.label (0 : Fin 1) (0 : Fin 1) hg i) : f = g := by
  have hi : ∀ f : heckeObject.{w} n ⟶ heckeObject m, ∀ a : Fin 1,
      f.points.index a = some (0 : Fin 1) := fun f a => by
    obtain ⟨a', h', -⟩ := f.points.exists_eq_label (0 : Fin 1) rfl (0 : Fin (m + 1))
    exact Subsingleton.elim (α := Fin 1) a' a ▸ h'
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => (hi f a).trans (hi g a).symm)
      (fun (a : Fin 1) (b : Fin 1) hf hg i => ?_) fun b j (a : Fin 1) (a' : Fin 1) => ?_)
    (funext fun i => Fin.elim0 i) (fun a => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 1) (a' : Fin 1) => ?_
  · obtain rfl := Subsingleton.elim 0 a
    obtain rfl := Subsingleton.elim 0 b
    exact h hf hg i
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (FactorisationOperad.Hom.before_irrefl _ _ _ _)
      (FactorisationOperad.Hom.before_irrefl _ _ _ _)
  · exact (Option.not_isSome_iff_eq_none.1 (not_isSome_act f (hi f a))).trans
      (Option.not_isSome_iff_eq_none.1 (not_isSome_act g (hi g a))).symm
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)

/-- The diagonal of a surjection `p` of labels sends the label `i` of the colour to `p i`. -/
theorem colourDiagonal_label {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1))
    (hp : Function.Surjective p) (i : Fin (n + 1)) :
    (colourDiagonal.{w} p hp).points.label (0 : Fin 1) (0 : Fin 1) rfl i = p i :=
  rfl

/-- Restriction along the identity is the identity. -/
theorem colourDiagonal_id (n : ℕ) :
    colourDiagonal.{w} (id : Fin (n + 1) → Fin (n + 1)) Function.surjective_id =
      𝟙 (heckeObject n) :=
  heckeObject_hom_ext fun _ _ _ => rfl

/-- Restrictions compose. -/
theorem colourDiagonal_comp {n m k : ℕ} (p : Fin (n + 1) → Fin (m + 1))
    (hp : Function.Surjective p) (q : Fin (m + 1) → Fin (k + 1)) (hq : Function.Surjective q) :
    colourDiagonal.{w} p hp ≫ colourDiagonal q hq = colourDiagonal (q ∘ p) (hq.comp hp) :=
  heckeObject_hom_ext fun _ _ i =>
    FactorisationOperad.Hom.comp_label (colourDiagonal p hp).points (colourDiagonal q hq).points
      (a := (0 : Fin 1)) (b := (0 : Fin 1)) (c := (0 : Fin 1)) rfl rfl i

/-- The operations between Hecke colours in one cluster are the diagonals, one for each surjection
of labels. -/
theorem colourDiagonal_bijective (n m : ℕ) :
    Function.Bijective fun p : {p : Fin (n + 1) → Fin (m + 1) // Function.Surjective p} =>
      colourDiagonal.{w} p.1 p.2 := by
  constructor
  · intro p q (h : colourDiagonal p.1 p.2 = colourDiagonal q.1 q.2)
    have key : ∀ f : heckeObject.{w} n ⟶ heckeObject m, f = colourDiagonal q.1 q.2 →
        ∀ h i, f.points.label (0 : Fin 1) (0 : Fin 1) h i = q.1 i := by
      rintro _ rfl _ _
      rfl
    exact Subtype.ext (funext (key _ h rfl))
  · intro f
    have hi : f.points.index (0 : Fin 1) = some (0 : Fin 1) := by
      obtain ⟨a', h', -⟩ := f.points.exists_eq_label (0 : Fin 1) rfl (0 : Fin (m + 1))
      exact Subsingleton.elim (α := Fin 1) a' 0 ▸ h'
    refine ⟨⟨f.points.label (0 : Fin 1) (0 : Fin 1) hi, fun j => ?_⟩,
      heckeObject_hom_ext fun _ _ _ => rfl⟩
    obtain ⟨a, h, i, -, e⟩ := f.points.exists_eq_label (0 : Fin 1) rfl j
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
    exact ⟨i, e⟩

/-- The pullback along a map `p` of labels sends the label `i` of the module to `p i`. -/
theorem moduleDiagonal_label {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) :
    (moduleDiagonal.{w} p).label = p :=
  rfl

/-- The operations between bundles with points are the pullbacks, one for each map of labels. -/
theorem moduleDiagonal_bijective (n m : ℕ) :
    Function.Bijective (moduleDiagonal.{w} : (Fin (n + 1) → Fin (m + 1)) → _) :=
  ⟨fun _ _ h => congrArg Hom.label h, fun f => ⟨f.label, Hom.ext_of
    (FactorisationOperad.Hom.ext_of (funext fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
      fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) (fun a => Fin.elim0 a) rfl
    fun a => Fin.elim0 a⟩⟩

/-- Pullbacks along the identity and along composites. -/
theorem moduleDiagonal_id_comp {n m k : ℕ} (p : Fin (n + 1) → Fin (m + 1))
    (q : Fin (m + 1) → Fin (k + 1)) :
    moduleDiagonal.{w} (id : Fin (n + 1) → Fin (n + 1)) = 𝟙 _ ∧
      moduleDiagonal.{w} p ≫ moduleDiagonal q = moduleDiagonal (q ∘ p) := by
  have key : ∀ {n m : ℕ} {f g : moduleObject.{w} (n + 1) ⟶ moduleObject (m + 1)},
      f.label = g.label → f = g := fun {n m f g} h => by
    obtain ⟨p, rfl⟩ := (moduleDiagonal_bijective n m).2 f
    obtain ⟨q, rfl⟩ := (moduleDiagonal_bijective n m).2 g
    exact congrArg _ h
  exact ⟨key rfl, key rfl⟩

/-- The source restricts along diagonals, which are the surjections of labels: only for these is
the restriction of the module one of the Hecke colour.  The other maps give projections. -/
theorem exists_comp_heckeMap_eq_iff {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) :
    (∃ c : heckeObject.{w} n ⟶ heckeObject m, c ≫ heckeMap m = heckeMap n ≫ moduleDiagonal p) ↔
      Function.Surjective p := by
  refine ⟨fun ⟨c, h⟩ => ?_, fun hp => ⟨_, (diagonal_hecke p hp).symm⟩⟩
  have hi : c.points.index (0 : Fin 1) = some (0 : Fin 1) := by
    obtain ⟨a', h', -⟩ := c.points.exists_eq_label (0 : Fin 1) rfl (0 : Fin (m + 1))
    exact Subsingleton.elim (α := Fin 1) a' 0 ▸ h'
  have h' : compAct c (heckeMap m) (0 : Fin 1) =
      compAct (heckeMap n) (moduleDiagonal p) (0 : Fin 1) :=
    congrArg (fun f => f.act (0 : Fin 1)) h
  rw [compAct_of_index c (heckeMap m) hi,
    compAct_of_none (heckeMap n) (moduleDiagonal p) (a := (0 : Fin 1)) rfl] at h'
  have e : c.points.label (0 : Fin 1) (0 : Fin 1) hi = p := Option.some_injective _ h'
  intro j
  obtain ⟨a, ha, i, -, hj⟩ := c.points.exists_eq_label (0 : Fin 1) rfl j
  obtain rfl := Subsingleton.elim (α := Fin 1) 0 a
  exact ⟨i, (congrFun e i).symm.trans hj⟩

end LanglandsStatement.HeckeActionOperad.Composition.Sanity
