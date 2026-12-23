import Canon.HigherCat.GammaComplete
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlusTarget
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerveSegal

/-!
# The nerve of a category with ordered hom-sets is complete

By antisymmetry a 2-morphism with an inverse is an identity, so the invertible arrows in the
direction of the 2-morphisms are the constant chains, and that direction is complete.  The other
one is the classification diagram of a category.

## Main results

* `CobordismProgram.HalfDualizableTarget.isCompleteNFoldSegal_orderedNerve`
* `CobordismProgram.HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram.HalfDualizableTarget

variable (C : OrderedCat) (a : ℕ)

/-- A sequence of chains of length one all of which are constant. -/
def constantChains : ObjectProperty (Core (Fin (a + 1) ⥤ ChainCat C ⦋1⦌)) := fun e =>
  ∀ ⦃j j' : Fin (a + 1)⦄ (f : j ⟶ j'),
    entries (e.of.map f) (0 : Fin 2) = entries (e.of.map f) (1 : Fin 2)

variable {C a}

/-- An isomorphic sequence of constant chains is constant. -/
theorem constantChains_of_hom {e e' : Core (Fin (a + 1) ⥤ ChainCat C ⦋1⦌)} (γ : e ⟶ e')
    (h : constantChains C a e) : constantChains C a e' := by
  intro j j' f
  have key : ∀ s : Fin 2, entries (e'.of.map f) s =
      entries (γ.iso.inv.app j) s ≫ entries (e.of.map f) s ≫ entries (γ.iso.hom.app j') s := by
    intro s
    have hn : e'.of.map f = γ.iso.inv.app j ≫ e.of.map f ≫ γ.iso.hom.app j' := by
      rw [γ.iso.hom.naturality, Iso.inv_hom_id_app_assoc]
    exact congrArg (fun g => entries g s) hn
  have : IsIso (γ.iso.inv.app j) := inferInstance
  have : IsIso (γ.iso.hom.app j') := inferInstance
  rw [key, key, h f, entries_eq_of_isIso (γ.iso.inv.app j) (0 : Fin 2) (1 : Fin 2),
    entries_eq_of_isIso (γ.iso.hom.app j') (0 : Fin 2) (1 : Fin 2)]

/-- A constant sequence is degenerate. -/
theorem sequenceRestrict_σ_obj_restrict {e : Core (Fin (a + 1) ⥤ ChainCat C ⦋1⦌)}
    (h : constantChains C a e) :
    (sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))).obj
      ((sequenceRestrict C a (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj e) = e := by
  refine congrArg Core.mk (ChainCat.functor_ext (C := C) (b := ⦋1⦌) fun t => ?_)
  refine CategoryTheory.Functor.ext (fun j => rfl) fun j j' f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  show entries (e.of.map f) (0 : Fin 2) = entries (e.of.map f) t
  revert t
  exact Fin.forall_fin_two.2 ⟨rfl, h f⟩

/-- A degenerate sequence is constant. -/
theorem constantChains_sequenceRestrict (x : Core (Fin (a + 1) ⥤ ChainCat C ⦋0⦌)) :
    constantChains C a ((sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))).obj x) :=
  fun _ _ f => congrArg (entries (x.of.map f)) (Subsingleton.elim (α := Fin 1) _ _)

variable (C a)

instance : (sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))).Faithful where
  map_injective {x y} α β h := Core.hom_ext (NatTrans.ext (funext fun j =>
    ChainCat.hom_ext fun s => by
      obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun γ : (sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))).obj x ⟶
        (sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))).obj y =>
          entries (γ.iso.hom.app j) (0 : Fin 2)) h))

instance : (sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))).Full where
  map_surjective {x y} γ := by
    let F := sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1))
    refine ⟨⟨NatIso.ofComponents (fun j => constIso
      ((ChainCat.eval C ⦋1⦌ (0 : Fin 2)).mapIso (γ.iso.app j))) fun {j j'} f => ?_⟩,
      Core.hom_ext (NatTrans.ext (funext fun j => ChainCat.hom_ext fun s =>
        entries_eq_of_isIso (γ.iso.hom.app j) (0 : Fin 2) s))⟩
    refine ChainCat.hom_ext fun s => ?_
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun g => entries g (0 : Fin 2)) (γ.iso.hom.naturality f)

/-- Degenerate sequences, as constant ones, form an equivalent groupoid. -/
theorem isEquivalence_lift_degenerate :
    ((constantChains C a).lift (sequenceRestrict C a (SimplexCategory.σ (0 : Fin 1)))
      constantChains_sequenceRestrict).IsEquivalence where
  essSurj :=
    { mem_essImage := fun G => ⟨_, ⟨eqToIso (ObjectProperty.FullSubcategory.ext
        (sequenceRestrict_σ_obj_restrict G.property))⟩⟩ }

/-- In the direction of the 2-morphisms an arrow is invertible exactly when it is constant. -/
theorem isInvertible_slice_one_iff (k : Fin 2 → SimplexCategory)
    (s : (((orderedNerve.obj C).slice 1 k) _⦋1⦌) _⦋0⦌) :
    IsInvertible ((orderedNerve.obj C).slice 1 k) s ↔
      constantChains C (k 0).len
        ((show ComposableArrows (Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋1⦌)) 0 from s).obj 0) := by
  let G₁ := Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋1⦌)
  let s' : G₁ := (show ComposableArrows G₁ 0 from s).obj 0
  constructor
  · intro h
    obtain ⟨⟨w, h₂, h₁⟩, -⟩ := exists_triangles_of_isInvertible h
    obtain ⟨α⟩ := nonempty_hom_of_π₀_eq (G := G₁) h₂
    obtain ⟨β⟩ := nonempty_hom_of_π₀_eq (G := G₁) h₁.symm
    let W : Fin ((k 0).len + 1) ⥤ ChainCat C ⦋2⦌ :=
      ((show ComposableArrows (Core (Fin ((k 0).len + 1) ⥤ ChainCat C ⦋2⦌)) 0 from w).obj 0).of
    refine constantChains_of_hom α fun j j' f => ?_
    have outer : entries (W.map f) (0 : Fin 3) = entries (W.map f) (2 : Fin 3) :=
      constantChains_of_hom β (constantChains_sequenceRestrict _) f
    show entries (W.map f) (0 : Fin 3) = entries (W.map f) (1 : Fin 3)
    exact le_antisymm ((entries (W.map f)).mono (by decide))
      (outer ▸ (entries (W.map f)).mono (by decide))
  · intro h
    let x := (sequenceRestrict C (k 0).len (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj s'
    have hd := isInvertible_degenerate ((orderedNerve.obj C).slice 1 k)
      (show (((orderedNerve.obj C).slice 1 k) _⦋0⦌) _⦋0⦌ from ComposableArrows.mk₀ x)
    have e : (((orderedNerve.obj C).slice 1 k).σ (0 : Fin 1)).app (op ⦋0⦌)
        (show (((orderedNerve.obj C).slice 1 k) _⦋0⦌) _⦋0⦌ from ComposableArrows.mk₀ x) = s :=
      ComposableArrows.ext₀ (sequenceRestrict_σ_obj_restrict h)
    rwa [e] at hd

/-- The direction of the 2-morphisms is complete. -/
theorem isCompleteSegalSpace_slice_one (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((orderedNerve.obj C).slice 1 k) := by
  obtain ⟨τ, hτ, hτι⟩ := exists_isIso_lift_nerveMap_ι (constantChains C (k 0).len)
    (invSpace ((orderedNerve.obj C).slice 1 k))
    (fun n t => forall_congr' fun i => isInvertible_slice_one_iff C k _)
  have := isEquivalence_lift_degenerate C (k 0).len
  let F := (constantChains C (k 0).len).lift
    (sequenceRestrict C (k 0).len (SimplexCategory.σ (0 : Fin 1)))
    constantChains_sequenceRestrict
  exact .of_comp_ι (isSegalSpace_slice_one C k) (φ := nerveMap F ≫ τ)
    ((Category.assoc _ τ _).trans (congrArg (nerveMap F ≫ ·) hτι))
    ((isWeakEquivalence_nerveMap_of_isEquivalence F).comp (isWeakEquivalence_of_isIso τ))

/-- **The nerve of a category with ordered hom-sets is a complete 2-fold Segal space.** -/
theorem isCompleteNFoldSegal_orderedNerve : IsCompleteNFoldSegal (orderedNerve.obj C) := by
  refine ⟨isNFoldSegal_orderedNerve C, fun k => ?_, fun i k => ?_⟩
  · exact kanComplex_nerve_of_groupoid (Core (Fin ((k 0).len + 1) ⥤ ChainCat C (k 1)))
  · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact isCompleteSegalSpace_classification (ChainCat C (zeroAfter (0 : Fin 2) k 1))
    · exact isCompleteSegalSpace_slice_one C (zeroAfter (1 : Fin 2) k)

/-- The max-plus target is a symmetric monoidal complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_maxPlusGamma :
    IsSymmetricMonoidalComplete maxPlusGamma :=
  ⟨isSymmetricMonoidal_maxPlusGamma, fun _ => isCompleteNFoldSegal_orderedNerve _⟩

end CobordismProgram.HalfDualizableTarget
