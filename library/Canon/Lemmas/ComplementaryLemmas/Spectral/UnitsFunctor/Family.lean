import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.ComponentDiagram
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Units of families of commutative monoids in spaces

A functor of two variables, from finite based sets and a simplicial set `T` to spaces, all of whose
slices are commutative monoids, has a part whose slices are the groups of units: the invertible
components of the values.

## Main results

* `ComplementaryLemmas.SpecialFunctor.exists_units`: the family of the groups of units.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

section Sub

variable {F G : FinBasedSet.Skel ⥤ Type w} (hG : IsSpecial G) {α : F ⟶ G}
  (hα : ∀ n, Function.Injective (α.app (fin n)))

include hG hα

/-- A part of a special functor that is given by a condition on the components is special. -/
theorem isSpecial_of_injective (hr : ∀ n (x : G.obj (fin n)),
    (∀ i, ∃ y, α.app _ y = G.map (FinBasedSet.rho n i) x) → ∃ y, α.app _ y = x) :
    IsSpecial F := by
  refine fun n => ⟨fun x y h => hα n ((hG n).1 (funext fun i => ?_)), fun a => ?_⟩
  · change G.map _ _ = G.map _ _
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact congrArg _ (congrFun h i)
  · obtain ⟨x, hx⟩ := (hG n).2 fun i => α.app _ (a i)
    obtain ⟨y, rfl⟩ := hr n x fun i => ⟨a i, (congrFun hx i).symm⟩
    refine ⟨y, funext fun i => hα 1 ?_⟩
    exact (NatTrans.naturality_apply α _ y).trans (congrFun hx i)

/-- If the elements with invertible components come from the part, its elements are invertible when
they are in the whole. -/
theorem isInvertible_of_injective (hr : ∀ x : G.obj (fin 2),
    (∀ i, IsInvertible G (G.map (FinBasedSet.rho 2 i) x)) → ∃ y, α.app _ y = x)
    {a : F.obj (fin 1)} (ha : IsInvertible G (α.app _ a)) : IsInvertible F a := by
  obtain ⟨b, hb⟩ := (hG.isInvertible_iff_exists _).1 ha
  let := hG.commMonoid
  have hb' : IsInvertible G b := (hG.isInvertible_iff_exists _).2 ⟨_, (mul_comm b _).trans hb⟩
  have key (i : Fin 2) : G.map (FinBasedSet.rho 2 i) (hG.tuple ![α.app _ a, b]) =
      ![α.app _ a, b] i := (congrArg (fun f => G.map f _) (rho_eq i)).trans (hG.map_char_tuple _ i)
  obtain ⟨y, hy⟩ := hr (hG.tuple ![α.app _ a, b]) fun i => by
    rw [key]
    fin_cases i
    exacts [ha, hb']
  refine ⟨y, hα 1 ?_, hα 1 ?_⟩
  · rw [NatTrans.naturality_apply, hy]
    exact key 0
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, hG.map_fold_two,
      hG.map_char_empty, hG.map_char_tuple, hG.map_char_tuple]
    exact hb

end Sub

/-- The shape `⟨n⟩ ↦ (⟨n⟩, t)`. -/
abbrev slice {T : SSet.{w}} (t : T _⦋0⦌) : FinBasedSet.Skel ⥤
    hoFunctor.obj (nerve (AsSmall.{w} FinBasedSet.Skel) ⊗ T) :=
  segalDiagram (lift (𝟙 _) (SSet.const t))

section Slice

variable {T : SSet.{w}}

/-- The functor from the homotopy category of the second factor to the functors on finite based
sets. -/
abbrev sliceFunctor (T : SSet.{w}) : ((truncation 2).obj T).HomotopyCategory ⥤
    FinBasedSet.Skel ⥤ hoFunctor.obj (nerve (AsSmall.{w} FinBasedSet.Skel) ⊗ T) :=
  (Truncated.HomotopyCategory.BinaryProduct.curriedInverse
    ((truncation 2).obj (nerve (AsSmall.{w} FinBasedSet.Skel))) ((truncation 2).obj T)).flip ⋙
      (Functor.whiskeringLeft _ _ _).obj (AsSmall.up ⋙ nerveToHomotopyCategory _)

/-- The slices depend on a vertex of the second factor through its class only. -/
theorem slice_eq (t : T _⦋0⦌) :
    slice t = (sliceFunctor T).obj (Truncated.HomotopyCategory.mk t) := by
  refine Arrow.functor_ext fun m n f => ?_
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk
    (V := (truncation 2).obj (nerve (AsSmall.{w} FinBasedSet.Skel) ⊗ T))
    ((nerve.edgeMk (AsSmall.up.map f)).map (lift (𝟙 _) (SSet.const t))).toTruncated
    (Truncated.Edge.tensor (X := (truncation 2).obj (nerve (AsSmall.{w} FinBasedSet.Skel)))
      (Y := (truncation 2).obj T) (nerve.edgeMk (AsSmall.up.map f)).toTruncated (.id t))
    (Prod.ext rfl (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => T.map θ.op t)
      (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- A morphism between two slices is a map of finite based sets, followed by a natural
transformation of slices. -/
theorem exists_slice_map_comp {t t' : T _⦋0⦌} {m n : FinBasedSet.Skel}
    (u : (slice t).obj m ⟶ (slice t').obj n) :
    ∃ (f : m ⟶ n) (θ : slice t ⟶ slice t'), (slice t).map f ≫ θ.app n = u := by
  have key : ∀ {A B : FinBasedSet.Skel ⥤ hoFunctor.obj (nerve (AsSmall.{w} FinBasedSet.Skel) ⊗ T)},
      A = (sliceFunctor T).obj (Truncated.HomotopyCategory.mk t) →
      B = (sliceFunctor T).obj (Truncated.HomotopyCategory.mk t') →
      ∀ u : A.obj m ⟶ B.obj n, ∃ (f : m ⟶ n) (θ : A ⟶ B), A.map f ≫ θ.app n = u := by
    rintro _ _ rfl rfl u
    let N₂ := (truncation 2).obj (nerve (AsSmall.{w} FinBasedSet.Skel))
    let T₂ := (truncation 2).obj T
    let I := Truncated.HomotopyCategory.BinaryProduct.inverse N₂ T₂
    have : I.IsEquivalence :=
      (Truncated.HomotopyCategory.BinaryProduct.equivalence N₂ T₂).isEquivalence_inverse
    let a : N₂.HomotopyCategory × T₂.HomotopyCategory :=
      ((AsSmall.up ⋙ nerveToHomotopyCategory _).obj m, Truncated.HomotopyCategory.mk t)
    let b : N₂.HomotopyCategory × T₂.HomotopyCategory :=
      ((AsSmall.up ⋙ nerveToHomotopyCategory _).obj n, Truncated.HomotopyCategory.mk t')
    obtain ⟨⟨g, e⟩, h⟩ := I.map_surjective (X := a) (Y := b) u
    obtain ⟨g, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    exact ⟨AsSmall.down.map g, (sliceFunctor T).map e, h⟩
  exact key (slice_eq t) (slice_eq t') u

end Slice

section Units

/-- A map of spaces is the *inclusion of the units* of a commutative monoid of spaces when the maps
into its source are the invertible maps into the monoid. -/
def IsUnits (S : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w})
    {U : hoFunctor.obj kanComplexNerve.{w}} (j : U ⟶ S.obj (fin 1)) : Prop :=
  Mono j ∧ ∀ {X : hoFunctor.obj kanComplexNerve.{w}} (f : X ⟶ S.obj (fin 1)),
    (∃ g, g ≫ j = f) ↔ IsInvertible (points S X) f

variable {T : SSet.{w + 1}}
  (p : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ T ⟶ kanComplexNerve.{w})

/-- The functor on finite based sets that a family of functors gives at a vertex. -/
abbrev value (t : T _⦋0⦌) : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w} :=
  slice t ⋙ (hoFunctor.map p).toFunctor

/-- The points of the values of a family of commutative monoids all of whose components are
invertible. -/
def unitPoints (a : hoFunctor.obj (nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ T)) :
    Set (homotopyType.obj pointKan ⟶ (hoFunctor.map p).toFunctor.obj a) :=
  {x | ∀ (t : T _⦋0⦌) (u : a ⟶ (slice t).obj (fin 1)),
    IsInvertible (points (value p t) _) (x ≫ (hoFunctor.map p).toFunctor.map u)}

variable {p}

/-- A point of a value on `⟨n⟩` is chosen exactly when its components are invertible. -/
theorem mem_unitPoints_iff (hp : ∀ t Y, IsSpecial (points (value p t) Y)) {t : T _⦋0⦌} {n : ℕ}
    (x : homotopyType.obj pointKan ⟶ (value p t).obj (fin n)) :
    x ∈ unitPoints p ((slice t).obj (fin n)) ↔
      ∀ i, IsInvertible (points (value p t) _) (x ≫ (value p t).map (FinBasedSet.rho n i)) := by
  refine ⟨fun h i => h t ((slice t).map (FinBasedSet.rho n i)), fun h t' u => ?_⟩
  obtain ⟨f, θ, rfl⟩ := exists_slice_map_comp u
  have h₁ := (hp t _).isInvertible_map f h 0
  rw [rho_eq, map_char_zero] at h₁
  have h₂ := h₁.app (Functor.whiskerRight (Functor.whiskerRight θ (hoFunctor.map p).toFunctor)
    (coyoneda.obj (op (homotopyType.obj pointKan))))
  refine (congrArg (IsInvertible (points (value p t') _)) ?_).mp h₂
  exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·)
    ((hoFunctor.map p).toFunctor.map_comp ((slice t).map f) (θ.app _)).symm)

/-- The points with invertible components are stable under the maps of the family. -/
theorem comp_mem_unitPoints {a b : hoFunctor.obj (nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ T)}
    (v : a ⟶ b) {x : homotopyType.obj pointKan ⟶ (hoFunctor.map p).toFunctor.obj a}
    (hx : x ∈ unitPoints p a) : x ≫ (hoFunctor.map p).toFunctor.map v ∈ unitPoints p b :=
  fun t u => by
    rw [Category.assoc, ← Functor.map_comp]
    exact hx t (v ≫ u)

/-- **Units of a family of commutative monoids in spaces.** -/
theorem exists_units (hp : ∀ t : T _⦋0⦌, IsSegalCommMonoid (lift (𝟙 _) (SSet.const t) ≫ p)) :
    have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
    ∃ (q : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ T ⟶ kanComplexNerve.{w})
      (H : (nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ T) ⊗ Δ[1] ⟶ kanComplexNerve.{w})
      (h₀ : ι₀ ≫ H = q) (h₁ : ι₁ ≫ H = p),
      ∀ t : T _⦋0⦌, IsSegalCommGroup (lift (𝟙 _) (SSet.const t) ≫ q) ∧
        IsUnits (value p t) ((InfinityCat.hoNatTrans H h₀ h₁).app ((slice t).obj (fin 1))) := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have hv (q : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ T ⟶ kanComplexNerve.{w}) (t : T _⦋0⦌) :
      segalDiagram (lift (𝟙 _) (SSet.const t) ≫ q) = value q t := by
    rw [segalDiagram, Functor.map_comp]
    rfl
  have hp' (t Y) : IsSpecial (points (value p t) Y) := hv p t ▸ (isSegalCommMonoid_iff _).1 (hp t) Y
  obtain ⟨q, H, h₀, h₁, hH⟩ := ComponentDiagram.exists_componentDiagram (unitPoints p)
    fun u _ => comp_mem_unitPoints u
  refine ⟨q, H, h₀, h₁, fun t => ?_⟩
  let j : value q t ⟶ value p t := Functor.whiskerLeft (slice t) (InfinityCat.hoNatTrans H h₀ h₁)
  let α (Y) : points (value q t) Y ⟶ points (value p t) Y :=
    Functor.whiskerRight j (coyoneda.obj (op Y))
  have hα (Y) (n : ℕ) : Function.Injective ((α Y).app (fin n)) := fun g g' h =>
    (hH ((slice t).obj (fin n))).1.right_cancellation g g' h
  have hr (Y) (n : ℕ) (f : Y ⟶ (value p t).obj (fin n)) : (∃ g, (α Y).app (fin n) g = f) ↔
      ∀ x : homotopyType.obj pointKan ⟶ Y, ∀ i, IsInvertible (points (value p t) _)
        ((x ≫ f) ≫ (value p t).map (FinBasedSet.rho n i)) :=
    ((hH ((slice t).obj (fin n))).2 f).trans
      (forall_congr' fun x => mem_unitPoints_iff hp' (x ≫ f))
  have hr₁ (Y) (f : Y ⟶ (value p t).obj (fin 1)) : (∃ g, (α Y).app (fin 1) g = f) ↔
      ∀ x : homotopyType.obj pointKan ⟶ Y, IsInvertible (points (value p t) _) (x ≫ f) := by
    refine (hr Y 1 f).trans (forall_congr' fun x => ?_)
    have h : (x ≫ f) ≫ (value p t).map (FinBasedSet.rho 1 0) = x ≫ f :=
      (congrArg (fun k => (x ≫ f) ≫ (value p t).map k) (rho_eq (0 : Fin 1))).trans
        (map_char_zero (F := points (value p t) _) (x ≫ f))
    exact ⟨fun k => h ▸ k 0, fun k i => by rwa [Subsingleton.elim i 0, h]⟩
  have hc {Y Y'} (x : Y' ⟶ Y) {f : Y ⟶ (value p t).obj (fin 1)}
      (hf : IsInvertible (points (value p t) Y) f) :
      IsInvertible (points (value p t) Y') (x ≫ f) :=
    hf.app (Functor.whiskerLeft (value p t) (coyoneda.map x.op))
  have hq (Y) : IsSpecial (points (value q t) Y) :=
    isSpecial_of_injective (hp' t Y) (hα Y) fun n f h => (hr Y n f).2 fun x i => by
      rw [Category.assoc]
      exact (hr₁ Y _).1 (h i) x
  have hg : IsSegalCommGroup (lift (𝟙 _) (SSet.const t) ≫ q) := by
    refine isSegalCommGroup_of_points ((isSegalCommMonoid_iff _).2 (hv q t ▸ hq)) ?_
    rw [hv q t]
    intro x
    refine isInvertible_of_injective (hp' t _) (hα _) (fun f h => (hr _ 2 f).2 fun z i => ?_) ?_
    · rw [Category.assoc]
      exact hc z (h i)
    · have := (hr₁ _ _).1 ⟨x, rfl⟩ (𝟙 _)
      rwa [Category.id_comp] at this
  refine ⟨hg, (hH _).1, fun {X} f => ⟨?_, fun h => (hr₁ X f).2 fun x => hc x h⟩⟩
  rintro ⟨g, rfl⟩
  have h := isInvertible_of_isSegalCommGroup hg (Y := X)
  rw [hv q t] at h
  exact (h g).app (α X)

end Units

end ComplementaryLemmas.SpecialFunctor
