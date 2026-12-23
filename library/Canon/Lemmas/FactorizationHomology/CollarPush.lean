/-
The embeddings that push a surface away from the end of a collar and embed discs there, and
straight paths between them.
-/
import Canon.FactorizationHomology.CollarShift
import Canon.Lemmas.FactorizationHomology.CollarExtend
import Canon.Lemmas.FactorizationHomology.PlaneProduct

/-!
# Pushing a surface away from the end of a collar

Let `c` be a collar of the oriented surface `S`.  An increasing map `β` of the line that is
the identity on the nonpositive numbers gives an embedding of `S` in itself, which is
`(x, y) ↦ (β x, y)` in the coordinates of the collar and the identity elsewhere; when `β` is
bounded above it frees the part of the collar beyond its bound, where discs can be embedded.

* `Mfld2Op.pushHom₂`, `Mfld2Op.pushHom₃`: the morphisms from the family of `S` and one or
  two planes to `S` that push `S` and embed the planes beyond it; `Mfld2Op.pushPath₃`,
  `Mfld2Op.pushPath₁`: straight paths between such morphisms.
-/

universe u

open scoped Manifold ContDiff Topology
open CategoryTheory Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open IncreasingMap

namespace Surface

variable {S : Surface.{u} false}

/-- The embedding `push c hc β hβ` only depends on the map `β`. -/
theorem push_congr (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c) {β β' : IncreasingMap}
    (h : β = β') (hβ hβ') : push c hc β hβ = push c hc β' hβ' := by
  subst h
  rfl

/-- Pushing the surface by the identity map is the identity of the surface. -/
theorem push_id (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c) :
    push c hc IncreasingMap.id fixesNonpos_id = 𝟙 S :=
  (extend_congr c planeProd_id _ _ _ fun _ _ => rfl).trans (extend_id c _ _ _)

/-- The composite of the embeddings that push the surface by `β` and by `β'` is the embedding that
pushes it by `β.comp β'`. -/
theorem push_comp (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c) (β β' : IncreasingMap)
    (hβ hβ') : push c hc β hβ ≫ push c hc β' hβ' = push c hc (β.comp β') (hβ.comp hβ') :=
  extend_comp c _ _ _ _ _ _ _

/-- On the collar `c`, pushing the surface by `β` is the map `(x, y) ↦ (β x, y)`. -/
theorem comp_push (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c) (β : IncreasingMap) (hβ) :
    c ≫ push c hc β hβ = planeProd β IncreasingMap.id ≫ c :=
  comp_extend c _ _ _ _

/-- The embedding that pushes the surface by `β t` depends continuously on a parameter `t` when `(t,
x) ↦ β t x` is continuous. -/
theorem continuous_push {T : Type*} [TopologicalSpace T] (c : Surface.plane.{u} false ⟶ S)
    (hc : IsProperAtEnd c) (β : T → IncreasingMap) (hβ : ∀ t, (β t).FixesNonpos)
    (h : Continuous fun q : T × ℝ => β q.1 q.2) :
    Continuous fun t => push c hc (β t) (hβ t) :=
  continuous_extend c _ _ _ _ (continuous_planeProd _ _ h continuous_snd)

/-- The underlying map of a composite of embeddings of surfaces is the composite of their underlying
maps. -/
theorem forget_map_comp_apply {M N P : Surface.{u} false} (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (Surface.forget false).map (f ≫ g) x = (Surface.forget false).map g
      ((Surface.forget false).map f x) :=
  (Surface.forget false).map_comp_apply f g x

/-- The images of two rectangles in a collar are disjoint when their first coordinates take
different values. -/
theorem forget_map_planeProd_comp_ne (c : Surface.plane.{u} false ⟶ S)
    {a b a' b' : IncreasingMap} (h : ∀ x y, a x ≠ a' y) (x x' : Surface.plane.{u} false) :
    (Surface.forget false).map (planeProd a b ≫ c) x ≠
      (Surface.forget false).map (planeProd a' b' ≫ c) x' := by
  rw [forget_map_comp_apply, forget_map_comp_apply]
  intro e
  exact Set.disjoint_left.1 (disjoint_range_planeProd_of_fst (b := b) (b' := b') h)
    ⟨x, rfl⟩ ⟨x', (injective_forget_false_map c e).symm⟩

/-- The image of the surface pushed away from the end of a collar is disjoint from the image
of a rectangle in the collar when their first coordinates take different values. -/
theorem forget_map_push_ne (c : Surface.plane.{u} false ⟶ S) (hc : IsProperAtEnd c)
    {β : IncreasingMap} (hβ : β.FixesNonpos) {a b : IncreasingMap} (h : ∀ x y, β x ≠ a y)
    (x : S) (x' : Surface.plane.{u} false) :
    (Surface.forget false).map (push c hc β hβ) x ≠
      (Surface.forget false).map (planeProd a b ≫ c) x' := by
  rw [forget_map_comp_apply]
  intro e
  rcases range_extend_subset c _ _ (hc 0) (planeProd_apply_of_fixesNonpos hβ) ⟨x, rfl⟩
    with hx | ⟨_, ⟨y, rfl⟩, hy⟩
  · exact hx ⟨_, e.symm⟩
  · exact Set.disjoint_left.1
      (disjoint_range_planeProd_of_fst (b := IncreasingMap.id) (b' := b) h)
      ⟨y, rfl⟩ ⟨x', (injective_forget_false_map c (hy.trans e)).symm⟩

end Surface

namespace Mfld2Op

variable {S : Surface.{u} false}

/-- The family whose one member is the oriented surface `S`. -/
abbrev single (S : Surface.{u} false) :
    Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) :=
  Fam.singleObj _ _ S

/-- The family of the oriented surface `S` and a plane. -/
abbrev withDisk (S : Surface.{u} false) :
    Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) :=
  Fam.pair _ _ S (Surface.plane.{u} false)

/-- The family of the oriented surface `S` and two planes. -/
abbrev withTwoDisks (S : Surface.{u} false) :
    Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) :=
  Fam.triple _ _ S (Surface.plane.{u} false) (Surface.plane.{u} false)

/-- The embedding of the surface pushed away from the end of the collar by `β`, and of a plane
as the part of the collar where the first coordinate is in the image of `a`. -/
def pushComponent₂ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a : IncreasingMap) :
    ∀ i : Fin 2, (withDisk S).2 i ⟶ S
  | 0 => Surface.push c hc β hβ
  | 1 => Surface.planeProd a IncreasingMap.id ≫ c

/-- The embedding of the surface pushed away from the end of the collar by `β`, and of two
planes as the parts of the collar where the first coordinate is in the image of `a₁` and of
`a₂`. -/
def pushComponent₃ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a₁ a₂ : IncreasingMap) :
    ∀ i : Fin 3, (withTwoDisks S).2 i ⟶ S
  | 0 => Surface.push c hc β hβ
  | 1 => Surface.planeProd a₁ IncreasingMap.id ≫ c
  | 2 => Surface.planeProd a₂ IncreasingMap.id ≫ c

/-- When every value of `β` is less than every value of `a`, points of different members of the
family of `S` and a plane have different images in `S` under the components `pushComponent₂`. -/
theorem pushComponent₂_ne (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a : IncreasingMap) (h : ∀ x y, β x < a y)
    (i i' : Fin 2) (hii' : i < i') (x : (Surface.forget false).obj ((withDisk S).2 i))
    (x' : (Surface.forget false).obj ((withDisk S).2 i')) :
    (⟨0, (Surface.forget false).map (pushComponent₂ c hc β hβ a i) x⟩ :
      Σ j, (Surface.forget false).obj ((single S).2 j)) ≠
        ⟨0, (Surface.forget false).map (pushComponent₂ c hc β hβ a i') x'⟩ := by
  obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
  exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc hβ (fun x y => (h x y).ne) x x')

/-- When every value of `β` is less than every value of `a₁` and every value of `a₁` is less than
every value of `a₂`, points of different members of the family of `S` and two planes have different
images in `S` under the components `pushComponent₃`. -/
theorem pushComponent₃_ne (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a₁ a₂ : IncreasingMap) (h : ∀ x y, β x < a₁ y)
    (h' : ∀ x y, a₁ x < a₂ y)
    (i i' : Fin 3) (hii' : i < i') (x : (Surface.forget false).obj ((withTwoDisks S).2 i))
    (x' : (Surface.forget false).obj ((withTwoDisks S).2 i')) :
    (⟨0, (Surface.forget false).map (pushComponent₃ c hc β hβ a₁ a₂ i) x⟩ :
      Σ j, (Surface.forget false).obj ((single S).2 j)) ≠
        ⟨0, (Surface.forget false).map (pushComponent₃ c hc β hβ a₁ a₂ i') x'⟩ := by
  rcases Disk2Op.fin_three_lt hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc hβ (fun x y => (h x y).ne) x x')
  · exact Fam.sigma_mk_ne (Surface.forget_map_push_ne c hc hβ
      (fun x y => ((h x 0).trans (h' 0 y)).ne) x x')
  · exact Fam.sigma_mk_ne (Surface.forget_map_planeProd_comp_ne c (fun x y => (h' x y).ne) x x')

/-- The morphism from the surface `S` and a plane to `S` that pushes `S` away from the end of
the collar by `β` and embeds the plane beyond it, as the part of the collar where the first
coordinate is in the image of `a`. -/
def pushHom₂ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a : IncreasingMap) (h : ∀ x y, β x < a y) :
    withDisk S ⟶ single S :=
  Fam.Hom.ofIndexed (fun _ => 0) (pushComponent₂ c hc β hβ a)
    (fun _ => Surface.injective_forget_false_map _) (pushComponent₂_ne c hc β hβ a h)

/-- The morphism from the surface `S` and two planes to `S` that pushes `S` away from the end
of the collar by `β` and embeds the planes beyond it, the second beyond the first. -/
def pushHom₃ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) (a₁ a₂ : IncreasingMap) (h : ∀ x y, β x < a₁ y)
    (h' : ∀ x y, a₁ x < a₂ y) : withTwoDisks S ⟶ single S :=
  Fam.Hom.ofIndexed (fun _ => 0) (pushComponent₃ c hc β hβ a₁ a₂)
    (fun _ => Surface.injective_forget_false_map _) (pushComponent₃_ne c hc β hβ a₁ a₂ h h')

/-- The morphism `pushHom₃` only depends on the maps `β`, `a₁` and `a₂`. -/
theorem pushHom₃_congr (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (e : β = β') (e₁ : a₁ = a₁') (e₂ : a₂ = a₂')
    (hβ hβ' h h' k k') :
    pushHom₃ c hc β hβ a₁ a₂ h h' = pushHom₃ c hc β' hβ' a₁' a₂' k k' := by
  subst e e₁ e₂
  rfl

/-- The embedding `planeProd (mix t a a') IncreasingMap.id ≫ c` of the plane in `S` depends
continuously on `t` in the unit interval. -/
theorem continuous_planeProd_mix_comp (c : Surface.plane.{u} false ⟶ S) (a a' : IncreasingMap) :
    Continuous fun t : unitInterval =>
      Surface.planeProd.{u} (mix t a a') IncreasingMap.id ≫ c :=
  (Surface.continuous_comp false _ _ _).comp
    ((Surface.continuous_planeProd _ _ (continuous_mix a a') continuous_snd).prodMk
      continuous_const)

/-- The straight path between two morphisms from the surface `S` and two planes to `S` that
push `S` away from the end of the collar and embed the planes beyond it: at the time `t` the
maps of the first coordinate are the convex combinations of those of the two ends. -/
def pushPath₃ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β β' : IncreasingMap) (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos)
    (a₁ a₁' a₂ a₂' : IncreasingMap)
    (h : ∀ (t : unitInterval) (x y : ℝ), mix t β β' x < mix t a₁ a₁' y)
    (h' : ∀ (t : unitInterval) (x y : ℝ), mix t a₁ a₁' x < mix t a₂ a₂' y) :
    Path (pushHom₃ c hc β hβ a₁ a₂ (lt_of_mix_lt_mix₀ h) (lt_of_mix_lt_mix₀ h'))
      (pushHom₃ c hc β' hβ' a₁' a₂' (lt_of_mix_lt_mix₁ h) (lt_of_mix_lt_mix₁ h')) where
  toFun t := pushHom₃ c hc (mix t β β') (hβ.mix hβ' t) (mix t a₁ a₁') (mix t a₂ a₂') (h t) (h' t)
  continuous_toFun := by
    refine Fam.Hom.continuous_ofIndexed (X := withTwoDisks S) (Y := single S) _ _ _ _ fun i => ?_
    fin_cases i
    exacts [Surface.continuous_push c hc _ (hβ.mix hβ') (continuous_mix β β'),
      continuous_planeProd_mix_comp c a₁ a₁', continuous_planeProd_mix_comp c a₂ a₂']
  source' := pushHom₃_congr c hc (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _
  target' := pushHom₃_congr c hc (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _

/-- No element of `Fin 1` is less than another. -/
theorem fin_one_not_lt {i i' : Fin 1} : ¬ i < i' := by
  omega

/-- The morphism from the one-member family of `S` to itself that pushes `S` away from the end
of the collar by `β`. -/
def pushHom₁ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β : IncreasingMap) (hβ : β.FixesNonpos) : single S ⟶ single S :=
  Fam.Hom.ofIndexed (fun _ => 0) (fun _ => Surface.push c hc β hβ)
    (fun _ => Surface.injective_forget_false_map _) fun _ _ h => absurd h fin_one_not_lt

/-- The morphism `pushHom₁` only depends on the map `β`. -/
theorem pushHom₁_congr (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    {β β' : IncreasingMap} (e : β = β') (hβ hβ') :
    pushHom₁ c hc β hβ = pushHom₁ c hc β' hβ' := by
  subst e
  rfl

/-- The straight path between two morphisms that push `S` away from the end of the collar. -/
def pushPath₁ (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)
    (β β' : IncreasingMap) (hβ : β.FixesNonpos) (hβ' : β'.FixesNonpos) :
    Path (pushHom₁ c hc β hβ) (pushHom₁ c hc β' hβ') where
  toFun t := pushHom₁ c hc (mix t β β') (hβ.mix hβ' t)
  continuous_toFun :=
    Fam.Hom.continuous_ofIndexed (X := single S) (Y := single S) (fun _ => 0)
      (fun (t : unitInterval) (_ : Fin 1) => Surface.push c hc (mix t β β') (hβ.mix hβ' t)) _ _
      fun _ => Surface.continuous_push c hc (fun t : unitInterval => mix t β β')
        (fun t => hβ.mix hβ' t) (continuous_mix β β')
  source' := pushHom₁_congr c hc (mix_zero _ _) _ _
  target' := pushHom₁_congr c hc (mix_one _ _) _ _

end Mfld2Op

end FactorizationHomology
