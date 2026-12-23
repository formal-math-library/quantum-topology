import Canon.CategoryTheory.Presentable.DGCategory.Coherence
import Canon.Lemmas.SSet.NerveAction

/-!
# Tests for Mac Lane's rules

On nerves the rules are the pentagon and the triangle of category theory. So the nerve of a monoidal
category obeys them, and so does the nerve of a category on which a monoidal category acts. A
commutative group acts on itself, and the rules single out the right ones among the homotopies that
its elements give. For a monoid that acts trivially on a commutative group, the rules say that the
associativity homotopy is a 2-cocycle.
-/

namespace AdditionalLemmas.CoherenceSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet NerveAction

universe u

section Nerve

variable {E D : Type u} [Category.{u} E] [Category.{u} D] {T : E × E ⥤ E} {A : E × D ⥤ D} {U : E}
  (α : (prod.associativity E E E).inverse ⋙ T.prod (𝟭 E) ⋙ T ⟶ (𝟭 E).prod T ⋙ T)
  (r : Prod.sectL E U ⋙ T ⟶ 𝟭 E)
  (β : (prod.associativity E E D).inverse ⋙ T.prod (𝟭 D) ⋙ A ⟶ (𝟭 E).prod A ⋙ A)
  (l : Prod.sectR U D ⋙ A ⟶ 𝟭 D)

/-- On nerves the rules are the pentagon and the triangle of category theory. -/
theorem isCoherent_nerve_iff :
    IsCoherent (assocHomotopy α) (rightHomotopy r) (assocHomotopy β) (leftHomotopy l) ↔
      (∀ (w x y : E) (m : D), A.map (Prod.mkHom (α.app (w, x, y)) (𝟙 m)) ≫
        β.app (w, T.obj (x, y), m) ≫ A.map (Prod.mkHom (𝟙 w) (β.app (x, y, m))) =
          β.app (T.obj (w, x), y, m) ≫ β.app (w, x, A.obj (y, m))) ∧
      ∀ (x : E) (m : D), β.app (x, U, m) ≫ A.map (Prod.mkHom (𝟙 x) (l.app m)) =
        A.map (Prod.mkHom (r.app x) (𝟙 m)) :=
  ⟨fun h => ⟨(pentagon_iff α β).1 h.pentagon, (triangle_iff r β l).1 h.triangle⟩,
    fun h => ⟨(pentagon_iff α β).2 h.1, (triangle_iff r β l).2 h.2⟩⟩

end Nerve

open MonoidalLeftAction in
/-- If a monoidal category acts on a category, the nerves obey the rules. -/
theorem isCoherent_nerve_of_action (E D : Type u) [Category.{u} E] [MonoidalCategory E]
    [Category.{u} D] [MonoidalLeftAction E D] :
    IsCoherent (t := nerveTwo (tensor E)) (a := nerveTwo (actionFunctor E D))
      (assocHomotopy (associatorNatIso E).hom)
      (rightHomotopy
        { app x := (ρ_ x).hom
          naturality _ _ f :=
            (congrArg (· ≫ _) (tensorHom_id f _)).trans (rightUnitor_naturality f) })
      (assocHomotopy
        { app p := (αₗ p.1 p.2.1 p.2.2).hom
          naturality _ _ f := actionAssocIso_hom_naturality f.1 f.2.1 f.2.2 })
      (leftHomotopy
        { app m := (λₗ m).hom
          naturality _ _ f := (congrArg (· ≫ _) (id_actionHom _ f)).trans
            (actionUnitIso_hom_naturality f).symm }) := by
  refine (isCoherent_nerve_iff ..).2 ⟨fun w x y m => ?_, fun x m => ?_⟩
  · exact (congrArg₂ (· ≫ ·) (actionHom_id _ m) (congrArg (_ ≫ ·) (id_actionHom w _))).trans
      (associator_actionHom w x y m)
  · exact (congrArg (_ ≫ ·) (id_actionHom x _)).trans
      ((rightUnitor_actionHom x m).symm.trans (actionHom_id _ m).symm)

variable {H G : Type} [Monoid H] [CommGroup G]

/-- A commutative group acts on itself. The elements `a`, `b`, `c` and `d` as homotopies obey the
rules only if `a` is the unit and `c d = b`. -/
theorem isCoherent_scalar_iff (a b c d : G) :
    IsCoherent (assocHomotopy (scalarAssoc a)) (rightHomotopy (scalarRight b))
      (assocHomotopy (scalarAssoc c)) (leftHomotopy (scalarLeft d)) ↔ a = 1 ∧ c * d = b := by
  refine (isCoherent_nerve_iff ..).trans (and_congr ⟨fun h => ?_, fun h w x y m => ?_⟩
    ⟨fun h => ?_, fun h x m => ?_⟩)
  · have h' : (1 * c) * c * (a * 1) = c * c := h (SingleObj.star G) (SingleObj.star G)
      (SingleObj.star G) (SingleObj.star G)
    simpa using h'
  · change (1 * c) * c * (a * 1) = c * c
    simp [h]
  · have h' : (1 * d) * c = b * 1 := h (SingleObj.star G) (SingleObj.star G)
    simpa [mul_comm] using h'
  · change (1 * d) * c = b * 1
    simpa [mul_comm] using h

/-- For a monoid `H` that acts trivially on a commutative group `G`, the rules say that the
associativity is a 2-cocycle, and that the unit corrects its value at units. -/
theorem isCoherent_cocycle_iff (f : H → H → G) (d : G) :
    IsCoherent (t := nerveTwo (tensor (Discrete H))) (assocHomotopy (associatorNatIso _).hom)
      (rightHomotopy (U := 𝟙_ (Discrete H))
        { app x := (ρ_ x).hom
          naturality _ _ f :=
            (congrArg (· ≫ _) (tensorHom_id f _)).trans (rightUnitor_naturality f) })
      (assocHomotopy (cocycleAssoc f)) (leftHomotopy (cocycleUnit H d)) ↔
        (∀ w x y, f x y * f w (x * y) = f w x * f (w * x) y) ∧ ∀ x, d * f x 1 = 1 := by
  refine (isCoherent_nerve_iff ..).trans (and_congr ⟨fun h w x y => ?_, fun h w x y m => ?_⟩
    ⟨fun h x => ?_, fun h x m => ?_⟩)
  · have h' : f x y * f w (x * y) * 1 = f w x * f (w * x) y := h ⟨w⟩ ⟨x⟩ ⟨y⟩ (SingleObj.star G)
    simpa using h'
  · change f x.as y.as * f w.as (x.as * y.as) * 1 = f w.as x.as * f (w.as * x.as) y.as
    simpa using h w.as x.as y.as
  · exact h ⟨x⟩ (SingleObj.star G)
  · exact h x.as

end AdditionalLemmas.CoherenceSanity
