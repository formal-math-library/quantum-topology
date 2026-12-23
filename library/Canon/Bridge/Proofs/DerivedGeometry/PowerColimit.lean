import Canon.Bridge.Proofs.InfinityCat.NerveCone.InducedCocone
import Canon.Lemmas.DerivedGeometry.SymmetricPowers.Retract
import Mathlib.Logic.Small.Basic

/-!
# The polynomials are the colimit of the tensor powers with units

Let `Φ` map the nerve of `k`-modules to a quasicategory with colimits of diagrams on the shapes
and send small direct sums to coproducts.  Over a field of characteristic zero it sends the cocone
of the tensor powers of `k ⊕ kι` to a colimit cocone (compare Lurie, *Higher algebra*,
Proposition 3.1.3.13).

## Main results

* `DerivedGeometry.SymmetricPowers.isColimitCocone_tensorCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan InfinityCat.NerveCone

noncomputable section

namespace DerivedGeometry.SymmetricPowers

variable {k : Type u} [Field k] (ι : Type u)

/-- The predicate of time `0` on the stage of the shapes. -/
abbrev IsBot : ObjectProperty ShapeStage.{u} :=
  Stage.IsBottom (fun _ : Shapes.{u} => True) (identities Shapes.{u})

/-- Arrows into time `0` are identities. -/
theorem exists_eq_eqToHom {z z' : ShapeStage.{u}} (hz : IsBot z) (hz' : IsBot z') (g : z ⟶ z') :
    ∃ h : z = z', g = eqToHom h := by
  obtain ⟨b, t, hb⟩ := z
  obtain ⟨b', t', hb'⟩ := z'
  obtain rfl : t = 0 := hz
  obtain rfl : t' = 0 := hz'
  obtain ⟨h, hg⟩ := g.2.2 rfl
  change b = b' at h
  subst h
  exact ⟨rfl, Stage.hom_ext hg⟩

/-- An object at time `0` is that of a number. -/
theorem exists_eq_bot {z : ShapeStage.{u}} (hz : IsBot z) : ∃ n, bot.{u} n = z := by
  obtain ⟨b, t, hb⟩ := z
  obtain rfl : t = 0 := hz
  exact ⟨size b, Stage.ext (shape_size b) rfl⟩

variable {ι}

/-- The free diagram at time `0` is spanned by the words. -/
theorem gen_of_isBot {z : ShapeStage.{u}} (hz : IsBot z) (p : Gen ι z) :
    ∃ (n : ℕ) (h : bot.{u} n = z) (v : Fin n → ι), p = ⟨n, eqToHom h, v⟩ := by
  obtain ⟨n, g, v⟩ := p
  obtain ⟨h, rfl⟩ := exists_eq_eqToHom (z := bot n) rfl hz g
  exact ⟨n, h, v, rfl⟩

variable (ι)

/-- An object of time `0` over an object of the stage, of an arrow. -/
abbrev belowOf {w : ShapeStage.{u}} {n : ℕ} (g : bot.{u} n ⟶ w) : KanExtension.Below IsBot.{u} w :=
  CostructuredArrow.mk (S := ObjectProperty.ι IsBot.{u})
    (Y := (⟨bot n, rfl⟩ : ObjectProperty.FullSubcategory IsBot.{u})) g

/-- The objects of time `0` over an object of the stage are small. -/
instance small_below (w : ShapeStage.{u}) : Small.{u} (KanExtension.Below IsBot.{u} w) := by
  refine small_of_surjective (f := fun q : Σ n : ℕ, (bot.{u} n ⟶ w) =>
    belowOf q.2) fun A => ?_
  obtain ⟨⟨z, hz⟩, ⟨⟨⟩⟩, f⟩ := A
  obtain ⟨n, rfl⟩ := exists_eq_bot hz
  exact ⟨⟨n, f⟩, rfl⟩

/-- The objects at time `0` are small. -/
instance small_bottom : Small.{u} (ObjectProperty.FullSubcategory IsBot.{u}) :=
  small_of_surjective (f := fun n : ℕ =>
    (⟨bot n, rfl⟩ : ObjectProperty.FullSubcategory IsBot.{u})) fun A => by
      obtain ⟨z, hz⟩ := A
      obtain ⟨n, rfl⟩ := exists_eq_bot hz
      exact ⟨n, rfl⟩

theorem below_discrete {w : ShapeStage.{u}} {A B : KanExtension.Below IsBot.{u} w} (φ : A ⟶ B) :
    ∃ h : A = B, φ = eqToHom h := by
  obtain ⟨⟨z, hz⟩, ⟨⟨⟩⟩, f⟩ := A
  obtain ⟨⟨z', hz'⟩, ⟨⟨⟩⟩, f'⟩ := B
  obtain ⟨h, hφ⟩ := exists_eq_eqToHom hz hz' φ.left.hom
  subst h
  have hf : f = f' := by
    have e : φ.left.hom ≫ f' = f := CostructuredArrow.w φ
    rw [hφ] at e
    exact e.symm.trans (Category.id_comp _)
  subst hf
  exact ⟨rfl, CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ hφ)⟩

theorem bottom_discrete {A B : ObjectProperty.FullSubcategory IsBot.{u}} (φ : A ⟶ B) :
    ∃ h : A = B, φ = eqToHom h := by
  obtain ⟨z, hz⟩ := A
  obtain ⟨z', hz'⟩ := B
  obtain ⟨h, hφ⟩ := exists_eq_eqToHom hz hz' φ.hom
  subst h
  exact ⟨rfl, ObjectProperty.hom_ext _ hφ⟩

/-- The edge to the point of the cone is the arrow. -/
theorem cone_map_edge {w : ShapeStage.{u}} (A : KanExtension.Below IsBot.{u} w) :
    (KanExtension.cone IsBot.{u} (ComposableArrows.mk₀ w)).map (Join.edge A 0) = A.hom :=
  Category.comp_id _

variable (k)

/-- At every object the free diagram is the sum of those at the objects of time `0` over it. -/
def isColimitPoint (w : ShapeStage.{u}) :
    IsColimit (Cocone.mk ((freeDiagram k ι).obj w) (coconeOfJoin
      (KanExtension.cone IsBot.{u} (ComposableArrows.mk₀ w) ⋙ freeDiagram k ι))) where
  desc s := ModuleCat.ofHom (Finsupp.linearCombination k fun p : Gen ι w =>
    (s.ι.app (belowOf p.2.1)).hom
      (Finsupp.single ⟨p.1, 𝟙 _, p.2.2⟩ 1))
  fac s A := by
    obtain ⟨⟨z, hz⟩, ⟨⟨⟩⟩, f⟩ := A
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => ?_)
    obtain ⟨n, h, v, rfl⟩ := gen_of_isBot hz p
    subst h
    refine (linearCombination_lmapDomain_single k _ _ _ t).trans ?_
    refine (congrArg (t • ·) (congrArg (fun g : bot n ⟶ w =>
      (show (Gen ι (bot n) →₀ k) →ₗ[k] s.pt from (s.ι.app (belowOf g)).hom)
        (Finsupp.single ⟨n, 𝟙 _, v⟩ 1)) (?_ : 𝟙 _ ≫ (KanExtension.cone IsBot.{u}
          (ComposableArrows.mk₀ w)).map (Join.edge (belowOf f) 0) = f))).trans ?_
    · exact (Category.id_comp _).trans (cone_map_edge (belowOf f))
    refine (map_smul (s.ι.app _).hom t _).symm.trans (congrArg (s.ι.app _).hom ?_)
    exact (Finsupp.smul_single_one _ t)
  uniq s m hm := by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_)
    have h := congrArg (fun φ : _ ⟶ s.pt => φ.hom (Finsupp.single ⟨p.1, 𝟙 _, p.2.2⟩ 1))
      (hm (belowOf p.2.1))
    refine Eq.trans ?_ (Eq.trans h ?_)
    · refine congrArg m.hom ?_
      refine (Eq.trans ?_ (Finsupp.mapDomain_single (f := genMap ι _)
        (a := (⟨p.1, 𝟙 _, p.2.2⟩ : Gen ι (bot p.1))) (b := (1 : k))).symm :)
      exact congrArg (fun g => (Finsupp.single (⟨p.1, g, p.2.2⟩ : Gen ι w) (1 : k)))
        (((Category.id_comp _).trans (cone_map_edge (belowOf p.2.1))).symm)
    · exact ((Finsupp.linearCombination_single k (v := fun p : Gen ι w =>
        (show (Gen ι (bot p.1) →₀ k) →ₗ[k] s.pt from (s.ι.app (belowOf p.2.1)).hom)
          (Finsupp.single ⟨p.1, 𝟙 _, p.2.2⟩ 1)) 1 p).trans (one_smul _ _)).symm

/-- The full words are the sum of the free diagram at time `0`. -/
def isColimitBottom :
    IsColimit (Cocone.mk (freeSum k ι) (coconeOfJoin
      (JoinChains.part 0 IsBot.{u} ⋙ coneOfCocone (freeCocone k ι)))) where
  desc s := ModuleCat.ofHom (Finsupp.linearCombination k fun q : Σ n : ℕ, Fin n → ι =>
    (s.ι.app ⟨bot q.1, rfl⟩).hom (Finsupp.single ⟨q.1, 𝟙 _, q.2⟩ 1))
  fac s A := by
    obtain ⟨z, hz⟩ := A
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p t => ?_)
    obtain ⟨n, h, v, rfl⟩ := gen_of_isBot hz p
    subst h
    refine (linearCombination_lmapDomain_single k _ _ _ t).trans ?_
    refine (map_smul (s.ι.app _).hom t _).symm.trans (congrArg (s.ι.app _).hom ?_)
    exact (Finsupp.smul_single_one _ t)
  uniq s m hm := by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_)
    have h := congrArg (fun φ : _ ⟶ s.pt => φ.hom (Finsupp.single ⟨q.1, 𝟙 _, q.2⟩ 1))
      (hm ⟨bot q.1, rfl⟩)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · exact congrArg m.hom ((Finsupp.mapDomain_single
        (f := fun p : Gen ι (bot q.1) => (⟨p.1, p.2.2⟩ : Σ n : ℕ, Fin n → ι))
        (a := (⟨q.1, 𝟙 _, q.2⟩ : Gen ι (bot q.1))) (b := (1 : k))).symm :)
    · exact ((Finsupp.linearCombination_single k (v := fun q : Σ n : ℕ, Fin n → ι =>
        (show (Gen ι (bot q.1) →₀ k) →ₗ[k] s.pt from (s.ι.app ⟨bot q.1, rfl⟩).hom)
          (Finsupp.single ⟨q.1, 𝟙 _, q.2⟩ 1)) 1 q).trans (one_smul _ _)).symm

/-- **The cocone of the tensor powers is a colimit cocone.** -/
theorem isColimitCocone_tensorCocone [CharZero k] {C : SSet.{u + 1}} [Quasicategory C]
    (Φ : (nerve (ModuleCat.{u} k) : SSet.{u + 1}) ⟶ C)
    (hsum : ∀ {L : Type (u + 1)} [Category.{0} L] [Small.{u} L],
      (∀ {a b : L} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h) →
      ∀ {F : L ⥤ ModuleCat.{u} k} {Y : ModuleCat.{u} k} (c : F ⟶ (Functor.const L).obj Y),
        IsColimit (Cocone.mk Y c) →
          IsColimitCocone (transformationHomotopy Φ c) (Φ.app _ (nerveEquiv.symm Y)))
    (hcol : ∃ h z, ι₀ ≫ h = diagramChains (tensorDiagram ι k) ≫ Φ ∧ IsColimitCocone h z) :
    IsColimitCocone (transformationHomotopy Φ (tensorCocone ι k))
      (Φ.app _ (nerveEquiv.symm (ModuleCat.of k (MvPolynomial ι k)))) := by
  obtain ⟨i, s, hir, hsπ, hi⟩ := exists_retract k ι
  exact isColimitCocone_of_strict_retract Φ _ _ i (freeToTensor k ι) s (freeToPolynomial k ι) hir hi
    (freeToTensor_comp_tensorCocone k ι) hsπ hcol
    (isColimitCocone_of_identities Φ (freeCocone k ι)
      (fun w _ => hsum below_discrete _ (isColimitPoint k ι w))
      (hsum bottom_discrete _ (isColimitBottom k ι)))

end DerivedGeometry.SymmetricPowers
