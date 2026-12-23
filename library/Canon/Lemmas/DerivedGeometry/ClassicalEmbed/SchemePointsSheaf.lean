import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ElementsDescent
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsDescent
import Mathlib.CategoryTheory.Types.Basic

/-!
# The points of a scheme, as elements over animated algebras

The points of a scheme on algebras preserve finite products and form a sheaf for étale coverings,
so along a functor equivalent to components their elements form a derived stack.

## Main results

* `DerivedGeometry.preservesFiniteAlgebraProducts_schemePoints`.
* `DerivedGeometry.isDerivedStack_nerveElements_schemePoints`.
-/

universe u

open CategoryTheory Simplicial Limits Opposite AlgebraicGeometry InfinityCat SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The points of a scheme, as large sets. -/
abbrev largeSchemePoints : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  (Scheme.schemePoints (CommRingCat.of k)).obj X ⋙ uliftFunctor.{u + 1, u}

/-- A functor that takes the zero algebra to a point and products of two algebras to products
preserves finite products. -/
theorem preservesFiniteAlgebraProducts_of_pairs (F : CommAlgCat.{u} k ⥤ Type (u + 1))
    (h₀ : ∀ A : CommAlgCat.{u} k, Subsingleton A → Nonempty (Unique (F.obj A)))
    (h₂ : ∀ A B : CommAlgCat.{u} k, Function.Bijective fun x : F.obj (CommAlgCat.of k (A × B)) =>
      (F.map (CommAlgCat.ofHom (AlgHom.fst k A B) : CommAlgCat.of k (A × B) ⟶ A) x,
        F.map (CommAlgCat.ofHom (AlgHom.snd k A B) : CommAlgCat.of k (A × B) ⟶ B) x)) :
    PreservesFiniteAlgebraProducts F := by
  intro n
  induction n with
  | zero =>
    intro A B π hπ
    obtain ⟨h⟩ := h₀ A ⟨fun a b => hπ.1 (funext fun i => i.elim0)⟩
    exact ⟨fun a b _ => (h.uniq _).trans (h.uniq _).symm,
      fun b => ⟨h.default, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    intro A B π hπ
    let A' : CommAlgCat.{u} k := CommAlgCat.of k (∀ i : Fin n, B i.succ)
    let π' : ∀ i : Fin n, A' ⟶ B i.succ := fun i =>
      CommAlgCat.ofHom (Pi.evalAlgHom k (fun i : Fin n => (B i.succ : Type u)) i)
    let ρ : A ⟶ A' := CommAlgCat.ofHom (AlgHom.pi fun i => (π i.succ).hom)
    let P : CommAlgCat.{u} k := CommAlgCat.of k (B 0 × A')
    let ψ : A ⟶ P := CommAlgCat.ofHom ((π 0).hom.prod ρ.hom)
    have hψ : Function.Bijective ψ.hom :=
      ⟨fun a b h => hπ.1 (funext fun i => Fin.cases (congrArg Prod.fst h)
          (fun j => congrFun (congrArg Prod.snd h) j) i),
        fun p => (hπ.2 (Fin.cases p.1 p.2)).imp fun a ha => Prod.ext (congrFun ha 0)
          (funext fun j => congrFun ha j.succ)⟩
    let e : A ≅ P := CommAlgCat.isoMk (AlgEquiv.ofBijective ψ.hom hψ)
    have h' : Function.Bijective fun (x : F.obj A') i => F.map (π' i) x :=
      ih A' _ π' Function.bijective_id
    have he : Function.Bijective (F.map ψ) := (F.mapIso e).toEquiv.bijective
    have hp := h₂ (B 0) A'
    have hfst : ∀ z, F.map (CommAlgCat.ofHom (AlgHom.fst k (B 0) A') : P ⟶ B 0) (F.map ψ z) =
        F.map (π 0) z := fun z => (Functor.map_comp_apply F _ _ z).symm
    have hsnd : ∀ i z, F.map (π' i)
        (F.map (CommAlgCat.ofHom (AlgHom.snd k (B 0) A') : P ⟶ A') (F.map ψ z)) =
          F.map (π i.succ) z := fun i z => by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      rfl
    refine ⟨fun x y h => he.1 (hp.1 (Prod.ext ?_ ?_)), fun b => ?_⟩
    · exact (hfst x).trans ((congrFun h 0).trans (hfst y).symm)
    · exact h'.1 (funext fun i => (hsnd i x).trans ((congrFun h i.succ).trans (hsnd i y).symm))
    · obtain ⟨w, hw⟩ := h'.2 fun i => b i.succ
      obtain ⟨v, hv⟩ := hp.2 (b 0, w)
      obtain ⟨z, hz⟩ := he.2 v
      refine ⟨z, funext fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact (hfst z).symm.trans ((congrArg _ hz).trans (congrArg Prod.fst hv))
      | succ i => exact (hsnd i z).symm.trans ((congrArg _ ((congrArg _ hz).trans
          (congrArg Prod.snd hv))).trans (congrFun hw i))

/-- The points of a scheme take finite products of algebras to products. -/
theorem preservesFiniteAlgebraProducts_schemePoints :
    PreservesFiniteAlgebraProducts (largeSchemePoints X) :=
  preservesFiniteAlgebraProducts_of_pairs _
    (fun A hA => by
      obtain ⟨h⟩ := nonempty_unique_point_of_subsingleton X A
      exact ⟨{ default := ⟨h.default⟩, uniq := fun y => ULift.ext _ _ (h.uniq _) }⟩)
    fun A B => by
      have hp := bijective_points_prod X A B
      exact ⟨fun x y h => ULift.ext _ _ (hp.1 (Prod.ext (congrArg (fun p => p.1.down) h)
          (congrArg (fun p => p.2.down) h))),
        fun p => (hp.2 (p.1.down, p.2.down)).elim fun v hv => ⟨⟨v⟩, Prod.ext
          (ULift.ext _ _ (congrArg Prod.fst hv :)) (ULift.ext _ _ (congrArg Prod.snd hv :))⟩⟩

/-- The points of a scheme satisfy descent along Čech conerves of étale coverings. -/
theorem existsUnique_schemePoints_of_isEtaleConerve
    {G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k} (hG : IsEtaleConerve G)
    (a : (largeSchemePoints X).obj (G.obj (WithInitial.of ⦋0⦌)))
    (ha : (largeSchemePoints X).map (G.map (WithInitial.incl.map (SimplexCategory.δ 0))) a =
      (largeSchemePoints X).map (G.map (WithInitial.incl.map (SimplexCategory.δ 1))) a) :
    ∃! x, (largeSchemePoints X).map (conerveAugmentation G) x = a := by
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have hp := hG.isPushout_succ 0
  rw [hδ] at hp
  obtain ⟨y, hy, hu⟩ := existsUnique_algSpec_map_comp_eq X (conerveAugmentation G) hG.faithfullyFlat
    hp a.down (congrArg ULift.down ha).symm
  exact ⟨⟨y⟩, ULift.ext _ _ hy, fun x hx => ULift.ext _ _ (hu x.down (congrArg ULift.down hx))⟩

/-- **Along a functor equivalent to components, the points of a scheme form a derived stack.** -/
theorem isDerivedStack_nerveElements_schemePoints
    {r : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (hr : AreNaturallyEquivalent r (animatedAlgebras.piZero k)) :
    IsDerivedStack (nerveElements r (largeSchemePoints X)) :=
  isDerivedStack_nerveElements hr (preservesFiniteAlgebraProducts_schemePoints X)
    fun _ hG a ha => existsUnique_schemePoints_of_isEtaleConerve X hG a ha

end DerivedGeometry

end
