import Canon.Lemmas.Cluster.QuantumXVariety.Proofs.Letters
import Canon.Lemmas.Cluster.QuantumXVariety.Proofs.Polygons

/-!
# Existence of the quantum cluster X-variety

The rules of the quantum cluster X-variety respect the relations of the saturated coordinate
groupoid: a feed whose multipliers are positive integers has exactly one quantum cluster
X-variety.

## Main results

* `Cluster.IntegerFeed.pathFunctor_eq_of_saturatedRel`: the relations hold.
* `Cluster.existsUnique_isQuantumXVariety_iff`: existence and uniqueness.
-/

noncomputable section

namespace Cluster

open CategoryTheory Opposite Feed Feed.SkewField IsQuantumXVariety SaturatedCoordinateGroupoid
open IsQuantumDouble (IsMutationRun)
open IsQuantumDouble.IsMutationRun (xImage)
open QuantumXVarietySanity (eq_of_isQuantumXVariety exists_nat_of_isQuantumXVariety op_hom_ext
  toRationalFeed_injective torusMap_eq_of_eq)

attribute [local instance] FintypeCat.fintype

namespace IntegerFeed

/-- The morphism of a letter: the relabelling for a feed isomorphism, and the quantum mutation for
a mutation. -/
def letterHom {g g' : IndexedFeed.{0}} (e : g ⟶ g') :
    QuantumTorusCat.of (integerFeed g') ⟶ QuantumTorusCat.of (integerFeed g) :=
  Sum.elim (fun σ => relabel σ.1 σ.2) (fun kμ => mutate kμ.1.1 kμ.1.2 kμ.2) (e : FeedStep g g')

/-- The functor from the formal composites of mutations and feed isomorphisms to the opposite of
`QTor*` given by these morphisms. -/
def pathFunctor : Paths IndexedFeed.{0} ⥤ QuantumTorusCatᵒᵖ :=
  Paths.lift
    { obj := fun g => op (QuantumTorusCat.of (integerFeed g))
      map := fun e => (letterHom e).op }

/-- The functor on a feed isomorphism. -/
theorem pathFunctor_isoPath {f g : IndexedFeed.{0}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : pathFunctor.map (isoPath σ h) = (relabel σ h).op :=
  Paths.lift_toPath _ _

/-- The functor on a mutation. -/
theorem pathFunctor_mutationPath {f g : IndexedFeed.{0}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    pathFunctor.map (mutationPath k μ h) = (mutate k μ h).op :=
  Paths.lift_toPath _ _

/-- The homomorphism of skew fields of a formal composite. -/
def pathHom {f g : IndexedFeed.{0}}
    (w : (Paths.of IndexedFeed.{0}).obj f ⟶ (Paths.of IndexedFeed.{0}).obj g) :
    (integerFeed g).SkewField →+* (integerFeed f).SkewField :=
  TorusHom.toRingHom (pathFunctor.map w).unop

/-- The homomorphism of an identity. -/
theorem pathHom_id (f : IndexedFeed.{0}) (z : (integerFeed f).SkewField) :
    pathHom (𝟙 ((Paths.of IndexedFeed.{0}).obj f)) z = z :=
  congrArg (fun φ : QuantumTorusCat.of (integerFeed f) ⟶ QuantumTorusCat.of (integerFeed f) =>
    TorusHom.toRingHom φ z)
      (congrArg Quiver.Hom.unop (pathFunctor.map_id ((Paths.of IndexedFeed.{0}).obj f)))

/-- The homomorphism of a composite that begins with a mutation and a feed isomorphism. -/
theorem pathHom_mutation_iso {f f' f'' g : IndexedFeed.{0}} {k : f.1} {μ : f.1 ≃ f'.1}
    {σ : f'.1 ≃ f''.1} (hμ : f.2.IsMutation f'.2 k μ) (hσ : f'.2.IsIsomorphism f''.2 σ)
    (hμσ : f.2.IsMutation f''.2 k (μ.trans σ))
    (r : (Paths.of IndexedFeed.{0}).obj f'' ⟶ (Paths.of IndexedFeed.{0}).obj g)
    (z : (integerFeed g).SkewField) :
    pathHom (mutationPath k μ hμ ≫ isoPath σ hσ ≫ r) z =
      TorusHom.toRingHom (mutate k (μ.trans σ) hμσ) (pathHom r z) := by
  rw [← relabel_comp_mutate k μ σ hμ hσ hμσ, pathHom, Functor.map_comp, Functor.map_comp,
    pathFunctor_mutationPath, pathFunctor_isoPath]
  rfl

/-- The homomorphism of a formal composite `(σ ∘ μ) ^ n` from `f` to `g`.  It sends the images of
the generators under `n` mutations that lead back from `g` to `f` to the generators of `f`. -/
theorem pathHom_polygonWalk {I : FintypeCat.{0}} [DecidableEq I] {i j : I} {g : RationalFeed I}
    {F : ℕ → Feed I} (hF : IsMutationRun F i j) (h0 : F 0 = integerFeed ⟨I, g⟩) :
    ∀ (n : ℕ) (f : RationalFeed I)
      (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f g w → F n = integerFeed ⟨I, f⟩ ∧
        pathHom w (qRoot (integerFeed ⟨I, g⟩)) = qRoot (integerFeed ⟨I, f⟩) ∧
          ∀ l, pathHom w (xImage F i j (qRoot (integerFeed ⟨I, g⟩))
            (X (integerFeed ⟨I, g⟩)) n l) = X (integerFeed ⟨I, f⟩) l
  | 0, f, w, hw => by
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨h0, pathHom_id ⟨I, f⟩ _, fun l => pathHom_id ⟨I, f⟩ _⟩
  | n + 1, f, w, hw => by
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := hw
    obtain ⟨h1, h2, h3⟩ := pathHom_polygonWalk hF h0 n f'' r hr
    have hμσ : f.IsMutation f'' i ((Equiv.refl I).trans (Equiv.swap i j)) :=
      SaturatedTests.isMutation_of_isMutation_of_isIsomorphism hμ hσ
    have hback : f''.IsMutation f j (Equiv.swap i j) := by
      have h4 := SaturatedTests.isMutation_symm hμσ
      rwa [Equiv.refl_trans, Equiv.swap_apply_left, Equiv.symm_swap] at h4
    have key := fun z => pathHom_mutation_iso (f := ⟨I, f⟩) (f' := ⟨I, f'⟩) (f'' := ⟨I, f''⟩)
      (k := i) (μ := Equiv.refl I) (σ := Equiv.swap i j) hμ hσ hμσ r z
    refine ⟨toRationalFeed_injective (RationalFeed.ext (Matrix.ext fun a b => ?_)
      (funext fun a => congrArg Nat.cast ?_)), ?_, fun l => ?_⟩
    · obtain ⟨a, rfl⟩ := (Equiv.swap i j).surjective a
      obtain ⟨b, rfl⟩ := (Equiv.swap i j).surjective b
      refine (hF.ε_swap n a b).trans ?_
      rw [h1]
      exact (integerFeed_ε_of_isMutation (x := ⟨I, f''⟩) (g := ⟨I, f⟩) j _ hback a b).symm
    · obtain ⟨a, rfl⟩ := (Equiv.swap i j).surjective a
      rw [hF.d_swap, h1]
      exact ((integerFeed_cases (x := ⟨I, f''⟩) (g := ⟨I, f⟩) hback.1).2 a).symm
    · rw [key, h2]
      exact mutate_qRoot _ _ hμσ
    · obtain ⟨m, rfl⟩ := (Equiv.swap i j).surjective l
      have h4 : pathHom r (mutationImage (F n) (qRoot (integerFeed ⟨I, g⟩))
          (xImage F i j (qRoot (integerFeed ⟨I, g⟩)) (X (integerFeed ⟨I, g⟩)) n) j m) =
          mutationImage (integerFeed ⟨I, f''⟩) (qRoot (integerFeed ⟨I, f''⟩))
            (X (integerFeed ⟨I, f''⟩)) ((Equiv.refl I).trans (Equiv.swap i j) i) m := by
        refine (IsQuantumDouble.map_mutationImage _ _ _ _ _ _).trans ?_
        rw [h1, Equiv.refl_trans, Equiv.swap_apply_left]
        exact congrArg₂ (fun t Y => mutationImage (integerFeed ⟨I, f''⟩) t Y j m) h2 (funext h3)
      rw [key, IsQuantumDouble.IsMutationRun.xImage_succ, h4]
      exact (congrArg _ (mutate_X (x := ⟨I, f''⟩) (g := ⟨I, f⟩) _ _
        (SaturatedTests.isMutation_symm hμσ) m).symm).trans
          (congrArg (fun φ : QuantumTorusCat.of (integerFeed ⟨I, f⟩) ⟶
            QuantumTorusCat.of (integerFeed ⟨I, f⟩) => TorusHom.toRingHom φ
              (X (integerFeed ⟨I, f⟩) (Equiv.swap i j m)))
            (mutate_comp_mutate (x := ⟨I, f⟩) (g := ⟨I, f''⟩) i _ hμσ
              (SaturatedTests.isMutation_symm hμσ)))

/-- A feed reached from a feed with integral multipliers by mutations and feed isomorphisms is
such a feed. -/
theorem hasIntegerMultipliers_of_path {a b : Paths IndexedFeed.{0}} (p : a ⟶ b) :
    HasIntegerMultipliers a → HasIntegerMultipliers b := by
  induction p using Paths.induction with
  | id => exact id
  | comp p e ih =>
    refine fun h b => ?_
    rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
    · obtain ⟨a, rfl⟩ := σ.surjective b
      exact (ih h a).imp fun n hn => (hσ.2 a).trans hn
    · obtain ⟨a, rfl⟩ := μ.surjective b
      exact (ih h a).imp fun n hn => (hμ.1 a).trans hn

/-- Two formal composites that are identified in the groupoid have the same image. -/
theorem pathFunctor_eq_of_saturatedRel (x y : IndexedFeed.{0})
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : SaturatedRel (X := x) (Y := y) p q) (hx : HasIntegerMultipliers x) :
    pathFunctor.map p = pathFunctor.map q := by
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', p, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · rw [Functor.map_comp, pathFunctor_isoPath, pathFunctor_isoPath, pathFunctor_isoPath]
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (relabel_comp σ τ hσ hτ hστ))
  · rw [Functor.map_comp, pathFunctor_isoPath, relabel_refl]
    exact Category.id_comp _
  · rw [Functor.map_comp, pathFunctor_isoPath, pathFunctor_mutationPath,
      pathFunctor_mutationPath]
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (mutate_comp_relabel σ k μ hσ hμ hσμ))
  · rw [Functor.map_comp, pathFunctor_mutationPath, pathFunctor_isoPath,
      pathFunctor_mutationPath]
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (relabel_comp_mutate k μ σ hμ hσ hμσ))
  · have h1 : pathFunctor.map (mutationPath k μ hμ) ≫
        pathFunctor.map (mutationPath (μ k) μ.symm hμ') = 𝟙 _ := by
      rw [pathFunctor_mutationPath, pathFunctor_mutationPath]
      exact op_comp.symm.trans (congrArg Quiver.Hom.op (mutate_comp_mutate k μ hμ hμ'))
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, h1, Category.id_comp]
  · obtain ⟨F, h0, hF⟩ := IsQuantumDouble.exists_isMutationRun (integerFeed x) i j
    obtain ⟨h3, h4, h5⟩ := pathHom_polygonWalk hF h0 _ _ p hw
    have h6 : (integerFeed x).ε = x.2.ε :=
      congrArg RationalFeed.ε (toRationalFeed_integerFeed hx)
    have h7 := hF.xImage_polygon h0 (by rw [h6]; exact h1) (by rw [h6]; exact h2) h3
    have h8 : pathFunctor.map p = 𝟙 _ :=
      op_hom_ext (fun l => (congrArg (pathHom p) (h7 l)).symm.trans (h5 l)) h4
    rw [h8]
    simp

variable {i : IndexedFeed.{0}}

/-- Two formal composites that give the same morphism of the groupoid have the same image. -/
theorem pathFunctor_eq_of_compClosure (hi : HasIntegerMultipliers i) {x y : IndexedFeed.{0}}
    (hx : IsEquivalent i x)
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : HomRel.CompClosure SaturatedRel p q) : pathFunctor.map p = pathFunctor.map q := by
  cases h with
  | intro a b u m₁ m₂ v hr =>
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => pathFunctor.map u ≫ t ≫ pathFunctor.map v)
      (pathFunctor_eq_of_saturatedRel a b m₁ m₂ hr
        ((hx.trans ⟨u⟩).elim fun p => hasIntegerMultipliers_of_path p hi))

/-- The quantum cluster X-variety: a class goes to the quantum torus algebra of its
representative, and the class of a formal composite to its image under `pathFunctor`. -/
def xVariety (hi : HasIntegerMultipliers i) :
    SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ where
  obj c := op (QuantumTorusCat.of (integerFeed (representative c)))
  map {c c'} w := Quot.liftOn w.hom
    (fun p : (Paths.of IndexedFeed.{0}).obj (representative c) ⟶
      (Paths.of IndexedFeed.{0}).obj (representative c') => pathFunctor.map p)
    fun p q h => pathFunctor_eq_of_compClosure hi (isEquivalent_representative c) p q h
  map_id c := pathFunctor.map_id _
  map_comp := by
    rintro c c' c'' ⟨⟨p⟩⟩ ⟨⟨q⟩⟩
    exact pathFunctor.map_comp p q

/-- The functor `xVariety` is the quantum cluster X-variety. -/
theorem isQuantumXVariety_xVariety (hi : HasIntegerMultipliers i) :
    IsQuantumXVariety i (xVariety hi) := by
  refine ⟨fun c => integerFeed (representative c), fun c => toRationalFeed_integerFeed
      ((isEquivalent_representative c).elim fun p => hasIntegerMultipliers_of_path p hi),
    fun c => rfl, fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · rw [torusMap_eq_of_eq (F := xVariety hi) (t := fun c => integerFeed (representative c))
      (fun c => rfl) (isoHom c c' σ h) (m := (relabel σ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans (pathFunctor_isoPath σ h)))]
    exact ⟨relabel_qRoot σ h, relabel_X σ h⟩
  · rw [torusMap_eq_of_eq (F := xVariety hi) (t := fun c => integerFeed (representative c))
      (fun c => rfl) (mutationHom c c' k μ h) (m := (mutate k μ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans (pathFunctor_mutationPath k μ h)))]
    exact ⟨mutate_qRoot k μ h, mutate_X k μ h⟩

end IntegerFeed

/-- A feed has a quantum cluster X-variety, and exactly one, if and only if its multipliers are
integers. -/
theorem existsUnique_isQuantumXVariety_iff (i : IndexedFeed.{0}) :
    (∃! F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ, IsQuantumXVariety i F) ↔
      ∀ a, ∃ n : ℕ, i.2.d a = n :=
  ⟨fun h => h.exists.elim fun _ hF => exists_nat_of_isQuantumXVariety hF, fun h =>
    ⟨IntegerFeed.xVariety h, IntegerFeed.isQuantumXVariety_xVariety h, fun _ hF =>
      eq_of_isQuantumXVariety hF (IntegerFeed.isQuantumXVariety_xVariety h)⟩⟩

end Cluster
