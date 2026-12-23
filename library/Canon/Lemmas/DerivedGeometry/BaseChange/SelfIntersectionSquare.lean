import Canon.Lemmas.DerivedGeometry.AnimatedDG.EquivalentEdges
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineLineSelfIntersection
import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushoutSquare
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.InfinityCat.Stable.SquareSpanEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Pushouts of animated algebras with an ordinary corner

When a square of ordinary algebras is a pushout of animated algebras, the pushout of extensions
resolving its legs resolves its corner.  Over a field of characteristic zero the pushout of a point
of the line with itself has homology in degree one, so it is not an ordinary algebra.

## Main results

* `DerivedGeometry.exists_isHomologyBijective_of_isPushout`: the corner of a pushout.
* `DerivedGeometry.not_isPushout_of_point`: the self-intersection of a point of the line.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve InfinityCat
  CommDGAlgCat FoundationalLemmas.SigmaInfinity FurtherTheory.StrictSpans

noncomputable section

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

open CellExtension

section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The corner of a pushout.**  If a square of ordinary algebras is a pushout of animated
algebras, its corner is resolved by the pushout of extensions that resolve its legs. -/
theorem exists_isHomologyBijective_of_isPushout {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A}
    {ψ : B ⟶ C} {i : A ⟶ D} {j : C ⟶ D} {w : ψ ≫ j = φ ≫ i}
    (h : animatedAlgebras.IsPushout (squareNerveMap (squareOfMaps φ ψ i j w) ≫
      animatedAlgebras.ofAlgebraFunctor k))
    {E F : CellExtension (resolvedObj k B).1} {p : E.total ⟶ (resolvedObj k A).1}
    {q : F.total ⟶ (resolvedObj k C).1} (hp : IsHomologyBijective p) (hq : IsHomologyBijective q)
    (hpφ : E.incl ≫ p = resolutionMap ((degreeZeroAlgebras k).map φ))
    (hqψ : F.incl ≫ q = resolutionMap ((degreeZeroAlgebras k).map ψ)) :
    ∃ u : (semifreePushout E F).1 ⟶ (resolvedObj k D).1, IsHomologyBijective u := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hR : ∀ {X Y Z : CommAlgCat.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z),
      resolutionMap ((degreeZeroAlgebras k).map (f ≫ g)) =
        resolutionMap ((degreeZeroAlgebras k).map f) ≫
          resolutionMap ((degreeZeroAlgebras k).map g) :=
    fun f g => (congrArg resolutionMap ((degreeZeroAlgebras k).map_comp f g)).trans
      (resolutionMap_comp _ _)
  have hsq : F.incl ≫ q ≫ resolutionMap ((degreeZeroAlgebras k).map j) =
      E.incl ≫ p ≫ resolutionMap ((degreeZeroAlgebras k).map i) := by
    rw [← Category.assoc, hqψ, ← Category.assoc, hpφ]
    exact (hR ψ j).symm.trans ((congrArg (fun f => resolutionMap ((degreeZeroAlgebras k).map f))
      w).trans (hR φ i))
  have sq := F.isPushout_pushHom E.incl
  -- the two squares have equivalent spans
  have hspan := areNaturallyEquivalent_squareSpan (toResolvedSquare w hpφ hqψ
    (sq.inr_desc _ _ hsq) (sq.inl_desc _ _ hsq)) fun c hc => by
      obtain ⟨a, b⟩ := c
      fin_cases a <;> fin_cases b
      · exact invertsEdge_id _
      · exact invertsEdge_homOfMap hq
      · exact invertsEdge_homOfMap hp
      · exact absurd rfl hc
  obtain ⟨ε, hε⟩ := (areNaturallyEquivalent_of_isPushoutSquare (isPushoutSquare_semifreePushout E F)
    ((isPushout_ofAlgebra_iff w).1 h) hspan).exists_edge (unitSquareVertex 1 1)
  have := (InfinityCat.isInvertibleEdge_iff_isIso_class ε).1 hε
  obtain ⟨a, ha, -⟩ := exists_isHomologyBijective_of_iso (X := semifreePushout E F)
    (Y := resolvedObj k D) (@asIso _ _ _ _ _ this)
  exact ⟨a, ha⟩

end

section

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- The pushout with itself of an extension resolving a point of the line is not bijective on
homology to an algebra without homology in degree one. -/
theorem not_isHomologyBijective_pushout_self {R D : (semifreeAlgebras k).Obj}
    (hR : ∀ n : ℤ, n ≠ 0 → homogeneousCycles R.1 n ≤ homogeneousBoundaries R.1 n)
    (e : R.1.zeroHomology ≃ₐ[k] Polynomial k) (E : CellExtension R.1)
    (q : E.total ⟶ (groundSemifree k).1) (hq : IsHomologyBijective q)
    (hD : homogeneousCycles D.1 1 ≤ homogeneousBoundaries D.1 1)
    (u : (semifreePushout E E).1 ⟶ D.1) : ¬ IsHomologyBijective u := fun hu => by
  obtain ⟨-, -, z, hz, hz', -⟩ := exists_homology_pushout_self_polynomial hR e E q hq
  exact hz' (hu.mem_boundaries_of_map_mem hz (hD (map_mem_cycles u hz)))

/-- **The self-intersection of a point of the line is not an ordinary algebra.** -/
theorem not_isPushout_of_point {A D : CommAlgCat.{u} k} (e : A ≃ₐ[k] k)
    {φ : CommAlgCat.of k (Polynomial k) ⟶ A} {i j : A ⟶ D} {w : φ ≫ j = φ ≫ i} :
    ¬ animatedAlgebras.IsPushout (squareNerveMap (squareOfMaps φ φ i j w) ≫
      animatedAlgebras.ofAlgebraFunctor k) := by
  intro h
  let B := CommAlgCat.of k (Polynomial k)
  obtain ⟨E, p, hp, -, hpb, -⟩ := exists_semifree_factorization
    (B := resolvedObj k B) (C := resolvedObj k A) (resolutionMap ((degreeZeroAlgebras k).map φ))
  obtain ⟨u, hu⟩ := exists_isHomologyBijective_of_isPushout h hpb hpb hp hp
  let g : ofAlgebra k A ⟶ groundAlgebra k := ofAlgebraMap e.toAlgHom ≫ ObjectProperty.homMk
    { toAlgHom := AlgHom.id k k
      map_mem := fun h => h
      map_d := fun _ => rfl }
  have hg : IsHomologyBijective g :=
    ⟨fun y _ => ⟨e.symm y, 0, rfl, (add_zero _).trans (e.apply_symm_apply y)⟩,
      fun a _ ⟨_, hb⟩ => ⟨0, (e.injective (hb.symm.trans (map_zero e).symm)).symm⟩⟩
  exact not_isHomologyBijective_pushout_self
    (fun n hn z hz => mem_homogeneousBoundaries_resolvedObj B hn ⟨z, hz⟩)
    (AlgEquiv.ofBijective (resolvedZeroProj B) (bijective_resolvedZeroProj B)) E
    (p ≫ resolutionProj _ ≫ g) (hpb.trans ((isHomologyBijective_resolutionProj fun i hi =>
      (Submodule.eq_bot_iff _).2 fun x hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx).trans hg))
    (fun z hz => mem_homogeneousBoundaries_resolvedObj _ one_ne_zero ⟨z, hz⟩) u hu

end

end DerivedGeometry
