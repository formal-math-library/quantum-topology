import Canon.InfinityCat.SymmetricMonoidal

/-!
# CoCartesian sections of families of infinity-categories

For a map `q : X ⟶ B` of simplicial sets and a map `g : K ⊗ T ⟶ B`, the coCartesian sections
along `K` of `q` over `g` form a simplicial set over `T`: a vertex over a vertex `t` of `T` is a
map `K ⟶ X` over `g (-, t)` that sends every edge of `K` to a `q`-coCartesian edge.  For `T` a
point this is the infinity-category of coCartesian sections of `q` pulled back to `K`; for `T`
the nerve of pointed finite sets and `g` of the form `f ▷ T` it is their pointwise symmetric
monoidal structure.

## Main definitions

* `InfinityCat.IsCoCartesianSection q f s`: `s` is a coCartesian section of `q` over `f`.
* `InfinityCat.coCartesianSections q g`: the coCartesian sections, as a simplicial subset of
  `Fun(K, X) × T`.
* `InfinityCat.coCartesianSectionsProj q g`: its projection to `T`.
* `InfinityCat.coCartesianSectionsRestrict q g a`: restriction along a map `a : K' ⟶ K`.
* `InfinityCat.coCartesianSectionsEval q g k`: evaluation at a vertex `k` of `K`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X B T K K' : SSet.{u}}

/-- A map `s : K ⟶ X` is a *coCartesian section* of `q : X ⟶ B` over `f : K ⟶ B` if it lies over
`f` and sends every edge of `K` to a `q`-coCartesian edge.

See more: lurie-ha p.703 ; lurie-htt p.396 -/
def IsCoCartesianSection (q : X ⟶ B) (f : K ⟶ B) (s : K ⟶ X) : Prop :=
  s ≫ q = f ∧ ∀ e : K _⦋1⦌, IsCoCartesianEdge q (s.app _ e)

/-- The *coCartesian sections* along `K` of `q : X ⟶ B` over `g : K ⊗ T ⟶ B`, as a simplicial
subset of `Fun(K, X) × T`: the pairs of a simplex of `Fun(K, X)` and a simplex `τ` of `T` such
that the first lies over `g` restricted along `τ` and each of its vertices is a map `K ⟶ X` that
sends every edge to a `q`-coCartesian edge.  Its fibre over a vertex `t` of `T` is the full
simplicial subset of the maps over `g (-, t)` spanned by the coCartesian sections.

See more: lurie-ha p.703 ; lurie-htt p.396
Convention: the source has no parameter; here sections of q are pulled back along g and parametrised by T, and T a point, g the identity give the source's. All edges of K are marked and sent to q-coCartesian edges: for a coCartesian fibration this is coCartesian over each edge, otherwise stronger. -/
def coCartesianSections (q : X ⟶ B) (g : K ⊗ T ⟶ B) : ((ihom K).obj X ⊗ T).Subcomplex where
  obj Δ := {x | (fst ((ihom K).obj X) T ≫ (ihom K).map q).app Δ x =
      (snd ((ihom K).obj X) T ≫ MonoidalClosed.curry g).app Δ x ∧
    (fst ((ihom K).obj X) T).app Δ x ∈ (fullSubcomplex ((ihom K).obj X)
      {s | ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)}).obj Δ}
  map {U V} φ x hx := by
    refine ⟨?_, ?_⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx.1]
    · rw [NatTrans.naturality_apply]
      exact (fullSubcomplex ((ihom K).obj X) _).map φ hx.2

/-- The projection of the coCartesian sections to the parameter simplicial set.

See more: lurie-htt p.396
Convention: the source's sections have no parameter; for T a point this is the map to a point. -/
abbrev coCartesianSectionsProj (q : X ⟶ B) (g : K ⊗ T ⟶ B) :
    (coCartesianSections q g : SSet.{u}) ⟶ T :=
  (coCartesianSections q g).ι ≫ snd _ _

/-- The family of the coCartesian sections lies over `g`. -/
theorem coCartesianSectionsFamily_comp (q : X ⟶ B) (g : K ⊗ T ⟶ B) :
    (coCartesianSections q g).ι ≫ fst _ _ ≫ (ihom K).map q =
      coCartesianSectionsProj q g ≫ MonoidalClosed.curry g := by
  ext Δ ⟨x, hx⟩
  exact hx.1

/-- The map of a vertex of `Fun(K, X)` restricted along `a : K' ⟶ K` is the composite with `a`. -/
theorem homVertexEquiv_symm_pre_app (a : K' ⟶ K) (w : ((ihom K).obj X) _⦋0⦌) :
    (homVertexEquiv K' X).symm (((MonoidalClosed.pre a).app X).app _ w) =
      a ≫ (homVertexEquiv K X).symm w :=
  rfl

/-- The family of the restriction of the coCartesian sections along `a` lies over the restriction
of `g`. -/
theorem coCartesianSectionsFamily_restrict_comp (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) :
    ((coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T) ≫ fst _ _ ≫
        (ihom K').map q =
      ((coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T) ≫ snd _ _ ≫
        MonoidalClosed.curry (a ▷ T ≫ g) := by
  rw [← MonoidalClosed.curry_pre_app, Category.assoc, Category.assoc, whiskerRight_fst_assoc,
    whiskerRight_snd_assoc, ← (MonoidalClosed.pre a).naturality q,
    reassoc_of% (coCartesianSectionsFamily_comp q g)]

/-- Restriction along `a : K' ⟶ K` carries coCartesian sections to coCartesian sections. -/
theorem coCartesianSections_range_restrict_le (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) :
    Subcomplex.range ((coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T) ≤
      coCartesianSections q (a ▷ T ≫ g) := by
  intro Δ y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨?_, fun v e => ?_⟩
  · have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coCartesianSectionsFamily_restrict_comp q g a) Δ) x
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
    exact h
  · have h := x.2.2 v (a.app _ e)
    rw [NatTrans.comp_app_apply, ← NatTrans.comp_app_apply ((MonoidalClosed.pre a).app X ▷ T),
      whiskerRight_fst, NatTrans.comp_app_apply, ← NatTrans.naturality_apply,
      homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply]
    exact h

/-- Restriction of coCartesian sections along a map `a : K' ⟶ K`.

See more: lurie-htt p.234
Convention: the source's restriction of marked sections from a cone to its diagram, for any map of bases and with parameters. -/
noncomputable def coCartesianSectionsRestrict (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) :
    (coCartesianSections q g : SSet.{u}) ⟶ coCartesianSections q (a ▷ T ≫ g) :=
  Subcomplex.lift ((coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T)
    (coCartesianSections_range_restrict_le q g a)

/-- Restriction of coCartesian sections lies over the parameter simplicial set. -/
theorem coCartesianSectionsRestrict_proj (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) :
    coCartesianSectionsRestrict q g a ≫ coCartesianSectionsProj q (a ▷ T ≫ g) =
      coCartesianSectionsProj q g := by
  rw [coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_snd]

/-- Evaluation of coCartesian sections at a vertex `k` of `K`.

See more: lurie-htt p.234
Convention: valued in `X`: over `t` the value lies in the fibre over `g (k, t)` (`coCartesianSectionsEval_comp`), so for `T` a point it is the source's map to the fibre over the vertex, followed by the inclusion; that it is a trivial fibration for a cone point is a theorem, not part of the definition. -/
noncomputable def coCartesianSectionsEval (q : X ⟶ B) (g : K ⊗ T ⟶ B) (k : K _⦋0⦌) :
    (coCartesianSections q g : SSet.{u}) ⟶ X :=
  lift (SSet.const k) (𝟙 _) ≫
    MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)

/-- The value at `k` of a coCartesian section lies over the value of `g` at `k`. -/
theorem coCartesianSectionsEval_comp (q : X ⟶ B) (g : K ⊗ T ⟶ B) (k : K _⦋0⦌) :
    coCartesianSectionsEval q g k ≫ q =
      lift (SSet.const k) (coCartesianSectionsProj q g) ≫ g := by
  have h : ((coCartesianSections q g).ι ≫ fst _ _) ≫ (ihom K).map q =
      coCartesianSectionsProj q g ≫ MonoidalClosed.curry g :=
    (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp q g)
  rw [coCartesianSectionsEval, Category.assoc, ← MonoidalClosed.uncurry_natural_right, h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc]
  simp

end InfinityCat
