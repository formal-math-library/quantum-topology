import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Small simplices relative to a subset, and compactly supported simplices

A simplex on an extended simplex need not have compact image.  For a directed family of subsets
which absorbs the compact sets, such as the finite subcomplexes of a CW complex, the simplices
with image in a member nevertheless model all simplices: their restrictions to the standard
simplices are all singular simplices, and restriction is a trivial fibration member by member.

## Main results

* `CobordismLow.isWeakEquivalence_iSup_extSub_ι`: simplices inside the members of such a family.
* `CobordismLow.isWeakEquivalence_extSub_cover`: small simplices of two open sets inside a subset.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Set

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {X : Type} [TopologicalSpace X]

section Exhaustion

variable {ι : Type} [Nonempty ι] (W : ι → Set X) (hdir : Directed (· ⊆ ·) W)

include hdir in
/-- A map from the boundary of a simplex into the simplices inside the members of a directed
family has its image inside one member. -/
theorem exists_range_le_extSub {n : ℕ}
    (f : (∂Δ[n] : SSet.{0}) ⟶ (⨆ i, extSub (W i)).toSSet) :
    ∃ i, ∀ c x, ((f.app c x).1) ∈ (extSub (W i)).obj c := by
  obtain _ | n := n
  · refine ⟨Classical.arbitrary ι, fun c x => ?_⟩
    exact absurd x.2 (by simp)
  · have hj : ∀ j : Fin (n + 2), ∃ i,
        (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).1 ∈ (extSub (W i)).obj (op ⦋n⦌) := fun j => by
      simpa using (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).2
    choose i hi using hj
    obtain ⟨k, hk⟩ := hdir.finite_le i
    refine ⟨k, fun c x => ?_⟩
    obtain ⟨x, hx⟩ := x
    simp only [SSet.boundary_eq_iSup, SSet.stdSimplex.face_singleton_compl,
      Subfunctor.iSup_obj, Set.mem_iUnion, SSet.Subcomplex.mem_ofSimplex_obj_iff] at hx
    obtain ⟨j, g, rfl⟩ := hx
    have h := (extSub (W (i j))).map g.op (hi j)
    have hval : (SSet.boundary.ι j ≫ f).app c (SSet.stdSimplex.objEquiv.symm g) =
        (⨆ i, extSub (W i)).toSSet.map g.op (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)) := by
      conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)]
      rfl
    intro s
    refine hk j ?_
    refine Eq.subst (motive := fun σ : C(ExtSimplex c.unop.len, X) => σ s ∈ W (i j)) ?_ (h s)
    exact (congrArg Subtype.val hval).symm

variable (hcompact : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ W i)

include hdir hcompact in
/-- **Simplices inside the members of a directed family absorbing the compact sets** include into
all simplices by a weak homotopy equivalence. -/
theorem isWeakEquivalence_iSup_extSub_ι :
    HigherCat.IsWeakEquivalence (⨆ i, extSub (W i)).ι := by
  have hT : HigherCat.IsWeakEquivalence (extSing.toSing X) := isWeakEquivalence_toSing X
  have hp : HigherCat.IsWeakEquivalence ((⨆ i, extSub (W i)).ι ≫ extSing.toSing X) := by
    refine isWeakEquivalence_of_rlp fun i hi => ?_
    have hb : ∀ {n : ℕ} (b : (Δ[n] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of X)),
        ∃ i, SSet.Subcomplex.range b ≤ topSub (W i) := fun {n} b => by
      let t := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv b)
      obtain ⟨i, hi⟩ := hcompact (Set.range t) (isCompact_range t.continuous)
      refine ⟨i, ?_⟩
      rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
      exact fun x => hi ⟨x, rfl⟩
    have h : (MorphismProperty.monomorphisms SSet.{0}).rlp
        ((⨆ i, extSub (W i)).ι ≫ extSing.toSing X) := by
      rw [SSet.rlp_monomorphisms]
      rintro A B g ⟨n⟩
      refine ⟨fun {f b} sq => ?_⟩
      obtain ⟨i₀, hi₀⟩ := hb b
      obtain ⟨i₁, hi₁⟩ := exists_range_le_extSub W hdir f
      obtain ⟨k, hk₀, hk₁⟩ := hdir i₀ i₁
      let f' : (∂Δ[n] : SSet.{0}) ⟶ (extSub (W k)).toSSet :=
        SSet.Subcomplex.lift (f ≫ (⨆ i, extSub (W i)).ι) (by
          rintro c _ ⟨x, rfl⟩ s
          exact hk₁ (hi₁ c x s))
      let b' : (Δ[n] : SSet.{0}) ⟶ (topSub (W k)).toSSet :=
        SSet.Subcomplex.lift b (hi₀.trans fun c τ hτ x => hk₀ (hτ x))
      have sq' : CommSq f' (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (restrictSub (W k)) b' :=
        ⟨(cancel_mono (topSub (W k)).ι).1 sq.w⟩
      have := hasLiftingProperty_restrictSub (W k) n
      let incl : (extSub (W k)).toSSet ⟶ (⨆ i, extSub (W i)).toSSet :=
        SSet.Subcomplex.homOfLE (le_iSup (fun i => extSub (W i)) k)
      refine CommSq.HasLift.mk' ⟨sq'.lift ≫ incl, ?_, ?_⟩
      · rw [← cancel_mono (⨆ i, extSub (W i)).ι, ← Category.assoc, sq'.fac_left]
        rfl
      · exact congrArg (· ≫ (topSub (W k)).ι) sq'.fac_right
    exact h i (MorphismProperty.monomorphisms.infer_property i)
  exact hT.of_comp_right hp

end Exhaustion

section Relative

/-- The simplices of a subspace are the simplices with image in it. -/
noncomputable def subspaceSimplices (T : Set X) : extComplex T ≅ (extSub T).toSSet where
  hom := SSet.Subcomplex.lift (extSing.map ⟨Subtype.val, continuous_subtype_val⟩)
    (by rintro c _ ⟨σ, rfl⟩ s; exact ((show C(ExtSimplex c.unop.len, T) from σ) s).2)
  inv :=
    { app := fun c => ↾fun σ =>
        (⟨fun s => ⟨(show C(ExtSimplex c.unop.len, X) from σ.1) s, σ.2 s⟩, by fun_prop⟩ :
          C(ExtSimplex c.unop.len, T))
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The simplices inside a subset form a Kan complex. -/
theorem kanComplex_extSub (T : Set X) : SSet.KanComplex (extSub T).toSSet := by
  have := extSing.kanComplex (X := T)
  exact HomotopicalAlgebra.isFibrant_of_fibration (subspaceSimplices T).inv

/-- The small simplices of a cover of a subset lie in its simplices. -/
theorem extSub_cover_le (U V T : Set X) : extSub (U ∩ T) ⊔ extSub (V ∩ T) ≤ extSub T := by
  rintro c σ (h | h) <;> exact fun s => (h s).2

/-- **Small simplices relative to a subset.** For two open sets covering `T`, the simplices of
`T` with image in one of them include into all simplices of `T` by a weak homotopy
equivalence. -/
theorem isWeakEquivalence_extSub_cover {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V) :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE (extSub_cover_le U V T)) := by
  have h := isWeakEquivalence_extSub_sup_ι (Subtype.val ⁻¹' U : Set T) (Subtype.val ⁻¹' V)
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => hT x.2)
  let e : (extSub (Subtype.val ⁻¹' U : Set T) ⊔ extSub (Subtype.val ⁻¹' V)).toSSet ≅
      (extSub (U ∩ T) ⊔ extSub (V ∩ T)).toSSet :=
    { hom := SSet.Subcomplex.lift
        ((extSub (Subtype.val ⁻¹' U : Set T) ⊔ extSub (Subtype.val ⁻¹' V)).ι ≫
          (subspaceSimplices T).hom ≫ (extSub T).ι) (by
        rintro c _ ⟨⟨σ, hσ⟩, rfl⟩
        exact hσ.imp (fun h s => ⟨h s, ((show C(ExtSimplex c.unop.len, T) from σ) s).2⟩)
          fun h s => ⟨h s, ((show C(ExtSimplex c.unop.len, T) from σ) s).2⟩)
      inv := SSet.Subcomplex.lift
        (SSet.Subcomplex.homOfLE (extSub_cover_le U V T) ≫ (subspaceSimplices T).inv) (by
        rintro c _ ⟨⟨σ, hσ⟩, rfl⟩
        exact hσ.imp (fun h s => (h s).1) fun h s => (h s).1)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have he : SSet.Subcomplex.homOfLE (extSub_cover_le U V T) =
      e.inv ≫ (extSub (Subtype.val ⁻¹' U : Set T) ⊔ extSub (Subtype.val ⁻¹' V)).ι ≫
        (subspaceSimplices T).hom := rfl
  rw [he]
  have : IsIso e.inv := e.isIso_inv
  have : IsIso (subspaceSimplices T).hom := (subspaceSimplices T).isIso_hom
  exact (isWeakEquivalence_of_isIso e.inv).comp
    (h.comp (isWeakEquivalence_of_isIso (subspaceSimplices T).hom))

end Relative

end CobordismLow
