import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.CoCartesianEdges

/-!
# Families of bimodules on other shapes

The bimodules between two algebras `A` and `B` are families on the objects over the interval with
`A` and `B` at the two ends.  Here the objects over the interval are replaced by a simplicial set
over them, such as the nerve of a category with fewer or more morphisms.

## Main definitions and results

* `Checks.MoritaMapping.endPart`: the part over one end of the interval
* `Checks.MoritaMapping.shapeFamilies`: the families on a simplicial set over the interval
* `Checks.MoritaMapping.shapeMap` and `Checks.MoritaMapping.exists_shapeMap`: such families as maps
  of two variables
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C S T T' : SSet.{u}}

/-- The part of a simplicial set over the interval that lies over the end `v`. -/
def endPart (π : S ⟶ interval.{u}) (v : Fin 2) : S.Subcomplex :=
  (Subcomplex.range (NDelta.endpoint.{u} v)).preimage π

/-- The part over one end, as a simplicial set over the nerve of the opposite of the simplex
category. -/
def endPart.base (π : S ⟶ interval.{u}) (v : Fin 2) : (endPart π v : SSet.{u}) ⟶ NDelta.{u} 1 :=
  (endPart π v).ι ≫ π ≫ NDelta.overProj.{u} _

/-- The families on a simplicial set `S` over the interval which are given by the algebras `A` and
`B` over its ends and send the edges in `M` to coCartesian edges. -/
def shapeFamilies (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C)
    (π : S ⟶ interval.{u}) (M : Set (S _⦋1⦌)) : ((ihom S).obj C ⊗ NDelta.{u} m).Subcomplex :=
  eqLocus (fst _ _ ≫ (ihom S).map p)
      (snd _ _ ≫ MonoidalClosed.curry (π ▷ _ ≫ intervalBase.{u} m)) ⊓
    (⨅ v : Fin 2, eqLocus (fst _ _ ≫ (MonoidalClosed.pre (endPart π v).ι).app C)
      (snd _ _ ≫ MonoidalClosed.curry
        (endPart.base π v ▷ _ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v))) ⊓
    (InfinityCat.fullSubcomplex ((ihom S).obj C)
      {x | ∀ e ∈ M, IsCoCartesianEdge p (((homVertexEquiv _ C).symm x).app _ e)}).preimage (fst _ _)

variable {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C} {π : S ⟶ interval.{u}}
  {M : Set (S _⦋1⦌)}

/-- The projection of the families to the nerve of the opposite of `Δᵐ`. -/
def shapeFamilies.proj (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C)
    (π : S ⟶ interval.{u}) (M : Set (S _⦋1⦌)) :
    (shapeFamilies p A B π M : SSet.{u}) ⟶ NDelta.{u} m :=
  (shapeFamilies p A B π M).ι ≫ snd _ _

/-- A family as a map of two variables. -/
def shapeMap (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) : S ⊗ T ⟶ C :=
  MonoidalClosed.uncurry (g ≫ (shapeFamilies p A B π M).ι ≫ fst _ _)

theorem shapeMap_precomp (h : T' ⟶ T) (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) :
    shapeMap (h ≫ g) = S ◁ h ≫ shapeMap g := by
  rw [shapeMap, Category.assoc, MonoidalClosed.uncurry_natural_left, shapeMap]

/-- A family lies over the objects of `Δᵐ⁺¹` with the given coordinates. -/
theorem shapeMap_comp (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) :
    shapeMap g ≫ p =
      (π ⊗ₘ (g ≫ shapeFamilies.proj p A B π M)) ≫ intervalBase.{u} m := by
  have h : (shapeFamilies p A B π M).ι ≫ fst _ _ ≫ (ihom S).map p =
      (shapeFamilies p A B π M).ι ≫ snd _ _ ≫
        MonoidalClosed.curry (π ▷ _ ≫ intervalBase.{u} m) := by
    ext d ⟨x, hx⟩
    exact hx.1.1
  rw [shapeMap, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc, h,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc, shapeFamilies.proj, tensorHom_def',
    Category.assoc]

/-- A family is given by the two algebras over the ends of the interval. -/
theorem endPart_shapeMap (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) (v : Fin 2) :
    (endPart π v).ι ▷ T ≫ shapeMap g =
      (endPart.base π v ⊗ₘ (g ≫ shapeFamilies.proj p A B π M)) ≫ inv (NDelta.split.{u} m) ≫
        ![A, B] v := by
  have h : (shapeFamilies p A B π M).ι ≫ fst _ _ ≫
      (MonoidalClosed.pre (endPart π v).ι).app C =
        (shapeFamilies p A B π M).ι ≫ snd _ _ ≫ MonoidalClosed.curry
          (endPart.base π v ▷ _ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v) := by
    ext d ⟨x, hx⟩
    have hx' := hx.1.2
    rw [Subfunctor.iInf_obj, Set.mem_iInter] at hx'
    exact hx' v
  rw [shapeMap, ← MonoidalClosed.uncurry_pre_app, Category.assoc, Category.assoc, h,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc, shapeFamilies.proj, tensorHom_def',
    Category.assoc]

/-- A family sends the edges in `M` to coCartesian edges. -/
theorem isCoCartesianEdge_shapeMap (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})) {e : S _⦋1⦌}
    (he : e ∈ M) (t : T _⦋0⦌) : IsCoCartesianEdge p ((shapeMap g).app _ (e, T.σ 0 t)) := by
  have h : IsCoCartesianEdge p (((homVertexEquiv _ C).symm
      ((g ≫ (shapeFamilies p A B π M).ι ≫ fst _ _).app _ t)).app _ e) :=
    (vertex_mem_fullSubcomplex_iff _).1 (g.app _ t).2.2 e he
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
    lift_id_const_app_one] at h
  exact h

/-- Families are determined by their maps of two variables and their projections. -/
theorem hom_shapeFamilies_ext {g g' : T ⟶ (shapeFamilies p A B π M : SSet.{u})}
    (h : shapeMap g = shapeMap g')
    (h' : g ≫ shapeFamilies.proj p A B π M = g' ≫ shapeFamilies.proj p A B π M) : g = g' := by
  rw [← cancel_mono (shapeFamilies p A B π M).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact MonoidalClosed.uncurry_injective h
  · rw [Category.assoc, Category.assoc]
    exact h'

/-- A map of two variables with the two algebras over the ends of the interval, which sends the
edges in `M` to coCartesian edges, is a family. -/
theorem exists_shapeMap (G : S ⊗ T ⟶ C) (τ : T ⟶ NDelta.{u} m)
    (h : G ≫ p = (π ⊗ₘ τ) ≫ intervalBase.{u} m)
    (hv : ∀ v : Fin 2, (endPart π v).ι ▷ T ≫ G =
      (endPart.base π v ⊗ₘ τ) ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v)
    (he : ∀ e ∈ M, ∀ t : T _⦋0⦌, IsCoCartesianEdge p (G.app _ (e, T.σ 0 t))) :
    ∃ g : T ⟶ (shapeFamilies p A B π M : SSet.{u}),
      shapeMap g = G ∧ g ≫ shapeFamilies.proj p A B π M = τ := by
  have hfull : ∀ t : T _⦋0⦌, (MonoidalClosed.curry G).app _ t ∈
      ({x | ∀ e ∈ M, IsCoCartesianEdge p (((homVertexEquiv _ C).symm x).app _ e)} :
        Set (((ihom S).obj C) _⦋0⦌)) := fun t e hi => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      NatTrans.comp_app_apply, lift_id_const_app_one]
    exact he e hi t
  have hp : MonoidalClosed.curry G ≫ (ihom S).map p =
      τ ≫ MonoidalClosed.curry (π ▷ _ ≫ intervalBase.{u} m) := by
    rw [← MonoidalClosed.curry_natural_right, h, ← MonoidalClosed.curry_natural_left,
      tensorHom_def', Category.assoc]
  have hends : ∀ v : Fin 2, MonoidalClosed.curry G ≫ (MonoidalClosed.pre (endPart π v).ι).app C =
      τ ≫ MonoidalClosed.curry
        (endPart.base π v ▷ _ ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v) := fun v => by
    rw [MonoidalClosed.curry_pre_app, hv, ← MonoidalClosed.curry_natural_left, tensorHom_def',
      Category.assoc]
  have hmem : Subcomplex.range (lift (MonoidalClosed.curry G) τ) ≤ shapeFamilies p A B π M := by
    rintro d _ ⟨t, rfl⟩
    refine ⟨⟨?_, ?_⟩, range_le_fullSubcomplex (MonoidalClosed.curry G) hfull d ⟨t, rfl⟩⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp d) t :)
    · rw [Subfunctor.iInf_obj, Set.mem_iInter]
      exact fun v => (ConcreteCategory.congr_hom (NatTrans.congr_app (hends v) d) t :)
  refine ⟨Subcomplex.lift _ hmem, ?_, ?_⟩
  · rw [shapeMap, Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]
  · rw [shapeFamilies.proj, Subcomplex.lift_ι_assoc, lift_snd]

/-- Over an end the map to the interval is the inclusion of this end. -/
theorem endPart_ι_comp (π : S ⟶ interval.{u}) (v : Fin 2) :
    (endPart π v).ι ≫ π = endPart.base π v ≫ NDelta.endpoint.{u} v := by
  ext d ⟨x, y, hy⟩
  have h : (endPart.base π v).app d ⟨x, y, hy⟩ = y :=
    congrArg ((NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌).app d) hy.symm
  exact hy.symm.trans (congrArg ((NDelta.endpoint.{u} v).app d) h.symm)

/-- The end of the interval inside a simplicial set over the interval with a section. -/
theorem exists_endpoint_lift {f : interval.{u} ⟶ S} (hf : f ≫ π = 𝟙 _) (v : Fin 2) :
    ∃ k : NDelta.{u} 1 ⟶ (endPart π v : SSet.{u}), k ≫ (endPart π v).ι =
      NDelta.endpoint.{u} v ≫ f ∧ k ≫ endPart.base π v = 𝟙 _ := by
  have h : (NDelta.endpoint.{u} v ≫ f) ≫ π = NDelta.endpoint.{u} v := by
    rw [Category.assoc, hf, Category.comp_id]
  have hr : Subcomplex.range (NDelta.endpoint.{u} v ≫ f) ≤ endPart π v := by
    rintro d _ ⟨y, rfl⟩
    exact ⟨y, (congrArg (fun φ => φ.app d y) h).symm⟩
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, ?_⟩
  rw [endPart.base, ← Category.assoc, Subcomplex.lift_ι, ← Category.assoc, h]
  rfl

/-- The inert edges over the interval. -/
def inertEdges : Set (interval.{u} _⦋1⦌) :=
  {e | NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e)}

/-- **Restriction of families to bimodules** along a section of the map to the interval. -/
theorem exists_toBimodules {f : interval.{u} ⟶ S} (hf : f ≫ π = 𝟙 _)
    (hM : ∀ e ∈ inertEdges.{u}, f.app _ e ∈ M) :
    ∃ j : (shapeFamilies p A B π M : SSet.{u}) ⟶ deltaBimodules p A B,
      j ≫ deltaBimodules.proj p A B = shapeFamilies.proj p A B π M ∧
      ∀ {T : SSet.{u}} (g : T ⟶ (shapeFamilies p A B π M : SSet.{u})),
        family (g ≫ j) = f ▷ T ≫ shapeMap g := by
  let E : SSet.{u} := shapeFamilies p A B π M
  obtain ⟨j, hj, hjp⟩ := exists_family (A := A) (B := B) (f ▷ E ≫ shapeMap (𝟙 E))
    (shapeFamilies.proj p A B π M)
    (by
      rw [Category.assoc, shapeMap_comp, Category.id_comp, tensorHom_def_assoc,
        ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp])
    (fun v => by
      obtain ⟨k, hk, hkb⟩ := exists_endpoint_lift hf v
      rw [← comp_whiskerRight_assoc, ← hk, comp_whiskerRight_assoc, endPart_shapeMap,
        Category.id_comp, tensorHom_def_assoc, ← comp_whiskerRight_assoc, hkb, id_whiskerRight,
        Category.id_comp])
    fun e t he => isCoCartesianEdge_shapeMap (𝟙 E) (hM e he) t
  refine ⟨j, hjp, fun {T} g => ?_⟩
  rw [family_precomp, hj, whisker_exchange_assoc, ← shapeMap_precomp, Category.comp_id]

/-- **Bimodules as families on another shape**, through its map to the interval. -/
theorem exists_ofBimodules (hM : ∀ e ∈ M, π.app _ e ∈ inertEdges.{u}) :
    ∃ r : (deltaBimodules p A B : SSet.{u}) ⟶ shapeFamilies p A B π M,
      r ≫ shapeFamilies.proj p A B π M = deltaBimodules.proj p A B ∧
      ∀ {T : SSet.{u}} (g : T ⟶ (deltaBimodules p A B : SSet.{u})),
        shapeMap (g ≫ r) = π ▷ T ≫ family g := by
  let D : SSet.{u} := deltaBimodules p A B
  obtain ⟨r, hr, hrp⟩ := exists_shapeMap (A := A) (B := B) (M := M) (π ▷ D ≫ family (𝟙 D))
    (deltaBimodules.proj p A B)
    (by rw [Category.assoc, family_comp, Category.id_comp, tensorHom_def_assoc])
    (fun v => by
      rw [← comp_whiskerRight_assoc, endPart_ι_comp, comp_whiskerRight_assoc, endpoint_family,
        Category.id_comp, tensorHom_def_assoc])
    fun e he t => isCoCartesianEdge_family (𝟙 D) (hM e he) t
  refine ⟨r, hrp, fun {T} g => ?_⟩
  rw [shapeMap_precomp, hr, whisker_exchange_assoc, ← family_precomp, Category.comp_id]

/-- The ends of a simplicial set over the interval are disjoint. -/
theorem endPart_index_eq {v v' : Fin 2} {d : SimplexCategoryᵒᵖ} {x : S.obj d}
    (h : x ∈ (endPart π v).obj d) (h' : x ∈ (endPart π v').obj d) : v = v' := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  exact (endpoint_app_inj (hy.trans hy'.symm)).1

/-- The part of a map of two variables which is prescribed when a family is extended from a
simplicial subset `R`: the part over `R` and the two ends. -/
def shapeBoundary (π : S ⟶ interval.{u}) (R : T.Subcomplex) : (S ⊗ T).Subcomplex :=
  R.preimage (snd _ _) ⊔ ⨆ v : Fin 2, Subcomplex.range ((endPart π v).ι ▷ T)

theorem mem_shapeBoundary_iff {R : T.Subcomplex} {d : SimplexCategoryᵒᵖ} {x : (S ⊗ T).obj d} :
    x ∈ (shapeBoundary π R).obj d ↔ x.2 ∈ R.obj d ∨ ∃ v, x.1 ∈ (endPart π v).obj d := by
  simp only [shapeBoundary, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion]
  refine or_congr Iff.rfl (exists_congr fun v => ⟨?_, fun h => ⟨(⟨x.1, h⟩, x.2), rfl⟩⟩)
  rintro ⟨y, rfl⟩
  exact y.1.2

/-- **Extending a family.**  A family given on a simplicial subset `R` of `T` defines, with the two
algebras over the ends of the interval, a map `G`.  The family extends to `T` as soon as `G` extends
to a map of two variables. -/
theorem exists_extension_of_shapeMap (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _) (R : T.Subcomplex)
    (g : (R : SSet.{u}) ⟶ (shapeFamilies p A B π M : SSet.{u})) (τ : T ⟶ NDelta.{u} m)
    (hg : g ≫ shapeFamilies.proj p A B π M = R.ι ≫ τ) :
    ∃ G : (shapeBoundary π R : SSet.{u}) ⟶ C,
      G ≫ p = (shapeBoundary π R).ι ≫ (π ⊗ₘ τ) ≫ intervalBase.{u} m ∧
      (∀ (d : SimplexCategoryᵒᵖ) (x : (S ⊗ T).obj d) (hx : x.2 ∈ R.obj d),
        G.app d ⟨x, Or.inl hx⟩ = (shapeMap g).app d (x.1, ⟨x.2, hx⟩)) ∧
      (∀ (v : Fin 2) (d : SimplexCategoryᵒᵖ) (x : ((endPart π v : SSet.{u}) ⊗ T).obj d)
        (hx : (x.1.1, x.2) ∈ (shapeBoundary π R).obj d),
        G.app d ⟨(x.1.1, x.2), hx⟩ =
          ((endPart.base π v ⊗ₘ τ) ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v).app d x) ∧
      ∀ F : S ⊗ T ⟶ C, (shapeBoundary π R).ι ≫ F = G →
        F ≫ p = (π ⊗ₘ τ) ≫ intervalBase.{u} m →
        (∀ e ∈ M, ∀ t : T _⦋0⦌, t ∉ R.obj _ → IsCoCartesianEdge p (F.app _ (e, T.σ 0 t))) →
        ∃ f : T ⟶ (shapeFamilies p A B π M : SSet.{u}),
          shapeMap f = F ∧ R.ι ≫ f = g ∧ f ≫ shapeFamilies.proj p A B π M = τ := by
  have hAB : ∀ v : Fin 2, ![A, B] v ≫ p = 𝟙 _ := fun v => by
    fin_cases v
    exacts [hA, hB]
  let j : (R.preimage (snd S T) : SSet.{u}) ⟶ S ⊗ (R : SSet.{u}) :=
    lift ((R.preimage (snd _ _)).ι ≫ fst _ _) (R.fromPreimage (snd _ _))
  have hj : j ≫ S ◁ R.ι = (R.preimage (snd S T)).ι := rfl
  obtain ⟨G, hG, hGv, hGp⟩ := exists_glue_family (R.preimage (snd S T))
    (fun v : Fin 2 => (endPart π v).ι ▷ T) (j ≫ shapeMap g)
    (fun v => (endPart.base π v ⊗ₘ τ) ≫ inv (NDelta.split.{u} m) ≫ ![A, B] v) p
    ((π ⊗ₘ τ) ≫ intervalBase.{u} m)
    (by
      rw [Category.assoc, shapeMap_comp, hg, tensorHom_def', tensorHom_def',
        whiskerLeft_comp_assoc, Category.assoc, ← reassoc_of% hj])
    (fun v => by
      rw [Category.assoc, Category.assoc, hAB, Category.comp_id, intervalBase]
      rfl)
    (fun v d x hx => by
      have h := endPart_shapeMap g v
      rw [hg] at h
      exact (congrArg (fun φ : (endPart π v : SSet.{u}) ⊗ (R : SSet.{u}) ⟶ C =>
        φ.app d (x.1, ⟨x.2, hx⟩)) h).symm)
    (fun v v' d x x' _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (show (x.1.1, x.2) = (x'.1.1, x'.2) from h)
      obtain rfl := endPart_index_eq x.1.2 (h₁ ▸ x'.1.2)
      exact congrArg (Sigma.mk v) (Prod.ext (Subtype.ext h₁) h₂))
  have hGR : ∀ (d : SimplexCategoryᵒᵖ) (x : (S ⊗ T).obj d) (hx : x.2 ∈ R.obj d),
      G.app d ⟨x, Or.inl hx⟩ = (shapeMap g).app d (x.1, ⟨x.2, hx⟩) := fun d x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨x, hx⟩
  refine ⟨G, hGp, hGR, fun v d x _ => ConcreteCategory.congr_hom (NatTrans.congr_app (hGv v) d) x,
    fun F hF hFp hFe => ?_⟩
  have hFR : S ◁ R.ι ≫ F = shapeMap g := by
    ext d x
    exact (congrArg (fun φ : (shapeBoundary π R : SSet.{u}) ⟶ C =>
      φ.app d ⟨(x.1, x.2.1), Or.inl x.2.2⟩) hF).trans (hGR d (x.1, x.2.1) x.2.2)
  obtain ⟨f, hf, hfτ⟩ := exists_shapeMap (A := A) (B := B) (M := M) F τ hFp (fun v => by
    rw [← hGv, ← hF]
    rfl) fun e he t => by
    by_cases ht : t ∈ R.obj _
    · have h := isCoCartesianEdge_shapeMap g he ⟨t, ht⟩
      rw [← hFR] at h
      exact h
    · exact hFe e he t ht
  refine ⟨f, hf, hom_shapeFamilies_ext ?_ ?_, hfτ⟩
  · rw [shapeMap_precomp, hf, hFR]
  · rw [Category.assoc, hfτ, hg]

/-- The part that is prescribed when a family is extended is a union of products. -/
theorem shapeBoundary_eq_unionProd (R : T.Subcomplex) :
    shapeBoundary π R = (⨆ v : Fin 2, endPart π v).unionProd R := by
  ext d x
  refine Iff.trans mem_shapeBoundary_iff
    (Iff.trans (or_congr Iff.rfl ?_) (Subcomplex.mem_unionProd_iff _ _ x).symm)
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]

/-- Families form an inner fibration. -/
theorem innerFibration_shapeFamilies [InnerFibration p] (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _) :
    InnerFibration (shapeFamilies.proj p A B π M) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {g τ} sq => ?_⟩
  obtain ⟨G, hG, -, -, hext⟩ := exists_extension_of_shapeMap hA hB Λ[_, i] g τ sq.w
  have : innerAnodyneExtensions (shapeBoundary π Λ[_, i]).ι := by
    rw [shapeBoundary_eq_unionProd]
    exact innerAnodyneExtensions_unionProd_ι _ _ (innerAnodyneExtensions.horn_ι h0 hn)
  have := this p (mem_innerFibrations p)
  have sq' : CommSq G (shapeBoundary π Λ[_, i]).ι p ((π ⊗ₘ τ) ≫ intervalBase.{u} m) := ⟨hG⟩
  obtain ⟨f, -, hf, hfτ⟩ := hext sq'.lift sq'.fac_left sq'.fac_right fun _ _ t ht => absurd (by
    rw [SSet.horn_obj_zero]
    trivial) ht
  exact ⟨⟨⟨f, hf, hfτ⟩⟩⟩

end Checks.MoritaMapping

end
