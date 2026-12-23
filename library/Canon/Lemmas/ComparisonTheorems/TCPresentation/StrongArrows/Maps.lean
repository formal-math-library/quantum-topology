/-
Maps of simplicial sets with their values at vertices in a given part.
-/
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.FunctorColimit

/-!
# Strong maps

Let `d : A ⟶ B` be a monomorphism of simplicial sets over `N`.  The *strong maps* from `K` to `B`
are the maps that are constant over `N` and whose values at the vertices of `K` lie in `A`; a
simplex of strong maps has its values at the vertices of `K` in `A` as well.

## Main definitions and results

* `InfinityCat.strongMaps d p K`, with the evaluations `InfinityCat.strongMaps.eval` at the vertices
  and the projection `InfinityCat.strongMaps.proj` to `N`.
* `InfinityCat.strongMaps.exists_hom`: the maps to the strong maps.
* `InfinityCat.strongMaps.exists_glue`: extensions of the values at the vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B N T : SSet.{u}}

/-- The *strong maps* from `K` to `B`: the maps that are constant over `N` and whose values at the
vertices of `K` come from `A`, and so do those of the transformations between them. -/
noncomputable def strongMaps (d : A ⟶ B) (p : B ⟶ N) (K : SSet.{u}) :
    ((ihom K).obj B).Subcomplex :=
  (Subcomplex.range (MonoidalClosed.curry (snd K N))).preimage ((ihom K).map p) ⊓
    ⨅ v : K _⦋0⦌, (Subcomplex.range d).preimage (evalVertex B v)

namespace strongMaps

variable (d : A ⟶ B) (p : B ⟶ N) {K : SSet.{u}}

/-- The values of the strong maps at a vertex, in `B`, come from `A`. -/
theorem range_ι_evalVertex_le (v : K _⦋0⦌) :
    Subcomplex.range ((strongMaps d p K).ι ≫ evalVertex B v) ≤ Subcomplex.range d := by
  rintro Δ _ ⟨x, rfl⟩
  have h := x.2.2
  rw [Subfunctor.iInf_obj, Set.mem_iInter] at h
  exact h v

/-- The value of the strong maps at a vertex. -/
noncomputable def eval [Mono d] (v : K _⦋0⦌) : (strongMaps d p K : SSet.{u}) ⟶ A :=
  Subcomplex.lift _ (range_ι_evalVertex_le d p v) ≫ inv (Subcomplex.toRange d)

/-- The value at a vertex, in `B`. -/
@[reassoc]
theorem eval_comp [Mono d] (v : K _⦋0⦌) :
    eval d p v ≫ d = (strongMaps d p K).ι ≫ evalVertex B v := by
  have h : inv (Subcomplex.toRange d) ≫ d = (Subcomplex.range d).ι := by
    rw [IsIso.inv_comp_eq]
    rfl
  rw [eval, Category.assoc, h, Subcomplex.lift_ι]

/-- The projection of the strong maps to `N`, read at the vertex `v₀`. -/
noncomputable def proj (v₀ : K _⦋0⦌) : (strongMaps d p K : SSet.{u}) ⟶ N :=
  (strongMaps d p K).ι ≫ evalVertex B v₀ ≫ p

/-- The strong maps are constant over `N`. -/
theorem ι_comp_map (v₀ : K _⦋0⦌) :
    (strongMaps d p K).ι ≫ (ihom K).map p =
      proj d p v₀ ≫ MonoidalClosed.curry (snd K N) := by
  have hv : MonoidalClosed.curry (snd K N) ≫ evalVertex N v₀ = 𝟙 _ := by
    refine (comp_evalAt _ v₀).trans ?_
    rw [MonoidalClosed.uncurry_curry, lift_snd]
  have e : proj d p v₀ = (strongMaps d p K).ι ≫ (ihom K).map p ≫ evalVertex N v₀ := by
    rw [map_evalVertex]
    rfl
  rw [e]
  ext Δ ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hx.1
  change ((ihom K).map p).app Δ x = (MonoidalClosed.curry (snd K N)).app Δ
    ((evalVertex N v₀).app Δ (((ihom K).map p).app Δ x))
  rw [← hz]
  exact congrArg (fun φ => (MonoidalClosed.curry (snd K N)).app Δ (φ.app Δ z)) hv.symm

/-- The values of the strong maps at the vertices lie over their projection. -/
theorem eval_comp_comp [Mono d] (v v₀ : K _⦋0⦌) : eval d p v ≫ d ≫ p = proj d p v₀ := by
  rw [eval_comp_assoc, ← map_evalVertex, ← Category.assoc, ι_comp_map d p v₀, Category.assoc]
  refine Eq.trans (congrArg (_ ≫ ·) ((comp_evalAt _ v).trans ?_)) (Category.comp_id _)
  rw [MonoidalClosed.uncurry_curry, lift_snd]

variable {d p}

/-- The map of two variables of a map to the strong maps. -/
noncomputable abbrev family (h : T ⟶ (strongMaps d p K : SSet.{u})) : K ⊗ T ⟶ B :=
  MonoidalClosed.uncurry (h ≫ (strongMaps d p K).ι)

/-- The map of two variables of a map to the strong maps is constant over `N`. -/
theorem family_comp (h : T ⟶ (strongMaps d p K : SSet.{u})) (v₀ : K _⦋0⦌) :
    family h ≫ p = snd K T ≫ h ≫ proj d p v₀ := by
  rw [family, ← MonoidalClosed.uncurry_natural_right, Category.assoc, ι_comp_map d p v₀,
    ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd]

/-- The values at the vertices of the map of two variables of a map to the strong maps. -/
theorem const_family [Mono d] (h : T ⟶ (strongMaps d p K : SSet.{u})) (v : K _⦋0⦌) :
    lift (SSet.const v) (𝟙 T) ≫ family h = h ≫ eval d p v ≫ d := by
  rw [eval_comp]
  exact (comp_evalAt _ v).symm.trans (Category.assoc _ _ _)

/-- The map of two variables at a degenerate edge of `K`. -/
theorem family_app_σ [Mono d] (h : T ⟶ (strongMaps d p K : SSet.{u})) (v : K _⦋0⦌) (e : T _⦋1⦌) :
    (family h).app _ (K.σ 0 v, e) = d.app _ ((eval d p v).app _ (h.app _ e)) := by
  refine Eq.trans ?_ (congrArg (fun φ : T ⟶ B => φ.app _ e) (const_family h v))
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (family h).app _ (K.map f.op v, e))
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The map of two variables determines the map to the strong maps. -/
theorem hom_ext {h h' : T ⟶ (strongMaps d p K : SSet.{u})} (e : family h = family h') : h = h' := by
  rw [← cancel_mono (strongMaps d p K).ι]
  exact MonoidalClosed.uncurry_injective e

/-- The map of two variables of a composite. -/
theorem family_precomp {T' : SSet.{u}} (g : T' ⟶ T) (h : T ⟶ (strongMaps d p K : SSet.{u})) :
    family (g ≫ h) = K ◁ g ≫ family h := by
  rw [family, Category.assoc, MonoidalClosed.uncurry_natural_left]

/-- A map of two variables that is constant over `N` and has its values at the vertices of `K` in
`A` is a map to the strong maps. -/
theorem exists_hom [Mono d] (v₀ : K _⦋0⦌) (F : K ⊗ T ⟶ B) (t : T ⟶ N) (hF : F ≫ p = snd K T ≫ t)
    (a : K _⦋0⦌ → (T ⟶ A)) (ha : ∀ v, lift (SSet.const v) (𝟙 T) ≫ F = a v ≫ d) :
    ∃ h : T ⟶ (strongMaps d p K : SSet.{u}), family h = F ∧ h ≫ proj d p v₀ = t ∧
      ∀ v, h ≫ eval d p v = a v := by
  have e (v : K _⦋0⦌) : MonoidalClosed.curry F ≫ evalVertex B v = a v ≫ d := by
    refine (comp_evalAt _ v).trans ?_
    rw [MonoidalClosed.uncurry_curry, ha]
  have hr : Subcomplex.range (MonoidalClosed.curry F) ≤ strongMaps d p K := by
    refine le_inf ?_ (le_iInf fun v => ?_)
    · have h : MonoidalClosed.curry F ≫ (ihom K).map p = t ≫ MonoidalClosed.curry (snd K N) := by
        rw [← MonoidalClosed.curry_natural_right, hF, ← MonoidalClosed.curry_natural_left,
          whiskerLeft_snd]
      rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) h).symm⟩
    · rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) (e v)).symm⟩
  let h : T ⟶ (strongMaps d p K : SSet.{u}) := Subcomplex.lift _ hr
  have hh : h ≫ (strongMaps d p K).ι = MonoidalClosed.curry F := Subcomplex.lift_ι _ hr
  have hf : family h = F := (congrArg _ hh).trans (MonoidalClosed.uncurry_curry F)
  refine ⟨h, hf, ?_, fun v => ?_⟩
  · have e' := congrArg (lift (SSet.const v₀) (𝟙 T) ≫ ·) (family_comp h v₀)
    rw [hf, hF, lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp] at e'
    exact e'.symm
  · rw [← cancel_mono d, Category.assoc, ← const_family, hf, ha]

/-! ### Extensions of the values at the vertices -/

variable (K) in
/-- The union of the vertices of `K`. -/
def vertices : K.Subcomplex :=
  ⨆ v : K _⦋0⦌, Subcomplex.ofSimplex v

/-- The simplices of the union of the vertices are degenerate. -/
theorem mem_vertices_iff {Δ : SimplexCategoryᵒᵖ} (x : K.obj Δ) :
    x ∈ (vertices K).obj Δ ↔ ∃ v, (SSet.const v : K ⟶ K).app Δ x = x := by
  rw [vertices, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine exists_congr fun v => (Subcomplex.mem_ofSimplex_obj_iff _ _).trans ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨f, hf⟩
  obtain rfl : f = SimplexCategory.const _ _ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  exact hf

/-- A family of maps indexed by the vertices of `K` is a map out of the product with the union of
the vertices. -/
theorem exists_vertices_desc {Y : SSet.{u}} (b : K _⦋0⦌ → (T ⟶ Y)) :
    ∃ k : (vertices K : SSet.{u}) ⊗ T ⟶ Y, ∀ (v : K _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
      (x : (vertices K : SSet.{u}).obj Δ) (t : T.obj Δ), (SSet.const v : K ⟶ K).app Δ x.1 = x.1 →
        k.app Δ (x, t) = (b v).app Δ t := by
  let r {Δ : SimplexCategoryᵒᵖ} (x : K.obj Δ) : K _⦋0⦌ :=
    K.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x
  have hr {Δ : SimplexCategoryᵒᵖ} {x : K.obj Δ} {v : K _⦋0⦌}
      (h : (SSet.const v : K ⟶ K).app Δ x = x) : r x = v := by
    refine (congrArg r h).symm.trans ((Functor.map_comp_apply K _ _ v).symm.trans ?_)
    rw [← op_comp, SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _), op_id,
      Functor.map_id_apply]
  refine ⟨⟨fun Δ => ↾fun z => (b (r z.1.1)).app Δ z.2, fun Δ Δ' φ => ?_⟩,
    fun v Δ x t h => congrArg (fun w => (b w).app Δ t) (hr h)⟩
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨v, hv⟩ := (mem_vertices_iff _).1 z.1.2
  have h' : (SSet.const v : K ⟶ K).app Δ' (K.map φ z.1.1) = K.map φ z.1.1 :=
    (NatTrans.naturality_apply (SSet.const v : K ⟶ K) φ z.1.1).trans (congrArg _ hv)
  change (b (r (K.map φ z.1.1))).app Δ' (T.map φ z.2) = Y.map φ ((b (r z.1.1)).app Δ z.2)
  rw [hr hv, hr h', NatTrans.naturality_apply]

/-- Values at the vertices of `K` that extend those of a map `f` to the strong maps are glued with
`f`, and every extension of the result to `K ⊗ T` is a map to the strong maps that extends `f`. -/
theorem exists_glue [Mono d] (v₀ : K _⦋0⦌) {T' : T.Subcomplex}
    (f : (T' : SSet.{u}) ⟶ (strongMaps d p K : SSet.{u})) {s : T ⟶ N}
    (hf : f ≫ proj d p v₀ = T'.ι ≫ s) (a : K _⦋0⦌ → (T ⟶ A))
    (ha : ∀ v, T'.ι ≫ a v = f ≫ eval d p v) (has : ∀ v, a v ≫ d ≫ p = s) :
    ∃ g : ((vertices K).unionProd T' : SSet.{u}) ⟶ B,
      g ≫ p = ((vertices K).unionProd T').ι ≫ snd K T ≫ s ∧
      Subcomplex.unionProd.ι₁ (vertices K) T' ≫ g = family f ∧
      (∀ (v : K _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (x : ((vertices K).unionProd T' : SSet.{u}).obj Δ),
        (SSet.const v : K ⟶ K).app Δ x.1.1 = x.1.1 → g.app Δ x = (a v ≫ d).app Δ x.1.2) ∧
      ∀ G : K ⊗ T ⟶ B, ((vertices K).unionProd T').ι ≫ G = g → G ≫ p = snd K T ≫ s →
        ∃ F : T ⟶ (strongMaps d p K : SSet.{u}), T'.ι ≫ F = f ∧ F ≫ proj d p v₀ = s ∧
          (∀ v, F ≫ eval d p v = a v) ∧ family F = G := by
  obtain ⟨k, hk⟩ := exists_vertices_desc fun v => a v ≫ d
  have hfv (v : K _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) (x : K.obj Δ) (t : (T' : SSet.{u}).obj Δ)
      (h : (SSet.const v : K ⟶ K).app Δ x = x) :
      (family f).app Δ (x, t) = (a v ≫ d).app Δ t.1 := by
    have e := congrArg (fun φ : (T' : SSet.{u}) ⟶ B => φ.app Δ t)
      ((const_family f v).trans (Category.assoc _ _ _).symm)
    rw [← ha] at e
    refine Eq.trans (congrArg (fun y => (family f).app Δ (y, t)) h.symm) ?_
    exact e
  have hw : (vertices K).ι ▷ (T' : SSet.{u}) ≫ family f = (vertices K : SSet.{u}) ◁ T'.ι ≫ k := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨v, hv⟩ := (mem_vertices_iff _).1 z.1.2
    exact (hfv v Δ _ _ hv).trans (hk v Δ z.1 z.2.1 hv).symm
  let g := (Subcomplex.unionProd.isPushout (vertices K) T').desc (family f) k hw
  have hg₁ : Subcomplex.unionProd.ι₁ (vertices K) T' ≫ g = family f := IsPushout.inl_desc _ _ _ _
  have hg₂ : Subcomplex.unionProd.ι₂ (vertices K) T' ≫ g = k := IsPushout.inr_desc _ _ _ _
  have hgv (v : K _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
      (x : ((vertices K).unionProd T' : SSet.{u}).obj Δ)
      (h : (SSet.const v : K ⟶ K).app Δ x.1.1 = x.1.1) : g.app Δ x = (a v ≫ d).app Δ x.1.2 :=
    (congrArg (fun φ : (vertices K : SSet.{u}) ⊗ T ⟶ B => φ.app Δ
      (⟨x.1.1, (mem_vertices_iff _).2 ⟨v, h⟩⟩, x.1.2)) hg₂).trans (hk v Δ _ _ h)
  refine ⟨g, ?_, hg₁, hgv, fun G hG hGp => ?_⟩
  · refine (Subcomplex.unionProd.isPushout (vertices K) T').hom_ext ?_ ?_
    · rw [reassoc_of% hg₁, family_comp f v₀, hf, Subcomplex.unionProd.ι₁_ι_assoc,
        whiskerLeft_snd_assoc]
    · rw [reassoc_of% hg₂, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_snd_assoc]
      refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
      obtain ⟨v, hv⟩ := (mem_vertices_iff _).1 z.1.2
      refine (congrArg (p.app Δ) (hk v Δ z.1 z.2 hv)).trans ?_
      exact congrArg (fun φ : T ⟶ N => φ.app Δ z.2) ((Category.assoc _ _ _).trans (has v))
  · obtain ⟨F, hF, hFs, hFa⟩ := exists_hom v₀ G s hGp a fun v => by
      refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun t => ?_
      have hv : (SSet.const v : K ⟶ K).app Δ ((SSet.const v : T ⟶ K).app Δ t) =
          (SSet.const v : T ⟶ K).app Δ t := rfl
      have hx : ((SSet.const v : T ⟶ K).app Δ t, t) ∈ ((vertices K).unionProd T').obj Δ :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((mem_vertices_iff _).2 ⟨v, hv⟩))
      exact (congrArg (fun φ => φ.app Δ ⟨_, hx⟩) hG).trans (hgv v Δ ⟨_, hx⟩ hv)
    refine ⟨F, hom_ext ?_, hFs, hFa, hF⟩
    rw [family_precomp, hF, ← hg₁, ← hG, Subcomplex.unionProd.ι₁_ι_assoc]

end strongMaps

end InfinityCat
