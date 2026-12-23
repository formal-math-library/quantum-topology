/-
CoCartesian fibrations of strong maps.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Maps
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.RelativeFamilies

/-!
# Strong maps form a coCartesian fibration

Let `d : A ⟶ B` be a monomorphism between coCartesian fibrations over the nerve of a category that
keeps coCartesian edges.  Then the strong maps from `K` to `B` form a coCartesian fibration over the
same base, and an edge of strong maps is coCartesian if and only if it is so at every vertex of `K`.

## Main results

* `InfinityCat.strongMaps.isCoCartesianFibration_proj`
* `InfinityCat.strongMaps.isCoCartesianEdge_proj_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.strongMaps

variable {A B N K : SSet.{u}} {d : A ⟶ B} [Mono d] {p : B ⟶ N}

/-- The projection of the strong maps is an inner fibration. -/
theorem innerFibration_proj (hA : InnerFibration (d ≫ p)) (hB : InnerFibration p) (v₀ : K _⦋0⦌) :
    InnerFibration (proj d p v₀) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  constructor
  intro f s w
  have hi := horn_ι_mem_innerHornInclusions h0 hn
  have hΛ : innerAnodyneExtensions (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι :=
    fun _ _ _ hf => hf _ hi
  have := hΛ _ hA.mem
  have sq (v : K _⦋0⦌) : CommSq (f ≫ eval d p v) (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι (d ≫ p)
      s := ⟨by rw [Category.assoc, eval_comp_comp d p v v₀, w.w]⟩
  obtain ⟨g, hgp, -, -, H⟩ := exists_glue v₀ f w.w (fun v => (sq v).lift)
    (fun v => (sq v).fac_left) fun v => (sq v).fac_right
  have := innerAnodyneExtensions_unionProd_ι (vertices K) _ hΛ _ hB.mem
  have sq' : CommSq g ((vertices K).unionProd (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)).ι p
      (snd K Δ[_] ≫ s) := ⟨hgp⟩
  obtain ⟨F, hF, hFs, -⟩ := H sq'.lift sq'.fac_left sq'.fac_right
  exact ⟨⟨F, hF, hFs⟩⟩

section

variable [Quasicategory N] (hA : IsCoCartesianFibration (d ≫ p)) (hB : IsCoCartesianFibration p)
  (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌)

include hB hd in
/-- An edge of strong maps is coCartesian if it is so at every vertex. -/
theorem isCoCartesianEdge_proj {e : (strongMaps d p K : SSet.{u}) _⦋1⦌}
    (he : ∀ v, IsCoCartesianEdge (d ≫ p) ((eval d p v).app _ e)) :
    IsCoCartesianEdge (proj d p v₀) e := by
  intro n f s hf hfe
  choose a ha has using fun v => he v n (f ≫ eval d p v) s
    (by rw [Category.assoc, eval_comp_comp d p v v₀, hf]) (congrArg ((eval d p v).app _) hfe)
  obtain ⟨g, hgp, hg, -, H⟩ := exists_glue v₀ f hf a ha has
  obtain ⟨G, hG, hGp⟩ := hB.exists_relative_family_horn_filler (vertices K) g _ hgp fun v => by
    have h := (congrArg (fun φ : K ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ B =>
      φ.app _ (K.σ 0 v, hornInitialEdge n)) hg).trans ((family_app_σ f v (hornInitialEdge n)).trans
        (congrArg (fun w => d.app _ ((eval d p v).app _ w)) hfe))
    exact (congrArg (IsCoCartesianEdge p) h).mpr (hd _ (he v))
  obtain ⟨F, hF, hFs, -⟩ := H G hG hGp
  exact ⟨F, hF, hFs⟩

omit [Quasicategory N] in
include hA hB hd in
/-- An edge of the base lifts to an edge of strong maps which is coCartesian at every vertex. -/
theorem exists_proj_lift (x : (strongMaps d p K : SSet.{u}) _⦋0⦌) (f : N _⦋1⦌)
    (hf : N.δ 1 f = (proj d p v₀).app _ x) :
    ∃ e : (strongMaps d p K : SSet.{u}) _⦋1⦌, (strongMaps d p K : SSet.{u}).δ 1 e = x ∧
      (proj d p v₀).app _ e = f ∧ ∀ v, IsCoCartesianEdge (d ≫ p) ((eval d p v).app _ e) := by
  choose e he₁ hef he using fun v => hA.2 ((eval d p v).app _ x) f
    (hf.trans (congrArg (fun φ => φ.app _ x) (eval_comp_comp d p v v₀)).symm)
  let a (v : K _⦋0⦌) : Δ[1] ⟶ A := SSet.yonedaEquiv.symm (e v)
  obtain ⟨k, hk⟩ := exists_vertices_desc fun v => a v ≫ d
  have hav (v : K _⦋0⦌) : (a v ≫ d) ≫ p = SSet.yonedaEquiv.symm f := by
    rw [Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hef]
  let b : K ⟶ B := lift (𝟙 K) (SSet.const x) ≫ family (𝟙 _)
  have hkv (w : (vertices K : SSet.{u}) _⦋0⦌) : lift (SSet.const w) (𝟙 Δ[1]) ≫ k = a w.1 ≫ d :=
    SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun t => hk w.1 Δ _ t rfl
  have hbv (v : K _⦋0⦌) : (SSet.const v : K ⟶ K) ≫ b =
      SSet.const (d.app _ ((eval d p v).app _ x)) := by
    have h : (SSet.const x : K ⟶ _) ≫ lift (SSet.const v) (𝟙 _) ≫
        family (𝟙 (strongMaps d p K : SSet.{u})) = SSet.const (d.app _ ((eval d p v).app _ x)) := by
      rw [const_family, Category.id_comp, ← Category.assoc, const_comp, const_comp]
    rw [← h, comp_lift_assoc, comp_lift_assoc, comp_const, comp_const, Category.comp_id,
      Category.comp_id]
  obtain ⟨G, hGp, hG, hG₀, -⟩ := hB.exists_coCartesian_homotopy_of_mono (vertices K).ι b
    (snd K Δ[1] ≫ SSet.yonedaEquiv.symm f) k (by
      rw [ι₀_snd_yonedaEquiv_symm, hf, Category.assoc, family_comp _ v₀, lift_snd_assoc,
        Category.id_comp, const_comp])
    (SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      obtain ⟨v, hv⟩ := (mem_vertices_iff _).1 z.1.2
      refine (congrArg (p.app Δ) (hk v Δ z.1 z.2 hv)).trans ?_
      exact congrArg (fun φ : Δ[1] ⟶ N => φ.app Δ z.2) (hav v))
    (SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      obtain ⟨v, hv⟩ := (mem_vertices_iff _).1 z.2
      refine (hk v Δ z _ hv).trans ?_
      have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (vertices K : SSet.{u}) ⟶ Δ[1]) ≫
          a v ≫ d = SSet.const (d.app _ ((eval d p v).app _ x)) := by
        rw [← Category.assoc, const_comp, const_comp, yonedaEquiv_symm_app_zero, he₁]
      refine (congrArg (fun φ : (vertices K : SSet.{u}) ⟶ B => φ.app Δ z) h).trans ?_
      refine (congrArg (fun φ : K ⟶ B => φ.app Δ z.1) (hbv v)).symm.trans ?_
      exact congrArg (b.app Δ) hv)
    fun w => by
      rw [hkv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hd _ (he w.1)
  obtain ⟨F, hF, hFf, hFa⟩ := exists_hom v₀ G _ hGp a fun v => by
    rw [← hkv ⟨v, (mem_vertices_iff _).2 ⟨v, const_app_vertex v v⟩⟩, ← hG, lift_whiskerRight_assoc]
    rfl
  refine ⟨SSet.yonedaEquiv F, ?_, ?_, fun v => ?_⟩
  · have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ F = SSet.const x := by
      refine hom_ext ?_
      rw [family_precomp, hF]
      have h₀ : K ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ G = fst K Δ[0] ≫ ι₀ ≫ G := rfl
      rw [h₀, hG₀]
      rfl
    rw [const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    rw [← h', ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
  · rw [← SSet.yonedaEquiv_comp, hFf, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hFa, Equiv.apply_symm_apply]
    exact he v

include hA hB hd in
/-- **The strong maps form a coCartesian fibration.** -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj d p v₀) :=
  ⟨innerFibration_proj hA.1 hB.1 v₀, fun x f hf =>
    let ⟨e, he₁, he₂, he₃⟩ := exists_proj_lift hA hB hd v₀ x f hf
    ⟨e, he₁, he₂, isCoCartesianEdge_proj hB hd v₀ he₃⟩⟩

end

/-- An edge of strong maps is coCartesian if and only if it is so at every vertex. -/
theorem isCoCartesianEdge_proj_iff {D : Type u} [Category.{0} D] {p : B ⟶ nerve D}
    (hA : IsCoCartesianFibration (d ≫ p)) (hB : IsCoCartesianFibration p)
    (hd : ∀ e, IsCoCartesianEdge (d ≫ p) e → IsCoCartesianEdge p (d.app _ e)) (v₀ : K _⦋0⦌)
    (e : (strongMaps d p K : SSet.{u}) _⦋1⦌) : IsCoCartesianEdge (proj d p v₀) e ↔
      ∀ v, IsCoCartesianEdge (d ≫ p) ((eval d p v).app _ e) := by
  refine ⟨fun he v => ?_, isCoCartesianEdge_proj hB hd v₀⟩
  obtain ⟨w, hw₁, hw₂, hw⟩ := exists_proj_lift hA hB hd v₀ _ ((proj d p v₀).app _ e)
    (δ_naturality_apply (proj d p v₀) 1 e).symm
  exact isCoCartesianEdge_app_of_same_source (isCoCartesianFibration_proj hA hB hd v₀) hA.1 he
    (isCoCartesianEdge_proj hB hd v₀ hw) hw₁.symm hw₂ (hw v)

end InfinityCat.strongMaps
