import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.ConeTotals
import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.LeftExtension
import Canon.Lemmas.InfinityCat.CompactObjects.PathModel
import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.Filtered.CompactCriterion
import Canon.Lemmas.InfinityCat.Filtered.FunctorCommaColimit

/-!
# Arrows from a compact value into a filtered colimit

Let `j : C ⟶ P` be a map and `k` a colimit cocone in `P` on a small filtered `K`.  The arrows from
`j` into a diagram, over an object `c` of `C`, form the left fibration of the arrows out of `j c`.
So when `j c` is compact, those into the values of the cocone on `K` are weakly equivalent to
those into the whole cone, as asked of pointwise left extensions to preserve the colimit.

See more: Lurie, *Higher topos theory*, proof of Lemma 5.3.5.8.

## Main results

* `SSet.arrowsInto.exists_iso_comma`: over an object the arrows are the comma object.
* `InfinityCat.isWeakEquivalence_vertexFibreMap_of_isCardinalCompact`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Cardinal

noncomputable section

namespace SSet.arrowsInto

variable {C P T T' : SSet.{u}} (j : C ⟶ P) (t : T ⟶ P)

/-- The indices of the targets of the arrows over an object. -/
abbrev fibreTgt (c : (Δ[0] : SSet.{u}) ⟶ C) :
    (vertexFibre (src j t) c : SSet.{u}) ⟶ T :=
  (vertexFibre (src j t) c).ι ≫ tgt j t

/-- The sources of the arrows over an object are that object. -/
theorem vertexFibre_ι_src (c₀ : C _⦋0⦌) :
    (vertexFibre (src j t) (const c₀)).ι ≫ src j t =
      (const c₀ : (vertexFibre (src j t) (const c₀) : SSet.{u}) ⟶ C) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, _, hy⟩ ↦ hy.symm

/-- A map to the arrows with source constant at an object goes to those over the object. -/
theorem exists_lift_vertexFibre {W : SSet.{u}} {c₀ : C _⦋0⦌}
    (a : W ⟶ (arrowsInto j t : SSet.{u})) (ha : a ≫ src j t = const c₀) :
    ∃ b : W ⟶ (vertexFibre (src j t) (const c₀) : SSet.{u}),
      b ≫ (vertexFibre (src j t) (const c₀)).ι = a :=
  ⟨Subcomplex.lift a (by
    rintro m - ⟨x, rfl⟩
    exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0),
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha m) x).symm⟩), Subcomplex.lift_ι _ _⟩

/-- Over an object the arrows into a pulled back diagram are the base change. -/
theorem isPullback_vertexFibreMap (f : T' ⟶ T) (c₀ : C _⦋0⦌) :
    IsPullback (vertexFibreMap (reindex (j := j) (t := t) f rfl) (reindex_src _ _) (const c₀))
      (fibreTgt j (f ≫ t) (const c₀)) (fibreTgt j t (const c₀)) f := by
  refine IsPullback.mk' rfl (fun W φ φ' h₁ h₂ ↦ ?_) fun W a b h ↦ ?_
  · rw [← cancel_mono (vertexFibre _ _).ι]
    refine arrowsInto.hom_ext ?_ (by simpa only [Category.assoc] using h₂) ?_
    · simp only [Category.assoc, vertexFibre_ι_src, comp_const]
    · have := congrArg (fun g ↦ (g ≫ (vertexFibre (src j t) (const c₀)).ι) ▷ Δ[1] ≫ cyl j t) h₁
      exact this
  · let a' := a ≫ (vertexFibre (src j t) (const c₀)).ι
    have ha : a' ≫ src j t = const c₀ := by
      rw [Category.assoc, vertexFibre_ι_src, comp_const]
    have hb : a' ≫ tgt j t = b ≫ f := (Category.assoc _ _ _).trans h
    obtain ⟨l, hl⟩ := exists_lift_vertexFibre j (f ≫ t)
      (ofCyl (const c₀) b (a' ▷ Δ[1] ≫ cyl j t)
        (by rw [ι₀_comp_assoc, ι₀_cyl, reassoc_of% ha])
        (by rw [ι₁_comp_assoc, ι₁_cyl, reassoc_of% hb])) (ofCyl_src _ _ _ _ _)
    refine ⟨l, ?_, by rw [← Category.assoc, hl, ofCyl_tgt]⟩
    rw [← cancel_mono (vertexFibre _ _).ι]
    show l ≫ (vertexFibre _ _).ι ≫ reindex f rfl = a'
    rw [reassoc_of% hl]
    refine arrowsInto.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, reindex_src, ofCyl_src, ha]
    · rw [Category.assoc, reindex_tgt, ← Category.assoc, ofCyl_tgt, hb]
    · rw [comp_whiskerRight_assoc, reindex_cyl, ofCyl_cyl]

/-- Over an object the arrows are the comma object under its value. -/
theorem exists_iso_comma (c₀ : C _⦋0⦌) :
    ∃ e : comma (const (j.app _ c₀) : (Δ[0] : SSet.{u}) ⟶ P) t ≅
        (vertexFibre (src j t) (const c₀) : SSet.{u}),
      e.hom ≫ fibreTgt j t (const c₀) = comma.toProd _ _ ≫ snd _ _ := by
  let p : (Δ[0] : SSet.{u}) ⟶ P := const (j.app _ c₀)
  let V : SSet.{u} := vertexFibre (src j t) (const c₀)
  let s : comma p t ⟶ T := comma.toProd p t ≫ snd _ _
  have h₀ : ι₀ ≫ commaCylinder (𝟙 (comma p t)) = (const c₀ : comma p t ⟶ C) ≫ j := by
    rw [ι₀_commaCylinder, const_comp]
    simp [p]
  have h₁ : ι₁ ≫ commaCylinder (𝟙 (comma p t)) = s ≫ t := by
    rw [ι₁_commaCylinder, Category.id_comp, Category.assoc]
  obtain ⟨φ, hφ⟩ := exists_lift_vertexFibre j t (ofCyl (const c₀) s _ h₀ h₁) (ofCyl_src _ _ _ _ _)
  obtain ⟨ψ, hψ, hψp⟩ := exists_commaCylinder_eq (p := p) (q := t)
    (lift (stdSimplex.isTerminalObj₀.from V) (fibreTgt j t (const c₀)))
    ((vertexFibre (src j t) (const c₀)).ι ▷ Δ[1] ≫ cyl j t)
    (by rw [ι₀_comp_assoc, ι₀_cyl, reassoc_of% vertexFibre_ι_src, const_comp]; simp [p, V])
    (by rw [ι₁_comp_assoc, ι₁_cyl, lift_snd_assoc, Category.assoc])
  have hφt : φ ≫ fibreTgt j t (const c₀) = s := by rw [← Category.assoc, hφ, ofCyl_tgt]
  have hψt : ψ ≫ s = fibreTgt j t (const c₀) := by rw [reassoc_of% hψp, lift_snd]
  refine ⟨⟨φ, ψ, comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_), ?_⟩, hφt⟩
  · rw [commaCylinder_comp, hψ, ← comp_whiskerRight_assoc, hφ, ofCyl_cyl]
  · simp only [Category.assoc, Category.id_comp]
    rw [hψt, hφt]
  · rw [← cancel_mono (vertexFibre _ _).ι, Category.assoc, hφ, Category.id_comp]
    refine arrowsInto.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, ofCyl_src, vertexFibre_ι_src, comp_const]
    · rw [Category.assoc, ofCyl_tgt, hψt]
    · rw [comp_whiskerRight_assoc, ofCyl_cyl, ← commaCylinder_comp, Category.comp_id, hψ]

end SSet.arrowsInto

namespace InfinityCat

open SSet arrowsInto

variable {C P K : SSet.{u}} [SSet.Quasicategory P]

/-- The arrows from a compact value of `j` into a small filtered colimit diagram are weakly
equivalent to those into the cone. -/
theorem isWeakEquivalence_vertexFibreMap_of_isCardinalCompact (j : C ⟶ P)
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K)
    {k : K ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} (hk : IsColimitCocone k x) (c : (Δ[0] : SSet.{u}) ⟶ C)
    (hc : SSet.IsCardinalCompact.{w} ℵ₀ ((c ≫ j).app _ (stdSimplex.obj₀Equiv.symm 0))) :
    Canon.IsWeakEquivalence (vertexFibreMap
      (reindex (j := j) (t := cone.desc k x hk.choose) (cone.base K) rfl) (reindex_src _ _) c) := by
  obtain ⟨c₀, rfl⟩ : ∃ c₀, c = SSet.const c₀ :=
    ⟨SSet.yonedaEquiv c, (SSet.yonedaEquiv.symm_apply_apply c).symm.trans
      (altSliceOver.yonedaEquiv_symm_eq_const _)⟩
  let a : P _⦋0⦌ := j.app _ c₀
  have ha : SSet.IsCardinalCompact.{w} ℵ₀ a := by
    rwa [SSet.const_comp, SSet.const_app_vertex] at hc
  let t := cone.desc k x hk.choose
  let p : comma (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) t ⟶ cone K := comma.toProd _ _ ≫ snd _ _
  have hp : leftFibrations p := leftFibrations_comma_const_snd a t
  -- compactness, on the cylinder
  obtain ⟨d, hd, hdx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ k) k x rfl hk.choose
  have hleg := (isWeakEquivalence_legArrows_iff a k d hd).1
    (ha K hKs _ d hK (IsColimitCocone.sset (by rw [hd, hdx]; exact hk)))
  let f : K ⟶ (Δ[0] : SSet.{u}) ⊗ K := lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  have : IsIso f := ⟨snd _ _, lift_snd _ _,
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [f])⟩
  have hcyl := isWeakEquivalence_pullback_fst_comma_of_iso f a _ hleg
  rw [show f ▷ Δ[1] ≫ snd Δ[0] K ▷ Δ[1] ≫ k = k by
    rw [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]] at hcyl
  obtain ⟨r, hr⟩ := exists_isPullback_comma_snd a t (cone.body K) (cone.body_desc k x hk.choose)
  have hbody : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p (cone.body K)) ι₀) := by
    let z' := comma.toProd (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P) k ≫ snd _ _
    let ψ : pullback (pullback.snd p (cone.body K)) (ι₀ : K ⟶ _) ⟶ pullback z' ι₀ :=
      pullback.map _ _ _ _ hr.isoPullback.inv (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hr.isoPullback_inv_snd.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have : IsIso ψ := pullback.map_isIso _ _ _ _ _ _ _ _ _
    rw [show pullback.fst (pullback.snd p (cone.body K)) ι₀ =
      ψ ≫ pullback.fst z' ι₀ ≫ hr.isoPullback.hom by
        rw [pullback.lift_fst_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (hcyl.comp (HigherCat.isWeakEquivalence_of_isIso _))
  have hKc : HigherCat.IsWeakEquivalence (toUnit K) := by
    have h := CobordismProgram.isWeakEquivalence_of_sSet
      (isContractible_of_finite_nullhomotopic (hK.exists_homotopy_const le_rfl))
    rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
    exact h.comp Eventual.isWeakEquivalence_toUnit_point
  obtain ⟨k₀⟩ := hK.nonempty_vertex le_rfl
  have hbase := cone.isWeakEquivalence_base hp hKc k₀ hbody
  obtain ⟨e, he⟩ := exists_iso_comma j t c₀
  have sq : IsPullback (pullback.fst p (cone.base K) ≫ e.hom) (pullback.snd p (cone.base K))
      (fibreTgt j t (SSet.const c₀)) (cone.base K) :=
    (IsPullback.of_hasPullback p (cone.base K)).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [he, p, a]) (by simp)
  let i := (isPullback_vertexFibreMap j t (cone.base K) c₀).isoIsPullback _ _ sq
  rw [HigherCat.Bridge.isWeakEquivalence_iff,
    show vertexFibreMap (reindex (j := j) (t := t) (cone.base K) rfl) (reindex_src _ _)
        (SSet.const c₀) = i.hom ≫ pullback.fst p (cone.base K) ≫ e.hom from
      ((isPullback_vertexFibreMap j t (cone.base K) c₀).isoIsPullback_hom_fst _ _ sq).symm]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hbase.comp (HigherCat.isWeakEquivalence_of_isIso _))

end InfinityCat
