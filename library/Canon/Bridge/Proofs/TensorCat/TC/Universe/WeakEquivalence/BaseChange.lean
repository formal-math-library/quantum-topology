import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Fibration.PreTrivial

/-!
# Base change of weak equivalences

Weak equivalences of Kan complexes are stable under base change along Kan fibrations: after a
factorisation as an anodyne extension followed by a trivial fibration, the anodyne extension is a
strong deformation retract, and the deformation lifts. It follows that fibre products of Kan
fibrations between Kan complexes are invariant under weak equivalences.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace Canon

variable {B E N P X Y Z : SSet.{u}}

/-- An anodyne extension between Kan complexes is the inclusion of a strong deformation retract:
there are a retraction and a homotopy from the identity to it which is constant on the source. -/
theorem exists_deformation_retraction_of_anodyne [SSet.KanComplex Y] [SSet.KanComplex N]
    {j : Y ⟶ N} (hj : SSet.anodyneExtensions j) :
    ∃ (r : N ⟶ Y) (H : N ⊗ Δ[1] ⟶ N), j ≫ r = 𝟙 Y ∧ SSet.ι₀ ≫ H = 𝟙 N ∧
      SSet.ι₁ ≫ H = r ≫ j ∧ j ▷ Δ[1] ≫ H = fst _ _ ≫ j := by
  have : HasLiftingProperty j (terminal.from Y) :=
    hj _ ((HomotopicalAlgebra.fibration_iff _).1 (inferInstanceAs (Fibration _)))
  have sq : CommSq (𝟙 Y) j (terminal.from Y) (terminal.from N) := ⟨terminal.hom_ext _ _⟩
  let r : N ⟶ Y := sq.lift
  have hr : j ≫ r = 𝟙 Y := sq.fac_left
  let e : (Δ[0] : SSet.{u}) ⟶ (ihom Y).obj N := homVertexEquiv j
  obtain ⟨φ, hφ⟩ := BoundaryColimit.exists_desc_one
    ![homVertexEquiv (r ≫ j), homVertexEquiv (𝟙 N)]
  have := rlp_monomorphisms_pre_app hj (Z := N) inferInstance
    (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι (inferInstanceAs (Mono _))
  have sq' : CommSq φ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι ((MonoidalClosed.pre j).app N)
      (SSet.stdSimplex.σ (0 : Fin 1) ≫ e) := by
    refine ⟨SSet.boundary.hom_ext fun i ↦ ?_⟩
    rw [← Category.assoc, hφ, SSet.boundary.ι_ι_assoc,
      ← Category.assoc, show SSet.stdSimplex.δ i ≫ SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 _ from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    fin_cases i
    · exact (homVertexEquiv_precomp _ _).trans (congrArg _ (by rw [← Category.assoc, hr,
        Category.id_comp]))
    · exact (homVertexEquiv_precomp _ _).trans (congrArg _ (Category.comp_id j))
  have h₁ : SSet.stdSimplex.δ (1 : Fin 2) ≫ sq'.lift = homVertexEquiv (𝟙 N) := by
    rw [← SSet.boundary.ι_ι_assoc, sq'.fac_left, hφ]; rfl
  have h₀ : SSet.stdSimplex.δ (0 : Fin 2) ≫ sq'.lift = homVertexEquiv (r ≫ j) := by
    rw [← SSet.boundary.ι_ι_assoc, sq'.fac_left, hφ]; rfl
  refine ⟨r, uncurry sq'.lift, hr, homVertexEquiv.injective ?_, homVertexEquiv.injective ?_,
    curry_injective ?_⟩
  · rw [← δ_one_curry, curry_uncurry, h₁]
  · rw [← δ_zero_curry, curry_uncurry, h₀]
  · rw [← uncurry_pre_app, curry_uncurry, sq'.fac_right]
    change _ ≫ curry _ = _
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- The second projection of a fibre product is a Kan fibration when the first map is one. -/
theorem fibration_pullback_snd (f : X ⟶ Z) [Fibration f] (g : Y ⟶ Z) :
    Fibration (pullback.snd f g) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.pullback_snd _ _ ((SSet.modelCategoryQuillen.fibration_iff
        f).1 inferInstance))

/-- The first projection of a fibre product is a Kan fibration when the second map is one. -/
theorem fibration_pullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g] :
    Fibration (pullback.fst f g) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.pullback_fst _ _ ((SSet.modelCategoryQuillen.fibration_iff
        g).1 inferInstance))

attribute [local instance] fibration_pullback_snd fibration_pullback_fst

namespace IsWeakEquivalence

/-- The pushout of a monomorphism which is a weak equivalence is a weak equivalence. -/
theorem of_isPushout {A B C : SSet.{u}} {f : A ⟶ C} {i : A ⟶ B} {g : C ⟶ P} {h : B ⟶ P}
    (sq : IsPushout f i g h) [Mono i] (hi : IsWeakEquivalence i) : IsWeakEquivalence g := by
  intro W hW
  refine mapπ₀_bijective_of_rlp _ fun K L j hj ↦ ⟨fun {u v} w ↦ ?_⟩
  have := rlp_monomorphisms_pre_app_of_isWeakEquivalence i hi hW j hj
  have sq' : CommSq (u ≫ (MonoidalClosed.pre h).app W) j ((MonoidalClosed.pre i).app W)
      (v ≫ (MonoidalClosed.pre f).app W) := by
    refine ⟨?_⟩
    rw [← w.w_assoc, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← sq.w,
      MonoidalClosed.pre_map]
    rfl
  have hp := sq.map (tensorRight L)
  let l : P ⊗ L ⟶ W := hp.desc (uncurry v) (uncurry sq'.lift) (by
    change f ▷ L ≫ _ = i ▷ L ≫ _
    rw [← uncurry_pre_app, ← uncurry_pre_app, sq'.fac_right])
  have hl : g ▷ L ≫ l = uncurry v := hp.inl_desc _ _ _
  have hl' : h ▷ L ≫ l = uncurry sq'.lift := hp.inr_desc _ _ _
  refine CommSq.HasLift.mk' ⟨curry l, uncurry_injective ?_, uncurry_injective ?_⟩
  · refine (sq.map (tensorRight K)).hom_ext ?_ ?_
    · change g ▷ K ≫ _ = g ▷ K ≫ _
      rw [← uncurry_pre_app, ← uncurry_pre_app, Category.assoc, w.w]
      refine congrArg _ (congrArg _ (uncurry_injective ?_))
      rw [uncurry_pre_app, uncurry_curry, hl]
    · change h ▷ K ≫ _ = h ▷ K ≫ _
      rw [← uncurry_pre_app, ← uncurry_pre_app, ← sq'.fac_left, Category.assoc]
      refine congrArg _ (congrArg _ (uncurry_injective ?_))
      rw [uncurry_pre_app, uncurry_curry, hl']
  · rw [uncurry_pre_app, uncurry_curry, hl]

/-- The base change of an anodyne extension between Kan complexes along a Kan fibration is a weak
equivalence. -/
theorem of_isPullback_anodyne [SSet.KanComplex Y] [SSet.KanComplex N] {j : Y ⟶ N}
    (hj : SSet.anodyneExtensions j) {p : E ⟶ N} [Fibration p] {a : X ⟶ E} {c : X ⟶ Y}
    (sq : IsPullback a c p j) : IsWeakEquivalence a := by
  obtain ⟨r, H, hr, H₀, H₁, Hj⟩ := exists_deformation_retraction_of_anodyne hj
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom ((ihom E).map p) (homVertexEquiv (𝟙 E)) 1
    (curry (p ▷ _ ≫ H)) (by
      rw [δ_one_curry, SSet.ι₀_comp_assoc, H₀, Category.comp_id, homVertexEquiv_postcomp,
        Category.id_comp])
  let G := uncurry y
  have G₀ : SSet.ι₀ ≫ G = 𝟙 E :=
    homVertexEquiv.injective (by rw [← δ_one_curry, curry_uncurry, hy])
  have Gp : G ≫ p = p ▷ _ ≫ H := by rw [← uncurry_natural_right, hy', uncurry_curry]
  let ρ : E ⟶ X := sq.lift (SSet.ι₁ ≫ G) (p ≫ r)
    (by rw [Category.assoc, Gp, SSet.ι₁_comp_assoc, H₁, Category.assoc])
  let K : X ⊗ Δ[1] ⟶ X := sq.lift (a ▷ _ ≫ G) (fst _ _ ≫ c) (by
    rw [Category.assoc, Gp, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, Hj,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc])
  have K₀ : SSet.ι₀ ≫ K = 𝟙 X := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, SSet.ι₀_comp_assoc, G₀, Category.comp_id,
      Category.id_comp])
    (by rw [Category.assoc, sq.lift_snd, ← Category.assoc, SSet.ι₀_fst])
  have K₁ : SSet.ι₁ ≫ K = a ≫ ρ := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, SSet.ι₁_comp_assoc, Category.assoc, sq.lift_fst])
    (by rw [Category.assoc, sq.lift_snd, ← Category.assoc, SSet.ι₁_fst, Category.id_comp,
      Category.assoc, sq.lift_snd, sq.w_assoc, hr, Category.comp_id])
  refine .of_isHomotopic (g := ρ) (IsHomotopic.of_homotopy K K₀ K₁).symm ?_
  exact (IsHomotopic.of_homotopy G G₀ (sq.lift_fst _ _ _).symm).symm

/-- Weak equivalences of Kan complexes are stable under base change along Kan fibrations. -/
theorem of_isPullback [SSet.KanComplex Y] [SSet.KanComplex B] {g : Y ⟶ B}
    (hg : IsWeakEquivalence g) {p : E ⟶ B} [Fibration p] {a : X ⟶ E} {c : X ⟶ Y}
    (sq : IsPullback a c p g) : IsWeakEquivalence a := by
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp g
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have hi : IsWeakEquivalence d.i := .of_anodyne d.hi
  have hp : IsWeakEquivalence d.p := (comp_iff_right hi).1 (d.fac.symm ▸ hg)
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.fst p d.p) :=
    MorphismProperty.pullback_fst _ _ hp.rlp_of_fibration
  let u : X ⟶ pullback p d.p := pullback.lift a (c ≫ d.i) (by rw [sq.w, Category.assoc, d.fac])
  have hu : IsPullback u c (pullback.snd p d.p) d.i :=
    IsPullback.of_right (h₁₂ := pullback.fst p d.p) (h₂₂ := d.p)
      (by rw [pullback.lift_fst, d.fac]; exact sq) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p d.p)
  have e : u ≫ pullback.fst p d.p = a := pullback.lift_fst _ _ _
  exact e ▸ (of_isPullback_anodyne d.hi hu).comp (.of_rlp hp')

/-- A weak equivalence between Kan fibrations over one Kan complex stays a weak equivalence after
base change along any map from a Kan complex. -/
theorem pullback_map_left [SSet.KanComplex Y] [SSet.KanComplex Z] {f : X ⟶ Z} {f' : E ⟶ Z}
    [Fibration f] [Fibration f'] {φ : X ⟶ E} (hφ : IsWeakEquivalence φ) (w : φ ≫ f' = f)
    (g : Y ⟶ Z) :
    IsWeakEquivalence (pullback.map f g f' g φ (𝟙 Y) (𝟙 Z) (by simp [w]) (by simp)) := by
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp g
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have : SSet.KanComplex X := isFibrant_of_fibration f
  have : SSet.KanComplex E := isFibrant_of_fibration f'
  -- along the fibration
  let ψ := pullback.map f d.p f' d.p φ (𝟙 _) (𝟙 Z) (by simp [w]) (by simp)
  have hψ : IsWeakEquivalence ψ := by
    refine of_isPullback hφ (p := pullback.fst f' d.p) (c := pullback.fst f d.p) ?_
    refine IsPullback.of_right (h₁₂ := pullback.snd f' d.p) (h₂₂ := f') ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback f' d.p).flip
    rw [pullback.lift_snd, Category.comp_id, w]
    exact (IsPullback.of_hasPullback f d.p).flip
  -- along the anodyne extension
  have key : ∀ {W : SSet.{u}} (q : W ⟶ Z) [Fibration q],
      IsWeakEquivalence (pullback.map q g q d.p (𝟙 W) d.i (𝟙 Z) (by simp) (by simp)) := by
    intro W q _
    refine of_isPullback_anodyne d.hi (p := pullback.snd q d.p) (c := pullback.snd q g) ?_
    refine IsPullback.of_right (h₁₂ := pullback.fst q d.p) (h₂₂ := d.p) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback q d.p)
    rw [pullback.lift_fst, Category.comp_id, d.fac]
    exact IsPullback.of_hasPullback q g
  refine (comp_iff_left (key f')).1 ?_
  have e : pullback.map f g f' g φ (𝟙 Y) (𝟙 Z) (by simp [w]) (by simp) ≫
      pullback.map f' g f' d.p (𝟙 E) d.i (𝟙 Z) (by simp) (by simp) =
      pullback.map f g f d.p (𝟙 X) d.i (𝟙 Z) (by simp) (by simp) ≫ ψ := by
    apply pullback.hom_ext <;> simp only [ψ, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
  exact e ▸ (key f).comp hψ

/-- A map of cospans of Kan complexes with one leg a Kan fibration, given by three weak
equivalences, induces a weak equivalence of fibre products. -/
theorem pullback_map {X' Y' Z' : SSet.{u}} [SSet.KanComplex Y] [SSet.KanComplex Y']
    [SSet.KanComplex Z] [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    [Fibration f] [Fibration f'] {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (w₁ : f ≫ c = a ≫ f')
    (w₂ : g ≫ c = b ≫ g') (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (hc : IsWeakEquivalence c) : IsWeakEquivalence (pullback.map f g f' g' a b c w₁ w₂) := by
  -- the fibration over `Z'` pulled back to `Z`
  let φ : X ⟶ pullback f' c := pullback.lift a f w₁.symm
  have hφ : IsWeakEquivalence φ :=
    (comp_iff_left (of_isPullback hc (IsPullback.of_hasPullback f' c))).1
      ((pullback.lift_fst a f w₁.symm).symm ▸ ha)
  have h₁ := pullback_map_left hφ (pullback.lift_snd _ _ _) g
  let π : pullback (pullback.snd f' c) g ⟶ pullback f' g' :=
    pullback.map _ _ _ _ (pullback.fst f' c) b c pullback.condition.symm w₂
  have h₂ : IsWeakEquivalence π := by
    refine of_isPullback hb (p := pullback.snd f' g') (c := pullback.snd _ _) ?_
    refine IsPullback.of_right (h₁₂ := pullback.fst f' g') (h₂₂ := g') ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f' g')
    rw [pullback.lift_fst, ← w₂]
    exact ((IsPullback.of_hasPullback (pullback.snd f' c) g).flip.paste_vert
      (IsPullback.of_hasPullback f' c).flip).flip
  have e : pullback.map f g f' g' a b c w₁ w₂ =
      pullback.map f g (pullback.snd f' c) g φ (𝟙 Y) (𝟙 Z) (by simp only
          [φ, pullback.lift_snd, Category.comp_id]) (by simp) ≫ π := by
    apply pullback.hom_ext <;> simp only [π, φ, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
  exact e ▸ h₁.comp h₂

end IsWeakEquivalence

end Canon
