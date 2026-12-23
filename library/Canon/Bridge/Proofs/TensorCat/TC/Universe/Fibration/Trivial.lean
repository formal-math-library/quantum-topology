import Canon.Bridge.Proofs.TensorCat.TC.Universe.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty

/-!
# Trivial Kan fibrations

A map with the right lifting property against all monomorphisms is a weak equivalence, and
conversely a Kan fibration over a Kan complex which is a weak equivalence has that lifting
property: a homotopy inverse is straightened to a section with a homotopy over the base, along
which any lifting problem is solved.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {A B E X Y Z : SSet.{u}}

/-- Postcomposition with a trivial fibration is a trivial fibration. -/
theorem rlp_monomorphisms_ihom_map {p : E ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (A : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((ihom A).map p) := by
  intro K L j hj
  have : Mono j := hj
  have : Mono (A ◁ j) := ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ fst A L)
    ((cancel_mono j).1 (by simpa using w =≫ snd A L))⟩
  exact ((ihom.adjunction A).hasLiftingProperty_iff j p).1 (hp _ this)

/-- A trivial fibration is a weak equivalence. -/
theorem IsWeakEquivalence.of_rlp {p : E ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsWeakEquivalence p := by
  have := hp (⊥ : B.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to E) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine .of_isHomotopic (g := sq.lift) ?_ (.of_eq sq.fac_right)
  refine (mapπ₀_bijective_of_rlp _ (rlp_monomorphisms_ihom_map hp E)).1 ?_
  have key : ∀ u : E ⟶ E, SSet.mapπ₀ ((ihom E).map p) (.mk (ihomVertex u)) =
      .mk (ihomVertex (u ≫ p)) := fun u ↦ by
    rw [SSet.mapπ₀_mk, ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
    rfl
  rw [key, key, Category.assoc, sq.fac_right, Category.comp_id, Category.id_comp]

/-- A trivial fibration of simplicial sets is surjective on vertices. -/
theorem surjective_app_zero_of_rlp {E B : SSet.{u}} {p : E ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    Function.Surjective (p.app (op ⦋0⦌)) := fun b ↦ by
  have := hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to E) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p
      (SSet.yonedaEquiv.symm b) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- A weak equivalence of Kan complexes has a homotopy inverse. -/
theorem IsWeakEquivalence.exists_homotopy_inverse [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    ∃ g : Y ⟶ X, IsHomotopic (f ≫ g) (𝟙 X) ∧ IsHomotopic (g ≫ f) (𝟙 Y) := by
  obtain ⟨c, hc⟩ := (hf X inferInstance).2 (.mk (ihomVertex (𝟙 X)))
  induction c using π₀_ihom_induction with
  | h g =>
    rw [mapπ₀_pre_ihomVertex] at hc
    refine ⟨g, hc, (hf Y inferInstance).1 ?_⟩
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, Category.comp_id, ← Category.assoc]
    exact (show IsHomotopic (f ≫ g) (𝟙 X) from hc).postcomp f |>.trans
      (.of_eq (Category.id_comp f))

/-- Two maps into the source of a trivial fibration with one image are homotopic. -/
theorem isHomotopic_of_rlp {p : E ⟶ B} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {u v : A ⟶ E} (h : u ≫ p = v ≫ p) : IsHomotopic u v := by
  have key : ∀ u : A ⟶ E, SSet.mapπ₀ ((ihom A).map p) (.mk (ihomVertex u)) =
      .mk (ihomVertex (u ≫ p)) := fun u ↦ by
    rw [SSet.mapπ₀_mk, ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
    rfl
  refine (mapπ₀_bijective_of_rlp _ (rlp_monomorphisms_ihom_map hp A)).1 ?_
  rw [key, key, h]

/-- A map homotopic to a weak equivalence is a weak equivalence. -/
theorem IsWeakEquivalence.congr_isHomotopic {f g : X ⟶ Y} (hf : IsWeakEquivalence f)
    (h : IsHomotopic f g) : IsWeakEquivalence g := by
  intro W hW
  refine (congrArg Function.Bijective (funext fun c ↦ ?_)).mp (hf W hW)
  induction c using π₀_ihom_induction with
  | h u =>
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
    exact h.postcomp u

/-- A lifting property against a map into a fibre product extends maps with prescribed
components. -/
theorem exists_lift_pullback {W : MorphismProperty SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {p : E ⟶ X}
    {q : E ⟶ Y} {w : p ≫ f = q ≫ g} (h : W.rlp (pullback.lift p q w)) {A' B' : SSet.{u}}
    {i : A' ⟶ B'} (hi : W i) {u : A' ⟶ E} {a : B' ⟶ X} {b : B' ⟶ Y} (e : a ≫ f = b ≫ g)
    (ha : u ≫ p = i ≫ a) (hb : u ≫ q = i ≫ b) :
    ∃ v : B' ⟶ E, i ≫ v = u ∧ v ≫ p = a ∧ v ≫ q = b := by
  have := h i hi
  have sq : CommSq u i (pullback.lift p q w) (pullback.lift a b e) :=
    ⟨pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (pullback.lift_fst _ _ _)).trans (ha.trans
        ((congrArg (i ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (pullback.lift_snd _ _ _)).trans (hb.trans
        ((congrArg (i ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))))⟩
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · have := sq.fac_right =≫ pullback.fst f g
    rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
  · have := sq.fac_right =≫ pullback.snd f g
    rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd] at this

section Straightening

attribute [local instance 10000] FunctorToTypes.monoidalClosed

/-- Maps out of a simplicial set are the vertices of the simplicial set of maps. -/
noncomputable def homVertexEquiv : (X ⟶ Z) ≃ ((Δ[0] : SSet.{u}) ⟶ (ihom X).obj Z) where
  toFun u := curry (fst X Δ[0] ≫ u)
  invFun w := lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ uncurry w
  left_inv u := by simp
  right_inv w := by
    have h : fst X Δ[0] ≫ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    dsimp only
    rw [← Category.assoc, h, Category.id_comp, curry_uncurry]

/-- The vertex of a composite is the image of the vertex under postcomposition. -/
theorem homVertexEquiv_postcomp (u : X ⟶ Y) (g : Y ⟶ Z) :
    homVertexEquiv u ≫ (ihom X).map g = homVertexEquiv (u ≫ g) := by
  change curry _ ≫ _ = curry _
  rw [← curry_natural_right, Category.assoc]

/-- The vertex of a composite is the image of the vertex under precomposition. -/
theorem homVertexEquiv_precomp (f : A ⟶ X) (u : X ⟶ Z) :
    homVertexEquiv u ≫ (MonoidalClosed.pre f).app Z = homVertexEquiv (f ≫ u) := by
  change curry _ ≫ _ = curry _
  rw [curry_pre_app, CartesianMonoidalCategory.whiskerRight_fst_assoc]

/-- The face `δ i` of the interval, in the product with a simplicial set, is an end. -/
theorem fst_comp_ι (X : SSet.{u}) :
    fst X Δ[0] ≫ SSet.ι₀ = X ◁ SSet.stdSimplex.δ (1 : Fin 2) ∧
      fst X Δ[0] ≫ SSet.ι₁ = X ◁ SSet.stdSimplex.δ (0 : Fin 2) := by
  have δ₁ : SSet.stdSimplex.δ (1 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have δ₀ : SSet.stdSimplex.δ (0 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  exact ⟨CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₁]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₀])⟩

/-- The start of a homotopy is the first end of the edge it gives. -/
theorem δ_one_curry (H : X ⊗ Δ[1] ⟶ Z) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ curry H = homVertexEquiv (SSet.ι₀ ≫ H) := by
  change _ = curry _
  rw [← curry_natural_left, ← (fst_comp_ι X).1, Category.assoc]

/-- The end of a homotopy is the second end of the edge it gives. -/
theorem δ_zero_curry (H : X ⊗ Δ[1] ⟶ Z) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ curry H = homVertexEquiv (SSet.ι₁ ≫ H) := by
  change _ = curry _
  rw [← curry_natural_left, ← (fst_comp_ι X).2, Category.assoc]

/-- A Kan fibration lifts an edge of the base with prescribed lift of one end. -/
theorem exists_lift_edgeHom (p : E ⟶ B) [Fibration p] (x : (Δ[0] : SSet.{u}) ⟶ E) (i : Fin 2)
    (e : (Δ[1] : SSet.{u}) ⟶ B) (w : SSet.stdSimplex.δ i ≫ e = x ≫ p) :
    ∃ y : (Δ[1] : SSet.{u}) ⟶ E, SSet.stdSimplex.δ i ≫ y = x ∧ y ≫ p = e := by
  obtain ⟨y, hy, hy'⟩ := exists_lift_edge p (SSet.yonedaEquiv x) i (SSet.yonedaEquiv e)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, w, SSet.yonedaEquiv_comp])
  refine ⟨SSet.yonedaEquiv.symm y, ?_, SSet.yonedaEquiv.injective ?_⟩
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hy, Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy']

/-- A weak equivalence of Kan complexes which is a Kan fibration has a section and a homotopy
over the base from the composite with it to the identity. -/
theorem IsWeakEquivalence.exists_fibrewise_homotopy [SSet.KanComplex B] {p : E ⟶ B} [Fibration p]
    (hp : IsWeakEquivalence p) :
    ∃ (s : B ⟶ E) (G : E ⊗ Δ[1] ⟶ E), s ≫ p = 𝟙 B ∧ SSet.ι₀ ≫ G = p ≫ s ∧
      SSet.ι₁ ≫ G = 𝟙 E ∧ G ≫ p = fst _ _ ≫ p := by
  have : SSet.KanComplex E := isFibrant_of_fibration p
  -- straighten a homotopy inverse to a section
  obtain ⟨g, hg, hg'⟩ := hp.exists_homotopy_inverse
  obtain ⟨H₀, hH₀, hH₀'⟩ := hg'.exists_homotopy
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom ((ihom B).map p) (homVertexEquiv g) 1 (curry H₀)
    (by rw [δ_one_curry, hH₀, homVertexEquiv_postcomp])
  let s := SSet.ι₁ ≫ uncurry y
  have hs : s ≫ p = 𝟙 B := by
    rw [Category.assoc, ← uncurry_natural_right, hy', uncurry_curry, hH₀']
  have hgs : IsHomotopic g s := .of_homotopy (uncurry y)
    (homVertexEquiv.injective (by rw [← δ_one_curry, curry_uncurry, hy])) rfl
  obtain ⟨H, hH, hH'⟩ := ((hgs.symm.precomp p).trans hg).exists_homotopy
  -- fill a horn over a degenerate triangle to make the homotopy constant over the base
  let q := (ihom E).map p
  let h : (Δ[1] : SSet.{u}) ⟶ (ihom E).obj E := curry H
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom E).obj E := curry (H ≫ p ≫ s)
  have hkq : k ≫ q = h ≫ q := by simp [k, h, q, ← curry_natural_right, hs]
  have hps : (p ≫ s) ≫ p ≫ s = p ≫ s := by
    rw [Category.assoc, ← Category.assoc s p, hs, Category.id_comp]
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ (ihom E).obj E :=
    fun j _ ↦ if j = 1 then h else k
  have hf : SSet.horn.IsCompatible (n := 1) (i := 0) f := by
    intro j l hj hl hjl
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 2 := by fin_cases j <;> fin_cases l <;> simp_all
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ h = SSet.stdSimplex.δ (1 : Fin 2) ≫ k
    rw [δ_one_curry, δ_one_curry, reassoc_of% hH, hH, ← Category.assoc p]
    exact congrArg _ hps.symm
  let σ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.σ (1 : Fin 2)
  have : HasLiftingProperty (Λ[2, 0] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι q :=
    SSet.anodyneExtensions.horn_ι 0 q ((HomotopicalAlgebra.fibration_iff q).1 inferInstance)
  have sq : CommSq hf.desc (Λ[2, 0] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι q (σ ≫ h ≫ q) := by
    refine ⟨SSet.horn.hom_ext' fun j hj ↦ ?_⟩
    rw [SSet.horn.IsCompatible.ι_desc_assoc, SSet.horn.ι_ι_assoc]
    obtain rfl | rfl : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
    · have hσ : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = 𝟙 _ :=
        SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
      rw [reassoc_of% hσ]
      rfl
    · have hσ : SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = 𝟙 _ :=
        SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
      rw [reassoc_of% hσ]
      exact hkq
  let e : (Δ[1] : SSet.{u}) ⟶ (ihom E).obj E := SSet.stdSimplex.δ (0 : Fin 3) ≫ sq.lift
  have face : ∀ j (hj : j ≠ (0 : Fin 3)), SSet.stdSimplex.δ j ≫ sq.lift = f j hj := fun j hj ↦ by
    rw [← SSet.horn.ι_ι 0 j hj, Category.assoc, sq.fac_left, SSet.horn.IsCompatible.ι_desc]
  refine ⟨s, uncurry e, hs, homVertexEquiv.injective ?_, homVertexEquiv.injective ?_, ?_⟩
  · rw [← δ_one_curry, curry_uncurry]
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 2).castSucc ≫ _ = _
    rw [← Category.assoc, ← SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide),
      Category.assoc]
    refine (congrArg (_ ≫ ·) (face 2 (by decide))).trans ?_
    refine (δ_zero_curry _).trans ?_
    rw [reassoc_of% hH']
  · rw [← δ_zero_curry, curry_uncurry]
    change SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 2).castSucc ≫ _ = _
    rw [← Category.assoc, ← SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl,
      Category.assoc]
    refine (congrArg (_ ≫ ·) (face 1 (by decide))).trans ?_
    exact (δ_zero_curry _).trans (congrArg _ hH')
  · apply curry_injective
    rw [curry_natural_right, curry_uncurry]
    change (SSet.stdSimplex.δ (0 : Fin 3) ≫ sq.lift) ≫ q = _
    rw [Category.assoc, sq.fac_right, ← Category.assoc (SSet.stdSimplex.δ _) σ]
    rw [show SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.stdSimplex.σ (0 : Fin 1) ≫
      SSet.stdSimplex.δ (0 : Fin 2) from
        SSet.stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl,
      Category.assoc, ← Category.assoc (SSet.stdSimplex.δ _) h, δ_zero_curry, hH',
      homVertexEquiv_postcomp, Category.id_comp]
    change _ ≫ curry _ = _
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- A Kan fibration over a Kan complex which is a weak equivalence is a trivial fibration. -/
theorem IsWeakEquivalence.rlp_of_fibration [SSet.KanComplex B] {p : E ⟶ B} [Fibration p]
    (hp : IsWeakEquivalence p) : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  obtain ⟨s, G, hs, hG₀, hG₁, hGp⟩ := hp.exists_fibrewise_homotopy
  intro A B' i hi
  have : Mono i := hi
  refine ⟨fun {u v} w ↦ ?_⟩
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have : Fibration sq₁₃.π := SSet.fibration_pullbackObjObjπ sq₁₃
  -- the homotopy on `A`, constant over the base
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj E := curry (u ▷ _ ≫ G)
  let b : (Δ[1] : SSet.{u}) ⟶ (ihom B').obj B :=
    SSet.stdSimplex.σ (0 : Fin 1) ≫ homVertexEquiv v
  have hab : a ≫ (ihom A).map p = b ≫ (MonoidalClosed.pre i).app B := by
    rw [Category.assoc, homVertexEquiv_precomp, ← w.w, ← curry_natural_right, Category.assoc, hGp]
    change _ = _ ≫ curry _
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let x : (Δ[0] : SSet.{u}) ⟶ (ihom B').obj E := homVertexEquiv (v ≫ s)
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom sq₁₃.π x 1 (sq₁₃.isPullback.lift a b hab) (by
    refine sq₁₃.isPullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc x _ _).symm)
      erw [IsPullback.lift_fst, sq₁₃.π_fst]
      refine (δ_one_curry _).trans (Eq.trans ?_ (homVertexEquiv_precomp _ _).symm)
      rw [SSet.ι₀_comp_assoc, hG₀, reassoc_of% w.w]
      rfl
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc x _ _).symm)
      erw [IsPullback.lift_snd, sq₁₃.π_snd]
      refine Eq.trans ?_ (homVertexEquiv_postcomp _ _).symm
      rw [Category.assoc v, hs, Category.comp_id]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homVertexEquiv v)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)))
  have h₁ : y ≫ (MonoidalClosed.pre i).app E = a :=
    (congrArg (y ≫ ·) sq₁₃.π_fst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hy').trans (IsPullback.lift_fst _ _ _ _)))
  have h₂ : y ≫ (ihom B').map p = b :=
    (congrArg (y ≫ ·) sq₁₃.π_snd).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) hy').trans (IsPullback.lift_snd _ _ _ _)))
  let l := homVertexEquiv.symm (SSet.stdSimplex.δ (0 : Fin 2) ≫ y)
  have hl : SSet.stdSimplex.δ (0 : Fin 2) ≫ y = homVertexEquiv l :=
    (Equiv.apply_symm_apply _ _).symm
  refine CommSq.HasLift.mk' ⟨l, homVertexEquiv.injective ?_, homVertexEquiv.injective ?_⟩
  · rw [← homVertexEquiv_precomp, ← hl]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ((δ_zero_curry _).trans ?_))
    rw [SSet.ι₁_comp_assoc, hG₁, Category.comp_id]
  · rw [← homVertexEquiv_postcomp, ← hl]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homVertexEquiv v)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))

/-- The contraction of a standard simplex onto its first vertex. -/
def simplexContraction (m : ℕ) : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m] where
  app l := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ if SSet.stdSimplex.asOrderHom x.2 k = 0 then 0 else SSet.stdSimplex.asOrderHom x.1 k,
      fun a b hab ↦ by
        have h₂ := (SSet.stdSimplex.asOrderHom x.2).monotone hab
        have h₁ := (SSet.stdSimplex.asOrderHom x.1).monotone hab
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact bot_le
        · exact absurd (le_antisymm (h₂.trans_eq hb) (Fin.zero_le _)) ha
        · exact h₁⟩)
  naturality _ _ _ := rfl

/-- A Kan fibration lifts against a monomorphism into a simplex over which the fibre at the first
vertex is trivial: contract the simplex, lift there, and come back along the contraction. -/
theorem exists_lift_of_fibre {m : ℕ} {p : E ⟶ B} [Fibration p] {i : A ⟶ Δ[m]} [Mono i]
    (u : A ⟶ E) (v : (Δ[m] : SSet.{u}) ⟶ B) (w : u ≫ p = i ≫ v)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd p (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))) ≫ v :
        (Δ[0] : SSet.{u}) ⟶ B))) :
    ∃ l, i ≫ l = u ∧ l ≫ p = v := by
  let x₀ : (Δ[0] : SSet.{u}) ⟶ Δ[m] :=
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[m]).obj B := curry (simplexContraction m ≫ v)
  have H₀ : SSet.ι₀ ≫ simplexContraction m =
      SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ x₀ := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  have H₁ : SSet.ι₁ ≫ simplexContraction m = 𝟙 Δ[m] := by
    apply SSet.hom_ext; intro l; ext x; apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  -- move the given map into the fibre
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom ((ihom A).map p) (homVertexEquiv u) 0
    (curry (i ▷ _ ≫ simplexContraction m ≫ v)) (by
      rw [δ_zero_curry, SSet.ι₁_comp_assoc, reassoc_of% H₁, homVertexEquiv_postcomp, w])
  let u₀ := SSet.ι₀ ≫ uncurry y
  have hu₀ : u₀ ≫ p = (i ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[m]) ≫ x₀ ≫ v := by
    rw [Category.assoc, ← uncurry_natural_right, hy', uncurry_curry, SSet.ι₀_comp_assoc,
      reassoc_of% H₀, Category.assoc]
  have := h i inferInstance
  have sq : CommSq (pullback.lift u₀ _ hu₀) i (pullback.snd p (x₀ ≫ v))
      (SSet.stdSimplex.isTerminalObj₀.from Δ[m]) := ⟨pullback.lift_snd _ _ _⟩
  let l₀ := sq.lift ≫ pullback.fst _ _
  have hl₀ : i ≫ l₀ = u₀ := by
    rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  have hl₀' : l₀ ≫ p = SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ x₀ ≫ v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right]
  -- come back along the contraction
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have : Fibration sq₁₃.π := SSet.fibration_pullbackObjObjπ sq₁₃
  have hab : y ≫ (ihom A).map p = k ≫ (MonoidalClosed.pre i).app B := by
    rw [hy', curry_pre_app]
  obtain ⟨z, hz, hz'⟩ := exists_lift_edgeHom sq₁₃.π (homVertexEquiv l₀) 1
    (sq₁₃.isPullback.lift y k hab) (by
      refine sq₁₃.isPullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ (Category.assoc (homVertexEquiv l₀) _ _).symm)
        erw [IsPullback.lift_fst, sq₁₃.π_fst]
        refine Eq.trans ?_ (homVertexEquiv_precomp _ _).symm
        rw [← curry_uncurry y]
        exact (δ_one_curry _).trans (congrArg _ hl₀.symm)
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ (Category.assoc (homVertexEquiv l₀) _ _).symm)
        erw [IsPullback.lift_snd, sq₁₃.π_snd]
        refine Eq.trans ?_ (homVertexEquiv_postcomp _ _).symm
        refine (δ_one_curry _).trans ?_
        rw [reassoc_of% H₀, hl₀'])
  have h₁ : z ≫ (MonoidalClosed.pre i).app E = y :=
    (congrArg (z ≫ ·) sq₁₃.π_fst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hz').trans (IsPullback.lift_fst _ _ _ _)))
  have h₂ : z ≫ (ihom Δ[m]).map p = k :=
    (congrArg (z ≫ ·) sq₁₃.π_snd).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.snd) hz').trans (IsPullback.lift_snd _ _ _ _)))
  let l := homVertexEquiv.symm (SSet.stdSimplex.δ (0 : Fin 2) ≫ z)
  have hl : SSet.stdSimplex.δ (0 : Fin 2) ≫ z = homVertexEquiv l :=
    (Equiv.apply_symm_apply _ _).symm
  refine ⟨l, homVertexEquiv.injective ?_, homVertexEquiv.injective ?_⟩
  · rw [← homVertexEquiv_precomp, ← hl]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans hy)
  · rw [← homVertexEquiv_postcomp, ← hl]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    rw [δ_zero_curry, reassoc_of% H₁]

end Straightening

end Canon
