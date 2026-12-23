import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal

/-!
# Symmetric monoidal completeness ascends along covers

A weak equivalence of constructions with countable support is detected on countable diagrams:
each of its lifting problems against a boundary lives on one.  So a `Γ`-object in n-uple
simplicial spaces with Kan levels is a symmetric monoidal complete n-fold Segal space as soon as
every countable diagram over it factors through one.

## Main definitions

* `CobordismLurie.DualizablePart.IsCoveredBy P X`: every countable diagram over `X` factors
  through a diagram over `X` with the property `P`.

## Main results

* `CobordismLurie.DualizablePart.isWeakEquivalence_app_of_cover`
* `CobordismLurie.DualizablePart.isSymmetricMonoidalComplete_of_cover`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat CobordismLurie.AnyUniverse

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.DualizablePart

section Detection

variable {D : Type} [SmallCategory D] {F G : (D ⥤ SSet.{u}) ⥤ SSet.{u}} {X : D ⥤ SSet.{u}}

/-- Every countable diagram over `X` factors through a diagram over `X` with the property `P`. -/
def IsCoveredBy (P : (D ⥤ SSet.{u}) → Prop) (X : D ⥤ SSet.{u}) : Prop :=
  ∀ (W : D ⥤ SSet.{u}) (f : W ⟶ X), IsCountableDiagram W →
    ∃ (U : D ⥤ SSet.{u}) (h : U ⟶ X) (g : W ⟶ U), P U ∧ g ≫ h = f

/-- A cover by diagrams with one property is a cover by diagrams with a weaker one. -/
theorem IsCoveredBy.mono {P Q : (D ⥤ SSet.{u}) → Prop} (hX : IsCoveredBy P X)
    (hPQ : ∀ U, P U → Q U) : IsCoveredBy Q X := fun W f hW ↦ by
  obtain ⟨U, h, g, hU, e⟩ := hX W f hW
  exact ⟨U, h, g, hPQ U hU, e⟩

/-- **Weak equivalences are detected on countable diagrams.** -/
theorem isWeakEquivalence_app_of_cover (hF : IsCountablySupportedSpace F)
    (hG : IsCountablySupportedSpace G) (η : F ⟶ G) (hFX : SSet.KanComplex (F.obj X))
    (hGX : SSet.KanComplex (G.obj X))
    (hX : IsCoveredBy (fun U ↦ SSet.KanComplex (F.obj U) ∧ SSet.KanComplex (G.obj U) ∧
      IsWeakEquivalence (η.app U)) X) :
    IsWeakEquivalence (η.app X) := by
  rw [isWeakEquivalence_iff_hasLiftingProperty_boundary]
  refine fun l ↦ ⟨fun {σ τ} sq ↦ ?_⟩
  -- a lifting problem consists of a value of `A` and one of `B` which agree in `B'`
  let P := hoPullbackFunctor (𝟙 G) η
  let π : P ⟶ G := hoPullbackFst (𝟙 G) η
  let A := P ⋙ coyoneda.obj (op (∂Δ[l] : SSet.{u}))
  let B := G ⋙ coyoneda.obj (op (Δ[l] : SSet.{u}))
  let B' := G ⋙ coyoneda.obj (op (∂Δ[l] : SSet.{u}))
  let p : A ⟶ B' := Functor.whiskerRight π (coyoneda.obj (op (∂Δ[l] : SSet.{u})))
  let q : B ⟶ B' := Functor.whiskerLeft G (coyoneda.map (∂Δ[l].ι).op)
  have hP : IsCountablySupportedSpace P := .hoPullback _ _ hG hF hG
  have hcount : ∀ m, Countable ((∂Δ[l] : SSet.{u}).obj m) := fun m ↦
    have := countable_stdSimplex_obj.{u} ⦋l⦌ m
    Subtype.countable
  obtain ⟨W, f, ⟨σ₀, τ₀⟩, hW, h₀⟩ := (IsCountablySupported.prod
    (hP.hom (∂Δ[l] : SSet.{u}) hcount) (hG.hom _ (countable_stdSimplex_obj ⦋l⦌))).exists_preimage
      X (σ, τ)
  have hσ : σ₀ ≫ P.map f = σ := congrArg Prod.fst h₀
  have hτ : τ₀ ≫ G.map f = τ := congrArg Prod.snd h₀
  obtain ⟨W', g, f', hW', hgf, hw⟩ := (hG.hom (∂Δ[l] : SSet.{u}) hcount).exists_map_eq f hW
    (p.app W σ₀) (q.app W τ₀) (by
      refine (NatTrans.naturality_apply p f σ₀).symm.trans (Eq.trans ?_
        (NatTrans.naturality_apply q f τ₀))
      change (σ₀ ≫ P.map f) ≫ π.app X = ∂Δ[l].ι ≫ τ₀ ≫ G.map f
      rw [hσ, hτ]
      exact sq.w)
  obtain ⟨U, h, k, ⟨hFU, hGU, hU⟩, hk⟩ := hX W' f' hW'
  rw [isWeakEquivalence_iff_hasLiftingProperty_boundary] at hU
  have : HasLiftingProperty (∂Δ[l] : (Δ[l] : SSet.{u}).Subcomplex).ι (π.app U) := hU l
  have sq' : CommSq (σ₀ ≫ P.map (g ≫ k)) ∂Δ[l].ι (π.app U) (τ₀ ≫ G.map (g ≫ k)) := by
    refine ⟨?_⟩
    have e : (σ₀ ≫ π.app W) ≫ G.map g = (∂Δ[l].ι ≫ τ₀) ≫ G.map g := hw
    have nat : P.map (g ≫ k) ≫ π.app U = π.app W ≫ G.map (g ≫ k) := π.naturality (g ≫ k)
    calc (σ₀ ≫ P.map (g ≫ k)) ≫ π.app U
        = ((σ₀ ≫ π.app W) ≫ G.map g) ≫ G.map k := by
          rw [Category.assoc, nat, G.map_comp]
          simp only [Category.assoc]
      _ = ∂Δ[l].ι ≫ τ₀ ≫ G.map (g ≫ k) := by
          rw [e, G.map_comp]
          simp only [Category.assoc]
  have ef : (g ≫ k) ≫ h = f := by rw [Category.assoc, hk, hgf]
  refine ⟨⟨{ l := sq'.lift ≫ P.map h, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.map h) sq'.fac_left).trans ?_)
    rw [Category.assoc, ← Functor.map_comp, ef, hσ]
  · refine (Category.assoc _ _ _).trans ((congrArg (sq'.lift ≫ ·) (π.naturality h)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map h) sq'.fac_right).trans ?_)
    rw [Category.assoc, ← Functor.map_comp, ef, hτ]

/-- A structure map is a weak equivalence when it is one on the diagrams of a cover. -/
theorem isWeakEquivalence_map_of_cover [CountableCategory D]
    (hK : ∀ d, SSet.KanComplex (X.obj d)) {d d' : D} (f : d ⟶ d')
    (hX : IsCoveredBy (fun U ↦ (∀ e, SSet.KanComplex (U.obj e)) ∧ IsWeakEquivalence (U.map f))
      X) :
    IsWeakEquivalence (X.map f) :=
  isWeakEquivalence_app_of_cover (isCountablySupportedSpace_evaluation d)
    (isCountablySupportedSpace_evaluation d') ((CategoryTheory.evaluation _ SSet.{u}).map f)
    (hK d) (hK d') (hX.mono fun _ h ↦ ⟨h.1 d, h.1 d', h.2⟩)

/-- A square of structure maps is a homotopy pullback when it is one on the diagrams of a
cover. -/
theorem isHomotopyPullback_map_of_cover [CountableCategory D]
    (hK : ∀ d, SSet.KanComplex (X.obj d)) {K A B C : D} {a : K ⟶ A} {b : K ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C} (w : a ≫ f = b ≫ g)
    (hX : IsCoveredBy (fun U ↦ (∀ e, SSet.KanComplex (U.obj e)) ∧
      IsHomotopyPullback (U.map a) (U.map b) (U.map f) (U.map g)) X) :
    IsHomotopyPullback (X.map a) (X.map b) (X.map f) (X.map g) := by
  have := hK A; have := hK B; have := hK C
  let ev := CategoryTheory.evaluation D SSet.{u}
  have w' : ev.map a ≫ ev.map f = ev.map b ≫ ev.map g := by
    rw [← Functor.map_comp, w, Functor.map_comp]
  let η : ev.obj K ⟶ hoPullbackFunctor (ev.map f) (ev.map g) := hoPullbackFunctor.lift w'
  refine .of_isWeakEquivalence_lift (by rw [← Functor.map_comp, w, Functor.map_comp])
    (isWeakEquivalence_app_of_cover (isCountablySupportedSpace_evaluation K)
      (.hoPullback (ev.map f) (ev.map g) (isCountablySupportedSpace_evaluation A)
        (isCountablySupportedSpace_evaluation B) (isCountablySupportedSpace_evaluation C))
      η (hK K) (kanComplex_hoPullback (X.map f) (X.map g)) (hX.mono fun U h ↦ ?_))
  have := h.1 A; have := h.1 B; have := h.1 C
  exact ⟨h.1 K, kanComplex_hoPullback (U.map f) (U.map g), h.2.isWeakEquivalence_lift⟩

end Detection

variable {n : ℕ}

section Diagram

variable {X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- **Symmetric monoidal completeness ascends**, for diagrams on pairs. -/
theorem isSymmetricMonoidalComplete_curry_of_cover (hK : ∀ d, SSet.KanComplex (X.obj d))
    (hX : IsCoveredBy (fun U ↦ IsSymmetricMonoidalComplete (Functor.curry.obj U)) X) :
    IsSymmetricMonoidalComplete (Functor.curry.obj X) := by
  have kU : ∀ {U : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}},
      IsSymmetricMonoidalComplete (Functor.curry.obj U) → ∀ d, SSet.KanComplex (U.obj d) :=
    fun h d ↦ (h.2 d.1).2.1 d.2.unop
  have hN : ∀ m, IsNFoldSegal ((Functor.curry.obj X).obj m) := fun m ↦
    ⟨fun i k ↦ ⟨fun _ ↦ hK _, fun a b ↦
      isHomotopyPullback_map_of_cover hK (K := (sliceIndex m i k).obj (op ⦋a + b⦌))
        (A := (sliceIndex m i k).obj (op ⦋a⦌)) (B := (sliceIndex m i k).obj (op ⦋b⦌))
        (C := (sliceIndex m i k).obj (op ⦋0⦌))
        (a := (sliceIndex m i k).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
        (b := (sliceIndex m i k).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)
        (f := (sliceIndex m i k).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
        (g := (sliceIndex m i k).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op)
        (sliceIndex_map_square m i k a b)
        (hX.mono fun U h ↦ ⟨kU h, (((h.1.1 m).1 i k).2 a b :)⟩)⟩,
      fun i k l ↦ isWeakEquivalence_map_of_cover hK _
        (hX.mono fun U h ↦ ⟨kU h, ((h.1.1 m).2 i k l :)⟩)⟩
  refine ⟨⟨hN, fun m k ↦ (isWeakEquivalence_segalLevels_iff m k X).1 ?_⟩,
    fun m ↦ ⟨hN m, fun k ↦ hK (m, op k), fun i k ↦ ⟨(hN m).1 i (zeroAfter i k), ?_⟩⟩⟩
  · exact isWeakEquivalence_app_of_cover (isCountablySupportedSpace_evaluation _)
      (isCountablySupportedSpace_piLevels _) (segalLevels m k) (hK _)
      (kanComplex_piLevels _ X fun _ ↦ hK _) (hX.mono fun U h ↦
        ⟨kU h _, kanComplex_piLevels _ U fun _ ↦ kU h _,
          (isWeakEquivalence_segalLevels_iff m k U).2 (h.1.2 m k)⟩)
  · let L : (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤
        SimplicialObject SSet.{u} :=
      (Functor.whiskeringLeft _ _ _).obj (sliceIndex m i (zeroAfter i k))
    have hL : ∀ a, IsCountablySupportedSpace (levelAt L a) := fun a ↦
      isCountablySupportedSpace_evaluation.{u} ((sliceIndex m i (zeroAfter i k)).obj a)
    exact isWeakEquivalence_app_of_cover (hL (op ⦋0⦌)) (isCountablySupportedSpace_invArrows hL)
      (toInvArrows L) (hK _) (kanComplex_invSpace fun _ ↦ hK _) (hX.mono fun U h ↦
        ⟨kU h _, kanComplex_invSpace fun _ ↦ kU h _, ((h.2 m).2.2 i k).2⟩)

end Diagram

/-- **Symmetric monoidal completeness ascends**: a `Γ`-object with Kan levels is a symmetric
monoidal complete n-fold Segal space when every countable diagram over it factors through one. -/
theorem isSymmetricMonoidalComplete_of_cover {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hK : ∀ m K, SSet.KanComplex ((C.obj m).obj K))
    (hC : ∀ (W : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (f : W ⟶ Functor.uncurry.obj C), IsCountableDiagram W →
      ∃ (U : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (h : U ⟶ C)
        (g : W ⟶ Functor.uncurry.obj U),
        IsSymmetricMonoidalComplete U ∧ g ≫ Functor.uncurry.map h = f) :
    IsSymmetricMonoidalComplete C := by
  have iso : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (e : A ⟶ B) [IsIso e],
      (∀ m K, SSet.KanComplex ((B.obj m).obj K)) → IsSymmetricMonoidalComplete A →
        IsSymmetricMonoidalComplete B := fun {A B} e _ kB hA ↦ by
    have kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K) := fun m K ↦ (hA.2 m).2.1 K.unop
    exact ⟨(isSymmetricMonoidal_iff_of_levelwise e kA kB
        fun _ _ ↦ isWeakEquivalence_of_isIso _).1 hA.1,
      fun m ↦ (isCompleteNFoldSegal_iff_of_isWeakEquivalence (e.app m)
        (fun _ ↦ isWeakEquivalence_of_isIso _) (kA m) (kB m)).1 (hA.2 m)⟩
  refine iso (Functor.currying.unitIso.app C).inv hK ?_
  refine isSymmetricMonoidalComplete_curry_of_cover (fun d ↦ hK d.1 d.2) fun W f hW ↦ ?_
  obtain ⟨U, h, g, hU, e⟩ := hC W f hW
  exact ⟨Functor.uncurry.obj U, Functor.uncurry.map h, g,
    iso (Functor.currying.unitIso.app U).hom (fun m K ↦ (hU.2 m).2.1 K.unop) hU, e⟩

end CobordismLurie.DualizablePart
