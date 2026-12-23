/-
Composition along a lower cell as a functor of two variables.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairSpan
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopAction
import Canon.Lemmas.HigherFusion.GappedBoundary.SpanFunctors

/-!
# Composition along pair spans

A pair span with a third leg composes: it gives a functor of two variables on homotopy
categories, and so do its spaces of arrows between two points over chosen objects. These functors
satisfy interchange with the composition of arrows, are associative along spans over triples and
are unital when the first leg of a section goes through a contractible space.

* `HigherFusion.spanComp`, `spanCompIso`: composition along a pair span.
* `HigherFusion.SpanPoint`, `arrowComp`: composition of arrows between two points of the apex.
* `HigherFusion.nonempty_arrowComp_interchange`: interchange.
* `HigherFusion.nonempty_spanComp_assoc`, `nonempty_arrowComp_assoc`: associativity.
* `HigherFusion.exists_arrowComp_unit`: units.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Span

variable {n : ℕ} {P A B D : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A} {β : P ⟶ B}

/-- The apex of a pair span is complete. -/
theorem isCompleteNFoldSegal_apex (h : IsPairSpan α β) : IsCompleteNFoldSegal P :=
  have hAB := h.fst_complete.tensor h.snd_complete
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence _ h.weak h.segal.kanComplex_level
    hAB.1.kanComplex_level).2 hAB

/-- Composition along a pair span with a third leg. -/
def spanComp (h : IsPairSpan α β) (γ : P ⟶ D) : hoCat A × hoCat B ⥤ hoCat D :=
  have := h.isEquivalence
  (Functor.prod' (hoCat.map α) (hoCat.map β)).asEquivalence.inverse ⋙ hoCat.map γ

/-- The two legs of a point of the apex compose to the third. -/
def spanCompIso (h : IsPairSpan α β) (γ : P ⟶ D) :
    Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ spanComp h γ ≅ hoCat.map γ :=
  have := h.isEquivalence
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.prod' (hoCat.map α) (hoCat.map β)).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _

/-- Equal maps, isomorphic functors. -/
def hoMapIso {A' : NUpleSimplicialSpace.{v} (n + 1)} {p : P ⟶ A} {q : A ⟶ D} {r : P ⟶ A'}
    {s : A' ⟶ D} (e : p ≫ q = r ≫ s) : hoCat.map p ⋙ hoCat.map q ≅ hoCat.map r ⋙ hoCat.map s :=
  eqToIso ((hoCat.map_comp p q).symm.trans ((congrArg hoCat.map e).trans (hoCat.map_comp r s)))

variable {E AB BE T P₃ P₂ P₁ P₀ : NUpleSimplicialSpace.{v} (n + 1)}
  {α₃ : P₃ ⟶ A} {β₃ : P₃ ⟶ B} {γ₃ : P₃ ⟶ AB} {α₂ : P₂ ⟶ A} {β₂ : P₂ ⟶ BE} {γ₂ : P₂ ⟶ D}
  {α₁ : P₁ ⟶ AB} {β₁ : P₁ ⟶ E} {γ₁ : P₁ ⟶ D} {α₀ : P₀ ⟶ B} {β₀ : P₀ ⟶ E} {γ₀ : P₀ ⟶ BE}
  {p₃ : T ⟶ P₃} {p₂ : T ⟶ P₂} {p₁ : T ⟶ P₁} {p₀ : T ⟶ P₀}

/-- Composition along pair spans is associative over a space of triples. -/
theorem nonempty_spanComp_assoc (h₃ : IsPairSpan α₃ β₃) (h₂ : IsPairSpan α₂ β₂)
    (h₁ : IsPairSpan α₁ β₁) (h₀ : IsPairSpan α₀ β₀) (hT : IsPairSpan (p₃ ≫ α₃) p₀)
    (e₃₂ : p₃ ≫ α₃ = p₂ ≫ α₂) (e₀₂ : p₀ ≫ γ₀ = p₂ ≫ β₂) (e₀₃ : p₀ ≫ α₀ = p₃ ≫ β₃)
    (e₃₁ : p₃ ≫ γ₃ = p₁ ≫ α₁) (e₀₁ : p₀ ≫ β₀ = p₁ ≫ β₁) (e₁₂ : p₁ ≫ γ₁ = p₂ ≫ γ₂) :
    Nonempty ((𝟭 (hoCat A)).prod (spanComp h₀ γ₀) ⋙ spanComp h₂ γ₂ ≅
      prod.inverseAssociator _ _ _ ⋙ (spanComp h₃ γ₃).prod (𝟭 (hoCat E)) ⋙ spanComp h₁ γ₁) := by
  have := h₀.isEquivalence
  have h := hT.isEquivalence
  rw [hoCat.map_comp] at h
  exact ⟨spanAssocIso (spanCompIso h₃ γ₃) (spanCompIso h₂ γ₂) (spanCompIso h₁ γ₁)
    (spanCompIso h₀ γ₀) (hoMapIso e₃₂) (hoMapIso e₀₂) (hoMapIso e₀₃) (hoMapIso e₃₁)
    (hoMapIso e₀₁) (hoMapIso e₁₂)⟩

end Span

section Arrows

variable {n : ℕ} {P A B D : NUpleSimplicialSpace.{v} (n + 2)}

/-- A point of the apex of a span over three given objects. -/
structure SpanPoint (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ D) (a : A.Obj) (b : B.Obj) (d : D.Obj) where
  /-- The point. -/
  pt : P.Obj
  /-- Its first image. -/
  fst_eq : objMap α pt = a
  /-- Its second image. -/
  snd_eq : objMap β pt = b
  /-- Its third image. -/
  third_eq : objMap γ pt = d

variable {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ D} {a a' a'' : A.Obj} {b b' b'' : B.Obj}
  {d d' d'' : D.Obj}

/-- The arrows between two points of the apex form a pair span over the arrows between their
images. -/
theorem isPairSpan_homSpaceMapOfEq (h : IsPairSpan α β) {t t' : P.Obj} (ha : objMap α t = a)
    (ha' : objMap α t' = a') (hb : objMap β t = b) (hb' : objMap β t' = b') :
    IsPairSpan (homSpaceMapOfEq α ha ha') (homSpaceMapOfEq β hb hb') := by
  subst ha ha' hb hb'
  exact h.homSpace t t'

/-- Composition of arrows along the span, between two of its points. -/
def arrowComp (h : IsPairSpan α β) (τ : SpanPoint α β γ a b d) (τ' : SpanPoint α β γ a' b' d') :
    hoCat (A.homSpace a a') × hoCat (B.homSpace b b') ⥤ hoCat (D.homSpace d d') :=
  spanComp (isPairSpan_homSpaceMapOfEq h τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq)
    (homSpaceMapOfEq γ τ.third_eq τ'.third_eq)

/-- Composition of arrows is natural in a map. -/
def compMapIso (hA : IsCompleteNFoldSegal A) (g : P ⟶ A)
    (x y z : P.Obj) :
    (hoCat.map (P.compFirst x y z) ⋙ hoCat.map (homSpaceMap g x y)).prod'
        (hoCat.map (P.compSecond x y z) ⋙ hoCat.map (homSpaceMap g y z)) ⋙
      compFunctor hA (objMap g x) (objMap g y) (objMap g z) ≅
      hoCat.map (P.compComposite x y z) ⋙ hoCat.map (homSpaceMap g x z) :=
  NatIso.ofComponents
    (fun w => (compFunctor hA _ _ _).mapIso
        (((hoMapIso (compSpaceMap_comp_compFirst g x y z)).app w).prod
          ((hoMapIso (compSpaceMap_comp_compSecond g x y z)).app w)).symm ≪≫
      (compFunctorIso hA _ _ _).app ((hoCat.map (compSpaceMap g x y z)).obj w) ≪≫
      (hoMapIso (compSpaceMap_comp_compComposite g x y z)).app w)
    fun {w w'} f => by
      have h₁ := (hoMapIso (compSpaceMap_comp_compFirst g x y z)).inv.naturality f
      have h₂ := (hoMapIso (compSpaceMap_comp_compSecond g x y z)).inv.naturality f
      have h₃ := (compFunctorIso hA (objMap g x) (objMap g y) (objMap g z)).hom.naturality
        ((hoCat.map (compSpaceMap g x y z)).map f)
      have h₄ := (hoMapIso (compSpaceMap_comp_compComposite g x y z)).hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map, Functor.prod'_obj, Functor.prod'_map,
        Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.prod_inv, Iso.app_inv,
        Category.assoc] at h₁ h₂ h₃ h₄ ⊢
      rw [← Functor.map_comp_assoc, mkHom_comp, h₁, h₂, ← mkHom_comp, Functor.map_comp_assoc,
        reassoc_of% h₃, h₄]

/-- **Interchange**: composing along the span commutes with composing arrows. -/
theorem nonempty_arrowComp_interchange (h : IsPairSpan α β) (hD : IsCompleteNFoldSegal D)
    (τ : SpanPoint α β γ a b d) (τ' : SpanPoint α β γ a' b' d')
    (τ'' : SpanPoint α β γ a'' b'' d'') :
    Nonempty ((arrowComp h τ τ').prod (arrowComp h τ' τ'') ⋙ compFunctor hD d d' d'' ≅
      pairShuffle ⋙ (compFunctor h.fst_complete a a' a'').prod
          (compFunctor h.snd_complete b b' b'') ⋙ arrowComp h τ τ'') := by
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  obtain ⟨t', rfl, rfl, rfl⟩ := τ'
  obtain ⟨t'', rfl, rfl, rfl⟩ := τ''
  have hP := isCompleteNFoldSegal_apex h
  have := (h.homSpace t t').isEquivalence
  have := (h.homSpace t' t'').isEquivalence
  have := isEquivalence_sidesFunctor hP t t' t''
  exact ⟨spanInterchangeIso (spanCompIso (h.homSpace t t') (homSpaceMap γ t t'))
    (spanCompIso (h.homSpace t' t'') (homSpaceMap γ t' t''))
    (spanCompIso (h.homSpace t t'') (homSpaceMap γ t t''))
    (compMapIso h.fst_complete α t t' t'') (compMapIso h.snd_complete β t t' t'')
    (compMapIso hD γ t t' t'')⟩

/-- Images of arrows around a commuting square of maps agree. -/
theorem homSpaceMapOfEq_square {A' : NUpleSimplicialSpace.{v} (n + 2)} {p : P ⟶ A} {q : A ⟶ D}
    {r : P ⟶ A'} {s : A' ⟶ D} (e : p ≫ q = r ≫ s) {x y : P.Obj} {x₁ y₁ : A.Obj} {x₂ y₂ : A'.Obj}
    {x' y' : D.Obj} (hx₁ : objMap p x = x₁) (hy₁ : objMap p y = y₁) (hx₂ : objMap r x = x₂)
    (hy₂ : objMap r y = y₂) (hx : objMap q x₁ = x') (hy : objMap q y₁ = y')
    (kx : objMap s x₂ = x') (ky : objMap s y₂ = y') :
    homSpaceMapOfEq p hx₁ hy₁ ≫ homSpaceMapOfEq q hx hy =
      homSpaceMapOfEq r hx₂ hy₂ ≫ homSpaceMapOfEq s kx ky := by
  subst hx₁ hy₁ hx₂ hy₂
  exact (homSpaceMapOfEq_comp p q rfl rfl hx hy hx hy).symm.trans
    ((homSpaceMapOfEq_congr e _ _ kx ky).trans (homSpaceMapOfEq_comp r s rfl rfl kx ky kx ky))

/-- Composition of arrows is associative over a space of triples. -/
theorem nonempty_arrowComp_assoc {E AB BE T P₃ P₂ P₁ P₀ : NUpleSimplicialSpace.{v} (n + 2)}
    {α₃ : P₃ ⟶ A} {β₃ : P₃ ⟶ B} {γ₃ : P₃ ⟶ AB} {α₂ : P₂ ⟶ A} {β₂ : P₂ ⟶ BE} {γ₂ : P₂ ⟶ D}
    {α₁ : P₁ ⟶ AB} {β₁ : P₁ ⟶ E} {γ₁ : P₁ ⟶ D} {α₀ : P₀ ⟶ B} {β₀ : P₀ ⟶ E} {γ₀ : P₀ ⟶ BE}
    {p₃ : T ⟶ P₃} {p₂ : T ⟶ P₂} {p₁ : T ⟶ P₁} {p₀ : T ⟶ P₀} (h₃ : IsPairSpan α₃ β₃)
    (h₂ : IsPairSpan α₂ β₂) (h₁ : IsPairSpan α₁ β₁) (h₀ : IsPairSpan α₀ β₀)
    (hT : IsPairSpan (p₃ ≫ α₃) p₀) (e₃₂ : p₃ ≫ α₃ = p₂ ≫ α₂) (e₀₂ : p₀ ≫ γ₀ = p₂ ≫ β₂)
    (e₀₃ : p₀ ≫ α₀ = p₃ ≫ β₃) (e₃₁ : p₃ ≫ γ₃ = p₁ ≫ α₁) (e₀₁ : p₀ ≫ β₀ = p₁ ≫ β₁)
    (e₁₂ : p₁ ≫ γ₁ = p₂ ≫ γ₂) {e e' : E.Obj} {ab ab' : AB.Obj} {be be' : BE.Obj} (t t' : T.Obj)
    (τ₃ : SpanPoint α₃ β₃ γ₃ a b ab) (τ₃' : SpanPoint α₃ β₃ γ₃ a' b' ab')
    (τ₂ : SpanPoint α₂ β₂ γ₂ a be d) (τ₂' : SpanPoint α₂ β₂ γ₂ a' be' d')
    (τ₁ : SpanPoint α₁ β₁ γ₁ ab e d) (τ₁' : SpanPoint α₁ β₁ γ₁ ab' e' d')
    (τ₀ : SpanPoint α₀ β₀ γ₀ b e be) (τ₀' : SpanPoint α₀ β₀ γ₀ b' e' be')
    (k₃ : objMap p₃ t = τ₃.pt) (k₃' : objMap p₃ t' = τ₃'.pt) (k₂ : objMap p₂ t = τ₂.pt)
    (k₂' : objMap p₂ t' = τ₂'.pt) (k₁ : objMap p₁ t = τ₁.pt) (k₁' : objMap p₁ t' = τ₁'.pt)
    (k₀ : objMap p₀ t = τ₀.pt) (k₀' : objMap p₀ t' = τ₀'.pt) :
    Nonempty ((𝟭 _).prod (arrowComp h₀ τ₀ τ₀') ⋙ arrowComp h₂ τ₂ τ₂' ≅
      prod.inverseAssociator _ _ _ ⋙ (arrowComp h₃ τ₃ τ₃').prod (𝟭 _) ⋙
        arrowComp h₁ τ₁ τ₁') := by
  have ha : objMap (p₃ ≫ α₃) t = a := (congrArg (objMap α₃) k₃).trans τ₃.fst_eq
  have ha' : objMap (p₃ ≫ α₃) t' = a' := (congrArg (objMap α₃) k₃').trans τ₃'.fst_eq
  have hT' := isPairSpan_homSpaceMapOfEq hT ha ha' k₀ k₀'
  rw [homSpaceMapOfEq_comp p₃ α₃ k₃ k₃' τ₃.fst_eq τ₃'.fst_eq] at hT'
  exact nonempty_spanComp_assoc _ _ _ _ hT'
    (homSpaceMapOfEq_square e₃₂ k₃ k₃' k₂ k₂' _ _ _ _)
    (homSpaceMapOfEq_square e₀₂ k₀ k₀' k₂ k₂' _ _ _ _)
    (homSpaceMapOfEq_square e₀₃ k₀ k₀' k₃ k₃' _ _ _ _)
    (homSpaceMapOfEq_square e₃₁ k₃ k₃' k₁ k₁' _ _ _ _)
    (homSpaceMapOfEq_square e₀₁ k₀ k₀' k₁ k₁' _ _ _ _)
    (homSpaceMapOfEq_square e₁₂ k₁ k₁' k₂ k₂' _ _ _ _)

section Unit

variable {L : NUpleSimplicialSpace.{v} (n + 2)}

/-- The categories of arrows of a contractible space are trivial, connected groupoids, and so is
the category of its objects. -/
theorem trivial_homSpace_of_contractible (hL : IsNFoldSegal L)
    (hw : ∀ K, IsWeakEquivalence ((toPoint L).app K)) (l l' : L.Obj) :
    (∀ w w' : hoCat (L.homSpace l l'), Subsingleton (w ⟶ w')) ∧
      (∀ w w' : hoCat (L.homSpace l l'), Nonempty (w ⟶ w')) ∧
        Nonempty (hoCat (L.homSpace l l')) ∧ IsCompleteNFoldSegal L := by
  let T : NUpleSimplicialSpace.{v} (n + 2) :=
    (Functor.const (Fin (n + 2) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{v})
  have hT : ∀ K, Nonempty (Limits.IsTerminal (T.obj K)) :=
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have hpt : IsCompleteNFoldSegal T :=
    ⟨isNFoldSegal_const_point, fun _ => kanComplex_stdSimplex_zero, satisfiesCSS_const_point⟩
  have hs : IsPairSpan (toPoint L) (toPoint L) := ⟨hL, hpt, hpt, fun K => by
    have hi : IsIso (lift (𝟙 (T.obj K)) (𝟙 (T.obj K))) :=
      ⟨fst _ _, lift_fst _ _, by
        ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have e : (lift (toPoint L) (toPoint L)).app K =
        (toPoint L).app K ≫ lift (𝟙 (T.obj K)) (𝟙 (T.obj K)) := by
      rw [comp_lift, Category.comp_id]
      rfl
    rw [e]
    exact (hw K).comp (@isWeakEquivalence_of_isIso _ _ _ hi)⟩
  have hH := nonempty_isTerminal_homSpace_obj T hT (objMap (toPoint L) l) (objMap (toPoint L) l')
  have : Subsingleton (hoCat (T.homSpace (objMap (toPoint L) l) (objMap (toPoint L) l'))) :=
    hoCat.subsingleton_of_isTerminal _ hH
  have : ∀ s t : hoCat (T.homSpace (objMap (toPoint L) l) (objMap (toPoint L) l')),
      Subsingleton (s ⟶ t) :=
    hoCat.subsingleton_hom_of_isTerminal _ hH
  have hE := (hs.homSpace l l').isEquivalence
  let G := Functor.prod' (hoCat.map (homSpaceMap (toPoint L) l l'))
    (hoCat.map (homSpaceMap (toPoint L) l l'))
  have hG : ∀ w w', Subsingleton (G.obj w ⟶ G.obj w') := fun w w' =>
    ⟨fun f g => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine ⟨fun w w' => ⟨fun f g => G.map_injective ((hG w w').elim _ _)⟩, fun w w' =>
    ⟨G.preimage (eqToHom (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))⟩, ?_,
    isCompleteNFoldSegal_apex hs⟩
  let c : (T.homSpace (objMap (toPoint L) l) (objMap (toPoint L) l')).Obj :=
    SSet.yonedaEquiv ((hH (op (zeroIndex (n + 1)))).some.from Δ[0])
  exact ⟨G.objPreimage (hoCat.mk c, hoCat.mk c)⟩

/-- In a contractible space every class of arrows is invertible. -/
theorem isIso_homMk_of_contractible (hL : IsNFoldSegal L)
    (hw : ∀ K, IsWeakEquivalence ((toPoint L).app K)) {l l' : L.Obj}
    (c : (L.homSpace l l').Obj) : IsIso (hoCat.homMk c) := by
  have key : ∀ l l' : L.Obj, Subsingleton (hoCat.mk l ⟶ hoCat.mk l') := fun l l' => by
    obtain ⟨h₁, h₂, -, hc⟩ := trivial_homSpace_of_contractible hL hw l l'
    refine ⟨fun f g => ?_⟩
    obtain ⟨p, rfl⟩ := hoCat.exists_homMk_eq hL.isSegalSpace_zeroSlice f
    obtain ⟨q, rfl⟩ := hoCat.exists_homMk_eq hL.isSegalSpace_zeroSlice g
    exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hc l l')
      ⟨(h₂ _ _).some, (h₂ _ _).some, (h₁ _ _).elim _ _, (h₁ _ _).elim _ _⟩)
  obtain ⟨-, -, ⟨d⟩, -⟩ := trivial_homSpace_of_contractible hL hw l' l
  exact ⟨hoCat.homMk d.as, (key _ _).elim _ _, (key _ _).elim _ _⟩

/-- **Unit**: if a section of the second and third legs has first leg through a contractible
space, an invertible arrow composes as a unit. -/
theorem exists_arrowComp_unit {α : P ⟶ A} {β γ : P ⟶ B} (h : IsPairSpan α β) (w : B ⟶ P)
    (l : B ⟶ L) (m : L ⟶ A) (hL : IsNFoldSegal L)
    (hw : ∀ K, IsWeakEquivalence ((toPoint L).app K)) (hα : w ≫ α = l ≫ m) (hβ : w ≫ β = 𝟙 B)
    (hγ : w ≫ γ = 𝟙 B) {c c' : B.Obj} (τ : SpanPoint α β γ a c c) (τ' : SpanPoint α β γ a' c' c')
    (e : τ.pt = objMap w c) (e' : τ'.pt = objMap w c') :
    ∃ k : (A.homSpace a a').Obj, IsIso (hoCat.homMk k) ∧
      Nonempty (Prod.sectR (hoCat.mk k) (hoCat (B.homSpace c c')) ⋙ arrowComp h τ τ' ≅ 𝟭 _) := by
  obtain ⟨_, ha, hb, hd⟩ := τ
  obtain ⟨_, ha', hb', hd'⟩ := τ'
  subst e e'
  subst ha ha'
  have hm : ∀ z : B.Obj, objMap m (objMap l z) = objMap α (objMap w z) := fun z =>
    congrArg (fun q => objMap q z) hα.symm
  let P₀ := hoCat.map (homSpaceMapOfEq l (rfl : objMap l c = _) (rfl : objMap l c' = _))
  let M := hoCat.map (homSpaceMapOfEq m (hm c) (hm c'))
  obtain ⟨h₁, h₂, ⟨q⟩, -⟩ := trivial_homSpace_of_contractible hL hw (objMap l c) (objMap l c')
  refine ⟨objMap (homSpaceMapOfEq m (hm c) (hm c')) q.as, ?_, ?_⟩
  · have := isIso_homMk_of_contractible hL hw q.as
    have key : ∀ {a a' : A.Obj} (ka : objMap m (objMap l c) = a)
        (ka' : objMap m (objMap l c') = a'),
        IsIso (hoCat.homMk (objMap (homSpaceMapOfEq m ka ka') q.as)) := by
      rintro _ _ rfl rfl
      exact hoCat.map_map_homMk m q.as ▸
        (inferInstance : IsIso ((hoCat.map m).map (hoCat.homMk q.as)))
    exact key _ _
  · let W := homSpaceMapOfEq w (rfl : objMap w c = _) (rfl : objMap w c' = _)
    have eid : ∀ (z : B ⟶ B) (hz : z = 𝟙 B) (hc : objMap z c = c) (hc' : objMap z c' = c'),
        hoCat.map (homSpaceMapOfEq z hc hc') = 𝟭 _ := by
      rintro _ rfl hc hc'
      rw [homSpaceMapOfEq_id, hoCat.map_id]
    have eβ := (hoCat.map_comp W (homSpaceMapOfEq β hb hb')).symm.trans ((congrArg hoCat.map
      (homSpaceMapOfEq_comp w β rfl rfl hb hb' hb hb').symm).trans (eid _ hβ _ _))
    have eγ := (hoCat.map_comp W (homSpaceMapOfEq γ hd hd')).symm.trans ((congrArg hoCat.map
      (homSpaceMapOfEq_comp w γ rfl rfl hd hd' hd hd').symm).trans (eid _ hγ _ _))
    have eα : hoCat.map W ⋙ hoCat.map (homSpaceMapOfEq α rfl rfl) = P₀ ⋙ M :=
      (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map (homSpaceMapOfEq_square hα rfl rfl rfl
        rfl rfl rfl (hm c) (hm c'))).trans (hoCat.map_comp _ _))
    let κ : P₀ ⋙ M ≅ (Functor.const _).obj (M.obj q) :=
      NatIso.ofComponents
        (fun v => M.mapIso ⟨(h₂ _ _).some, (h₂ _ _).some, (h₁ _ _).elim _ _, (h₁ _ _).elim _ _⟩)
        fun {v v'} f => by
          refine (M.map_comp _ _).symm.trans ((congrArg M.map ((h₁ _ _).elim _ _)).trans
            (Category.comp_id _).symm)
    exact ⟨spanUnitIso' (spanCompIso (isPairSpan_homSpaceMapOfEq h rfl rfl hb hb')
        (homSpaceMapOfEq γ hd hd')) (hoCat.map W) (eqToIso eβ) _ (eqToIso eα ≪≫ κ) (eqToIso eγ)⟩

end Unit

end Arrows

end HigherFusion

end
