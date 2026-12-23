import Canon.AlgebraicTopology.Spectrum.Global.Burnside

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace CategoryTheory.BurnsideSanity

/-- The empty finite `G`-set. -/
abbrev emptyGSet (G : Type) [Group G] : Action FintypeCat.{0} G :=
  Action.trivial G (FintypeCat.of PEmpty)

/-- The one-point finite `G`-set. -/
abbrev pointGSet (G : Type) [Group G] : Action FintypeCat.{0} G :=
  Action.trivial G (FintypeCat.of PUnit)

/-- The unique map `∅ → pt` of finite `G`-sets. -/
def emptyToPoint (G : Type) [Group G] : emptyGSet G ⟶ pointGSet G where
  hom := FintypeCat.homMk PEmpty.elim
  comm _ := by ext x; exact x.elim

/-- The finite group `Σ₂` as an object of `B`. -/
def permTwo : GlobalBurnsideCategory.{0} := ⟨Equiv.Perm (Fin 2)⟩

/-- `Fin 2` with `Σ₂` acting by permutation (a non-trivial action), as an object of
`B_{Σ₂}`. -/
def twoPointObject : BurnsideCategory.{0} (Equiv.Perm (Fin 2)) :=
  ⟨Action.FintypeCat.ofMulAction (Equiv.Perm (Fin 2)) (FintypeCat.of (Fin 2))⟩

/-- The 1-morphism `pt ← ∅ → pt` of `B_G`. -/
def emptyHom (G : Type) [Group G] :
    (⟨pointGSet G⟩ : BurnsideCategory.{0} G) ⟶ ⟨pointGSet G⟩ :=
  ⟨⟨emptyGSet G, emptyToPoint G, emptyToPoint G, trivial, trivial⟩⟩

/-- The empty span `X ← ∅ → Y`. -/
def emptySpan {G : Type} [Group G] (X Y : Action FintypeCat.{0} G) :
    Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y :=
  ⟨emptyGSet G, ⟨FintypeCat.homMk PEmpty.elim, fun _ => by ext x; exact x.elim⟩,
    ⟨FintypeCat.homMk PEmpty.elim, fun _ => by ext x; exact x.elim⟩, trivial, trivial⟩

/-- The span `pt ← pt → pt`. -/
def pointSpan (G : Type) [Group G] :
    Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ (pointGSet G) (pointGSet G) :=
  ⟨pointGSet G, 𝟙 _, 𝟙 _, trivial, trivial⟩

/-- `H` with `G × H` acting through left translation by the `H`-coordinate. -/
abbrev translationSet (G H : Type) [Group G] [Group H] [Finite H] :
    Action FintypeCat.{0} (G × H) :=
  letI : MulAction (G × H) H := MulAction.compHom H (MonoidHom.snd G H)
  haveI : Fintype H := Fintype.ofFinite H
  Action.FintypeCat.ofMulAction (G × H) (FintypeCat.of H)

/-- The identity bimodule of `Σ₂` in `B`. -/
abbrev permBimodule : Action FintypeCat.{0} (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :=
  GlobalBurnsideCategory.translationBimodule (Equiv.Perm (Fin 2))

/-- `σ ∈ Σ₂` as an element of `permBimodule`. -/
abbrev bim (σ : Equiv.Perm (Fin 2)) : permBimodule.V := σ

/-- The class `[σ, τ]` in `permBimodule ×_{Σ₂} permBimodule`. -/
abbrev bal (σ τ : Equiv.Perm (Fin 2)) :
    (GlobalBurnsideCategory.balancedProduct permBimodule permBimodule).V :=
  _root_.Quotient.mk (GlobalBurnsideCategory.balancedSetoid permBimodule permBimodule)
    (bim σ, bim τ)

/-- The vertex at `X` of the nerve of the core of the category of finite `G`-sets. -/
abbrev vert {G : Type} [Group G] (X : Action FintypeCat.{0} G) :
    (nerve (Core (Action FintypeCat.{0} G))).obj (Opposite.op (SimplexCategory.mk 0)) :=
  ComposableArrows.mk₀ ⟨X⟩

/-- The transposition of `Σ₂`. -/
abbrev swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The unique map of finite sets to the one-point `1`-set. -/
def toPointGSet (A : Action FintypeCat.{0} Unit) : A ⟶ pointGSet Unit where
  hom := FintypeCat.homMk fun _ => PUnit.unit
  comm _ := rfl

section SpanHelpers

variable {C : Type*} [Category C] {c c' c'' : C}

/-- A binary cofan of spans whose apices form a coproduct is a coproduct. -/
def spanCofanIsColimit {S T U : Span (⊤ : MorphismProperty C) ⊤ c c'} (i : S ⟶ U)
    (j : T ⟶ U) (h : IsColimit (BinaryCofan.mk i.hom j.hom)) : IsColimit (BinaryCofan.mk i j) :=
  BinaryCofan.IsColimit.mk _
    (fun {V} f g =>
      let d : U.apex ⟶ V.apex := h.desc (BinaryCofan.mk f.hom g.hom)
      have hf : i.hom ≫ d = f.hom := h.fac (BinaryCofan.mk f.hom g.hom) ⟨.left⟩
      have hg : j.hom ≫ d = g.hom := h.fac (BinaryCofan.mk f.hom g.hom) ⟨.right⟩
      ⟨d,
        BinaryCofan.IsColimit.hom_ext h
          (show i.hom ≫ d ≫ V.l = i.hom ≫ U.l by rw [reassoc_of% hf, f.hom_l, i.hom_l])
          (show j.hom ≫ d ≫ V.l = j.hom ≫ U.l by rw [reassoc_of% hg, g.hom_l, j.hom_l]),
        BinaryCofan.IsColimit.hom_ext h
          (show i.hom ≫ d ≫ V.r = i.hom ≫ U.r by rw [reassoc_of% hf, f.hom_r, i.hom_r])
          (show j.hom ≫ d ≫ V.r = j.hom ≫ U.r by rw [reassoc_of% hg, g.hom_r, j.hom_r])⟩)
    (fun f g => Span.hom_ext (h.fac (BinaryCofan.mk f.hom g.hom) ⟨.left⟩))
    (fun f g => Span.hom_ext (h.fac (BinaryCofan.mk f.hom g.hom) ⟨.right⟩))
    (fun f g m h₁ h₂ => Span.hom_ext (BinaryCofan.IsColimit.hom_ext h
      ((congrArg Span.Hom.hom h₁).trans (h.fac (BinaryCofan.mk f.hom g.hom) ⟨.left⟩).symm)
      ((congrArg Span.Hom.hom h₂).trans (h.fac (BinaryCofan.mk f.hom g.hom) ⟨.right⟩).symm)))

variable [HasBinaryCoproducts C]

/-- The span `c ← A ⨿ B → c'` with the apex coprojections. -/
abbrev sumSpan (S T : Span (⊤ : MorphismProperty C) ⊤ c c') :
    Span (⊤ : MorphismProperty C) ⊤ c c' :=
  ⟨S.apex ⨿ T.apex, coprod.desc S.l T.l, coprod.desc S.r T.r, trivial, trivial⟩

/-- The coprojection `S ⟶ sumSpan S T`. -/
def sumInl (S T : Span (⊤ : MorphismProperty C) ⊤ c c') : S ⟶ sumSpan S T :=
  ⟨coprod.inl, coprod.inl_desc _ _, coprod.inl_desc _ _⟩

/-- The coprojection `T ⟶ sumSpan S T`. -/
def sumInr (S T : Span (⊤ : MorphismProperty C) ⊤ c c') : T ⟶ sumSpan S T :=
  ⟨coprod.inr, coprod.inr_desc _ _, coprod.inr_desc _ _⟩

/-- The apices of the coproduct `S ⨿ T` of spans form a coproduct. -/
def apexCoprodIsColimit (S T : Span (⊤ : MorphismProperty C) ⊤ c c') :
    IsColimit (BinaryCofan.mk (coprod.inl : S ⟶ S ⨿ T).hom (coprod.inr : T ⟶ S ⨿ T).hom) :=
  let e : S ⨿ T ≅ sumSpan S T := (coprodIsCoprod S T).coconePointUniqueUpToIso
    (spanCofanIsColimit (sumInl S T) (sumInr S T) (coprodIsCoprod S.apex T.apex))
  have hl : (coprod.inl : S ⟶ S ⨿ T) ≫ e.hom = sumInl S T :=
    (coprodIsCoprod S T).comp_coconePointUniqueUpToIso_hom _ ⟨.left⟩
  have hr : (coprod.inr : T ⟶ S ⨿ T) ≫ e.hom = sumInr S T :=
    (coprodIsCoprod S T).comp_coconePointUniqueUpToIso_hom _ ⟨.right⟩
  have hl' : sumInl S T ≫ e.inv = coprod.inl := by rw [← hl, Category.assoc, e.hom_inv_id,
    Category.comp_id]
  have hr' : sumInr S T ≫ e.inv = coprod.inr := by rw [← hr, Category.assoc, e.hom_inv_id,
    Category.comp_id]
  BinaryCofan.IsColimit.mk _ (fun {Z} (f : S.apex ⟶ Z) g => e.hom.hom ≫ coprod.desc f g)
    (fun {Z} f g => show (coprod.inl : S ⟶ S ⨿ T).hom ≫ e.hom.hom ≫ coprod.desc f g = f by
      rw [← Category.assoc, ← Span.comp_hom, hl]; exact coprod.inl_desc f g)
    (fun {Z} f g => show (coprod.inr : T ⟶ S ⨿ T).hom ≫ e.hom.hom ≫ coprod.desc f g = g by
      rw [← Category.assoc, ← Span.comp_hom, hr]; exact coprod.inr_desc f g)
    (fun {Z} f g (m : (S ⨿ T).apex ⟶ Z) (h₁ : (coprod.inl : S ⟶ S ⨿ T).hom ≫ m = f)
        (h₂ : (coprod.inr : T ⟶ S ⨿ T).hom ≫ m = g) => by
      have hm : m = e.hom.hom ≫ e.inv.hom ≫ m := by
        rw [← Category.assoc, ← Span.comp_hom, e.hom_inv_id, Span.id_hom, Category.id_comp]
      rw [hm]
      congr 1
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← h₁]
        change (sumInl S T).hom ≫ e.inv.hom ≫ m = _
        rw [← Category.assoc, ← Span.comp_hom, hl']
      · rw [coprod.inr_desc, ← h₂]
        change (sumInr S T).hom ≫ e.inv.hom ≫ m = _
        rw [← Category.assoc, ← Span.comp_hom, hr'])

/-- A span whose apex is initial is initial. -/
def spanIsInitialOfApex {S : Span (⊤ : MorphismProperty C) ⊤ c c'} (h : IsInitial S.apex) :
    IsInitial S :=
  IsInitial.ofUniqueHom (fun U => ⟨h.to U.apex, h.hom_ext _ _, h.hom_ext _ _⟩)
    (fun _ _ => Span.hom_ext (h.hom_ext _ _))

variable [HasPullbacks C]

set_option backward.isDefEq.respectTransparency false in
/-- `S.comp T ⟶ U.comp T` induced by a map of spans `S ⟶ U`. -/
def compMapLeft {S U : Span (⊤ : MorphismProperty C) ⊤ c c'} (i : S ⟶ U)
    (T : Span (⊤ : MorphismProperty C) ⊤ c' c'') : S.comp T ⟶ U.comp T :=
  ⟨pullback.map S.r T.l U.r T.l i.hom (𝟙 _) (𝟙 _) (by simp) (by simp),
    by simp [pullback.map], by simp [pullback.map]⟩

set_option backward.isDefEq.respectTransparency false in
/-- `S.comp T ⟶ S.comp U` induced by a map of spans `T ⟶ U`. -/
def compMapRight (S : Span (⊤ : MorphismProperty C) ⊤ c c')
    {T U : Span (⊤ : MorphismProperty C) ⊤ c' c''} (i : T ⟶ U) : S.comp T ⟶ S.comp U :=
  ⟨pullback.map S.r T.l S.r U.l (𝟙 _) i.hom (𝟙 _) (by simp) (by simp),
    by simp [pullback.map], by simp [pullback.map]⟩

variable [FinitaryExtensive C]

set_option backward.isDefEq.respectTransparency false in
/-- Composition on the right with `T` carries a coproduct of apices to one. -/
def compLeftCofanIsColimit {S S' U : Span (⊤ : MorphismProperty C) ⊤ c c'} (i : S ⟶ U)
    (j : S' ⟶ U) (h : IsColimit (BinaryCofan.mk i.hom j.hom))
    (T : Span (⊤ : MorphismProperty C) ⊤ c' c'') :
    IsColimit (BinaryCofan.mk (compMapLeft i T).hom (compMapLeft j T).hom) :=
  ((FinitaryExtensive.vanKampen _ h).isUniversal (BinaryCofan.mk _ _)
    (mapPair (pullback.fst S.r T.l) (pullback.fst S'.r T.l)) (pullback.fst U.r T.l)
    (by ext ⟨⟨⟩⟩ <;> simp [compMapLeft, pullback.map]) (.of_discrete _) (by
      rintro ⟨⟨⟩⟩
      · refine IsPullback.of_right ?_ (by simp [compMapLeft, pullback.map])
          (IsPullback.of_hasPullback U.r T.l).flip
        simpa [compMapLeft, pullback.map] using (IsPullback.of_hasPullback S.r T.l).flip
      · refine IsPullback.of_right ?_ (by simp [compMapLeft, pullback.map])
          (IsPullback.of_hasPullback U.r T.l).flip
        simpa [compMapLeft, pullback.map] using (IsPullback.of_hasPullback S'.r T.l).flip)).some

set_option backward.isDefEq.respectTransparency false in
/-- Composition on the left with `S` carries a coproduct of apices to one. -/
def compRightCofanIsColimit (S : Span (⊤ : MorphismProperty C) ⊤ c c')
    {T T' U : Span (⊤ : MorphismProperty C) ⊤ c' c''} (i : T ⟶ U) (j : T' ⟶ U)
    (h : IsColimit (BinaryCofan.mk i.hom j.hom)) :
    IsColimit (BinaryCofan.mk (compMapRight S i).hom (compMapRight S j).hom) :=
  ((FinitaryExtensive.vanKampen _ h).isUniversal (BinaryCofan.mk _ _)
    (mapPair (pullback.snd S.r T.l) (pullback.snd S.r T'.l)) (pullback.snd S.r U.l)
    (by ext ⟨⟨⟩⟩ <;> simp [compMapRight, pullback.map]) (.of_discrete _) (by
      rintro ⟨⟨⟩⟩
      · refine IsPullback.of_right ?_ (by simp [compMapRight, pullback.map])
          (IsPullback.of_hasPullback S.r U.l)
        simpa [compMapRight, pullback.map] using IsPullback.of_hasPullback S.r T.l
      · refine IsPullback.of_right ?_ (by simp [compMapRight, pullback.map])
          (IsPullback.of_hasPullback S.r U.l)
        simpa [compMapRight, pullback.map] using IsPullback.of_hasPullback S.r T'.l)).some

end SpanHelpers

/-- The map `∅ → pt` of finite `G`-sets is not an isomorphism. -/
theorem emptyToPoint_not_isIso (G : Type) [Group G] : ¬ IsIso (emptyToPoint G) := by
  intro _
  exact PEmpty.elim ((inv (emptyToPoint G)).hom (PUnit.unit : PUnit))

/-- `Σ₂` is not the trivial group: the transposition is not the identity. -/
theorem swap_ne_one : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
  intro h
  have := congrArg (· 0) h
  simp at this

/-- Finite `G`-sets form a finitary extensive category (finite coproducts are disjoint and
stable under pullback), transported from `Type` along the forgetful functor. -/
theorem finitaryExtensive_action (G : Type) [Group G] :
    FinitaryExtensive (Action FintypeCat.{0} G) :=
  have : (Action.forget FintypeCat.{0} G).ReflectsIsomorphisms :=
    ⟨fun f hf => by
      have : IsIso f.hom := hf
      exact Action.isIso_of_hom_isIso f⟩
  finitaryExtensive_of_preserves_and_reflects_isomorphism
    (Action.forget FintypeCat.{0} G ⋙ FintypeCat.incl)

/-- The transposition of `Σ₂` is its own inverse. -/
theorem swapTwo_inv : swapTwo⁻¹ = swapTwo := Equiv.swap_inv _ _

/-- Maps of `1`-sets into the point agree. -/
theorem hom_pointGSet_ext {A : Action FintypeCat.{0} Unit} (f g : A ⟶ pointGSet Unit) : f = g :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ => rfl)

/-- The action of the trivial group is trivial. -/
theorem ρ_unit (A : Action FintypeCat.{0} Unit) (u : Unit) : A.ρ u = 𝟙 A.V := by
  rw [show u = 1 from rfl, map_one]
  rfl

/-- Every element of `Σ₂` commutes with the transposition. -/
theorem mul_swapTwo_comm (a : Equiv.Perm (Fin 2)) : a * swapTwo = swapTwo * a := by
  revert a
  decide

/-- Spans `pt ← A → pt` of `1`-sets are finite sets `A`. -/
def trivialSpanEquivalence :
    Span (⊤ : MorphismProperty (Action FintypeCat.{0} Unit)) ⊤ (pointGSet Unit)
      (pointGSet Unit) ≌ FintypeCat.{0} :=
  Equivalence.mk
    { obj S := S.apex.V
      map f := f.hom.hom }
    { obj A := ⟨Action.trivial Unit A, toPointGSet _, toPointGSet _, trivial, trivial⟩
      map g := ⟨⟨g, fun _ => rfl⟩, hom_pointGSet_ext _ _, hom_pointGSet_ext _ _⟩ }
    (NatIso.ofComponents
      (fun S => Span.mkIso (Action.mkIso (Iso.refl S.apex.V) fun u => by
          rw [ρ_unit]
          rfl)
        (hom_pointGSet_ext _ _) (hom_pointGSet_ext _ _))
      fun _ => Span.hom_ext (Action.hom_ext _ _ rfl))
    (NatIso.ofComponents (fun A => Iso.refl _) fun _ => rfl)

/-- Right translation by the transposition, an automorphism of the identity bimodule of
`Σ₂` (`Σ₂` is abelian). -/
def swapIso : permBimodule ≅ permBimodule :=
  Action.mkIso (FintypeCat.equivEquivIso
      (Equiv.mulRight swapTwo : Equiv.Perm (Fin 2) ≃ Equiv.Perm (Fin 2))) fun a => by
    ext x
    change a.1 * (show Equiv.Perm (Fin 2) from x) * a.2⁻¹ * swapTwo =
      a.1 * ((show Equiv.Perm (Fin 2) from x) * swapTwo) * a.2⁻¹
    rw [mul_assoc, mul_swapTwo_comm, ← mul_assoc, mul_assoc a.1]

/-- The 2-morphism `𝟙 Σ₂ ⟶ 𝟙 Σ₂` of `B` given by right translation by the
transposition. -/
def swapCell : 𝟙 permTwo ⟶ 𝟙 permTwo :=
  ⟨ObjectProperty.isoMk _ swapIso⟩

/-- For the trivial group, the hom-groupoid `pt → pt` of `B_1` is the groupoid of finite
sets. -/
theorem BurnsideCategory.burnside_trivial_hom_point :
    Nonempty (BurnsideCategory.Hom (⟨pointGSet Unit⟩ : BurnsideCategory.{0} Unit)
      ⟨pointGSet Unit⟩ ≌ Core FintypeCat.{0}) :=
  ⟨trivialSpanEquivalence.core⟩

/-- Every 2-morphism of `B_G` is invertible: `B_G` is a (2,1)-category. -/
theorem BurnsideCategory.twoCell_isIso (G : Type) [Group G] (X Y : BurnsideCategory.{0} G)
    {S T : BurnsideCategory.Hom X Y} (f : S ⟶ T) : IsIso f :=
  inferInstance

/-- The span `pt ← ∅ → pt` is a 1-morphism of `B_G` whose left leg is not an isomorphism: the
1-morphisms are spans, not maps. -/
theorem BurnsideCategory.exists_hom_left_not_isIso (G : Type) [Group G] :
    ∃ S : BurnsideCategory.Hom (⟨pointGSet G⟩ : BurnsideCategory.{0} G) ⟨pointGSet G⟩,
      ¬ IsIso S.of.l :=
  ⟨⟨⟨emptyGSet G, emptyToPoint G, emptyToPoint G, trivial, trivial⟩⟩,
    emptyToPoint_not_isIso G⟩

/-- The unit of the symmetric monoidal structure on spans is the empty span, an initial object:
the enrichment is by coproduct, not product. -/
theorem Span.tensorUnit_isInitial (G : Type) [Group G] (X Y : Action FintypeCat.{0} G) :
    Nonempty
      (IsInitial (𝟙_ (Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y))) :=
  ⟨initialIsInitial⟩

/-- A map of spans that is not an isomorphism is not a 2-morphism of `B_G`: the empty span and
the point span `pt ← pt → pt` are related by a map of spans but are not isomorphic in the
hom-groupoid. -/
theorem BurnsideCategory.not_all_span_maps_are_twoCells (G : Type) [Group G] :
    Nonempty (emptySpan (pointGSet G) (pointGSet G) ⟶ pointSpan G) ∧
      IsEmpty ((⟨emptySpan (pointGSet G) (pointGSet G)⟩ :
          BurnsideCategory.Hom (G := G) ⟨pointGSet G⟩ ⟨pointGSet G⟩) ⟶
        (⟨pointSpan G⟩ :
          BurnsideCategory.Hom (G := G) ⟨pointGSet G⟩ ⟨pointGSet G⟩)) := by
  refine ⟨⟨⟨emptyToPoint G, by ext x; exact PEmpty.elim x,
    by ext x; exact PEmpty.elim x⟩⟩, ⟨fun f => ?_⟩⟩
  exact PEmpty.elim (ConcreteCategory.hom f.iso.inv.hom.hom PUnit.unit)

/-- The classes of `B_G` are `(⊤, ⊤)`: the non-invertible map `∅ → pt` is both a horizontal
and a vertical map, so the legs of a span are arbitrary. -/
theorem BurnsideCategory.correspondenceClasses_emptyToPoint (G : Type) [Group G] :
    (BurnsideCategory.correspondenceClasses G).horiz (emptyToPoint G) ∧
      (BurnsideCategory.correspondenceClasses G).vert (emptyToPoint G) :=
  ⟨trivial, trivial⟩

/-- Composition in `B_G` is the fibre product of spans: composing `pt ← ∅ → pt` with the
identity 1-morphism gives a span with empty apex. -/
theorem BurnsideCategory.emptyHom_comp_id_apex_isEmpty (G : Type) [Group G] :
    IsEmpty (emptyHom G ≫ 𝟙 _).of.apex.V :=
  ⟨fun x => PEmpty.elim (ConcreteCategory.hom
    (pullback.fst _ _ : (emptyHom G ≫ 𝟙 _).of.apex ⟶ emptyGSet G).hom x)⟩

section Enrichment

variable (G : Type) [Group G] {X Y Z : Action FintypeCat.{0} G}

/-- Composition in `B_G` distributes over `⊔` in the first variable, up to isomorphism. -/
theorem BurnsideCategory.tensor_comp_iso
    (S S' : Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y)
    (T : Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ Y Z) :
    Nonempty ((S ⊗ S').comp T ≅ S.comp T ⊗ S'.comp T) :=
  have := finitaryExtensive_action G
  ⟨((coprodIsCoprod (S.comp T) (S'.comp T)).coconePointUniqueUpToIso
    (spanCofanIsColimit _ _ (compLeftCofanIsColimit _ _ (apexCoprodIsColimit S S') T))).symm⟩

/-- Composition in `B_G` distributes over `⊔` in the second variable, up to isomorphism. -/
theorem BurnsideCategory.comp_tensor_iso
    (S : Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y)
    (T T' : Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ Y Z) :
    Nonempty (S.comp (T ⊗ T') ≅ S.comp T ⊗ S.comp T') :=
  have := finitaryExtensive_action G
  ⟨((coprodIsCoprod (S.comp T) (S.comp T')).coconePointUniqueUpToIso
    (spanCofanIsColimit _ _ (compRightCofanIsColimit S _ _ (apexCoprodIsColimit T T')))).symm⟩

/-- The `⊔`-unit (the empty span) is absorbing for composition on the left. -/
theorem BurnsideCategory.tensorUnit_comp_iso
    (T : Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ Y Z) :
    Nonempty ((𝟙_ (Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y)).comp T ≅
      𝟙_ _) :=
  have := finitaryExtensive_action G
  have h₀ :
      IsInitial (𝟙_ (Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y)).apex :=
    IsInitial.ofStrict (initial.to (⟨⊥_ _, initial.to X, initial.to Y, trivial, trivial⟩ :
      Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y)).hom initialIsInitial
  ⟨(spanIsInitialOfApex (IsInitial.ofStrict (pullback.fst _ _) h₀)).uniqueUpToIso
    initialIsInitial⟩

/-- The `⊔`-unit (the empty span) is absorbing for composition on the right. -/
theorem BurnsideCategory.comp_tensorUnit_iso
    (S : Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ X Y) :
    Nonempty (S.comp (𝟙_ (Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ Y Z)) ≅
      𝟙_ _) :=
  have := finitaryExtensive_action G
  have h₀ :
      IsInitial (𝟙_ (Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ Y Z)).apex :=
    IsInitial.ofStrict (initial.to (⟨⊥_ _, initial.to Y, initial.to Z, trivial, trivial⟩ :
      Span (⊤ : MorphismProperty (Action FintypeCat.{0} G)) ⊤ Y Z)).hom initialIsInitial
  ⟨(spanIsInitialOfApex (IsInitial.ofStrict (pullback.snd _ _) h₀)).uniqueUpToIso
    initialIsInitial⟩

end Enrichment

/-- The one-point `(Σ₂ × 1)`-set is a 1-morphism `Σ₂ → 1` of `B`: freeness is asked of the
target group only. -/
theorem GlobalBurnsideCategory.isTargetFree_point_trivialTarget :
    GlobalBurnsideCategory.IsTargetFree (pointGSet (Equiv.Perm (Fin 2) × Unit)) :=
  fun _ _ _ => rfl

/-- The one-point `(1 × Σ₂)`-set is not a 1-morphism `1 → Σ₂` of `B`: `Σ₂` does not act
freely. -/
theorem GlobalBurnsideCategory.not_isTargetFree_point :
    ¬ GlobalBurnsideCategory.IsTargetFree (pointGSet (Unit × Equiv.Perm (Fin 2))) :=
  fun h => swap_ne_one (h (Equiv.swap 0 1) PUnit.unit rfl)

/-- `H` with `G` acting trivially and `H` by left translation is a 1-morphism `G → H` of `B`:
a free `H`-set with a compatible `G`-action. -/
theorem GlobalBurnsideCategory.translationSet_isTargetFree (G H : Type) [Group G] [Group H]
    [Finite H] : GlobalBurnsideCategory.IsTargetFree (translationSet G H) := by
  intro h x hx
  let y : H := x
  have hx' : h * y = y := hx
  exact mul_right_cancel (hx'.trans (one_mul y).symm)

/-- The sum of two 1-morphisms `G → H` of `B` is a 1-morphism: `H`-freeness is closed under
binary coproducts (here of two translation sets). -/
theorem GlobalBurnsideCategory.isTargetFree_coprod_translationSet (G H : Type) [Group G]
    [Group H] [Finite H] :
    GlobalBurnsideCategory.IsTargetFree (translationSet G H ⨿ translationSet G H) :=
  ObjectProperty.prop_colimit _ _ fun j => by
    rcases j with ⟨⟨⟩⟩ <;> exact GlobalBurnsideCategory.translationSet_isTargetFree G H

/-- The relation of the balanced product identifies `(1, σ)` with `(σ, 1)` in
`Σ₂ ×_{Σ₂} Σ₂` (via `h = σ`). -/
theorem GlobalBurnsideCategory.balancedSetoid_one_swap :
    (GlobalBurnsideCategory.balancedSetoid permBimodule permBimodule).r (bim 1, bim swapTwo)
      (bim swapTwo, bim 1) := by
  refine ⟨swapTwo, _root_.Prod.ext ?_ ?_⟩
  · change swapTwo = 1 * 1 * swapTwo⁻¹
    rw [swapTwo_inv, one_mul, one_mul]
  · change 1 = swapTwo * swapTwo * 1⁻¹
    simp [swapTwo]

/-- `Σ₂` acts on the balanced product `Σ₂ ×_{Σ₂} Σ₂` through its left factor:
`(σ, 1) [1, 1] = [σ, 1]`. -/
theorem GlobalBurnsideCategory.balancedProduct_smul_bal :
    ((swapTwo, 1) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) • bal 1 1 = bal swapTwo 1 := by
  refine congrArg (_root_.Quotient.mk _) (_root_.Prod.ext ?_ ?_)
  · change swapTwo * 1 * 1⁻¹ = swapTwo
    simp
  · change (1 : Equiv.Perm (Fin 2)) * 1 * 1⁻¹ = 1
    simp

/-- The identity bimodule is `Σ₂` with left translation: `(σ, 1) · 1 = σ`. -/
theorem GlobalBurnsideCategory.translationBimodule_smul_swap :
    ((swapTwo, 1) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) • bim 1 = bim swapTwo := by
  change swapTwo * 1 * 1⁻¹ = swapTwo
  simp

/-- The associator of `B` sends `[[1, σ], 1]` to `[1, [σ, 1]]`. -/
theorem GlobalBurnsideCategory.associator_apply :
    ConcreteCategory.hom (GlobalBurnsideCategory.associator (𝟙 permTwo) (𝟙 permTwo)
      (𝟙 permTwo)).hom.iso.hom.hom.hom (_root_.Quotient.mk _ (bal 1 swapTwo, bim 1)) =
        _root_.Quotient.mk _ (bim 1, bal swapTwo 1) :=
  rfl

/-- The left unitor of `B` sends `[σ, 1] ∈ Σ₂ ×_{Σ₂} Σ₂` to `σ`. -/
theorem GlobalBurnsideCategory.leftUnitor_apply :
    ConcreteCategory.hom (GlobalBurnsideCategory.leftUnitor (𝟙 permTwo)).hom.iso.hom.hom.hom
      (bal swapTwo 1) = bim swapTwo :=
  (rfl : _ = ((swapTwo, 1) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) • bim 1).trans
    GlobalBurnsideCategory.translationBimodule_smul_swap

/-- The right unitor of `B` sends `[1, σ] ∈ Σ₂ ×_{Σ₂} Σ₂` to `σ`. -/
theorem GlobalBurnsideCategory.rightUnitor_apply :
    ConcreteCategory.hom (GlobalBurnsideCategory.rightUnitor (𝟙 permTwo)).hom.iso.hom.hom.hom
      (bal 1 swapTwo) = bim swapTwo := by
  refine (rfl : _ =
    ((1, swapTwo⁻¹) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) • bim 1).trans ?_
  change 1 * 1 * swapTwo⁻¹⁻¹ = swapTwo
  simp

/-- Left whiskering by `𝟙 Σ₂` of the 2-cell `x ↦ x σ` sends `[1, 1]` to `[1, σ]`. -/
theorem GlobalBurnsideCategory.whiskerLeft_apply :
    ConcreteCategory.hom
      (GlobalBurnsideCategory.whiskerLeft (𝟙 permTwo) swapCell).iso.hom.hom.hom (bal 1 1) =
        bal 1 swapTwo :=
  congrArg (_root_.Quotient.mk _) (_root_.Prod.ext rfl
    (show (1 : Equiv.Perm (Fin 2)) * swapTwo = swapTwo from one_mul swapTwo))

/-- Right whiskering by `𝟙 Σ₂` of the 2-cell `x ↦ x σ` sends `[1, 1]` to `[σ, 1]`. -/
theorem GlobalBurnsideCategory.whiskerRight_apply :
    ConcreteCategory.hom
      (GlobalBurnsideCategory.whiskerRight swapCell (𝟙 permTwo)).iso.hom.hom.hom (bal 1 1) =
        bal swapTwo 1 :=
  congrArg (_root_.Quotient.mk _) (_root_.Prod.ext
    (show (1 : Equiv.Perm (Fin 2)) * swapTwo = swapTwo from one_mul swapTwo) rfl)

/-- Whiskering in the bicategory `B` is not trivial: `𝟙 Σ₂ ◁ (x ↦ x σ)` is not the
identity 2-cell of `Σ₂ ×_{Σ₂} Σ₂`. -/
theorem GlobalBurnsideCategory.whiskerLeft_swapCell_ne_id :
    Bicategory.whiskerLeft (𝟙 permTwo) swapCell ≠ 𝟙 (𝟙 permTwo ≫ 𝟙 permTwo) := by
  intro h
  have e := congrArg (fun θ : 𝟙 permTwo ≫ 𝟙 permTwo ⟶ 𝟙 permTwo ≫ 𝟙 permTwo =>
    ConcreteCategory.hom θ.iso.hom.hom.hom (bal 1 1)) h
  change bal 1 (1 * swapTwo) = bal 1 1 at e
  obtain ⟨k, hk⟩ := _root_.Quotient.exact e
  have h₁ := congrArg _root_.Prod.fst hk
  have h₂ := congrArg _root_.Prod.snd hk
  change (1 : Equiv.Perm (Fin 2)) = 1 * 1 * k⁻¹ at h₁
  change (1 : Equiv.Perm (Fin 2)) = k * (1 * swapTwo) * 1⁻¹ at h₂
  rw [one_mul, one_mul, eq_comm, inv_eq_one] at h₁
  subst h₁
  rw [one_mul, one_mul, inv_one, mul_one] at h₂
  exact swap_ne_one h₂.symm

/-- The span `pt ← ∅ → pt` (point and empty set written out) is a 1-morphism of `B_G` whose
left leg is not an isomorphism: the 1-morphisms are spans, not maps.
Catches: a hom-groupoid of spans whose left leg is invertible.
Catalogue: ht-con-burnside-category-2. -/
theorem BurnsideCategory.exists_hom_left_not_isIso_explicit (G : Type) [Group G] :
    ∃ S : BurnsideCategory.Hom
        (⟨Action.trivial G (FintypeCat.of PUnit)⟩ : BurnsideCategory.{0} G)
        ⟨Action.trivial G (FintypeCat.of PUnit)⟩,
      ¬ IsIso S.of.l :=
  ⟨⟨⟨emptyGSet G, emptyToPoint G, emptyToPoint G, trivial, trivial⟩⟩,
    emptyToPoint_not_isIso G⟩

/-- The one-point `(Σ₂ × 1)`-set (written out) is a 1-morphism `Σ₂ → 1` of `B`: freeness is
asked of the target group only.
Catches: freeness asked of the source group.
Catalogue: ht-con-global-burnside-category. -/
theorem GlobalBurnsideCategory.isTargetFree_trivial_permSource :
    GlobalBurnsideCategory.IsTargetFree
      (Action.trivial (Equiv.Perm (Fin 2) × Unit) (FintypeCat.of PUnit)) :=
  fun _ _ _ => rfl

/-- The one-point `(1 × Σ₂)`-set (written out) is not a 1-morphism `1 → Σ₂` of `B`: `Σ₂` does
not act freely on it.
Catches: freeness dropped.
Catalogue: ht-con-global-burnside-category. -/
theorem GlobalBurnsideCategory.not_isTargetFree_trivial_permTarget :
    ¬ GlobalBurnsideCategory.IsTargetFree
      (Action.trivial (Unit × Equiv.Perm (Fin 2)) (FintypeCat.of PUnit)) :=
  fun h => swap_ne_one (h (Equiv.swap 0 1) PUnit.unit rfl)

/-- Right translation by the transposition, an automorphism of the `(1 × Σ₂)`-set `Σ₂`
with left translation (left and right translations commute). -/
def translationSetSwap :
    translationSet Unit (Equiv.Perm (Fin 2)) ≅ translationSet Unit (Equiv.Perm (Fin 2)) :=
  Action.mkIso (FintypeCat.equivEquivIso
      (Equiv.mulRight swapTwo : Equiv.Perm (Fin 2) ≃ Equiv.Perm (Fin 2))) fun a => by
    ext x
    change a.2 * (show Equiv.Perm (Fin 2) from x) * swapTwo =
      a.2 * ((show Equiv.Perm (Fin 2) from x) * swapTwo)
    rw [mul_assoc]

/-- The unit of `⊔` on the hom-groupoid `1 ⟶ Σ₂` of `B` (objects written out) is the empty
`(1 × Σ₂)`-set: the hom-groupoid is monoidal under coproduct, not product.
Catalogue: ht-con-global-burnside-category. -/
theorem GlobalBurnsideCategory.homGroupoid_tensorUnit_isEmpty :
    IsEmpty (𝟙_ ((⟨Unit⟩ : GlobalBurnsideCategory.{0}) ⟶
      ⟨Equiv.Perm (Fin 2)⟩)).of.obj.V :=
  ⟨fun x => PEmpty.elim (ConcreteCategory.hom
    (initial.to (⟨Action.trivial (Unit × Equiv.Perm (Fin 2))
      (FintypeCat.of PEmpty), fun _ y _ => PEmpty.elim y⟩ :
        (GlobalBurnsideCategory.IsTargetFree (G := Unit)
          (H := Equiv.Perm (Fin 2))).FullSubcategory)).hom.hom x)⟩

/-- The symmetry of `⊔` on the hom-groupoid `1 ⟶ Σ₂` of `B` (objects written out) is not always
the identity: on `X ⊔ X` for `X = Σ₂` it exchanges the two summands.
Catalogue: ht-con-global-burnside-category. -/
theorem GlobalBurnsideCategory.homGroupoid_braiding_ne_id :
    ∃ X : (⟨Unit⟩ : GlobalBurnsideCategory.{0}) ⟶ ⟨Equiv.Perm (Fin 2)⟩,
      (β_ X X).hom ≠ 𝟙 (X ⊗ X) := by
  refine ⟨⟨⟨translationSet Unit (Equiv.Perm (Fin 2)),
    GlobalBurnsideCategory.translationSet_isTargetFree Unit (Equiv.Perm (Fin 2))⟩⟩,
    fun h => ?_⟩
  let X : (GlobalBurnsideCategory.IsTargetFree (G := Unit)
      (H := Equiv.Perm (Fin 2))).FullSubcategory :=
    ⟨translationSet Unit (Equiv.Perm (Fin 2)),
      GlobalBurnsideCategory.translationSet_isTargetFree Unit (Equiv.Perm (Fin 2))⟩
  let s : X ⟶ X := (ObjectProperty.isoMk _ translationSetSwap).hom
  have h₁ : (β_ X X).hom = 𝟙 (X ⨿ X) :=
    congrArg (fun θ => CoreHom.iso θ |>.hom) h
  have h₂ : (coprod.inl : X ⟶ X ⨿ X) = coprod.inr :=
    (Category.comp_id _).symm.trans
      ((congrArg (fun φ => (coprod.inl : X ⟶ X ⨿ X) ≫ φ) h₁).symm.trans
        (coprod.inl_desc _ _))
  have h₃ : 𝟙 X = s :=
    (coprod.inl_desc (𝟙 X) s).symm.trans
      ((congrArg (fun φ => φ ≫ coprod.desc (𝟙 X) s) h₂).trans (coprod.inr_desc _ _))
  have e := ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.hom) h₃)
    (show (translationSet Unit (Equiv.Perm (Fin 2))).V from (1 : Equiv.Perm (Fin 2)))
  change (1 : Equiv.Perm (Fin 2)) = 1 * swapTwo at e
  rw [one_mul] at e
  exact swap_ne_one e.symm

end CategoryTheory.BurnsideSanity
