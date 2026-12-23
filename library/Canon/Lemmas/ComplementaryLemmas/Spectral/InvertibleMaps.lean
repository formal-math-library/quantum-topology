import Canon.Lemmas.ComplementaryLemmas.Spectral.MapsFromNerve

/-!
# Invertible maps out of a cogroup

For a functor `N` from the opposite of the finite pointed sets to a category, a map `N⟨1⟩ → B` is
an invertible point of `(B, ⟨n⟩) ↦ Map(N⟨n⟩, B)` exactly when it has a partner: a map `N⟨2⟩ → B`
restricts to it, and its product comes from a map `N⟨0⟩ → B`.

## Main results

* `ComplementaryLemmas.isInvertibleVertex_map`
* `ComplementaryLemmas.exists_iso_mapsOut`
* `ComplementaryLemmas.isInvertibleVertex_iff`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

section Map

variable {Q Q' T T' : SSet.{u}} {p : T ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
  {p' : T' ⟶ Q' ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}

/-- A map of functors, over a map of bases, keeps edges over identities of the base. -/
theorem isVerticalOver_map (f : T ⟶ T') (g : Q ⟶ Q') (h : f ≫ p' = p ≫ g ▷ _) {x y : T _⦋0⦌}
    {e : Edge x y} {φ} (he : IsVerticalOver p e.edge φ) : IsVerticalOver p' (e.map f).edge φ := by
  have h1 : f ≫ p' ≫ fst _ _ = p ≫ fst _ _ ≫ g := by
    rw [← Category.assoc, h, Category.assoc, whiskerRight_fst]
  have h2 : f ≫ p' ≫ snd _ _ = p ≫ snd _ _ := by
    rw [← Category.assoc, h, Category.assoc, whiskerRight_snd]
  have h3 {n : SimplexCategoryᵒᵖ} (x : T.obj n) :
      (p' ≫ fst _ _).app n (f.app n x) = g.app n ((p ≫ fst _ _).app n x) :=
    congrArg (fun k : T ⟶ Q' => k.app n x) h1
  refine ⟨?_, (congrArg (fun k : T ⟶ _ => k.app _ e.edge) h2).trans he.2⟩
  refine (h3 e.edge).trans ((congrArg (g.app _) he.1).trans ((σ_naturality_apply g 0 _).trans ?_))
  exact congrArg (Q'.σ 0) ((h3 _).symm.trans (congrArg _ (δ_naturality_apply f 1 e.edge)))

/-- A map of functors, over a map of bases, keeps invertible points. -/
theorem isInvertibleVertex_map (f : T ⟶ T') (g : Q ⟶ Q') (h : f ≫ p' = p ≫ g ▷ _) {v : T _⦋0⦌}
    (hv : IsInvertibleVertex p v) : IsInvertibleVertex p' (f.app _ v) := by
  obtain ⟨w, y, z, z₀, e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄⟩ := hv
  exact ⟨_, _, _, _, e₁.map f, e₂.map f, e₃.map f, e₄.map f, isVerticalOver_map f g h h₁,
    isVerticalOver_map f g h h₂, isVerticalOver_map f g h h₃, isVerticalOver_map f g h h₄⟩

end Map

variable {𝒞 : Type u} [SmallCategory 𝒞] (N : (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⥤ 𝒞)

/-- The category of maps `N⟨n⟩ → B`. -/
abbrev MapsOut := (sourceTarget N ⋙ Functor.hom 𝒞).Elements

/-- The projection `(N⟨n⟩ → B) ↦ (B, ⟨n⟩)`. -/
abbrev mapsOutProj : nerve (MapsOut N) ⟶ nerve 𝒞 ⊗ nerve (AsSmall.{u} FinBasedSet.Skel) :=
  nerveMap (CategoryOfElements.π (sourceTarget N ⋙ Functor.hom 𝒞)) ≫
    (InfinityCat.nerveProdIso 𝒞 (AsSmall.{u} FinBasedSet.Skel)).hom

/-- The projection of the twisted arrows to their sources and targets is natural. -/
theorem twistedDiagonal_comp {A B : SSet.{u}} (f : A ⟶ B) :
    twistedDiagonal A ≫ (opFunctor.map f ⊗ₘ f) = edgewiseSubdivision.map f ≫ twistedDiagonal B := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  · exact NatTrans.naturality_apply f
      (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj n.unop) n.unop).op x
  · exact NatTrans.naturality_apply f (AugmentedSimplexCategory.inr' n.unop n.unop).op x

/-- The functor `(B, ⟨n⟩) ↦ Map(N⟨n⟩, B)` is the nerve of the category of maps `N⟨n⟩ → B`. -/
theorem exists_iso_mapsOut {Q : SSet.{u}} (i : nerve 𝒞 ≅ Q) :
    ∃ e : nerve (MapsOut N) ≅ mapsFromTotal (nerveMap N ≫ i.hom),
      e.hom ≫ mapsFrom (nerveMap N ≫ i.hom) = mapsOutProj N ≫ i.hom ▷ _ := by
  have h : IsPullback (nerveMap (Functor.Elements.precomp (sourceTarget N) (Functor.hom 𝒞)) ≫
        @inv _ _ _ _ _ (SatakeTheory.isIso_twistedChains 𝒞) ≫ edgewiseSubdivision.map i.hom)
      (mapsOutProj N ≫ i.hom ▷ _) (twistedDiagonal Q)
      (lift (snd Q (nerve (AsSmall.{u} FinBasedSet.Skel)) ≫ nerveReverse _ ≫
        opFunctor.map (nerveMap N ≫ i.hom)) (fst _ _)) := by
    refine IsPullback.of_iso (isPullback_mapsFrom_nerve N) (Iso.refl _)
      (edgewiseSubdivision.mapIso i) (whiskerRightIso i _)
      (opFunctor.mapIso i ⊗ᵢ i) ?_ ?_ ?_ ?_
    · simp
    · simp
    · exact twistedDiagonal_comp i.hom
    · rfl
  exact ⟨h.isoPullback, h.isoPullback_hom_snd⟩

variable {N}

/-- A map `N⟨n⟩ → B`. -/
abbrev MapsOut.mk {B : 𝒞} {n : FinBasedSet.Skel} (f : N.obj (op (AsSmall.up.obj n)) ⟶ B) :
    MapsOut N :=
  ⟨(B, AsSmall.up.obj n), f⟩

theorem proj_fst_edge {x y : MapsOut N} (g : x ⟶ y) :
    (mapsOutProj N ≫ fst _ _).app _ (nerve.edgeMk g).edge = ComposableArrows.mk₁ g.1.1 :=
  nerveMap_app_mk₁ (CategoryOfElements.π (sourceTarget N ⋙ Functor.hom 𝒞) ⋙
    CategoryTheory.Prod.fst _ _) g

theorem proj_snd_edge {x y : MapsOut N} (g : x ⟶ y) :
    (mapsOutProj N ≫ snd _ _).app _ (nerve.edgeMk g).edge = ComposableArrows.mk₁ g.1.2 :=
  nerveMap_app_mk₁ (CategoryOfElements.π (sourceTarget N ⋙ Functor.hom 𝒞) ⋙
    CategoryTheory.Prod.snd _ _) g

theorem isVerticalOver_iff {x y : MapsOut N} (g : x ⟶ y) {m n : FinBasedSet.Skel} (φ : m ⟶ n) :
    IsVerticalOver (mapsOutProj N) (nerve.edgeMk g).edge (finPointedEdge φ) ↔
      Arrow.mk g.1.1 = Arrow.mk (𝟙 x.1.1) ∧ Arrow.mk g.1.2 = Arrow.mk (AsSmall.up.map φ) := by
  have h : (nerve 𝒞).σ 0 ((mapsOutProj N ≫ fst _ _).app _ ((nerve (MapsOut N)).δ 1
      (nerve.edgeMk g).edge)) = ComposableArrows.mk₁ (𝟙 x.1.1) :=
    (congrArg (fun a => (nerve 𝒞).σ 0 ((mapsOutProj N ≫ fst _ _).app _ a))
      (nerve.edgeMk g).src_eq).trans (nerve.σ_zero_nerveEquiv_symm x.1.1)
  have key {C : Type u} [SmallCategory C] {a b a' b' : C} (f : a ⟶ b) (f' : a' ⟶ b') :
      ComposableArrows.mk₁ f = ComposableArrows.mk₁ f' ↔ Arrow.mk f = Arrow.mk f' :=
    ⟨fun h => congrArg (fun s : ComposableArrows C 1 => Arrow.mk s.hom) h,
      fun h => congrArg (fun s : Arrow C => ComposableArrows.mk₁ s.hom) h⟩
  unfold IsVerticalOver
  rw [h, proj_fst_edge, proj_snd_edge]
  exact and_congr (key _ _) (key _ _)

theorem mapsOut_w {x y : MapsOut N} (g : x ⟶ y) :
    N.map g.1.2.op ≫ (x.2 : N.obj (op x.1.2) ⟶ x.1.1) ≫ g.1.1 = y.2 :=
  g.2

theorem exists_of_isVerticalOver {x y : MapsOut N} (e : Edge (nerveEquiv.symm x) (nerveEquiv.symm y))
    {m n : FinBasedSet.Skel} (φ : m ⟶ n)
    (h : IsVerticalOver (mapsOutProj N) e.edge (finPointedEdge φ)) :
    ∃ (B : 𝒞) (f : N.obj (op (AsSmall.up.obj m)) ⟶ B), x = MapsOut.mk f ∧
      y = MapsOut.mk (N.map (AsSmall.up.map φ).op ≫ f) := by
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨h1, h2⟩ := (isVerticalOver_iff g φ).1 h
  have hw := mapsOut_w g
  obtain ⟨⟨B, m'⟩, f⟩ := x
  obtain ⟨⟨B', n'⟩, f'⟩ := y
  obtain ⟨⟨b, a⟩, hg⟩ := g
  obtain ⟨_, hB, hb⟩ := (Arrow.mk_eq_mk_iff _ _).1 h1
  obtain ⟨hm, hn, ha⟩ := (Arrow.mk_eq_mk_iff _ _).1 h2
  dsimp only at hB hb hm hn ha hw
  subst hB hm hn
  obtain rfl : b = 𝟙 _ := by simpa using hb
  obtain rfl : a = AsSmall.up.map φ := by simpa using ha
  have hf : N.map (AsSmall.up.map φ).op ≫ (f : N.obj (op (AsSmall.up.obj m)) ⟶ B') = f' :=
    (congrArg (N.map (AsSmall.up.map φ).op ≫ ·) (Category.comp_id _)).symm.trans hw
  exact ⟨B', f, rfl, congrArg (MapsOut.mk (N := N)) hf.symm⟩

/-- An edge over an identity joins equal maps. -/
theorem eq_of_isVerticalOver_id {x y : (nerve (MapsOut N)) _⦋0⦌} (e : Edge x y)
    {n : FinBasedSet.Skel} (h : IsVerticalOver (mapsOutProj N) e.edge (finPointedEdge (𝟙 n))) :
    x = y := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨B, f, rfl, rfl⟩ := exists_of_isVerticalOver e _ h
  have hf : N.map (AsSmall.up.map (𝟙 n)).op ≫ f = f := by
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hf]

/-- A map and its restriction along a map `φ` of finite pointed sets, over `φ`. -/
def MapsOut.restrict {B : 𝒞} {m n : FinBasedSet.Skel} (φ : m ⟶ n)
    (f : N.obj (op (AsSmall.up.obj m)) ⟶ B) (f' : N.obj (op (AsSmall.up.obj n)) ⟶ B)
    (h : N.map (AsSmall.up.map φ).op ≫ f = f') : MapsOut.mk f ⟶ MapsOut.mk f' :=
  ⟨(𝟙 B, AsSmall.up.map φ),
    (congrArg (N.map (AsSmall.up.map φ).op ≫ ·) (Category.comp_id f)).trans h⟩

/-- A map out of `N⟨1⟩` is invertible exactly when it has a partner whose product with it comes from
`N⟨0⟩`. -/
theorem isInvertibleVertex_iff {B : 𝒞}
    (f : N.obj (op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)))) ⟶ B) :
    IsInvertibleVertex (mapsOutProj N) (nerveEquiv.symm (MapsOut.mk f)) ↔
      ∃ (g : N.obj (op (AsSmall.up.obj (show FinBasedSet.Skel from (2 : ℕ)))) ⟶ B)
        (g₀ : N.obj (op (AsSmall.up.obj (show FinBasedSet.Skel from (0 : ℕ)))) ⟶ B),
        N.map (AsSmall.up.map (FinBasedSet.rho 2 0)).op ≫ g = f ∧
          N.map (AsSmall.up.map (FinBasedSet.fold 2)).op ≫ g =
            N.map (AsSmall.up.map (FinBasedSet.fold 0)).op ≫ g₀ := by
  constructor
  · rintro ⟨w, y, z, z₀, e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄⟩
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨z₀, rfl⟩ := nerveEquiv.symm.surjective z₀
    obtain ⟨B₁, g, rfl, hf⟩ := exists_of_isVerticalOver e₁ _ h₁
    obtain ⟨B₃, g₃, hg, rfl⟩ := exists_of_isVerticalOver e₃ _ h₃
    obtain ⟨B₄, g₀, -, hg₀⟩ := exists_of_isVerticalOver e₄ _ h₄
    obtain rfl : B = B₁ := congrArg (fun x : MapsOut N => x.1.1) hf
    obtain rfl : B = B₃ := congrArg (fun x : MapsOut N => x.1.1) hg
    obtain rfl : B = B₄ := congrArg (fun x : MapsOut N => x.1.1) hg₀
    obtain rfl : g = g₃ := eq_of_heq (Sigma.ext_iff.1 hg).2
    exact ⟨g, g₀, (eq_of_heq (Sigma.ext_iff.1 hf).2).symm, eq_of_heq (Sigma.ext_iff.1 hg₀).2⟩
  · rintro ⟨g, g₀, h₁, h₂⟩
    exact ⟨_, _, _, _, nerve.edgeMk (MapsOut.restrict (FinBasedSet.rho 2 0) g f h₁),
      nerve.edgeMk (MapsOut.restrict (FinBasedSet.rho 2 1) g _ rfl),
      nerve.edgeMk (MapsOut.restrict (FinBasedSet.fold 2) g _ rfl),
      nerve.edgeMk (MapsOut.restrict (FinBasedSet.fold 0) g₀ _ h₂.symm),
      (isVerticalOver_iff _ _).2 ⟨rfl, rfl⟩, (isVerticalOver_iff _ _).2 ⟨rfl, rfl⟩,
      (isVerticalOver_iff _ _).2 ⟨rfl, rfl⟩, (isVerticalOver_iff _ _).2 ⟨rfl, rfl⟩⟩

end ComplementaryLemmas

end
