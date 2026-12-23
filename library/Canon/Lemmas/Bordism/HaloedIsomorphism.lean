import Canon.Lemmas.Bordism.EmbeddingRestriction
import Canon.Lemmas.Bordism.HaloedGerms
import Canon.Lemmas.Bordism.HaloedCoproduct

/-!
# Isomorphisms of haloed manifolds and their representatives

## Main definitions

* `HaloCat.Represents`: embeddings of neighbourhoods represent a map of haloed manifolds.
* `HaloCat.isoEquiv`: the isomorphisms of haloed manifolds are the classes of their
  representatives.

## Main results

* `HaloCat.exists_represents`: maps over injective maps have representatives.
* `HaloCat.Represents.commutes`: representatives commute if the maps do.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

section

variable {X X' X'' Z : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
  {h' : X'.CoorientedHalation k} {h'' : X''.CoorientedHalation k} {f : X.M → X'.M}
  {F : Option h.Y.M → Option h'.Y.M}

/-- The derivative of a germ respects the coorientations where the germ is that of a local
diffeomorphism of halations. -/
theorem carriesNormal_germ {ψ : h.Germ h'.Y (h'.emb.toFun ∘ f)} {x : X.M}
    (hF : IsHaloMapAt h h' F x (f x))
    (hψ : ∀ᶠ y in 𝓝 (h.emb.toFun x), F (some y) = germMap ψ (some y)) :
    CarriesNormal h h' x (f x) (mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M)
      ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩) := by
  obtain ⟨g, hg, -, hFg, hn⟩ := hF
  let p : ψ.nbhd.1 := ⟨h.emb.toFun x, ψ.nbhd.2.1 ⟨x, rfl⟩⟩
  have hv : MDifferentiableAt h.Y.I h.Y.I (Subtype.val : ψ.nbhd.1 → h.Y.M) p :=
    ((Manifold.isLocalDiffeomorph_subtype_val (I := h.Y.I) (n := ∞) ψ.nbhd.1) p).mdifferentiableAt
      (by simp)
  have he : ψ.toEmb.toFun =ᶠ[𝓝 p] g ∘ (Subtype.val : ψ.nbhd.1 → h.Y.M) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hFg.and hψ)] with y hy
    exact Option.some_inj.1 ((germMap_some ψ y.2).symm.trans (hy.2.symm.trans hy.1))
  have h₁ := mfderiv_comp p (hg.mdifferentiableAt (by simp)) hv
  rw [Manifold.mfderiv_opens_subtype_val] at h₁
  have h₂ : (mfderiv h.Y.I h'.Y.I (ψ.toEmb.toFun : ψ.nbhd.1 → h'.Y.M) p : h.Y.E →L[ℝ] h'.Y.E) =
      mfderiv h.Y.I h'.Y.I g (h.emb.toFun x) :=
    he.mfderiv_eq.trans (h₁.trans (ContinuousLinearMap.comp_id _))
  exact h₂ ▸ hn

/-- What a germ does to the values of a local diffeomorphism of halations. -/
theorem eventually_germMap_comp {Y : SmoothManifoldCat} {F' : Option h'.Y.M → Option Y.M}
    {ψ : h.Germ h'.Y (h'.emb.toFun ∘ f)} {g : X'.M → Y.M} {χ : h'.Germ Y g} {x : X.M}
    (hF : IsHaloMapAt h h' F x (f x))
    (hψ : ∀ᶠ y in 𝓝 (h.emb.toFun x), F (some y) = germMap ψ (some y))
    (hχ : ∀ᶠ y in 𝓝 (h'.emb.toFun (f x)), F' (some y) = germMap χ (some y)) :
    ∀ᶠ y in 𝓝 (h.emb.toFun x), F' (F (some y)) = germMap χ (germMap ψ (some y)) := by
  filter_upwards [hψ, hF.eventually hχ] with y hy ⟨z, hz, hz'⟩
  rw [← hy, hz, hz']

/-- Germs along the embedded manifold agree where the partial maps do. -/
theorem germChainEq_of_eventually {Y Y₁ Y₂ : SmoothManifoldCat} {k₁ k₂ : ℕ}
    {h₁ : Y₁.CoorientedHalation k₁} {h₂ : Y₂.CoorientedHalation k₂} {a : X.M → h₁.Y.M}
    {b : X.M → h₂.Y.M} {c : Y₁.M → Y.M} {d : Y₂.M → Y.M} {ψ : h.Germ h₁.Y a} {χ : h₁.Germ Y c}
    {ψ' : h.Germ h₂.Y b} {χ' : h₂.Germ Y d} (he : ∀ x, ∀ᶠ y in 𝓝 (h.emb.toFun x),
      germMap χ (germMap ψ (some y)) = germMap χ' (germMap ψ' (some y))) :
    GermChainEq (range h.emb.toFun) ψ.toEmb.toFun χ.toEmb.toFun ψ'.toEmb.toFun
      (Subtype.val : (⊤ : Opens h₂.Y.M) → h₂.Y.M) χ'.toEmb.toFun := by
  refine ⟨_, mem_nhdsSet_iff_forall.2 (forall_mem_range.2 he), fun y hy m₁ m₂ m₃ m₄ m₅ => ?_⟩
  have hy : germMap χ (germMap ψ (some y)) = germMap χ' (germMap ψ' (some y)) := hy
  rw [germMap_some ψ m₁, germMap_some ψ' m₃, germMap_some χ m₂, germMap_some χ' m₅] at hy
  exact Option.some_inj.1 hy

/-- A germ is the composite of two others where the partial maps are. -/
theorem germCompEq_of_eventually {Y Y₁ : SmoothManifoldCat} {k₁ : ℕ} {h₁ : Y₁.CoorientedHalation k₁}
    {a : X.M → h₁.Y.M} {c : Y₁.M → Y.M} {d : X.M → Y.M} {ψ : h.Germ h₁.Y a} {χ : h₁.Germ Y c}
    {θ : h.Germ Y d} (he : ∀ x, ∀ᶠ y in 𝓝 (h.emb.toFun x),
      germMap χ (germMap ψ (some y)) = germMap θ (some y)) :
    GermCompEq (range h.emb.toFun) ψ.toEmb.toFun χ.toEmb.toFun θ.toEmb.toFun := by
  refine ⟨_, mem_nhdsSet_iff_forall.2 (forall_mem_range.2 he), fun y hy m₁ m₂ m₃ => ?_⟩
  have hy : germMap χ (germMap ψ (some y)) = germMap θ (some y) := hy
  rw [germMap_some ψ m₁, germMap_some θ m₃, germMap_some χ m₂] at hy
  exact Option.some_inj.1 hy

end

namespace HaloCat

variable {n : ℕ} {A B C D : HaloCat n}

/-- The map of manifolds beneath a map of haloed manifolds. -/
def base (f : A ⟶ B) : A.X.M → B.X.M :=
  Quotient.lift (s := HaloMap.setoid A B) HaloMap.base (fun _ _ h => h.1) f

/-- `H` represents the map `f` of haloed manifolds. -/
def Represents {φ : A.X.M → B.X.M} (H : A.halo.Hom B.halo φ) (f : A ⟶ B) : Prop :=
  ∃ F : HaloMap A B, Quotient.mk _ F = f ∧ F.base = φ ∧
    (∀ x, ∀ᶠ y in 𝓝 (A.halo.low.emb.toFun x), F.low (some y) = germMap H.low (some y)) ∧
    ∀ x, ∀ᶠ y in 𝓝 (A.halo.top.emb.toFun x), F.top (some y) = germMap H.top (some y)

/-- A representative determines the map of haloed manifolds. -/
theorem Represents.eq {φ : A.X.M → B.X.M} {H : A.halo.Hom B.halo φ} {f g : A ⟶ B}
    (hf : Represents H f) (hg : Represents H g) : f = g := by
  obtain ⟨F, rfl, hb, hl, ht⟩ := hf
  obtain ⟨G, rfl, hb', hl', ht'⟩ := hg
  exact Quotient.sound ⟨hb.trans hb'.symm,
    fun x => ((hl x).and (hl' x)).mono fun _ hy => hy.1.trans hy.2.symm,
    fun x => ((ht x).and (ht' x)).mono fun _ hy => hy.1.trans hy.2.symm⟩

/-- Representatives of maps with the same composites commute. -/
theorem Represents.commutes {φ : A.X.M → B.X.M} {ψ : B.X.M → D.X.M} {φ' : A.X.M → C.X.M}
    {ψ' : C.X.M → D.X.M} {H : A.halo.Hom B.halo φ} {K : B.halo.Hom D.halo ψ}
    {H' : A.halo.Hom C.halo φ'} {K' : C.halo.Hom D.halo ψ'} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (hf : Represents H f) (hg : Represents K g) (hf' : Represents H' f')
    (hg' : Represents K' g') (e : f ≫ g = f' ≫ g') : H.Commutes K H' K' := by
  obtain ⟨F, rfl, rfl, hl, ht⟩ := hf
  obtain ⟨G, rfl, rfl, hl₁, ht₁⟩ := hg
  obtain ⟨F', rfl, rfl, hl', ht'⟩ := hf'
  obtain ⟨G', rfl, rfl, hl₁', ht₁'⟩ := hg'
  obtain ⟨e, el, et⟩ := Quotient.exact e
  refine ⟨e, germChainEq_of_eventually fun x => ?_, germChainEq_of_eventually fun x => ?_⟩
  · filter_upwards [eventually_germMap_comp (F.isHaloMapAt_low x) (hl x) (hl₁ _),
      eventually_germMap_comp (F'.isHaloMapAt_low x) (hl' x) (hl₁' _), el x] with y h₁ h₂ h₃
    exact h₁.symm.trans (h₃.trans h₂)
  · filter_upwards [eventually_germMap_comp (F.isHaloMapAt_top x) (ht x) (ht₁ _),
      eventually_germMap_comp (F'.isHaloMapAt_top x) (ht' x) (ht₁' _), et x] with y h₁ h₂ h₃
    exact h₁.symm.trans (h₃.trans h₂)

/-- The identities of the halations represent the identity. -/
theorem represents_refl (A : HaloCat n) : Represents (HaloPair.Hom.refl A.halo) (𝟙 A) :=
  ⟨HaloMap.id A, rfl, rfl,
    fun x => (eventually_mem_nbhd (interiorNbhd A.halo.low.emb) x).mono fun _ hy =>
      (germMap_some (CoorientedHalation.Germ.refl A.halo.low) hy).symm,
    fun x => (eventually_mem_nbhd (interiorNbhd A.halo.top.emb) x).mono fun _ hy =>
      (germMap_some (CoorientedHalation.Germ.refl A.halo.top) hy).symm⟩

/-- Representatives compose as the maps do. -/
theorem Represents.isComp {φ : A.X.M → B.X.M} {ψ : B.X.M → C.X.M}
    {θ : A.X.M → C.X.M} {H : A.halo.Hom B.halo φ} {K : B.halo.Hom C.halo ψ}
    {L : A.halo.Hom C.halo θ} {f : A ⟶ B} {g : B ⟶ C} {l : A ⟶ C} (hf : Represents H f)
    (hg : Represents K g) (hl : Represents L l) (e : f ≫ g = l) : H.IsComp K L :=
  hf.commutes hg (represents_refl A) hl (e.trans (Category.id_comp l).symm)

/-- A map of haloed manifolds over an injective map has a representative. -/
theorem exists_represents {f : A ⟶ B} {φ : A.X.M → B.X.M} (hf : base f = φ)
    (hφ : Function.Injective φ) :
    ∃ H : A.halo.Hom B.halo φ, H.PreservesCoorientation ∧ Represents H f := by
  subst hf
  induction f using Quotient.inductionOn with | _ F
  have := A.compactSpace
  obtain ⟨ψ, hψ⟩ := exists_germ F.isHaloMapAt_low hφ F.incl_comm
  obtain ⟨χ, hχ⟩ := exists_germ F.isHaloMapAt_top hφ (P := fun _ => True)
    fun _ => .of_forall fun _ => trivial
  have hl x : ∀ᶠ y in 𝓝 (A.halo.low.emb.toFun x), F.low (some y) = germMap ψ (some y) :=
    (eventually_mem_nbhd _ x).mono fun y hy => (hψ y hy).1.trans (germMap_some ψ hy).symm
  have ht x : ∀ᶠ y in 𝓝 (A.halo.top.emb.toFun x), F.top (some y) = germMap χ (some y) :=
    (eventually_mem_nbhd _ x).mono fun y hy => (hχ y hy).1.trans (germMap_some χ hy).symm
  refine ⟨⟨ψ, χ, fun y h₁ h₂ h₃ h₄ => ?_⟩, ⟨preservesCoorientation_of_carriesNormal fun x =>
    carriesNormal_germ (F.isHaloMapAt_low x) (hl x), preservesCoorientation_of_carriesNormal
    fun x => carriesNormal_germ (F.isHaloMapAt_top x) (ht x)⟩, F, rfl, rfl, hl, ht⟩
  have h := (hψ y h₃).2
  rw [germMap_some _ h₁, (hχ _ h₂).1, (hψ y h₃).1, germMap_some _ h₄] at h
  exact Option.some_inj.1 h

/-- The map of manifolds beneath a composite. -/
theorem base_comp (f : A ⟶ B) (g : B ⟶ C) : base (f ≫ g) = base g ∘ base f := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- The map of manifolds beneath a map of haloed manifolds is smooth. -/
theorem contMDiff_base (f : A ⟶ B) : ContMDiff A.X.I B.X.I ∞ (base f) := by
  induction f using Quotient.inductionOn with | _ F
  exact F.contMDiff

/-- The diffeomorphism beneath an isomorphism. -/
def baseDiffeo (e : A ≅ B) : Diffeomorph A.X.I B.X.I A.X.M B.X.M ∞ where
  toFun := base e.hom
  invFun := base e.inv
  left_inv := congrFun ((base_comp _ _).symm.trans (congrArg base e.hom_inv_id))
  right_inv := congrFun ((base_comp _ _).symm.trans (congrArg base e.inv_hom_id))
  contMDiff_toFun := contMDiff_base _
  contMDiff_invFun := contMDiff_base _

end HaloCat

/-- What holds near the image of a point holds at the values of a germ near it. -/
theorem eventually_toEmb {X Y : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
    {f : X.M → Y.M} (ψ : h.Germ Y f) {x : X.M} {Q : Y.M → Prop} (hQ : ∀ᶠ z in 𝓝 (f x), Q z) :
    ∀ᶠ y in 𝓝 (h.emb.toFun x), ∀ hy : y ∈ ψ.nbhd.1, Q (ψ.toEmb.toFun ⟨y, hy⟩) :=
  ψ.toEmb.eventually (ψ.nbhd.2.1 ⟨x, rfl⟩) (ψ.apply_emb x ▸ hQ)

/-- Where a germ is the composite of two others, so are the partial maps. -/
theorem eventually_of_germCompEq {X Y Y₁ : SmoothManifoldCat} {k k₁ : ℕ}
    {h : X.CoorientedHalation k} {h₁ : Y₁.CoorientedHalation k₁} {a : X.M → Y₁.M} {c : Y₁.M → Y.M}
    {d : X.M → Y.M} {ψ : h.Germ h₁.Y (h₁.emb.toFun ∘ a)} {χ : h₁.Germ Y c} {θ : h.Germ Y d}
    (he : GermCompEq (range h.emb.toFun) ψ.toEmb.toFun χ.toEmb.toFun θ.toEmb.toFun) (x : X.M) :
    ∀ᶠ y in 𝓝 (h.emb.toFun x), germMap χ (germMap ψ (some y)) = germMap θ (some y) := by
  obtain ⟨O, hO, he⟩ := he
  filter_upwards [mem_nhdsSet_iff_forall.1 hO _ ⟨x, rfl⟩, eventually_mem_nbhd ψ.nbhd x,
    eventually_toEmb ψ (χ.nbhd.1.isOpen.mem_nhds (χ.nbhd.2.1 ⟨a x, rfl⟩)),
    eventually_mem_nbhd θ.nbhd x] with y hy m₁ m₂ m₃
  rw [germMap_some ψ m₁, germMap_some θ m₃, germMap_some χ (m₂ m₁)]
  exact congrArg some (he y hy m₁ (m₂ m₁) m₃)

namespace HaloMap

variable {n : ℕ} {A B : HaloedObject n}

/-- The map given by embeddings of neighbourhoods over a local diffeomorphism. -/
def ofHom (φ : A.X ⟶ B.X) (hφ : IsLocalDiffeomorph A.X.I B.X.I ∞ φ.1) (H : A.halo.Hom B.halo φ.1)
    (hH : H.PreservesCoorientation) : HaloMap A B where
  base := φ.1
  low := germMap H.low
  top := germMap H.top
  contMDiff := φ.2
  isHaloMapAt_low x :=
    isHaloMapAt_germMap H.low (carriesNormal_of_preservesCoorientation φ hH.1 (hφ x))
  isHaloMapAt_top x :=
    isHaloMapAt_germMap H.top (carriesNormal_of_preservesCoorientation φ hH.2 (hφ x))
  incl_comm x := by
    filter_upwards [eventually_mem_nbhd A.halo.incl.nbhd x, eventually_mem_nbhd H.low.nbhd x,
      eventually_toEmb A.halo.incl (eventually_mem_nbhd H.top.nbhd x),
      eventually_toEmb H.low (eventually_mem_nbhd B.halo.incl.nbhd (φ.1 x))] with y h₁ h₂ h₃ h₄
    rw [germMap_some _ h₁, germMap_some _ h₂, germMap_some _ (h₃ h₁), germMap_some _ (h₄ h₂),
      H.incl_comm y h₁ (h₃ h₁) h₂ (h₄ h₂)]

/-- The map given by a representative of an isomorphism. -/
def ofHaloDiffeo (p : A.HaloDiffeo B) : HaloMap A B :=
  ofHom ⟨p.toDiffeo, p.toDiffeo.contMDiff⟩ p.toDiffeo.isLocalDiffeomorph p.hom
    p.preservesCoorientation

/-- A map over a diffeomorphism is an isomorphism. -/
theorem exists_inverse (F : HaloMap A B) (d : Diffeomorph A.X.I B.X.I A.X.M B.X.M ∞)
    (hd : F.base = d) : ∃ G : HaloMap B A, F.comp G ≈ id A ∧ G.comp F ≈ id B := by
  obtain ⟨f, F, F', hf, hF, hF', hi⟩ := F
  obtain rfl : f = d := hd
  have := A.compactSpace
  obtain ⟨K, hK⟩ := exists_partialInverse hF d.injective
  obtain ⟨K', hK'⟩ := exists_partialInverse hF' d.injective
  refine ⟨⟨d.symm, K, K', d.symm.contMDiff, fun z => ?_, fun z => ?_, fun z => ?_⟩,
    ⟨funext d.symm_apply_apply, hK, hK'⟩, funext d.apply_symm_apply, fun z => ?_, fun z => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := d.surjective z
  · exact (d.symm_apply_apply x).symm ▸ (hF x).symm (hK x)
  · exact (d.symm_apply_apply x).symm ▸ (hF' x).symm (hK' x)
  · refine (hF x).eventually_of_forall ?_
    filter_upwards [hK x, hi x, eventually_mem_nbhd A.halo.incl.nbhd x,
      eventually_toEmb A.halo.incl (hK' x)] with y h₁ h₂ h₃ h₄ w hw
    rw [← hw, ← h₂, h₁, germMap_some _ h₃, h₄ h₃]
  · exact (hF x).eventually_of_forall ((hK x).mono fun y hy w hw => hw ▸ congrArg F hy)
  · exact (hF' x).eventually_of_forall ((hK' x).mono fun y hy w hw => hw ▸ congrArg F' hy)

/-- Two germs along the embedded manifold agree if and only if their partial maps do. -/
theorem germEq_iff {X Y : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
    {f g : X.M → Y.M} {ψ : h.Germ Y f} {χ : h.Germ Y g} :
    GermEq (range h.emb.toFun) ψ.toEmb.toFun χ.toEmb.toFun ↔
      ∀ x, ∀ᶠ y in 𝓝 (h.emb.toFun x), germMap ψ (some y) = germMap χ (some y) := by
  constructor
  · rintro ⟨-, -, O, hO, he⟩ x
    filter_upwards [mem_nhdsSet_iff_forall.1 hO _ ⟨x, rfl⟩, eventually_mem_nbhd ψ.nbhd x,
      eventually_mem_nbhd χ.nbhd x] with y hy h₁ h₂
    rw [germMap_some ψ h₁, germMap_some χ h₂, he y hy h₁ h₂]
  · refine fun he => ⟨ψ.nbhd.2.1, χ.nbhd.2.1, _, mem_nhdsSet_iff_forall.2 (forall_mem_range.2 he),
      fun y hy h₁ h₂ => ?_⟩
    have hy : germMap ψ (some y) = germMap χ (some y) := hy
    rw [germMap_some ψ h₁, germMap_some χ h₂] at hy
    exact Option.some_inj.1 hy

/-- Representatives of isomorphisms give the same map if their germs agree. -/
theorem ofHaloDiffeo_equiv_iff {p q : A.HaloDiffeo B} :
    ofHaloDiffeo p ≈ ofHaloDiffeo q ↔ p.GermRel q :=
  and_congr DFunLike.coe_fn_eq (and_congr germEq_iff.symm germEq_iff.symm)

end HaloMap

namespace HaloCat

variable {n : ℕ} {A B C : HaloCat n}

/-- The morphism given by a representative. -/
def homOf (p : HaloedObject.HaloDiffeo A B) : A ⟶ B := Quotient.mk _ (HaloMap.ofHaloDiffeo p)

/-- A map of haloed manifolds over a diffeomorphism is an isomorphism. -/
theorem isIso_of_base {f : A ⟶ B} (d : Diffeomorph A.X.I B.X.I A.X.M B.X.M ∞) (hd : base f = d) :
    IsIso f := by
  induction f using Quotient.inductionOn with | _ F
  obtain ⟨G, h, h'⟩ := F.exists_inverse d hd
  let g : B ⟶ A := Quotient.mk _ G
  exact ⟨g, Quotient.sound h, Quotient.sound h'⟩

instance (p : HaloedObject.HaloDiffeo A B) : IsIso (homOf p) := isIso_of_base p.toDiffeo rfl

/-- A representative of an isomorphism represents the morphism that it gives. -/
theorem represents_homOf (p : HaloedObject.HaloDiffeo A B) : Represents p.hom (homOf p) :=
  ⟨HaloMap.ofHaloDiffeo p, rfl, rfl, fun _ => .of_forall fun _ => rfl,
    fun _ => .of_forall fun _ => rfl⟩

/-- Every isomorphism of haloed manifolds has a representative. -/
theorem exists_homOf_eq (e : A ≅ B) : ∃ p, homOf p = e.hom := by
  obtain ⟨H, hH, hr⟩ := exists_represents (rfl : _ = ⇑(baseDiffeo e)) (baseDiffeo e).injective
  exact ⟨⟨baseDiffeo e, H, hH⟩, (represents_homOf ⟨baseDiffeo e, H, hH⟩).eq hr⟩

/-- The isomorphisms of haloed manifolds are the classes of their representatives. -/
def isoEquiv (A B : HaloCat n) : (A ≅ B) ≃ HaloedObject.HaloIso A B :=
  (Equiv.ofBijective (Quot.lift (fun p => asIso (homOf p)) fun p q h =>
    Iso.ext (Quotient.sound (HaloMap.ofHaloDiffeo_equiv_iff.2 h))) ⟨by
      rintro ⟨p⟩ ⟨q⟩ h
      exact Quot.sound (HaloMap.ofHaloDiffeo_equiv_iff.1 (Quotient.exact (congrArg Iso.hom h))),
    fun e => (exists_homOf_eq e).imp' (Quot.mk _) fun _ h => Iso.ext h⟩).symm

/-- The class of a representative of an isomorphism. -/
theorem isoEquiv_eq {e : A ≅ B} {p : HaloedObject.HaloDiffeo A B} (h : homOf p = e.hom) :
    isoEquiv A B e = Quot.mk _ p :=
  (Equiv.symm_apply_eq _).2 (Iso.ext h.symm)

/-- Two representatives give the same morphism if and only if they have the same class. -/
theorem homOf_eq_iff {p q : HaloedObject.HaloDiffeo A B} :
    homOf p = homOf q ↔ (Quot.mk _ p : HaloedObject.HaloIso A B) = Quot.mk _ q := by
  have hp := isoEquiv_eq (e := asIso (homOf p)) (p := p) rfl
  have hq := isoEquiv_eq (e := asIso (homOf q)) (p := q) rfl
  exact ⟨fun h => hp.symm.trans ((congrArg _ (Iso.ext h)).trans hq), fun h =>
    congrArg Iso.hom ((isoEquiv A B).injective (hp.trans (h.trans hq.symm)))⟩

/-- Representatives of isomorphisms compose exactly if their classes do. -/
theorem homOf_comp_eq_iff {p : HaloedObject.HaloDiffeo A B} {q : HaloedObject.HaloDiffeo B C}
    {r : HaloedObject.HaloDiffeo A C} : homOf p ≫ homOf q = homOf r ↔ p.IsComp q r := by
  refine ⟨fun h => ?_, fun ⟨h, hl, ht⟩ => Quotient.sound ⟨funext fun x => (congrArg (· x) h).symm,
    eventually_of_germCompEq hl, eventually_of_germCompEq ht⟩⟩
  obtain ⟨h, hl, ht⟩ := Quotient.exact h
  exact ⟨Diffeomorph.ext fun x => (congrFun h x).symm, germCompEq_of_eventually hl,
    germCompEq_of_eventually ht⟩

end HaloCat

end AdditionalLemmas
