import Canon.Lemmas.EtaleDuality.EtaleBaseChange
import Canon.Lemmas.EtaleDuality.Integral.Exact
import Canon.Lemmas.EtaleDuality.Integral.Neighbourhood
import Canon.Lemmas.EtaleDuality.PullSections

/-!
# Base change for integral morphisms

The direct image of étale sheaves, and of their complexes, along an integral morphism commutes with
base change along arbitrary morphisms.

## Main results

* `EtaleDuality.EtaleSheaf.isIso_baseChange_of_isIntegralHom`: the theorem for sheaves.
* `EtaleDuality.EtaleComplex.isIso_baseChange_of_isIntegralHom`: the theorem for complexes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- A square between two cartesian squares over a cartesian square is cartesian. -/
theorem isPullback_of_isPullback {C : Type*} [Category* C] {A B S W X X' Y Y' : C} {a₁ : A ⟶ S}
    {a₂ : A ⟶ Y'} {s : S ⟶ X'} {f' : Y' ⟶ X'} (ha : IsPullback a₁ a₂ s f') {b₁ : B ⟶ W} {b₂ : B ⟶ Y}
    {w : W ⟶ X} {f : Y ⟶ X} (hb : IsPullback b₁ b₂ w f) {g' : Y' ⟶ Y} {g : X' ⟶ X}
    (h : IsPullback g' f' f g) {j : S ⟶ W} {k : A ⟶ B} (hj : j ≫ w = s ≫ g) (h₁ : k ≫ b₁ = a₁ ≫ j)
    (h₂ : k ≫ b₂ = a₂ ≫ g') : IsPullback k a₁ b₁ j :=
  .of_right (by rw [h₂, hj]; exact ha.flip.paste_horiz h) h₁ hb.flip

namespace EtaleSheaf

variable {κ : Type u} [CommRing κ] {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'}
  {g : X' ⟶ X}

section

variable (w : g' ≫ f = f' ≫ g) (G : EtaleSheaf κ Y)

/-- The two ways to base change an étale scheme to `Y'`. -/
def etaleSquareHom (W : X.Etale) : f'.etaleBaseChange.obj (g.etaleBaseChange.obj W) ⟶
    g'.etaleBaseChange.obj (f.etaleBaseChange.obj W) :=
  (etaleBaseChangeComp f' g _ rfl).hom.app W ≫ (etaleBaseChangeComp g' f _ w).inv.app W

/-- The two ways to base change an étale scheme have the same projection. -/
theorem etaleSquareHom_left (W : X.Etale) : (etaleSquareHom w W).left ≫
    pullback.fst (f.etaleBaseChange.obj W).hom g' ≫ pullback.fst W.hom f =
      pullback.fst (g.etaleBaseChange.obj W).hom f' ≫ pullback.fst W.hom g :=
  (Category.assoc _ _ _).trans ((congrArg (((etaleBaseChangeComp f' g _ rfl).hom.app W).left ≫ ·)
    (etaleBaseChangeComp_inv_app_left w W)).trans (etaleBaseChangeComp_hom_app_left rfl W))

/-- The base change map on inverse images of sections. -/
theorem baseChange_app_pullSection {W : X.Etale} (t : G.obj.obj (op (f.etaleBaseChange.obj W))) :
    ((baseChange w).app G).hom.app (op (g.etaleBaseChange.obj W))
      (pullSection g (G := (push κ f).obj G) t) =
        ((pull κ g').obj G).obj.map (etaleSquareHom w W).op (pullSection g' t) := by
  have h : ((pushSquareIso w).hom.app ((pull κ g').obj G)).hom.app (op W) =
      ((pull κ g').obj G).obj.map (etaleSquareHom w W).op :=
    (Functor.map_comp _ _ _).symm
  exact congr(($(unit_app_comp_map_mate_app (pullPushAdj κ g') (pullPushAdj κ g)
    (pushSquareIso w).hom G)).hom.app (op W) t).trans congr($h (pullSection g' t))

omit G w in
/-- The projection of a morphism to a base change. -/
theorem left_comp_fst_comp_hom {S : X'.Etale} {W : X.Etale} (b : S ⟶ g.etaleBaseChange.obj W) :
    (b.left ≫ pullback.fst W.hom g) ≫ W.hom = S.hom ≫ g :=
  (Category.assoc _ _ _).trans ((congrArg (b.left ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (MorphismProperty.Over.w b))))

omit G in
/-- The projection of the base change of a morphism. -/
theorem map_comp_etaleSquareHom_left {S : X'.Etale} {W : X.Etale}
    (b : S ⟶ g.etaleBaseChange.obj W) : ((f'.etaleBaseChange.map b ≫ etaleSquareHom w W).left ≫
      pullback.fst (f.etaleBaseChange.obj W).hom g') ≫ pullback.fst W.hom f =
        pullback.fst S.hom f' ≫ b.left ≫ pullback.fst W.hom g :=
  (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg ((f'.etaleBaseChange.map b).left ≫ ·) (etaleSquareHom_left w W)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst W.hom g)
        (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)))))

/-- Let `f` be universally closed. A section of `f_* G` vanishes near a point if it vanishes, as a
section of `G`, near the points of the fibre. -/
theorem mem_vanishingLocus_push [UniversallyClosed f] {W : X.Etale}
    (t : G.obj.obj (op (f.etaleBaseChange.obj W))) {x : W.left}
    (hx : ∀ z : (f.etaleBaseChange.obj W).left, pullback.fst W.hom f z = x → z ∈ vanishingLocus t) :
    x ∈ vanishingLocus (F := (push κ f).obj G) (V := W) t := by
  let r : (f.etaleBaseChange.obj W).left ⟶ W.left := pullback.fst W.hom f
  have : UniversallyClosed r := inferInstanceAs (UniversallyClosed (pullback.fst W.hom f))
  let U : W.left.Opens := ⟨(r '' (vanishingLocus t : Set _)ᶜ)ᶜ,
    (r.isClosedMap _ (vanishingLocus t).isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨openSubscheme W U, openInclusion W U, (map_eq_zero_iff
    (f.etaleBaseChange.map (openInclusion W U))).2 fun u ↦ ?_, ⟨x, ?_⟩, rfl⟩
  · by_contra hu
    have h : (f.etaleBaseChange.map (openInclusion W U)).left ≫ r =
        pullback.fst (openSubscheme W U).hom f ≫ U.ι := pullback.lift_fst _ _ _
    exact (pullback.fst (openSubscheme W U).hom f u).2 ⟨_, hu, congr($h u)⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz (hx z rfl)

/-- Let `f` be universally closed. The base change map is injective on sections. -/
theorem eq_zero_of_baseChange_app_eq_zero [UniversallyClosed f] (h : IsPullback g' f' f g)
    {V : X'.Etale} (e : ((pull κ g).obj ((push κ f).obj G)).obj.obj (op V))
    (he : ((baseChange h.w).app G).hom.app (op V) e = 0) : e = 0 := by
  refine eq_zero_of_forall_mem fun x ↦ ?_
  obtain ⟨S, a, W, t, b, ⟨y, rfl⟩, hb⟩ := exists_map_pullSection_eq g e x
  rw [← mem_vanishingLocus_map, ← hb, mem_vanishingLocus_map,
    mem_vanishingLocus_pullSection_iff]
  refine mem_vanishingLocus_push G t fun z hz ↦ ?_
  let k := f'.etaleBaseChange.map b ≫ etaleSquareHom h.w W
  have hk : ((pull κ g').obj G).obj.map k.op (pullSection g' t) = 0 := by
    rw [op_comp, Functor.map_comp_apply, ← baseChange_app_pullSection]
    refine (NatTrans.naturality_apply ((baseChange h.w).app G).hom b.op _).symm.trans ?_
    refine (congrArg (((baseChange h.w).app G).hom.app (op S)) hb).trans ?_
    refine (NatTrans.naturality_apply ((baseChange h.w).app G).hom a.op _).trans ?_
    exact (congrArg _ he).trans (map_zero _)
  obtain ⟨u, hu, -⟩ := exists_preimage_of_isPullback (isPullback_of_isPullback
    (.of_hasPullback S.hom f') (.of_hasPullback W.hom f) h (left_comp_fst_comp_hom b)
    (k := k.left ≫ pullback.fst (f.etaleBaseChange.obj W).hom g')
    (map_comp_etaleSquareHom_left h.w b) (left_comp_fst_comp_hom k)) z y hz
  exact hu ▸ (mem_vanishingLocus_pullSection_iff g').1 ⟨_, k, hk, u, rfl⟩

end

section GeometricPoint

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ X} {p : Y' ⟶ Spec (.of Ω)}

/-- The direct image along an integral morphism commutes with base change to a geometric point. -/
theorem isIso_baseChange_geometricPoint [IsIntegralHom f] (h : IsPullback g' p f s)
    (G : EtaleSheaf κ Y) : IsIso ((baseChange h.w).app G) := by
  let K := (pull κ s).obj ((push κ f).obj G)
  let H := (pull κ g').obj G
  let φ : K ⟶ (push κ p).obj H := (baseChange h.w).app G
  have : Mono φ := by
    have : Mono φ.hom := by
      have (V : (Spec (.of Ω)).Etaleᵒᵖ) : Mono (φ.hom.app V) :=
        (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero (φ.hom.app V).hom).2
          (eq_zero_of_baseChange_app_eq_zero G h))
      exact NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf _ _).mono_of_mono_map (f := φ) this
  have : Epi φ := by
    refine (Sheaf.isLocallySurjective_iff_epi' _ φ).1 ⟨fun {V} d ↦
      (mem_smallEtaleTopology_iff _).2 fun x ↦ ?_⟩
    obtain ⟨v, hv⟩ := pointSmallEtaleFiberObjToPreimage_surjective (𝟙 (Spec (.of Ω)))
      (s₀ := default) rfl V ⟨x, Subsingleton.elim (α := Spec (.of Ω)) _ _⟩
    let V₀ : (Spec (.of Ω)).Etale := Etale.mk (𝟙 _)
    let a : V₀ ⟶ V := MorphismProperty.Over.homMk v.left (Over.w v)
    refine ⟨V₀, a, ?_, (default : Spec (.of Ω)), congrArg Subtype.val hv⟩
    let T := p.etaleBaseChange.obj V₀
    have : IsIntegralHom p := MorphismProperty.of_isPullback h ‹_›
    let r : T.left ⟶ Spec (.of Ω) := pullback.fst V₀.hom p
    have : IsIntegralHom r := MorphismProperty.pullback_fst _ _ ‹_›
    obtain ⟨W, t, b, hb⟩ := exists_map_pullSection_eq_of_forall g' (T := T)
      (fun q ↦ exists_section_of_isIntegral r q)
        (H.obj.map (p.etaleBaseChange.map a).op d)
    have hT : IsPullback (T.hom ≫ g') r f s := by
      have := (IsPullback.of_hasPullback V₀.hom p).flip.paste_horiz h
      rwa [show V₀.hom ≫ s = s from Category.id_comp s] at this
    obtain ⟨V₁, v₁, σ, hv₁, hσ⟩ := exists_etaleBaseChange_hom f hT W
      (b.left ≫ pullback.fst W.hom g') (left_comp_fst_comp_hom b)
    let c : V₀ ⟶ s.etaleBaseChange.obj V₁ := MorphismProperty.Over.homMk
      (pullback.lift v₁ (𝟙 _) (hv₁.trans (Category.id_comp s).symm)) (pullback.lift_snd _ _ _)
    refine ⟨K.obj.map c.op (pullSection s (G := (push κ f).obj G) (G.obj.map σ.op t)), ?_⟩
    refine (NatTrans.naturality_apply φ.hom c.op _).trans ?_
    refine (congrArg (((push κ p).obj H).obj.map c.op)
      (baseChange_app_pullSection h.w G _)).trans ?_
    refine Eq.trans ?_ hb
    let k := p.etaleBaseChange.map c ≫ etaleSquareHom h.w V₁
    have hk : k ≫ g'.etaleBaseChange.map σ = b := etaleBaseChange_hom_ext <|
      (Category.assoc _ _ _).trans <| (congrArg (k.left ≫ ·) (pullback.lift_fst _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <| hσ (k.left ≫ pullback.fst _ g')
          ((map_comp_etaleSquareHom_left h.w c).trans (congrArg (r ≫ ·) (pullback.lift_fst _ _ _)))
          (left_comp_fst_comp_hom k)
    rw [← hk, pullSection_map, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    rfl
  exact isIso_of_mono_of_epi φ

end GeometricPoint

/-- The direct image along an integral morphism commutes with base change. -/
theorem isIso_baseChange_of_isIntegralHom [IsIntegralHom f] (h : IsPullback g' f' f g)
    (G : EtaleSheaf κ Y) : IsIso ((baseChange h.w).app G) := by
  choose Ω _ _ s hs using fun x : X' ↦ exists_geometricPoint x
  have := jointlyReflectIsomorphisms_pull κ s fun x ↦ ⟨x, default, hs x⟩
  rw [this.isIso_iff]
  intro x
  have : IsIntegralHom f' := MorphismProperty.of_isPullback h ‹_›
  have h₂ : IsPullback (pullback.fst f' (s x)) (pullback.snd f' (s x)) f' (s x) :=
    .of_hasPullback _ _
  have h₁ := h₂.paste_horiz h
  have := isIso_baseChange_geometricPoint h₁ G
  have := isIso_baseChange_geometricPoint h₂ ((pull κ g').obj G)
  have e := baseChange_trans rfl rfl h.w h₂.w h₁.w G
  rw [← isIso_comp_right_iff _ ((baseChange h₂.w).app ((pull κ g').obj G)),
    ← isIso_comp_left_iff ((pullComp rfl).hom.app ((push κ f).obj G))]
  exact e ▸ inferInstance

end EtaleSheaf

/-- The derived direct image of complexes along an integral morphism commutes with base change. -/
theorem EtaleComplex.isIso_baseChange_of_isIntegralHom {κ : Type u} [CommRing κ]
    {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    [IsIntegralHom f] (h : IsPullback g' f' f g) (K : EtaleComplex κ Y) :
    IsIso ((baseChange h.w).app K) :=
  have : IsIntegralHom f' := MorphismProperty.of_isPullback h ‹_›
  have : PreservesAcyclic (EtaleSheaf.pull κ g') (EtaleSheaf.push κ f') :=
    ⟨fun _ ↦ NatIso.isIso_app_of_isIso (EtaleSheaf.push κ f').rightDerivedFunctorPlusUnit _⟩
  isIso_mate_derivedPlus_app (EtaleSheaf.pullPushAdj κ g') (EtaleSheaf.pullPushAdj κ g)
    (EtaleSheaf.pushComp h.w) (EtaleSheaf.pushComp rfl)
      (fun I _ ↦ EtaleSheaf.isIso_baseChange_of_isIntegralHom h I) K

end EtaleDuality
