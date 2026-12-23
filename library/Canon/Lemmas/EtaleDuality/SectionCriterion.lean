import Canon.Lemmas.EtaleDuality.PullSections

/-!
# A criterion for inverse images of étale sheaves in terms of sections

A morphism `u : F ⟶ g_* G` of étale sheaves has an adjoint `g^* F ⟶ G`. This adjoint is an
isomorphism if and only if the sections of `G` come from sections of `F`, locally, and a section of
`F` vanishes where its image in `G` does. It suffices to look at affine étale schemes.

## Main results

* `EtaleDuality.exists_affineEtale_etaleBaseChange`: a morphism to the base change of an étale
  scheme comes from affine étale schemes, locally.
* `EtaleDuality.EtaleSheaf.isIso_homEquiv_symm_iff`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

variable {X Y : Scheme.{u}}

/-- Every point of an étale scheme has an affine étale neighbourhood. -/
theorem exists_affineEtale (T : X.Etale) (x : T.left) :
    ∃ (c : X.AffineEtale) (a : (AffineEtale.Spec X).obj c ⟶ T), x ∈ Set.range a.left := by
  obtain ⟨_, _, ⟨⟨c, a, b, rfl⟩⟩, z, rfl⟩ := (mem_smallEtaleTopology_iff _).1
    ((AffineEtale.Spec X).is_cover_of_isCoverDense X.smallEtaleTopology T) x
  exact ⟨c, b, a.left z, rfl⟩

/-- A morphism to the base change of an étale scheme comes from affine étale schemes, locally. -/
theorem exists_affineEtale_etaleBaseChange {g : Y ⟶ X} {S : Y.Etale} {W : X.Etale}
    (b : S ⟶ g.etaleBaseChange.obj W) (y : S.left) :
    ∃ (c : Y.AffineEtale) (a : (AffineEtale.Spec Y).obj c ⟶ S) (d : X.AffineEtale)
      (i : (AffineEtale.Spec X).obj d ⟶ W)
      (e : (AffineEtale.Spec Y).obj c ⟶ g.etaleBaseChange.obj ((AffineEtale.Spec X).obj d)),
        y ∈ Set.range a.left ∧ a ≫ b = e ≫ g.etaleBaseChange.map i := by
  obtain ⟨d, i, v, hv⟩ := exists_affineEtale W (pullback.fst W.hom g (b.left y))
  let P := pullback (b.left ≫ pullback.fst W.hom g) i.left
  let p₁ : P ⟶ S.left := pullback.fst _ _
  let p₂ : P ⟶ ((AffineEtale.Spec X).obj d).left := pullback.snd _ _
  have : AlgebraicGeometry.Etale p₁ := inferInstance
  let T : Y.Etale := Etale.mk (p₁ ≫ S.hom)
  obtain ⟨z, rfl, -⟩ := Pullback.exists_preimage_pullback (f := b.left ≫ pullback.fst W.hom g)
    (g := i.left) y v hv.symm
  obtain ⟨c, a, t, rfl⟩ := exists_affineEtale T z
  let q : T ⟶ S := MorphismProperty.Over.homMk p₁
  have h₁ : p₂ ≫ ((AffineEtale.Spec X).obj d).hom = p₁ ≫ S.hom ≫ g := by
    rw [← MorphismProperty.Over.w i, ← MorphismProperty.Over.w b]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom)
      pullback.condition.symm).trans ((Category.assoc _ _ _).trans (congrArg (p₁ ≫ ·) ?_)))
    exact (Category.assoc _ _ _).trans
      ((congrArg (b.left ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  let r : T ⟶ g.etaleBaseChange.obj ((AffineEtale.Spec X).obj d) :=
    MorphismProperty.Over.homMk (pullback.lift p₂ (p₁ ≫ S.hom)
      (h₁.trans (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
  have h₂ : q ≫ b = r ≫ g.etaleBaseChange.map i := by
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans (pullback.condition.trans ?_)
      refine Eq.trans ?_ ((congrArg (r.left ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)
      exact (congrArg (· ≫ i.left) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (p₁ ≫ ·) (MorphismProperty.Over.w b)).trans ?_)
      refine Eq.trans ?_ ((congrArg (r.left ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)
      exact (pullback.lift_snd _ _ _).symm
  exact ⟨c, a ≫ q, d, i, a ≫ r, ⟨t, rfl⟩, (Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) h₂).trans (Category.assoc _ _ _).symm)⟩

namespace EtaleSheaf

variable {κ : Type u} [CommRing κ] {g : Y ⟶ X} {F : EtaleSheaf κ X} {G : EtaleSheaf κ Y}
  (u : F ⟶ (push κ g).obj G)

/-- The adjoint of `u : F ⟶ g_* G` takes the inverse image of a section to its image under `u`. -/
theorem homEquiv_symm_map_pullSection {S : Y.Etale} {W : X.Etale}
    (b : S ⟶ g.etaleBaseChange.obj W) (s : F.obj.obj (op W)) :
    (((pullPushAdj κ g).homEquiv F G).symm u).hom.app (op S)
        (((pull κ g).obj F).obj.map b.op (pullSection g s)) =
      G.obj.map b.op (u.hom.app (op W) s) := by
  let v := ((pullPushAdj κ g).homEquiv F G).symm u
  have h : (pullPushAdj κ g).unit.app F ≫ (push κ g).map v = u :=
    ((pullPushAdj κ g).homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ u)
  refine (NatTrans.naturality_apply v.hom b.op _).trans (congrArg (G.obj.map b.op) ?_)
  exact congr(($h).hom.app (op W) s)

/-- **A criterion for inverse images** in terms of sections. -/
theorem isIso_homEquiv_symm_iff : IsIso (((pullPushAdj κ g).homEquiv F G).symm u) ↔
    (∀ (T : Y.AffineEtale) (t : G.obj.obj (op ((AffineEtale.Spec Y).obj T)))
      (x : ((AffineEtale.Spec Y).obj T).left), ∃ (S : Y.AffineEtale) (a : S ⟶ T)
        (W : X.AffineEtale) (s : F.obj.obj (op ((AffineEtale.Spec X).obj W)))
        (b : (AffineEtale.Spec Y).obj S ⟶ g.etaleBaseChange.obj ((AffineEtale.Spec X).obj W)),
          x ∈ Set.range ((AffineEtale.Spec Y).map a).left ∧
            G.obj.map b.op (u.hom.app _ s) = G.obj.map ((AffineEtale.Spec Y).map a).op t) ∧
    ∀ (W : X.AffineEtale) (s : F.obj.obj (op ((AffineEtale.Spec X).obj W)))
      (w : (g.etaleBaseChange.obj ((AffineEtale.Spec X).obj W)).left),
        w ∈ vanishingLocus (F := G) (u.hom.app _ s) → pullback.fst _ g w ∈ vanishingLocus s := by
  let v := ((pullPushAdj κ g).homEquiv F G).symm u
  let H := (pull κ g).obj F
  have hG {T₁ T₂ T₃ : Y.Etale} (a : T₁ ⟶ T₂) (b : T₂ ⟶ T₃) (t : G.obj.obj (op T₃)) :
      G.obj.map a.op (G.obj.map b.op t) = G.obj.map (a ≫ b).op t :=
    (Functor.map_comp_apply G.obj b.op a.op t).symm
  have hu {S : Y.Etale} {W W' : X.Etale} (b : S ⟶ g.etaleBaseChange.obj W') (i : W' ⟶ W)
      (s : F.obj.obj (op W)) : G.obj.map b.op (u.hom.app (op W') (F.obj.map i.op s)) =
        G.obj.map (b ≫ g.etaleBaseChange.map i).op (u.hom.app (op W) s) :=
    (congrArg (G.obj.map b.op) (NatTrans.naturality_apply u.hom i.op s)).trans (hG _ _ _)
  have hv {S T : Y.Etale} {W : X.Etale} {b : S ⟶ g.etaleBaseChange.obj W} {s : F.obj.obj (op W)}
      {a : S ⟶ T} {z : H.obj.obj (op T)} (h : H.obj.map b.op (pullSection g s) = H.obj.map a.op z) :
      G.obj.map b.op (u.hom.app (op W) s) = G.obj.map a.op (v.hom.app (op T) z) :=
    (homEquiv_symm_map_pullSection u b s).symm.trans ((congrArg _ h).trans
      (NatTrans.naturality_apply v.hom a.op z))
  refine ⟨fun _ ↦ ⟨fun T t x ↦ ?_, fun W s w hw ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨S, a, W, s, b, ⟨y, rfl⟩, h⟩ := exists_map_pullSection_eq g ((inv v).hom.app _ t) x
    obtain ⟨c, a', d, i, e, ⟨y, rfl⟩, h'⟩ := exists_affineEtale_etaleBaseChange b y
    obtain ⟨a'', h''⟩ := (AffineEtale.Spec Y).map_surjective (a' ≫ a)
    refine ⟨c, a'', d, F.obj.map i.op s, e, ⟨y, congr(($h'').left y)⟩, ?_⟩
    have h₁ : v.hom.app _ ((inv v).hom.app (op ((AffineEtale.Spec Y).obj T)) t) = t :=
      congr($(IsIso.inv_hom_id v).hom.app _ t)
    rw [h'', hu, ← h', ← hG, hv h, h₁, hG]
  · obtain ⟨S, f, hf, hw⟩ := hw
    refine (mem_vanishingLocus_pullSection_iff g).1 ⟨S, f, ?_, hw⟩
    have h₁ := (homEquiv_symm_map_pullSection u f s).trans hf
    refine congr($(IsIso.hom_inv_id v).hom.app _ _).symm.trans ((congrArg _ h₁).trans ?_)
    exact map_zero ((inv v).hom.app (op S)).hom
  · have : Sheaf.IsLocallySurjective v := ⟨fun {T} t ↦ (mem_smallEtaleTopology_iff _).2 fun x ↦ by
      obtain ⟨c, i, x, rfl⟩ := exists_affineEtale T x
      obtain ⟨S, a, W, s, b, ⟨y, rfl⟩, h⟩ := h₁ c (G.obj.map i.op t) x
      refine ⟨_, (AffineEtale.Spec Y).map a ≫ i, ⟨H.obj.map b.op (pullSection g s), ?_⟩, y, rfl⟩
      exact (homEquiv_symm_map_pullSection u b s).trans (h.trans (hG _ _ _))⟩
    refine (Sheaf.isLocallyBijective_iff_isIso v).1 ⟨Presheaf.isLocallyInjective_of_injective _ _
      fun T ↦ (injective_iff_map_eq_zero (v.hom.app T).hom).2 fun z hz ↦
        eq_zero_of_forall_mem fun x ↦ ?_, this⟩
    obtain ⟨S, a, W, s, b, ⟨y, rfl⟩, h⟩ := exists_map_pullSection_eq g z x
    obtain ⟨c, a', d, i, e, ⟨y, rfl⟩, h'⟩ := exists_affineEtale_etaleBaseChange b y
    have h₃ : G.obj.map e.op (u.hom.app _ (F.obj.map i.op s)) = 0 := by
      rw [hu, ← h', ← hG, hv h]
      exact (congrArg (G.obj.map a'.op) ((congrArg (G.obj.map a.op) hz).trans
        (map_zero (G.obj.map a.op).hom))).trans (map_zero (G.obj.map a'.op).hom)
    have h₄ := (mem_vanishingLocus_pullSection_iff g).2 (h₂ d _ (e.left y) ⟨_, e, h₃, y, rfl⟩)
    rw [pullSection_map, mem_vanishingLocus_map] at h₄
    have h₅ : b.left (a'.left y) ∈ vanishingLocus (pullSection g s) := by
      rwa [show b.left (a'.left y) = (g.etaleBaseChange.map i).left (e.left y) from
        congr(($h').left y)]
    rwa [← mem_vanishingLocus_map, h, mem_vanishingLocus_map] at h₅

end EtaleSheaf

end EtaleDuality
