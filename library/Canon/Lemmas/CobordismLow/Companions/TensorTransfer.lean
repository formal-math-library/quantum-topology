import Canon.CobordismLow.Framed.TensorFunctor
import Canon.Lemmas.CobordismLow.Transfer.CellWhisker

/-!
# The tensor product commutes with transfer

The isomorphisms with which disjoint union respects composition are made of
cylinders on one surface, so a transfer along relabellings carries them to the isomorphisms of
the relabelled bordisms.

## Main results

* `CobordismLow.FramedTwoCell.transfer_compDisjUnionIso`: transfer of the composition isomorphism.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

open FramedPoints FramedSurface
open FramedBordism (Relabelling)

variable {X X' Y Y' Z Z' U U' V V' W W' : FramedPoints}
  {a : X.Bijection U} {b : Y.Bijection V} {c : Z.Bijection W}
  {a' : X'.Bijection U'} {b' : Y'.Bijection V'} {c' : Z'.Bijection W'}

/-- Unions of glued relabellings are glued unions where the first bordisms have equal lengths. -/
theorem FramedBordism.Relabelling.glue_disjUnion {f : FramedBordism X Y}
    {f' : FramedBordism X' Y'} {g : FramedBordism Y Z} {g' : FramedBordism Y' Z'}
    {F : FramedBordism U V} {F' : FramedBordism U' V'} {G : FramedBordism V W}
    {G' : FramedBordism V' W'} (r : Relabelling a b f F) (r' : Relabelling a' b' f' F')
    (s : Relabelling b c g G) (s' : Relabelling b' c' g' G') (h : f.length = f'.length) :
    EqOn ((r.glue s).disjUnion (r'.glue s')).toFun
      ((r.disjUnion r').glue (s.disjUnion s')).toFun
      ((f.comp g).disjUnion (f'.comp g')).toSurface.carrier := by
  have hL : (f.disjUnion f').length = f.length := (congrArg (max f.length) h.symm).trans
      (max_self _)
  intro q hq
  rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · rw [toFun_disjUnion_left]
    rcases le_or_gt p.2.1 f.length with hp | hp
    · rw [toFun_glue_left _ _ hp, toFun_glue_left _ _ (q := surfaceTag 0 p) (hp.trans_eq hL.symm),
        toFun_disjUnion_left]
    · rw [toFun_glue_right _ _ hp, toFun_glue_right _ _ (q := surfaceTag 0 p) (hL.trans_lt hp)]
      simp [Relabelling.disjUnion, surfaceTag, tagPoint_left, hL]
  · rw [toFun_disjUnion_right]
    rcases le_or_gt p.2.1 f'.length with hp | hp
    · rw [toFun_glue_left _ _ hp,
        toFun_glue_left _ _ (q := surfaceTag 1 p) (hp.trans_eq (hL.trans h).symm),
        toFun_disjUnion_right]
    · rw [toFun_glue_right _ _ hp,
        toFun_glue_right _ _ (q := surfaceTag 1 p) ((hL.trans h).trans_lt hp)]
      simp [Relabelling.disjUnion, surfaceTag, tagPoint_right, hL.trans h]

namespace FramedTwoCell

/-- The transfer of the inverse of an isomorphism is the inverse of the transfer. -/
theorem transfer_inv {M N : X ⟶ Y} {M' N' : U ⟶ V} {r : Relabelling a b M M'}
    {r' : Relabelling a b N N'} (p : M ≅ N) (P : M' ≅ N') (h : transfer r r' p.hom = P.hom) :
    transfer r' r p.inv = P.inv := by
  rw [← cancel_mono P.hom, P.inv_hom_id]
  conv_lhs => rw [← h]
  rw [← transfer_comp, p.inv_hom_id, transfer_id]

/-- The transfer of an identification is an identification. -/
theorem transfer_eqToHom {M N : X ⟶ Y} {M' N' : U ⟶ V} (r : Relabelling a b M M')
    (r' : Relabelling a b N N') (h : M = N) (h' : M' = N')
    (he : EqOn r.toFun r'.toFun (FramedBordism.toSurface M).carrier) :
    transfer r r' (eqToHom h) = eqToHom h' := by
  rw [← eqToIso.hom h, ← eqToIso.hom h', eqToIso_eq_shapeIso h, eqToIso_eq_shapeIso h']
  exact transfer_shapeIso r r' _ _ he

variable {f f₁ : X ⟶ Y} {g g₁ : Y ⟶ Z} {F F₁ : U ⟶ V} {G G₁ : V ⟶ W}

/-- Transfer of a horizontal composite of isomorphisms. -/
theorem transfer_horizIso {r : Relabelling a b f F} {r₁ : Relabelling a b f₁ F₁}
    {s : Relabelling b c g G} {s₁ : Relabelling b c g₁ G₁} {p : f ≅ f₁} {P : F ≅ F₁}
    {q : g ≅ g₁} {Q : G ≅ G₁} (hp : transfer r r₁ p.hom = P.hom)
    (hq : transfer s s₁ q.hom = Q.hom) :
    transfer (r.glue s) (r₁.glue s₁) (horizIso p q).hom = (horizIso P Q).hom := by
  simp only [horizIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [transfer_comp _ (r₁.glue s), transfer_whiskerRight, transfer_whiskerLeft, hp, hq]

variable {f' f₁' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {F' F₁' : U' ⟶ V'} {G' : V' ⟶ W'}

/-- Transfer of a disjoint union of isomorphisms. -/
theorem transfer_sumIso {r : Relabelling a b f F} {r₁ : Relabelling a b f₁ F₁}
    {r' : Relabelling a' b' f' F'} {r₁' : Relabelling a' b' f₁' F₁'} {p : f ≅ f₁} {P : F ≅ F₁}
    {p' : f' ≅ f₁'} {P' : F' ≅ F₁'} (hp : transfer r r₁ p.hom = P.hom)
    (hp' : transfer r' r₁' p'.hom = P'.hom) :
    transfer (r.disjUnion r') (r₁.disjUnion r₁') (sumIso p p').hom = (sumIso P P').hom :=
  (transfer_disjUnion _ _ _ _ _ _).trans (congr_arg₂ disjUnion hp hp')

/-- Transfer of the composition isomorphism of disjoint union, made at any two common lengths. -/
theorem transfer_lengthenedIso (r : Relabelling a b f F) (r' : Relabelling a' b' f' F')
    (s : Relabelling b c g G) (s' : Relabelling b' c' g' G') {L K L₁ K₁ : ℝ} (hL : L = L₁)
    (hK : K = K₁) (h₁ : FramedBordism.length f ≤ L) (h₂ : FramedBordism.length f' ≤ L)
    (h₃ : FramedBordism.length g ≤ K) (h₄ : FramedBordism.length g' ≤ K)
    (k₁ : FramedBordism.length F ≤ L₁) (k₂ : FramedBordism.length F' ≤ L₁)
    (k₃ : FramedBordism.length G ≤ K₁) (k₄ : FramedBordism.length G' ≤ K₁) :
    transfer ((r.glue s).disjUnion (r'.glue s')) ((r.disjUnion r').glue (s.disjUnion s'))
      (lengthenedIso (f := f) (f' := f') (g := g) (g' := g')
        (f₁ := FramedBordism.withLength f L h₁)
        (f₁' := FramedBordism.withLength f' L h₂) (g₁ := FramedBordism.withLength g K h₃)
        (g₁' := FramedBordism.withLength g' K h₄) (shapeIso _ _ rfl) (shapeIso _ _ rfl)
        (shapeIso _ _ rfl) (shapeIso _ _ rfl) rfl).hom =
      (lengthenedIso (f := F) (f' := F') (g := G) (g' := G')
        (f₁ := FramedBordism.withLength F L₁ k₁)
        (f₁' := FramedBordism.withLength F' L₁ k₂) (g₁ := FramedBordism.withLength G K₁ k₃)
        (g₁' := FramedBordism.withLength G' K₁ k₄) (shapeIso _ _ rfl) (shapeIso _ _ rfl)
        (shapeIso _ _ rfl) (shapeIso _ _ rfl) rfl).hom := by
  subst hL hK
  set rL := r.withLength L h₁ k₁
  set rL' := r'.withLength L h₂ k₂
  set sK := s.withLength K h₃ k₃
  set sK' := s'.withLength K h₄ k₄
  have hf := transfer_shapeIso r rL rfl rfl fun _ _ ↦ rfl
  have hf' := transfer_shapeIso r' rL' rfl rfl fun _ _ ↦ rfl
  have hg := transfer_shapeIso s sK rfl rfl fun _ _ ↦ rfl
  have hg' := transfer_shapeIso s' sK' rfl rfl fun _ _ ↦ rfl
  simp only [lengthenedIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [transfer_comp _ ((rL.glue sK).disjUnion (rL'.glue sK')),
    transfer_comp _ ((rL.disjUnion rL').glue (sK.disjUnion sK')),
    transfer_eqToHom _ _ _ _ (rL.glue_disjUnion rL' sK sK' rfl),
    transfer_inv _ _ (transfer_horizIso (transfer_sumIso hf hf') (transfer_sumIso hg hg')),
    transfer_sumIso (transfer_horizIso hf hg) (transfer_horizIso hf' hg')]

/-- Transfer along relabellings carries the composition isomorphism of disjoint union to that of
the relabelled bordisms. -/
theorem transfer_compDisjUnionIso (r : Relabelling a b f F) (r' : Relabelling a' b' f' F')
    (s : Relabelling b c g G) (s' : Relabelling b' c' g' G') :
    transfer ((r.glue s).disjUnion (r'.glue s')) ((r.disjUnion r').glue (s.disjUnion s'))
      (compDisjUnionIso f f' g g').hom = (compDisjUnionIso F F' G G').hom :=
  transfer_lengthenedIso r r' s s' (congr_arg₂ max r.length_eq r'.length_eq)
    (congr_arg₂ max s.length_eq s'.length_eq) _ _ _ _ _ _ _ _

end FramedTwoCell

end CobordismLow
