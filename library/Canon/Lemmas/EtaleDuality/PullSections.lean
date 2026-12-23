import Canon.Lemmas.ComplementaryLemmas.EtalePush.GeometricFibre
import Canon.Lemmas.ComplementaryLemmas.EtalePush.StalkMap
import Canon.Lemmas.EtaleDuality.Noetherian.Generator
import Canon.Lemmas.EtaleDuality.Stalk

/-!
# Sections of inverse images of étale sheaves

Let `p : Y' ⟶ Y` be a morphism of schemes and `G` an étale sheaf on `Y`. A section of `G` has an
inverse image, which is a section of `p^* G`.

## Main definitions

* `EtaleDuality.EtaleSheaf.pullSection`: the inverse image of a section.

## Main results

* `EtaleDuality.EtaleSheaf.exists_map_pullSection_eq`: locally, all sections of `p^* G` are inverse
  images of sections of `G`.
* `EtaleDuality.EtaleSheaf.mem_vanishingLocus_pullSection_iff`: the inverse image of a section
  vanishes where the section vanishes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleSheaf

variable {κ : Type u} [CommRing κ] {Y Y' : Scheme.{u}} (p : Y' ⟶ Y) {G : EtaleSheaf κ Y}

/-- The inverse image of a section. -/
def pullSection {W : Y.Etale} (t : G.obj.obj (op W)) :
    ((pull κ p).obj G).obj.obj (op (p.etaleBaseChange.obj W)) :=
  ((pullPushAdj κ p).unit.app G).hom.app (op W) t

/-- Inverse images of sections commute with restriction. -/
theorem pullSection_map {W W' : Y.Etale} (f : W' ⟶ W) (t : G.obj.obj (op W)) :
    pullSection p (G.obj.map f.op t) =
      ((pull κ p).obj G).obj.map (p.etaleBaseChange.map f).op (pullSection p t) :=
  NatTrans.naturality_apply ((pullPushAdj κ p).unit.app G).hom f.op t

/-- Locally, every section of an inverse image is the inverse image of a section. -/
theorem exists_map_pullSection_eq {T : Y'.Etale} (d : ((pull κ p).obj G).obj.obj (op T))
    (x : T.left) : ∃ (S : Y'.Etale) (a : S ⟶ T) (W : Y.Etale) (t : G.obj.obj (op W))
      (b : S ⟶ p.etaleBaseChange.obj W), x ∈ Set.range a.left ∧
        ((pull κ p).obj G).obj.map b.op (pullSection p t) = ((pull κ p).obj G).obj.map a.op d := by
  obtain ⟨Ω, _, _, ξ, rfl⟩ := exists_geometricPoint x
  let s : Spec (.of Ω) ⟶ Y' := ξ ≫ T.hom
  have := initiallySmall_elements_fiber p s
  let Φ := pointSmallEtale s
  let z : Φ.fiber.obj T := Over.homMk ξ
  let H := (pull κ p).obj G
  obtain ⟨q, hq⟩ := (ConcreteCategory.bijective_of_isIso ((Φ.sheafFiberComapIso p.etaleBaseChange
    (coverPreserving_etaleBaseChange p) (ModuleCat.{u} κ)).hom.app G)).2
      (Φ.toPresheafFiber T z H.obj d)
  obtain ⟨W, w, t, rfl⟩ := (Φ.comap p.etaleBaseChange
    (coverPreserving_etaleBaseChange p)).toPresheafFiber_jointly_surjective q
  have h : Φ.toPresheafFiber _ w H.obj (pullSection p t) = Φ.toPresheafFiber T z H.obj d :=
    (ConcreteCategory.congr_hom (toPresheafFiber_sheafFiberComapIso Φ p.etaleBaseChange
      (coverPreserving_etaleBaseChange p) G W w) t).symm.trans hq
  obtain ⟨⟨S₀, s₀⟩, ⟨f, hf⟩, ⟨g, hg⟩, -⟩ := IsCofilteredOrEmpty.cone_objs (C := Φ.fiber.Elements)
    ⟨_, w⟩ ⟨T, z⟩
  have hf : Φ.fiber.map f s₀ = w := hf
  have hg : Φ.fiber.map g s₀ = z := hg
  rw [← hf, ← hg, ← Φ.toPresheafFiber_w_apply, ← Φ.toPresheafFiber_w_apply,
    Φ.toPresheafFiber_eq_iff'] at h
  obtain ⟨S, c, s₁, hs₁, h⟩ := h
  have hz : Φ.fiber.map g (Φ.fiber.map c s₁) = z := by rw [hs₁, hg]
  refine ⟨S, c ≫ g, W, t, c ≫ f, ⟨s₁.left (default : Spec (.of Ω)),
    congr(($hz).left (default : Spec (.of Ω)))⟩, ?_⟩
  rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact h

/-- The inverse image of a section vanishes near a point if and only if the section vanishes near
the image of this point. -/
theorem mem_vanishingLocus_pullSection_iff {W : Y.Etale} {t : G.obj.obj (op W)}
    {w : (p.etaleBaseChange.obj W).left} :
    w ∈ vanishingLocus (pullSection p t) ↔ pullback.fst W.hom p w ∈ vanishingLocus t := by
  constructor
  · rintro ⟨T, f, hf, x, rfl⟩
    obtain ⟨Ω, _, _, ξ, rfl⟩ := exists_geometricPoint x
    let s : Spec (.of Ω) ⟶ Y' := ξ ≫ T.hom
    have := initiallySmall_elements_fiber p s
    let Φ := pointSmallEtale s
    let z : Φ.fiber.obj T := Over.homMk ξ
    let H := (pull κ p).obj G
    let α := (Φ.sheafFiberComapIso p.etaleBaseChange
      (coverPreserving_etaleBaseChange p) (ModuleCat.{u} κ)).hom.app G
    let Φ' := Φ.comap p.etaleBaseChange (coverPreserving_etaleBaseChange p)
    have h : α (Φ'.toPresheafFiber W (Φ.fiber.map f z) G.obj t) = 0 := by
      refine (ConcreteCategory.congr_hom (toPresheafFiber_sheafFiberComapIso Φ p.etaleBaseChange
        (coverPreserving_etaleBaseChange p) G W (Φ.fiber.map f z)) t).trans ?_
      refine (Φ.toPresheafFiber_w_apply f z H.obj (pullSection p t)).symm.trans ?_
      exact (congrArg _ hf).trans (map_zero _)
    have h' : Φ'.toPresheafFiber W (Φ.fiber.map f z) G.obj t =
        Φ'.toPresheafFiber W (Φ.fiber.map f z) G.obj 0 := by
      rw [map_zero]
      exact (ConcreteCategory.bijective_of_isIso α).1 (h.trans (map_zero α.hom).symm)
    obtain ⟨W₁, c, w₁, hw₁, hc⟩ := (Φ'.toPresheafFiber_eq_iff' _ _ _ _).1 h'
    have hc' : (p.etaleBaseChange.map c).left ≫ pullback.fst W.hom p =
        pullback.fst W₁.hom p ≫ c.left := pullback.lift_fst _ _ _
    refine ⟨W₁, c, hc.trans (map_zero _), pullback.fst W₁.hom p (w₁.left (default : Spec (.of Ω))),
      congr($hc' (w₁.left (default : Spec (.of Ω)))).symm.trans ?_⟩
    exact congr(pullback.fst W.hom p (($hw₁).left (default : Spec (.of Ω))))
  · rintro ⟨V, c, hc, v, hv⟩
    let P := pullback (pullback.fst W.hom p) c.left
    let q : P ⟶ (p.etaleBaseChange.obj V).left := pullback.lift (pullback.snd _ _)
      (pullback.fst _ _ ≫ pullback.snd W.hom p) (by
        rw [Category.assoc, ← pullback.condition, ← MorphismProperty.Over.w c,
          pullback.condition_assoc])
    have hq : q ≫ (p.etaleBaseChange.map c).left = pullback.fst _ _ := by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.left)
          (pullback.lift_fst _ _ _)).trans pullback.condition.symm)
      · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd _ _ _))
    obtain ⟨u, rfl, -⟩ := Pullback.exists_preimage_pullback w v hv.symm
    refine ⟨_, p.etaleBaseChange.map c, ?_, q u, congr($hq u)⟩
    rw [← pullSection_map, hc]
    exact map_zero (((pullPushAdj κ p).unit.app G).hom.app (op V)).hom

/-- Every section of an inverse image over a scheme whose étale covers have sections is the inverse
image of a section. -/
theorem exists_map_pullSection_eq_of_forall {T : Y'.Etale}
    (hT : ∀ {Z : Scheme.{u}} (q : Z ⟶ T.left) [AlgebraicGeometry.Etale q] [Surjective q],
      ∃ s : T.left ⟶ Z, s ≫ q = 𝟙 _)
    (d : ((pull κ p).obj G).obj.obj (op T)) :
    ∃ (W : Y.Etale) (t : G.obj.obj (op W)) (b : T ⟶ p.etaleBaseChange.obj W),
      ((pull κ p).obj G).obj.map b.op (pullSection p t) = d := by
  choose S a W t b hx h using exists_map_pullSection_eq p d
  obtain ⟨t', ht'⟩ := exists_forall_map_toDisjointUnion (F := G) W t
  let H := (pull κ p).obj G
  let q : disjointUnion S ⟶ T := fromDisjointUnion a
  let c : disjointUnion S ⟶ p.etaleBaseChange.obj (disjointUnion W) :=
    fromDisjointUnion fun x ↦ b x ≫ p.etaleBaseChange.map (toDisjointUnion W x)
  have : Surjective q.left := ⟨fun x ↦ by
    obtain ⟨y, hy⟩ := hx x
    exact ⟨(toDisjointUnion S x).left y, congr(($(toDisjointUnion_comp a x)).left y).trans hy⟩⟩
  obtain ⟨s, hs⟩ := hT q.left
  let s' : T ⟶ disjointUnion S := MorphismProperty.Over.homMk s
    ((congrArg (s ≫ ·) (MorphismProperty.Over.w q)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T.hom) hs).trans (Category.id_comp _))))
  have hs' : s' ≫ q = 𝟙 T := MorphismProperty.Over.Hom.ext hs
  have key : H.obj.map c.op (pullSection p t') = H.obj.map q.op d := by
    refine eq_of_forall_map_toDisjointUnion fun x ↦ ?_
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      toDisjointUnion_comp, toDisjointUnion_comp, op_comp, Functor.map_comp_apply,
      ← pullSection_map, ht', h]
  refine ⟨_, t', s' ≫ c, ?_⟩
  rw [op_comp, Functor.map_comp_apply]
  refine (congrArg (H.obj.map s'.op) key).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp, hs', op_id, H.obj.map_id]
  rfl

end EtaleDuality.EtaleSheaf
