import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PointwiseColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit

/-!
# Cocones under left extended diagrams

Restriction of cocones under a diagram left extended along a full inclusion is a trivial
fibration. Only the first vertices of the new simplices matter, which are vertices of the
diagram, so nothing is asked of constant cocones.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.8.

## Main results

* `Canon.NerveSection.rlp_reindex_of_isLeftExtendedMap`
* `Canon.NerveSection.isColimitCylinder_precomp_iff_of_isLeftExtendedMap`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {X : SSet.{u}} [SSet.Quasicategory X] {K L : Type} [SmallCategory K] [SmallCategory L]
  (j : K ⥤ L) [j.Full] [j.Faithful] (F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X)

open SSet in
/-- Restriction of cocones under a left extended map along a full inclusion is a trivial
fibration. -/
theorem rlp_reindex_of_isLeftExtendedMap (hj : Function.Injective j.obj)
    (hext : IsLeftExtendedMap j F) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coconeSpace_o.reindex (SSet.uliftFunctor.{u, 0}.map (nerveMap j)) F) := by
  have := mono_uliftFunctor_map_nerveMap.{u} j hj
  refine coconeSpace_o.rlp_reindex_of_extension _ F fun n a k k₀ k₁ ↦ ?_
  let R := Subcomplex.range (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
  let U := R.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let C := U.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have w := coconeEnds_compat U F a k k₀ k₁
  have hC := Subcomplex.unionProd.isPushout U (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let f : (C : SSet.{u}) ⟶ X := hC.desc (coconeEnds F a) k w
  let P : SSet.{0} := (Δ[n] : SSet.{0}) ⊗ Δ[1]
  let A : P.Subcomplex := (∂Δ[n]).unionProd ∂Δ[1]
  let R₀ : (nerve L).Subcomplex := Subcomplex.range (nerveMap j)
  -- the point of the cylinder given by two simplices and a chain
  let pt : ∀ {m}, P.obj m → (nerve L).obj m →
      ((SSet.uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[n]) ⊗ Δ[1]).obj m := fun {m} y b ↦
    ((⟨b⟩, (stdSimplexUliftIso n).hom.app m ⟨y.1⟩), (stdSimplexUliftIso 1).hom.app m ⟨y.2⟩)
  have fk : ∀ {m} (z : (U : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m)
      (hz : ((z.1, e) : ((_ ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj m) ∈ C.obj m),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc (coconeEnds F a) k w) m)
      ((z, e) : ((U : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : ((_ ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}).obj m) (hp : p ∈ C.obj m)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m),
      f.app m ⟨p, hp⟩ = if stdSimplex.asOrderHom p.2 0 = 0 then F.app m p.1.1
        else a.app m p.1.2 := fun {m} p hp he ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc (coconeEnds F a) k w) m)
      ((p.1, ⟨p.2, he⟩) : ((_ ⊗ Δ[n]) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  have up₁ : ∀ {m} {e : (Δ[1] : SSet.{0}).obj m},
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m →
      (stdSimplexUliftIso 1).hom.app m ⟨e⟩ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
    fun h ↦ h
  have mem : ∀ {m} (y : P.obj m) (b : (nerve L).obj m),
      ((y, b) : (P ⊗ nerve L).obj m) ∈ (A.unionProd R₀).obj m → pt y b ∈ C.obj m := by
    rintro m y b (⟨-, b', hb⟩ | ⟨hy, -⟩)
    · exact Or.inr ⟨Or.inr ⟨⟨⟨b'⟩, congrArg ULift.up hb⟩, trivial⟩, trivial⟩
    · exact hy.imp (fun h ↦ ⟨trivial, h.2⟩) fun h ↦ ⟨Or.inl ⟨trivial, h.1⟩, trivial⟩
  let g : SSet.uliftFunctor.{u, 0}.obj (A.unionProd R₀ : SSet.{0}) ⟶ X :=
    { app m := ↾fun z ↦ f.app m ⟨pt z.down.1.1 z.down.1.2, mem _ _ z.down.2⟩
      naturality m m' φ := ConcreteCategory.hom_ext _ _ fun z ↦
        (NatTrans.naturality_apply f φ
          (⟨pt z.down.1.1 z.down.1.2, mem _ _ z.down.2⟩ : (C : SSet.{u}).obj m)) }
  have hvert : ∀ v : P _⦋0⦌, v ∈ A.obj _ := fun v ↦ Or.inl ⟨trivial, by
    rw [boundary_obj_eq_univ 0 1]; trivial⟩
  obtain ⟨t, ht⟩ := exists_extension_firstVertex (A := A)
    (p := (SSet.const (ComposableArrows.mk₀ ⟨⟨⟩⟩) : P ⟶ nerve (Discrete PUnit.{1})))
    (F := (Functor.const (Discrete PUnit.{1})).obj X) (fun _ ↦ ‹SSet.Quasicategory X›) j hvert
    (ofMap g) fun m x _ hxA v hv φ hφ c h ↦ by
      obtain rfl := hv.trans (first_vertex_of_notMem_boundary hxA)
      suffices e' : constPush ((ofMap g).pullback φ) (by
          rw [← Category.assoc, hφ]; exact vertexIncl_comp _) ≫
          ((Functor.const (Discrete PUnit.{1})).obj X).map h = F from e' ▸ hext
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
      change f.app l ⟨pt (φ.app l b).1.1 (φ.app l b).1.2, _⟩ = F.app l ⟨b⟩
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hφ l) b
      have e₂ : (φ.app l b).1.2 = b := congrArg Prod.snd e
      have e₁ : (φ.app l b).1.1.2 = (Δ[1] : SSet.{0}).map
          (SimplexCategory.const l.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0) :=
        congrArg (fun q : (P ⊗ nerve L).obj l ↦ q.1.2) e
      refine (fe _ _ (up₁ ?_)).trans ((if_pos ?_).trans ?_)
      · rw [e₁]
        exact (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (by
          rw [boundary_obj_eq_univ 0 1]; trivial)
      · show stdSimplex.asOrderHom
          ((stdSimplexUliftIso 1).hom.app l ⟨(φ.app l b).1.1.2⟩) 0 = 0
        rw [e₁]
        rfl
      · show F.app l ⟨(φ.app l b).1.2⟩ = _
        rw [e₂]
  let q : (SSet.uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[n]) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{u, 0}.obj (P ⊗ nerve L) :=
    { app m := ↾fun p ↦ ⟨((((stdSimplexUliftIso n).inv.app m p.1.2).down,
        ((stdSimplexUliftIso 1).inv.app m p.2).down), p.1.1.down)⟩ }
  have hv : ∀ e : (Δ[1] : SSet.{0}) _⦋0⦌,
      e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := fun e ↦ by
    rw [boundary_obj_eq_univ 0 1]; trivial
  refine ⟨q ≫ t.toMap, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, x⟩ ↦ ?_
    have he : ((stdSimplexUliftIso 1).inv.app m ((ι₀ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]).app m x).2).down ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m :=
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv (stdSimplex.obj₀Equiv.symm 0))
    refine (ht ⟨((_, _), b), Or.inr ⟨Or.inl ⟨trivial, he⟩, trivial⟩⟩).trans ?_
    exact (fe (pt _ _) _ (up₁ he)).trans (if_pos rfl)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, x⟩ ↦ ?_
    have he : ((stdSimplexUliftIso 1).inv.app m ((ι₁ : Δ[n] ⟶ Δ[n] ⊗ Δ[1]).app m x).2).down ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m :=
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map _ (hv (stdSimplex.obj₀Equiv.symm 1))
    refine (ht ⟨((_, _), b), Or.inr ⟨Or.inl ⟨trivial, he⟩, trivial⟩⟩).trans ?_
    exact (fe (pt _ _) _ (up₁ he)).trans (if_neg one_ne_zero)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨b⟩, x⟩, hz⟩, e⟩ ↦ ?_
    rcases hz with ⟨-, hx⟩ | ⟨⟨⟨b'⟩, hb⟩, -⟩
    · refine (ht ⟨((((stdSimplexUliftIso n).inv.app m x).down,
        ((stdSimplexUliftIso 1).inv.app m e).down), b),
          Or.inr ⟨Or.inr ⟨hx, trivial⟩, trivial⟩⟩).trans ?_
      exact fk ⟨(⟨b⟩, x), Or.inl ⟨trivial, hx⟩⟩ e _
    · obtain rfl : (nerveMap j).app m b' = b := congrArg ULift.down hb
      refine (ht ⟨((((stdSimplexUliftIso n).inv.app m x).down,
        ((stdSimplexUliftIso 1).inv.app m e).down), (nerveMap j).app m b'),
          Or.inl ⟨trivial, b', rfl⟩⟩).trans ?_
      exact fk ⟨(⟨(nerveMap j).app m b'⟩, x), Or.inr ⟨⟨⟨b'⟩, rfl⟩, trivial⟩⟩ e _

/-- A cylinder under a left extended map is a colimit exactly when its restriction along the
inclusion is. -/
theorem isColimitCylinder_precomp_iff_of_isLeftExtendedMap (hj : Function.Injective j.obj)
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) (hext : IsLeftExtendedMap j (SSet.ι₀ ≫ k)) :
    SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap j) ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder k z :=
  SSet.IsColimitCylinder.precomp_iff_of_rlp hk _
    (rlp_reindex_of_isLeftExtendedMap j (SSet.ι₀ ≫ k) hj hext)

end Canon.NerveSection
