/-
The idempotent complete Deligne product along equivalences.
-/
import Canon.TensorCat.DeligneIdempotent
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The idempotent complete Deligne product along equivalences

Let `a : C ⥤ C'`, `b : D ⥤ D'` and `e : E ⥤ E'` be linear equivalences and let the functors
`T : C × D ⥤ E` and `T' : C' × D' ⥤ E'` agree along them.  If `T` exhibits `E` as the product of
`C` and `D`, then `T'` exhibits `E'` as the product of `C'` and `D'`.
-/

namespace TensorCat.IsKaroubiDeligneProduct

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {C' : Type u₄} [Category.{v} C'] [Preadditive C'] [Linear k C']
  {D' : Type u₅} [Category.{v} D'] [Preadditive D'] [Linear k D']
  {E' : Type u₆} [Category.{v} E'] [Preadditive E'] [Linear k E']

variable (k) in
/-- A linear functor that is an equivalence is a linear isomorphism on morphisms; read on objects
isomorphic to its values. -/
theorem exists_homEquiv_of_isEquivalence (F : C ⥤ C') [F.IsEquivalence] [F.Additive] [F.Linear k]
    {X Y : C} {X' Y' : C'} (α : F.obj X ≅ X') (β : F.obj Y ≅ Y') :
    ∃ e : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y'), ∀ f, e f = α.inv ≫ F.map f ≫ β.hom :=
  ⟨LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩ ≪≫ₗ
    Linear.homCongr k α β, fun _ => Category.assoc _ _ _⟩

/-- The idempotent complete Deligne product is carried along by linear equivalences of the two
factors and of the product. -/
theorem of_equivalences {T : C × D ⥤ E} (h : IsKaroubiDeligneProduct k T) (a : C ⥤ C')
    [a.IsEquivalence] [a.Additive] [a.Linear k] (b : D ⥤ D') [b.IsEquivalence] [b.Additive]
    [b.Linear k] (e : E ⥤ E') [e.IsEquivalence] [e.Additive] [e.Linear k]
    [HasFiniteBiproducts E'] [IsIdempotentComplete E'] {T' : C' × D' ⥤ E'}
    (i : a.prod b ⋙ T' ≅ T ⋙ e) : IsKaroubiDeligneProduct k T' where
  hasFiniteBiproducts := inferInstance
  isIdempotentComplete := inferInstance
  exists_homEquiv X X' Y Y' := by
    obtain ⟨x, ⟨α⟩⟩ := Functor.EssSurj.mem_essImage (F := a) X
    obtain ⟨x', ⟨α'⟩⟩ := Functor.EssSurj.mem_essImage (F := a) X'
    obtain ⟨y, ⟨β⟩⟩ := Functor.EssSurj.mem_essImage (F := b) Y
    obtain ⟨y', ⟨β'⟩⟩ := Functor.EssSurj.mem_essImage (F := b) Y'
    obtain ⟨p, hp⟩ := exists_homEquiv_of_isEquivalence k a α α'
    obtain ⟨q, hq⟩ := exists_homEquiv_of_isEquivalence k b β β'
    obtain ⟨t, ht⟩ := h.exists_homEquiv x x' y y'
    obtain ⟨r, hr⟩ := exists_homEquiv_of_isEquivalence k e
      ((i.app (x, y)).symm ≪≫ T'.mapIso (α.prod β)) ((i.app (x', y')).symm ≪≫ T'.mapIso (α'.prod β'))
    refine ⟨TensorProduct.congr p.symm q.symm ≪≫ₗ t ≪≫ₗ r, fun f g => ?_⟩
    obtain ⟨f, rfl⟩ := p.surjective f
    obtain ⟨g, rfl⟩ := q.surjective g
    have hfg : TensorProduct.congr p.symm q.symm (p f ⊗ₜ[k] q g) = f ⊗ₜ[k] g := by
      rw [TensorProduct.congr_tmul, p.symm_apply_apply, q.symm_apply_apply]
    refine (congrArg (fun z => r (t z)) hfg).trans ?_
    have hT : T'.map (Prod.mkHom (α.inv ≫ a.map f ≫ α'.hom) (β.inv ≫ b.map g ≫ β'.hom)) =
        T'.map (α.prod β).inv ≫ T'.map ((a.prod b).map (Prod.mkHom f g)) ≫
          T'.map (α'.prod β').hom := by
      rw [← T'.map_comp, ← T'.map_comp]
      rfl
    have hi : i.hom.app (x, y) ≫ e.map (T.map (Prod.mkHom f g)) ≫ i.inv.app (x', y') =
        T'.map ((a.prod b).map (Prod.mkHom f g)) := NatIso.naturality_2 i (Prod.mkHom f g)
    rw [ht, hr, hp, hq, hT, ← hi]
    simp
  exists_retract Z := by
    obtain ⟨n, X, Y, s, r, hsr⟩ := h.exists_retract (e.objPreimage Z)
    let ζ := e.objObjPreimageIso Z
    refine ⟨n, fun j => a.obj (X j), fun j => b.obj (Y j),
      fun j => ζ.inv ≫ e.map (s j) ≫ i.inv.app (X j, Y j),
      fun j => i.hom.app (X j, Y j) ≫ e.map (r j) ≫ ζ.hom, ?_⟩
    have hj : ∀ j, (ζ.inv ≫ e.map (s j) ≫ i.inv.app (X j, Y j)) ≫
        i.hom.app (X j, Y j) ≫ e.map (r j) ≫ ζ.hom = ζ.inv ≫ e.map (s j ≫ r j) ≫ ζ.hom :=
      fun j => by simp
    rw [Finset.sum_congr rfl fun j _ => hj j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Functor.map_sum, hsr, e.map_id, Category.id_comp, ζ.inv_hom_id]

end TensorCat.IsKaroubiDeligneProduct
