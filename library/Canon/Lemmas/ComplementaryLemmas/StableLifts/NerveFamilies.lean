import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Families of functors, as maps of nerves

A functor `J ⥤ B ⥤ C` gives a map from the product of the nerves of `B` and `J` to the nerve of `C`.
On homotopy categories it is the functor of two variables.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Nerve

universe u v t

noncomputable section

namespace ComplementaryLemmas.StableLift

/-- The functor from the homotopy category of a nerve to the category. -/
def hoNerve (C : Type u) [Category.{v} C] : (hoFunctor.obj (nerve C) : Type _) ⥤ C :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve C)) (fun x => nerveEquiv x)
    (fun e => nerve.homEquiv (Edge.ofTruncated e)) (fun x => nerve.homEquiv_id x)
    fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h)

theorem hoNerve_map {C : Type u} [Category.{v} C] {x y : (nerve C) _⦋0⦌} (e : Edge x y) :
    (hoNerve C).map (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e :=
  Category.id_comp _

/-- The counit is the functor of the identity. -/
theorem counit_toFunctor (C : Type u) [SmallCategory C] :
    (nerveAdjunction.counit.app (Cat.of C)).toFunctor =
      Truncated.HomotopyCategory.descOfTruncation (𝟙 _) := by
  have h : nerveAdjunction.counit.app (Cat.of C) = (((coskAdj 2).comp Truncated.nerve₂Adj).homEquiv
      _ _).symm (𝟙 _ ≫ Nerve.cosk₂Iso.hom.app (Cat.of C)) := rfl
  have h₂ : (truncation 2).map (Nerve.cosk₂Iso.hom.app (Cat.of C)) ≫
      (coskAdj 2).counit.app (nerveFunctor₂.obj (Cat.of C)) = 𝟙 _ :=
    (coskAdj 2).left_triangle_components (nerve C)
  have h₃ := congrArg (Truncated.hoFunctor₂.map · ≫ Truncated.nerve₂Adj.counit.app (Cat.of C)) h₂
  rw [h, Adjunction.homEquiv_counit, Category.id_comp, Adjunction.comp_counit_app]
  refine congrArg Cat.Hom.toFunctor (a₂ := Truncated.nerve₂Adj.counit.app (Cat.of C))
    (Eq.trans ?_ (h₃.trans ?_))
  · rw [CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  · exact (congrArg (· ≫ _) (Truncated.hoFunctor₂.map_id _)).trans (Category.id_comp _)

section

variable {B C : Type (t + 1)} [Category.{t} B] [Category.{t} C] {J : Type (t + 1)}
  [SmallCategory J] (Ψ : J ⥤ B ⥤ C)

/-- A family of functors gives a map of nerves. -/
def nerveFamily : nerve B ⊗ nerve J ⟶ nerve C where
  app _ := ↾fun x => (Functor.prod' x.2 x.1) ⋙ Functor.uncurry.obj Ψ
  naturality _ _ _ := rfl

/-- The map of nerves on edges. -/
theorem homEquiv_map_nerveFamily {x y : (nerve B ⊗ nerve J : SSet.{t + 1}) _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map (nerveFamily Ψ)) = (Functor.uncurry.obj Ψ).map
      ((nerve.homEquiv (e.map (snd (nerve B) (nerve J))),
          nerve.homEquiv (e.map (fst (nerve B) (nerve J)))) :
        (nerveEquiv x.2, nerveEquiv x.1) ⟶ (nerveEquiv y.2, nerveEquiv y.1)) := by
  have hf := congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (e.map (fst (nerve B) (nerve J))))
  have hg := congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (e.map (snd (nerve B) (nerve J))))
  refine nerve.homEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans (Edge.ext ?_))
  have h : ((ComposableArrows.mk₁ (nerve.homEquiv (e.map (fst (nerve B) (nerve J)))),
      ComposableArrows.mk₁ (nerve.homEquiv (e.map (snd (nerve B) (nerve J))))) :
        (nerve B) _⦋1⦌ × (nerve J) _⦋1⦌) = e.edge := Prod.ext hf hg
  refine (congrArg ((nerveFamily Ψ).app (op ⦋1⦌)) h).symm.trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map of nerves on homotopy categories. -/
def hoNerveFamilyIso : (hoFunctor.map (nerveFamily Ψ)).toFunctor ⋙ hoNerve C ≅
    Functor.prod' ((hoFunctor.map (snd _ _)).toFunctor ⋙ hoNerve J)
      ((hoFunctor.map (fst _ _)).toFunctor ⋙ hoNerve B) ⋙ Functor.uncurry.obj Ψ :=
  Truncated.HomotopyCategory.mkNatIso (V := (truncation 2).obj (nerve B ⊗ nerve J))
    (fun _ => Iso.refl _) fun x y e => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (hoNerve_map ((Edge.ofTruncated e).map (nerveFamily Ψ))).trans ?_
      refine (homEquiv_map_nerveFamily Ψ (Edge.ofTruncated e)).trans ?_
      refine congrArg (Functor.uncurry.obj Ψ).map (Prod.ext ?_ ?_)
      · exact (hoNerve_map ((Edge.ofTruncated e).map (snd (nerve B) (nerve J)))).symm
      · exact (hoNerve_map ((Edge.ofTruncated e).map (fst (nerve B) (nerve J)))).symm

end

/-- Functors are isomorphic if they are after composition with a full functor onto the objects. -/
theorem nonempty_iso_of_comp {B C D : Type*} [Category* B] [Category* C] [Category* D] (K : B ⥤ C)
    [K.Full] [K.EssSurj] {F G : C ⥤ D} (θ : K ⋙ F ≅ K ⋙ G) : Nonempty (F ≅ G) := by
  refine ⟨NatIso.ofComponents (fun c => F.mapIso (K.objObjPreimageIso c).symm ≪≫ θ.app _ ≪≫
    G.mapIso (K.objObjPreimageIso c)) fun {c d} f => ?_⟩
  obtain ⟨g, hg⟩ := K.map_surjective
    ((K.objObjPreimageIso c).hom ≫ f ≫ (K.objObjPreimageIso d).inv)
  have h := θ.hom.naturality g
  simp only [Functor.comp_map, hg, Functor.map_comp, Category.assoc] at h
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  rw [← cancel_epi (F.map (K.objObjPreimageIso c).hom), reassoc_of% h, ← G.map_comp]
  simp [← Functor.map_comp_assoc, ← Functor.map_comp]

end ComplementaryLemmas.StableLift
