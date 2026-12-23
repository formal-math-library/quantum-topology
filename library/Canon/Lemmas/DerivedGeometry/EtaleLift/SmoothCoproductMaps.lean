import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothRetract
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothWeakPushout

/-!
# Coproducts of smooth maps over dg algebras

In the homotopy category of a left fibration over dg algebras the map of coproducts induced by
two smooth maps is smooth: with one map an identity it is a retract of the leg of a weak pushout
of a smooth map.

## Main results

* `DerivedGeometry.isSmooth_coproductMap_left`: one map an identity.
* `DerivedGeometry.isSmooth_coproductMap`: two maps.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open SSet (Edge edgeClass leftFibrations)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P : SSet.{u + 1}} [SSet.Quasicategory P]
  {q : P ⟶ DGAlgebra k}

/-- An edge of a left fibration over dg algebras with the class of a composite of two edges over
smooth maps is over one. -/
theorem isSmooth_toAnimated_app_comp {x y z : P _⦋0⦌} {e : Edge x y} {e' : Edge y z}
    {g : Edge x z} (h : edgeClass g = edgeClass e ≫ edgeClass e')
    (he : animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ e.edge)))
    (he' : animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ e'.edge))) :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ g.edge)) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e e' g).2 h.symm
  exact animatedAlgebras.IsSmooth.comp (e₀₁ := (e.map q).map (toAnimated k))
    (e₁₂ := (e'.map q).map (toAnimated k)) (e₀₂ := (g.map q).map (toAnimated k))
    ((s.map q).map (toAnimated k)) he he'

/-- **The coproduct with a fixed object of a smooth map is smooth.** -/
theorem isSmooth_coproductMap_left (hq : leftFibrations q) {x x' y d d' : P _⦋0⦌} (f : Edge x x')
    (hf : animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ f.edge)))
    {a : SSet.hoObj x ⟶ SSet.hoObj d} {b : SSet.hoObj y ⟶ SSet.hoObj d}
    {a' : SSet.hoObj x' ⟶ SSet.hoObj d'} {b' : SSet.hoObj y ⟶ SSet.hoObj d'}
    (hd : ∀ (z : P _⦋0⦌) (p₁ : SSet.hoObj x ⟶ SSet.hoObj z) (p₂ : SSet.hoObj y ⟶ SSet.hoObj z),
      ∃! t, a ≫ t = p₁ ∧ b ≫ t = p₂)
    (hd' : ∀ (z : P _⦋0⦌) (p₁ : SSet.hoObj x' ⟶ SSet.hoObj z) (p₂ : SSet.hoObj y ⟶ SSet.hoObj z),
      ∃! t, a' ≫ t = p₁ ∧ b' ≫ t = p₂)
    (g : Edge d d') (hga : a ≫ edgeClass g = edgeClass f ≫ a') (hgb : b ≫ edgeClass g = b') :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ g.edge)) := by
  obtain ⟨a₀, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨D, i, j, hij, hup, hj⟩ := exists_weakPushout_smooth hq f a₀ hf
  obtain ⟨t, hit, hjt⟩ := hup d' a' (edgeClass g) hga.symm
  obtain ⟨u, ⟨hua, hub⟩, -⟩ := hd' D i (b ≫ edgeClass j)
  obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq u
  obtain ⟨t, rfl⟩ := TwoCells.exists_homMk_eq t
  have hgu : edgeClass g ≫ edgeClass u = edgeClass j :=
    (hd D (edgeClass a₀ ≫ edgeClass j) (b ≫ edgeClass j)).unique
      ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass u) hga).trans
        ((Category.assoc _ _ _).trans ((congrArg (edgeClass f ≫ ·) hua).trans hij))),
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass u) hgb).trans hub)⟩ ⟨rfl, rfl⟩
  have hut : edgeClass u ≫ edgeClass t = 𝟙 _ :=
    (hd' d' a' b').unique
      ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass t) hua).trans hit),
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass t) hub).trans
        ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hjt).trans hgb)))⟩
      ⟨Category.comp_id _, Category.comp_id _⟩
  let T := q ≫ toAnimated k
  exact animatedAlgebras.IsSmooth.of_retract (e := j.map T) (e' := g.map T) (u := u.map T)
    (v := t.map T) ((imageClass_comp T _ _).symm.trans (congrArg (imageClass T) hgu))
    ((imageClass_comp T _ _).symm.trans (congrArg (imageClass T) hjt))
    ((imageClass_comp T _ _).symm.trans ((congrArg (imageClass T) hut).trans
      ((SSet.hoFunctor.map T).toFunctor.map_id _))) hj

/-- **The coproduct of two smooth maps is smooth.** -/
theorem isSmooth_coproductMap (hq : leftFibrations q) {x x' y y' d c d' : P _⦋0⦌} (f : Edge x x')
    (g : Edge y y') (hf : animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ f.edge)))
    (hg : animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ g.edge)))
    {a : SSet.hoObj x ⟶ SSet.hoObj d} {b : SSet.hoObj y ⟶ SSet.hoObj d}
    {a'' : SSet.hoObj x' ⟶ SSet.hoObj c} {b'' : SSet.hoObj y ⟶ SSet.hoObj c}
    {a' : SSet.hoObj x' ⟶ SSet.hoObj d'} {b' : SSet.hoObj y' ⟶ SSet.hoObj d'}
    (hd : ∀ (z : P _⦋0⦌) (p₁ : SSet.hoObj x ⟶ SSet.hoObj z) (p₂ : SSet.hoObj y ⟶ SSet.hoObj z),
      ∃! t, a ≫ t = p₁ ∧ b ≫ t = p₂)
    (hc : ∀ (z : P _⦋0⦌) (p₁ : SSet.hoObj x' ⟶ SSet.hoObj z) (p₂ : SSet.hoObj y ⟶ SSet.hoObj z),
      ∃! t, a'' ≫ t = p₁ ∧ b'' ≫ t = p₂)
    (hd' : ∀ (z : P _⦋0⦌) (p₁ : SSet.hoObj x' ⟶ SSet.hoObj z) (p₂ : SSet.hoObj y' ⟶ SSet.hoObj z),
      ∃! t, a' ≫ t = p₁ ∧ b' ≫ t = p₂)
    (h : Edge d d') (hha : a ≫ edgeClass h = edgeClass f ≫ a')
    (hhb : b ≫ edgeClass h = edgeClass g ≫ b') :
    animatedAlgebras.IsSmooth ((toAnimated k).app _ (q.app _ h.edge)) := by
  obtain ⟨u, ⟨hua, hub⟩, -⟩ := hd c (edgeClass f ≫ a'') b''
  obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq u
  obtain ⟨v, ⟨hva, hvb⟩, -⟩ := hc d' a' (edgeClass g ≫ b')
  obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
  have hu := isSmooth_coproductMap_left hq f hf hd hc u hua hub
  have hv := isSmooth_coproductMap_left hq g hg
    (fun z p p' => by simpa only [and_comm] using hc z p' p)
    (fun z p p' => by simpa only [and_comm] using hd' z p' p) v hvb hva
  refine isSmooth_toAnimated_app_comp ((hd d' (edgeClass f ≫ a') (edgeClass g ≫ b')).unique
    ⟨hha, hhb⟩ ⟨?_, ?_⟩) hu hv
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass v) hua).trans
      ((Category.assoc _ _ _).trans (congrArg (edgeClass f ≫ ·) hva)))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass v) hub).trans hvb)

end DerivedGeometry

end
