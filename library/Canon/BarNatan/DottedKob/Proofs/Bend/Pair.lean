/-
Pairs of morphisms in two joined holes.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.Bijective
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.DottedPlanarUnique

/-!
# Pairs of morphisms in two joined holes

Two morphisms of dotted cobordisms, placed into the two holes of a diagram that joins these holes,
compose to one morphism (`BarNatan.ArcDiagram.pairMap`), additively in each of them.  A morphism in
the hole `0` is determined by what it becomes when it is placed atop a bent product cobordism, and
every morphism from the empty smoothing arises so
(`BarNatan.ArcDiagram.bijective_bend_comp_pairMap`).
-/

open CategoryTheory

namespace BarNatan

open Cobordism FurtherTheory.CobordismDual

/-- The product cobordism of a renumbered smoothing. -/
theorem isRenumbered_id {k k' : ℕ} {ρ : Fin k ≃ Fin k'} {O : Smoothing k} {O' : Smoothing k'}
    (m : O.Renumbering ρ O') :
    Cobordism.IsRenumbered m m (Cobordism.id O) (Cobordism.id O') where
  rel_iff x y := by
    rcases x with i | l <;> rcases y with j | l'
    · refine (id_rel_inl_iff O' _ _).trans (Iff.trans ?_ (id_rel_inl_iff O i j).symm)
      rw [m.pair_eq, ρ.apply_eq_iff_eq, ρ.apply_eq_iff_eq]
    · rcases l' with l' | l' <;> exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
    · rcases l with l | l <;> exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
    · refine (id_rel_inr_iff O' _ _).trans (Iff.trans ?_ (id_rel_inr_iff O l l').symm)
      rcases l with l | l <;> rcases l' with l' | l' <;> exact m.loop.apply_eq_iff_eq
  genus_eq _ := rfl
  closed_eq := rfl

/-- The functor to the dotted cobordisms on the morphisms between two smoothings. -/
noncomputable def Cob3l.toDottedHom (R : Type) [CommRing R] {k : ℕ} {O O' : Smoothing k} :
    (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :=
  (Cob3l.toDotted R k).mapAddHom

namespace ArcDiagram

variable {ks : Fin 2 → ℕ} {ρ : Fin (ks 0) ≃ Fin (ks 1)}

section Slide

variable {P Q M : ∀ i, Smoothing (ks i)} (E : Smoothing 0) [IsEmpty E.Loop]

/-- **A cobordism slides round the bent product cobordism**: a cobordism in the hole `0`, atop the
bent product cobordism, is its mirror image, turned upside down, in the hole `1`. -/
theorem bend_comp_map_eq (hD : (joining ρ).IsDrawable) {m : (P 0).Renumbering ρ (P 1)}
    {m₂ : (Q 0).Renumbering ρ (Q 1)} {m' : (P 0).Renumbering ρ (M 1)}
    {C : ∀ i, Cobordism (P i) (M i)} {C' : ∀ i, Cobordism (Q i) (M i)} {G : Cobordism (P 0) (Q 0)}
    (h1 : Cobordism.IsRenumbered m m' (Cobordism.id (P 0)) (C 1))
    (h1' : Cobordism.IsRenumbered m₂ m' (reflect G) (C' 1)) (h0 : C 0 = G.comp (C' 0))
    (h : ∀ l : (Q 0).Loop, ∃ x, (G.glue (C' 0)).r (Sum.inr (Sum.inr (Sum.inl l))) (keepPort _ x)) :
    (bend m E (Cobordism.id (P 0))).comp ((joining ρ).map C) =
      (bend m₂ E (Cobordism.id (Q 0))).comp ((joining ρ).map C') := by
  rw [bend_comp_map h1' E hD h, ← h0]
  refine (bend_comp_map ((reflect_id (P 0)).symm ▸ h1) E hD
    fun l => ⟨Sum.inr (Sum.inl l), ?_⟩).trans (by rw [Cobordism.id_comp])
  exact glue_lowPort _ _ (p := Sum.inr (Sum.inr l)) (q := Sum.inr (Sum.inl l))
    ((id_rel_inr_iff (P 0) _ _).2 rfl)

end Slide

section Pair

variable {k : ℕ} (R : Type) [CommRing R] {O O' O'' : ∀ i, Smoothing (ks i)}

/-- Two morphisms, one in each of two holes. -/
def pairFamily (f : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0))
    (g : Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1)) :
    ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)
  | 0 => f
  | 1 => g

variable (D : ArcDiagram (Fin 2) ks k) (hD : D.IsDrawable)

/-- The morphism composed from two morphisms, one in each of the two holes of an arc diagram. -/
noncomputable def pairMap (f : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0))
    (g : Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1)) :
    Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O') :=
  D.dotlMap R hD (X := fun i => Cob3Dotl.of R (O i)) (Y := fun i => Cob3Dotl.of R (O' i))
    (pairFamily R f g)

/-- A family of two morphisms is the pair of its members. -/
theorem dotlMap_eq_pairMap (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) :
    D.dotlMap R hD f = D.pairMap R hD (f 0) (f 1) := by
  refine congrArg (D.dotlMap R hD) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The morphism composed from two cobordisms. -/
theorem pairMap_homMk (C : ∀ i, Cobordism (O i) (O' i)) :
    D.pairMap R hD (Cob3Dotl.homMk R (.ofCobordism (C 0))) (Cob3Dotl.homMk R (.ofCobordism (C 1))) =
      Cob3Dotl.homMk R (.ofCobordism (D.map C)) := by
  rw [← D.dotMap_ofCobordism, ← D.dotlMap_homMk R hD]
  exact (D.dotlMap_eq_pairMap R hD fun i => Cob3Dotl.homMk R (.ofCobordism (C i))).symm

/-- The image over the dotted cobordisms of the morphism composed from two morphisms. -/
theorem toDottedHom_coblMap (f : ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i)) :
    Cob3l.toDottedHom R (D.coblMap hD f) =
      D.pairMap R hD (Cob3l.toDottedHom R (f 0)) (Cob3l.toDottedHom R (f 1)) :=
  (D.dotlMap_toDotted_map R hD f).symm.trans (D.dotlMap_eq_pairMap R hD fun i =>
    Cob3l.toDottedHom R (f i))

/-- The morphisms composed from pairs of morphisms compose hole by hole. -/
theorem pairMap_comp (f : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0))
    (g : Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1))
    (f' : Cob3Dotl.of R (O' 0) ⟶ Cob3Dotl.of R (O'' 0))
    (g' : Cob3Dotl.of R (O' 1) ⟶ Cob3Dotl.of R (O'' 1)) :
    D.pairMap R hD f g ≫ D.pairMap R hD f' g' = D.pairMap R hD (f ≫ f') (g ≫ g') :=
  (D.dotlMap_comp R hD (X := fun i => Cob3Dotl.of R (O i)) (Y := fun i => Cob3Dotl.of R (O' i))
    (Z := fun i => Cob3Dotl.of R (O'' i)) (pairFamily R f g) (pairFamily R f' g')).symm.trans
    (D.dotlMap_eq_pairMap R hD _)

/-- A pair of morphisms with its first member changed. -/
theorem update_pairFamily_zero (f f' : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0))
    (g : Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1)) :
    Function.update (pairFamily R f g) 0 f' = pairFamily R f' g := by
  funext i
  fin_cases i
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne one_ne_zero _ _

/-- A pair of morphisms with its second member changed. -/
theorem update_pairFamily_one (f : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0))
    (g g' : Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1)) :
    Function.update (pairFamily R f g) 1 g' = pairFamily R f g' := by
  funext i
  fin_cases i
  · exact Function.update_of_ne zero_ne_one _ _
  · exact Function.update_self _ _ _

/-- The morphism composed from two morphisms, as an additive map of the first one. -/
noncomputable def pairLeft (g : Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1)) :
    (Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0)) →+
      (Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O')) :=
  AddMonoidHom.mk' (fun f => D.pairMap R hD f g) fun f f' => by
    have h := D.dotlMap_update_add R hD (X := fun i => Cob3Dotl.of R (O i))
      (Y := fun i => Cob3Dotl.of R (O' i)) (pairFamily R 0 g) 0 f f'
    rw [update_pairFamily_zero, update_pairFamily_zero, update_pairFamily_zero] at h
    exact h

/-- The morphism composed from two morphisms, as an additive map of the second one. -/
noncomputable def pairRight (f : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0)) :
    (Cob3Dotl.of R (O 1) ⟶ Cob3Dotl.of R (O' 1)) →+
      (Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O')) :=
  AddMonoidHom.mk' (fun g => D.pairMap R hD f g) fun g g' => by
    have h := D.dotlMap_update_add R hD (X := fun i => Cob3Dotl.of R (O i))
      (Y := fun i => Cob3Dotl.of R (O' i)) (pairFamily R f 0) 1 g g'
    rw [update_pairFamily_one, update_pairFamily_one, update_pairFamily_one] at h
    exact h

omit D hD in
/-- **Bending is a bijection**: two morphisms side by side, the second one being the mirror image of
the product cobordism, atop the bent product cobordism, determine the first one, which can be any
morphism. -/
theorem bijective_bend_comp_pairMap (m : (O 0).Renumbering ρ (O 1))
    (m' : (O 0).Renumbering ρ (O' 1)) (E : Smoothing 0) [IsEmpty E.Loop]
    (hD : (joining ρ).IsDrawable) {G : Cobordism (O 1) (O' 1)}
    (hG : Cobordism.IsRenumbered m m' (Cobordism.id (O 0)) G) :
    Function.Bijective fun g : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0) =>
      Cob3Dotl.homMk R (.ofCobordism (bend m E (Cobordism.id (O 0)))) ≫
        (joining ρ).pairMap R hD g (Cob3Dotl.homMk R (.ofCobordism G)) := by
  have h := bijective_bend_comp_dotlMap m m' E R hD
    (pairFamily R 0 (Cob3Dotl.homMk R (.ofCobordism G))) rfl hG
  simp only [update_pairFamily_zero] at h
  exact h

end Pair

end ArcDiagram

end BarNatan
