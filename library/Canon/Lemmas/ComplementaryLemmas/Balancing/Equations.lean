import Canon.CategoryTheory.Presentable.DGCategory.Balancing
import Canon.Lemmas.ComplementaryLemmas.ObjectFamily.Symmetric

/-!
# The laws of a balancing in the category of families

A balancing of `G : C × D → E` is a natural isomorphism `G(v · c, d) ≅ G(c, v · d)` between functors
on the categories of families of objects.  Its laws hold there as equations, and a natural
isomorphism with these equations is a balancing.

## Main definitions and results

* `ComplementaryLemmas.ObjectFamily.balance`: the isomorphism.
* `ComplementaryLemmas.Balancing.balance_unit`, `ComplementaryLemmas.Balancing.balance_tensor`: the laws.
* `ComplementaryLemmas.Balancing.ofEquations`: a balancing from its equations.
* `ComplementaryLemmas.Balancing.isMap_iff`: maps of balanced functors as equations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

variable {K V C D E : SSet.{u}}

namespace ObjectFamily

/-- A transformation between functors of two variables, at families of objects. -/
noncomputable def app₂ {G G' : C ⊗ D ⟶ E} (θ : SSet.Homotopy G G') (c : ObjectFamily K C)
    (d : ObjectFamily K D) : obj₂ G c d ⟶ obj₂ G' c d :=
  homMk ((lift c.toMap d.toMap ▷ Δ[1]) ≫ θ.h) (by rw [ι₀_comp_assoc, θ.h₀])
    (by rw [ι₁_comp_assoc, θ.h₁])

/-- The transformation `G(v · c, d) ⟶ G(c, v · d)` of a balancing, at families of objects. -/
noncomputable def balance {a : V ⊗ C ⟶ C} {b : V ⊗ D ⟶ D} {G : C ⊗ D ⟶ E}
    (H : SSet.Homotopy ((α_ V C D).inv ≫ a ▷ D ≫ G)
      (lift (snd V (C ⊗ D) ≫ fst C D)
        (lift (fst V (C ⊗ D)) (snd V (C ⊗ D) ≫ snd C D) ≫ b) ≫ G))
    (v : ObjectFamily K V) (c : ObjectFamily K C) (d : ObjectFamily K D) :
    obj₂ G (obj₂ a v c) d ⟶ obj₂ G c (obj₂ b v d) :=
  homMk ((lift v.toMap (lift c.toMap d.toMap) ▷ Δ[1]) ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀]; simp) (by rw [ι₁_comp_assoc, H.h₁]; simp [comp_lift_assoc])

variable [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- The transformation of a balancing is natural in the families. -/
@[reassoc]
theorem map₂_balance [Quasicategory V] {a : V ⊗ C ⟶ C} {b : V ⊗ D ⟶ D} {G : C ⊗ D ⟶ E}
    (H : SSet.Homotopy ((α_ V C D).inv ≫ a ▷ D ≫ G)
      (lift (snd V (C ⊗ D) ≫ fst C D)
        (lift (fst V (C ⊗ D)) (snd V (C ⊗ D) ≫ snd C D) ≫ b) ≫ G))
    {v v' : ObjectFamily K V} {c c' : ObjectFamily K C} {d d' : ObjectFamily K D} (f : v ⟶ v')
    (g : c ⟶ c') (h : d ⟶ d') :
    map₂ G (map₂ a f g) h ≫ balance H v' c' d' = balance H v c d ≫ map₂ G g (map₂ b f h) := by
  obtain ⟨u, u₀, u₁, rfl⟩ := exists_homMk_eq f
  obtain ⟨v, v₀, v₁, rfl⟩ := exists_homMk_eq g
  obtain ⟨w, w₀, w₁, rfl⟩ := exists_homMk_eq h
  rw [map₂_homMk, map₂_homMk, map₂_homMk, map₂_homMk]
  exact homMk_naturality H.h (a := lift u (lift v w)) (by rw [comp_lift, comp_lift, u₀, v₀, w₀])
    (by rw [comp_lift, comp_lift, u₁, v₁, w₁]) (by rw [H.h₀]; simp)
    (by rw [H.h₁]; simp [comp_lift_assoc]) _ _ _ _ _ _ _ _

end ObjectFamily

open ObjectFamily

namespace Balancing

variable [Quasicategory C] [Quasicategory D] [Quasicategory E] {μ : MonoidalData V}
  {σ : μ.SymmetricData} {a : μ.LeftAction C} {b : μ.LeftAction D} {G G' : C ⊗ D ⟶ E}

omit [Quasicategory C] [Quasicategory D] in
/-- The transformation of a balancing is an isomorphism. -/
theorem isIso_balance (β : Balancing σ a b G) (v : ObjectFamily K V) (c : ObjectFamily K C)
    (d : ObjectFamily K D) : IsIso (balance β.hom v c d) :=
  isIso_homMk_whiskerRight ((CoherentMonoidal.componentwiseInvertible_iff _).1 β.invertible) _ _ _

/-- The law for the unit, for families of objects. -/
theorem balance_unit (β : Balancing σ a b G) (c : ObjectFamily K C) (d : ObjectFamily K D) :
    balance β.hom (constant μ.unit) c d ≫ map₂ G (𝟙 c) (actUnit b.unitor d) =
      map₂ G (actUnit a.unitor c) (𝟙 d) := by
  rw [← homMk_fst c, ← homMk_fst d, actUnit, actUnit, map₂_homMk, map₂_homMk]
  exact (homMk_comp_iff _ _ _ _ _ _).2 (β.unit c.toMap d.toMap)

/-- The law for the tensor product, for families of objects. -/
theorem balance_tensor [Quasicategory V] (β : Balancing σ a b G) (v w : ObjectFamily K V)
    (c : ObjectFamily K C) (d : ObjectFamily K D) :
    map₂ G (actAssoc a.associator v w c) (𝟙 d) ≫ balance β.hom v (obj₂ a.act w c) d ≫
        balance β.hom w c (obj₂ b.act v d) =
      balance β.hom (obj₂ μ.tensor v w) c d ≫
        map₂ G (𝟙 c) (map₂ b.act (braid σ.braiding v w) (𝟙 d)) ≫
          map₂ G (𝟙 c) (actAssoc b.associator w v d) := by
  rw [← homMk_fst c, ← homMk_fst d, actAssoc, actAssoc, braid, map₂_homMk, map₂_homMk, map₂_homMk,
    map₂_homMk]
  exact (homMk_comp₃_eq_comp₃_iff _ _ _ _ _ _ _ _ _ _ _ _).2
    (β.tensor v.toMap w.toMap c.toMap d.toMap)

/-- A natural isomorphism with the laws of a balancing is a balancing. -/
noncomputable def ofEquations [Quasicategory V]
    (hom : SSet.Homotopy ((α_ V C D).inv ≫ a.act ▷ D ≫ G)
      (lift (snd V (C ⊗ D) ≫ fst C D)
        (lift (fst V (C ⊗ D)) (snd V (C ⊗ D) ≫ snd C D) ≫ b.act) ≫ G))
    (invertible : hom.ComponentwiseInvertible)
    (unit : ∀ {K : SSet.{u}} (c : ObjectFamily K C) (d : ObjectFamily K D),
      balance hom (constant μ.unit) c d ≫ map₂ G (𝟙 c) (actUnit b.unitor d) =
        map₂ G (actUnit a.unitor c) (𝟙 d))
    (tensor : ∀ {K : SSet.{u}} (v w : ObjectFamily K V) (c : ObjectFamily K C)
      (d : ObjectFamily K D),
      map₂ G (actAssoc a.associator v w c) (𝟙 d) ≫ balance hom v (obj₂ a.act w c) d ≫
          balance hom w c (obj₂ b.act v d) =
        balance hom (obj₂ μ.tensor v w) c d ≫
          map₂ G (𝟙 c) (map₂ b.act (braid σ.braiding v w) (𝟙 d)) ≫
            map₂ G (𝟙 c) (actAssoc b.associator w v d)) : Balancing σ a b G where
  hom := hom
  invertible := invertible
  unit {K} c d := by
    have h := unit (K := K) ⟨c⟩ ⟨d⟩
    rw [← homMk_fst ⟨c⟩, ← homMk_fst ⟨d⟩, actUnit, actUnit, map₂_homMk, map₂_homMk] at h
    exact (homMk_comp_iff _ _ _ _ _ _).1 h
  tensor {K} v w c d := by
    have h := tensor (K := K) ⟨v⟩ ⟨w⟩ ⟨c⟩ ⟨d⟩
    rw [← homMk_fst ⟨c⟩, ← homMk_fst ⟨d⟩, actAssoc, actAssoc, braid, map₂_homMk, map₂_homMk,
      map₂_homMk, map₂_homMk] at h
    exact (homMk_comp₃_eq_comp₃_iff _ _ _ _ _ _ _ _ _ _ _ _).1 h

omit [Quasicategory C] [Quasicategory D] in
/-- A transformation respects the balancings if it commutes with them on families of objects. -/
theorem isMap_iff {β : Balancing σ a b G} {β' : Balancing σ a b G'} {θ : SSet.Homotopy G G'} :
    β.IsMap β' θ ↔ ∀ {K : SSet.{u}} (v : ObjectFamily K V) (c : ObjectFamily K C)
      (d : ObjectFamily K D), balance β.hom v c d ≫ app₂ θ c (obj₂ b.act v d) =
        app₂ θ (obj₂ a.act v c) d ≫ balance β'.hom v c d :=
  ⟨fun h _ v c d => (homMk_comp_eq_comp_iff _ _ _ _ _ _ _ _).2 (h v.toMap c.toMap d.toMap),
    fun h _ v c d => (homMk_comp_eq_comp_iff _ _ _ _ _ _ _ _).1 (h ⟨v⟩ ⟨c⟩ ⟨d⟩)⟩

end Balancing

end ComplementaryLemmas
