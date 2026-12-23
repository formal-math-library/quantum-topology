/-
Bending is a bijection on morphisms.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.Comp
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.DottedRepresentable

/-!
# Bending morphisms

The morphisms of dotted cobordisms between two smoothings correspond, by bending, to the morphisms
from the empty smoothing to the closed curves of the two smoothings joined, one of them mirrored.
-/

open CategoryTheory

namespace BarNatan

open Cobordism FurtherTheory.CobordismDual

namespace ArcDiagram

variable {ks : Fin 2 → ℕ} {ρ : Fin (ks 0) ≃ Fin (ks 1)} {O O' : ∀ i, Smoothing (ks i)}

/-- The dotted disks bounded by the circles of the boundary curve of a cobordism from `B` to
`A 0`, with one dot on the disks of the circles whose closed curves lie in `T`. -/
noncomputable def joinDisks {A : ∀ i, Smoothing (ks i)} {B : Smoothing (ks 0)}
    (m : B.Renumbering ρ (A 1)) (T : Finset ((joining ρ).smoothing A).Loop) :
    DottedCobordism B (A 0) :=
  DottedCobordism.disks B (A 0) (fun x => if joinLoop m x ∈ T then 1 else 0) fun x y h => by
    rw [(joinLoop_eq_iff m x y).2 h]

/-- A dotted cobordism all of whose components are disks with at most one dot is made of dotted
disks. -/
theorem _root_.BarNatan.DottedCobordism.IsDisks.eq_joinDisks {A : ∀ i, Smoothing (ks i)}
    {B : Smoothing (ks 0)} (m : B.Renumbering ρ (A 1)) {C : DottedCobordism B (A 0)}
    (h : C.IsDisks) :
    C = joinDisks m (Finset.univ.filter fun l => C.dots (joinPort m l) = 1) := by
  refine h.eq_disks.trans ?_
  have hδ : C.dots = fun x =>
      if joinLoop m x ∈ Finset.univ.filter fun l => C.dots (joinPort m l) = 1 then 1 else 0 := by
    funext x
    have h1 := (h.2 x).2
    have h2 := C.dots_congr _ _ (C.rel_of_onCircle (onCircle_joinPort m x))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2]
    split_ifs <;> omega
  unfold joinDisks
  congr 1

variable (m : (O 0).Renumbering ρ (O 1)) (m' : (O 0).Renumbering ρ (O' 1)) (E : Smoothing 0)
  [IsEmpty E.Loop]

/-- Dotted disks side by side with the mirror image of the product cobordism, atop the bent
product cobordism, make up dotted disks. -/
theorem bend_comp_dotMap_joinDisks (hD : (joining ρ).IsDrawable)
    (T : Finset ((joining ρ).smoothing O').Loop) (C : ∀ i, DottedCobordism (O i) (O' i))
    (h0 : C 0 = joinDisks m' T) {G : Cobordism (O 1) (O' 1)} (h1 : C 1 = .ofCobordism G)
    (hG : Cobordism.IsRenumbered m m' (Cobordism.id (O 0)) G) :
    (DottedCobordism.ofCobordism (bend m E (Cobordism.id (O 0)))).comp ((joining ρ).dotMap C) =
      DottedCobordism.dotDisks E ((joining ρ).smoothing O') T := by
  refine DottedCobordism.eq_of_weigh_eq fun N => ?_
  rw [DottedCobordism.weigh_comp, DottedCobordism.weigh_ofCobordism, weigh_dotMap _ hD]
  have hG' : Cobordism.IsRenumbered m m' (reflect (Cobordism.id (O 0))) ((C 1).weigh N) := by
    rw [reflect_id, h1, DottedCobordism.weigh_ofCobordism]
    exact hG
  refine (bend_comp_map hG' E hD fun l => ⟨Sum.inr (Sum.inl l), ?_⟩).trans ?_
  · exact glue_lowPort _ _ (p := Sum.inr (Sum.inr l)) (q := Sum.inr (Sum.inl l))
      ((id_rel_inr_iff (O 0) _ _).2 rfl)
  rw [Cobordism.id_comp, h0]
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · rcases x with i | l | l
    · exact i.elim0
    · exact isEmptyElim l
    rcases y with i | l' | l'
    · exact i.elim0
    · exact isEmptyElim l'
    rw [bend_rel]
    refine Iff.trans ?_ (DottedCobordism.dotDisks_rel T _ _).symm
    change (O 0).OnCircle (O' 0) _ _ ↔ _
    rw [← joinLoop_eq_iff m', joinLoop_joinPort, joinLoop_joinPort]
    exact ⟨fun h => congrArg (fun l => Sum.inr (Sum.inr l)) h, fun h =>
      Sum.inr_injective (Sum.inr_injective h)⟩
  · rcases x with i | l | l
    · exact i.elim0
    · exact isEmptyElim l
    rw [bend_genus]
    change 0 + N * (if joinLoop m' (joinPort m' l) ∈ T then 1 else 0) =
      0 + N * (if l ∈ T then 1 else 0)
    rw [joinLoop_joinPort]

variable (R : Type) [CommRing R]

/-- **Bending is a bijection**: placing a morphism side by side with the mirror image of the
product cobordism, atop the bent product cobordism, identifies the morphisms from `O 0` to `O' 0`
with those from the empty smoothing to the closed curves of `O' 0` joined to the mirror image of
`O 0`. -/
theorem bijective_bend_comp_dotlMap (hD : (joining ρ).IsDrawable)
    (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) {G : Cobordism (O 1) (O' 1)}
    (h1 : f 1 = Cob3Dotl.homMk R (.ofCobordism G))
    (hG : Cobordism.IsRenumbered m m' (Cobordism.id (O 0)) G) :
    Function.Bijective fun g : Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0) =>
      Cob3Dotl.homMk R (.ofCobordism (bend m E (Cobordism.id (O 0)))) ≫
        (joining ρ).dotlMap R hD (X := fun i => Cob3Dotl.of R (O i))
          (Y := fun i => Cob3Dotl.of R (O' i)) (Function.update f 0 g) := by
  let Φ : (Cob3Dotl.of R (O 0) ⟶ Cob3Dotl.of R (O' 0)) →ₗ[R]
      (Cob3Dotl.of R E ⟶ Cob3Dotl.of R ((joining ρ).smoothing O')) :=
    (Linear.leftComp R _ (Cob3Dotl.homMk R (.ofCobordism (bend m E (Cobordism.id (O 0)))))).comp
      (((joining ρ).dotlMultilinear R hD (fun i => Cob3Dotl.of R (O i))
        fun i => Cob3Dotl.of R (O' i)).toLinearMap f 0)
  change Function.Bijective Φ
  let Ψ := (dottedDisksBasis R E ((joining ρ).smoothing O')).constr R fun T =>
    Cob3Dotl.homMk R (joinDisks m' T)
  have h2 : Φ ∘ₗ Ψ = LinearMap.id := by
    refine (dottedDisksBasis R E ((joining ρ).smoothing O')).ext fun T => ?_
    let C : ∀ i, DottedCobordism (O i) (O' i) := fun i => match i with
      | 0 => joinDisks m' T
      | 1 => .ofCobordism G
    have h3 : Function.update f 0 (Cob3Dotl.homMk R (joinDisks m' T)) =
        fun i => Cob3Dotl.homMk R (C i) := by
      funext i
      fin_cases i
      · exact Function.update_self _ _ _
      · exact (Function.update_of_ne one_ne_zero _ _).trans h1
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply,
      dottedDisksBasis_apply, ← bend_comp_dotMap_joinDisks m m' E hD T C rfl rfl hG,
      ← Cob3Dotl.homMk_comp, ← dotlMap_homMk R _ hD, ← h3]
    rfl
  have h4 : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Cob3Dotl.span_isDisks, Submodule.span_le]
    rintro _ ⟨C, hC, rfl⟩
    rw [hC.eq_joinDisks m']
    exact ⟨dottedDisksBasis R E _ _, Module.Basis.constr_basis _ _ _ _⟩
  have h5 : Function.LeftInverse Φ Ψ := fun x => congrArg (fun L => L x) h2
  exact ⟨fun x y hxy => by
    obtain ⟨x, rfl⟩ := h4 x
    obtain ⟨y, rfl⟩ := h4 y
    rw [h5, h5] at hxy
    rw [hxy], h5.surjective⟩

end ArcDiagram

end BarNatan
