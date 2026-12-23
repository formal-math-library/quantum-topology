/-
The ends of arrows of total spaces and of surfaces form Kan fibrations.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceData
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The vertices of arrows

Two maps of simplices with retractions and disjoint images have disjoint triangles, so restriction
to both of them is a Kan fibration on mapping spaces into a fibrant diagram.  A pair of maps of
homotopy fibre products is a fibration when its parts are, so surfaces fibre over the pairs of
their vertices, and of two disjoint edges, and a family with null vertices moves to one with
constant vertices.

## Main results

* `FusionFieldTheory.Codiagonal.fibration_lift_total_maps`: **total spaces fibre over
  two disjoint faces.**
* `FusionFieldTheory.fibration_lift_hoPullback_map`: pairs of maps of homotopy fibre products.
* `FusionFieldTheory.CosliceTwo.fibration_lift_surfaces_maps`, `exists_surface_fixed_vertices`:
  **strict vertices.**
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

section Copies

variable {J : Type} [SmallCategory J] {A B Y : J ⥤ SSet.{u}}

/-- Two copies of a diagram. -/
def twoCopies (A : J ⥤ SSet.{u}) : J ⥤ SSet.{u} where
  obj j :=
    { obj := fun l ↦ Fin 2 × (A.obj j).obj l
      map := fun t ↦ ↾fun x ↦ (x.1, (A.obj j).map t x.2)
      map_id := fun l ↦ by ext x <;> simp
      map_comp := fun s t ↦ by ext x <;> simp }
  map φ :=
    { app := fun l ↦ ↾fun x ↦ (x.1, (A.map φ).app l x.2)
      naturality := fun l l' t ↦ by
        ext x
        · rfl
        · exact ConcreteCategory.congr_hom ((A.map φ).naturality t) x.2 }
  map_id j := by ext l x <;> simp
  map_comp φ ψ := by ext l x <;> simp

/-- The inclusion of a copy. -/
def copyIncl (e : Fin 2) (A : J ⥤ SSet.{u}) : A ⟶ twoCopies A where
  app j := { app := fun l ↦ ↾fun x ↦ (e, x) }

/-- Two maps as a map of two copies. -/
def copiesDesc (a : Fin 2 → (A ⟶ B)) : twoCopies A ⟶ B where
  app j :=
    { app := fun l ↦ ↾fun x ↦ ((a x.1).app j).app l x.2
      naturality := fun l l' t ↦ by
        ext x
        exact ConcreteCategory.congr_hom (((a x.1).app j).naturality t) x.2 }
  naturality j j' φ := by
    ext l x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((a x.1).naturality φ) l) x.2

/-- Restriction to both copies is bijective. -/
theorem bijective_precomp_copyIncl (l : SimplexCategoryᵒᵖ) :
    Function.Bijective fun α : (Canon.mapSpace (twoCopies A) Y).obj l ↦
      fun e ↦ (Canon.mapSpace.precomp (copyIncl e A) Y).app l α := by
  constructor
  · intro α β h
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun n ↦ ?_)
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (congrFun h x.1.1) j) n) ((x.1.2, x.2) : (A.obj j).obj n × (SSet.stdSimplex.obj (unop l)).obj n)
  · intro γ
    refine ⟨{ app := fun j ↦
                { app := fun n ↦ ↾fun x ↦ ((γ x.1.1).app j).app n ((x.1.2, x.2) : (A.obj j).obj n × (SSet.stdSimplex.obj (unop l)).obj n)
                  naturality := fun n n' t ↦ by
                    ext x
                    exact ConcreteCategory.congr_hom (((γ x.1.1).app j).naturality t)
                      ((x.1.2, x.2) : (A.obj j).obj n × (SSet.stdSimplex.obj (unop l)).obj n) }
              naturality := fun j j' φ ↦ by
                ext n x
                exact ConcreteCategory.congr_hom
                  (NatTrans.congr_app ((γ x.1.1).naturality φ) n) ((x.1.2, x.2) : (A.obj j).obj n × (SSet.stdSimplex.obj (unop l)).obj n) }, ?_⟩
    funext e
    rfl

/-- **Restriction along two maps with disjoint images is a Kan fibration.** -/
theorem fibration_lift_precomp (hY : Canon.IsInjectivelyFibrant Y) (a b : A ⟶ B)
    (h : ∀ (j : J) (l : SimplexCategoryᵒᵖ), Function.Injective fun x : Fin 2 × (A.obj j).obj l ↦
      ((![a, b] x.1).app j).app l x.2) :
    Fibration (lift (Canon.mapSpace.precomp a Y) (Canon.mapSpace.precomp b Y)) := by
  let c := copiesDesc ![a, b]
  have hl : ∀ j l, Mono ((c.app j).app l) := fun j l ↦ (mono_iff_injective _).2 (h j l)
  have hj : ∀ j, Mono (c.app j) := fun j ↦
    have := hl j
    NatTrans.mono_of_mono_app _
  have : Mono c := NatTrans.mono_of_mono_app _
  have := Canon.mapSpace.fibration_precomp c hY
  let p := lift (Canon.mapSpace.precomp (copyIncl 0 A) Y)
    (Canon.mapSpace.precomp (copyIncl 1 A) Y)
  have hp : ∀ l, IsIso (p.app l) := fun l ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun α β e ↦ (bijective_precomp_copyIncl l).1 ?_,
      fun y ↦ ?_⟩
    · funext v
      fin_cases v
      exacts [congrArg Prod.fst e, congrArg Prod.snd e]
    · obtain ⟨α, hα⟩ := (bijective_precomp_copyIncl l).2 ![y.1, y.2]
      exact ⟨α, Prod.ext (congrFun hα 0) (congrFun hα 1)⟩
  have : IsIso p := NatIso.isIso_of_isIso_app _
  have e : lift (Canon.mapSpace.precomp a Y) (Canon.mapSpace.precomp b Y) =
      Canon.mapSpace.precomp c Y ≫ p := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [p, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, ← Canon.mapSpace.precomp_comp] <;>
      rfl
  rw [e]
  infer_instance

end Copies

namespace Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- **Restriction of a total space along two disjoint maps is a Kan fibration**, when each has a
retraction. -/
theorem fibration_lift_total_maps (hC : CobordismLow.Local.IsTarget C) {a b : SimplexCategory}
    (c : Fin 2 → (a ⟶ b)) [hs : ∀ e, IsSplitMono (c e)]
    (hc : ∀ x y, (c 0).toOrderHom x ≠ (c 1).toOrderHom y) :
    Fibration (lift ((total C r).map (c 0).op) ((total C r).map (c 1).op)) := by
  rw [total_map, total_map]
  refine fibration_lift_precomp (CobordismLow.Local.isInjectivelyFibrant_model hC) _ _
    fun d l ↦ ?_
  rintro ⟨k, z⟩ ⟨k', z'⟩ h
  have key : ∀ {k k' : Fin 2} {f f' : CobordismLow.Local.Index.mk r (plane a) ⟶ d},
      CobordismLow.Local.vertexIndex r (fun _ ↦ c k) ≫ f =
        CobordismLow.Local.vertexIndex r (fun _ ↦ c k') ≫ f' → k = k' ∧ f = f' := by
    intro k k' f f' e
    have e₂ : ∀ i, f.2.unop i ≫ c k = f'.2.unop i ≫ c k' := fun i ↦
      congrArg (fun t ↦ t.2.unop i) e
    have e₁ := congrArg (fun t ↦ t.1) e
    have hk : k = k' := by
      have := congrArg (fun t ↦ t.toOrderHom 0) (e₂ 0)
      fin_cases k <;> fin_cases k'
      exacts [rfl, (hc _ _ this).elim, (hc _ _ this.symm).elim, rfl]
    subst hk
    refine ⟨rfl, Prod.ext ?_ ?_⟩
    · exact (Category.id_comp _).symm.trans (e₁.trans (Category.id_comp _))
    · exact Quiver.Hom.unop_inj (funext fun i ↦ (cancel_mono (c k)).1 (e₂ i))
  have hval : ∀ (k : Fin 2),
      ![triangleMap r (c 0), triangleMap r (c 1)] k = triangleMap r (c k) := fun k ↦ by
    fin_cases k <;> rfl
  simp only [hval] at h
  obtain ⟨rfl, hf⟩ := key (congrArg Subtype.val h)
  exact Prod.ext rfl (Subtype.ext hf)

end Codiagonal

section Pair

variable {A A' B B' X Y Z X' Y' Z' X'' Y'' Z'' : SSet.{u}}

/-- The middle factors of two pairs of pairs exchanged. -/
def middleSwap (A B A' B' : SSet.{u}) : (A ⊗ B) ⊗ (A' ⊗ B') ⟶ (A ⊗ A') ⊗ (B ⊗ B') :=
  lift (lift (fst _ _ ≫ fst A B) (snd _ _ ≫ fst A' B'))
    (lift (fst _ _ ≫ snd A B) (snd _ _ ≫ snd A' B'))

/-- Exchanging the middle factors is an isomorphism. -/
theorem isIso_middleSwap : IsIso (middleSwap A B A' B') :=
  ⟨middleSwap A A' B B', by
    constructor <;>
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [middleSwap]⟩

variable {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''}
  {g'' : Y'' ⟶ Z''}

/-- **Two maps of homotopy fibre products form a fibration when their parts do.** -/
theorem fibration_lift_hoPullback_map (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (a' : X ⟶ X'')
    (b' : Y ⟶ Y'') (c' : Z ⟶ Z'') [Fibration (lift a a')] [Fibration (lift b b')]
    [Fibration (lift c c')] (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g')
    (hf' : f ≫ c' = a' ≫ f'') (hg' : g ≫ c' = b' ≫ g'') :
    Fibration (lift (hoPullback.map a b c hf hg) (hoPullback.map a' b' c' hf' hg')) := by
  have k : ∀ {X X' X'' Z Z' Z'' : SSet.{u}} {f : X ⟶ Z} {f' : X' ⟶ Z'} {f'' : X'' ⟶ Z''}
      {a : X ⟶ X'} {a' : X ⟶ X''} {c : Z ⟶ Z'} {c' : Z ⟶ Z''}, f ≫ c = a ≫ f' →
      f ≫ c' = a' ≫ f'' → f ≫ lift c c' = lift a a' ≫ (f' ⊗ₘ f'') := by
    intro X X' X'' Z Z' Z'' f f' f'' a a' c c' h h'
    simp [CartesianMonoidalCategory.lift_map, h, h']
  have := fibration_hoPullback_map (lift a a') (lift b b') (lift c c') (k hf hf') (k hg hg')
  let q₁ := hoPullback.map (f := f' ⊗ₘ f'') (g := g' ⊗ₘ g'') (fst X' X'') (fst Y' Y'') (fst Z' Z'')
    (f' := f') (g' := g') (by simp) (by simp)
  let q₂ := hoPullback.map (f := f' ⊗ₘ f'') (g := g' ⊗ₘ g'') (snd X' X'') (snd Y' Y'') (snd Z' Z'')
    (f' := f'') (g' := g'') (by simp) (by simp)
  let pc := CartesianMonoidalCategory.prodComparison (ihom (Δ[1] : SSet.{u})) Z' Z''
  let p : hoPullback f' g' ⊗ hoPullback f'' g'' ⟶ pathSpace (Z' ⊗ Z'') :=
    (hoPullback.path f' g' ⊗ₘ hoPullback.path f'' g'') ≫ inv pc
  have hp₁ : p ≫ (ihom Δ[1]).map (fst Z' Z'') = fst _ _ ≫ hoPullback.path f' g' := by
    have : inv pc ≫ (ihom Δ[1]).map (fst Z' Z'') = fst _ _ := by
      rw [IsIso.inv_comp_eq]
      exact (CartesianMonoidalCategory.prodComparison_fst _ _ _).symm
    simp [p, this]
  have hp₂ : p ≫ (ihom Δ[1]).map (snd Z' Z'') = snd _ _ ≫ hoPullback.path f'' g'' := by
    have : inv pc ≫ (ihom Δ[1]).map (snd Z' Z'') = snd _ _ := by
      rw [IsIso.inv_comp_eq]
      exact (CartesianMonoidalCategory.prodComparison_snd _ _ _).symm
    simp [p, this]
  have he : ∀ v, (p ≫ pathSpace.ev (Z' ⊗ Z'') v) ≫ fst Z' Z'' =
      fst _ _ ≫ hoPullback.path f' g' ≫ pathSpace.ev Z' v ∧
      (p ≫ pathSpace.ev (Z' ⊗ Z'') v) ≫ snd Z' Z'' =
      snd _ _ ≫ hoPullback.path f'' g'' ≫ pathSpace.ev Z'' v := fun v ↦ by
    constructor
    · rw [Category.assoc, ← pathSpace.map_ev, reassoc_of% hp₁]
    · rw [Category.assoc, ← pathSpace.map_ev, reassoc_of% hp₂]
  let r : hoPullback f' g' ⊗ hoPullback f'' g'' ⟶ hoPullback (f' ⊗ₘ f'') (g' ⊗ₘ g'') :=
    hoPullback.mk (hoPullback.fst f' g' ⊗ₘ hoPullback.fst f'' g'')
      (hoPullback.snd f' g' ⊗ₘ hoPullback.snd f'' g'') p
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [(he 0).1]; simp [hoPullback.condition₀]
        · rw [(he 0).2]; simp [hoPullback.condition₀])
      (by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [(he 1).1]; simp [hoPullback.condition₁]
        · rw [(he 1).2]; simp [hoPullback.condition₁])
  have : IsIso (lift q₁ q₂) := ⟨r, by
    refine ⟨hoPullback.hom_ext ?_ ?_ ?_, ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp [q₁, q₂, r, hoPullback.map_fst]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp [q₁, q₂, r, hoPullback.map_snd]
    · refine (cancel_mono pc).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp [q₁, q₂, r, pc, hp₁, hp₂, hoPullback.map_path]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        refine hoPullback.hom_ext ?_ ?_ ?_ <;>
        simp [q₁, q₂, r, hp₁, hp₂, hoPullback.map_fst, hoPullback.map_snd, hoPullback.map_path]⟩
  have e : lift (hoPullback.map a b c hf hg) (hoPullback.map a' b' c' hf' hg') =
      hoPullback.map (lift a a') (lift b b') (lift c c') (k hf hf') (k hg hg') ≫ lift q₁ q₂ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [q₁, q₂, hoPullback.map_comp]
  rw [e]
  infer_instance

end Pair

/-- Restriction of pairs along two maps is a fibration when restriction of their members is. -/
theorem fibration_lift_tensor_map {J : Type*} [Category J] (A : J ⥤ SSet.{u}) {i j j' : J}
    (f : i ⟶ j) (f' : i ⟶ j') [Fibration (lift (A.map f) (A.map f'))] :
    Fibration (lift ((A ⊗ A).map f) ((A ⊗ A).map f')) := by
  have hp := fibration_tensorHom (lift (A.map f) (A.map f')) (lift (A.map f) (A.map f'))
  have hs := isIso_middleSwap (A := A.obj j) (B := A.obj j') (A' := A.obj j) (B' := A.obj j')
  have e : lift ((A ⊗ A).map f) ((A ⊗ A).map f') =
      (lift (A.map f) (A.map f') ⊗ₘ lift (A.map f) (A.map f')) ≫ middleSwap _ _ _ _ := by
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [middleSwap]
  rw [e]
  have hf : Fibration (middleSwap (A.obj j) (A.obj j') (A.obj j) (A.obj j')) := inferInstance
  have : (HomotopicalAlgebra.fibrations SSet.{u}).IsStableUnderComposition := inferInstance
  exact (HomotopicalAlgebra.fibration_iff _).2
    (MorphismProperty.comp_mem _ _ _ ((HomotopicalAlgebra.fibration_iff _).1 hp)
      ((HomotopicalAlgebra.fibration_iff _).1 hf))

namespace CosliceTwo

/-- **Restriction of surfaces along two disjoint maps is a Kan fibration**, when each has a
retraction; so surfaces of length one fibre over their vertices. -/
theorem fibration_lift_surfaces_maps {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    (hZ : ∀ n, CobordismLow.Local.IsTarget ((levels Z).obj n))
    (z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) {a b : SimplexCategory}
    (c : Fin 2 → (a ⟶ b)) [∀ e, IsSplitMono (c e)]
    (hc : ∀ x y, (c 0).toOrderHom x ≠ (c 1).toOrderHom y) :
    Fibration (lift ((surfaces Z m z).map (c 0).op) ((surfaces Z m z).map (c 1).op)) := by
  let v := fun e : Fin 2 ↦ (c e).op
  let T := fun n ↦ levelsTotal Z m n
  have : Fibration (lift ((T ⦋1⦌).map (v 0)) ((T ⦋1⦌).map (v 1))) :=
    Codiagonal.fibration_lift_total_maps (hZ _) c hc
  have hT₀ : Fibration (lift ((T ⦋0⦌).map (v 0)) ((T ⦋0⦌).map (v 1))) :=
    Codiagonal.fibration_lift_total_maps (hZ _) c hc
  have : Fibration (lift (((T ⦋0⦌) ⊗ (T ⦋0⦌)).map (v 0)) (((T ⦋0⦌) ⊗ (T ⦋0⦌)).map (v 1))) :=
    fibration_lift_tensor_map (T ⦋0⦌) (v 0) (v 1)
  let U : SimplexCategoryᵒᵖ ⥤ SSet.{0} := 𝟙_ _
  have : IsIso (lift (U.map (v 0)) (U.map (v 1))) :=
    ⟨fst _ _, CartesianMonoidalCategory.toUnit_unique _ _,
      CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.toUnit_unique _ _)
        (CartesianMonoidalCategory.toUnit_unique _ _)⟩
  let E := lift (totalEnd Z m 0) (totalEnd Z m 1)
  let K := lift (constantSimplex Z m z) (constantSimplex Z m z)
  exact fibration_lift_hoPullback_map _ _ _ _ _ _ (E.naturality (v 0)).symm
    (K.naturality (v 0)).symm (E.naturality (v 1)).symm (K.naturality (v 1)).symm

/-- **The surfaces of length one fibre over pairs of surfaces of length zero.** -/
theorem fibration_lift_surfaces_vertices {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    (hZ : ∀ n, CobordismLow.Local.IsTarget ((levels Z).obj n))
    (z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) :
    Fibration (lift ((surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) :=
  have : ∀ e, IsSplitMono
      (![SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1] e) := fun e ↦ by
    fin_cases e <;>
      exact IsSplitMono.mk'
        ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩
  fibration_lift_surfaces_maps hZ z
    ![SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1] (by simp)

/-- **Strict vertices.** A map to surfaces of length one with null vertices is homotopic to one
with constant vertices. -/
theorem exists_surface_fixed_vertices {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    (hZ : ∀ n, CobordismLow.Local.IsTarget ((levels Z).obj n))
    {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌} {W : SSet.{0}}
    (Θ₀ : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)) (x : Fin 2 → ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌)
    (h : ∀ e, Nonempty (SSet.Homotopy
      (Θ₀ ≫ (surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op) (SSet.const (x e)))) :
    ∃ Θ : W ⟶ (surfaces Z m z).obj (op ⦋1⦌),
      Nonempty (SSet.Homotopy Θ₀ Θ) ∧
        ∀ i : ⦋0⦌ ⟶ ⦋1⦌, Θ ≫ (surfaces Z m z).map i.op = SSet.const (x (i.toOrderHom 0)) := by
  have := fibration_lift_surfaces_vertices hZ z
  let p := lift ((surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  obtain ⟨H₀⟩ := h 0
  obtain ⟨H₁⟩ := h 1
  obtain ⟨G, hG, hG₀⟩ := exists_lift_homotopy p 0 Θ₀ (lift H₀.h H₁.h) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [p]
      exact H₀.h₀.symm
    · simp [p]
      exact H₁.h₀.symm)
  refine ⟨SSet.ι₁ ≫ G, ⟨{ h := G, h₀ := ?_, h₁ := rfl, rel := ?_ }⟩, fun i ↦ ?_⟩
  · exact hG₀
  · ext n x
    exact x.1.2.elim
  · obtain ⟨e, rfl⟩ : ∃ e, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ e :=
      ⟨i.toOrderHom 0, SimplexCategory.eq_const_of_zero i⟩
    have k := congrArg (SSet.ι₁ ≫ ·) hG
    have k₀ := congrArg (· ≫ fst _ _) k
    have k₁ := congrArg (· ≫ snd _ _) k
    simp only [p, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd] at k₀ k₁
    fin_cases e
    · exact ((Category.assoc _ _ _).trans k₀).trans H₀.h₁
    · exact ((Category.assoc _ _ _).trans k₁).trans H₁.h₁

end CosliceTwo

end FusionFieldTheory
