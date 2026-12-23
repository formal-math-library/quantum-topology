/-
Kan fibrations of cores of maps along inner fibrations which lift equivalences.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Cores of maps along inner fibrations which lift equivalences

Let `F : S ⟶ S'` be an inner fibration of quasicategories along which equivalences lift with given
starts. Then composition with `F` is a Kan fibration of the cores of the maps out of every
simplicial set: horns of higher dimension lift vertically invertibly, and a pointwise invertible
homotopy below lifts from its start, vertex by vertex and then relative to the vertices.

## Main results

* `SSet.fibration_of_lift_start`
* `InfinityCat.fibration_coreMap_ihom_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open MonoidalClosed (curry uncurry)

namespace SSet

/-- A map of Kan complexes which lifts horns of dimension at least two and paths with a given
start is a Kan fibration: a path with a given end lifts by filling a triangle over one of its
inverses. -/
theorem fibration_of_lift_start {E B : SSet.{u}} [KanComplex E] [KanComplex B] (p : E ⟶ B)
    (h₂ : ∀ (n : ℕ) (i : Fin (n + 3)), HasLiftingProperty Λ[n + 2, i].ι p)
    (h₁ : ∀ (x : Δ[0] ⟶ E) (v : Δ[1] ⟶ B), stdSimplex.δ (1 : Fin 2) ≫ v = x ≫ p →
      ∃ l : Δ[1] ⟶ E, stdSimplex.δ (1 : Fin 2) ≫ l = x ∧ l ≫ p = v) : Fibration p := by
  rw [fibration_iff]
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  match n with
  | n + 1 => exact h₂ n i
  | 0 =>
    refine ⟨fun {u v} sq => ?_⟩
    -- a lift of the edge through the given point is a lift of the horn
    suffices h : ∀ (k : Fin 2) (hk : k ≠ i), ∃ l : Δ[1] ⟶ E,
        stdSimplex.δ k ≫ l = horn.ι.{u} i k hk ≫ u ∧ l ≫ p = v by
      obtain ⟨k, hk⟩ := exists_ne i
      obtain ⟨l, hl, hlp⟩ := h k hk
      refine ⟨⟨⟨l, ?_, hlp⟩⟩⟩
      have e : stdSimplex.isTerminalObj₀.from (Λ[1, i] : SSet.{u}) ≫ horn.ι.{u} i k hk = 𝟙 _ :=
        HigherCat.hornOne_hom_ext i _ _
      rw [← Category.id_comp u, ← e, Category.assoc, ← hl, ← horn.ι_ι i k hk, Category.assoc,
        reassoc_of% e]
    intro k hk
    have hx : stdSimplex.δ k ≫ v = (horn.ι.{u} i k hk ≫ u) ≫ p := by
      rw [Category.assoc, sq.w, horn.ι_ι_assoc]
    generalize horn.ι.{u} i k hk ≫ u = x at hx
    obtain rfl | rfl : k = 1 ∨ k = 0 := by omega
    · exact h₁ x v hx
    -- a triangle below with second edge `v` and degenerate long edge
    let t : Δ[1] ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    have ht : ∀ (k : Fin 2) {T : SSet.{u}} (y : Δ[0] ⟶ T),
        stdSimplex.δ k ≫ t ≫ y = y := fun k T y => by
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ k ≫ t) (𝟙 _),
        Category.id_comp]
    have hB : stdSimplex.δ (0 : Fin 2) ≫ t ≫ x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ v := by
      rw [ht, hx]
    obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (horn₂₂.isPushout.desc _ _ hB)
    have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = t ≫ x ≫ p := by
      rw [← horn.ι_ι (2 : Fin 3) 1 (by simp), Category.assoc, ← hτ]
      exact horn₂₂.isPushout.inl_desc _ _ _
    have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = v := by
      rw [← horn.ι_ι (2 : Fin 3) 0 (by simp), Category.assoc, ← hτ]
      exact horn₂₂.isPushout.inr_desc _ _ _
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ τ = x ≫ p := by
      have e : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : Δ[0] ⟶ (Δ[2] : SSet.{u})) :=
        stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl |>.symm
      rw [← Category.assoc, ← e, Category.assoc, hτ₁, ht]
    obtain ⟨l₂, hl₂, hl₂p⟩ := h₁ x _ hsrc
    have hE : stdSimplex.δ (1 : Fin 2) ≫ l₂ = stdSimplex.δ (1 : Fin 2) ≫ t ≫ x := by
      rw [hl₂, ht]
    have sqE : CommSq (horn₂₀.isPushout.desc _ _ hE) Λ[2, 0].ι p τ := ⟨by
      refine horn₂₀.isPushout.hom_ext ?_ ?_
      · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, hl₂p]
      · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, hτ₁, Category.assoc]⟩
    have := h₂ 0 0
    refine ⟨stdSimplex.δ (0 : Fin 3) ≫ sqE.lift, ?_, ?_⟩
    · have e : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : Δ[0] ⟶ (Δ[2] : SSet.{u})) :=
        stdSimplex.δ_comp_δ_self
      rw [← Category.assoc, e, Category.assoc, ← horn.ι_ι (0 : Fin 3) 1 (by simp),
        Category.assoc, sqE.fac_left, horn₂₀.isPushout.inr_desc, ht]
    · rw [Category.assoc, sqE.fac_right, hτ₀]

variable {S S' K : SSet.{u}} [Quasicategory S] [Quasicategory S']

omit [Quasicategory S] [Quasicategory S'] in
/-- The values at vertices of a map into the core of maps are equivalences. -/
theorem isEquivalenceEdge_uncurry_core {C : SSet.{u}}
    (φ : C ⟶ (core ((ihom K).obj S) : SSet.{u})) (b : K _⦋0⦌) (c : C _⦋1⦌) :
    IsEquivalenceEdge_o
      (Edge.mk' ((uncurry (φ ≫ (core _).ι)).app _ (K.σ 0 b, c))) := by
  have h := (φ.app _ c).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (isEquivalenceEdge_mk'_app h (Canon.evalVertex b S))
  show ((φ ≫ (core _).ι) ≫ Canon.evalVertex b S).app _ c = _
  rw [Canon.comp_evalVertex]
  exact congrArg ((uncurry (φ ≫ (core _).ι)).app _) (Prod.ext
    (congrArg (fun g => K.map (Quiver.Hom.op g) b) (Subsingleton.elim _ _)) rfl)

variable (F : S ⟶ S') [InnerFibration F]

omit [Quasicategory S] [Quasicategory S'] in
/-- Along an inner fibration which lifts horns with invertible first edge and equivalences with
given starts, pointwise invertible homotopies lift from their starts. -/
theorem exists_lift_pointwise_homotopy (hH : HasEquivalenceHornLifts F)
    (hF : ∀ (x : S _⦋0⦌) (e : S' _⦋1⦌), S'.δ 1 e = F.app _ x →
      IsEquivalenceEdge_o (Edge.mk' e) →
        ∃ s : S _⦋1⦌, S.δ 1 s = x ∧ F.app _ s = e ∧ IsEquivalenceEdge_o (Edge.mk' s))
    (z : K ⟶ S) (H' : Δ[1] ⊗ K ⟶ S') (hH' : IsPointwiseInvertible H')
    (h₀ : atTime 0 K ≫ H' = z ≫ F) :
    ∃ H : Δ[1] ⊗ K ⟶ S, atTime 0 K ≫ H = z ∧ H ≫ F = H' ∧ IsPointwiseInvertible H := by
  -- the vertices and their degeneracies
  let A : K.Subcomplex :=
    { obj := fun m => {x | ∃ v : K _⦋0⦌, x = K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v}
      map := fun {m m'} g => by
        rintro _ ⟨v, rfl⟩
        exact ⟨v, (K.map_comp_apply _ g v).symm.trans (congrArg (fun k => K.map k v)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))⟩ }
  have hsrc : ∀ b : K _⦋0⦌, S'.δ 1 (cylinderEdge H' b) = F.app _ (z.app _ b) := fun b => by
    refine (NatTrans.naturality_apply H' (SimplexCategory.δ 1).op _).symm.trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) b)
    refine congrArg (H'.app _) (Prod.ext (stdSimplex.objEquiv.injective ?_)
      (K.δ_comp_σ_succ_apply (i := 0) b))
    ext k
    fin_cases k
    rfl
  choose s hs₀ hs₁ hs using fun b => hF (z.app _ b) _ (hsrc b) (hH' b)
  let first : ∀ {m : SimplexCategoryᵒᵖ}, K.obj m → K _⦋0⦌ := fun {m} x =>
    K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x
  have hfirst : ∀ {m : SimplexCategoryᵒᵖ} (v : K _⦋0⦌),
      first (K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) = v := fun {m} v =>
    (K.map_comp_apply _ _ v).symm.trans ((congrArg (fun k => K.map k v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (K.map_id_apply _ v))
  let h : Δ[1] ⊗ (A : SSet.{u}) ⟶ S :=
    { app := fun m => ↾fun y => (yonedaEquiv.symm (s (first y.2.1))).app m y.1
      naturality := fun m m' g => ConcreteCategory.hom_ext _ _ fun ⟨t, x, v, hv⟩ => by
        show (yonedaEquiv.symm (s (first (K.map g x)))).app m' ((Δ[1] : SSet.{u}).map g t) =
          S.map g ((yonedaEquiv.symm (s (first x))).app m t)
        rw [← NatTrans.naturality_apply (yonedaEquiv.symm (s (first x))) g t, hv, hfirst,
          ← K.map_comp_apply, show (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ g =
            (SimplexCategory.const m'.unop ⦋0⦌ 0).op from
            Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), hfirst] }
  obtain ⟨H, hH₀, -, hHF, hHinv⟩ := exists_cylinder_lift hH A
    (fun b hb => absurd ⟨b, ((congrArg (fun k => K.map k b)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (K.map_id_apply _ b)).symm⟩ hb) z h
    (fun c => by
      obtain ⟨x, v, rfl⟩ := c
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hs v)
      show s v = (yonedaEquiv.symm (s (first (K.σ 0 _)))).app _ (stdSimplex.objEquiv.symm (𝟙 _))
      have e : K.σ 0 (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) =
          K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v :=
        (K.map_comp_apply _ _ v).symm.trans (congrArg (fun k => K.map k v)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
      rw [e, hfirst, yonedaEquiv_symm_app_objEquiv_symm, op_id, Functor.map_id_apply])
    (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨x, v, hv⟩ => ?_
      subst hv
      show (yonedaEquiv.symm (s (first (K.map _ v)))).app m
        ((const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet.{u}) ⟶ Δ[1]).app m _) =
        z.app m (K.map _ v)
      rw [hfirst, NatTrans.naturality_apply z, ← hs₀ v, ← InfinityCat.yonedaEquiv_symm_app_zero]
      exact NatTrans.naturality_apply (yonedaEquiv.symm (s v)) _ _)
    H' h₀ (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨t, x, v, hv⟩ => ?_
      subst hv
      show F.app m ((yonedaEquiv.symm (s (first (K.map _ v)))).app m t) = H'.app m (t, K.map _ v)
      rw [hfirst, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, yonedaEquiv_symm_comp, hs₁]
      obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
      rw [yonedaEquiv_symm_app_objEquiv_symm]
      refine (NatTrans.naturality_apply H' f.op _).symm.trans (congrArg (H'.app m) ?_)
      refine Prod.ext (stdSimplex.objEquiv.injective (Category.comp_id f)) ?_
      exact (K.map_comp_apply _ f.op v).symm.trans (congrArg (fun k => K.map k v)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))))
  exact ⟨H, hH₀, hHF, hHinv⟩

/-- Along an inner fibration of quasicategories which lifts equivalences with given starts,
composition is a Kan fibration of the cores of maps. -/
theorem fibration_coreMap_ihom_map_o
    (hF : ∀ (x : S _⦋0⦌) (e : S' _⦋1⦌), S'.δ 1 e = F.app _ x →
      IsEquivalenceEdge_o (Edge.mk' e) →
        ∃ s : S _⦋1⦌, S.δ 1 s = x ∧ F.app _ s = e ∧ IsEquivalenceEdge_o (Edge.mk' s))
    (K : SSet.{u}) :
    Fibration (coreMap ((ihom K).map F)) := by
  have hH : HasEquivalenceHornLifts F := hasEquivalenceHornLifts
  have hι : coreMap ((ihom K).map F) ≫ (core _).ι = (core _).ι ≫ (ihom K).map F := rfl
  have := SSet.kanComplex_core_of_quasicategory ((ihom K).obj S)
  have := SSet.kanComplex_core_of_quasicategory ((ihom K).obj S')
  refine fibration_of_lift_start _ (fun n i => ⟨fun {u v} sq => ?_⟩) fun x v hxv => ?_
  · let D := (⊥ : K.Subcomplex).unionProd (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex)
    let π : (D : SSet.{u}) ⟶ K ⊗ (Λ[n + 2, i] : SSet.{u}) :=
      lift (D.ι ≫ fst _ _) (Subcomplex.lift (D.ι ≫ snd _ _) (by
        rintro m _ ⟨⟨⟨a, b⟩, ⟨-, hb⟩ | ⟨ha, -⟩⟩, rfl⟩
        · exact hb
        · exact ha.elim))
    have w : (π ≫ uncurry (u ≫ (core _).ι)) ≫ F = D.ι ≫ uncurry (v ≫ (core _).ι) := by
      rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
        ← hι,
        reassoc_of% sq.w, MonoidalClosed.uncurry_natural_left, ← Category.assoc]
      congr 1
    obtain ⟨G, hG, hGF, hGe⟩ := exists_lift_horn hH hasEquivalenceHornFillers (⊥ : K.Subcomplex) i
      (fun w hw => absurd (Or.inl ⟨trivial, by rw [horn_obj_zero]; trivial⟩) hw)
      (π ≫ uncurry (u ≫ (core _).ι))
      (fun b e h => isEquivalenceEdge_uncurry_core u b _) (uncurry (v ≫ (core _).ι))
      (fun b e => isEquivalenceEdge_uncurry_core v b e) w
    refine ⟨⟨⟨Subcomplex.lift _ (range_le_core_ihom G hGe), ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (core _).ι, Category.assoc, Subcomplex.lift_ι,
        ← MonoidalClosed.curry_natural_left]
      refine (congrArg curry ?_).trans (MonoidalClosed.curry_uncurry _)
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
        ⟨(a, b.1), Or.inl ⟨trivial, b.2⟩⟩
    · rw [← cancel_mono (core _).ι, Category.assoc, hι, Subcomplex.lift_ι_assoc,
        ← MonoidalClosed.curry_natural_right, hGF, MonoidalClosed.curry_uncurry]
  · let t : K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    let z : K ⟶ S := lift (𝟙 K) t ≫ uncurry (x ≫ (core _).ι)
    let H' : Δ[1] ⊗ K ⟶ S' := (β_ _ _).hom ≫ uncurry (v ≫ (core _).ι)
    have hstart : ∀ {T : SSet.{u}} (L : K ⊗ (Δ[1] : SSet.{u}) ⟶ T),
        atTime 0 K ≫ (β_ _ _).hom ≫ L = lift (𝟙 K) t ≫ K ◁ stdSimplex.δ (1 : Fin 2) ≫ L :=
      fun L => by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
    have h₀ : atTime 0 K ≫ H' = z ≫ F := by
      rw [hstart, ← MonoidalClosed.uncurry_natural_left, reassoc_of% hxv, hι,
        ← Category.assoc x, MonoidalClosed.uncurry_natural_right, Category.assoc]
    have hH' : IsPointwiseInvertible H' := fun c => isEquivalenceEdge_uncurry_core v c _
    obtain ⟨H, hH₀, hHF, hHinv⟩ := exists_lift_pointwise_homotopy F hH hF z H' hH' h₀
    refine ⟨Subcomplex.lift _ (range_le_core_ihom ((β_ _ _).hom ≫ H) fun k c =>
      hHinv.isEquivalenceEdge_app c k), ?_, ?_⟩
    · rw [← cancel_mono (core _).ι, Category.assoc, Subcomplex.lift_ι,
        ← MonoidalClosed.curry_natural_left]
      refine (congrArg curry ?_).trans (MonoidalClosed.curry_uncurry _)
      have e : K ◁ stdSimplex.δ (1 : Fin 2) ≫ (β_ _ _).hom =
          fst K (Δ[0] : SSet.{u}) ≫ atTime 0 K := by
        ext : 1 <;> simp [stdSimplex.δ_one_eq_const, comp_const]
      rw [reassoc_of% e, hH₀, ← Category.assoc]
      refine (congrArg (· ≫ uncurry (x ≫ (core _).ι)) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [← cancel_mono (core _).ι, Category.assoc, hι, Subcomplex.lift_ι_assoc,
        ← MonoidalClosed.curry_natural_right, Category.assoc, hHF, SymmetricCategory.symmetry_assoc,
        MonoidalClosed.curry_uncurry]

end SSet

namespace InfinityCat

/-- The map of cores of one library is a Kan fibration when that of the other is. -/
theorem fibration_coreMap_of_fibration {X Y : SSet.{u}} [SSet.Quasicategory X]
    [SSet.Quasicategory Y] (φ : X ⟶ Y) [Fibration (SSet.coreMap φ)] : Fibration (coreMap φ) := by
  have : IsIso (SSet.Subcomplex.homOfLE (core_eq_core X).le) :=
    ⟨SSet.Subcomplex.homOfLE (core_eq_core X).ge, rfl, rfl⟩
  have : IsIso (SSet.Subcomplex.homOfLE (core_eq_core Y).ge) :=
    ⟨SSet.Subcomplex.homOfLE (core_eq_core Y).le, rfl, rfl⟩
  rw [show coreMap φ = SSet.Subcomplex.homOfLE (core_eq_core X).le ≫ SSet.coreMap φ ≫
      SSet.Subcomplex.homOfLE (core_eq_core Y).ge from (cancel_mono (core Y).ι).1 rfl]
  infer_instance

/-- Along an inner fibration of quasicategories which lifts equivalences with given starts,
composition is a Kan fibration of the cores of maps. -/
theorem fibration_coreMap_ihom_map {S S' : SSet.{u}} [SSet.Quasicategory S]
    [SSet.Quasicategory S'] (F : S ⟶ S') [SSet.InnerFibration F]
    (hF : ∀ (x : S _⦋0⦌) (e : S' _⦋1⦌), S'.δ 1 e = F.app _ x →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) →
        ∃ s : S _⦋1⦌, S.δ 1 s = x ∧ F.app _ s = e ∧ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' s))
    (K : SSet.{u}) : Fibration (coreMap ((ihom K).map F)) :=
  have := SSet.fibration_coreMap_ihom_map_o F hF K
  fibration_coreMap_of_fibration _

end InfinityCat
