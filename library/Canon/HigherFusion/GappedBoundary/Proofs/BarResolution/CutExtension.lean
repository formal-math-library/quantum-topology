import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver
import Canon.HigherFusion.Condensation.Proofs.InjectiveCells.Filtration
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections

/-!
# Fillers of cut simplices

In an injectively fibrant Segal space with three indices, a family of values at the faces of the
index `(L, b, 0)` that miss one of the two ends of the first simplex or lie on the boundary of the
second comes from one vertex: the union of the two end facets is inner anodyne, and exponentials
of a Segal space are Segal in every direction.

## Main results

* `HigherFusion.BarResolution.hasLiftingProperty_pre_of_innerAnodyne`
* `HigherFusion.BarResolution.exists_cut_filler`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen SSet.stdSimplex
open HigherFusion.Condensation Canon Canon.MultiSimplicialSpace

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

noncomputable section

universe u

namespace HigherFusion.BarResolution

/-- Into an injectively fibrant Segal space, an inner anodyne extension in one direction lifts
against restriction of exponentials along a monomorphism. -/
theorem hasLiftingProperty_pre_of_innerAnodyne {n : ℕ} {Z : MultiSimplicialSpace.{u} n}
    (hZ : Z.IsNUpleSegalSpace) (hZ' : IsInjectivelyFibrant Z) (i : Fin n) (k : MultiSimplex n)
    {K L : SSet.{u}} (c : K ⟶ L) [Mono c] (hc : SSet.innerAnodyneExtensions c)
    {V V' : MultiSimplicialSpace.{u} n} (w : V ⟶ V') [Mono w] :
    HasLiftingProperty ((alongDirection i k).map (discreteSpaceMap c))
      ((MonoidalClosed.pre w).app Z) := by
  set f := (alongDirection i k).map (discreteSpaceMap c)
  set p := (MonoidalClosed.pre w).app Z
  have : Mono (discreteSpaceMap c) := mono_discreteSpaceMap c
  have : Mono f := mono_alongDirection_map (discreteSpaceMap c)
  have hf : ∀ W, IsWeakEquivalence (mapSpace.precomp f (diagramExp W Z)) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp f (diagramExp W Z)) :=
    fun W => by
      have h := (rlp_precomp_alongDirection _ (diagramExp W Z) _).2
        (SimplicialSpace.restrictionEquivalences_of_innerAnodyne
          (isDiscretelyFibrant_direction (isInjectivelyFibrant_diagramExp W hZ') i k)
          (isSegalSpace_direction_diagramExp hZ hZ' W i k) hc)
      exact ⟨.of_rlp h, h⟩
  have hp : IsInjectiveFibration p := isInjectiveFibration_pre w hZ'
  have hw : IsWeakEquivalence (relativeRestriction p f) := by
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp
      (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
        _ _ (hf V).2))).1 ?_
    rw [relativeRestriction_snd]
    exact (hf V').1
  have hr := RestrictsTrivially.of_isWeakEquivalence hp
    (isInjectivelyFibrant_diagramExp V hZ') hw
  refine ⟨fun {t s} sq => ?_⟩
  let v : (Δ[0] : SSet.{u}) ⟶ pullback (mapSpace.precomp f (diagramExp V Z))
      (mapSpace.postcomp _ p) :=
    pullback.lift (mapPoint s) (mapPoint t) (by
      rw [mapPoint_precomp, mapPoint, mapPoint, SSet.yonedaEquiv_symm_comp,
        mapSpace.postcomp_ofHom, sq.w])
  have sq' : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u})) (relativeRestriction p f) v :=
    ⟨initial.hom_ext _ _⟩
  have := hr (initial.to (Δ[0] : SSet.{u})) inferInstance
  obtain ⟨q, hq⟩ := mapSpace.ofHom_surjective (SSet.yonedaEquiv sq'.lift)
  have hl : sq'.lift = mapPoint q := by
    refine SSet.yonedaEquiv.injective ?_
    rw [mapPoint, Equiv.apply_symm_apply, hq]
  have h := hl ▸ sq'.fac_right
  refine CommSq.HasLift.mk' ⟨q, mapSpace.ofHom_injective ?_, mapSpace.ofHom_injective ?_⟩
  · have h₂ := congrArg (fun e => SSet.yonedaEquiv (e ≫ pullback.snd _ _)) h
    simp only [v, Category.assoc, relativeRestriction_snd, pullback.lift_snd] at h₂
    rwa [mapPoint_precomp, mapPoint, mapPoint, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h₂
  · have h₁ := congrArg (fun e => SSet.yonedaEquiv (e ≫ pullback.fst _ _)) h
    simp only [v, Category.assoc, relativeRestriction_fst, pullback.lift_fst] at h₁
    rwa [mapPoint, mapPoint, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, mapSpace.postcomp_ofHom] at h₁

variable {B : MultiSimplicialSpace.{0} 3}

/-- The index `(L, b, 0)`. -/
def cutIndex (L b : ℕ) : MultiSimplex 3 :=
  Fin.cases ⦋L⦌ (Fin.cases ⦋b⦌ fun _ => ⦋0⦌)

/-- The maps into `(L, b, 0)` whose first entry misses an end or whose second is not onto. -/
def IsProperCut {L b : ℕ} {K : MultiSimplex 3} (g : K ⟶ cutIndex L b) : Prop :=
  ((∀ i, (g 0).toOrderHom i ≠ (0 : Fin (L + 1))) ∨
    ∀ i, (g 0).toOrderHom i ≠ Fin.last L) ∨ ¬ Function.Surjective (g 1).toOrderHom

theorem IsProperCut.comp {L b : ℕ} {K K' : MultiSimplex 3} {g : K ⟶ cutIndex L b}
    (hg : IsProperCut g) (h : K' ⟶ K) : IsProperCut (h ≫ g) := by
  rcases hg with (hg | hg) | hg
  exacts [.inl (.inl fun i => hg ((h 0).toOrderHom i)),
    .inl (.inr fun i => hg ((h 0).toOrderHom i)),
    .inr fun hs => hg (Function.Surjective.of_comp (g := (h 1).toOrderHom) hs)]

/-- The union of the two end facets of a simplex. -/
def endFacets (L : ℕ) : (Δ[L] : SSet.{0}).Subcomplex :=
  face (Finset.univ.erase 0) ⊔ face (Finset.univ.erase (Fin.last L))

theorem mem_endFacets {L : ℕ} {d : SimplexCategoryᵒᵖ} {x : (Δ[L] : SSet.{0}).obj d} :
    x ∈ (endFacets L).obj d ↔ (∀ i, (objEquiv x).toOrderHom i ≠ 0) ∨
      ∀ i, (objEquiv x).toOrderHom i ≠ Fin.last L := by
  simp only [endFacets, Subfunctor.max_obj, Set.mem_union]
  rw [mem_face_iff, mem_face_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  rfl

theorem innerAnodyne_endFacets {L : ℕ} (hL : 2 ≤ L) :
    SSet.innerAnodyneExtensions (endFacets L).ι := by
  let p : Fin (L + 1) := ⟨1, by omega⟩
  have hS : ({Fin.last L} : Finset (Fin (L + 1))) ⊆ Finset.univ.erase p := by
    simp only [Finset.singleton_subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => by have := congrArg Fin.val h; simp [p] at this; omega
  obtain ⟨h, hh⟩ := Canon.SimplicialSpace.innerAnodyne_facets (n := L) _ _ Finset.univ
    {Fin.last L} (le_refl _) (Finset.mem_univ p) hS rfl
  have e₁ : Finset.univ.filter (p ≤ ·) = Finset.univ.erase (0 : Fin (L + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff, Fin.val_zero, p]
    exact ⟨fun h => Nat.ne_of_gt h, fun h => Nat.pos_of_ne_zero h⟩
  have e₂ : Finset.univ.filter (· ≤ p) ⊆ Finset.univ.erase (Fin.last L) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff, Fin.val_last] at hx ⊢
    have hx' : (x : ℕ) ≤ 1 := hx
    omega
  have e : endFacets L = face (Finset.univ.filter (· ≤ p)) ⊔ face (Finset.univ.filter (p ≤ ·)) ⊔
      ({Fin.last L} : Finset (Fin (L + 1))).sup (fun j => face (Finset.univ.erase j)) := by
    rw [Finset.sup_singleton, e₁, endFacets]
    refine le_antisymm (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
      (sup_le (sup_le (le_sup_of_le_right ((face_le_face_iff _ _).2 e₂)) le_sup_left)
        le_sup_right)
  have : IsIso (face Finset.univ : (Δ[L] : SSet.{0}).Subcomplex).ι := by
    rw [show (face Finset.univ : (Δ[L] : SSet.{0}).Subcomplex) = ⊤ from face_univ _]
    infer_instance
  have key := MorphismProperty.comp_mem _ _ _ hh (SSet.innerAnodyneExtensions.of_isIso
    (face Finset.univ : (Δ[L] : SSet.{0}).Subcomplex).ι)
  rw [SSet.Subcomplex.homOfLE_ι] at key
  exact e ▸ key

variable {L b : ℕ}

/-- The boundary of the second simplex of `(L, b, 0)`. -/
abbrev cutBoundary (b : ℕ) : MultiSimplicialSpace.{0} 3 :=
  cellBoundary (cutIndex 0 b)

theorem not_surjective_of_factorsBelow {K : MultiSimplex 3} {g : K ⟶ cutIndex 0 b}
    (hg : FactorsBelow (degree (cutIndex 0 b)) g) : ¬ Function.Surjective (g 1).toOrderHom := by
  obtain ⟨e, x, y, he, rfl⟩ := hg
  intro hs
  have hy : Epi (y 1) := SimplexCategory.epi_iff_surjective.2
    (Function.Surjective.of_comp (g := (x 1).toOrderHom) hs)
  have := SimplexCategory.len_le_of_epi (y 1)
  have hb : b ≤ (e 1).len := this
  simp only [degree, Fin.sum_univ_three] at he
  change _ < 0 + b + 0 at he
  omega

/-- A map into `(L, b, 0)` from its first two entries. -/
def cutHom {K : MultiSimplex 3} (θ : K 0 ⟶ ⦋L⦌) (h : K ⟶ cutIndex 0 b) : K ⟶ cutIndex L b :=
  Fin.cases θ fun j => h j.succ

theorem comp_cutHom {K K' : MultiSimplex 3} (f : K' ⟶ K) (θ : K 0 ⟶ ⦋L⦌)
    (h : K ⟶ cutIndex 0 b) : f ≫ cutHom θ h = cutHom (f 0 ≫ θ) (f ≫ h) := by
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ j => rfl

variable (σ : ∀ ⦃K : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b), IsProperCut g →
    (B.obj (op K)) _⦋0⦌)
  (hσ : ∀ ⦃K K' : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b) (hg : IsProperCut g) (h : K' ⟶ K),
    (B.map h.op).app (op ⦋0⦌) (σ g hg) = σ (h ≫ g) (hg.comp h))

/-- The product of a representable of the second index with simplices in the first. -/
abbrev rowShape₀ (A : SSet.{0}) : MultiSimplicialSpace.{0} 3 :=
  (alongDirection (0 : Fin 3) fun _ => ⦋0⦌).obj (discreteSpace A)

theorem proper_congr {K : MultiSimplex 3} {g g' : K ⟶ cutIndex L b} (e : g = g')
    (hg : IsProperCut g) (hg' : IsProperCut g') : σ g hg = σ g' hg' := by
  subst e
  rfl

/-- The given values on a product whose cells are proper. -/
def properMap (A : SSet.{0}) (V : MultiSimplicialSpace.{0} 3)
    (θ : ∀ (K : MultiSimplex 3) (m : SimplexCategoryᵒᵖ),
      ((V ⊗ rowShape₀ A).obj (op K)).obj m → (K ⟶ cutIndex L b))
    (hθ : ∀ K m x, IsProperCut (θ K m x))
    (hm : ∀ K m m' (ψ : m ⟶ m') x, θ K m' (((V ⊗ rowShape₀ A).obj (op K)).map ψ x) = θ K m x)
    (hK : ∀ K K' (f : K' ⟶ K) m x,
      θ K' m (((V ⊗ rowShape₀ A).map f.op).app m x) = f ≫ θ K m x) :
    V ⊗ rowShape₀ A ⟶ B where
  app K :=
    { app := fun m => ↾fun x => (B.obj K).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (σ (θ K.unop m x) (hθ _ _ x))
      naturality := fun m m' ψ => by
        ext x
        change (B.obj K).map _ (σ (θ K.unop m' _) _) = (B.obj K).map ψ ((B.obj K).map _ _)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact congrArg _ (proper_congr σ (hm _ m m' ψ x) _ _) }
  naturality K K' f := by
    refine SSet.hom_ext fun m => ?_
    ext x
    change (B.obj K').map _ (σ (θ K'.unop m _) _) =
      (B.map f).app m ((B.obj K).map _ (σ (θ K.unop m x) _))
    rw [NatTrans.naturality_apply (B.map f)]
    refine congrArg ((B.obj K').map _) ?_
    exact (proper_congr σ (hK _ _ f.unop m x) _ _).trans (hσ _ _ f.unop).symm

include hσ

/-- **Fillers of cut simplices.** -/
theorem exists_cut_filler (hB : IsInjectivelyFibrant B) (hS : HigherCat.IsNUpleSegal (n := 3) B)
    (hL : 2 ≤ L) :
    ∃ x : (B.obj (op (cutIndex L b))) _⦋0⦌, ∀ ⦃K : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b)
      (hg : IsProperCut g), (B.map g.op).app (op ⦋0⦌) x = σ g hg := by
  have hS' : B.IsNUpleSegalSpace :=
    ⟨hB.kanComplex_obj, fun i k => HigherCat.Bridge.canon_isSegalSpace (hS i k)⟩
  let V := cutBoundary b
  let V' : MultiSimplicialSpace.{0} 3 := mapSpace.uliftCorep (op (cutIndex 0 b))
  let w : V ⟶ V' := cellBoundaryι _
  let c := (endFacets L).ι
  let f := (alongDirection (0 : Fin 3) fun _ => ⦋0⦌).map (discreteSpaceMap c)
  let u : V' ⊗ rowShape₀ (endFacets L) ⟶ B := properMap σ hσ _ _
    (fun _ _ x => cutHom (objEquiv x.2.2.1) x.1.down.unop)
    (fun _ _ x => .inl (mem_endFacets.1 x.2.2.2))
    (fun _ _ _ _ _ => rfl) fun _ _ f _ x => (comp_cutHom f _ _).symm
  let v : V ⊗ rowShape₀ (Δ[L]) ⟶ B := properMap σ hσ _ _
    (fun _ _ x => cutHom (objEquiv x.2.2) x.1.1.down.unop)
    (fun _ _ x => .inr (not_surjective_of_factorsBelow x.1.2))
    (fun _ _ _ _ _ => rfl) fun _ _ f _ x => (comp_cutHom f _ _).symm
  have sq : CommSq (curry u) f ((MonoidalClosed.pre w).app B) (curry v) := ⟨by
    rw [curry_pre_app, ← curry_natural_left]
    rfl⟩
  have := hasLiftingProperty_pre_of_innerAnodyne hS' hB (0 : Fin 3) (fun _ => ⦋0⦌) c
    (innerAnodyne_endFacets hL) w
  have h₁ : (V' ◁ f) ≫ uncurry sq.lift = u := by
    rw [← uncurry_natural_left, sq.fac_left, uncurry_curry]
  have h₂ : (w ▷ _) ≫ uncurry sq.lift = v := by
    rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]
  let s : ∀ {K : MultiSimplex 3}, (K ⟶ cutIndex L b) →
      ((V' ⊗ rowShape₀ (Δ[L])).obj (op K)).obj (op ⦋0⦌) := fun {K} g =>
    (⟨Quiver.Hom.op (Fin.cases (SimplexCategory.const _ _ 0) fun j => g j.succ)⟩,
      ⟨fun _ => SimplexCategory.const _ _ 0⟩, objEquiv.symm (g 0))
  refine ⟨((uncurry sq.lift).app (op (cutIndex L b))).app (op ⦋0⦌) (s (𝟙 _)), fun K g hg => ?_⟩
  have hs : ((V' ⊗ rowShape₀ (Δ[L])).map g.op).app (op ⦋0⦌) (s (𝟙 _)) = s g := by
    refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => ?_)))
      (Prod.ext (ULift.ext _ _ (funext fun j => Subsingleton.elim _ _)) ?_)
    · induction j using Fin.cases with
      | zero => exact Subsingleton.elim (α := K 0 ⟶ ⦋0⦌) _ _
      | succ j => exact Category.comp_id (g j.succ)
    · refine objEquiv.injective ?_
      exact Category.comp_id (g 0)
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((uncurry sq.lift).naturality g.op) (op ⦋0⦌)) (s (𝟙 _))).symm.trans ?_
  refine (congrArg (((uncurry sq.lift).app (op K)).app (op ⦋0⦌)) hs).trans ?_
  have hcut : cutHom (L := L) (g 0) (s g).1.down.unop = g := by
    funext j
    induction j using Fin.cases <;> rfl
  have hval : ∀ (g' : K ⟶ cutIndex L b) (hg' : IsProperCut g'), g' = g →
      (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (σ g' hg') = σ g hg := by
    rintro g' hg' rfl
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    exact ConcreteCategory.congr_hom ((B.obj (op K)).map_id (op ⦋0⦌)) _
  rcases hg with hg' | hg'
  · let y : ((V' ⊗ rowShape₀ (endFacets L)).obj (op K)).obj (op ⦋0⦌) :=
      ((s g).1, (s g).2.1, ⟨(s g).2.2, mem_endFacets.2 hg'⟩)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h₁ (op K))
      (op ⦋0⦌)) y).trans ?_
    exact hval _ _ hcut
  · have hbd : FactorsBelow (degree (cutIndex 0 b)) (s g).1.down.unop := by
      refine (exists_surjective_fac _ le_rfl).resolve_right fun h => hg' (h 1)
    let y : ((V ⊗ rowShape₀ (Δ[L])).obj (op K)).obj (op ⦋0⦌) := (⟨(s g).1, hbd⟩, (s g).2)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h₂ (op K))
      (op ⦋0⦌)) y).trans ?_
    exact hval _ _ hcut

end HigherFusion.BarResolution
