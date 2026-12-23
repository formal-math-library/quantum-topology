import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Monomorphisms into a base, up to equivalence

A diagram embeds into a cofree one, which is injective and levelwise contractible. So a map into
a complete n-fold Segal space is, up to a levelwise weak equivalence of the target with a section,
a monomorphism.

## Main definitions

* `HigherFusion.Condensation.cofreeDiagram U`: the diagram cofree on a family of sets.

## Main results

* `HigherFusion.Condensation.exists_monoBase`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The cofree diagram on a family of sets: at `(K, L)` a point of the set at every index and
degree, for every map from `(K, L)` there. -/
def cofreeDiagram (U : (Fin n → SimplexCategory)ᵒᵖ → SimplexCategoryᵒᵖ → Type u) :
    NUpleSimplicialSpace.{u} n where
  obj K :=
    { obj := fun L => ∀ (c : (Fin n → SimplexCategory)ᵒᵖ) (m : SimplexCategoryᵒᵖ),
        (K ⟶ c) → (L ⟶ m) → U c m
      map := fun θ => ↾fun x c m f g => x c m f (θ ≫ g)
      map_id := fun L => ConcreteCategory.hom_ext _ _ fun x => by
        funext c m f g
        exact congrArg (x c m f) (Category.id_comp g)
      map_comp := fun θ θ' => ConcreteCategory.hom_ext _ _ fun x => by
        funext c m f g
        exact congrArg (x c m f) (Category.assoc θ θ' g) }
  map φ :=
    { app := fun L => ↾fun x c m f g => x c m (φ ≫ f) g
      naturality := fun _ _ _ => rfl }
  map_id K := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => by
    funext c m f g
    exact congrArg (fun t => x c m t g) (Category.id_comp f))
  map_comp φ φ' := NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun x => by
    funext c m f g
    exact congrArg (fun t => x c m t g) (Category.assoc φ φ' f))

/-- The map of a diagram to the cofree diagram on its sets. -/
def toCofreeDiagram (M : NUpleSimplicialSpace.{u} n) :
    M ⟶ cofreeDiagram fun c m => (M.obj c).obj m where
  app K :=
    { app := fun L => ↾fun x _ _ f g => (M.map f).app _ ((M.obj K).map g x)
      naturality := fun L L' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        funext c m f g
        exact congrArg ((M.map f).app m)
          (ConcreteCategory.congr_hom ((M.obj K).map_comp θ g) x).symm }
  naturality K K' φ := by
    ext L x
    funext c m f g
    change (M.map f).app m ((M.obj K').map g ((M.map φ).app L x)) =
      (M.map (φ ≫ f)).app m ((M.obj K).map g x)
    rw [← NatTrans.naturality_apply (M.map φ) g x]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_comp φ f) m) _).symm

/-- A diagram embeds into the cofree diagram on its sets. -/
theorem mono_toCofreeDiagram (M : NUpleSimplicialSpace.{u} n) : Mono (toCofreeDiagram M) := by
  have : ∀ K, Mono ((toCofreeDiagram M).app K) := fun K =>
    (NatTrans.mono_iff_mono_app _).2 fun L => (mono_iff_injective _).2 fun x y h => by
      have e := congrFun (congrFun (congrFun (congrFun h K) L) (𝟙 K)) (𝟙 L)
      change (M.map (𝟙 K)).app L ((M.obj K).map (𝟙 L) x) =
        (M.map (𝟙 K)).app L ((M.obj K).map (𝟙 L) y) at e
      simpa using e
  exact NatTrans.mono_of_mono_app _

variable (U : (Fin n → SimplexCategory)ᵒᵖ → SimplexCategoryᵒᵖ → Type u)
  [∀ c m, Nonempty (U c m)]

open Classical in
/-- Maps into a cofree diagram extend along monomorphisms. -/
theorem exists_extension_cofreeDiagram {S T : NUpleSimplicialSpace.{u} n} (i : S ⟶ T) [Mono i]
    (g : S ⟶ cofreeDiagram U) : ∃ h : T ⟶ cofreeDiagram U, i ≫ h = g := by
  have hi : ∀ c m, Function.Injective ((i.app c).app m) := fun c m =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
      ((NatTrans.mono_iff_mono_app i).1 inferInstance c) m)
  let val : ∀ c m, (T.obj c).obj m → U c m := fun c m t =>
    if ht : ∃ s, (i.app c).app m s = t then (g.app c).app m ht.choose c m (𝟙 c) (𝟙 m)
    else Classical.arbitrary _
  refine ⟨{ app := fun K =>
              { app := fun L => ↾fun t c m f θ => val c m ((T.map f).app m ((T.obj K).map θ t))
                naturality := fun L L' ψ => by
                  refine ConcreteCategory.hom_ext _ _ fun t => ?_
                  funext c m f θ
                  exact congrArg (fun y => val c m ((T.map f).app m y))
                    (ConcreteCategory.congr_hom ((T.obj K).map_comp ψ θ) t).symm }
            naturality := fun K K' φ => by
              ext L t
              funext c m f θ
              refine congrArg (val c m) ?_
              change (T.map f).app m ((T.obj K').map θ ((T.map φ).app L t)) = _
              rw [← NatTrans.naturality_apply (T.map φ) θ t]
              exact (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_comp φ f) m) _).symm },
                  ?_⟩
  ext K L s
  funext c m f θ
  change val c m ((T.map f).app m ((T.obj K).map θ ((i.app K).app L s))) = (g.app K).app L s c m f θ
  rw [← NatTrans.naturality_apply (i.app K) θ s, ← NatTrans.comp_app_apply (i.app K) (T.map f),
    ← i.naturality f, NatTrans.comp_app_apply]
  simp only [val]
  rw [dif_pos ⟨_, rfl⟩]
  have h : ∀ hs : ∃ s', (i.app c).app m s' = (i.app c).app m ((S.map f).app m ((S.obj K).map θ s)),
      hs.choose = (S.map f).app m ((S.obj K).map θ s) := fun hs => hi c m hs.choose_spec
  rw [h, ← NatTrans.comp_app_apply (S.map f) (g.app c), g.naturality f, NatTrans.comp_app_apply,
    NatTrans.naturality_apply (g.app K) θ s]
  change (g.app K).app L s c m (f ≫ 𝟙 c) (θ ≫ 𝟙 m) = _
  rw [Category.comp_id, Category.comp_id]

/-- A cofree diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_cofreeDiagram : Canon.IsInjectivelyFibrant (cofreeDiagram U) :=
  fun _ _ i hi _ v => have := hi; exists_extension_cofreeDiagram U i v

open Classical in
/-- Maps into a level of a cofree diagram extend along monomorphisms. -/
theorem exists_extension_cofreeDiagram_obj (K : (Fin n → SimplexCategory)ᵒᵖ) {S T : SSet.{u}}
    (i : S ⟶ T) [Mono i] (g : S ⟶ (cofreeDiagram U).obj K) :
    ∃ h : T ⟶ (cofreeDiagram U).obj K, i ≫ h = g := by
  refine ⟨?_, ?_⟩
  · exact
      { app := fun L => ↾fun t c m f θ =>
          if ht : ∃ s, i.app m s = T.map θ t then g.app m ht.choose c m f (𝟙 m)
          else Classical.arbitrary _
        naturality := fun L L' ψ => by
          refine ConcreteCategory.hom_ext _ _ fun t => ?_
          funext c m f θ
          have e : T.map θ (T.map ψ t) = T.map (ψ ≫ θ) t :=
            (ConcreteCategory.congr_hom (T.map_comp ψ θ) t).symm
          change (if ht : ∃ s, i.app m s = T.map θ (T.map ψ t) then
              g.app m ht.choose c m f (𝟙 m) else _) =
            (if ht : ∃ s, i.app m s = T.map (ψ ≫ θ) t then g.app m ht.choose c m f (𝟙 m) else _)
          simp only [e] }
  · ext L s
    funext c m f θ
    have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance m)
    change (if ht : ∃ s', i.app m s' = T.map θ (i.app L s) then
        g.app m ht.choose c m f (𝟙 m) else _) = g.app L s c m f θ
    rw [dif_pos ⟨S.map θ s, NatTrans.naturality_apply i θ s⟩]
    have h : ∀ hs : ∃ s', i.app m s' = T.map θ (i.app L s), hs.choose = S.map θ s := fun hs =>
      hinj (hs.choose_spec.trans (NatTrans.naturality_apply i θ s).symm)
    rw [h, NatTrans.naturality_apply g θ s]
    change g.app L s c m f (θ ≫ 𝟙 m) = _
    rw [Category.comp_id]

/-- **Monomorphisms up to equivalence.** Over a complete n-fold Segal space there is a levelwise
weak equivalence with a section along which every map from a pointwise inhabited diagram lifts to
a monomorphism. -/
theorem exists_monoBase {M B : NUpleSimplicialSpace.{u} n} (hM : Nonempty M.Obj)
    (hB : IsCompleteNFoldSegal B) (hB' : Canon.IsInjectivelyFibrant B) :
    ∃ (B' : NUpleSimplicialSpace.{u} n) (p : B' ⟶ B) (s : B ⟶ B'), IsCompleteNFoldSegal B' ∧
      Canon.IsInjectivelyFibrant B' ∧ (∀ K, IsWeakEquivalence (p.app K)) ∧ s ≫ p = 𝟙 B ∧
      ∀ φ : M ⟶ B, ∃ φ' : M ⟶ B', Mono φ' ∧ φ' ≫ p = φ := by
  obtain ⟨m₀⟩ := hM
  let W := fun c m => (M.obj c).obj m
  have : ∀ c m, Nonempty (W c m) := fun c m =>
    ⟨(M.obj c).map (SimplexCategory.const m.unop ⦋0⦌ 0).op ((M.map (toZero c.unop).op).app _ m₀)⟩
  let A := cofreeDiagram W
  let a : B ⟶ A :=
    { app := fun K =>
        { app := fun L => ↾fun _ c m _ _ =>
            (M.obj c).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
              ((M.map (toZero c.unop).op).app _ m₀)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  have hA : Canon.IsInjectivelyFibrant A := isInjectivelyFibrant_cofreeDiagram W
  have hBA : Canon.IsInjectivelyFibrant (B ⊗ A) := fun S T i hi hw v => by
    obtain ⟨v₁, h₁⟩ := hB' i hi hw (v ≫ fst B A)
    obtain ⟨v₂, h₂⟩ := hA i hi hw (v ≫ snd B A)
    exact ⟨lift v₁ v₂, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, h₁]) (by rw [Category.assoc, lift_snd, h₂])⟩
  have kBA : ∀ K, SSet.KanComplex ((B ⊗ A).obj K) := hBA.kanComplex_obj
  have hp : ∀ K, IsWeakEquivalence ((fst B A).app K) := fun K =>
    isWeakEquivalence_of_rlp_monomorphisms fun S T i hi => ⟨fun {g b} sq => by
      have : Mono i := hi
      obtain ⟨h, hh⟩ := exists_extension_cofreeDiagram_obj W K i (g ≫ (snd B A).app K)
      exact CommSq.HasLift.mk' ⟨lift (C := SSet.{u}) b h,
        CartesianMonoidalCategory.hom_ext _ _
          ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (lift_fst b h)).trans sq.w.symm))
          ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (lift_snd b h)).trans hh)),
        lift_fst b h⟩⟩
  refine ⟨B ⊗ A, fst B A, lift (𝟙 B) a, ?_, hBA, hp, lift_fst _ _, fun φ => ?_⟩
  · exact (isCompleteNFoldSegal_iff_of_levelwise (fst B A) kBA
      (fun K => hB.2.1 K.unop) hp).2 hB
  · have := mono_toCofreeDiagram M
    exact ⟨lift φ (toCofreeDiagram M), mono_of_mono_fac (lift_snd φ (toCofreeDiagram M)),
      lift_fst _ _⟩

end HigherFusion.Condensation
