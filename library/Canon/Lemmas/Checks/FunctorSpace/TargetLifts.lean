import Canon.Lemmas.HigherCat.CoherentFibration

/-!
# Coherent transformations along trivial fibrations of targets

Composition of homotopy coherent natural transformations with a natural transformation of the
targets lifts against monomorphisms when its components do.  The lift is built chain by chain, as
in the extension of coherent families along monomorphisms of sources: the map of a chain fixed by
a collapse is forced, and the map of any other chain is a lift along the component at its end.

## Main results

* `Checks.FunctorSpace.rlp_monomorphisms_postcomp`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

universe u

namespace Checks.FunctorSpace

open HigherCat HigherCat.coherentExtension

section Two

variable {B T K Y Y' : SSet.{u}} {S : T.Subcomplex} {L : K.Subcomplex} {p : Y ⟶ Y'}

/-- The product of a simplicial set with a monomorphism is a monomorphism. -/
theorem mono_whiskerLeft (B : SSet.{u}) {X Z : SSet.{u}} (i : X ⟶ Z) [Mono i] : Mono (B ◁ i) :=
  ⟨fun f g h => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using congrArg (· ≫ fst _ _) h)
    ((cancel_mono i).1 (by simpa using congrArg (· ≫ snd _ _) h))⟩

/-- Lifts given on two parts of a triple product, agreeing where the parts meet, are restrictions
of one lift, along a map that lifts against monomorphisms. -/
theorem exists_lift_of_two (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (b : B ⊗ (S : SSet.{u}) ⊗ K ⟶ Y) (c : B ⊗ T ⊗ (L : SSet.{u}) ⟶ Y) (t : B ⊗ T ⊗ K ⟶ Y')
    (hbc : B ◁ ((S : SSet.{u}) ◁ L.ι) ≫ b = B ◁ (S.ι ▷ (L : SSet.{u})) ≫ c)
    (hb : b ≫ p = B ◁ (S.ι ▷ K) ≫ t) (hc : c ≫ p = B ◁ (T ◁ L.ι) ≫ t) :
    ∃ v : B ⊗ T ⊗ K ⟶ Y, B ◁ (S.ι ▷ K) ≫ v = b ∧ B ◁ (T ◁ L.ι) ≫ v = c ∧ v ≫ p = t := by
  have sq : IsPushout (B ◁ (S.ι ▷ (L : SSet.{u}))) (B ◁ ((S : SSet.{u}) ◁ L.ι))
      (B ◁ SSet.Subcomplex.unionProd.ι₁ S L) (B ◁ SSet.Subcomplex.unionProd.ι₂ S L) :=
    (SSet.Subcomplex.unionProd.isPushout S L).map (tensorLeft B)
  have e₁ : B ◁ SSet.Subcomplex.unionProd.ι₁ S L ≫ B ◁ (S.unionProd L).ι = B ◁ (T ◁ L.ι) := by
    rw [← MonoidalCategory.whiskerLeft_comp, SSet.Subcomplex.unionProd.ι₁_ι]
  have e₂ : B ◁ SSet.Subcomplex.unionProd.ι₂ S L ≫ B ◁ (S.unionProd L).ι = B ◁ (S.ι ▷ K) := by
    rw [← MonoidalCategory.whiskerLeft_comp, SSet.Subcomplex.unionProd.ι₂_ι]
  have := hp (B ◁ (S.unionProd L).ι) (mono_whiskerLeft B _)
  have cs : CommSq (sq.desc c b hbc.symm) (B ◁ (S.unionProd L).ι) p t := ⟨sq.hom_ext
    (by rw [sq.inl_desc_assoc, hc, reassoc_of% e₁]) (by rw [sq.inr_desc_assoc, hb, reassoc_of% e₂])⟩
  refine ⟨cs.lift, ?_, ?_, cs.fac_right⟩
  · rw [← e₂, Category.assoc, cs.fac_left, sq.inr_desc]
  · rw [← e₁, Category.assoc, cs.fac_left, sq.inl_desc]

end Two

variable {D : Type} [SmallCategory D] {F G G' : D ⥤ SSet.{u}} {K : SSet.{u}} {L : K.Subcomplex}
  {p : G ⟶ G'} {φ : CoherentFamily F G' K} {ψ : CoherentFamily F G (L : SSet.{u})}

/-- A choice followed by a natural transformation of the targets. -/
def follow (p : G ⟶ G') {m : ℕ} (g : Choice F G K m) : Choice F G' K m :=
  fun σ => g σ ≫ p.app σ.right

/-- Following commutes with the passage from the restriction of a chain to the chain. -/
theorem push_follow (p : G ⟶ G') {m N : ℕ} (g : Choice F G K m) (σ : ComposableArrows D N)
    (θ : ⦋m⦌ ⟶ ⦋N⦌) : push (follow p g) σ θ = push g σ θ ≫ p.app σ.right := by
  simp only [push, follow]
  exact congrArg (_ ≫ ·) (congrArg (g (restrict σ θ) ≫ ·) (p.naturality _).symm)

/-- The forced map lies over the map of a coherent family that the choice lies over. -/
theorem forced_follow (hφ : φ.IsCoherent) {m : ℕ} {g : Choice F G K m} (hg : follow p g = φ m)
    {τ : ComposableArrows D (m + 1)} {k : Fin (m + 1)} (hk : restrict τ (collapse k) = τ) :
    forced g τ k ≫ p.app τ.right = φ (m + 1) τ := by
  have e : forced g τ k ≫ p.app τ.right =
      F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.σ k) ▷ K) ≫
        push (follow p g) τ (SimplexCategory.δ k.succ) := by
    rw [push_follow, forced, Category.assoc]
  rw [e, hg, (compatible_of_isCoherent hφ _).whisker_push]
  exact (congrArg _ (Category.id_comp _).symm).trans
    ((push_comp_of_restrict_eq _ hk (collapse_comp_self k) (𝟙 _)).trans (push_id _ τ))

/-- A choice lies over the given family and restricts to the given lift on the smaller parameter
object. -/
def Lifts (L : K.Subcomplex) (p : G ⟶ G') (φ : CoherentFamily F G' K)
    (ψ : CoherentFamily F G (L : SSet.{u})) {m : ℕ} (g : Choice F G K m) : Prop :=
  follow p g = φ m ∧ pull (𝟙 F) L.ι g = ψ m

/-- Lifts for the chains of one length extend to those of the next length. -/
theorem exists_next_lift (hp : ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app d))
    (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent) (hφψ : ψ.postcomp p = φ.comap L.ι) {m : ℕ}
    {g : Choice F G K m} (hg : Lifts L p φ ψ g) (hg' : ∀ θ, Compatible g g θ) :
    ∃ g' : Choice F G K (m + 1), Lifts L p φ ψ g' ∧ (∀ θ, Compatible g' g' θ) ∧
      (∀ k, Compatible g g' (SimplexCategory.δ k)) ∧
      ∀ k, Compatible g' g (SimplexCategory.σ k) := by
  have ext : ∀ τ : ComposableArrows D (m + 1),
      ∃ v : F.obj τ.left ⊗ Δ[m + 1] ⊗ K ⟶ G.obj τ.right,
        v ≫ p.app τ.right = φ (m + 1) τ ∧
        ((𝟙 F : F ⟶ F).app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[m + 1] ◁ L.ι) ≫ v = ψ (m + 1) τ) ∧
        (∀ k, F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.δ k) ▷ K) ≫ v =
          push g τ (SimplexCategory.δ k)) ∧
        ((∃ k, restrict τ (collapse k) = τ) →
          ∃ k, restrict τ (collapse k) = τ ∧ v = forced g τ k) := fun τ => by
    by_cases hτ : ∃ k, restrict τ (collapse k) = τ
    · obtain ⟨k, hk⟩ := hτ
      exact ⟨forced g τ k, forced_follow hφ hg.1 hk, pull_forced (𝟙 F) L.ι hψ hg.2 hk,
        forced_faces hg' hk, fun _ => ⟨k, hk, rfl⟩⟩
    · obtain ⟨b, hb⟩ := exists_boundary hg' τ
      have face : ∀ n (t : (∂Δ[m + 1] : SSet.{u}).obj n), ∃ (k : Fin (m + 2))
          (s : (Δ[m] : SSet.{u}).obj n),
          SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv t.1 ∧
            t.1 = (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s := fun n t => by
        obtain ⟨k, θ, h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
          (SSet.stdSimplex.objEquiv t.1) t.2
        refine ⟨k, SSet.stdSimplex.objEquiv.symm θ, by rw [Equiv.apply_symm_apply]; exact h.symm,
          SSet.stdSimplex.objEquiv.injective ?_⟩
        rw [map_app_objEquiv, Equiv.apply_symm_apply]
        exact h
      obtain ⟨v, h₁, h₂, h₃⟩ := exists_lift_of_two
        (S := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex)) (hp τ.right) b
        (ψ (m + 1) τ) (φ (m + 1) τ)
        (by
          ext n ⟨x, t, l⟩
          obtain ⟨k, s, hs, ht⟩ := face n t
          refine (hb n _ t l.1 k s hs).trans ?_
          refine Eq.trans ?_ (congrArg (fun y => (ψ (m + 1) τ).app n (x, (y, l))) ht).symm
          refine Eq.trans ?_ (congrArg (fun f => f.app n (x, (s, l)))
            (compatible_of_isCoherent hψ (SimplexCategory.δ k) τ)).symm
          rw [← hg.2, push_pull]
          rfl)
        (by
          ext n ⟨x, t, κ⟩
          obtain ⟨k, s, hs, ht⟩ := face n t
          refine (congrArg ((p.app τ.right).app n) (hb n _ t κ k s hs)).trans ?_
          refine Eq.trans ?_ (congrArg (fun y => (φ (m + 1) τ).app n (x, (y, κ))) ht).symm
          refine Eq.trans ?_ (congrArg (fun f => f.app n (x, (s, κ)))
            (compatible_of_isCoherent hφ (SimplexCategory.δ k) τ)).symm
          rw [← hg.1, push_follow]
          rfl)
        (congrArg (fun r : CoherentFamily F G' (L : SSet.{u}) => r (m + 1) τ) hφψ)
      refine ⟨v, h₃, ?_, fun k => ?_, fun h => absurd h hτ⟩
      · rw [← h₂]
        rfl
      · ext n ⟨x, s, κ⟩
        have hmem : (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s ∈
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj n := fun hsurj => by
          obtain ⟨i, hi⟩ := hsurj k
          exact Fin.succAbove_ne k _ hi
        refine (congrArg (fun f => f.app n (x, (⟨_, hmem⟩, κ))) h₁).trans ?_
        exact hb n x ⟨_, hmem⟩ κ k s rfl
  choose g' he₁ he₂ hδ hdeg using ext
  have hσ := compatible_σ hg' hdeg
  refine ⟨g', ⟨funext he₁, funext he₂⟩, fun θ => ?_, fun k τ => hδ τ k, hσ⟩
  by_cases hθ : Function.Injective θ.toOrderHom
  · have := (SimplexCategory.mono_iff_injective (f := θ)).2 hθ
    exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.refl _
  · obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain ⟨l, θ'', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ' fun h => by
      simpa using Fintype.card_le_of_surjective _ h
    exact (hσ k).comp ((hg' θ'').comp fun τ => hδ τ l)

/-- Lifts for the chains of length zero. -/
theorem exists_zero_lift (hp : ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app d))
    (hφψ : ψ.postcomp p = φ.comap L.ι) :
    ∃ g : Choice F G K 0, Lifts L p φ ψ g ∧ ∀ θ, Compatible g g θ := by
  have ext : ∀ τ : ComposableArrows D 0, ∃ v : F.obj τ.left ⊗ Δ[0] ⊗ K ⟶ G.obj τ.right,
      v ≫ p.app τ.right = φ 0 τ ∧
        ((𝟙 F : F ⟶ F).app τ.left ▷ _ ≫ F.obj τ.left ◁ (Δ[0] ◁ L.ι) ≫ v = ψ 0 τ) := fun τ => by
    have := hp τ.right (F.obj τ.left ◁ (Δ[0] ◁ L.ι))
      (have := mono_whiskerLeft Δ[0] L.ι; mono_whiskerLeft _ _)
    have cs : CommSq (ψ 0 τ) (F.obj τ.left ◁ (Δ[0] ◁ L.ι)) (p.app τ.right) (φ 0 τ) :=
      ⟨congrArg (fun r : CoherentFamily F G' (L : SSet.{u}) => r 0 τ) hφψ⟩
    exact ⟨cs.lift, cs.fac_right, cs.fac_left⟩
  choose g h₁ h₂ using ext
  exact ⟨g, ⟨funext h₁, funext h₂⟩, fun θ =>
    SimplexCategory.isTerminalZero.hom_ext θ (𝟙 _) ▸ Compatible.refl g⟩

/-- A coherent family lifts along a natural transformation of targets whose components lift
against monomorphisms, with any subobject of parameters where a lift is given. -/
theorem exists_coherent_lift (hp : ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app d))
    (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent) (hφψ : ψ.postcomp p = φ.comap L.ι) :
    ∃ χ : CoherentFamily F G K, χ.IsCoherent ∧ χ.postcomp p = φ ∧ χ.comap L.ι = ψ := by
  let g : ∀ m, {g : Choice F G K m // Lifts L p φ ψ g ∧ ∀ θ, Compatible g g θ} :=
    Nat.rec ⟨(exists_zero_lift hp hφψ).choose, (exists_zero_lift hp hφψ).choose_spec⟩ fun m g =>
      ⟨(exists_next_lift hp hφ hψ hφψ g.2.1 g.2.2).choose,
        (exists_next_lift hp hφ hψ hφψ g.2.1 g.2.2).choose_spec.1,
        (exists_next_lift hp hφ hψ hφψ g.2.1 g.2.2).choose_spec.2.1⟩
  refine ⟨fun m => (g m).1, fun k n θ σ => ?_, ?_, ?_⟩
  · exact (compatible_of_generators (g := fun m => (g m).1)
      (fun m => (exists_next_lift hp hφ hψ hφψ (g m).2.1 (g m).2.2).choose_spec.2.2.1)
      (fun m => (exists_next_lift hp hφ hψ hφψ (g m).2.1 (g m).2.2).choose_spec.2.2.2) θ σ).symm
  · funext m σ
    exact congrFun (g m).2.1.1 σ
  · funext m σ
    rw [← (g m).2.1.2]
    rfl

/-- **Trivial fibrations of targets.** Composition of coherent transformations with a natural
transformation of targets lifts against monomorphisms when its components do. -/
theorem rlp_monomorphisms_postcomp (F : D ⥤ SSet.{u})
    (hp : ∀ d, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app d)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coherentNat.postcomp F p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨χ, hχ, hφ, hψ⟩ := exists_coherent_lift (L := ∂Δ[n]) hp
    ((coherentNat.universal_isCoherent F G').comap g)
    ((coherentNat.universal_isCoherent F G).comap f) (by
      rw [CoherentFamily.postcomp_comap, ← CoherentFamily.comap_comp, ← sq.w,
        CoherentFamily.comap_comp]
      rfl)
  let x : (coherentNat F G).obj (op ⦋n⦌) := ⟨χ, hχ⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x, coherentNat.hom_ext_universal ?_,
    coherentNat.hom_ext_universal ?_⟩⟩⟩
  · exact (CoherentFamily.comap_comp _ _ _).trans
      ((congrArg (CoherentFamily.comap (∂Δ[n]).ι) (coherentNat.comap_universal_eq x)).trans hψ)
  · refine (CoherentFamily.comap_comp _ _ _).trans ?_
    refine Eq.trans ?_ hφ
    exact congrArg (CoherentFamily.postcomp p) (coherentNat.comap_universal_eq x)

end Checks.FunctorSpace
