import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.GammaTower.CoherentPrism
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.HigherCat.WeakEquivalence.Sanity

/-!
# Homotopy invariance of coherent transformations in their target

A levelwise map of diagrams of Kan complexes that is a trivial Kan fibration in every level has
the lifting property for coherent families: a lift is chosen by induction on the length of the
chains. A levelwise weak homotopy equivalence factors through its mapping path spaces, naturally,
as a section of one such map followed by another, so postcomposition with it is a weak homotopy
equivalence of the spaces of coherent transformations.

## Main results

* `HigherCat.CoherentFamily.exists_lift`: lifting of coherent families.
* `HigherCat.coherentNat.isWeakEquivalence_postcomp_of_levelwise`: invariance in the target.
* `HigherCat.coherentNat.homotopyClass_reindex_of_natTrans`: restrictions along two functors of
  shapes are homotopic along a natural transformation between them.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {D : Type} [SmallCategory D] {F G G' : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- A map whose values lift against all inclusions of simplicial subsets. -/
def HasLevelwiseLifts (q : G ⟶ G') : Prop :=
  ∀ d {B : SSet.{u}} (S : B.Subcomplex) (a : (S : SSet.{u}) ⟶ G.obj d) (b : B ⟶ G'.obj d),
    a ≫ q.app d = S.ι ≫ b → ∃ l : B ⟶ G.obj d, S.ι ≫ l = a ∧ l ≫ q.app d = b

open coherentExtension in
/-- A coherent family into the base of a levelwise trivial fibration, with a lift given on a
simplicial subset of the parameters, has a lift on all of them. -/
theorem CoherentFamily.exists_lift {q : G ⟶ G'} (hq : HasLevelwiseLifts q) {L : K.Subcomplex}
    {ω : CoherentFamily F G' K} (hω : ω.IsCoherent) {ψ : CoherentFamily F G (L : SSet.{u})}
    (hψ : ψ.IsCoherent) (hψω : ψ.postcomp q = ω.comap L.ι) :
    ∃ χ : CoherentFamily F G K, χ.IsCoherent ∧ χ.postcomp q = ω ∧ χ.comap L.ι = ψ := by
  classical
  let Good := fun (m : ℕ) (g : Choice F G K m) => pull (𝟙 F) L.ι g = ψ m ∧
    (∀ σ, g σ ≫ q.app σ.right = ω m σ) ∧ ∀ θ, Compatible g g θ
  have push_q : ∀ {m N : ℕ} {g : Choice F G K m}, (∀ σ, g σ ≫ q.app σ.right = ω m σ) →
      ∀ (σ : ComposableArrows D N) (θ : ⦋m⦌ ⟶ ⦋N⦌),
        push g σ θ ≫ q.app σ.right = F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ ω N σ := by
    intro m N g hg σ θ
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (hω m N θ σ))
    exact (Category.assoc _ _ _).trans ((congrArg (g (restrict σ θ) ≫ ·) (q.naturality _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hg (restrict σ θ)))))
  -- a lift on one chain, given on a simplicial subset of the simplex and on the subset `L`
  have one : ∀ {N : ℕ} (τ : ComposableArrows D N) (S : (Δ[N] : SSet.{u}).Subcomplex)
      (b : F.obj τ.left ⊗ (S : SSet.{u}) ⊗ K ⟶ G.obj τ.right),
      (∀ n (x : (F.obj τ.left).obj n) (s : (S : SSet.{u}).obj n) (l : (L : SSet.{u}).obj n),
        b.app n (x, (s, l.1)) = (ψ N τ).app n (x, (s.1, l))) →
      b ≫ q.app τ.right = F.obj τ.left ◁ (S.ι ▷ K) ≫ ω N τ →
      ∃ v : F.obj τ.left ⊗ Δ[N] ⊗ K ⟶ G.obj τ.right,
        F.obj τ.left ◁ (S.ι ▷ K) ≫ v = b ∧ F.obj τ.left ◁ (Δ[N] ◁ L.ι) ≫ v = ψ N τ ∧
          v ≫ q.app τ.right = ω N τ := by
    intro N τ S b hbψ hbω
    let U : (F.obj τ.left ⊗ Δ[N] ⊗ K).Subcomplex :=
      { obj := fun n => {w | w.2.1 ∈ S.obj n ∨ w.2.2 ∈ L.obj n}
        map := fun f w hw => hw.imp (fun h => S.map f h) fun h => L.map f h }
    let val : ∀ n, (U : SSet.{u}).obj n → (G.obj τ.right).obj n := fun n w =>
      if hs : w.1.2.1 ∈ S.obj n then b.app n (w.1.1, (⟨_, hs⟩, w.1.2.2))
      else (ψ N τ).app n (w.1.1, (w.1.2.1, ⟨_, w.2.resolve_left hs⟩))
    have valS : ∀ n (w : (U : SSet.{u}).obj n) (hs : w.1.2.1 ∈ S.obj n),
        val n w = b.app n (w.1.1, (⟨_, hs⟩, w.1.2.2)) := fun n w hs => dif_pos hs
    have valL : ∀ n (w : (U : SSet.{u}).obj n) (hl : w.1.2.2 ∈ L.obj n),
        val n w = (ψ N τ).app n (w.1.1, (w.1.2.1, ⟨_, hl⟩)) := fun n w hl => by
      by_cases hs : w.1.2.1 ∈ S.obj n
      · exact (valS n w hs).trans (hbψ n _ ⟨_, hs⟩ ⟨_, hl⟩)
      · exact dif_neg hs
    let glue : (U : SSet.{u}) ⟶ G.obj τ.right :=
      { app := fun n => ↾(val n)
        naturality := fun n n' f => by
          refine ConcreteCategory.hom_ext _ _ fun w => ?_
          change val n' ((U : SSet.{u}).map f w) = (G.obj τ.right).map f (val n w)
          rcases w.2 with hs | hl
          · rw [valS n w hs]
            exact (valS n' _ (by exact S.map f hs)).trans
              (NatTrans.naturality_apply b f ((w.1.1, (⟨_, hs⟩, w.1.2.2)) :
                (F.obj τ.left ⊗ (S : SSet.{u}) ⊗ K).obj n))
          · rw [valL n w hl]
            exact (valL n' _ (by exact L.map f hl)).trans
              (NatTrans.naturality_apply (ψ N τ) f ((w.1.1, (w.1.2.1, ⟨_, hl⟩)) :
                (F.obj τ.left ⊗ Δ[N] ⊗ (L : SSet.{u})).obj n)) }
    have hglue : glue ≫ q.app τ.right = U.ι ≫ ω N τ := by
      ext n w
      rcases w.2 with hs | hl
      · exact (congrArg ((q.app τ.right).app n) (valS n w hs)).trans
          (congrArg (fun f => f.app n (w.1.1, (⟨_, hs⟩, w.1.2.2))) hbω)
      · exact (congrArg ((q.app τ.right).app n) (valL n w hl)).trans
          (congrArg (fun r : CoherentFamily F G' (L : SSet.{u}) =>
            (r N τ).app n (w.1.1, (w.1.2.1, ⟨_, hl⟩))) hψω)
    obtain ⟨v, hv, hvq⟩ := hq τ.right U glue (ω N τ) hglue
    refine ⟨v, ?_, ?_, hvq⟩
    · ext n ⟨x, s, κ⟩
      exact (congrArg (fun f => f.app n ⟨(x, (s.1, κ)), Or.inl s.2⟩) hv).trans
        (valS n _ s.2)
    · ext n ⟨x, t, l⟩
      exact (congrArg (fun f => f.app n ⟨(x, (t, l.1)), Or.inr l.2⟩) hv).trans
        (valL n _ l.2)
  have zero : ∃ g : Choice F G K 0, Good 0 g := by
    have ext : ∀ τ : ComposableArrows D 0, ∃ v : F.obj τ.left ⊗ Δ[0] ⊗ K ⟶ G.obj τ.right,
        F.obj τ.left ◁ (Δ[0] ◁ L.ι) ≫ v = ψ 0 τ ∧ v ≫ q.app τ.right = ω 0 τ := fun τ => by
      let b : F.obj τ.left ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K ⟶
          G.obj τ.right :=
        { app := fun n => ↾fun w => isEmptyElim w.2.1
          naturality := fun n n' f => ConcreteCategory.hom_ext _ _ fun w => isEmptyElim w.2.1 }
      obtain ⟨v, -, h⟩ := one τ _ b (fun n x s l => isEmptyElim s)
        (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun w => isEmptyElim w.2.1)
      exact ⟨v, h⟩
    choose g h₁ h₂ using ext
    exact ⟨g, funext fun τ => (Category.id_comp _).trans (h₁ τ) |>.trans rfl, h₂, fun θ =>
      SimplexCategory.isTerminalZero.hom_ext θ (𝟙 _) ▸ Compatible.refl g⟩
  have next' : ∀ m (g : Choice F G K m), Good m g → ∃ g' : Choice F G K (m + 1), Good (m + 1) g' ∧
      (∀ k, Compatible g g' (SimplexCategory.δ k)) ∧
        ∀ k, Compatible g' g (SimplexCategory.σ k) := by
    rintro m g ⟨hg, hgq, hg'⟩
    have ext : ∀ τ : ComposableArrows D (m + 1),
        ∃ v : F.obj τ.left ⊗ Δ[m + 1] ⊗ K ⟶ G.obj τ.right,
          F.obj τ.left ◁ (Δ[m + 1] ◁ L.ι) ≫ v = ψ (m + 1) τ ∧
          v ≫ q.app τ.right = ω (m + 1) τ ∧
          (∀ k, F.obj τ.left ◁ (SSet.stdSimplex.map (SimplexCategory.δ k) ▷ K) ≫ v =
            push g τ (SimplexCategory.δ k)) ∧
          ((∃ k, restrict τ (collapse k) = τ) →
            ∃ k, restrict τ (collapse k) = τ ∧ v = forced g τ k) := fun τ => by
      by_cases hτ : ∃ k, restrict τ (collapse k) = τ
      · obtain ⟨k, hk⟩ := hτ
        refine ⟨forced g τ k, ?_, ?_, forced_faces hg' hk, fun _ => ⟨k, hk, rfl⟩⟩
        · exact (Category.id_comp _).symm.trans (pull_forced (𝟙 F) L.ι hψ hg hk)
        · rw [forced, Category.assoc, push_q hgq]
          rw [whisker_map_map]
          exact (hω _ _ _ τ).symm.trans ((congrArg (push (fun σ => ω (m + 1) σ) τ)
            (show collapse k = 𝟙 _ ≫ collapse k from (Category.id_comp _).symm)).trans
              ((push_comp_of_restrict_eq _ hk (collapse_comp_self k) (𝟙 _)).trans (push_id _ τ)))
      · obtain ⟨b, hb⟩ := exists_boundary hg' τ
        have face : ∀ n (t : (∂Δ[m + 1] : SSet.{u}).obj n), ∃ (k : Fin (m + 2))
            (s : (Δ[m] : SSet.{u}).obj n),
            SSet.stdSimplex.objEquiv s ≫ SimplexCategory.δ k = SSet.stdSimplex.objEquiv t.1 ∧
              t.1 = (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s := fun n t => by
          obtain ⟨k, θ, h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
            (SSet.stdSimplex.objEquiv t.1) t.2
          refine ⟨k, SSet.stdSimplex.objEquiv.symm θ,
            by rw [Equiv.apply_symm_apply]; exact h.symm,
            SSet.stdSimplex.objEquiv.injective ?_⟩
          rw [map_app_objEquiv, Equiv.apply_symm_apply]
          exact h
        obtain ⟨v, hvb, hvψ, hvω⟩ := one τ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex) b
          (fun n x t l => by
            obtain ⟨k, s, hs, ht⟩ := face n t
            rw [hb n _ t l.1 k s hs, ht]
            refine Eq.trans ?_ (congrArg (fun f => f.app n (x, (s, l)))
              (compatible_of_isCoherent hψ (SimplexCategory.δ k) τ)).symm
            rw [← hg, push_pull]
            rfl)
          (by
            ext n ⟨x, t, κ⟩
            obtain ⟨k, s, hs, ht⟩ := face n t
            change (q.app τ.right).app n (b.app n (x, (t, κ))) = (ω (m + 1) τ).app n (x, (t.1, κ))
            rw [hb n x t κ k s hs, ht]
            exact congrArg (fun f => f.app n (x, (s, κ))) (push_q hgq τ (SimplexCategory.δ k)))
        refine ⟨v, hvψ, hvω, fun k => ?_, fun h => absurd h hτ⟩
        ext n ⟨x, s, κ⟩
        have hmem : (SSet.stdSimplex.map (SimplexCategory.δ k)).app n s ∈
            (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj n := fun hsurj => by
          obtain ⟨i, hi⟩ := hsurj k
          exact Fin.succAbove_ne k _ hi
        refine (congrArg (fun f => f.app n (x, (⟨_, hmem⟩, κ))) hvb).trans ?_
        exact hb n x ⟨_, hmem⟩ κ k s rfl
    choose g' hψ' hω' hδ hdeg using ext
    have hσ := compatible_σ hg' hdeg
    refine ⟨g', ⟨funext fun τ => (Category.id_comp _).trans (hψ' τ), hω', fun θ => ?_⟩,
      fun k τ => hδ τ k, hσ⟩
    by_cases hθ : Function.Injective θ.toOrderHom
    · have := (SimplexCategory.mono_iff_injective (f := θ)).2 hθ
      exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.refl _
    · obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
      obtain ⟨l, θ'', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ' fun h => by
        simpa using Fintype.card_le_of_surjective _ h
      exact (hσ k).comp ((hg' θ'').comp fun τ => hδ τ l)
  let g : ∀ m, {g : Choice F G K m // Good m g} :=
    Nat.rec ⟨zero.choose, zero.choose_spec⟩ fun m g =>
      ⟨(next' m g.1 g.2).choose, (next' m g.1 g.2).choose_spec.1⟩
  refine ⟨fun m => (g m).1, fun k n θ σ => ?_, funext fun m => funext (g m).2.2.1, ?_⟩
  · exact (compatible_of_generators (g := fun m => (g m).1)
      (fun m => (next' m _ (g m).2).choose_spec.2.1)
      (fun m => (next' m _ (g m).2).choose_spec.2.2) θ σ).symm
  · funext m σ
    rw [← (g m).2.1]
    rfl

namespace coherentNat

/-- Postcomposition with a levelwise trivial fibration is a trivial fibration. -/
theorem isWeakEquivalence_postcomp_of_lifts (F : D ⥤ SSet.{u}) {q : G ⟶ G'}
    (hq : HasLevelwiseLifts q) : IsWeakEquivalence (coherentNat.postcomp F q) := by
  refine isWeakEquivalence_of_rlp_boundary_ι ?_
  rintro A B i ⟨n⟩
  refine ⟨fun {f b} sq => ?_⟩
  have hu : (universal F G').comap (coherentNat.postcomp F q) = (universal F G).postcomp q := rfl
  obtain ⟨χ, hχ, hχq, hχL⟩ := CoherentFamily.exists_lift hq (L := ∂Δ[n])
    ((universal_isCoherent F G').comap b) ((universal_isCoherent F G).comap f)
    (by
      refine Eq.trans ?_ ((congrArg (fun t => (universal F G').comap t) sq.w).trans
        (CoherentFamily.comap_comp _ _ _))
      rw [CoherentFamily.comap_comp, hu]
      exact CoherentFamily.postcomp_comap q f (universal F G))
  let x : (coherentNat F G).obj (op ⦋n⦌) := ⟨χ, hχ⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x, hom_ext_universal ?_, hom_ext_universal ?_⟩⟩⟩
  · exact (CoherentFamily.comap_comp _ _ _).trans
      ((congrArg (CoherentFamily.comap (∂Δ[n]).ι) (comap_universal_eq x)).trans hχL)
  · refine (CoherentFamily.comap_comp _ _ _).trans (Eq.trans ?_ hχq)
    rw [hu]
    exact (CoherentFamily.postcomp_comap q _ _).symm.trans
      (congrArg (fun φ : CoherentFamily F G Δ[n] => φ.postcomp q) (comap_universal_eq x))

/-- Postcomposition with a levelwise weak homotopy equivalence between diagrams of Kan complexes is
a weak homotopy equivalence of the spaces of coherent transformations. -/
theorem isWeakEquivalence_postcomp_of_levelwise (F : D ⥤ SSet.{u}) {β : G ⟶ G'}
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) :
    IsWeakEquivalence (coherentNat.postcomp F β) := by
  let P : D ⥤ SSet.{u} :=
    { obj := fun d => hoPullback (β.app d) (𝟙 (G'.obj d))
      map := fun f => hoPullback.map (G.map f) (G'.map f) (G'.map f) (β.naturality f).symm
        ((Category.id_comp _).trans (Category.comp_id _).symm)
      map_id := fun d => hoPullback.hom_ext (by simp) (by simp) (by simp)
      map_comp := fun f g => hoPullback.hom_ext (by simp) (by simp) (by simp) }
  let s : G ⟶ P :=
    { app := fun d => hoPullback.lift (a := 𝟙 _) (b := β.app d)
        (f := β.app d) (g := 𝟙 _) (by simp)
      naturality := fun d d' f => hoPullback.hom_ext (by simp [P])
        (by simp [P]) (by simp [P, pathSpace.const_map]) }
  let r : P ⟶ G :=
    { app := fun d => hoPullback.fst (β.app d) (𝟙 (G'.obj d))
      naturality := fun d d' f => hoPullback.map_fst (G.map f) (G'.map f) (G'.map f)
        (β.naturality f).symm ((Category.id_comp _).trans (Category.comp_id _).symm) }
  let q : P ⟶ G' :=
    { app := fun d => hoPullback.snd (β.app d) (𝟙 (G'.obj d))
      naturality := fun d d' f => hoPullback.map_snd (G.map f) (G'.map f) (G'.map f)
        (β.naturality f).symm ((Category.id_comp _).trans (Category.comp_id _).symm) }
  have hs : ∀ d, IsWeakEquivalence (s.app d) := fun d => isWeakEquivalence_hoPullback_lift_id _
  have hsr : ∀ d, s.app d ≫ hoPullback.fst (β.app d) (𝟙 _) = 𝟙 (G.obj d) := fun d =>
    hoPullback.lift_fst (a := 𝟙 (G.obj d)) (b := β.app d) (f := β.app d)
        (g := 𝟙 (G'.obj d)) (by simp)
  have hsq : ∀ d, s.app d ≫ hoPullback.snd (β.app d) (𝟙 _) = β.app d := fun d =>
    hoPullback.lift_snd (a := 𝟙 (G.obj d)) (b := β.app d) (f := β.app d)
        (g := 𝟙 (G'.obj d)) (by simp)
  have hr : HasLevelwiseLifts r := fun d B S a b w => by
    have := hG d
    have := hG' d
    have := kanComplex_hoPullback (β.app d) (𝟙 (G'.obj d))
    have := fibration_hoPullback_fst (β.app d) (𝟙 (G'.obj d))
    exact exists_lift_of_fibration_of_isWeakEquivalence ((hs d).of_comp_left
      ((congrArg IsWeakEquivalence (show s.app d ≫ hoPullback.fst (β.app d) (𝟙 _) = 𝟙 (G.obj d)
        from hsr d)).mpr (isWeakEquivalence_id _))) S a b w
  have hq : HasLevelwiseLifts q := fun d B S a b w => by
    have := hG d
    have := hG' d
    have := kanComplex_hoPullback (β.app d) (𝟙 (G'.obj d))
    have := fibration_hoPullback_snd (β.app d) (𝟙 (G'.obj d))
    exact exists_lift_of_fibration_of_isWeakEquivalence ((hs d).of_comp_left
      ((congrArg IsWeakEquivalence (hsq d)).mpr (hβ d))) S a b w
  have e₁ : s ≫ r = 𝟙 G := NatTrans.ext (funext hsr)
  have e₂ : s ≫ q = β := NatTrans.ext (funext hsq)
  rw [← e₂, coherentNat.postcomp_comp F s q]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_postcomp_of_lifts F hq)
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_postcomp_of_lifts F hr) ?_
  rw [← coherentNat.postcomp_comp F s r, e₁, coherentNat.postcomp_id]
  exact isWeakEquivalence_id _

/-- Restrictions along two functors of shapes are homotopic along a natural transformation
between them. -/
theorem homotopyClass_reindex_of_natTrans {D' : Type} [SmallCategory D'] {Φ₀ Φ₁ : D' ⥤ D}
    (θ : Φ₀ ⟶ Φ₁) (F G : D ⥤ SSet.{u}) :
    HomotopyClass.mk (coherentNat.reindex Φ₀ F G ≫
        coherentNat.postcomp _ (Functor.whiskerRight θ G)) =
      HomotopyClass.mk (coherentNat.reindex Φ₁ F G ≫
        coherentNat.precomp (Functor.whiskerRight θ F) _) := by
  have h₀ : prismEnd (arrowFunctor θ) 0 = Φ₀ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp (Φ₀.map f))
  have h₁ : prismEnd (arrowFunctor θ) 1 = Φ₁ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp (Φ₁.map f))
  have hθ : prismArrow (arrowFunctor θ) = eqToHom h₀ ≫ θ ≫ eqToHom h₁.symm := by
    refine NatTrans.ext (funext fun d => ?_)
    simp only [NatTrans.comp_app, eqToHom_app]
    exact (congrArg (θ.app d ≫ ·) (Φ₁.map_id d)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have key := coherentNat.homotopyClass_prism (arrowFunctor θ) F G
  revert hθ key
  generalize prismArrow (arrowFunctor θ) = θ'
  revert θ' h₀ h₁
  generalize prismEnd (arrowFunctor θ) 0 = A, prismEnd (arrowFunctor θ) 1 = B
  rintro rfl rfl θ' rfl key
  simpa using key

end coherentNat

end HigherCat
