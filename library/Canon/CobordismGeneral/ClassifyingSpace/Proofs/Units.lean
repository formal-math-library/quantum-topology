import Canon.CobordismGeneral.ClassifyingSpace.Proofs.EquivalentObjects
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Setting
import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Dualizable objects of constant targets

In a target that is constant at a `Γ`-object `G` of simplicial sets the equivalent objects lie in
one component of `G⟨1⟩`, and a fully dualizable object has an inverse for the sum of components:
a dual gives a vertex of `G⟨2⟩` with the object as one entry and with its sum in the component of
the zero element.

## Main results

* `CobordismGeneral.π₀_mk_eq_of_isEquivalentObj_const`: equivalent objects have equal components.
* `CobordismGeneral.exists_fold_eq_fromZero_of_isFullyDualizable`: the component of a fully
  dualizable object is invertible.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace CobordismGeneral

open HigherCat

variable {n : ℕ}

/-- The images in the base of the two components of a point of a homotopy fibre product lie in
one component. -/
theorem mapπ₀_hoPullback_fst_eq {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ (hoPullback.fst f g ≫ f) p = SSet.mapπ₀ (hoPullback.snd f g ≫ g) p := by
  have hw : lift (hoPullback.fst f g ≫ f) (hoPullback.snd f g ≫ g) =
      hoPullback.path f g ≫ lift (pathSpace.ev Z 0) (pathSpace.ev Z 1) := by
    unfold hoPullback.path hoPullback.fst hoPullback.snd hoPullback
    rw [← pullback.condition]
    ext : 1 <;> simp
  have h₁ := congrArg (fun t => t ≫ CartesianMonoidalCategory.fst Z Z) hw
  have h₀ := congrArg (fun t => t ≫ CartesianMonoidalCategory.snd Z Z) hw
  simp only [lift_fst, lift_snd, Category.assoc] at h₁ h₀
  rw [h₁, h₀, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
  obtain ⟨d, hd⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (hoPullback.path f g) p)
  rw [← hd, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀_mk_ev_eq d

/-- The ends of a point of a homotopy fibre over a pair lie in the components of that pair. -/
theorem mapπ₀_eq_of_hoPullback_pair {X Z : SSet.{u}} (s t : X ⟶ Z) (x y : Z _⦋0⦌)
    (p : (hoPullback (lift s t) (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ Z ⊗ Z)) _⦋0⦌) :
    ∃ a : SSet.π₀ X, SSet.mapπ₀ s a = SSet.π₀.mk x ∧ SSet.mapπ₀ t a = SSet.π₀.mk y := by
  let g : Δ[0] ⟶ Z ⊗ Z := lift (SSet.const x) (SSet.const y)
  have h := mapπ₀_hoPullback_fst_eq (lift s t) g (SSet.π₀.mk p)
  refine ⟨SSet.π₀.mk ((hoPullback.fst (lift s t) g).app _ p), ?_, ?_⟩
  · have h' := congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.fst Z Z)) h
    simp only [← SSet.mapπ₀_comp_apply, Category.assoc, g, lift_fst] at h'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
    rw [SSet.mapπ₀_mk]
    exact h'.trans (congrArg SSet.π₀.mk (const_app_vertex x _))
  · have h' := congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.snd Z Z)) h
    simp only [← SSet.mapπ₀_comp_apply, Category.assoc, g, lift_snd] at h'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
    rw [SSet.mapπ₀_mk]
    exact h'.trans (congrArg SSet.π₀.mk (const_app_vertex y _))

/-- The levelwise form of `mapπ₀_eq_of_hoPullback_pair`. -/
theorem mapπ₀_eq_of_hoPullbackFunctor_pair {J : Type*} [Category J] {X P Z : J ⥤ SSet.{u}}
    (s t : X ⟶ Z) (a b : P ⟶ Z) (j : J)
    (p : ((hoPullbackFunctor (lift s t) (lift a b)).obj j) _⦋0⦌) :
    ∃ (v : SSet.π₀ (X.obj j)) (w : SSet.π₀ (P.obj j)),
      SSet.mapπ₀ (s.app j) v = SSet.mapπ₀ (a.app j) w ∧
        SSet.mapπ₀ (t.app j) v = SSet.mapπ₀ (b.app j) w := by
  have h := mapπ₀_hoPullback_fst_eq _ _ (SSet.π₀.mk p)
  rw [SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply] at h
  refine ⟨SSet.mapπ₀ (hoPullback.fst ((lift s t).app j) ((lift a b).app j)) (SSet.π₀.mk p),
    SSet.mapπ₀ (hoPullback.snd ((lift s t).app j) ((lift a b).app j)) (SSet.π₀.mk p), ?_, ?_⟩
  · have h' := congrArg (SSet.mapπ₀ ((CartesianMonoidalCategory.fst Z Z).app j)) h
    rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, lift_fst, ← SSet.mapπ₀_comp_apply _
      ((CartesianMonoidalCategory.fst Z Z).app j), ← NatTrans.comp_app, lift_fst] at h'
    exact h'
  · have h' := congrArg (SSet.mapπ₀ ((CartesianMonoidalCategory.snd Z Z).app j)) h
    rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, lift_snd, ← SSet.mapπ₀_comp_apply _
      ((CartesianMonoidalCategory.snd Z Z).app j), ← NatTrans.comp_app, lift_snd] at h'
    exact h'

/-- Equivalent objects of a constant target lie in one component. -/
theorem π₀_mk_eq_of_isEquivalentObj_const {K : SSet.{u}} (x y : K _⦋0⦌)
    (h : IsEquivalentObj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj K) x y) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨u, -⟩ := h
    obtain ⟨p, -⟩ := Quot.exists_rep u
    obtain ⟨v, w, h₀, h₁⟩ := mapπ₀_eq_of_hoPullbackFunctor_pair _ _ _ _ _ p
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
    change SSet.mapπ₀ (𝟙 K) v = _ at h₀
    change SSet.mapπ₀ (𝟙 K) v = _ at h₁
    exact (congrArg SSet.π₀.mk (const_app_vertex x w)).symm.trans
      ((h₀.symm.trans h₁).trans (congrArg SSet.π₀.mk (const_app_vertex y w)))

/-- A fully dualizable object of a constant target has an inverse for the sum of components:
some vertex of `G⟨2⟩` has its first entry in the component of the object and its sum in the
component of the image of `G⟨0⟩`. -/
theorem exists_fold_eq_fromZero_of_isFullyDualizable (G : SegalGamma ⥤ SSet.{u})
    (x : (G.obj (1 : ℕ)) _⦋0⦌) (hx : IsFullyDualizable (constTarget n G) x) :
    ∃ (w : (G.obj (2 : ℕ)) _⦋0⦌) (e : (G.obj (0 : ℕ)) _⦋0⦌),
      SSet.π₀.mk ((G.map (SegalGamma.segalMorphism 2 0)).app _ w) = SSet.π₀.mk x ∧
        SSet.π₀.mk ((G.map SegalGamma.fold).app _ w) =
          SSet.π₀.mk ((G.map SegalGamma.fromZero).app _ e) := by
  obtain ⟨D, F, d, -, ⟨hD, -⟩, hd⟩ := hx
  obtain ⟨-, r, ω, ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, -, -, -, -, hs, ht, -⟩,
    ⟨a, -, has, hat⟩, -⟩ := hD (((D.obj (1 : ℕ)).map (toZero fun i : Fin n =>
      (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op).app (op ⦋0⦌) d)
  let ψ : (deloopingSpace D).cells 1 ⟶ (deloopingSpace (constTarget n G)).cells 1 :=
    Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _
      ((deloopingSpaceFunctor n).map F)))
  let q : SSet.π₀ ((((deloopingSpace D).cells 1) _⦋1⦌) _⦋0⦌) → SSet.π₀ (G.obj (1 : ℕ)) :=
    SSet.mapπ₀ ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌))
  have key : ∀ u : HoArrow (((deloopingSpace D).cells 1) _⦋1⦌),
      q (SSet.π₀.mk u.src) = q (SSet.π₀.mk u.tgt) := by
    rintro ⟨s, t, p⟩
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨b, h₀, h₁⟩ := mapπ₀_eq_of_hoPullback_pair _ _ _ _ p
    change q (SSet.π₀.mk s) = q (SSet.π₀.mk t)
    rw [← h₀, ← h₁]
    simp only [q]
    have hZ : ∀ {c c' : SimplexCategoryᵒᵖ} (f : c ⟶ c'),
        (((deloopingSpace (constTarget n G)).cells 1) _⦋1⦌).map f = 𝟙 (G.obj (1 : ℕ)) := by
      intro c c' f
      change G.map (SegalGamma.ofSimplex.map (𝟙 (op ⦋1⦌))) ≫ 𝟙 _ = 𝟙 _
      simp
    have hn := fun j : Fin 2 => (ψ.app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
    simp only [hZ] at hn
    exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
      ((congrArg (fun t => SSet.mapπ₀ t b) ((hn 0).trans (hn 1).symm)).trans
        (SSet.mapπ₀_comp_apply _ _ _))
  let w₄ : (G.obj (4 : ℕ)) _⦋0⦌ := ((ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app _ ω
  have hedge : ∀ (i j : Fin 5),
      q (SSet.π₀.mk (edgeOf _ ω i j)) = SSet.π₀.mk ((G.map (SegalGamma.ofSimplex.map
        (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op)).app _ w₄) := by
    intro i j
    have hn := congrArg (fun t => t.app (op ⦋0⦌))
      (ψ.naturality (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op)
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) ω) hn)
  let τ : @Quiver.Hom SegalGamma _ (4 : ℕ) (2 : ℕ) := SegalGamma.ofSimplex.map
    (SimplexCategory.mkOfLeComp (1 : Fin 5) 2 3 (by decide) (by decide)).op
  let ν : @Quiver.Hom SegalGamma _ (4 : ℕ) (0 : ℕ) := SegalGamma.ofSimplex.map
    (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1).op
  refine ⟨(G.map τ).app _ w₄, (G.map ν).app _ w₄, ?_, ?_⟩
  · refine Eq.trans ?_ (π₀_mk_eq_of_isEquivalentObj_const _ _ hd)
    have h12 : τ ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.ofSimplex.map
        (SimplexCategory.mkOfLe (1 : Fin 5) ((1 : Fin 5) ⊔ 2) le_sup_left).op := by
      apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext j
      revert j
      decide
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, h12]
    refine (hedge 1 2).symm.trans ?_
    have := key a
    rw [has, hat] at this
    refine this.symm.trans ?_
    have hn := (F.app (1 : ℕ)).naturality (toZero fun i : Fin n =>
      (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) d) hn)
  · have h13 : τ ≫ SegalGamma.fold = SegalGamma.ofSimplex.map
        (SimplexCategory.mkOfLe (1 : Fin 5) ((1 : Fin 5) ⊔ 3) le_sup_left).op := by
      apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext j
      revert j
      decide
    have h11 : ν ≫ SegalGamma.fromZero = SegalGamma.ofSimplex.map
        (SimplexCategory.mkOfLe (1 : Fin 5) ((1 : Fin 5) ⊔ 1) le_sup_left).op := by
      apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext j
      revert j
      decide
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, h13, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, h11]
    refine ((hedge 1 3).symm.trans ?_).trans (hedge 1 1)
    have := key η
    rw [hs, ht] at this
    exact this.symm

end CobordismGeneral
